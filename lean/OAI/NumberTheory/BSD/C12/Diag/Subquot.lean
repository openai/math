module

public import OAI.NumberTheory.BSD.C12.Diag.Core
public import OAI.NumberTheory.BSD.C03.Transport.Recover
public import OAI.NumberTheory.BSD.C08.Ext.SyncPose
public import OAI.NumberTheory.BSD.C03.Form.Sub
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C08.Recover.Graph
import OAI.NumberTheory.BSD.C08.Ext.SyncTensor
import OAI.NumberTheory.BSD.C06.Decor.Strict

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck.Screen.Rep
open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {X Y : s.B.G.Obj} {r : s.Rep f X} {t : s.Rep f Y}

/-- A map represented by actual arrows descending from one ambient
family is good. -/
theorem good_obvious {g}
    (a : ∀ i, r.amb i ⟶ᵦ t.amb i) (k : ∀ i z, r.val i z ⟶ᵦ t.val i z)
    (desc : ∀ i z, (r.pose i z).fiber.Desc (t.pose i z).fiber (a i).fiber (k i z).fiber)
    (rel : ∀ z, (r.link z).fiber.relHom (t.link z).fiber (fun i => (k i (z i)).fiber) g) :
    r.Good t g := by
  let F z := (r.link z).map (t.link z) (fun i => k i (z i))
  have m z : (r.link z).relHom (t.link z) (fun i => k i (z i)) (F z) :=
    (r.link z).rel_map ..
  have eq z : (F z).fiber = g := (m z).fiber.unique (rel z)
  refine ⟨fun z => ?_, (fun i z => (k i z).fiber.graph), r.sync.graph_fiber t.sync a desc,
    fun z => ?_⟩
  · rw [← eq z]; exact (F z).formIntegral
  · rw [← eq z]; exact (r.link z).recGraph_of_rel (t.link z) (m z)

namespace Witnesses
variable {U : X.Cut} {c : r.Cuts} (h : r.Witnesses U c)

@[implicit_reducible] def sub : s.Rep f U.sub where
  amb := r.amb
  val i z := (r.val i z).sub (c i z) (h.good i z)
  base i z := ((r.base i z).bundle.sub (c i z) (h.sync.good i z)).raw
  pose i z := (r.pose i z).sub (c i z) (h.sync.good i z)
  out z := ((r.bundle z).sub U (h.bundle_good z)).raw
  link z := (r.link z).sub (h.recovers z)
  sync := r.sync.sub h.sync

theorem sub_bundle (z) :
    h.sub.bundle z = (r.bundle z).sub U (h.bundle_good z) := rfl

@[simp] theorem sub_form (z) :
    h.sub.form z = (r.form z).sub U ((Bundle.form_good ..).mpr (h.bundle_good z)) :=
  Bundle.sub_form (h := h.bundle_good z) ..

theorem sub_valid {b} (hr : r.Valid b) : h.sub.Valid b where
  shift hf i z := by
    change ((r.val i z).sub _ (h.good i z)).form =
      D.v.shift _ ((r.base i z).bundle.sub _ (h.sync.good i z)).form
    rw [Bundle.sub_form, Bundle.sub_form, D.v.shift_sub]
    exact Form.sub_congr (hr.shift hf i z)

@[implicit_reducible] def quot : s.Rep f U.quot where
  amb := r.amb
  val i z := (r.val i z).quot (c i z) (h.good i z)
  base i z := ((r.base i z).bundle.quot (c i z) (h.sync.good i z)).raw
  pose i z := (r.pose i z).quot (c i z) (h.sync.good i z)
  out z := ((r.bundle z).quot U (h.bundle_good z)).raw
  link z := (r.link z).quot (h.recovers z)
  sync := r.sync.quot h.sync

theorem quot_bundle (z) :
    h.quot.bundle z = (r.bundle z).quot U (h.bundle_good z) := rfl

@[simp] theorem quot_form (z) :
    h.quot.form z = (r.form z).quot U ((Bundle.form_good ..).mpr (h.bundle_good z)) :=
  Bundle.quot_form (h := h.bundle_good z) ..

theorem quot_valid {b} (hr : r.Valid b) : h.quot.Valid b where
  shift hf i z := by
    change ((r.val i z).quot _ (h.good i z)).form =
      D.v.shift _ ((r.base i z).bundle.quot _ (h.sync.good i z)).form
    rw [Bundle.quot_form, Bundle.quot_form, D.v.shift_quot]
    exact Form.quot_congr (hr.shift hf i z)

theorem sub_embeds : h.sub.Embeds r U.incl where
  good := good_obvious
    (fun i => (r.amb i).id)
    (fun i z => (r.val i z).incl _ (h.good i z))
    (fun i z => (Bundle.Pose.Desc.incl (r.pose i z) _ (h.sync.good i z)).fiber)
    (fun z => ((r.link z).rel_incl (h.recovers z)).fiber)
  form z := ((r.bundle z).incl _ (h.bundle_good z)).form_embeds_iff.mpr
    ⟨(r.bundle z).isStrict_incl _, ((r.bundle z).sat U).incl_injective⟩

theorem quot_projects : r.Projects h.quot U.proj where
  good := good_obvious
    (fun i => (r.amb i).id)
    (fun i z => (r.val i z).proj _ (h.good i z))
    (fun i z => (Bundle.Pose.Desc.proj (r.pose i z) _ (h.sync.good i z)).fiber)
    (fun z => ((r.link z).rel_proj (h.recovers z)).fiber)
  form z := ((r.bundle z).proj _ (h.bundle_good z)).form_projects_iff.mpr
    ((r.bundle z).sat U).proj_surjective

end Witnesses

theorem exists_sub_of_witness {U} (h : r.Witness U) :
    ∃ t : s.Rep f U.sub, t.Embeds r U.incl ∧ ∀ {b}, r.Valid b → t.Valid b := by
  obtain ⟨_,e⟩ := h
  exact ⟨e.sub, e.sub_embeds, e.sub_valid⟩

theorem exists_quot_of_witness {U} (h : r.Witness U) :
    ∃ t : s.Rep f U.quot, r.Projects t U.proj ∧ ∀ {b}, r.Valid b → t.Valid b := by
  obtain ⟨_,e⟩ := h
  exact ⟨e.quot, e.quot_projects, e.quot_valid⟩

end OAI.NumberTheory.BSD.Deck.Screen.Rep
