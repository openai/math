module

public import OAI.NumberTheory.BSD.C10.Outer.Snapshot
import OAI.NumberTheory.BSD.C08.Slot.Canonical
public import OAI.NumberTheory.BSD.C10.Outer.Cylinder
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Scope of a snapshot

The slot installing each block preserves all the individual section,
amplifier and coefficient slots, hence is compatible with word embeddings.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Snapshot

section
open Obj
variable {C : Stage} [C.Tensor] {ι : Type} [Finite ι] {X E F : C.Obj} {B : ι → C.Obj}
  (d : Direct X B)

private theorem directTens (u : E.Cut) :
    (d.tensRight E).cut (fun _ => ⊤ ⊗ₛ u) = ⊤ ⊗ₛ u :=
  le_antisymm
    ((d.tensRight E).cut_le.mpr fun _ => Hom.map_tens_le_tens le_top (Hom.id_map _).le)
    ((d.tensRight E).le_cut.mpr fun _ => Hom.map_tens_le_tens le_top (Hom.id_map _).le)

private theorem directMap (f : E ⟶ₒ F) (u : ∀ i, (B i ⊗ₒ E).Cut) :
    (X.id ⊗ₕ f).map ((d.tensRight E).cut u) =
      (d.tensRight F).cut (fun i => ((B i).id ⊗ₕ f).map (u i)) := by
  apply Direct.map_cut
  intro i
  simp only [Direct.inj_tensRight, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id]

private theorem directComap (f : E ⟶ₒ F) (u : ∀ i, (B i ⊗ₒ F).Cut) :
    (X.id ⊗ₕ f).comap ((d.tensRight F).cut u) =
      (d.tensRight E).cut (fun i => ((B i).id ⊗ₕ f).comap (u i)) := by
  apply Direct.comap_cut
  intro i
  simp only [Direct.proj_tensRight, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id]
end

variable {Ω : Sample} {e : Engine} {s : XStage .unit Ω} {A : e.P.External}
  {q : Ω.Quad} (v : Snapshot e s A q)
  (I : Idx) (a : I → q.idx) (E : e.P.External)
  [Slot.Core e.C]

open Slot

theorem fin_mount_sec (k : Ind) (j : I) :
    ((v.mount I a E).fin k).comp ((left _ _).comp
        (single (fun i => (v.siteSec (a i)).fin k) j)) =
      (left _ _).comp ((single (fun i => (v.part (a i)).fin k) j).comp
        ((left _ _).comp (left _ _))) := by
  simp only [mount, zip, canvas, Engine.canvas, ampPow, wtPow, part, block, extproj]
  rw [← iso_comp_left]
  simp

theorem fin_mount_amp (k : Ind) (j : I) :
    ((v.mount I a E).fin k).comp ((right _ _).comp ((left _ _).comp
        (single (fun _ => A.fin k) j))) =
      (left _ _).comp ((single (fun i => (v.part (a i)).fin k) j).comp
        ((left _ _).comp (right _ _))) := by
  simp only [mount, zip, canvas, Engine.canvas, ampPow, wtPow, part, block, extproj]
  rw [← iso_comp_left]
  simp

theorem fin_mount_coeff (k : Ind) :
    ((v.mount I a E).fin k).comp ((right _ _).comp (right _ _)) = right _ _ := by
  simp only [mount, extproj]
  rw [comp_assoc, iso_assoc_symm_comp_rr, tens_comp_right, comp_id]

/-- Mounting after pushing in available sites + external slot is the same
as pushing the mounted result. -/
theorem fin_mount_inject (k : Ind) {J : Idx} (d : J ↪ I)
    (F : e.P.External) (p : Slot (F.fin k) (E.fin k)) :
    ((v.mount I a E).fin k).comp
      ((inject (fun i => (v.siteSec (a i)).fin k) d).tens
        ((inject (fun _ => A.fin k) d).tens p)) =
    ((inject (fun i => (v.part (a i)).fin k) d).tens p).comp
      ((v.mount J (fun j => a (d j)) F).fin k) := by
  apply ext_lr
  · apply ext_single
    intro j
    simp only [comp_assoc, tens_comp_left_assoc, inject_comp_single]
    have h₁ := v.fin_mount_sec I a E k (d j)
    have h₂ := v.fin_mount_sec J (fun j => a (d j)) F k j
    dsimp only [siteSec, extproj] at h₁ h₂ ⊢
    rw [h₁, h₂, tens_comp_left_assoc, inject_comp_single_assoc]
  apply ext_lr
  · apply ext_single
    intro j
    simp only [comp_assoc, tens_comp_right_assoc, tens_comp_left_assoc, inject_comp_single]
    have h₁ := v.fin_mount_amp I a E k (d j)
    have h₂ := v.fin_mount_amp J (fun j => a (d j)) F k j
    dsimp only [siteSec, extproj] at h₁ h₂ ⊢
    rw [h₁, h₂, tens_comp_left_assoc, inject_comp_single_assoc]
  · simp only [comp_assoc, tens_comp_right]
    rw [← comp_assoc (right ..), ← comp_assoc]
    have h₁ := v.fin_mount_coeff I a E k
    have h₂ := v.fin_mount_coeff J (fun j => a (d j)) F k
    dsimp only [siteSec, extproj] at h₁ h₂ ⊢
    rw [h₁, h₂, tens_comp_right]

theorem fin_scope_coeff (k : Ind) :
    ((v.scope I a E).fin k).comp ((right _ _).comp (right _ _)) = right _ _ := by
  simp only [scope, extproj]
  rw [comp_assoc, tens_comp_right_assoc, id_comp]
  exact v.fin_mount_coeff I a E k

theorem fin_scope_amp (k : Ind) (j : I) :
    ((v.scope I a E).fin k).comp ((right _ _).comp ((left _ _).comp
        (single (fun _ => A.fin k) j))) =
      (left _ _).comp ((single (fun i => (v.part (a i)).fin k) j).comp
        ((left _ _).comp (right _ _))) := by
  simp only [scope, extproj]
  rw [comp_assoc, tens_comp_right_assoc, id_comp]
  exact v.fin_mount_amp I a E k j

/-- Slot of the site section in the merged section. -/
abbrev toMerged (k : Ind) (j : I) :
    Slot ((v.siteSec (a j)).fin k) ((v.mergedSec I a).fin k) :=
  e.secSlotFin ((Config.cover_inc I fun i => (v.model (a i)).q.cfg).separated j) k

theorem fin_split_sec [e.Coherent] (k : Ind) (j : I) :
    (iso ((v.split I a).fin k)).comp (v.toMerged I a k j) =
      single (fun i => (v.siteSec (a i)).fin k) j :=
  e.coverIso_secSlotFin (Config.cover_inc I _) j k

theorem fin_scope_sec [e.Coherent] (k : Ind) (j : I) :
    ((v.scope I a E).fin k).comp ((left _ _).comp (v.toMerged I a k j)) =
      (left _ _).comp ((single (fun i => (v.part (a i)).fin k) j).comp
        ((left _ _).comp (left _ _))) := by
  rw [scope, External.Slot.comp_fin, External.Slot.tens_fin, External.Slot.iso_fin, comp_assoc,
    tens_comp_left_assoc, fin_split_sec]
  exact v.fin_mount_sec I a E k j

theorem vertical_scope (k : Ind) (F : e.P.External) (f : E.fin k ⟶ₒ F.fin k) :
    ((v.scope I a E).fin k).Vertical ((v.scope I a F).fin k)
      (((v.mergedSec I a).fin k).id ⊗ₕ ((ampPow A I).fin k).id ⊗ₕ f)
      ((Obj.tensor fun i => (v.part (a i)).fin k).id ⊗ₕ f) := by
  simp only [scope, mount, extproj]
  exact ((vertical_tens _ f).comp (vertical_assoc_symm _ _ f)).comp (vertical_tens _ _)

theorem fragment_paint (t : Formula e (s.pow I).cfg (ampPow A I ⊗ₓ E)) :
    v.fragment I a E t =
      (v.mount I a E).cut (t.paint (v.merge I a).view.hom) := by
  rw [fragment, scope, External.Slot.comp_cut, ← External.Slot.iso_refl,
    ← External.Slot.iso_tens, External.Slot.iso_cut]
  rfl

/-! ### Rendering basics -/

variable (k : Ind) {Y : e.C.Obj} (d : v.Split k Y)
  (t u : Formula e (s.pow I).cfg (ampPow A I ⊗ₓ E))

section
omit [Slot.Core e.C]

theorem render_top : v.render I E k d ⊤ = ⊤ := by
  simp [render, fragment]

theorem render_bot : v.render I E k d ⊥ = ⊥ := by
  simp [render, fragment]

theorem render_inf :
    v.render I E k d (t ⊓ u) = v.render I E k d t ⊓ v.render I E k d u := by
  rw [render, render, render, ← Direct.cut_inf]
  simp [fragment]

theorem render_sup :
    v.render I E k d (t ⊔ u) = v.render I E k d t ⊔ v.render I E k d u := by
  rw [render, render, render, ← Direct.cut_sup]
  simp [fragment]

end

theorem render_const (U : E.Cut) :
    v.render I E k d (.const e _ (⊤ ⊗ₛₓ U)) = ⊤ ⊗ₛ U.fin k := by
  refine Eq.trans ?_ (directTens (Direct.tensor fun _ : I => d) (U.fin k))
  apply congrArg (v.wordDirect I E k d).cut
  funext a
  change ((v.scope I a E).fin k).cut (⊤ ⊗ₛ ⊤ ⊗ₛ U.fin k) = ⊤ ⊗ₛ U.fin k
  rw [← right_cut, ← right_cut, ← comp_cut (right ..), ← comp_cut, fin_scope_coeff,
    right_cut]

variable {F : e.P.External}

theorem render_map (f : E ⟶ₓ F) :
    v.render I F k d (t.map ((ampPow A I).id ⊗ₕₓ f)) =
      ((Obj.tensor fun _ : I => Y).id ⊗ₕ f.fin k).map (v.render I E k d t) := by
  refine Eq.trans ?_ (directMap (Direct.tensor fun _ : I => d) (f.fin k)
    (fun a => (v.fragment I a E t).fin k)).symm
  apply congrArg (v.wordDirect I F k d).cut
  funext a
  exact (v.vertical_scope I a E k F (f.fin k)).map
    ((t.eval (v.merge I a).view.hom).fin k)

theorem render_comap (f : F ⟶ₓ E) :
    v.render I F k d (t.comap ((ampPow A I).id ⊗ₕₓ f)) =
      ((Obj.tensor fun _ : I => Y).id ⊗ₕ f.fin k).comap (v.render I E k d t) := by
  refine Eq.trans ?_ (directComap (Direct.tensor fun _ : I => d) (f.fin k)
    (fun a => (v.fragment I a E t).fin k)).symm
  apply congrArg (v.wordDirect I F k d).cut
  funext a
  exact (v.vertical_scope I a F k E (f.fin k)).comap
    ((t.eval (v.merge I a).view.hom).fin k)

end OAI.NumberTheory.BSD.C10.Snapshot
