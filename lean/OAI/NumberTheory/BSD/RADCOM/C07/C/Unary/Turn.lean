module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Swing
public import OAI.NumberTheory.BSD.RADCOM.Pencil.UL
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointPull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap

/-!
# Relating old and rotated modules

This relation records a joint extension and compares old with new on
the grid. This file proves naturality.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter Topology
open scoped Quaternion

set_option maxHeartbeats 60000

namespace Gear
variable {T : Tower} {C : Sheet} {r : Recipe} [UPTheory] [C.Length] [C.Tensor]
  {u : Ultrafilter ℕ} {g : Gear T C r} {D : Set (HMat ℕ)}
  {F H : Pen T C} {G : Pen T (UP u (fun _ => C))}
  {a : HMat ℕ → ℕ → C.Arr}


structure Turn (g : Gear T C r) (D : Set (HMat ℕ)) (F H : Pen T C)
    (G : Pen T (UP u (fun _ => C))) (a : HMat ℕ → ℕ → C.Arr) : Prop where
  swing {d} : d ∈ D → r.Swing d
  joint : H.Joint (F.over D) g.test
  cmp {d} : d ∈ D → ∀ᶠ n in u,
    Comparison (r.slot (r.stake d) n) d (F.obj d) H (g.part (r.stake d) n)
      (g.P n) g.U (g.embed (r.stake d) n) (a d n)
  fit : ULFits u (g.swing F.supp H) D
  iso : (ul u (g.swing F.supp H) F.supp D).IsoOn G (fun d => UP.arr u (a d)) D

namespace Turn
variable (h : g.Turn D F H G a) {d : HMat ℕ}
include h

theorem on (hd : d ∈ D) : ∀ᶠ n in u,
    a d n :ₒ (g.swing F.supp H n).obj d ⟶ F.obj d * g.U := by
  filter_upwards [h.cmp hd] with n hn
  rw [swing_obj, ← (h.swing hd).hi]
  exact hn.on

theorem fit_arr (hd : d ∈ D) : UP.FitsArr u (a d) :=
  .of_on (h.fit.obj hd) (.const ..) (h.on hd)

theorem obj (hd : d ∈ D) :
    G.obj d = (UP.diag u C).ob (F.obj d * g.U) :=
  (h.iso.on hd).tgt.symm.trans (UP.arr_on (h.on hd)).tgt

theorem mono {D'} (sub : D' ⊆ D) : g.Turn D' F H G a where
  swing hd := h.swing (sub hd)
  joint := h.joint.vary_over sub
  cmp hd := h.cmp (sub hd)
  fit := h.fit.mono sub
  iso :=
    { on := fun hd => h.iso.on (sub hd)
      natural := fun hd he => h.iso.natural (sub hd) (sub he)
      isIso := fun hd => h.iso.isIso (sub hd) }

variable [T.Laws] [Laws] [C.Linear KB]
  {F' H' : Pen T C} {G' : Pen T (UP u (fun _ => C))}
  {a' : HMat ℕ → ℕ → C.Arr}

/-- Naturality on a grid. -/
theorem natural (h' : g.Turn D F' H' G' a') (hg : g.Valid)
    (hh : H.Act) (hh' : H'.Lex)
    (hs : F.supp = F'.supp) (hD : Grid F'.supp D) (hne : D.Nonempty)
    {f : HMat ℕ → C.Arr} (hf : F.HomOn F' f D) :
    G.HomOn G' (fun d => (UP.diag u C).arr (f d * g.U.id)) D := by
  have hloc : (F.over D).Located (F'.over D) := by
    simpa [Located] using hD.board hne
  have hf' : (F.over D).Hom (F'.over D) f :=
    ⟨fun hd => hf.on hd.1, fun hd he => hf.natural hd.1 he.1⟩
  -- Extend over our test.
  obtain ⟨β,hb,he⟩ : ∃ β, H.Hom H' β ∧
      ∀ d ∈ D, ∀ v ∈ g.test.dom, β (d+v) = f d * (g.test.obj v).id := by
    obtain ⟨b,eq⟩ := h.joint.prodHom h'.joint hh hh' hloc
      (hg.fine.located hg.fine rfl) hf' (HomOn.refl ..)
    exact ⟨_,b,fun _ hd _ hv => eq ⟨hd,hd⟩ ⟨hv,hv⟩⟩
  -- Pull back with the swing, then pass to UL.
  let b n d := β (r.swing n d) * (g.P n).id
  have hb' n : (g.swing F.supp H n).Hom (g.swing F'.supp H' n) (b n) := by
    rw [hs]
    exact g.hom_swing hb _ _
  have hul := h.fit.hom (S := F.supp) (S' := F'.supp) h'.fit (Eventually.of_forall hb')
  rw [Hom, ul_dom, ul_dom, Set.inter_self] at hul
  -- Conjugate by comparison.
  apply ((h'.iso.toHomOn.comp hul).comp h.iso.inv.toHomOn).congr
  intro d hd
  have fb : UP.FitsArr u (fun n => b n d) := by
    apply UP.FitsArr.of_on (h.fit.obj hd) (h'.fit.obj hd)
    filter_upwards [h.fit.mem hd,h'.fit.mem hd] with n hn hn'
    exact (hb' n).on ⟨hn,hn'⟩
  have sq : UP.arr u (a' d) ⊚ UP.arr u (fun n => b n d) =
      (UP.diag u C).arr (f d * g.U.id) ⊚ UP.arr u (a d) := by
    change _ = UP.arr u (fun _ => f d * g.U.id) ⊚ UP.arr u (a d)
    rw [← UP.arr_comp (h'.fit_arr hd) fb,
      ← UP.arr_comp (.const u (f d * g.U.id)) (h.fit_arr hd)]
    apply UP.arr_congr
    filter_upwards [h.cmp hd,h'.cmp hd] with n hn hn'
    unfold b
    rw [← (h.swing hd).hi]
    exact hn.natural hn' (hf.on hd) hb (he _ hd _ (hg.mem hn.good))
  dsimp only
  rw [sq, Arr.comp_assoc, (h.iso.isIso hd).comp_inv, Arr.comp_id]
  rw [(h.iso.on hd).tgt, h.obj hd]
  have := hf.on hd
  wt

end Turn
end Gear
end OAI.NumberTheory.BSD.RADCOM.Rot
