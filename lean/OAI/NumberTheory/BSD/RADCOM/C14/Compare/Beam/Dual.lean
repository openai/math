module

public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam.Primal
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Sheet

/-!
# Reading off the local profile

Pass from the primal calculations to the beam properties for packets on
the dual of the coherent sheet.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare.BeamAux
open Cones Cones.Single Sheet

variable {W : Coh} {Λ : Type*}

public structure Match (V X : Pane W Λ) (A : W.C.Ob) (b : ℝ) (F : Frame Λ W.C.Cut) : Prop where
  lo : F.lo = ⊥
  hi : F.hi = A.full
  whole_eq : whole V X = A.back.full
  lhs_eq : lhs V X = fun g t => A.perp (F.y g t)
  rhs_eq : rhs V X = fun g t => A.perp (F.z g (t*b))
  vertical (g t) : V.pkt g t ≤ V.obj.full
  horizontal (g t) : X.pkt g t ≤ X.obj.full

namespace Match

variable {V X : Pane W Λ} {A : W.C.Ob} {b : ℝ} {F : Frame Λ W.C.Cut}
  [BackAPI] (k : Match V X A b F)

include k

theorem bmass_perp {c : W.C.Cut} (hc : c ≤ F.hi) :
    W.bmass (A.perp c) = W.charge F.hi - W.charge c := by
  rw [k.hi] at hc ⊢
  exact W.charge.back_perp hc

theorem bmass_whole :
    W.bmass (whole V X) = W.charge F.hi - W.charge F.lo := by
  rw [k.whole_eq, ← A.perp_bot, k.lo, k.bmass_perp bot_le]

theorem inf_eq (g : Λ) (s t) :
    lhs V X g s ⊓ rhs V X g t = A.perp (F.y g s ⊔ F.z g (t*b)) := by
  rw [k.lhs_eq, k.rhs_eq, A.perp_sup]

theorem rect (g : Λ) (s t) :
    V.pkt g s ⊛ X.pkt g t = A.perp (F.y g s ⊔ F.z g (t*b)) :=
  (Cut.exchange_rmul (k.vertical ..) (k.horizontal ..)).symm.trans (k.inf_eq ..)

variable {B : Box} {m : ℝ} (h : Focus F B W.charge m b)

include h

theorem compat : CompatibleDFans (whole V X) 1 1 (lhs V X) (rhs V X) := by
  have f := h.reg.fans
  rw [k.hi, k.lo] at f
  rw [k.whole_eq, k.lhs_eq, k.rhs_eq]
  exact f.perp.right_unit

theorem prism :
    Prism W.bmass (whole V X) (lhs V X) (rhs V X)
      (A.perp (F.cone (price b (τ*b)) B)) where
  le := k.whole_eq.symm ▸ A.perp_le _
  cost := by
    rw [k.bmass_whole, k.bmass_perp h.cone_le]
    exact h.cost
  left g := by
    rw [k.inf_eq]
    exact A.perp_anti (h.left g)
  right g := by
    rw [k.inf_eq]
    exact A.perp_anti (h.right g)
  meet g := by
    rw [k.inf_eq, ← A.perp_sup, k.bmass_whole, k.bmass_perp (sup_le h.cone_le
      (sup_le (h.reg.fans.left.mem _ _).2 (h.reg.fans.right.mem _ _).2))]
    exact h.meet g

public theorem profile [Infinite Λ] [Zero Λ] {e : ℝ} (he : Range b e) :
    Profile V X (A.perp (F.cone (price b e) B)) where
  compat := k.compat h
  prism := ⟨_, k.prism h⟩
  contains := by
    rw [k.rect]
    exact A.perp_anti (h.contains he _)
  inf_le := by
    rw [k.rhs_eq, ← A.perp_sup, k.lhs_eq]
    exact A.perp_anti (h.inf_le he _)
  le_grid s hs := by
    rw [Ob.perp_le_iff]
    apply h.grid he hs ((A.orth_le _).trans k.hi.ge)
    intro g hg
    rw [← Ob.perp_le_iff, ← k.rect]
    exact Finset.le_sup (f := fun g => V.pkt g δ ⊛ X.pkt g 0.002) hg

end Match
end OAI.NumberTheory.BSD.RADCOM.Compare.BeamAux
