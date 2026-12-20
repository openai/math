module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrSecBasic
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Curve
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
import OAI.NumberTheory.BSD.RADCOM.Selector.Stack

/-!
# Perfect interpolation as a consequence of detection and matching
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GrAssign

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable {gr : GrAssign X W}
variable [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → BMat}
variable {ops : (ω : Ω) → GaugeOp (X ω) (Fin 2)}
variable {w : BVec} {L : Line M} {d : ℤ}
variable [D.Ranked] [GaugeOp.SecService]

open XY

namespace Detect
variable (g : gr.Detect ops sel T) (h : gr.Setup sel T)
include g h

/-- Sharp length per label of actual graded sections. -/
theorem len_piece (a : Tor2) (hw : IsCoprime (w 0) (w 1)) (hL : IsTwist L d)
    {S} (hS : Large T w d S) (t) :
    len (((sel {t}).cols S).arr.map (gr.grSec ops a w L d S)) =
      ((d + qval (T t) w : ℤ) : ℝ) * len (sel.cut {t}) := by
  rw [map_piece sel (gr.grSec ops a w L d) t S (h.stable_grSec ops ..)]
  exact ((Test.mk h g).curve_perfect a hw hL (positive_of_large hS)).len_piece hS t

/-- Surjective evaluation per label. -/
theorem surj (a : Tor2) (hw : IsCoprime (w 0) (w 1)) (hL : IsTwist L d)
    {S} (hS : Large T w d S) (t) (R : Finset Γ) (hR : R ⊆ S)
    (hcard : R.card = d + qval (T t) w) :
    (W.colsRes hR).map (((sel {t}).cols S).arr.map (gr.grSec ops a w L d S)) =
      (sel.cols R).cut {t} := by
  have p := (Test.mk h g).curve_perfect a hw hL (positive_of_large hS)
  rw [map_piece sel (gr.grSec ops a w L d) t S (h.stable_grSec ops ..)]
  refine len_eq (res_le hR) ?_
  rw [((Test.mk h g).curve_finSep a hw hL t hS hR hcard.ge).len hR,
    p.len_piece hS, target_len, ← hcard, Int.cast_natCast]

end Detect

open Filter

/-- Perfect interpolation by the matched operator family, at high degrees. -/
theorem MatchAt.perfect {P : GaugeOp W (Fin 2)} (m : gr.MatchAt ops sel T P w)
    (h : gr.Setup sel T) (g : gr.Detect ops sel T)
    (comm : ∀ s, P.Comm (sel s))
    (hw : IsCoprime (w 0) (w 1)) :
    ∃ b : ℤ, ∀ d ≥ b, ∀ a L, IsTwist L d → ∀ S : Finset Γ, S.card = d →
      (P.secArr a w L d S).Iso := by
  have hp : ∀ᶠ d in atTop, ∀ t, Positive T w (d - qval (T t) w) :=
    eventually_all.2 fun t => positive_eventually T w _
  obtain ⟨b,hb⟩ := eventually_atTop.mp hp
  refine ⟨b, fun d hd a L hL R e => ?_⟩
  refine Arr.Epi.iso_of_le ?_ ?_
  · change P.sec a w L d R = (W.cols R).full
    refine le_antisymm (P.sec_le_full ..) ?_
    rw [← (sel.cols R).cut_univ, ← Finset.coe_univ, Selector.cut_finset]
    refine Finset.sup_le fun t _ => ?_
    obtain ⟨S,i,hS⟩ := (hb d hd t).cofinal R
    have hL' := hL.sub (isTwist_adj (h.symm t) a w)
    rw [← g.surj h a hw hL' hS t R i (by omega), m a hL' hS t,
      sub_add_cancel, sub_add_cancel]
    exact (Arr.map_mono _ ((comm _).map_sec ..)).trans_eq (P.res_sec ..)
  · rw [P.src_secArr, P.tgt_secArr, Ob.rk_cols, Ob.rk_cols, ← e]
    simp

end OAI.NumberTheory.BSD.RADCOM.C11.GrAssign
