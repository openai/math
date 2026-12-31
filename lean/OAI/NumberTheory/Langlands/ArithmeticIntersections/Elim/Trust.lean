module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pivot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.EscapeCriterion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Hub.Packed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.Degree.HNScale
import OAI.NumberTheory.Langlands.EliminationNarrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CoreEmb
import OAI.NumberTheory.Langlands.WireSys.IndependentSpectator
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.StrongSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSlope
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Compatibility of optimizing prefixes

An elementary but crucial use of correction calculus. If the cylindrical
tilt preserves optimal prefixes, and all reference cuts are compatible
with a zero-cost semiflat seed, then every prefix is compatible with the
seed.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C} [W.Complete]
variable {A B : C}

theorem compatible_ge (P : Pricing S W) (x : S.sym A) (y : S.sym B)
    (J : CutTilt (W.pred B))
    (hc : ∀ t, (P.tilt (S.tensor y x) (J.refMap (W.ten.cyl A))).hn.ge t =
      W.ten.cyl A ((P.tilt y J).hn.ge t))
    (p : W.pred A) (hp : W.Semiflat p) (hz : P.degree x p = 0)
    (h : J.Uses (fun q => W.discrepancy p q = 0))
    (t : ℝ) :
    W.discrepancy p ((P.tilt y J).hn.ge t) = 0 := by
  let D := P.tilt y J
  let K := J.refMap (W.ten.cyl A)
  let E := P.tilt (S.tensor y x) K
  have he : E.hn = (W.rankCyl A).mapScore D.hn := by
    ext u
    exact hc u
  have flat u : W.discrepancy p (D.hn.ge u) ≤ 0 := by
    rw [W.discrepancy_comm]
    exact hp _
  apply W.discrepancy_zero_of_correction p D.hn_l1 flat _ t
  have hr : P.Rational p := (P.rational_iff x p).mpr (by rw [hz]; exact EReal.zero_ne_bot)
  have hr' : E (W.ten.lcyl B p) ≠ ⊥ :=
    (P.rational_iff_tilt_ne_bot ..).mp (hr.lcyl B)
  have hi := E.le_pair_hn (W.ten.lcyl B p)
  rw [he, W.pair_lcyl p D.hn_l1, D.mean_hn, ← E.coe_of_ne_bot hr', EReal.coe_le_coe_iff] at hi
  have lo := P.le_tilt_lcyl x y J p hr
  rw [hz, EReal.toReal_zero, mul_zero, zero_add, W.tiltCorrection_zero p J h, add_zero] at lo
  exact nonneg_of_le_add_right (lo.trans hi)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
end

/-! # Compatibility of optimizing prefixes for runs -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Run

open Arith
open scoped Ac

/-- Input on cylinder tilts. -/
@[expose] def Prefix (R : Arith) [Coherent R] : Prop :=
  ∀ (A B : R.Bundle), B.Neutral → ∀ (J : CutTilt A.Cut) (t : ℝ),
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).degree).hn.ge t =
      (tRight B.gen).sub ((A.degree + J.degree).hn.ge t)

variable {O : Arith} {I : O.B → Type} (x : Run I)
variable {A B : O.B}

private theorem ge (hp : Prefix x.R) (hb : Bundle.Neutral B)
    (J : CutTilt (x.W.pred A)) (t : ℝ) :
    ((x.box (A ⊗ₒ B)).degree + (J.refMap (x.W.ten.cyl B)).degree).hn.ge t =
      x.W.ten.cyl B (((x.box A).degree + J.degree).hn.ge t) := by
  have hb' := (x.strong.neutral_bundle_iff B).mpr hb
  let L := (x.box A).tensor (x.m.bundle B)
  let J' : CutTilt L.Cut := J.refMap (tRight _).sub
  let K := J.refMap (x.W.ten.cyl B)
  let D := L.degree + J'.degree
  let E := (x.box (A ⊗ₒ B)).degree + K.degree
  change E.hn.ge t = _
  rw [show x.W.ten.cyl B _ = _ from x.cyl_pack B _]
  refine (D.scale_hn_ge E (Tile.pack x.F x.gen A B) zero_lt_one ?_ ?_ t).trans
    (congrArg _ (hp (x.box A) _ hb' J t))
  · intro z
    rw [one_mul]; exact Tile.rk_pack ..
  · intro z
    rw [EReal.coe_one, one_mul]
    simp only [D, E, Degree.add_apply, CutTilt.degree_apply]
    exact congrArg₂ (· + ·) (x.d_pack x.H.obj z) (congrArg _ (x.bonus_pack J z))

variable [Spectator.PriceAPI]

theorem fits (hp : Prefix x.R)
    (a : (Symbols.trivial O.B).sym A)
    (J : CutTilt (x.W.pred A)) (h : J.Uses x.compat.mem) (t : ℝ) :
    x.Fits ((x.price.tilt a J).hn.ge t) := by
  intro B i
  let b := (Symbols.trivial O.B).base B
  have he (q : x.W.pred A) (hq : x.compat.mem q) : x.W.discrepancy (x.seed i) q = 0 :=
    (x.W.discrepancy_comm ..).trans (sub_eq_zero.mpr ((x.mem_compat.mp hq).2 B i))
  apply sub_eq_zero.mp
  exact (x.W.discrepancy_comm ..).trans
    (x.price.compatible_ge b a J (x.ge hp (x.valid.neutral i) J)
      (x.seed i) (x.valid.flat i) (x.valid.clear i)
      (fun _ hv => he _ (h _ hv)) t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Run
end

/-! # Narrow testing for runs -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Run

open Arith

variable {O : Arith} [Coherent O] {I : O.B → Type} (x : Run I)

theorem slope (A : O.B) : (x.box A).slope = Bundle.slope A := by
  change (x.H.obj.tensor _).slope = _
  erw [Bundle.slope_tensor_left_neutral _ _ x.H.neutral, x.H.rank,
    Real.toNNReal_one, one_smul, x.strong.slope]

theorem narrow [Spectator.PriceAPI] : NarrowTest x.price := by
  refine narrowTest_of_arith _ ((x.H.broadcast _).comp x.m.coreEmb) ?_ ?_
  · intro A B p q
    unfold W Arith.Spectator.wire
    erw [WireSys.pull_discrepancy]
    exact WireSys.discrepancy_spectateEmb_eq_zero ..
  · intro A a b h
    refine ⟨(Symbols.trivial O.B).base A, ?_⟩
    change (x.box A).hn.InRange a b
    rw [← Score.ae_mem_iff] at h ⊢
    rwa [show (x.box A).hn.law = _ from x.slope A]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Run
