module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.Mean.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
public import OAI.NumberTheory.Langlands.Rack.SignedOps
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Maximum estimate for joint chamber signals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Rack MeasureTheory ProbabilityTheory Real _root_.Filter

namespace Roll

open Geometry.Langlands

private def tax (c : ℝ) := ∫ t : ℝ, max (c*t-1) 0 ∂gaussianReal 0 1

private lemma scale {X : Type} [Lattice X] [Ranked X] [BT X]
    {a c : ℝ} {y o : X} (ha : 0 ≤ a)
    (h : displacement o y = gaussianReal 0 ((a*c)^2).toNNReal) :
    gap (shift y (-a)) o = tax c * a := by
  have e : Measure.map (fun t : ℝ => a*c*t) (gaussianReal 0 1) =
      gaussianReal 0 ((a*c)^2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  rw [gap_shift_left,neg_neg,← integral_max_displacement,h,
    ← e, integral_map (by fun_prop) (by fun_prop),
    mul_comm (tax c),tax, ← integral_const_mul]
  simp_rw [mul_max_of_nonneg _ _ ha, mul_zero,mul_sub,mul_one,mul_assoc]

variable {C : Ac.{0}} [Tensor C] [Rows C] {A B : Row C}
    {Ω : Type} {J : JensenTest Ω}

def beaconGap (S : LMS C) (r : S A) (y : S B) (a : ℝ) (l : S (A*B)) :=
  gap (S.mul r (shift y (-a) ⊓ 0)) l

lemma flare [NatTransferWorks.{0,0}]
    {S : LMS C} {g : Gens S Ω} (j : Joint J S g)
    {r : Ω → S A} {y : Ω → S B}
    (h : Mark J S g r) (k : Mark J S g y)
    {a} (harm : a ∈ J.h) (ha : ∀ u, 0 ≤ a u)
    {c : ℝ} (gas : ∀ u, displacement 0 (y u) =
      gaussianReal 0 ((a u*c)^2).toNNReal)
    {l f} (m : f ∈ J.h)
    (ae : ∀ᶠ u in J.source.ae, beaconGap S (r u) (y u) (a u) l ≤ f u) :
    beaconGap S (r J.center) (y J.center) (a J.center) l ≤ f J.center := by
  let x := fun u => S.mul (r u) (shift (y u) (-a u))
  let b := fun u => S.mul (r u) (0 : S B)
  let v := fun u => f u + tax c * a u
  have hv : v ∈ J.h := J.h.add_mem m (J.h.smul_mem _ harm)
  have xPos : Signed J S g .pos x :=
    (h.mul (k.shift (J.h.neg_mem harm))).signed _
  have lNeg : Signed J S g .neg (fun u => b u ⊓ l) :=
    ((h.mul (Mark.const _)).signed _).inf ((Mark.const l).signed _)
  have eqn u :
      beaconGap S (r u) (y u) (a u) l ≤ f u ↔ gap (x u) (b u ⊓ l) ≤ v u := by
    unfold beaconGap v
    have : gap (x u) (b u) = tax c * a u :=
      (S.gap_mul_right ..).trans (scale (ha u) (gas u))
    rw [← this, S.mul_inf_right]
    change gap (x u ⊓ b u) l ≤ _ ↔ _
    simp only [gap,← inf_assoc]
    constructor <;> intro t <;> linarith
  refine (eqn _).mpr ((xPos.gap lNeg j).trans ?_)
  rw [← J.harmonic hv]
  exact J.source.mono_ae ((xPos.bounded j).btGap (lNeg.bounded j))
    (J.bounded hv) (ae.mono fun u => (eqn u).mp)

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Fiber test estimate
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Arith _root_.Filter
namespace Roll

variable {R : Arith} [HaveSun] [Full R] {v : R.Place}
variable {A B : Row R.B}

variable (e : v.Eval)

def stripe (a b : ℝ) (X : A.bdl.Cut) : e.system A :=
  e.pt (v.canSpec.strip a b A.bdl X)

omit [Full R] in
lemma stripe_le (a b : ℝ) (X : A.bdl.Cut) :
    stripe e a b X ≤ shift 0 b := by
  rw [← e.pt_scalarLat]
  exact e.pt_mono (v.canSpec.strip_upper _ _ _ X)

omit [Full R] in
lemma stripe_pos {b : ℝ} (h : 0 ≤ b) (X : A.bdl.Cut) :
    0 ≤ stripe e 0 b X := by
  rw [← e.pt_zero]
  exact e.pt_mono (v.canSpec.strip_nonneg h _ X)

lemma shift_stripe (a b c : ℝ) (X : A.bdl.Cut) :
    shift (stripe e a b X) c = stripe e (a+c) (b+c) X := by
  rw [stripe,← e.pt_shift,v.canSpec.shift_strip]
  rfl

lemma stripe_tensor (a b : ℝ) (X : A.bdl.Cut) :
    e.system.mul (stripe e a b X) (0 : e.system B) =
      stripe (A := A*B) e a b (X.tensor ⊤) := by
  rw [stripe,← e.pt_zero,e.mul_pt,v.canSpec.strip_tensor_zero]
  rfl

lemma tensor_stripe (a b : ℝ) (Y : B.bdl.Cut) :
    e.system.mul (0 : e.system A) (stripe e a b Y) =
      stripe (A := A*B) e a b ((⊤ : A.bdl.Cut).tensor Y) := by
  rw [stripe,← e.pt_zero,e.mul_pt,v.canSpec.zero_tensor_strip]
  rfl

lemma stripe_rect (a b : ℝ) (X : A.bdl.Cut) (Y : B.bdl.Cut) :
    stripe (A := A*B) e a b (X.tensor Y) =
      e.system.mul (stripe e a b X) (0 : e.system B) ⊓
      e.system.mul (0 : e.system A) (stripe e a b Y) := by
  rw [stripe_tensor,tensor_stripe]
  unfold stripe
  rw [← e.pt_inf]
  congr 1
  exact v.canSpec.strip_rect a b _ _ X Y

lemma gap_stripe_shrink {b c : ℝ} (h : 0 ≤ b) (le : b ≤ c)
    (X : A.bdl.Cut) {x : e.system A} (l : x ≤ shift 0 b) :
    gap x (stripe e 0 b X) = gap x (stripe e 0 c X) := by
  rw [stripe,← v.canSpec.strip_inf_scalar h le,e.pt_inf,e.pt_scalarLat]
  exact BT.gap_inf_of_le _ l

lemma stripe_sup {b : ℝ} (h : 0 ≤ b) (X : A.bdl.Cut)
    {q : v.Lat B.bdl} (ql : 0 ≤ q) (qu : q ≤ v.scalarLat _ b) :
    e.system.mul (stripe e 0 b X) (e.pt q) ⊔ shift 0 b =
      shift (e.system.mul (stripe e 0 b X) (0 : e.system B) ⊓
        e.system.mul (0 : e.system A) (e.pt q)) b := by
  rw [stripe,← e.pt_scalarLat,← e.pt_zero (A := A),← e.pt_zero (A := B),
    e.mul_pt,e.mul_pt,e.mul_pt,← e.pt_inf,← e.pt_sup,← e.pt_shift]
  exact congrArg (e.pt (A := A*B)) (v.canSpec.sup_tensor_strip h _ X ql qu)

lemma cut_square {a : ℝ} (h : 0 ≤ a) (X : A.bdl.Cut)
    {y : e.system B} {q : v.Lat B.bdl}
    (ql : v.scalarLat _ (-a) ≤ q) (qu : q ≤ v.scalarLat _ a)
    (yq : chop 0 y a = e.pt q) :
    e.system.mul (stripe e 0 (2*a) X) (shift y (-a) ⊓ 0) ⊔ 0 =
      e.system.mul (stripe e 0 (2*a) X) (0 : e.system B) ⊓
      e.system.mul (0 : e.system A) (shift (e.pt q) a) := by
  have pl : 0 ≤ shift q a := by
    have m := shift_mono ql (le_refl a)
    rwa [Place.Lat.scalarLat_eq,shift_shift,neg_add_cancel,shift_zero] at m
  have pu : shift q a ≤ v.scalarLat _ (2*a) := by
    rw [Place.Lat.scalarLat_eq,two_mul,← shift_shift,← Place.Lat.scalarLat_eq]
    exact shift_mono qu le_rfl
  have eq := congrArg (fun x => shift x (-(2*a))) (stripe_sup e (by positivity) X pl pu)
  simp only [shift_sup,e.pt_shift,shift_shift,add_neg_cancel,shift_zero] at eq
  rw [← eq,← e.system.mul_shift,shift_shift,← yq,chop,show a+ -(2*a) = -a by ring,
    shift_sup,shift_inf,shift_shift,shift_shift,add_neg_cancel,shift_zero,
    LMS.mul_sup_right,sup_assoc]
  have m := e.system.mul_mono (stripe_le e 0 (2*a) X)
    (le_refl (shift (0 : e.system B) (-a + -a)))
  rw [LMS.shift_mul_shift,LMS.mul_zero_zero, show 2*a+(-a+ -a) = 0 by ring,shift_zero] at m
  rw [sup_eq_right.mpr m]

def printGap (X : A.bdl.Cut) (Y : (A*B).bdl.Cut)
    (a : ℝ) (q : v.Lat B.bdl) : ℝ :=
  gap (stripe (A := A*B) e (-a) a (X.tensor ⊤) ⊓
    e.system.mul 0 (e.pt q)) (stripe e (-a) a Y)

lemma exact_gap (X : A.bdl.Cut) (Y : (A*B).bdl.Cut)
    {y : e.system B} {a c : ℝ} (h : 0 ≤ a) (le : 2*a ≤ c)
    {q : v.Lat B.bdl} (ql : v.scalarLat _ (-a) ≤ q) (qu : q ≤ v.scalarLat _ a)
    (yq : chop 0 y a = e.pt q) :
    printGap e X Y a q = beaconGap e.system (stripe e 0 (2*a) X) y a (stripe e 0 c Y) := by
  have nn : 0 ≤ 2*a := by positivity
  rw [printGap,← gap_shift_shift _ _ a,shift_inf,shift_stripe,shift_stripe,
    neg_add_cancel,← two_mul,← LMS.mul_shift,← stripe_tensor,beaconGap,
    ← cut_square e h X ql qu yq,BT.gap_sup_of_le _ (stripe_pos e nn Y)]
  apply gap_stripe_shrink e nn le
  apply (e.system.mul_mono (stripe_le e _ _ X) inf_le_right).trans
  rw [LMS.shift_mul,LMS.mul_zero_zero]

lemma rk_stripe [EvalRank] {b : ℝ} (h : 0 ≤ b) (X : A.bdl.Cut) :
    A.dim * rk (stripe e 0 b X) = b * rk X := by
  have n := (v.canSpec.sheetEval e A).rank h X
  rw [sub_zero,shift_zero] at n
  change _ = A.dim * rk (0 : e.system A) + _ at n
  rw [LMS.rk_zero,mul_zero,zero_add] at n
  exact n

lemma stripe_mono (a b : ℝ) : Monotone (stripe (A := A) e a b) :=
  fun _ _ h => e.pt_mono (v.canSpec.monotone_strip a b A.bdl h)

lemma stripe_budget [EvalRank] {b : ℝ} (h : 0 ≤ b) (X Y : A.bdl.Cut) :
    A.dim * gap (stripe e 0 b X) (stripe e 0 b Y) ≤ b * gap X Y := by
  rw [gap,gap,mul_sub,mul_sub,rk_stripe e h,← rk_stripe e h (X ⊓ Y)]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ A.dim_pos.le
  exact rk_mono (le_inf (stripe_mono e _ _ inf_le_left) (stripe_mono e _ _ inf_le_right))

lemma terminal [EvalRank] {a c : ℝ} (h : 0 ≤ a) (le : 2*a ≤ c)
    (X : A.bdl.Cut) (W : B.bdl.Cut) (Y : (A*B).bdl.Cut)
    {y : e.system B}
    (cap : shift y a ⊓ shift 0 (2*a) ≤ stripe e 0 (2*a) W) :
    (A*B).dim * beaconGap e.system (stripe e 0 (2*a) X) y a (stripe e 0 c Y) ≤
      2*a * gap (X.tensor W) Y := by
  have n : 0 ≤ 2*a := by positivity
  refine le_trans ?_ (stripe_budget e n (A := A*B) (X.tensor W) Y)
  apply mul_le_mul_of_nonneg_left _ (A*B).dim_pos.le
  rw [gap_stripe_shrink e n le Y (stripe_le ..),beaconGap]
  apply gap_mono_left
  rw [stripe_rect]
  apply le_inf (e.system.mul_mono le_rfl inf_le_right)
  apply (e.system.mul_mono (stripe_le ..) le_rfl).trans
  rw [LMS.shift_mul,← LMS.mul_shift,shift_inf,shift_shift,show -a+2*a=a by ring]
  exact e.system.mul_mono le_rfl cap

lemma blot [EvalRank] {a b} (h : a ≤ b) (x : R.generic B) :
    e.canApp x ⊓ shift 0 b ≤ stripe e a b ((B.toScore x).toScore.ge a) := by
  apply le_trans _ (stripe_mono e a b ((B.toScore x).toScore.gt_le_ge a))
  unfold stripe
  rw [← v.canSpec.strip_prismEval e B h]
  apply (inf_le_inf_right _ (le_sup_left (b := shift 0 a))).trans
  have : RankCC (e.Total B) := BTMetric.rankCC _
  exact (v.canSpec.sends_evalApp e x).clip_le h

lemma stamp_sun [EvalRank] {a c} (h : 0 < a) (hc : 0 < c)
    (x : R.generic B) :
    shift (e.canSun (dilate (c*a) x)) a ⊓ shift 0 (2*a) ≤
      stripe e 0 (2*a) ((B.toScore x).toScore.ge (-c⁻¹)) := by
  have n := shift_mono (blot e (show -a ≤ a by linarith) (dilate (c*a) x)) (le_refl a)
  rw [shift_inf,shift_shift,shift_stripe,neg_add_cancel,← two_mul,
    Row.toScore_dilate,Score2.dilate_eq,Score2.toScore_scale,Score.ge_scale _ (mul_pos hc h),
    show -a / (c*a) = -c⁻¹ by field_simp] at n
  exact n

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Chamber comparison engine
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Real ArithmeticIntersections Arith _root_.Filter
namespace Roll

variable {R : Arith} [HaveSun] [Full R] {v : R.Place}
variable {A B : Row R.B}

open Rack ProbabilityTheory

variable {e : v.Eval}

/-- Arithmetic certificate at a terminal point:
access to a rectangle (x,w), with controlled slot excess and generic cost. -/
def EndOK (Y : (A*B).bdl.Cut) (a p : ℝ) (r : e.system A) (y : e.system B) :=
  ∃ (x : A.bdl.Cut) (w : B.bdl.Cut),
    (A*B).dim * gap r (stripe e 0 (2*a) x) +
      2*a * gap (x.tensor w) Y ≤ 2*a*p ∧
    shift y a ⊓ shift 0 (2*a) ≤ stripe e 0 (2*a) w

lemma end_le [EvalRank] {Y : (A*B).bdl.Cut} {a M p : ℝ}
    (h : 0 ≤ a) (le : 2*a ≤ M)
    {r y} (ok : EndOK (e := e) Y a p r y) :
    (A*B).dim * beaconGap e.system r y a (stripe e 0 M Y) ≤ 2*a*p := by
  obtain ⟨x,w,bud,cap⟩ := ok
  refine le_trans ?_ ((add_le_add le_rfl (terminal e h le x w Y cap)).trans bud)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A*B).dim_pos.le
  unfold beaconGap
  rw [← e.system.gap_mul_left r _ (shift y (-a) ⊓ 0)]
  exact gap_triangle _ _ _

omit [Full R] in
lemma outer_le {a : ℝ} (h : 0 ≤ a)
    {r : e.system A} {l : e.system (A*B)}
    (top : r ≤ shift 0 (2*a)) (y : e.system B) (low : 0 ≤ l) :
    beaconGap e.system r y a l ≤ 2*a := by
  refine (gap_mono_left (e.system.mul_mono top inf_le_right) l).trans
    ((gap_anti_right low _).trans ?_)
  rw [LMS.shift_mul,LMS.mul_zero_zero,gap_shift_self,max_eq_left (by positivity),
    LMS.mass,one_mul]

variable {Ω : Type} {J : JensenTest Ω} {g : Gens e.system Ω}

lemma cylinder [NatTransferWorks.{0,0}] [EvalRank]
    (X : A.bdl.Cut) (Y : (A*B).bdl.Cut)
    (j : Joint J e.system g)
    {a} (harm : a ∈ J.h) (h : ∀ u, 0 ≤ a u)
    {r : Ω → e.system A} (rmark : Mark J e.system g r)
    (top : ∀ u, r u ≤ shift 0 (2*a u))
    (base : stripe e 0 (2*a J.center) X ≤ r J.center)
    {y : Ω → e.system B} (ymark : Mark J e.system g y)
    {c : ℝ} (gas : ∀ u, displacement 0 (y u) =
      gaussianReal 0 ((a u*c)^2).toNNReal)
    {p τ} (hp : 0 ≤ p) (τp : 0 ≤ τ)
    (access : ∀ᶠ u in J.source.ae,
      a u ≤ τ ∨ EndOK Y (a u) p (r u) (y u))
    {q} (ql : v.scalarLat B.bdl (-a J.center) ≤ q) (qu : q ≤ v.scalarLat _ (a J.center))
    (yq : chop 0 (y J.center) (a J.center) = e.pt q) :
    (A*B).dim * printGap e X Y (a J.center) q ≤
      2*a J.center*p + (A*B).dim*(2*τ) := by
  obtain ⟨m,b⟩ := Bornology.IsBounded.bddAbove (J.bounded harm)
  have le u : 2*a u ≤ 2*m := by gcongr; exact b ⟨_,rfl⟩
  let d := (A*B).dim
  have dp : 0 < d := (A*B).dim_pos
  let f u := d⁻¹ * (2*a u*p + d*(2*τ))
  have hf : f ∈ J.h := by
    simp only [f, mul_comm _ p]
    exact J.h.smul_mem _ (J.h.add_mem (J.h.smul_mem _ (J.h.smul_mem _ harm)) (J.const_mem _))
  rw [exact_gap e X Y (h _) (le _) ql qu yq, ← le_inv_mul_iff₀ dp]
  refine (gap_mono_left (e.system.mul_mono base le_rfl) _).trans
    (flare j rmark ymark harm h gas hf ?_)
  filter_upwards [access] with u near
  unfold f
  rw [le_inv_mul_iff₀ dp]
  have hu : 0 ≤ 2*a u := mul_nonneg (by norm_num) (h u)
  rcases near with small | ok
  · apply le_add_of_nonneg_of_le (mul_nonneg hu hp)
    apply mul_le_mul_of_nonneg_left _ dp.le
    apply (outer_le (h u) (top u) _ (stripe_pos e (hu.trans (le u)) Y)).trans
    gcongr
  · exact le_add_of_le_of_nonneg (end_le (h u) (le u) ok) (by positivity)

end Roll
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
