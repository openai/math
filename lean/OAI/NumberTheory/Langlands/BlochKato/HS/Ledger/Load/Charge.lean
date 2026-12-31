module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Quiet
public import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope
public import OAI.NumberTheory.Langlands.PairInd

/-!
# Untaxed case

The error ledger prices grid load by surplus at the first prox center,
plus the second prox speed correction. We establish the local hypotheses
and variation formulas for moving thresholds in either center.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Load

open scoped NNReal
open _root_.Filter Topology

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [NormedAddCommGroup H] (R : Load L H)

def pack (x : Score2 L) : Pack L H := ⟨R,0,0,by simp,x⟩

def σ := above R.pair R.c R.a R.b
def z := R.F.prox 1

lemma ap : (0:ℝ) < R.a := R.apos
lemma bp : (0:ℝ) < R.b := R.bpos
lemma ab : (0:ℝ) < R.a*R.b := mul_pos R.ap R.bp

lemma σ_nonneg (x) : 0 ≤ R.σ x :=
  sub_nonneg.mpr ((le_div_iff₀' R.ab).mpr (R.valid.reserve R.ap R.bp x))

lemma continuous_σ : Continuous R.σ :=
  ((((R.F.continuous_M one_pos).sub
    ((R.pair.h.continuous_M R.ap).const_mul _)).sub
    ((R.pair.v.continuous_M R.bp).const_mul _)).div_const _).sub continuous_const

lemma τ_zero (x) : (R.pack x).τ = 0 := by simp [Pack.τ,pack]
lemma rate (x) (ρ) : (R.pack x).k ρ = 1 + ρ := by
  ext
  rw [Pack.k_eq, R.τ_zero]
  simp


lemma obj (x z) : (R.pack x).obj z = R.F z - dist x z ^ 2 / 2 := by
  rw [Pack.obj_apply, R.τ_zero, Guard.obj, zero_mul, zero_div, sub_zero]
  rfl

lemma base_le (x) {z} (hz : z ∈ R.F.dom) :
    R.F z - dist x z ^ 2 / 2 ≤ R.F.M 1 x := by
  simpa using R.F.le_M one_pos x hz

lemma base (x) : R.F.M 1 x = (R.pack x).obj (R.z x) := by
  rw [obj,R.F.M_eq one_pos,mul_one]; rfl

/-- Price for quiet grids at cell stride δ. -/
def price (ρ : ℝ≥0) (x y) (δ : ℝ) :=
  2 * R.σ x + ((R.pack x).speed ρ y +
    (1 + ρ + ρ) * (δ * √(rk (⊤:L))))^2 / ((R.a:ℝ)*R.b)

private lemma side (g : Concave (Score2 L)) {a : ℝ} (ha : 0 < a) (x z) :
    Guard.side g a 0 x z (g.prox a x) = a * g.M a x := by
  rw [Guard.side, zero_mul,sub_zero,g.M_eq ha]
  field_simp

section Price

variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

lemma peak (x y) : (R.pack x).z 0 y = R.z x := by
  refine (R.F.prox_eq_of_best one_pos x ((R.pack x).mem 0 y) (fun w hw => ?_)).symm
  simpa only [R.obj,NNReal.coe_zero,zero_mul,zero_div,sub_zero,mul_one] using
    (R.pack x).optimum 0 y hw


lemma quiet_pay (ρ : ℝ≥0) (x y) {δ} (hd : 0 < δ) :
    Stair.Budget (Moving.Quiet ((R.pack x).A ρ y) δ) R.d (R.price ρ x y δ) := by
  intro n C s hs h
  have c := (R.pack x).quiet hd C hs h
  have mem : C.point s ∈ R.F.dom :=
    (R.point_regular C c.cuts hs).choose_spec.mem
  have b := Pack.budget c
    (R.pair.h.prox_mem R.ap x) (R.pair.v.prox_mem R.bp x)
  dsimp only at b
  rw [Guard.joint,τ_zero,Pack.fee,rate] at b
  change (R.a:ℝ)*R.b*(R.c + pathEnergy R.d C / 2 - 0*_ - 0*_ + 0*0*_) ≤
    R.F (C.point s) - 0*_ - dist x (C.point s) ^ 2 / 2 -
      Guard.side R.pair.h R.a 0 x _ (R.pair.h.prox R.a x) -
      Guard.side R.pair.v R.b 0 x _ (R.pair.v.prox R.b x) + _ at b
  rw [side _ R.ap,side _ R.bp,NNReal.coe_add,NNReal.coe_one] at b
  unfold price σ above DegreePair.surplus
  apply (mul_le_mul_iff_right₀ R.ab).mp
  rw [mul_add, mul_div_cancel₀ _ R.ab.ne', mul_left_comm _ 2, mul_sub,
    mul_div_cancel₀ _ R.ab.ne']
  have g := R.base_le x mem
  unfold F at g b
  linarith only [g,b]


lemma loc [InnerProductSpace ℝ H] [CompleteSpace H] (ρ : ℝ≥0)
    {x y : Score2 L} (hx : x.Bounded) (hy : y.Bounded) :
    Moving.Local R.d ((R.pack x).A ρ y) ((R.pack x).z ρ y) (R.price ρ x y) where
  ready := (R.pack x).ready hx ρ y hy
  win t := by
    rw [Pack.z,Degree.hn2_eq _ ((R.pack x).Al2 ρ y)]
    exact win _ t
  mean := Axial.mean ((R.pack x).Al2 ρ y)
  budget _ hd := quiet_pay R ρ x y hd

end Price

private lemma cut (ρ : ℝ≥0) (x y) (i) :
    ((R.pack x).A ρ y) i = (↑((1 + (ρ:ℝ))⁻¹) : EReal) * R.D i +
    ↑((1 + (ρ:ℝ))⁻¹ * (x.pair (.ind i) + ρ * y.pair (.ind i))) := by
  rw [Pack.A, rate]
  change (Augment R.D x y ρ _) i = _
  rw [Augment, Degree.smul_apply, Degree.add_apply, Degree.add_apply,
    Score.degree_apply x.l2.l1, Score.degree_apply (y.scale ρ).l2.l1,
    Score2.toScore_scale, Score.scale_pair _ _ ρ.coe_nonneg,
    add_assoc, ← EReal.coe_add,
    EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _),
    NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, EReal.coe_mul]


private lemma move {n} (C : FlagChain L n) {s t} (hs : Antitone s) (ht : Antitone t) (j) :
    ∑ i, (t i - s i) * rk (RankIcc.cut (C.le i) j) =
      (C.point t).pair (.ind j) - (C.point s).pair (.ind j) := by
  change _ = (C.point t).pair (Score2.ind j) - (C.point s).pair (Score2.ind j)
  rw [C.pair_point_left _ ht, C.pair_point_left _ hs]
  simp [sub_mul,Finset.sum_sub_distrib]

lemma first_varies : Moving.Varies 1 (fun x => (R.pack x).A 0 0) := by
  intro n C s t hs ht i
  rw [move C hs ht, cut, cut, add_assoc, ← EReal.coe_add, NNReal.coe_zero]
  congr 2
  ring

lemma second_varies (ρ : ℝ≥0) (x) :
    Moving.Varies ((ρ:ℝ)/(1+ρ)) ((R.pack x).A ρ) := by
  intro n C s t hs ht i
  rw [move C hs ht, cut, cut, add_assoc, ← EReal.coe_add]
  congr 2
  ring

