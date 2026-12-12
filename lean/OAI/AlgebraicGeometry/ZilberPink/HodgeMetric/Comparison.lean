module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.RealGauge
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SliceVariation

/-!
# Comparing Hodge metrics
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

namespace Reads

variable {P : Pairing n} {F : Filtration n} {D : GL n ℂ} (r : Reads P F D)

lemma frame {e} (h : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame P F e D.val) : Reads P F D := h.metric

include r

lemma apply (v : n → ℂ) : quad (D.val *ᵥ v) (P.H F) = ∑ i, ‖v i‖^2 := by
  rw [quad_move, star_eq_conjTranspose, r, quad_one]

lemma pull (x : n → ℂ) : quad x (P.H F) = ∑ i, ‖(D⁻¹.val *ᵥ x) i‖^2 := by
  rw [← r.apply,mulVec_mulVec,Units.mul_inv,one_mulVec]

lemma columns {S : Mat n} {K : ℝ} (k : 0 ≤ K)
    (c : ∀ i, quad (S.col i) (P.H F) ≤ K^2) :
    ‖D⁻¹.val * S‖ ≤ K := by
  rw [Matrix.norm_le_iff k]
  intro i j
  apply le_of_sq_le_sq _ k
  refine le_trans ?_ (c j)
  rw [r.pull]
  exact Finset.single_le_sum (f := fun i => ‖(D⁻¹.val *ᵥ S.col j) i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma col (i) : quad (D.val.col i) (P.H F) = 1 := by
  rw [← mulVec_single_one,r.apply, Finset.sum_eq_single i]
  · simp
  · intro j _ ne; simp [ne]
  · simp

lemma contrast {G : Filtration n} {S : GL n ℂ} (s : Reads P G S)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ell P F x ≤ ell P G x + c) :
    ‖(D⁻¹ * S).val‖ ≤ Real.exp c := by
  refine r.columns (by positivity) (fun i => le_trans ?_ (le_self_pow₀
    (Real.one_le_exp hc) (by decide)))
  rcases le_or_gt (quad (S.val.col i) (P.H F)) 0 with v|v
  · exact v.trans (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp v]
  simpa only [ell,s.col,Real.log_one,zero_add] using h (S.val.col i)

lemma isom {G} (hf : P.Positive F) {A : GL n ℂ} (a : P.Isom A.val) (e : G = push A.val F) :
    Reads P G (A*D) := by
  rw [Reads,e,Units.val_mul,conjTranspose_mul,mul_assoc _ A.valᴴ,
    ← mul_assoc _ A.val,mul_assoc D.valᴴ,hf.H_push a]
  exact r

end Reads

@[expose] def fee (V : PeriodVariation B n) (x : B.U.Mark) :=
  ell V.vine.pair (V.F x)

/-- Uniform log-length control between two markings. -/
@[expose] def Step (V : PeriodVariation B n) (x y : B.U.Mark) (c : ℝ) :=
  ∀ v, |fee V x v - fee V y v| ≤ c

namespace Step
variable {V : PeriodVariation B n} {x y z : B.U.Mark} {c d : ℝ}

lemma refl (V : PeriodVariation B n) (x) : Step V x x 0 := fun _ => by simp

lemma symm (h : Step V x y c) : Step V y x c :=
  fun v => (abs_sub_comm ..).trans_le (h v)

lemma trans (h : Step V x y c) (j : Step V y z d) : Step V x z (c + d) :=
  fun v => (abs_sub_le ..).trans (add_le_add (h v) (j v))

lemma nonneg (h : Step V x y c) : 0 ≤ c := (abs_nonneg _).trans (h 0)

lemma mono (h : Step V x y c) (l : c ≤ d) : Step V x y d :=
  fun v => (h v).trans l

private lemma contrast (h : Step V x y c)
    {D S : GL n ℂ} (r : Reads V.vine.pair (V.F x) D) (s : Reads V.vine.pair (V.F y) S) :
    ‖(D⁻¹ * S).val‖ ≤ Real.exp c :=
  r.contrast s h.nonneg (fun v => sub_le_iff_le_add'.mp ((le_abs_self _).trans (h v)))

lemma control (h : Step V x y c)
    {D S : GL n ℂ} (r : Reads V.vine.pair (V.F x) D) (s : Reads V.vine.pair (V.F y) S) :
    both (D⁻¹ * S) ≤ Real.exp c :=
  max_le (h.contrast r s) (by simpa using h.symm.contrast s r)

end Step
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
