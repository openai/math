module

public import OAI.AlgebraicGeometry.Langlands.Stability.Pigment
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-! Lifting a separable residue extension over copied coefficients. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Polynomial Metric
open scoped NNReal

variable {k L : Type} [Field k] [NormedField L] [IsUltrametricDist L]

lemma correct_fixed [CompleteSpace L] (f : L → L)
    (h : ∀ x y : L, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → dist (f x) (f y) ≤ dist x y ^ 2)
    {x : L} (hx : ‖x‖ ≤ 1) (hf : dist (f x) x < 1) :
    ∃ y : L, dist y x < 1 ∧ f y = y := by
  let r : ℝ≥0 := ⟨_,dist_nonneg (x := f x) (y := x)⟩
  have a : x ∈ closedBall x r := mem_closedBall_self r.coe_nonneg
  have b y (hy : y ∈ closedBall x r) : ‖y‖ ≤ 1 := by
    rw [← dist_zero_right]
    exact (dist_triangle_max y x 0).trans (max_le (hy.trans hf.le) (by rwa [dist_zero_right]))
  have m y z (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
      dist (f y) (f z) ≤ (r : ℝ) * dist y z := by
    apply (h _ _ (b y hy) (b z hz)).trans
    rw [sq]
    gcongr
    exact (dist_triangle_max _ x _).trans (max_le hy (by rw [dist_comm]; exact hz))
  have w : Set.MapsTo f (closedBall x r) (closedBall x r) := by
    intro y hy
    exact (dist_triangle_max _ (f x) _).trans (max_le
      ((m y x hy a).trans ((mul_le_of_le_one_left dist_nonneg hf.le).trans hy)) le_rfl)

  have c : ContractingWith r (w.restrict f _ _) :=
    ⟨hf, LipschitzWith.of_dist_le_mul fun y z => m y z y.property z.property⟩
  obtain ⟨y,hy,e,-⟩ := c.exists_fixedPoint' isClosed_closedBall.isComplete w a (edist_ne_top _ _)
  exact ⟨y,lt_of_le_of_lt hy hf,e⟩

lemma sep_poly {E : Type} [Field E] [Algebra k E]
    (p : ℕ) [Fact p.Prime] [CharP k p] (x : E) (hx : IsSeparable k x) :
    ∃ f : k[X], aeval (x ^ p) f = x := by
  let A := k⟮x^p⟯
  have : CharP A p := CharP.of_ringHom_of_ne_zero (algebraMap k A) p (Fact.out : p.Prime).ne_zero
  have sep : (minpoly A x).Separable := IsSeparable.tower_top A hx
  have one : (minpoly A x).natDegree = 1 := by
    rw [← sep.natSepDegree_eq_natDegree,
      minpoly.natSepDegree_eq_one_iff_pow_mem p]
    exact ⟨1, ⟨⟨_, mem_adjoin_simple_self k (x ^ p)⟩,by rw [pow_one]; rfl⟩⟩
  obtain ⟨y,hy⟩ := minpoly.natDegree_eq_one_iff.mp one
  have inA : x ∈ k⟮x^p⟯.toSubalgebra := by
    change x ∈ A
    rw [← hy]
    exact y.property
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (hx.isIntegral.pow p).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at inA
  exact inA


variable [Algebra k L] [Algebra k (Res L)] (h : Paint k L)
include h

lemma Paint.eval {x : L} {a : Res L} (hx : Lifts x a) (f : k[X]) :
    Lifts (aeval x f) (aeval a f) := by
  induction f using recOnHorner with
  | M0 => rw [map_zero,map_zero]; exact .zero
  | MC f c _ _ ih =>
    simp only [map_add,aeval_C]
    exact ih.add (h c)
  | MX f _ ih =>
    simp only [map_mul,aeval_X]
    exact ih.mul hx

lemma Paint.contract {x y : L} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (f : k[X]) :
    dist (aeval x f) (aeval y f) ≤ dist x y := by
  induction f using recOnHorner with
  | M0 => simp
  | MC f c _ _ ih => simpa using ih
  | MX f _ ih =>
    simp only [map_mul,aeval_X]
    apply (dist_triangle_max _ (aeval y f * x) _).trans
    rw [dist_eq_norm,← sub_mul,norm_mul,← dist_eq_norm,
      dist_eq_norm (aeval y f * x), ← mul_sub, norm_mul, ← dist_eq_norm]
    obtain ⟨a,ha⟩ := lifts_of_mem hy
    exact max_le ((mul_le_of_le_one_right dist_nonneg hx).trans ih)
      (mul_le_of_le_one_left dist_nonneg (h.eval ha f).le)

lemma Paint.sep_lift [CompleteSpace L] (p : ℕ) [Fact p.Prime] [CharP k p]
    {a : Res L} (ha : IsSeparable k a) :
    ∃ y : L, IsAlgebraic k y ∧ Lifts y a := by
  have hp := Fact.out (p := p.Prime)
  have : CharP L p := CharP.of_ringHom_of_ne_zero (algebraMap k L) p hp.ne_zero
  obtain ⟨f,hf⟩ := sep_poly p a ha
  obtain ⟨x,hx⟩ := exists_lift a
  let u (y : L) := aeval (y ^ p) f
  have g : dist (u x) x < 1 := by
    rw [dist_eq_norm]
    exact ((h.eval (hx.pow p) f).eq_iff hx).mp hf
  have c y z (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
      dist (u y) (u z) ≤ dist y z ^ 2 := by
    refine (h.contract (x := y ^ p) (y := z ^ p) ?_ ?_ f).trans ?_
    · simpa using pow_le_one₀ (norm_nonneg _) hy (n := p)
    · simpa using pow_le_one₀ (norm_nonneg _) hz (n := p)
    rw [dist_eq_norm, ← sub_pow_char, norm_pow, dist_eq_norm]
    refine pow_le_pow_of_le_one (norm_nonneg _) ?_ hp.two_le
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy (by simpa))
  obtain ⟨y,gy,e⟩ := correct_fixed u c hx.le g
  refine ⟨y, ⟨f.comp (X^p) - X, ?_, ?_⟩, hx.replace (by rwa [dist_comm,dist_eq_norm] at gy)⟩
  · intro w
    have := congrArg derivative w
    simp [derivative_comp,derivative_X_pow,CharP.cast_eq_zero] at this
  · simpa [aeval_comp,u,sub_eq_zero] using e

lemma Paint.rep [CompleteSpace L] (p : ℕ) [Fact p.Prime] [CharP k p]
    [Algebra.IsSeparable k (Res L)] :
    Represents (algebraicClosure k L) L := by
  let f := h.faint.alg
  apply f.rep.mpr
  intro a
  obtain ⟨y,e,w⟩ := h.sep_lift p (Algebra.IsSeparable.isSeparable k a)
  exact ⟨⟨y,mem_algebraicClosure_iff.mpr e⟩,(f.lifts _).unique w⟩

end OAI.AlgebraicGeometry.Langlands.Stability
