module

public import OAI.NumberTheory.Langlands.ProxReplication
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.OldTilts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCostAct
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.ProxTensor
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Proximal replication, point formulation

For a base point x, given compatible presentations as dyadic powers.
Assume centered Gaussian and **existence** of equal-root expressions
at every level. The roots then organize into a chain to which our
replication result applies. Only need neutrality at the base, as
a positive tensor power is neutral iff the original bundle is.

Non-dyadic orders: as long as the dyadic condition holds, one can
require also existence of equal roots in any additional presentations;
that property is independently preserved.

Also: compatibility with strong extension.
-/

@[expose] public noncomputable section

open ProbabilityTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Geometry.Langlands

set_option autoImplicit false

variable {R : Arith}

/-- Positive power presentation of a bundle. -/
inductive PowerOf (A : Row R.B) : Row R.B → Type where
  | self : PowerOf A A
  | tensor {B C} : PowerOf A B → PowerOf A C → PowerOf A (B * C)
  | iso {B C} : PowerOf A B → B.Iso C → PowerOf A C

namespace PowerOf
open scoped Ac

variable {A B : Row R.B}

private lemma degree_mul (p : PowerOf A B) :
    ∃ c : ℝ, 0 < c ∧ B.bdl.deg = c * A.bdl.deg := by
  induction p with
  | self => exact ⟨1, one_pos, (one_mul _).symm⟩
  | iso _ e ih =>
    obtain ⟨c, hc, h⟩ := ih
    exact ⟨_, hc, (R.deg_iso e.bdlObj).symm.trans h⟩
  | @tensor B C _ _ ib ic =>
    obtain ⟨b, hb, ib⟩ := ib
    obtain ⟨c, hc, ic⟩ := ic
    refine ⟨_, add_pos (mul_pos B.dim_pos hc) (mul_pos C.dim_pos hb),
      (R.deg_tensor B.bdl.obj C.bdl.obj).trans ?_⟩
    simp_rw [← Bundle.rank_eq_rk, Row.rank_bdl]
    unfold Bundle.deg at *
    rw [ib, ic]
    ring

private lemma degree_zero (p : PowerOf A B) : B.bdl.deg = 0 ↔ A.bdl.deg = 0 := by
  obtain ⟨c, hc, e⟩ := p.degree_mul
  rw [e, mul_eq_zero, or_iff_right hc.ne']

lemma neutral_base (p : PowerOf A B) (h : B.bdl.Neutral) : A.bdl.Neutral := by
  induction p with
  | self => exact h
  | iso _ e ih => exact ih (h.of_iso e.bdlObj)
  | @tensor B C p q _ ih =>
    have h0 := (p.tensor q).degree_zero.mp h.deg
    have hb : R.deg B.bdl.obj = 0 := p.degree_zero.mpr h0
    refine ih (Bundle.neutral_iff.mpr ⟨q.degree_zero.mpr h0, fun U ↦ ?_⟩)
    have hd : R.deg (B.bdl.obj ⊗ₒ U.obj) ≤ 0 :=
      (R.deg_range_of_monic ((R.exact_left B.bdl.obj).map_monic U.incl_monic)).ge.trans
        (h.obj.nonpos _)
    rw [R.deg_tensor, hb, zero_mul, add_zero, ← Bundle.rank_eq_rk] at hd
    exact nonpos_of_mul_nonpos_right hd B.rank_pos_bdl

lemma neutral [NeutralTensor R] (p : PowerOf A B) (h : A.bdl.Neutral) : B.bdl.Neutral := by
  induction p with
  | self => exact h
  | iso _ e ih => exact ih.of_iso e.symm.bdlObj
  | tensor _ _ ih jh => exact ih.tensor jh

variable [Ambient R]

def raise : {B : Row R.B} → PowerOf A B → R.generic A → R.generic B
  | _, self, x => x
  | _, iso p i, x => R.generic.act i (raise p x)
  | _, tensor p q, x => R.generic.mul (raise p x) (raise q x)

end PowerOf

variable [Ambient R]

lemma prox_neutral_l2 {A : R.Bundle} (h : A.Neutral) : A.degree.hn.L2 := by
  rw [(R.neutral_degree h).hn_eq_zero]
  exact (0 : Score2 A.Cut).l2

lemma PowerOf.raise_proxAt {A B : Row R.B} (p : PowerOf A B)
    (h : B.bdl.Neutral) {t : ℝ} (ht : 0 < t) (x : R.generic A) :
    p.raise (R.proxAt t x) = R.proxAt t (p.raise x) := by
  have hn := p.neutral_base h
  induction p with
  | self => simp [raise]
  | iso p i ih =>
    have hp := p.neutral hn
    rw [raise, raise, ih hp, R.proxAt_act (prox_neutral_l2 hp) (prox_neutral_l2 h) ht _
      (R.rowCost_act _)]
  | tensor p q ih jh =>
    have hp := p.neutral hn
    have hq := q.neutral hn
    rw [raise, raise, ih hp, jh hq, R.proxAt_mul (prox_neutral_l2 hp) (prox_neutral_l2 hq) ht]

variable {A : ℕ → Row R.B} (e : ∀ n, (A (n + 1) * A (n + 1)).Iso (A n))

/-- Dyadic tower; raising through n squarings. -/
def raise2 : ∀ n, R.generic (A n) → R.generic (A 0)
  | 0, x => x
  | n + 1, x => raise2 n (R.generic.act (e n) (R.generic.mul x x))

private lemma raise2_injective (n : ℕ) : Function.Injective (raise2 e n) := by
  induction n with
  | zero => intro x y h; simpa [raise2] using h
  | succ n ih =>
    intro x y h
    rw [raise2, raise2] at h
    have he := R.generic.act_injective _ (ih h)
    have hs := R.generic.dist_mul_sq_of_pure x y x y
    rw [he, dist_self] at hs
    apply dist_eq_zero.mp
    nlinarith [sq_nonneg (Ranked.rk x - Ranked.rk y)]

structure Repeats (x : R.generic (A 0)) : Prop where
  centered : Ranked.rk x = 0
  gaussian : IsGaussian (displacement 0 x)
  roots : ∀ n, x ∈ Set.range (raise2 e n)

variable {e}

private lemma convolution : R.generic.Convolution :=
  (LMS.convolutionAPI _).mpr inferInstance

lemma repeats_iff {x : R.generic (A 0)} :
    Repeats e x ↔ ∃ y, R.generic.IsReplicated e y ∧ y 0 = x := by
  constructor
  · intro hx
    choose y hy using hx.roots
    have h0 : y 0 = x := by simpa [raise2] using hy 0
    have hs : R.generic.IsSquare e y := by
      intro n
      apply raise2_injective e n
      rw [hy, ← raise2, hy]
    refine ⟨y, hs.replicated convolution ?_ (h0.symm ▸ hx.gaussian), h0⟩
    intro n
    induction n with
    | zero => rw [h0]; exact hx.centered
    | succ n ih =>
      rw [← hs n, LMS.rk_act, LMS.rk_mul] at ih
      linarith
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy.rk _, hy.gaussian _, fun n ↦ ⟨y n, ?_⟩⟩
    induction n with
    | zero => rw [raise2]
    | succ n ih => rw [raise2, hy.square n, ih]

theorem Repeats.proxAt {x : R.generic (A 0)} (hx : Repeats e x)
    (h : (A 0).bdl.Neutral) {t : ℝ} (ht : 0 < t) : Repeats e (R.proxAt t x) := by
  obtain ⟨y, hy, rfl⟩ := repeats_iff.mp hx
  refine repeats_iff.mpr ⟨_, hy.proxAt convolution ?_ (fun _ ↦ R.rowCost_act _) ht, rfl⟩
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ((PowerOf.self.tensor .self).iso (e n)).neutral_base ih

/-- Also collect the main properties on a neutral row, probability units. -/
structure ProxLaw {B : Row R.B} (t : ℝ) (x y : R.generic B) : Prop extends
    IsProxSupport R.rowCost t x y where
  cuts (s : ℝ) (a : B.bdl.Cut)
    (ha : a = (B.toScore y).ge s ∨ a = (B.toScore y).gt s) :
    let z := B.ofScore (.ind a)
    R.rowCost z = ↑((pairing x z - pairing y z) / t : ℝ)
  mean : Ranked.rk y = Ranked.rk x

theorem proxLaw {B : Row R.B} (h : B.bdl.Neutral) {t : ℝ} (ht : 0 < t) (x : R.generic B) :
    ProxLaw t x (R.proxAt t x) where
  toIsProxSupport := R.isProxSupport (prox_neutral_l2 h) ht x
  mean := R.rk_proxAt h ht.le x
  cuts s a ha := by
    intro z
    let y := R.proxAt t x
    have he := B.bdl.degree.isCutProx (prox_neutral_l2 h) ht (B.toScore x)
    have ee : B.bdl.degree.cost (B.toScore z) =
        ↑((pairing (B.toScore x) (B.toScore z) - pairing (B.toScore y) (B.toScore z)) / t : ℝ) := by
      rcases ha with rfl|rfl
      · exact he.eq_ge s
      · exact he.eq_gt s
    rw [rowCost, ee, ← EReal.coe_mul, Row.pairing_toScore, Row.pairing_toScore,
      ← mul_sub, mul_div_assoc, inv_mul_cancel_left₀ B.dim_ne_zero]

variable {S : Arith} [Ambient S]

/-- Compatibility with strong extension:
on finite step, time 1, this is the old-tilts theorem.
Extend by continuity, then scale. -/
theorem Map.Strong.proxAt_map {m : Map R S} (hm : m.Strong)
    {B : R.Bundle} (h : B.Neutral) {t : ℝ} (ht : 0 < t) (x : Score2 B.Cut) :
    (m.bundle B).degree.proxAt t ((m.cutRank B).mapScore2 x) =
      (m.cutRank B).mapScore2 (B.degree.proxAt t x) := by
  have i := prox_neutral_l2 h
  have j := prox_neutral_l2 ((hm.neutral_iff B).mpr h)
  have c := (m.cutRank B).continuous_mapScore2
  have sc (y : Score2 B.Cut) (a : ℝ) : (m.cutRank B).mapScore2 (y.scale a) =
      ((m.cutRank B).mapScore2 y).scale a :=
    Score2.toScore_injective (by simp)
  rw [Degree.proxAt_from_one _ j ht, Degree.proxAt_from_one _ i ht, sc, ← sc]
  apply congrArg (fun y : Score2 (m.bundle B).Cut => y.scale t)
  refine congrFun (Continuous.ext_on Score2.dense_finiteStep
    (((m.bundle B).degree.lipschitz_proxAt j one_pos).continuous.comp c)
    (c.comp (B.degree.lipschitz_proxAt i one_pos).continuous) ?_) (x.scale t⁻¹)
  intro z hz
  apply Score2.toScore_injective
  simp only [Function.comp_apply, Degree.toScore_proxAt_one _ j,
    RankHom.toScore_mapScore2, Degree.toScore_proxAt_one _ i]
  have e := hm.hn_tilt B (fs := [z.toScore]) (by simpa using hz)
  rwa [List.map_cons, List.map_nil, Bundle.tilt_cons, Bundle.tilt_cons,
    Bundle.tilt_nil, Bundle.tilt_nil] at e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
