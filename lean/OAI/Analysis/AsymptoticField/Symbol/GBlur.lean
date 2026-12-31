module

public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import OAI.Analysis.Calculus.JetBounds.Mollify
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Saturation

/-!
# High-accuracy Gevrey filtering (Paper III RZ.n)

A local regularization by a linear combination of dilated compact
mollifiers, giving Gevrey-2 bounds through all orders.

Use coordinates normalized to blur radius 1. At any fixed order k + 1
of cancellation use copies of a bump at radii proportional to
j/(k + 1), for j = 1, ..., k + 1. More precisely, request that the error
be exactly an average of order k + 1 finite differences; this defines
the combination, and we estimate the combinations directly by
induction, no explicit binomial formula required.

If the input, bounded measurable, represents a regular Col symbol
on a larger scale, each difference gains the radius ratio. Saturate:
achieve rapid error, hence again represent the symbol.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section
namespace Symbol.GBlur

open _root_.MeasureTheory Module Set Metric

/-- Forward differences with opposite sign. -/
def diff {E F : Type} [Add E] [Sub F] (f : E → F) (h : E) : ℕ → E → F
  | 0 => f
  | k + 1 => fun x => diff f h k x - diff f h k (x + h)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Blur receipt in normalized coordinates. -/
public structure Blur (r A : ℝ) (f g : E → ℝ) : Prop where
  jets k x : JetBoundAt k 2 r g x A
  fix {x c} : (∀ z, ‖z‖ ≤ 1 → f (x + z) = c) → g x = c
  echo {x y} : (∀ z, ‖z‖ ≤ 1 → f (x + z) = f (y + z)) → g x = g y

section Raw

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]

variable (e : E ≃L[ℝ] G)

/-- The desired error, with optional offset (a) in the step direction.
Use mollification in Euclidean coordinates. -/
def tail (d : ℝ) (f : E → ℝ) (k : ℕ) (a : ℝ) (x : E) :=
  mollify d (fun t => diff f (e.symm t) k (x + a • e.symm t)) 0

def filter (d : ℝ) (f : E → ℝ) (k : ℕ) (x : E) :=
  f x - tail e d f k 0 x

/-- Passband control as the differencing depth increases.
Also pay for the displaced errors: positive offset means
they already are smooth. -/
lemma prices [MeasurableSpace E] [BorelSpace E] {d A r : ℝ}
    (hd : 0 < d) (hr : ‖e.toContinuousLinearMap‖ * r ≤ d / 16384)
    {f : E → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ A) (n k : ℕ) (x : E) :
    let B := 2 ^ k * (36 * 4 ^ finrank ℝ G * A)
    JetBoundAt n 2 r (filter e d f k) x B ∧
    ∀ a, 1 ≤ a → JetBoundAt n 2 r (tail e d f k a) x B := by
  have loc {p : G → E} (hp : Continuous p) : LocallyIntegrable (f ∘ p) volume :=
    (locallyIntegrable_const A).mono (hf.comp hp.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (hb _).trans (le_abs_self _))
  have integrable (k) {p : G → E} (hp : Continuous p) :
      LocallyIntegrable (fun t => diff f (e.symm t) k (p t)) volume := by
    induction k generalizing p with
    | zero => simp only [diff]; exact loc hp
    | succ k ih =>
      simp only [diff]
      exact (ih hp).sub (ih (hp.add e.symm.continuous))
  dsimp only
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    constructor
    · have := (norm_nonneg _).trans (hb x)
      unfold filter
      simp only [tail, diff, zero_smul, add_zero, mollify_const, sub_self]
      exact JetBoundAt.zero.weaken (by positivity)
    · intro a ha
      have eq : tail e d f 0 a = mollify (a * d) (f ∘ e.symm) ∘ e := by
        funext y
        simp only [tail, diff, mollify, Function.comp_apply, zero_add, map_add, map_smul,
          ContinuousLinearEquiv.symm_apply_apply, mul_smul]
      rw [eq]
      exact (jetOn_mollify_bounded (by positivity) (loc e.symm.continuous) (fun _ => hb _)
        _ trivial).precomp e.toContinuousLinearMap
          (hr.trans (by gcongr; exact le_mul_of_one_le_left hd.le ha))
  | succ k ih =>
    have step (a) : tail e d f (k + 1) a =
        fun y => tail e d f k a y - tail e d f k (a + 1) y := by
      funext y
      simp only [tail, diff, add_smul, one_smul, ← add_assoc]
      exact congrFun (mollify_sub_eq hd (integrable k (by fun_prop))
        (integrable k (by fun_prop))) 0
    have offset : filter e d f (k + 1) =
        fun y => filter e d f k y + tail e d f k 1 y := by
      funext y
      unfold filter
      simp only [step, zero_add]
      exact sub_sub_eq_add_sub _ _ _ |>.trans (add_sub_right_comm _ _ _)
    rw [offset, pow_succ', mul_assoc, two_mul]
    refine ⟨ih.1.add (ih.2 _ le_rfl), fun a ha => ?_⟩
    rw [step]
    exact (ih.2 _ ha).sub (ih.2 _ (ha.trans (le_add_of_nonneg_right zero_le_one)))

lemma diff_echo {f g : E → ℝ} {x y h : E} {k : ℕ}
    (a : ∀ j : ℕ, j ≤ k → f (x + (j : ℝ) • h) = g (y + (j : ℝ) • h)) :
    diff f h k x = diff g h k y := by
  induction k generalizing x y with
  | zero => simpa [diff] using a 0 le_rfl
  | succ k ih =>
    simp only [diff]
    rw [ih (fun _ hj => a _ (hj.trans (Nat.le_succ _)))]
    refine congrArg (_ - ·) (ih fun j hj => ?_)
    simpa [Nat.cast_add, add_smul, ← add_assoc] using a (1 + j) (by omega)

include e in
lemma fixed_level [MeasurableSpace E] [BorelSpace E] (k : ℕ) :
    ∃ C : ℝ, ∃ r₀ > 0, ∀ r : ℝ, r ≤ r₀ → ∀ f : E → ℝ, Measurable f →
    ∀ A, (∀ x, ‖f x‖ ≤ A) → ∀ B, C * A ≤ B →
    ∃ g, Blur r B f g ∧
      ∀ x b, (∀ h, ‖h‖ ≤ 1 → ‖diff f h (k + 1) x‖ ≤ b) → ‖g x - f x‖ ≤ b := by
  let U := e.symm.toContinuousLinearMap
  let T := e.toContinuousLinearMap
  let d := ((k + 1) * (‖U‖ + 1))⁻¹
  have hd : 0 < d := by unfold d; positivity
  have small {t} (ht : t ∈ closedBall (0 : G) d) :
      (k + 1 : ℝ) * ‖e.symm t‖ ≤ 1 := by
    rw [mem_closedBall_zero_iff] at ht
    calc
      _ ≤ (k + 1 : ℝ) * (‖U‖ * ‖t‖) :=
        mul_le_mul_of_nonneg_left (U.le_opNorm _) (by positivity)
      _ ≤ (k + 1 : ℝ) * ((‖U‖ + 1) * d) := by gcongr; simp
      _ = 1 := (mul_assoc ..).symm.trans (mul_inv_cancel₀ (by positivity))
  have echo {f g : E → ℝ} {x y} (h : ∀ z, ‖z‖ ≤ 1 → f (x + z) = g (y + z)) :
      filter e d f (k + 1) x = filter e d g (k + 1) y := by
    unfold filter tail
    simp only [zero_smul, add_zero]
    refine congrArg₂ (· - ·) (by simpa using h 0 (by simp)) (mollify_congr hd.le ?_)
    exact fun _ ht => diff_echo fun j hj => h _ (by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (norm_nonneg _)).trans (small ht))
  refine ⟨2 ^ (k + 1) * (36 * 4 ^ finrank ℝ G), d / 16384 / (‖T‖ + 1), by positivity, ?_⟩
  intro r hr f hf A hb B hB
  have cost : ‖T‖ * r ≤ d / 16384 := by
    refine (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
    simp
  rw [mul_assoc] at hB
  refine ⟨filter e d f (k + 1), ⟨fun n x =>
    (prices e hd cost hf hb n _ x).1.weaken hB, ?_, echo⟩, ?_⟩
  · intro x c hx
    have van (h : E) (n) : diff (fun _ => c) h (n + 1) = fun _ => 0 := by
      induction n with
      | zero => simp [diff]
      | succ n ih =>
        rw [diff, ih]
        simp
    rw [echo (g := fun _ => c) (y := x) hx]
    simp [filter, tail, van, mollify_const]
  · intro x b h
    rw [filter, sub_right_comm, sub_self, zero_sub, norm_neg]
    simp only [tail, zero_smul, add_zero]
    exact norm_mollify_le hd.le fun _ ht => h _ <|
      (le_mul_of_one_le_left (norm_nonneg _) (by simp)).trans (small ht)

end Raw

/-! ## Col accuracy and saturation -/

open Real (exp)

variable [Scale] {X : Type} [Model X (fun _ => E)] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)]

lemma diff_small {f : X → 𝓡} {A R : ℝ} (reg : Regular f)
    (j : ∀ x, JetBound {v | ‖v‖ ≤ exp R} f x A)
    {h : X} (hh : ‖h‖ ≤ 1) (k : ℕ) (x : X) :
    ‖diff f h k x‖ ≤ A / (exp R) ^ k := by
  suffices Regular (diff f h k) ∧ ∀ x, JetBound {v | ‖v‖ ≤ exp R} (diff f h k) x (A / (exp R) ^ k)
    from (this.2 x).norm
  induction k with
  | zero => simpa [diff] using And.intro reg j
  | succ k ih =>
    rw [diff, pow_succ, ← div_div]
    refine ⟨ih.1.sub (ih.1.comp (RegularOn.id.add (.const _)) (mapsTo_univ _ _)), fun y => ?_⟩
    have fits : ‖cpowN R • h‖ ≤ exp R := by
      rw [norm_smul, norm_cpowN]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hh
    simpa only [norm_cpowN, neg_sub] using
      (ih.1.translate_jetNorm (x := y) isOpen_univ (fun _ _ => trivial) (fun _ _ => ih.2 _)
        (cpowN_pos R).ne' fits).neg

lemma diff_represents {f : X → 𝓡} {f₀} (rep : RepOn f₀ f univ) {h₀} {h : X}
    (step : Represents h₀ h) (k : ℕ) :
    RepOn (fun i => diff (f₀ i) (h₀ i) k) (diff f h k) univ := by
  induction k with
  | zero => simpa [diff] using rep
  | succ k ih =>
    simp only [diff]
    exact fun _ _ _ r => (ih trivial r).sub (ih trivial (r.add step))

lemma tame_blur {ε a : ℝ} {f g : RepresentativeSequence (E → ℝ)}
    (blur : Ev i, Blur (scalePower ε i)⁻¹ (scalePower ε i * scalePower a i) (f i) (g i))
    (x) : TameAt g x := by
  have p := polyGrowth_scalePower ε
  refine ⟨fun k => blur.mono (fun _ b => (b.jets k _).smooth), fun k => ?_⟩
  have pref := (p.mul (polyGrowth_scalePower a)).mul (.const ((k.factorial : ℝ) ^ max (1 : ℝ) 2))
  apply (pref.mul (PolyGrowth.pow p k)).mono
  filter_upwards [blur] with i b
  refine ((b.jets k (x i)).iter_le (inv_pos.mpr (scalePower_pos ..)) le_rfl).trans ?_
  rw [inv_pow, div_inv_eq_mul]
  exact le_abs_self _

/-- Preserve as a smooth representative; arbitrary power slack. -/
public theorem blur [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f : X → 𝓡} {R A a ε : ℝ} (pos : 0 < R)
    (reg : Regular f) (jets : ∀ x, JetBound {v | ‖v‖ ≤ exp R} f x A)
    {f₀} (rep : RepOn f₀ f univ)
    (input : Ev i, Measurable (f₀ i) ∧ ∀ x, ‖f₀ i x‖ ≤ scalePower a i)
    (hε : 0 < ε) :
    ∃ g, SMRep g f ∧
      Ev i, Blur (scalePower ε i)⁻¹ (scalePower ε i * scalePower a i) (f₀ i) (g i) := by
  let bill i := Blur (scalePower ε i)⁻¹ (scalePower ε i * scalePower a i) (f₀ i)
  let P (m : ℕ) (g : RepresentativeSequence (E → ℝ)) := (Ev i, bill i (g i)) ∧
    ∀ x : RepresentativeSequence E, PolyGrowth x → Ev i, ‖g i (x i) - f₀ i (x i)‖ ≤ scalePower (-m) i
  suffices ∃ g, ∀ m, P m g by
    obtain ⟨g, hg⟩ := this
    refine ⟨g, ⟨fun x _ _ _ => tame_blur (hg 0).1 x, ?_⟩, (hg 0).1⟩
    intro x _ _ r
    refine (rep trivial r).congr_rapid (rapid_iff_le_scalePower.mpr fun b => ?_)
    obtain ⟨m, hm⟩ := exists_nat_gt (-b)
    exact ((hg m).2 x r.poly).mono fun _ t =>
      t.trans (scalePower_mono (neg_le.mp hm.le) _)
  apply saturation_antitone
  · intro m; unfold P; ns_closed
  · exact fun _ _ le _ h => ⟨h.1, fun x p => (h.2 x p).mono fun _ t =>
      t.trans (scalePower_mono (neg_le_neg (Nat.cast_le.mpr le)) _)⟩

  -- Accuracy N^{-m} via k + 1 differences, k fixed.
  intro m
  have one := Real.one_lt_exp_iff.mpr pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (A / exp (-m)) one
  have accuracy : A / (exp R) ^ (k + 1) < exp (-m) := by
    rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ (Real.exp_pos _)]
    exact hk.trans_le (pow_le_pow_right₀ one.le (Nat.le_succ _))
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  obtain ⟨C, r, hr, level⟩ := fixed_level e k
  have make : Ev i, ∃ g, bill i g ∧ ∀ x b,
      (∀ h, ‖h‖ ≤ 1 → ‖diff (f₀ i) h (k + 1) x‖ ≤ b) → ‖g x - f₀ i x‖ ≤ b := by
    filter_upwards [holds_le_scalePower hε r⁻¹, holds_le_scalePower hε C, input] with i s t a
    exact level _ ((inv_le_comm₀ (scalePower_pos ..) hr).mpr s) _ a.1 _ a.2 _
      (mul_le_mul_of_nonneg_right t (scalePower_pos ..).le)
  obtain ⟨g, hg⟩ := holds_exists.mp make
  refine ⟨g, hg.mono (fun _ h => h.1), fun x₀ p => ?_⟩
  suffices Ev i, ∀ h, ‖h‖ ≤ 1 → ‖diff (f₀ i) h (k + 1) (x₀ i)‖ ≤ scalePower (-m) i by
    filter_upwards [hg, this] with i s t using s.2 _ _ t

  -- Check on arbitrary sequences of steps: simply pass to Col.
  nonstandard
  intro h₀ hh
  have le : Ev i, ‖h₀ i‖ ≤ ‖(1 : ℝ)‖ := by simpa
  obtain ⟨h, rh⟩ := (poly_iff_represents (X := X)).mp ((PolyGrowth.const 1).mono le)
  obtain ⟨x, rx⟩ := (poly_iff_represents (X := X)).mp p
  have hn : ‖h‖ ≤ 1 := (rh.norm_le_norm_of_ev Represents.one le).trans_eq norm_one
  exact ((diff_represents rep rh (k + 1) trivial rx).eventually_lt
    ((diff_small reg jets hn (k + 1) x).trans_lt accuracy)).mono fun _ t => t.le

end Symbol.GBlur


/-! ## Rapid mesh sampling for constructing measurable inputs -/

@[expose] public section
namespace Symbol.GBlur

open TopologicalSpace Set

variable [Scale]
variable {E : Type} [NormedAddCommGroup E] [SeparableSpace E]

theorem index_exists (i : ℕ) (x : E) : ∃ n, dist x (denseSeq E n) < scalePower (-Scale.n i) i :=
  (denseRange_denseSeq E).exists_dist_lt x (scalePower_pos _ _)

def slot (i : ℕ) (x : E) := Nat.find (index_exists i x)

@[fun_prop] theorem slot_measurable [MeasurableSpace E] [OpensMeasurableSpace E]
    (i) : Measurable (slot i (E := E)) :=
  measurable_find (index_exists i) fun _ => Metric.isOpen_ball.measurableSet

def sample (i : ℕ) (x : E) := denseSeq E (slot i x)

theorem sample_close (b) : Ev i, ∀ x : E, ‖sample i x - x‖ ≤ scalePower b i :=
  (Scale.huge (-b)).mono fun i hi x => by
    rw [← dist_eq_norm, dist_comm]
    exact (Nat.find_spec (index_exists i x)).le.trans
      (scalePower_mono ((neg_le_neg hi).trans_eq (neg_neg _)) i)

theorem sample_represents {X : Type} [Model X (fun _ => E)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedSpace ℝ E] [ModelNorm X (fun _ => E)]
    {x₀} {x : X} (hx : Represents x₀ x) : Represents (fun i => sample i (x₀ i)) x :=
  hx.congr_rapid (rapid_iff_le_scalePower.mpr fun b => (sample_close (E := E) b).mono fun _ h => h _)

/-- Make bounded measurable representatives, with an optional exterior cut.
For each i prescribe a default value and a measurable window, verified in Col. -/
theorem bounded_represents [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : Type} [Model X (fun _ => E)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [ModelNorm X (fun _ => E)]
    {f : X → 𝓡} {a : ℝ} (hf : NearlyInternal f) (hb : ∀ x, ‖f x‖ < Real.exp a)
    {d₀} {d : 𝓡} (deflt : Represents d₀ d) (ok : ∀ i, ‖d₀ i‖ ≤ scalePower a i)
    (window : ℕ → Set E) (hm : ∀ i, MeasurableSet (window i))
    (cuts : ∀ x₀ x, Represents x₀ x → f x ≠ d → Ev i, x₀ i ∈ window i) :
    ∃ g, RepOn g f univ ∧ ∀ i, Measurable (g i) ∧
      (∀ x, ‖g i x‖ ≤ scalePower a i) ∧ ∀ x, g i x ≠ d₀ i → x ∈ window i := by
  classical
  obtain ⟨g, r⟩ := hf
  let h i x := g i (sample i x)
  refine ⟨fun i x => if x ∈ window i ∧ ‖h i x‖ < scalePower a i then h i x else d₀ i, ?_, ?_⟩
  · intro x₀ x _ rx
    by_cases e : Ev i, x₀ i ∈ window i
    · have b : Represents (fun i => h i (x₀ i)) (f x) := r trivial (sample_represents rx)
      exact b.congr ((e.and (b.eventually_lt (hb x))).mono fun _ a => (ite_eq_left a).symm)
    · have eq : f x = d := of_not_not fun ne => e (cuts x₀ x rx ne)
      rw [eq]
      exact deflt.congr ((holds_not.mpr e).mono fun _ n => (ite_eq_right (mt And.left n)).symm)
  · intro i
    have m : Measurable (h i) :=
      (measurable_of_countable (g i ∘ denseSeq E)).comp (slot_measurable i)
    refine ⟨m.ite ((hm i).inter (measurableSet_lt m.norm measurable_const)) measurable_const,
      fun x => ?_, fun x ne => of_not_not fun n => ne (ite_eq_right (mt And.left n))⟩
    dsimp only
    split
    · rename_i h; exact h.2.le
    · exact ok _

end Symbol.GBlur

end

end

end OAI.Analysis.AsymptoticField
