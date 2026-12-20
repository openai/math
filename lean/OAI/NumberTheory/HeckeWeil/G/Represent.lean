module
public import OAI.NumberTheory.HeckeWeil.AR.EvalRegister
public import Mathlib.Analysis.Convex.KreinMilman
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Mean
public import OAI.NumberTheory.HeckeWeil.T.Cloud.Support

/-!
# A full-support representing law

In a Hausdorff locally convex space:
Represent a point of a compact set by extreme points (more precisely,
points in a compactum mapping onto at least the extreme points).
Continuous affine tests are integrated exactly. We reuse the separation
argument for thermal clouds, here with *trivial* action.
Every test attains its maximum already at an extreme point: the maximum
set is compact and extreme, so apply the Krein–Milman lemma. Thus even
convexity of the original set isn't needed here.

We return the support of the representing Radon probability, packaged
as an evaluation space.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Means

open AR MeasureTheory Set

universe u

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {K : Set E}

/-- Continuous affine test. -/
structure Test (f : K → ℝ) : Prop where
  continuous : Continuous f
  affine (x y z : K) {a b : ℝ} : 0 < a → 0 < b → a + b = 1 →
    a • x.val + b • y.val = z.val → f z = a * f x + b * f y

namespace Test

variable {f g : K → ℝ}

lemma const (c : ℝ) : Test (fun _ : K => c) :=
  ⟨continuous_const, fun _ _ _ _ _ _ _ e _ => by rw [← add_mul, e, one_mul]⟩

lemma add (h : Test f) (k : Test g) : Test (fun x => f x + g x) :=
  ⟨h.continuous.add k.continuous, fun x y z _ _ ha hb e p => by
    rw [h.affine x y z ha hb e p, k.affine x y z ha hb e p]
    ring⟩

lemma neg (h : Test f) : Test (fun x => -(f x)) :=
  ⟨h.continuous.neg, fun x y z _ _ ha hb e p => by rw [h.affine x y z ha hb e p]; ring⟩

lemma sub (h : Test f) (k : Test g) : Test (fun x => f x - g x) := h.add k.neg

lemma mul (h : Test f) (c : ℝ) : Test (fun x => c * f x) :=
  ⟨continuous_const.mul h.continuous,
    fun x y z _ _ ha hb e p => by rw [h.affine x y z ha hb e p]; ring⟩

lemma extreme [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [CompactSpace K] (h : Test f) (x : K) :
    ∃ y : K, y.val ∈ K.extremePoints ℝ ∧ f x ≤ f y := by
  obtain ⟨w, _, bw⟩ := isCompact_univ.exists_isMaxOn ⟨x, trivial⟩ h.continuous.continuousOn
  have bound (z) : f z ≤ f w := bw (mem_univ z)
  let S := Subtype.val '' {z : K | f z = f w}
  have hS : IsCompact S :=
    (isClosed_eq h.continuous continuous_const).isCompact.image continuous_subtype_val
  obtain ⟨_, ⟨y, (ey : f y = _), rfl⟩, e⟩ :=
    hS.extremePoints_nonempty ⟨_, w, rfl, rfl⟩
  refine ⟨y, ⟨y.property, ?_⟩, (bound x).trans_eq ey.symm⟩
  intro u hu v hv seg
  let U : K := ⟨u, hu⟩
  let V : K := ⟨v, hv⟩
  obtain ⟨a, b, ha, hb, hab, eq⟩ := seg
  have l : a * (f w - f U) + b * (f w - f V) = 0 := by
    linear_combination h.affine U V y ha hb hab eq - ey + f w * hab
  obtain ⟨p, q⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg ha.le (sub_nonneg.mpr (bound U)))
    (mul_nonneg hb.le (sub_nonneg.mpr (bound V)))).mp l
  exact e ⟨U, (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left ha.ne')).symm, rfl⟩
    ⟨V, (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left hb.ne')).symm, rfl⟩
    ⟨a, b, ha, hb, hab, eq⟩

end Test

variable {X : Type u} [TopologicalSpace X]

/-- Continuous majorants of centered tests after pullback. -/
def cone (j : X → K) (p : K) : AddSubmonoid C(X, ℝ) where
  carrier := {g | ∃ f, Test f ∧ ∀ x, f (j x) - f p ≤ g x}
  zero_mem' := ⟨_, Test.const 0, by simp⟩
  add_mem' := by
    rintro g k ⟨f, h, b⟩ ⟨t, r, c⟩
    refine ⟨_, h.add r, fun x => ?_⟩
    rw [ContinuousMap.add_apply]
    linarith [b x, c x]

variable [CompactSpace X] [T2Space X]

/-- Support as a full-support probability space. -/
def support [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.Regular] [IsProbabilityMeasure μ] : EvalSpace where
  Ω := μ.support
  μ := T.onSupport μ
  compact := isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
  support := ⟨by
    intro s hs hn
    obtain ⟨u, hu, rfl⟩ := hs
    obtain ⟨x, hx⟩ := hn
    rw [← Measure.map_apply continuous_subtype_val.measurable hu.measurableSet,
      T.map_onSupport]
    exact ((Measure.mem_support_iff_forall _).mp x.property u (hu.mem_nhds hx)).ne'⟩

/-- Represent a point of a compact set on a compactum mapping to it,
provided the map hits each extreme point. -/
theorem representation [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [CompactSpace K]
    (j : X → K) (hj : Continuous j)
    (he : ∀ y : K, y.val ∈ K.extremePoints ℝ → ∃ x, j x = y)
    (p : K) :
    ∃ (Γ : EvalSpace.{u}) (i : Γ.Ω → X), Continuous i ∧
      ∀ f, Test f → (∫ ω, f (j (i ω)) ∂Γ.μ) = f p := by
  borelize X
  let a : T.Mean.Action ℕ X := ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl⟩
  have g : T.Mean.Good a (cone j p) := {
    pos := fun h => ⟨_, Test.const 0, fun x => (sub_self _).trans_le (h x)⟩
    feasible := by
      rintro u ⟨f, h, b⟩
      obtain ⟨y, ey, hxy⟩ := h.extreme p
      obtain ⟨x, rfl⟩ := he y ey
      exact ⟨x, (sub_nonneg.mpr hxy).trans (b x)⟩
    stable := fun h _ => h }
  obtain ⟨μ, _, _, _, base⟩ := T.Mean.stationary g
  have lower (f) (h : Test f) : f p ≤ ∫ x, f (j x) ∂μ := by
    have c : Continuous (fun x => f (j x)) := h.continuous.comp hj
    have l : 0 ≤ ∫ x, f (j x) - f p ∂μ :=
      base ⟨_, c.sub continuous_const⟩ ⟨_, h, fun _ => le_rfl⟩
    rwa [integral_sub (c.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_nonneg] at l
  refine ⟨support μ, (Subtype.val : μ.support → X), continuous_subtype_val, fun f h => ?_⟩
  calc
    _ = ∫ x, f (j x) ∂((T.onSupport μ).map Subtype.val) :=
      (integral_map continuous_subtype_val.measurable.aemeasurable
        (h.continuous.comp hj).aestronglyMeasurable).symm
    _ = f p := by
      rw [T.map_onSupport]
      exact le_antisymm (by simpa only [integral_neg, neg_le_neg_iff] using lower _ h.neg)
        (lower _ h)

end OAI.NumberTheory.HeckeWeil.G.Means
