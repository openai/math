module

public import OAI.Analysis.Calculus.JetBounds.JetBoundOn.Chord
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SmTrace
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.BoxTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Snapshot
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Local affine operations on spatial fields

Tools for the water emissions. We price a cut and affine substitution at
each order; then consider families of fields and low- versus high-order
oscillation. We don't need quantitative moduli of continuity. In particular:

* Chord estimates for varying the substitution jointly with its input,
  with loss of derivatives (we measure the outputs in grade zero, enough
  for the operations for which we'll need this). These will be used in the
  regularity budget.
* Low-order uniform continuity suffices for low-order uniform continuity
  through any chain of substitutions with bounded uniformly continuous
  coefficients (assuming also a higher-order bound).
* To get uniform continuity at the **top** order it suffices for the fields to
  admit good approximations there, with additional higher-order bounds. This
  criterion too persists through substitutions.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport.Raw.Water
open Filter Set
open scoped FastVector FastNormed Topology

/-! ## Cutoff -/

structure Screen where
  r : ℝ
  R : ℝ
  nonneg : 0 ≤ r
  gap : 8192 ≤ R - r

namespace Screen

variable (χ : Screen)

theorem lt : χ.r < χ.R := by linarith [χ.gap]
theorem pos : 0 < χ.R := χ.nonneg.trans_lt χ.lt

def value : R3 → ℝ := cutBall 0 χ.r χ.R

theorem one {x} (h : ‖x‖ ≤ χ.r) : χ.value x = 1 :=
  cutBall_one χ.lt (by simpa)

theorem off {x} (h : χ.R ≤ ‖x‖) : χ.value x = 0 :=
  cutBall_zero χ.nonneg χ.lt (by simpa)

theorem norm_value (x) : ‖χ.value x‖ ≤ 1 := by
  rw [value, Real.norm_of_nonneg cutBall_nonneg]; exact cutBall_le_one

theorem gev (m x) : JetBoundAt m 2 1 χ.value x 36 :=
  (jetAt_cutBall χ.nonneg χ.lt).shrink (by linarith [χ.gap])

def fee (m : ℕ) : ℝ := (m + 1 : ℝ) ^ m * 36

theorem fee_pos (m) : 0 < fee m := by unfold fee; positivity

theorem jet (m x) : JetBoundAt m 1 1 χ.value x (fee m) := by
  have := ((χ.gev m x).lower 1).scale (by simp : 1 ≤ (m : ℝ) + 1)
  rwa [mul_one_div_cancel (by positivity : (m : ℝ) + 1 ≠ 0)] at this

lemma smul_eq (q : R3 → R3) (hq : ∀ x ∈ Function.support q, ‖x‖ ≤ χ.r) (x) :
    χ.value x • q x = q x := by
  by_cases h : q x = 0
  · rw [h, smul_zero]
  · rw [χ.one (hq x h), one_smul]

end Screen

/-! ## Affine substitutions -/

/-- Output multiplier; input shift and linear part. -/
abbrev Optic := (R3 →L[ℝ] R3) × R3 × (R3 →L[ℝ] R3)

namespace Optic

theorem left (p : Optic) : ‖p.1‖ ≤ ‖p‖ := le_max_left ..

theorem right (p : Optic) : ‖p.2.2‖ ≤ ‖p‖ := by simp [Prod.norm_def]

theorem jet {m} (χ : Screen) {p : Optic} {P} (hp : ‖p‖ ≤ P) (hP : 1 ≤ P)
    (f : Sm m) (x) :
    JetBoundAt m 1 1 (fun y => χ.value y • p.1 (f (p.2.1 + p.2.2 y))) x
      (Screen.fee m * P * P ^ m * ‖f‖) := by
  rw [mul_assoc, mul_assoc]
  apply (χ.jet m x).smul
  refine ((((f.jet _).scale hP).pull p.2.2
    (mul_le_mul_of_nonneg_right ((right p).trans hp) zero_le_one)).map p.1).weaken ?_
  exact mul_le_mul_of_nonneg_right ((left p).trans hp)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hP) _) (norm_nonneg _))

end Optic

variable {m : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Affine sampling/weighting followed by screen cutoff. -/
def see (χ : Screen) (p : Optic) : Sm m →ₗ[ℝ] Sm m where
  toFun f := Sm.mk (fun y => χ.value y • p.1 (f (p.2.1 + p.2.2 y)))
    (fun k => ⟨_, fun x _ => Optic.jet χ (le_max_left _ _) (le_max_right _ _) (f.atOrder k) x⟩)
  map_add' f g := Sm.ext fun x => by simp [smul_add]
  map_smul' a f := Sm.ext fun x => by simp [smul_comm _ a]

theorem see_apply (χ p) (f : Sm m) (x) :
    see χ p f x = χ.value x • p.1 (f (p.2.1 + p.2.2 x)) := rfl

theorem order_see (χ p) (f : Sm m) (k) :
    (see χ p f).atOrder k = see χ p (f.atOrder k) := rfl

theorem norm_see (χ : Screen) {p : Optic} {P} (hp : ‖p‖ ≤ P) (hP : 1 ≤ P) (f : Sm m) :
    ‖see χ p f‖ ≤ Screen.fee m * P * P ^ m * ‖f‖ :=
  (Sm.norm_le_iff _).mpr fun x _ => Optic.jet χ hp hP f x

theorem norm_zero_le {f : Sm 0} {D} (h : ∀ x, ‖f x‖ ≤ D) : ‖f‖ ≤ D := by
  refine (Sm.norm_le_iff _).mpr fun x _ => ⟨(f.jet x).smooth, ?_⟩
  simpa using h x

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Chord estimates -/

variable {t d P : ℝ}

lemma via_mem {s : Set E} (hs : Convex ℝ s) (ht : t ∈ Icc (0 : ℝ) 1)
    {x y} (hx : x ∈ s) (hy : y ∈ s) :
    via t x y ∈ s :=
  hs.segment_subset hx hy (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)

namespace Along
variable {x y z : E}

theorem weaken (h : Along t d P x y z) (ht : 0 ≤ t) (hd : 0 ≤ d) {Q} (hP : P ≤ Q) :
    Along t d Q x y z :=
  ⟨h.lip.trans (mul_le_mul_of_nonneg_right hP hd), h.defect.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hP ht) (sq_nonneg _))⟩

theorem zero (ht : 0 ≤ t) (hd : 0 ≤ d) (hP : 0 ≤ P) :
    Along t d P (0 : E) 0 0 := by
  constructor <;> simp only [sub_self, smul_zero, norm_zero] <;> positivity

theorem pair (h : Along t d P x y z) {x' y' z' : F} (h' : Along t d P x' y' z') :
    Along t d P (x, x') (y, y') (z, z') :=
  ⟨max_le h.lip h'.lip, max_le h.defect h'.defect⟩

theorem map (h : Along t d P x y z) {Q} (hQ : 0 ≤ Q)
    (L : E →ₗ[ℝ] F) (hL : ∀ x, ‖L x‖ ≤ Q * ‖x‖) :
    Along t d (Q * P) (L x) (L y) (L z) := by
  constructor
  · rw [← map_sub, mul_assoc]
    exact (hL _).trans (mul_le_mul_of_nonneg_left h.lip hQ)
  · simp only [← map_sub, ← map_smul, mul_assoc Q]
    exact (hL _).trans (mul_le_mul_of_nonneg_left h.defect hQ)

theorem test {ι : Type} (e : ι → E →ₗ[ℝ] F)
    (sep : ∀ {x D}, (∀ i, ‖e i x‖ ≤ D) → ‖x‖ ≤ D)
    (h : ∀ i, Along t d P (e i x) (e i y) (e i z)) :
    Along t d P x y z where
  lip := sep (fun i => by simpa only [map_sub] using (h i).lip)
  defect := sep (fun i => by simpa only [map_sub, map_smul] using (h i).defect)

end Along

section
variable [CompleteSpace G] {s : Set E}

/-- Two inputs; the mixed term of the chord defect just needs Lipschitz
control with respect to the first one. -/
lemma along_linear (f : E → F →ₗ[ℝ] G) (hs : Convex ℝ s)
    (h : ∀ w, JetBoundOn 2 1 1 (fun x => f x w) s (P * ‖w‖))
    (hP : 0 ≤ P) (ht : t ∈ Icc (0 : ℝ) 1)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (hd : ‖y - x‖ ≤ d)
    {u v A} (hu : ‖u‖ ≤ A) (hv : ‖v - u‖ ≤ A * d) :
    Along t d (8 * P * A) (f x u) (f y v) (f (via t x y) (via t u v)) := by
  have hl (w : F) {a b} (ha : a ∈ s) (hb : b ∈ s) :=
    (h w).norm_sub_le_unit (by decide) hs hb ha
  let z := via t x y
  have eq : z - x = t • (y - x) := add_sub_cancel_left ..
  have hz : ‖z - y‖ ≤ 2 * d := by
    rw [← sub_sub_sub_cancel_right _ _ x, eq]
    pay [hd, ht.1, ht.2]
  constructor
  · rw [← sub_add_sub_cancel (f y v) (f y u), ← map_sub]
    pay [(h (v - u) y hy).norm_le, hl u hx hy, hd, hP, hu, hv]
  · rw [show f z (via t u v) - f x u - t • (f y v - f x u) =
        f z u - f x u - t • (f y u - f x u) + t • (f z (v - u) - f y (v - u)) by
      simp only [via, map_add, map_sub, map_smul, smul_sub]; abel]
    have ce : ‖f z u - f x u - t • (f y u - f x u)‖ ≤
        2 * (P * ‖u‖) * t * ‖y - x‖ ^ 2 := (h u).chord_error hs ht hx hy
    pay [ce, hl (v - u) hy (via_mem hs ht hx hy), hz, hd,
      hP, ht.1, hu, hv]

end

/-! ## For affine optics -/

def flex (χ : Screen) (P : ℝ) : ℝ := P * (P + P * χ.R) ^ 2

lemma flex_nonneg (χ : Screen) (hP : 0 ≤ P) : 0 ≤ flex χ P := by
  unfold flex; positivity

variable {p : E → Optic}

lemma flex_jet {a} (hm : 2 ≤ m) (χ : Screen) (hp : JetBoundAt 2 1 1 p a P) (hP : 1 ≤ P)
    (f : Sm m) (x : R3) :
    JetBoundAt 2 1 1 (fun b => see χ (p b) f x) a (flex χ P * ‖f‖) := by
  simp only [see_apply]
  have hP0 := zero_le_one.trans hP
  rcases le_total χ.R ‖x‖ with hx | hx
  · simp only [χ.off hx, zero_smul]
    exact JetBoundAt.zero.weaken (mul_nonneg (flex_nonneg χ hP0) (norm_nonneg _))
  have h1 := hp.snd.fst.add (hp.snd.snd.clm_apply ((JetBoundAt.const x).weaken hx))
  have h2 := hp.fst.clm_apply (((f.jet _).order hm).comp_unit h1)
  rw [max_eq_right (le_add_of_le_of_nonneg hP (mul_nonneg hP0 χ.pos.le)), ← mul_assoc] at h2
  exact (h2.const_smul (χ.value x)).weaken
    (mul_le_of_le_one_left h2.nonneg (χ.norm_value x))

theorem along_see {s : Set E} (hm : 2 ≤ m) (χ : Screen) (hs : Convex ℝ s)
    (hp : JetBoundOn 2 1 1 p s P) (hP : 1 ≤ P) (ht : t ∈ Icc (0 : ℝ) 1)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (hd : ‖y - x‖ ≤ d)
    {f g : Sm m} {A} (hf : ‖f‖ ≤ A) (hg : ‖g - f‖ ≤ A * d) :
    Along t d (8 * flex χ P * A)
      ((see χ (p x) f).atOrder 0)
      ((see χ (p y) g).atOrder 0)
      ((see χ (p (via t x y)) (via t f g)).atOrder 0) := by
  refine Along.test (fun x => (Sm.eval x).toLinearMap) (fun h => norm_zero_le h) ?_
  intro z
  exact along_linear (fun x => (Sm.eval z).toLinearMap.comp (see χ (p x))) hs
    (fun f x hx => flex_jet hm χ (hp x hx) hP f z)
    (flex_nonneg χ (zero_le_one.trans hP)) ht hx hy hd hf hg

end

/-! ## Topology of families -/

lemma diff_see (hm : 2 ≤ m) (χ : Screen) {P D : ℝ} (hP : 1 ≤ P)
    {p q : Optic} (hp : ‖p‖ ≤ P) (hq : ‖q‖ ≤ P) (f g : Sm m) (hg : ‖g‖ ≤ D) :
    ‖(see χ p f).atOrder 0 - (see χ q g).atOrder 0‖ ≤
      Screen.fee 0 * P * P ^ (0 : ℕ) * ‖f.atOrder 0 - g.atOrder 0‖ +
      8 * flex χ (P + 1) * D * ‖p - q‖ := by
  have hj : JetBoundOn 2 1 1 (fun x : Optic => x) (Metric.closedBall 0 P) (P + 1) := by
    intro x hx
    exact JetBoundAt.id.weaken (by simpa using hx)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((see χ p g).atOrder 0) _).trans (add_le_add ?_ ?_)
  · rw [order_see, order_see, ← map_sub]
    exact norm_see χ hp hP _
  · refine (along_see hm χ (convex_closedBall ..) hj (by pay [hP])
      (left_mem_Icc.mpr zero_le_one) (by simpa using hq)
      (by simpa using hp) le_rfl hg ?_).lip
    simp only [sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hg) (norm_nonneg _)

section
variable {X : Type} [UniformSpace X] {f g : X → Sm m} {p : X → Optic}

/-- Bounded and uniformly continuous at order zero (boundedness at order m). -/
structure Soft (f : X → Sm m) : Prop where
  uc : UniformContinuous (fun x => (f x).atOrder 0)
  bounded : ∃ D : ℝ, ∀ x, ‖f x‖ ≤ D

/-- Uniformly approximable by families which are soft even at twice the order. -/
def Thin (f : X → Sm m) : Prop :=
  ∀ ε > 0, ∃ g : X → Sm (2 * m), Soft g ∧ ∀ x, ‖f x - (g x).atOrder m‖ ≤ ε

namespace Soft

theorem zero : Soft (fun _ : X => (0 : Sm m)) :=
  ⟨uniformContinuous_const, 0, fun _ => by simp⟩

theorem add (hf : Soft f) (hg : Soft g) : Soft (fun x => f x + g x) where
  uc := by simpa only [Sm.add_atOrder] using hf.uc.add hg.uc
  bounded := by
    obtain ⟨D, hD⟩ := hf.bounded
    obtain ⟨E, hE⟩ := hg.bounded
    exact ⟨D + E, fun x => (norm_add_le ..).trans (add_le_add (hD x) (hE x))⟩

theorem sum {ι : Type} {f : ι → X → Sm m} (h : ∀ i, Soft (f i)) (s : Finset ι) :
    Soft (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert i s hi ih => simpa [hi] using (h i).add ih

end Soft

private theorem uc_iff {Y : Type} [NormedAddCommGroup Y] {f : X → Y} :
    UniformContinuous f ↔ Tendsto (fun x => ‖f x.1 - f x.2‖) (uniformity X) (𝓝 0) := by
  rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero]
  simp [dist_eq_norm]

namespace Soft

theorem remap (hf : Soft f) (hm : 2 ≤ m) (χ : Screen)
    (hp : UniformContinuous p) {P} (hP : 1 ≤ P) (hb : ∀ x, ‖p x‖ ≤ P) :
    Soft (fun x => see χ (p x) (f x)) := by
  obtain ⟨D, hD⟩ := hf.bounded
  constructor
  · apply uc_iff.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun (x : X × X) => diff_see hm χ hP (hb x.1) (hb x.2) (f x.1) (f x.2) (hD x.2))
    simpa using ((uc_iff.mp hf.uc).const_mul (Screen.fee 0 * P * P ^ (0 : ℕ))).add
      ((uc_iff.mp hp).const_mul (8 * flex χ (P + 1) * D))
  · refine ⟨Screen.fee m * P * P ^ m * D, fun x => (norm_see χ (hb x) hP _).trans ?_⟩
    have := Screen.fee_pos m
    gcongr
    exact hD x

/-- Double regularity suffices for a strong modulus. -/
theorem half {g : X → Sm (2 * m)} (hg : Soft g) :
    UniformContinuous (fun x => (g x).atOrder m) := by
  obtain ⟨D, hD⟩ := hg.bounded
  apply uc_iff.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x =>
    Sm.interp m (f := (g x.1).atOrder 0 - (g x.2).atOrder 0) le_rfl
      ((norm_sub_le (g x.1) (g x.2)).trans (add_le_add (hD _) (hD _)))) ?_
  simpa using (((uc_iff.mp hg.uc).mul_const (D + D)).sqrt.const_mul (interpCost 1 ^ (2 * m)))

end Soft

namespace Thin

theorem uc (hf : Thin f) : UniformContinuous f := by
  refine uniformContinuous_of_uniform_approx_of_uniformContinuous fun _ hu => ?_
  obtain ⟨ε, he, hε⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨g, hg, h⟩ := hf (ε / 2) (by positivity)
  refine ⟨_, hg.half, fun x => hε ?_⟩
  rw [dist_eq_norm]
  exact (h x).trans_lt (half_lt_self he)

theorem remap (hf : Thin f) (hm : 2 ≤ m) (χ : Screen)
    (hp : UniformContinuous p) {P} (hP : 1 ≤ P) (hb : ∀ x, ‖p x‖ ≤ P) :
    Thin (fun x => see χ (p x) (f x)) := by
  intro ε he
  have pos : 0 < Screen.fee m * P * P ^ m := by have := Screen.fee_pos m; positivity
  obtain ⟨g, hg, h⟩ := hf _ (div_pos he pos)
  refine ⟨_, hg.remap (by omega) χ hp hP hb, fun x => ?_⟩
  rw [order_see, ← map_sub]
  exact (norm_see χ (hb x) hP _).trans ((le_div_iff₀' pos).mp (h x))

end Thin

/-! ## Soft tests

Operators on arrays that take soft families to uniformly continuous
outputs are continuous; moreover on bounded sets they have uniform
moduli of continuity through the lowest norm.
-/

section

variable {ι : Type} [Fintype ι] {A Y : Type} [MetricSpace A] [MetricSpace Y]

structure Gentle (F : A → (ι → Sm m) → Y) : Prop where
  uc : ∀ {X : Type} [UniformSpace X] {a : X → A} {f : X → ι → Sm m},
    UniformContinuous a → (∀ i, Soft (fun x => f x i)) →
      UniformContinuous (fun x => F (a x) (f x))

def low (f : ι → Sm m) : ι → Sm 0 :=
  fun i => (f i).atOrder 0

variable {F : A → (ι → Sm m) → Y}

theorem Gentle.modulus (hF : Gentle F) (D : ℝ) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ {a b f g}, ‖f‖ ≤ D → ‖g‖ ≤ D →
      dist a b < δ → dist (low f) (low g) < δ →
      dist (F a f) (F b g) < ε := by
  let lift (f : ι → Sm 0) := fun i => (f i).atOrder m
  let C := {f | ‖lift f‖ ≤ D}
  have hu : UniformContinuous (fun x : A × C => F x.1 (lift x.2.val)) := by
    refine hF.uc uniformContinuous_fst (fun i => ⟨?_, D, fun x =>
      (norm_le_pi_norm _ i).trans x.2.property⟩)
    change UniformContinuous (fun x : A × C => x.2.val i)
    exact (uniformContinuous_pi.mp
      (uniformContinuous_subtype_val.comp uniformContinuous_snd)) i
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu ε he
  exact ⟨δ, hδ, fun {a b f g} hf hg hab hfg =>
    h (a := (a, ⟨low f, hf⟩)) (b := (b, ⟨low g, hg⟩)) (max_lt hab hfg)⟩

theorem low_dist (f g : ι → Sm m) :
    dist (low f) (low g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (Sm.norm_atOrder_le (f i - g i) (Nat.zero_le _)).trans (norm_le_pi_norm (f - g) i)

theorem Gentle.continuous (hF : Gentle F) :
    Continuous (fun x : A × (ι → Sm m) => F x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ, hδ, h⟩ := hF.modulus (‖x.2‖ + 1) he
  refine ⟨min δ 1, by positivity, fun y hy => ?_⟩
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hy
  apply h _ (by simp) hy.1.1 ((low_dist ..).trans_lt hy.2.1)
  have h1 := dist_triangle y.2 x.2 0
  simp only [dist_zero_right] at h1
  linarith [hy.2.2]

end

/-! ## Getting thin families by Biot–Savart

Use a chamber operator (we will have exactness on our whole
cabin). Split into a smooth part and a core as small as we want.
-/

section
variable [KernelTheory] {L : ℝ}

def wash (hL : 0 < L) : Sm m →L[ℝ] Sm m := by
  let T : Sm m →ₗ[ℝ] Sm m := {
    toFun := fun f => Sm.mk (biotSavart L f) fun k =>
      (BUC.bsCLM hL (Sm.buc (f.atOrder k))).bc
    map_add' := fun f g => Sm.ext fun x =>
      congrFun (biotSavart_add f.continuous g.continuous (.inl hL)) x
    map_smul' := fun c f => Sm.ext fun x => congrFun (biotSavart_smul c f L) x
  }
  exact T.mkContinuous (chamberBSC * L)
    (fun f => BUC.norm_bsCLM_apply_le hL (Sm.buc f))

theorem norm_wash (hL : 0 < L) (f : Sm m) :
    ‖wash hL f‖ ≤ chamberBSC * L * ‖f‖ :=
  BUC.norm_bsCLM_apply_le hL (Sm.buc f)

theorem order_wash (hL : 0 < L) (f : Sm m) (k) :
    (wash hL f).atOrder k = wash hL (f.atOrder k) := rfl

open CavityDisplay

theorem Soft.washed (hf : Soft f) (hL : 0 < L) :
    Thin (fun x => wash hL (f x)) := by
  intro ε he
  obtain ⟨D, hD⟩ := hf.bounded
  have hex : ∃ r, 0 < r ∧ r ≤ L ∧ chamberBSC * r * D ≤ ε := by
    have h : Tendsto (fun r => chamberBSC * r * D) (𝓝[>] 0) (𝓝 0) := by
      have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (t.const_mul chamberBSC).mul_const D
    apply Eventually.exists (f := 𝓝[>] 0)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hL),
      h.eventually (ge_mem_nhds he)] with r hr hrL he
    exact ⟨hr, hrL, he⟩
  obtain ⟨r, hr, hrL, hrD⟩ := hex
  refine ⟨fun x => (wash hL (f x) - wash hr (f x)).atOrder (2 * m), ⟨?_, ?_⟩, ?_⟩
  · simp only [Sm.atOrder_atOrder, Sm.sub_atOrder, order_wash]
    exact ((wash (m := 0) hL).uniformContinuous.comp hf.uc).sub
      ((wash hr).uniformContinuous.comp hf.uc)
  · refine ⟨_, fun x => (Sm.norm_le_iff _).mpr (BoxTheory.bc_box hr hrL
      (f x).continuous (fun y => ((f x).norm_apply_le y).trans (hD x)) _)⟩
  · intro x
    rw [Sm.atOrder_atOrder, Sm.atOrder_self, sub_sub_cancel]
    refine (norm_wash hr _).trans ((mul_le_mul_of_nonneg_left (hD x)
      (mul_pos chamberBSC_pos hr).le).trans hrD)

end

end

open Ribbon
variable {P : ℝ}

/-! ## Cradle optics -/

def send (β : ℝ) (p : Seat) : Optic :=
  (β • p.coeff, -p.inv p.c, p.inv)

def hear (p : Seat) : Optic := (p.inv, p.c, p.lin)

theorem see_send (χ : Screen) (β : ℝ) (p : Seat) (f : Sm m) (x : R3) :
    see χ (send β p) f x = χ.value x • β • p.push f x := by
  rw [Seat.push, p.home_affine]; rfl

theorem see_hear (χ : Screen) (p : Seat) (f : Sm m) (x : R3) :
    see χ (hear p) f x = χ.value x • p.turn f x := by
  rw [Seat.turn, Seat.place, add_comm]; rfl

theorem continuous_send (β : ℝ) : Continuous (send β) := by unfold send; fun_prop

theorem continuous_hear : Continuous hear := by unfold hear; fun_prop

theorem norm_send {p : Seat} (hp : p.Bounds P) (β : ℝ) :
    ‖send β p‖ ≤ max (‖β‖ * P ^ 4) (max (P * P) P) := by
  simp only [send, Prod.norm_def, norm_neg]
  refine max_le_max ((norm_smul_le ..).trans (mul_le_mul_of_nonneg_left hp.coeff (norm_nonneg β)))
    (max_le_max ?_ hp.inv)
  exact (p.inv.le_of_opNorm_le hp.inv _).trans
    (mul_le_mul_of_nonneg_left hp.c hp.nonneg)

theorem norm_hear {p : Seat} (hp : p.Bounds P) : ‖hear p‖ ≤ P :=
  max_le hp.inv (max_le hp.c hp.lin)

/-! ## Frame optics -/

abbrev pool : Set (Vapor ℝ) := Metric.closedBall calm (1 / 4)

lemma pool_mem (p : Vapor ℝ) : p ∈ pool ↔ tame p :=
  Metric.mem_closedBall.trans (by rw [dist_eq_norm])

lemma group_close {p} (hp : p ∈ pool) : ‖p.2.1 - ident‖ ≤ 1 / 2 :=
  (show ‖p.2.1 - ident‖ ≤ ‖p - calm‖ from (le_max_left ..).trans (le_max_right ..)).trans
    (((pool_mem _).mp hp).trans (by norm_num))

lemma main_close {p} (hp : p ∈ pool) : ‖p.2.2 - ident‖ ≤ 1 / 2 :=
  (show ‖p.2.2 - ident‖ ≤ ‖p - calm‖ from (le_max_right ..).trans (le_max_right ..)).trans
    (((pool_mem _).mp hp).trans (by norm_num))

/-- Cool down vapor outside our disk, for the map on unrestricted histories. -/
def cool (p : Vapor ℝ) : pool :=
  ⟨calm + (max 1 (4 * ‖p - calm‖))⁻¹ • (p - calm), by
    have h : 0 < max 1 (4 * ‖p - calm‖) := by positivity
    rw [pool_mem, tame, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le,
      inv_mul_le_iff₀ h]
    linarith only [le_max_right 1 (4 * ‖p - calm‖)]⟩

theorem continuous_cool : Continuous cool :=
  continuous_const.add (((continuous_const.max (continuous_const.mul
    (continuous_id.sub continuous_const).norm)).inv₀ (fun _ => by positivity)).smul
      (continuous_id.sub continuous_const)) |>.subtype_mk _

theorem cool_eq {p} (hp : tame p) : (cool p).val = p := by
  unfold tame at hp
  simp [cool, max_eq_left (show 4 * ‖p - calm‖ ≤ 1 by linarith)]

def slot (p : Vapor ℝ) : Optic :=
  ((group p).seat.coeff, -(group p).seat.inv (group p).c, (group p).seat.inv)

def wall (p : Vapor ℝ) : Optic :=
  let q := slot p
  let M := mainFrame p
  ((1 + p.1) • (transp M.R * q.1), q.2.1 + q.2.2 M.c, q.2.2 * M.seat.lin)

theorem see_slot (χ : Screen) (p : Vapor ℝ) (f : Sm m) (x) :
    see χ (slot p) f x = χ.value x • (group p).seat.push f x := by
  rw [Seat.push, (group p).seat.home_affine]; rfl

theorem see_wall (χ : Screen) (p : Vapor ℝ) (f : Sm m) (z) :
    see χ (wall p) f z =
      χ.value z • (1 + p.1) • transp (mainFrame p).R
        ((group p).seat.push f ((mainFrame p).space z)) := by
  rw [Seat.push, (group p).seat.home_affine, Frame.space]
  beta_reduce
  rw [map_add (group p).seat.inv, ← add_assoc]; rfl

private theorem frame_cd {g : Vapor ℝ → Sim ℝ} {p} (hg : ContDiffAt ℝ 2 g p)
    (hp : ‖g p - ident‖ ≤ 1 / 2) :
    let F := fun x => FrameRegistration.Raw.frame (g x)
    ContDiffAt ℝ 2 (fun x => (F x).c) p ∧
      ContDiffAt ℝ 2 (fun x => transp (F x).R) p ∧
      ContDiffAt ℝ 2 (fun x => (F x).seat.lin) p ∧
      ContDiffAt ℝ 2 (fun x => (F x).seat.inv) p ∧
      ContDiffAt ℝ 2 (fun x => (F x).seat.coeff) p := by
  intro F
  have hl : ContDiffAt ℝ 2 (fun x => (F x).l) p :=
    hg.snd.fst.congr_of_eventuallyEq <| (hg.snd.fst.continuousAt.eventually
      (lt_mem_nhds ((show (1 : ℝ) / 4 < 1 / 2 by norm_num).trans_le
        (FrameRegistration.Raw.length_bounds (FrameRegistration.Raw.mem_goodSim.mpr hp)).1))).mono
      fun _ h => FrameRegistration.Raw.frame_l (le_of_lt h) _
  have hi := hl.inv (F p).ne
  have hr : ContDiffAt ℝ 2 (fun x => (F x).R) p :=
    FrameRegistration.Raw.contDiff_rot.contDiffAt.comp p hg.fst
  have ha := (transpCLM ℝ).contDiff.contDiffAt.comp p hr
  simp only [Frame.seat_lin, Frame.seat_inv, Frame.seat_coeff]
  exact ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp p hg.snd.snd,
    ha, hl.smul hr, hi.smul ha, (hi.pow 2).smul hr⟩

theorem slot_cd {p} (hp : p ∈ pool) : ContDiffAt ℝ 2 slot p := by
  obtain ⟨hc, -, -, hi, hq⟩ := frame_cd contDiffAt_id.snd.fst (group_close hp)
  exact hq.prodMk ((hi.clm_apply hc).neg.prodMk hi)

theorem wall_cd {p} (hp : p ∈ pool) : ContDiffAt ℝ 2 wall p := by
  obtain ⟨hc, ha, hl, -⟩ := frame_cd contDiffAt_id.snd.snd (main_close hp)
  have h := slot_cd hp
  exact ((contDiffAt_const.add contDiffAt_id.fst).smul (ha.mul h.fst)).prodMk
    ((h.snd.fst.add (h.snd.snd.clm_apply hc)).prodMk (h.snd.snd.mul hl))

instance : CompactSpace pool :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall ..)

theorem pool_convex : Convex ℝ pool := convex_closedBall ..

theorem frame_fees :
    ∃ P, JetBoundOn 2 1 1 slot pool P ∧ JetBoundOn 2 1 1 wall pool P := by
  have hs : IsCompact pool := isCompact_closedBall ..
  obtain ⟨A, ha⟩ := bcOn_of_compact hs (fun _ => slot_cd)
  obtain ⟨B, hb⟩ := bcOn_of_compact hs (fun _ => wall_cd)
  exact ⟨max A B, ha.weaken (le_max_left ..), hb.weaken (le_max_right ..)⟩

end StableCascade.CascadeTransport.Raw.Water

end

end OAI.MathematicalPhysics.NavierStokes
