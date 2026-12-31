module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Ellipsoid
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Marginal price lemma for ellipsoid links

Costing a track of departure parameters; the integral part of the
mass calculation in §§L, ZD. We use a compact ellipsoid model.

Parameter space here, with the question of injecting into actual tiles
left to geometry. Pointwise price per volume (coming from an exact
Jacobian) is controlled above/below by a model value: mesh spacing times
group weight, divided by width volumes and ellipsoid volume factor.

The price integrated on the body is then the group mass times universal
constants, up to:

* errors in the price bounds,
* mesh resolution at the ellipsoid boundary,
* trims of radii.

Proof by Tonelli and sandwiching. No need of hypotheses of regular
variation from one mesh point to the next.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link

open Set MeasureTheory
open scoped ENNReal OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-- To write the upper and lower estimates together. -/
inductive Bound
  | upper
  | lower

/-- Oriented inequality. -/
def Bound.rel {T : Type} [LE T] : Bound → T → T → Prop
  | .upper => (· ≤ ·)
  | .lower => (· ≥ ·)

namespace Bound

variable {T U : Type} [Preorder T] [Preorder U] {d : Bound}

theorem refl (d : Bound) (x : T) : d.rel x x := by cases d <;> exact le_rfl

theorem rel.trans {x y z : T} (h : d.rel x y) (k : d.rel y z) : d.rel x z := by
  cases d
  · exact le_trans h k
  · exact le_trans k h

theorem rel.mono {x y : T} {f : T → U} (h : d.rel x y) (m : Monotone f) :
    d.rel (f x) (f y) := by cases d <;> exact m h

theorem rel.ofReal {x y : ℝ} (h : d.rel x y) :
    d.rel (ENNReal.ofReal x) (ENNReal.ofReal y) :=
  h.mono ENNReal.ofReal_mono

end Bound

/-! ### Integration helpers -/

open ENNReal (ofReal)
variable {d : Bound}

private theorem rel_integral {E : Type} [MeasureSpace E] {f g : E → ℝ≥0∞}
    (h : ∀ x, d.rel (f x) (g x)) :
    d.rel (∫⁻ x, f x) (∫⁻ x, g x) := by cases d <;> exact lintegral_mono h

private theorem rel_sum {I : Type} {f g : I → ℝ≥0∞} (h : ∀ i, d.rel (f i) (g i)) :
    d.rel (∑' i, f i) (∑' i, g i) := by cases d <;> exact ENNReal.tsum_le_tsum h

private theorem cancel {x y : ℝ≥0∞} {D : ℝ} (h : 0 < D)
    (le : d.rel (x * ofReal D) (y * ofReal D)) : d.rel x y := by
  cases d <;> exact (ENNReal.mul_le_mul_iff_left
    (ENNReal.ofReal_pos.mpr h).ne' ENNReal.ofReal_ne_top).mp le

private theorem integrate {E : Type} [MeasureSpace E] {s : Set E}
    (hs : MeasurableSet s) {D w A B : ℝ} {f : E → ℝ≥0∞}
    (vol : volume s = ofReal (D * B))
    (hD : 0 < D) (hB : 0 ≤ B)
    (off : ∀ x ∉ s, f x = 0)
    (on : ∀ x ∈ s, d.rel (f x * ofReal (w * D)) (ofReal A)) :
    d.rel ((∫⁻ x, f x) * ofReal w) (ofReal (A * B)) := by
  have rhs : ofReal (A * B) * ofReal D =
      ∫⁻ x, s.indicator (fun _ => ofReal A) x := by
    rw [lintegral_indicator hs, setLIntegral_const, vol,
      ENNReal.ofReal_mul' hB, mul_assoc, mul_comm (ofReal B), ENNReal.ofReal_mul hD.le]
  apply cancel hD
  rw [rhs, mul_assoc, ← ENNReal.ofReal_mul' hD.le,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine rel_integral (fun x => ?_)
  by_cases h : x ∈ s
  · rw [indicator_of_mem h]
    exact on _ h
  · rw [indicator_of_notMem h, off _ h, zero_mul]
    exact d.refl _

def power (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) :=
  t ^ Module.finrank ℝ E

/-- Ball factor used to state the constants as functions of radius. -/
def ballMass (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] (r : ℝ) :=
  power E r * volume.real (Metric.ball (0 : E) 1)

theorem power_pos (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (h : 0 < t) : 0 < power E t := pow_pos h _

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [BorelSpace E] in
theorem ballMass_pos {r : ℝ} (hr : 0 < r) : 0 < ballMass E r :=
  mul_pos (power_pos E hr)
    (ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      ⟨_, Metric.mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne)

private theorem ball_volume {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    volume {x : E | ‖x‖ < r*t} = ofReal (power E t * ballMass E r) := by
  have eq : {x : E | ‖x‖ < r*t} = Metric.ball 0 (r*t) :=
    Set.ext fun x => by rw [Metric.mem_ball, dist_zero_right, mem_ofPred]
  rw [eq, Measure.addHaar_ball_of_pos volume _ (mul_pos hr ht), mul_comm r t,
    mul_pow, ballMass, ← mul_assoc, power, power,
    ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ht.le _) (pow_nonneg hr.le _)), measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

end

/-! ### Tiling the control axis -/

section Mesh

def mesh (ω χ : ℝ) (j : ℤ) := -ω + j * χ

theorem mesh_next (ω χ : ℝ) (j : ℤ) :
    mesh ω χ (j+1) = mesh ω χ j + χ := by
  rw [mesh, mesh, Int.cast_add, Int.cast_one, add_mul, one_mul, add_assoc]

private def slice (ω χ : ℝ) (j : ℤ) := Ico (mesh ω χ j) (mesh ω χ (j+1))

private theorem tile (ω : ℝ) {χ : ℝ} (hχ : 0 < χ) {s : Set ℝ} (hs : MeasurableSet s) :
    volume s = ∑' j, volume (slice ω χ j ∩ s) := by
  unfold slice mesh
  simp_rw [← zsmul_eq_mul]
  rw [← measure_iUnion _ (fun j => measurableSet_Ico.inter hs),
    ← iUnion_inter, iUnion_Ico_add_zsmul hχ, univ_inter]
  intro i j hij
  exact (pairwise_disjoint_Ico_add_zsmul _ _ hij).mono inter_subset_left inter_subset_left

/-- The discrete predicate is sandwiched between continuous slices. -/
private theorem tiled_sum (d : Bound) (ω : ℝ) {χ : ℝ} (hχ : 0 < χ)
    (p : ℤ → Prop) (s : Set ℝ) (hs : MeasurableSet s)
    (fit : ∀ j, ∀ u ∈ slice ω χ j, d.rel (p j) (u ∈ s))
    {f : ℤ → ℝ≥0∞} {D A : ℝ}
    (off : ∀ j, ¬ p j → f j = 0)
    (on : ∀ j, p j → d.rel (f j * ofReal D) (ofReal (A*χ))) :
    d.rel ((∑' j, f j) * ofReal D) (ofReal A * volume s) := by
  rw [tile ω hχ hs, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine rel_sum (fun j => ?_)
  by_cases hp : p j
  · have vol : ofReal χ = volume (slice ω χ j) := by
      rw [slice, Real.volume_Ico, mesh_next, add_sub_cancel_left]
    refine (on _ hp).trans ?_
    rw [ENNReal.ofReal_mul' hχ.le, vol]
    refine Bound.rel.mono (f := (ofReal A * ·)) ?_
      (fun _ _ h => mul_le_mul_right h _)
    cases d
    · exact measure_mono (fun u hu => ⟨hu, fit j u hu hp⟩)
    · exact measure_mono inter_subset_left
  rw [off j hp, zero_mul]
  cases d
  · exact zero_le
  · have no : slice ω χ j ∩ s = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun u hu => hp (fit j u hu.1 hu.2))
    rw [no, measure_empty, mul_zero]
    exact le_rfl

/-- Margin between two radii according to the needed inequality. -/
def Bound.margin : Bound → ℝ → ℝ → ℝ
  | .upper, r, r' => r'-r
  | .lower, r, r' => r-r'

variable {H X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ H] [CompleteSpace X] [CompleteSpace H]

private theorem mesh_fit {s : Ell H X} (hs : Function.Surjective s.map)
    (ω : ℝ) {χ r r' : ℝ}
    (h : ∀ z : ℝ, |z| ≤ χ → s.gauge (0, z) ≤ d.margin r r')
    (x : X) (j : ℤ) (u : ℝ) (hu : u ∈ slice ω χ j) :
    d.rel (s.gauge (x, mesh ω χ j) < r) (s.gauge (x, u) < r') := by
  rw [slice, mesh_next] at hu
  have small : |u - mesh ω χ j| ≤ χ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact sub_le_iff_le_add'.mpr hu.2.le
  have go {a b r₁ r₂ : ℝ} (hp : |b-a| ≤ χ) (eq : r₁+d.margin r r' = r₂)
      (ha : s.gauge (x, a) < r₁) : s.gauge (x, b) < r₂ := by
    refine (Ell.gauge_triangle hs (x, a) _).trans_lt ?_
    rw [← eq, Prod.mk_sub_mk, sub_self]
    exact add_lt_add_of_lt_of_le ha (h _ hp)
  cases d
  · exact go small (add_sub_cancel ..)
  · exact go (by rwa [abs_sub_comm]) (add_sub_cancel ..)

variable [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

/-- Ellipsoid quadrature bound. At each mesh point we integrate a payment in
the remaining variable (shape); it may vary within an envelope, but must
vanish outside the ellipsoid. We get an upper (lower) bound corresponding
to an adjusted radius that leaves a mesh margin. -/
private theorem mesh_integral {s : Ell H X} (hs : Function.Surjective s.map)
    {ω χ r r' : ℝ} (hχ : 0 < χ) (hr' : 0 < r')
    (h : ∀ z : ℝ, |z| ≤ χ → s.gauge (0, z) ≤ d.margin r r')
    {f : X → ℤ → ℝ≥0∞} {A : ℝ}
    (off : ∀ x j, ¬ s.gauge (x, mesh ω χ j) < r → f x j = 0)
    (on : ∀ x j, s.gauge (x, mesh ω χ j) < r →
      d.rel (f x j * ofReal s.factor) (ofReal (A*χ))) :
    d.rel (∫⁻ x, ∑' j, f x j)
      (ofReal (A * (power (X × ℝ) r' * Ell.modelMass X))) := by
  let V := {p | s.gauge p < r'}
  have hV : MeasurableSet V := measurableSet_lt s.continuous_gauge.measurable measurable_const
  have step (x) : d.rel ((∑' j, f x j) * ofReal s.factor)
      (ofReal A * volume (Prod.mk x ⁻¹' V)) :=
    tiled_sum d ω hχ _
      _ (hV.preimage measurable_prodMk_left)
      (mesh_fit hs ω h x) (off x) (on x)
  have hi := rel_integral step
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Measure.prod_apply hV] at hi
  have vol : (volume.prod volume) V =
      ofReal (power (X × ℝ) r' * Ell.modelMass X * s.factor) := by
    rw [mul_assoc, mul_comm (Ell.modelMass X)]
    exact Ell.volume_ball hs r' hr'
  have hf := Ell.factor_pos hs
  have hb := mul_nonneg (power_pos (X × ℝ) hr').le (Ell.modelMass_pos (X := X)).le
  rw [vol, ENNReal.ofReal_mul hb, ← mul_assoc, ← ENNReal.ofReal_mul' hb] at hi
  exact cancel hf hi

end Mesh

private theorem arrange {G X B E : Type} [MeasureSpace G] [MeasureSpace X]
    [MeasureSpace B] [MeasureSpace E] [SFinite (volume : Measure X)]
    [SFinite (volume : Measure B)] [SFinite (volume : Measure E)]
    {f : ℤ → ((G × X) × B) × E → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∑' j, ∫⁻ p, f j p =
      ∫⁻ g, ∫⁻ x, ∑' j, ∫⁻ b, ∫⁻ y, f j (((g, x), b), y) := by
  let F j (z : G × X) := ∫⁻ b, ∫⁻ y, f j ((z, b), y)
  have hF j : Measurable (F j) := (hf j).lintegral_prod_right'.lintegral_prod_right'
  calc
    _ = ∑' j, ∫⁻ z, F j z := tsum_congr fun j =>
      (lintegral_prod _ (hf j).aemeasurable).trans
        (lintegral_prod _ (hf j).lintegral_prod_right'.aemeasurable)
    _ = ∫⁻ z, ∑' j, F j z := (lintegral_tsum (fun j => (hF j).aemeasurable)).symm
    _ = _ := lintegral_prod _ (Measurable.tsum hF).aemeasurable

section Fiber

variable {B C : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [MeasureSpace B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [MeasureSpace C] [BorelSpace C] [Measure.IsAddHaarMeasure (volume : Measure C)]

/-- Integrate opposite-spin and cap variables, then spin here. The cap radius
can depend on the spin here. The width factors in the price cancel. -/
private theorem fiber_integral {f : B → B × C → ℝ≥0∞} {w A r t t' : ℝ} {b : B → ℝ}
    (hr : 0 < r) (ht : 0 < t) (ht' : 0 < t') (hb : ∀ x, ‖x‖ < r*t → 0 < b x)
    (off : ∀ x p, ¬ (‖x‖ < r*t ∧ ‖p.1‖ < r*t' ∧ ‖p.2‖ < r*b x) → f x p = 0)
    (on : ∀ x p, ‖x‖ < r*t → ‖p.1‖ < r*t' → ‖p.2‖ < r*b x →
      d.rel (f x p * ofReal (w * power B t * (power B t' * power C (b x)))) (ofReal A)) :
    d.rel ((∫⁻ x, ∫⁻ p, f x p) * ofReal w)
      (ofReal (A * (ballMass B r * ballMass C r) * ballMass B r)) := by
  have m {s : ℝ} : MeasurableSet {x : B | ‖x‖ < s} :=
    measurableSet_lt measurable_norm measurable_const
  refine integrate m (ball_volume B ht hr) (power_pos _ ht) (ballMass_pos _ hr).le ?_ ?_
  · intro x hx
    have h0 : f x = fun _ => 0 := funext (fun p => off x p (fun h => hx h.1))
    rw [h0, lintegral_zero]
  · intro x hx
    have hbx := hb x hx
    have m' : MeasurableSet {y : C | ‖y‖ < r * b x} :=
      measurableSet_lt measurable_norm measurable_const
    refine integrate ((m (s := r*t')).prod m') ?_
      (mul_pos (power_pos B ht') (power_pos C hbx))
      (mul_pos (ballMass_pos B hr) (ballMass_pos C hr)).le
      (fun p hp => off x p (fun h => hp h.2))
      (fun p hp => on x p hx hp.1 hp.2)
    rw [Measure.volume_eq_prod, Measure.prod_prod, ball_volume B ht' hr, ball_volume C hbx hr,
      ← ENNReal.ofReal_mul (mul_pos (power_pos B ht') (ballMass_pos B hr)).le,
      mul_mul_mul_comm]

end Fiber

/-! ### Price lemma -/

abbrev Page (G X B C : Type) := ((G × X) × B) × (B × C)

/-- Data defining track parameters. The first four types are for group, shape,
spin, and two free parameters; H is the matching source. -/
structure Plan (G X B C H : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  s : Ell H X
  χ : G → ℝ
  ω : ℝ
  t : ℝ
  t' : ℝ
  b : ℤ → (G × X) × B → ℝ

/-- Mass factor with price, radius and mesh adjustments. -/
def multiplier (X B C : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasureSpace X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasureSpace C]
    (r r' e : ℝ) :=
  e * (ballMass B r * ballMass C r) * ballMass B r *
    (power (X × ℝ) r' * Ell.modelMass X)

namespace Plan

variable {G X B C H : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : Plan G X B C H)

/-- Control value at this node. -/
def control (g : G) (j : ℤ) := mesh P.ω (P.χ g) j

variable [NormedAddCommGroup B] [NormedAddCommGroup C]
  [CompleteSpace H] [CompleteSpace X]

/-- Admitted base. -/
def Admits (U : Set G) (r : ℝ) (j : ℤ) (x : (G × X) × B) : Prop :=
  x.1.1 ∈ U ∧ P.s.gauge (x.1.2, P.control x.1.1 j) < r ∧ ‖x.2‖ < r*P.t

/-- Admitted parameters. -/
def body (U : Set G) (r : ℝ) (j : ℤ) : Set (Page G X B C) :=
  {p | P.Admits U r j p.1 ∧ ‖p.2.1‖ < r*P.t' ∧ ‖p.2.2‖ < r*P.b j p.1}

variable [FiniteDimensional ℝ X] [NormedSpace ℝ B] [NormedSpace ℝ C]

/-- Normalization volume at the base. -/
def unit (j : ℤ) (x : (G × X) × B) : ℝ :=
  P.s.factor * power B P.t * (power B P.t' * power C (P.b j x))

/-- Model price bound. R is the group weight. Only its values in U matter. -/
structure Pricing (d : Bound) (U : Set G) (r r' e : ℝ) (R : G → ℝ)
    (fee : ℤ → Page G X B C → ℝ) : Prop where
  surj : Function.Surjective P.s.map
  radius : 0 < r
  adjusted : 0 < r'
  t : 0 < P.t
  t' : 0 < P.t'
  spacing : ∀ g ∈ U, 0 < P.χ g
  weight : ∀ g ∈ U, 0 ≤ R g
  fit : ∀ g ∈ U, ∀ z : ℝ, |z| ≤ P.χ g → P.s.gauge (0, z) ≤ d.margin r r'
  b : ∀ j x, P.Admits U r j x → 0 < P.b j x
  balance : ∀ j, ∀ p ∈ P.body U r j,
    d.rel (fee j p * P.unit j p.1) (e * R p.1.1.1 * P.χ p.1.1.1)

variable [FiniteDimensional ℝ H]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  [MeasureSpace B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [MeasureSpace C] [BorelSpace C] [Measure.IsAddHaarMeasure (volume : Measure C)]

variable {P} {U : Set G} {r r' e : ℝ} {R : G → ℝ} {fee : ℤ → Page G X B C → ℝ}
  (h : P.Pricing d U r r' e R fee)

include h in
/-- Group marginal bound pointwise on the patch variable. -/
private theorem field (f : ℤ → Page G X B C → ℝ≥0∞)
    (off : ∀ j, ∀ p ∉ P.body U r j, f j p = 0)
    (on : ∀ j, ∀ p ∈ P.body U r j, f j p = ofReal (fee j p))
    (g : G) :
    d.rel (∫⁻ x, ∑' j, ∫⁻ y, ∫⁻ z, f j (((g, x), y), z))
      (ofReal (multiplier X B C r r' e) * U.indicator (fun t => ofReal (R t)) g) := by
  have zero x j (bad : ¬(g ∈ U ∧ P.s.gauge (x, P.control g j) < r)) :
      (∫⁻ y, ∫⁻ z, f j (((g, x), y), z)) = 0 := by
    have h0 y z : f j (((g, x), y), z) = 0 := off _ _ (fun hx => bad ⟨hx.1.1, hx.1.2.1⟩)
    simp_rw [h0, lintegral_zero]
  by_cases hn : g ∉ U
  · simp_rw [zero _ _ (fun hx => hn hx.1), tsum_zero, lintegral_zero,
      indicator_of_notMem hn, mul_zero]
    exact d.refl _
  have hg := not_not.mp hn
  have rot (a b c x : ℝ) : a*b*c*x = a*x*b*c := by
    rw [mul_right_comm (a*b), mul_right_comm a]
  rw [indicator_of_mem hg, ← ENNReal.ofReal_mul' (h.weight g hg),
    multiplier, rot, mul_right_comm e]
  refine mesh_integral (ω := P.ω) h.surj (h.spacing g hg) h.adjusted (h.fit g hg)
    (fun x j hx => zero x j (fun hx' => hx hx'.2)) ?_
  intro x j hx
  rw [rot]
  have adm {y : B} (hy : ‖y‖ < r*P.t) : P.Admits U r j ((g, x), y) := ⟨hg, hx, hy⟩
  refine fiber_integral h.radius h.t h.t' (fun y hy => h.b j _ (adm hy)) ?_ ?_
  · intro y z hn
    exact off _ _ (fun hy => hn ⟨hy.1.2.2, hy.2⟩)
  · intro y z hy h₁ h₂
    have ok : (((g, x), y), z) ∈ P.body U r j := ⟨adm hy, h₁, h₂⟩
    have hu := mul_pos (mul_pos (Ell.factor_pos h.surj) (power_pos B h.t))
      (mul_pos (power_pos B h.t') (power_pos C (h.b _ _ (adm hy))))
    rw [on _ _ ok, ← ENNReal.ofReal_mul' hu.le]
    exact (h.balance _ _ ok).ofReal

include h in
/-- Price lemma. Can shrink the group domain to any measurable gate to
test the marginal. -/
theorem pricing [MeasureSpace G] (hU : MeasurableSet U)
    (hm : ∀ j, MeasurableSet (P.body U r j))
    (hf : ∀ j, Measurable ((P.body U r j).indicator (fun p => ofReal (fee j p)))) :
    d.rel (∑' j, ∫⁻ p in P.body U r j, ofReal (fee j p))
      (ofReal (multiplier X B C r r' e) * ∫⁻ g in U, ofReal (R g)) := by
  simp_rw [← lintegral_indicator (hm _)]
  rw [arrange hf, ← lintegral_indicator hU, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact rel_integral (field h _
    (fun _ _ h => indicator_of_notMem h _)
    (fun _ _ h => indicator_of_mem h _))

end Plan
end OAI.MathematicalPhysics.NewtonianGravity.One.Link
