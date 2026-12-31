module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Steady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Sampling tools for optical aiming

In K, exact quadrature on the lattice for a slow function (negative
width exponent). We also use this to bound masses below, by sampling
on a sufficiently fine lattice with one chosen sample point.

Also:
* `Edge` is a comparative estimate preserved under positive
  integrations.
* The `Scanner` API concerns volume integrals in K weighted with a
  bump. The functions integrated need only be liftable (or have arc
  regularity) on a region surrounding the bump.
* Orthogonal changes of variables and motion estimates in the K
  Euclidean space. `axis_arc` is for regularity on the sphere:
  given a small arc, one can straighten to an arc staying fixed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Set

variable [Zoom]

theorem integer_low {a : K} (h : IntK a) (hn : a ≠ 0) : Low 0 a := by
  apply ExactPrice.one.low.of_abs_le
  rw [abs_one]
  rcases lt_or_gt_of_ne hn with h'|h'
  · simpa [abs_of_neg h'] using IntK.zero.add_one_le h.neg (neg_pos.mpr h')
  · simpa [abs_of_pos h'] using IntK.zero.add_one_le h h'

variable {p q : ℝ}

section
variable {A R : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem integer_vector_low {a : A} (h : CartInt a) (hn : a ≠ 0) : Low 0 a := by
  intro hz
  apply hn
  refine Cart.coord.injective (funext fun i => ?_)
  rw [map_zero, Pi.zero_apply]
  by_contra h'
  exact integer_low (h i) h' (Cart.high_iff.mp hz i)

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f : A → K}

/-- Periodic and slow implies constant. -/
theorem periodic_constant [FourierTheory] [IntegrationTheory]
    (hl : Lifts f) (hp : PeriodicZ f) (hh : ∀ x, Hol f (disc q x)) (hq : q < 0)
    (x y : A) : f x = f y := by
  let g := fun x => KC.ofK (f x)
  have l : Lifts g := hl.ofK
  have per : PeriodicZ g := fun _ _ h => congrArg KC.ofK (hp _ _ h)
  have hol : ∀ x, Hol g (disc q x) := fun x _ a b => (hh x a b).ofK
  have e (x : A) : g x = fourierCoeffZ g 0 := by
    conv_lhs => rw [← synthZ_fourierCoeffZ_of_hol l per hol, synthZ_apply]
    rw [gridZ_eq_single CartInt.zero, waveZ_zero_left, one_smul]
    intro k hk hk'
    have hz : fourierCoeffZ g k = 0 := by
      by_contra h
      exact integer_vector_low hk hk'
        (((hol_iff_fourierCoeffZ l per).mp hol k hk h).high (neg_pos.mpr hq))
    rw [hz, smul_zero]
  exact KC.ofK_injective ((e x).trans (e y).symm)

section integration
variable [IntegrationTheory]

theorem translate_integrable (hi : IntegrableZ f volumeZ) (t : A) :
    IntegrableZ (fun x => f (x+t)) volumeZ := by
  obtain ⟨l,p,hp⟩ := integrableZ_volumeZ.mp hi
  obtain ⟨q,hq⟩ := exists_price t
  refine integrableZ_volumeZ.mpr
    ⟨l.comp (.add .id (.const t)) (fun _ _ => trivial), min p q, fun x h => ?_⟩
  simpa only [add_sub_cancel_right] using
    ((hp _ h).mono (min_le_left p q)).sub (hq.mono (min_le_right p q))

theorem scale_integrable (hi : IntegrableZ f volumeZ) {r : K} (hr : r ≠ 0) :
    IntegrableZ (fun x => f (r • x)) volumeZ := by
  obtain ⟨l,p,hp⟩ := integrableZ_volumeZ.mp hi
  obtain ⟨q,hq⟩ := exists_price r⁻¹
  refine integrableZ_volumeZ.mpr
    ⟨l.comp (.smul (.const _) .id) (fun _ _ => trivial), q+p, fun x h => ?_⟩
  simpa only [inv_smul_smul₀ hr] using hq.smul (hp _ h)

theorem also_grid (hi : IntegrableZ f volumeZ) : IntegrableZ f gridZ :=
  let ⟨l,p,hp⟩ := integrableZ_volumeZ.mp hi
  integrableZ_gridZ.mpr ⟨l.mono (subset_univ _), p, fun _ _ => hp _⟩

theorem grid_equals_volume [FourierTheory] (hi : IntegrableZ f volumeZ)
    (hh : ∀ x, Hol f (disc q x)) (hq : q < 0) :
    integralZ gridZ f = integralZ volumeZ f := by
  obtain ⟨l,s⟩ := integrableZ_volumeZ.mp hi
  have ep : periodizeZ f = fun x => ∫ᶻ z, f (x + z) ∂gridZ := funext (periodizeZ_apply f)
  have hol (x : A) : Hol (periodizeZ f) (disc q x) := by
    rw [ep]
    apply hol_integralZ
    · intro z _
      refine (hh (x+z)).comp (.add .id (.const z)) fun a ha => ?_
      change High q (a + z - (x + z))
      rw [add_sub_add_right_eq_sub]
      exact ha
    · intro y _
      simpa only [add_comm y] using also_grid (translate_integrable hi y)
  have e : periodizeZ f = (fun _ => periodizeZ f 0) := funext fun x =>
    periodic_constant (lifts_periodizeZ l s) (periodicZ_periodizeZ l s) hol hq x 0
  rw [volumeZ_tile hi]
  rw [← ep]
  rw [e, integralZ_const, unitZ_mass, one_smul, periodizeZ_apply]
  simp only [zero_add]

/-- A lower bound via fine sampling and one positive sample. -/
theorem volume_low [FourierTheory] (hi : IntegrableZ f volumeZ)
    (hh : ∀ x, Hol f (disc q x)) (hn : ∀ x, 0 ≤ f x)
    {q' : ℝ} (hq : q < q') {x : A} (hx : Low p (f x)) :
    Low (Nat.card (Cart.Index A) * q' + p) (integralZ volumeZ f) := by
  let r := mon q'
  have hr : 0 < r := mon_pos _
  let g a := f (r • a + x)
  have gi : IntegrableZ g volumeZ :=
    scale_integrable (translate_integrable hi x) hr.ne'
  have hol (a) : Hol g (disc (q-q') a) := by
    refine (hh (r • a + x)).comp (.add (.smul (.const r) .id) (.const x)) fun b hb => ?_
    change High q (r • b + x - (r • a + x))
    rw [add_sub_add_right_eq_sub, ← smul_sub]
    simpa only [add_sub_cancel] using
      ((ExactPrice.mon q').price.smul_high (show High (q-q') (b-a) from hb))
  have e := grid_equals_volume gi hol (sub_neg.mpr hq)
  have b : g 0 ≤ integralZ gridZ g :=
    le_gridZ (also_grid gi) (fun _ _ => hn _) CartInt.zero
  have gl : Low p (integralZ volumeZ g) := by
    refine hx.of_abs_le ?_
    rw [← e, abs_of_nonneg (hn x),
      ← show g 0 = f x by simp only [g, smul_zero, zero_add]]
    exact b.trans (le_abs_self _)
  rw [← volumeZ_translate x hi, ← volumeZ_scale (translate_integrable hi x) hr.ne',
    smul_eq_mul, abs_of_pos hr]
  exact ((ExactPrice.mon _).low.pow _).mul gl

end integration
end

/-! ## Multiplication by a cutoff with lifting on its nonzero set -/

open Ultra in
theorem lifts_mul {X S : Type} [Reps X S] {U V : Set X} {f g : X → K}
    (hf : LiftsOn f U) (hg : LiftsOn g V)
    (hs : ∀ x ∈ U, f x ≠ 0 → x ∈ V) (hp : ∀ x ∈ V, Price p (g x)) :
    LiftsOn (fun x => f x * g x) U := by
  obtain ⟨f',rf⟩ := hf
  obtain ⟨g',rg⟩ := hg
  obtain ⟨p',pp⟩ := exists_lt p
  let G : Hy (S → ℝ) := fun x => min (stepR p') (max (-stepR p') (g' x))
  refine ⟨fun x => f' x * G x, fun x hx y hy => ?_⟩
  by_cases h : f x = 0
  · have m : Moderate (G y) :=
      moderate_iff.mpr ⟨p', .of_forall fun [_] => abs_le.mpr
        ⟨le_min ((neg_nonpos.mpr (stepR_pos p').le).trans (stepR_pos p').le)
          (le_max_left ..), min_le_left ..⟩⟩
    obtain ⟨a,ha⟩ := m.exists_value
    simpa only [h,zero_mul] using (rf hx hy).mul ha
  apply (rf hx hy).mul
  have hv := hs _ hx h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ((hp _ hv).high pp).abs_lt_mon
  simpa only [max_eq_right h₁.le, min_eq_right h₂.le] using
    (Reads.mon p').min ((Reads.mon p').neg.max (rg hv hy))

/-! ## Relative price -/

/-- x has a price advantage p relative to y. -/
def Edge (p : ℝ) (x y : K) : Prop := ∃ a, Price p a ∧ x = a * y

namespace Edge
variable {x y z w : K}

theorem refl : Edge 0 x x := ⟨1,.one,(one_mul ..).symm⟩
theorem zero : Edge p 0 x := ⟨0,.zero,(zero_mul ..).symm⟩
theorem one (h : Price p x) : Edge p x 1 := ⟨x,h,(mul_one ..).symm⟩

theorem mono (h : Edge p x y) (hq : q ≤ p) : Edge q x y :=
  let ⟨a,ha,e⟩ := h; ⟨a,ha.mono hq,e⟩

theorem price (h : Edge p x y) (hy : Price q y) : Price (p+q) x := by
  obtain ⟨_,ha,rfl⟩ := h
  exact ha.mul hy

theorem trans (h : Edge p x y) (i : Edge q y z) : Edge (p+q) x z := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := i
  exact ⟨_,ha.mul hb,(mul_assoc ..).symm⟩

theorem add (h : Edge p x z) (i : Edge p y z) : Edge p (x+y) z := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := i
  exact ⟨_,ha.add hb,(add_mul ..).symm⟩

theorem sub (h : Edge p x z) (i : Edge p y z) : Edge p (x-y) z := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := i
  exact ⟨_,ha.sub hb,(sub_mul ..).symm⟩

theorem mul (h : Edge p x y) (i : Edge q z w) : Edge (p+q) (x*z) (y*w) := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := i
  exact ⟨_,ha.mul hb, mul_mul_mul_comm ..⟩

theorem quotient (h : Edge p x y) : Price p (x/y) := by
  rcases eq_or_ne y 0 with rfl|hn
  · rw [div_zero]; exact .zero
  obtain ⟨_,ha,rfl⟩ := h
  rwa [mul_div_cancel_right₀ _ hn]

theorem of_quotient (h : Price p (x/y)) (hy : y ≠ 0) : Edge p x y :=
  ⟨_,h,(div_mul_cancel₀ _ hy).symm⟩

theorem abs_le (h : Edge p x y) (hq : q < p) : |x| ≤ mon q * |y| := by
  obtain ⟨_,ha,rfl⟩ := h
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ha.high hq).abs_lt_mon.le (abs_nonneg _)

theorem of_abs_le (h : ∀ q < p, |x| ≤ mon q * |y|) : Edge p x y := by
  rcases eq_or_ne y 0 with rfl|hn
  · obtain ⟨_,hr⟩ := exists_lt p
    have : x = 0 := by simpa using h _ hr
    rw [this]; exact .zero
  refine of_quotient (Price.close fun q hq => Price.of_mon ?_) hn
  rw [abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hn)).mpr (h _ hq)

/-- Positive integration preserves an edge against a nonnegative weight. -/
theorem integral [GenericTheory] {X S : Type} [Reps X S] {μ : MeasureZ X} [μ.Pos]
    {f g : X → K} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (hw : ∀ x ∈ μ.set, 0 ≤ g x)
    (h : ∀ x ∈ μ.set, Edge p (f x) (g x)) :
    Edge p (integralZ μ f) (integralZ μ g) := by
  apply of_abs_le
  intro q hq
  have point x (hx : x ∈ μ.set) : |f x| ≤ mon q • g x := by
    simpa only [smul_eq_mul, abs_of_nonneg (hw x hx)] using (h x hx).abs_le hq
  rw [abs_of_nonneg (integralZ_nonneg hg hw), ← smul_eq_mul, ← integralZ_smul, _root_.abs_le,
    ← integralZ_neg]
  exact ⟨integralZ_mono (hg.const_smul _).neg hf (fun x hx => (_root_.abs_le.mp (point x hx)).1),
    integralZ_mono hf (hg.const_smul _) (fun x hx => (_root_.abs_le.mp (point x hx)).2)⟩

end Edge

/-! ## Sampling with a weight

`meter w f` is full volume with a weight `w`. Like `integralZ` this
has unconditional linearity; what's important for our uses is that
we have sufficient regularity just on a region enclosing the nonzero
set of `w`.
-/

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def meter (w f : A → K) : K := ∫ᶻ x, w x * f x

theorem meter_add (w f g : A → K) :
    meter w (fun x => f x + g x) = meter w f + meter w g := by
  simp only [meter, mul_add, integralZ_add]

theorem meter_sub (w f g : A → K) :
    meter w (fun x => f x - g x) = meter w f - meter w g := by
  simp only [meter, mul_sub, integralZ_sub]

theorem meter_mul (w : A → K) (c : K) (f : A → K) :
    meter w (fun x => c * f x) = c * meter w f := by
  unfold meter; rw [← smul_eq_mul, ← integralZ_smul]
  exact integralZ_congr' fun _ _ => mul_left_comm ..

theorem meter_zero (w : A → K) : meter w (fun _ => 0) = 0 := by
  simp only [meter, mul_zero, integralZ_zero]

theorem meter_neg (w f : A → K) :
    meter w (fun x => -f x) = -meter w f := by
  simp only [meter, mul_neg, integralZ_neg]

variable [Reps A R]

/-- A compact around the nonzero set. -/
def Cage (U : Set A) (w : A → K) : Prop :=
  ∃ C, CompactZ C ∧ C ⊆ U ∧ ∀ x, w x ≠ 0 → x ∈ C

structure Scanner (U : Set A) (w : A → K) : Prop where
  small : ∀ x ∈ U, Price 0 x
  weight (x) : Price 0 (w x)
  lifts : Lifts w
  nonneg (x) : 0 ≤ w x
  cage : Cage U w

variable {U : Set A} {w f g : A → K}

namespace Scanner
variable (s : Scanner U w)
include s

omit [AddCommGroup A] [Module K A] [Arcs A] [Cart A] in
theorem mem {x} (h : w x ≠ 0) : x ∈ U :=
  let ⟨_,_,h₁,h₂⟩ := s.cage
  h₁ (h₂ _ h)

theorem congr (e : ∀ x ∈ U, f x = g x) : meter w f = meter w g := by
  refine integralZ_congr' fun x _ => ?_
  by_cases h : w x = 0
  · rw [h, zero_mul, zero_mul]
  · rw [e _ (s.mem h)]

variable [GenericTheory]

omit [AddCommGroup A] [Module K A] [Arcs A] [Cart A] in
theorem through (hf : LiftsOn f U) : Lifts (fun x => w x * f x) := by
  obtain ⟨C,hc,hu,hs⟩ := s.cage
  obtain ⟨p,hp⟩ := hc.exists_price_image (hf.mono hu)
  exact lifts_mul s.lifts (hf.mono hu) (fun x _ => hs x) hp

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R] [IntegrationTheory]

theorem integ (hf : LiftsOn f U) : IntegrableZ (fun x => w x * f x) volumeZ :=
  (s.through hf).integrable_volumeZ ⟨0,fun _ h => s.small _ (s.mem (left_ne_zero_of_mul h))⟩

theorem price (hf : LiftsOn f U) (hp : ∀ x ∈ U, Price p (f x)) : Price p (meter w f) := by
  have h x : Price p (w x * f x) := by
    by_cases e : w x = 0
    · rw [e, zero_mul]; exact .zero
    exact ((s.weight x).mul (hp _ (s.mem e))).mono (zero_add _).ge
  exact (price_volumeZ (s.through hf) h
    (fun _ he => s.small _ (s.mem (left_ne_zero_of_mul he)))).mono (by rw [mul_zero, add_zero])

theorem edge (hf : LiftsOn f U) (hg : LiftsOn g U) (hn : ∀ x ∈ U, 0 ≤ g x)
    (h : ∀ x ∈ U, Edge p (f x) (g x)) : Edge p (meter w f) (meter w g) := by
  apply Edge.integral (s.integ hf) (s.integ hg)
  · intro x _
    by_cases e : w x = 0
    · rw [e, zero_mul]
    · exact mul_nonneg (s.nonneg _) (hn _ (s.mem e))
  · intro x _
    by_cases e : w x = 0
    · rw [e, zero_mul]; exact .zero
    exact (Edge.refl.mul (h _ (s.mem e))).mono (zero_add _).ge

variable {F : K → A → K}

theorem arc (ha : ∀ x ∈ U, Arc (fun t => F t x))
    (hl : ∀ t ∈ delta, LiftsOn (F t) U) :
    Arc (fun t => meter w (F t)) := by
  refine arc_integralZ (fun x _ => ?_) (fun t ht => s.integ (hl t ht))

  by_cases e : w x = 0
  · simp only [e, zero_mul]; exact .const _
  · exact (Arc.const _).mul (ha _ (s.mem e))

theorem dif (ha : ∀ x ∈ U, Arc (fun t => F t x))
    (hl : ∀ t ∈ delta, LiftsOn (F t) U) {v : K}
    (h : ∀ x ∈ U, HasDifZ (fun t => F t x) 0 v (f x)) :
    HasDifZ (fun t => meter w (F t)) 0 v (meter w f) := by
  have ha' x : Arc (fun t => w x * F t x) := by
    by_cases e : w x = 0
    · simp only [e, zero_mul]; exact .const _
    · exact (Arc.const _).mul (ha _ (s.mem e))
  have d := hasDifZ_integralZ_arc v (fun x _ => ha' x) (fun t ht => s.integ (hl t ht))
    zero_mem_delta
  have e : (fun x => difZ (fun t => w x * F t x) 0 v) = (fun x => w x * f x) := by
    funext x
    by_cases e : w x = 0
    · simp only [e, zero_mul, difZ_const]
    simpa only [zero_mul, zero_add] using
      ((HasDifZ.const (w x)).mul (h _ (s.mem e))).difZ
  rwa [e] at d

theorem lift {X S : Type} [Reps X S] {d : Set X} {F : X → A → K}
    (hl : LiftsOn (Function.uncurry F) (d ×ˢ U))
    (hp : ∀ y ∈ d ×ˢ U, Price p (F y.1 y.2)) :
    LiftsOn (fun x => meter w (F x)) d := by
  unfold meter
  apply LiftsOn.integralZ
  · exact lifts_mul (s.lifts.comp (.snd .id) (fun _ _ => trivial)) hl
      (fun _ hz ne => ⟨hz.1,s.mem ne⟩) hp
  · obtain ⟨C,hc,_,hs⟩ := s.cage
    exact ⟨C,hc,(fun _ _ => trivial),
      fun _ _ _ _ ne => hs _ (left_ne_zero_of_mul ne)⟩

end Scanner

theorem compact_around_price [AddCommGroup R] [Module ℝ R] [RepsCart A R] [IntegrationTheory]
    (p : ℝ) :
    ∃ C, CompactZ C ∧ ∀ x : A, Price p x → x ∈ C := by
  obtain ⟨q,hq⟩ := exists_lt p
  refine ⟨_, (boxZ (Cart.const (-mon q)) (Cart.const (mon q))).compact_set, ?_⟩
  intro x hx i
  rw [Cart.coord_const, Cart.coord_const]
  exact Icc_subset_uIcc (abs_le.mp ((Cart.price_iff.mp hx i).high hq).abs_lt_mon.le)

/-- Cage by a pair of nested inequality tests. -/
theorem cage_of_test [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [IntegrationTheory] [GenericTheory]
    (hf : Lifts f) {c : K}
    (hs : ∀ x, w x ≠ 0 → Price p x ∧ f x < c)
    (hm : ∀ x, f x ≤ c → x ∈ U) :
    Cage U w := by
  obtain ⟨C,hc,h⟩ := compact_around_price (A:=A) p
  obtain ⟨D,hd,h₁,h₂⟩ := hc.sandwich (hf.mono (subset_univ _)) c
  exact ⟨D,hd,(fun _ hx => hm _ (h₂ hx).2),
    fun _ hx => h₁ ⟨h _ (hs _ hx).1,(hs _ hx).2⟩⟩

open scoped Matrix

section change
variable {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} {f : (n → K) → K}

variable [Pack.LinChangeTheory]

theorem integ_mulVec (hm : M.det ≠ 0) (hf : IntegrableZ f volumeZ) :
    IntegrableZ (fun x => f (M *ᵥ x)) volumeZ :=
  hf.comp_linearEquiv (M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hm)))

theorem volume_mulVec (hm : M.det ≠ 0) (hf : IntegrableZ f volumeZ) :
    ∫ᶻ x, f (M *ᵥ x) = |M.det|⁻¹ * integralZ volumeZ f := by
  rw [← LinearMap.det_toLin']
  exact Pack.volumeZ_comp_linearEquiv hf
    (M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hm)))

end change

/-! ## Orthogonal coordinate changes -/

variable {n : Type} [Fintype n] [DecidableEq n] {M N : Matrix n n K}

def Ortho (M : Matrix n n K) : Prop := Mᵀ * M = 1

namespace Ortho

theorem trans (h : Ortho M) : Ortho Mᵀ := by
  rw [Ortho, Matrix.transpose_transpose]
  exact mul_eq_one_comm.mp h

theorem mul (h : Ortho M) (h' : Ortho N) : Ortho (M*N) := by
  rw [Ortho, Matrix.transpose_mul, mul_assoc, ← mul_assoc Mᵀ, h, one_mul, h']

theorem neg (h : Ortho M) : Ortho (-M) := by
  rw [Ortho, Matrix.transpose_neg, neg_mul_neg, h]

theorem one : Ortho (1 : Matrix n n K) := by rw [Ortho, Matrix.transpose_one, one_mul]

theorem abs_det (h : Ortho M) : |M.det| = 1 := by
  have d : M.det ^ 2 = 1 := by
    rw [sq]
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det h
  rcases sq_eq_one_iff.mp d with e|e <;> simp only [e, abs_neg, abs_one]

theorem det_ne (h : Ortho M) : M.det ≠ 0 :=
  abs_ne_zero.mp (h.abs_det.symm ▸ one_ne_zero)

theorem dot (h : Ortho M) (x y) : (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]

theorem of_dot (h : ∀ x y, (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ y) : Ortho M := by
  refine Matrix.ext_iff_mulVec.mpr fun x => funext fun i => ?_
  have := h x (Pi.single i 1)
  rw [Matrix.one_mulVec]
  rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    dotProduct_single, dotProduct_single, mul_one, mul_one] at this

theorem meter_eq [GenericTheory] [IntegrationTheory] [Pack.LinChangeTheory]
    {U : Set (n → K)} {w f : (n → K) → K}
    (h : Ortho M) (s : Scanner U w) (hw : ∀ x, w (M *ᵥ x) = w x) (hf : LiftsOn f U) :
    meter w (fun x => f (M *ᵥ x)) = meter w f := by
  unfold meter
  simpa only [hw,h.abs_det,inv_one,one_mul] using volume_mulVec h.det_ne (s.integ hf)

end Ortho

omit [DecidableEq n] in
section

variable {x y : n → K}

theorem price_dot (hx : Price p x) (hy : Price q y) : Price (p+q) (x ⬝ᵥ y) :=
  Price.sum fun i _ => (hx.apply i).mul (hy.apply i)

theorem high_dot (hx : High p x) (hy : Price q y) : High (p+q) (x ⬝ᵥ y) :=
  High.sum fun i _ => (hx.apply i).mul_price (hy.apply i)

theorem arc_dot {f g : K → n → K} (hf : Arc f) (hg : Arc g) :
    Arc (fun t => f t ⬝ᵥ g t) :=
  Arc.sum fun i _ => (hf.apply i).mul (hg.apply i)

variable {X S : Type} [Reps X S] {d : Set X}

theorem lifts_dot {f g : X → n → K} (hf : LiftsOn f d) (hg : LiftsOn g d) :
    LiftsOn (fun x => f x ⬝ᵥ g x) d :=
  LiftsOn.sum (f:=fun i x => f x i * g x i) fun i _ => (hf.apply i).mul (hg.apply i)

theorem lifts_sp {m : ℕ} {f : X → KV (m+1)} (hf : LiftsOn f d) :
    LiftsOn (fun x => ksp (f x)) d :=
  LiftsOn.pi (fun i => hf.apply i.succ)

theorem dot_nonneg (x : n → K) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_le_dot (x : n → K) (i : n) : (x i)^2 ≤ x ⬝ᵥ x := by
  rw [sq]
  exact Finset.single_le_sum (f:=fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem dot_pos (h : x ≠ 0) : 0 < x ⬝ᵥ x := by
  by_contra! he
  refine h (funext fun i => ?_)
  exact sq_eq_zero_iff.mp (le_antisymm ((sq_le_dot _ i).trans he) (sq_nonneg _))

theorem price_of_dot (h : Price p (x ⬝ᵥ x)) : Price (p/2) x := by
  intro i
  have hi : Price p (|x i| ^ 2) := by
    rw [sq_abs]
    exact h.of_le (sq_nonneg _) (sq_le_dot _ i)
  refine hi.sqrt.of_abs_le ?_
  rw [K.sqrt_sq (abs_nonneg _), abs_abs]

theorem price_of_dot0 (h : Price 0 (x ⬝ᵥ x)) : Price 0 x :=
  (price_of_dot h).mono (zero_div _).ge

end

theorem Ortho.price (h : Ortho M) : Price 0 M := by
  intro i j
  have h' : Price 0 (M *ᵥ (Pi.single j 1)) := by
    apply price_of_dot0
    rw [h.dot, dotProduct_single, mul_one, Pi.single_eq_same]
    exact .one
  rw [Matrix.mulVec_single_one] at h'
  exact h'.apply i

/-! ## Keeping close, at price zero -/

variable {X : Type} [AddCommGroup X] [Prices X] {a b : X}

/-- Both of price at least zero, with difference high. -/
structure Near (p : ℝ) (a b : X) : Prop where
  left : Price 0 a
  right : Price 0 b
  high : High p (a-b)

namespace Near

section
omit [Zoom]

theorem mono (h : Near p a b) (l : q ≤ p) : Near q a b :=
  ⟨h.left, h.right, h.high.mono l⟩

variable [PriceGroup X]

theorem symm (h : Near p a b) : Near p b a :=
  ⟨h.right, h.left, h.high.sub_symm⟩

theorem refl (h : Price 0 a) : Near p a a :=
  ⟨h,h,by rw [sub_self]; exact .zero⟩

theorem of_high (hp : 0 ≤ p) (h : High p (a-b)) (hb : Price 0 b) : Near p a b :=
  ⟨by simpa only [sub_add_cancel] using (h.price.mono hp).add hb, hb, h⟩

theorem low (h : Near p a b) (hb : Low q b) (l : q ≤ p) : Low q a := by
  simpa only [sub_sub_cancel] using hb.sub (h.symm.high.mono l)

variable {c d : X}

theorem add (h : Near p a b) (g : Near p c d) : Near p (a+c) (b+d) :=
  ⟨h.left.add g.left, h.right.add g.right, by rw [add_sub_add_comm]; exact h.high.add g.high⟩

theorem sub (h : Near p a b) (g : Near p c d) : Near p (a-c) (b-d) :=
  ⟨h.left.sub g.left, h.right.sub g.right, by rw [sub_sub_sub_comm]; exact h.high.sub g.high⟩

end

variable [PriceGroup X] {i j : K}

theorem smul [Module K X] [PriceSMul K X]
    (h : Near p i j) (g : Near p a b) : Near p (i • a) (j • b) := by
  refine ⟨(h.left.smul g.left).mono (zero_add _).ge,
    (h.right.smul g.right).mono (zero_add _).ge, ?_⟩
  apply High.sub_trans (b := j • a)
  · rw [← sub_smul]
    exact (h.high.smul_price g.left).mono (add_zero _).ge
  · rw [← smul_sub]
    exact (h.right.smul_high g.high).mono (zero_add _).ge

theorem mul {k l : K} (h : Near p i j) (g : Near p k l) : Near p (i*k) (j*l) :=
  h.smul g

theorem sq (h : Near p i j) : Near p (i^2) (j^2) := by rw [pow_two,pow_two]; exact h.mul h

theorem inv (h : Near p i j) (hi : Low 0 i) (hj : Low 0 j) : Near p i⁻¹ j⁻¹ := by
  refine ⟨hi.inv.mono neg_zero.ge, hj.inv.mono neg_zero.ge, ?_⟩
  rw [inv_sub_inv hi.ne_zero hj.ne_zero]
  exact (h.symm.high.div (hi.mul hj)).mono (by rw [zero_add, sub_zero])

theorem sqrt (h : Near p i j) (hi : 0 ≤ i) (hj : 0 ≤ j) (hj' : Low 0 j) :
    Near p i.sqrt j.sqrt := by
  refine ⟨h.left.sqrt.mono (zero_div _).ge,h.right.sqrt.mono (zero_div _).ge,?_⟩
  have hl : Low 0 (i.sqrt+j.sqrt) := by
    refine ((hj'.sqrt hj).mono (zero_div _).le).of_abs_le ?_
    rw [abs_of_nonneg (K.sqrt_nonneg _)]
    exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _)
  have e : i.sqrt - j.sqrt = (i - j) / (i.sqrt+j.sqrt) := by
    rw [eq_div_iff hl.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt hi, K.sq_sqrt hj]
  rw [e]
  exact (h.high.div hl).mono (sub_zero _).ge

section
variable {m : Type} {x y z w : m → K}

theorem apply (h : Near p x y) (i : m) : Near p (x i) (y i) :=
  ⟨h.left.apply i,h.right.apply i,h.high.apply i⟩

theorem pi [Finite m] (h : ∀ i, Near p (x i) (y i)) : Near p x y :=
  ⟨fun i => (h i).left, fun i => (h i).right, high_pi_iff.mpr fun i => (h i).high⟩

variable [Fintype m]

theorem dot (h : Near p x y) (g : Near p z w) :
    Near p (x ⬝ᵥ z) (y ⬝ᵥ w) := by
  refine ⟨(price_dot h.left g.left).mono (zero_add _).ge,
    (price_dot h.right g.right).mono (zero_add _).ge, ?_⟩
  apply High.sub_trans (b := y ⬝ᵥ z)
  · rw [← sub_dotProduct]; exact (high_dot h.high g.left).mono (add_zero _).ge
  · rw [← dotProduct_sub, dotProduct_comm]; exact (high_dot g.high h.right).mono (add_zero _).ge

theorem mulVec {M N : Matrix m m K}
    (h : Near p M N) (g : Near p x y) : Near p (M *ᵥ x) (N *ᵥ y) :=
  pi fun i => dot (pi fun j =>
    ⟨h.left.entry i j, h.right.entry i j, h.high.entry i j⟩) g

end

theorem sp {m : ℕ} {x y : KV (m+1)} (h : Near p x y) : Near p (ksp x) (ksp y) :=
  pi (fun i => h.apply i.succ)

end Near

theorem num_exact (n : ℕ) [n.AtLeastTwo] : ExactPrice 0 (OfNat.ofNat n : K) := by
  simpa only [map_ofNat] using ExactPrice.real (show (OfNat.ofNat n : ℝ) ≠ 0 from
    NeZero.ne _)

/-- Reflection about the axis through v. -/
def axis (v : n → K) : Matrix n n K :=
  (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v - 1

variable {v x y : n → K}

theorem axis_apply (v x : n → K) :
    axis v *ᵥ x = ((2 * (v ⬝ᵥ v)⁻¹) * (v ⬝ᵥ x)) • v - x := by
  have e : MulOpposite.op (v ⬝ᵥ x) • v = (v ⬝ᵥ x) • v := funext fun i => mul_comm ..
  rw [axis, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    e, smul_smul, div_eq_mul_inv]

theorem axis_ortho (v : n → K) : Ortho (axis v) := by
  refine Ortho.of_dot fun x y => ?_
  rw [axis_apply, axis_apply, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_comm x v]
  simp only [smul_eq_mul]
  by_cases h : v ⬝ᵥ v = 0
  · rw [h, inv_zero]; ring
  field_simp
  ring

theorem axis_swap (h : x ⬝ᵥ x = y ⬝ᵥ y) : axis (x+y) *ᵥ x = y := by
  rw [axis_apply]
  by_cases e : x+y = 0
  · rw [e, smul_zero, sub_eq_iff_eq_add, add_comm y, e]
  suffices 2 * ((x+y) ⬝ᵥ (x+y))⁻¹ * ((x+y) ⬝ᵥ x) = 1 by
    rw [this, one_smul, add_sub_cancel_left]
  rw [mul_right_comm, ← div_eq_mul_inv, div_eq_one_iff_eq (dot_pos e).ne']
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm y x, h]
  ring

/-- Rotate an arc of nearby directions, retaining the same width. -/
theorem axis_arc [ArcTheory] {Y : K → n → K} (ha : Arc Y) (hp : 0 ≤ p)
    (hy : ∀ t ∈ delta, Near p (Y t) (Y 0)) (h₀ : Y 0 ⬝ᵥ Y 0 = 1) (hx : Price 0 x) :
    Arc (fun t => axis (Y 0 + Y t) *ᵥ x) ∧
    ∀ t ∈ delta, Near p (axis (Y 0 + Y t) *ᵥ x) (axis (Y 0 + Y 0) *ᵥ x) := by
  let v t := Y 0 + Y t
  have hv t (ht : t ∈ delta) : Near p (v t) (v 0) :=
    (Near.refl (hy t ht).right).add (hy t ht)
  have av : Arc v := .add (.const _) ha
  have l : Low 0 (v 0 ⬝ᵥ v 0) := by
    simp only [v,add_dotProduct,dotProduct_add,h₀]
    norm_num
    exact (num_exact 4).low
  simp only [axis_apply]
  constructor
  · have ai := (arc_dot av av).inv (fun t ht => ((hv t ht).dot (hv t ht)).left) l
    exact ((((Arc.const _).mul ai).mul (arc_dot av (.const _))).smul av).sub (.const _)
  · intro t ht
    have a := hv t ht
    have d := a.dot a
    exact ((((Near.refl (.ofNat _)).mul (d.inv (d.low l hp) l)).mul
      (a.dot (.refl hx))).smul a).sub (.refl hx)

variable {m : ℕ}

/-- Extension acting on spatial coordinates. -/
def block (M : KMat m m) : KMat (m+1) (m+1) := LinearMap.toMatrix'
  { toFun x := ktx (x 0) (M *ᵥ ksp x)
    map_add' x y := by rw [Pi.add_apply, ksp_add, Matrix.mulVec_add, ktx_add]
    map_smul' a x := by
      rw [Pi.smul_apply, ksp_smul, Matrix.mulVec_smul]
      exact ktx_smul .. }

theorem block_apply (M : KMat m m) (v) :
    block M *ᵥ v = ktx (v 0) (M *ᵥ ksp v) := by
  rw [block, LinearMap.toMatrix'_mulVec]
  rfl

theorem block_ktx (M : KMat m m) (t x) :
    block M *ᵥ ktx t x = ktx t (M *ᵥ x) := by rw [block_apply,ktx_zero,ksp_ktx]

theorem dot_sp (x y : KV (m+1)) : x ⬝ᵥ y = x 0 * y 0 + ksp x ⬝ᵥ ksp y := by
  rw [←ktx_dotProduct,ktx_ksp,ktx_ksp]

theorem Ortho.block {M : KMat m m} (h : Ortho M) : Ortho (block M) := by
  refine of_dot fun x y => ?_
  rw [block_apply,block_apply,ktx_dotProduct,h.dot,dot_sp x y]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
