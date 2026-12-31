module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
public import OAI.Analysis.HeatKernel.Kernel
public import OAI.Analysis.HeatKernel.SobolevEstimates
public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.Calculus.MeanValue
import OAI.Analysis.VectorCalculus.Energy
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence
import Mathlib.Analysis.SpecialFunctions.Sqrt


open OAI.Analysis.VectorCalculus

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.SobolevSolution

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Real RealInnerProductSpace Topology

namespace ViscosityControl.KochTataru

open scoped FastVector FastLp FastSob FastNormed

/-! ## Energy identity

Use Sobolev fields of finite dimensional target. Test in H²
(`low` restricts there); `Q` is a quadratic form (via a
symmetric bilinear form). -/

section Energy

abbrev X := Sobolev 2

theorem order2 : 2 ≤ (Weight.polynomial 2).order := le_rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ}

abbrev low : Sobolev k E →L[ℝ] X E := HartleySpace.toWeight _

abbrev partialLow (i : Fin 3) : Sobolev k E →L[ℝ] X E := HartleySpace.partialDeriv _ i

abbrev form (Q : E →L[ℝ] E →L[ℝ] ℝ) : X E →L[ℝ] X E →L[ℝ] X ℝ :=
  HartleySpace.bilinear Q

def square (Q : E →L[ℝ] E →L[ℝ] ℝ) (f : X E) : X ℝ := form Q f f

/-- Dissipation field, the square of the gradient. -/
def diss (Q : E →L[ℝ] E →L[ℝ] ℝ) (f : Sobolev k E) : X ℝ :=
  ∑ i, square Q (partialLow i f)

/-- Right derivative equals Laplacian plus source (at a given time),
in H²; used with `k ≥ 4`. -/
def HasSource (f : ℝ → Sobolev k E) (s : ℝ) (g : X E) : Prop :=
  HasDerivWithinAt (fun t => low (f t)) (HartleySpace.coordLaplacian _ (f s) + g) (Ioi s) s

/-- Heat (`t ≥ 0`) and evaluate. -/
def read [FiniteDimensional ℝ E] (t : ℝ) (x : R3) : X E →L[ℝ] E :=
  (HartleySpace.eval order2 x).comp (HartleySpace.heat t)

theorem continuous_square (Q : E →L[ℝ] E →L[ℝ] ℝ) : Continuous (square Q) :=
  (form Q).continuous.clm_apply continuous_id

variable [FiniteDimensional ℝ E]

theorem read_apply (t : ℝ) (x : R3) (f : X E) : read t x f = HartleySpace.heat t f x :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem low_apply (hk : 2 ≤ k) (f : Sobolev k E) (x : R3) : low f x = f x :=
  congrFun (HartleySpace.coe_toWeight (Weight.polynomial_mono hk) f) x

theorem form_apply (Q : E →L[ℝ] E →L[ℝ] ℝ) (f g : X E) (x : R3) :
    form Q f g x = Q (f x) (g x) :=
  HartleySpace.bilinear_apply order2 Q f g x

theorem square_apply (Q : E →L[ℝ] E →L[ℝ] ℝ) (f : X E) (x : R3) :
    square Q f x = Q (f x) (f x) :=
  form_apply ..

theorem cdOne (hk : 3 ≤ k) (f : Sobolev k E) : ContDiff ℝ 1 f := by
  simpa using HartleySpace.contDiff (k := 1) hk f

theorem cdTwo (hk : 4 ≤ k) (f : Sobolev k E) : ContDiff ℝ 2 f := by
  simpa using HartleySpace.contDiff (k := 2) hk f

theorem partial_apply (hk : 3 ≤ k) (i : Fin 3) (f : Sobolev k E) (x : R3) :
    partialLow i f x = partialDeriv i f x :=
  HartleySpace.partialDeriv_apply (Weight.polynomial_mono hk) i (cdOne hk f) x

theorem diss_apply (Q : E →L[ℝ] E →L[ℝ] ℝ) (f : Sobolev k E) (hk : 3 ≤ k) (x : R3) :
    diss Q f x = ∑ i, Q (partialDeriv i f x) (partialDeriv i f x) := by
  simp only [diss, HartleySpace.sum_apply order2, square_apply, partial_apply hk]

variable {s t : ℝ}

theorem read_zero (x : R3) (f : X E) : read 0 x f = f x := by
  rw [read_apply, HartleySpace.heat_zero]

theorem read_heat (hs : 0 ≤ s) (ht : 0 ≤ t) (x : R3) (f : X E) :
    read s x (HartleySpace.heat t f) = read (s + t) x f := by
  rw [read_apply, read_apply, HartleySpace.heat_add hs ht]

omit [FiniteDimensional ℝ E] in
theorem low_heat (hk : 2 ≤ k) (ht : 0 ≤ t) (f : Sobolev k E) :
    low (HartleySpace.heat t f) = HartleySpace.heat t (low f) :=
  (HartleySpace.heat_toWeight (Weight.polynomial_mono hk) ht f).symm

theorem continuousOn_read {α : Type*} [TopologicalSpace α] {S : Set α} {r : α → ℝ}
    {f : α → X E} (hr : ContinuousOn r S) (hf : ContinuousOn f S)
    (hr₀ : ∀ a ∈ S, 0 ≤ r a) (x : R3) :
    ContinuousOn (fun a => read (r a) x (f a)) S := by
  have h := (HartleySpace.eval order2 x).continuous.comp_continuousOn
    (HartleySpace.continuousOn_heat hr hf hr₀)
  exact h

/-! ### Heat equation with source -/

theorem generated (hk : 4 ≤ k) :
    IsGenerated (low (E := E) (k := k))
      (HartleySpace.coordLaplacian (.polynomial 2)) HartleySpace.heat := by
  have ho : (Weight.polynomial 2).up 2 ≤ .polynomial k := Weight.polynomial_mono hk
  simpa using SobolevSolution.generated (E := E) ho zero_lt_one

/-- Duhamel formula implies PDE (in H²). -/
theorem hasSource (hk : 4 ≤ k) {T : ℝ} {u : ℝ → Sobolev k E} {F : ℝ → X E}
    (hu : ContinuousOn u (Icc 0 T)) (hc : ContinuousOn F (Icc 0 T)) (f : X E)
    (h : ∀ t ∈ Icc 0 T, low (u t) = HartleySpace.heat t f +
      ∫ r in 0..t, HartleySpace.heat (t - r) (F r))
    (hs : s ∈ Ico 0 T) :
    HasSource u s (F s) := by
  apply ((generated hk).hasDeriv hu hc f (by simpa only [sub_zero])
    ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
  exact mem_of_superset (Icc_mem_nhdsGT hs.2) (Icc_subset_Icc_left hs.1)

section Square

variable {Q : E →L[ℝ] E →L[ℝ] ℝ}

theorem low_square (f : Sobolev k E) (hk : 2 ≤ k) :
    low (HartleySpace.bilinear Q f f) = square Q (low f) :=
  HartleySpace.ext fun x => by
    rw [low_apply hk, square_apply, low_apply hk, HartleySpace.bilinear_apply (polynomial_order hk)]

/-- Applying the heat operator to the square gives
`2*(⟨field, source⟩ - dissipation)`. -/
theorem HasSource.square_source {f : ℝ → Sobolev k E} {g : X E} (hk : 4 ≤ k)
    (h : HasSource f s g) (hsym : ∀ a b, Q a b = Q b a) :
    HasSource (fun t => HartleySpace.bilinear Q (f t) (f t)) s
      ((2 : ℝ) • (form Q (low (f s)) g - diss Q (f s))) := by
  have hk2 : 2 ≤ k := by omega
  let z := HartleySpace.bilinear Q (f s) (f s)
  have ez : (z : R3 → ℝ) = fun x => Q (f s x) (f s x) :=
    funext (HartleySpace.bilinear_apply (polynomial_order hk2) Q _ _)
  unfold HasSource at *
  simp_rw [low_square _ hk2]
  apply (((form Q).hasFDerivAt.comp_hasDerivWithinAt s h).clm_apply h).congr_deriv
  refine HartleySpace.ext fun x => ?_
  simp only [HartleySpace.add_apply order2, HartleySpace.sub_apply order2,
    HartleySpace.smul_apply order2, smul_eq_mul,
    Function.comp_apply, form_apply, low_apply hk2, diss_apply Q (f s) (by omega)]
  have ho : (Weight.polynomial 2).up 2 ≤ .polynomial k := Weight.polynomial_mono hk
  rw [HartleySpace.coordLaplacian_apply ho (cdTwo hk (f s)),
    HartleySpace.coordLaplacian_apply ho (cdTwo hk z), ez,
    lap_square hsym (cdTwo hk (f s)), hsym, map_add]
  ring

end Square

/-- Testing against the backwards kernel. -/
theorem HasSource.test {f : ℝ → Sobolev k E} {g : X E}
    (h : HasSource f s g) (hk : 4 ≤ k) (hs : s < t) (x : R3) :
    HasDerivWithinAt (fun u => read (t - u) x (low (f u))) (read (t - s) x g) (Ici s) s :=
  hasDerivWithinAt_Ioi_iff_Ici.mp <|
    (HartleySpace.eval order2 x).hasFDerivAt.comp_hasDerivWithinAt s ((generated hk).back_deriv hs h)

/-- Localized energy identity. -/
theorem HasSource.energy {f : ℝ → Sobolev k E} {g : X E}
    {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (h : HasSource f s g) (hk : 4 ≤ k) (hsym : ∀ a b, Q a b = Q b a) (hs : s < t) (x : R3) :
    HasDerivWithinAt (fun u => read (t - u) x (square Q (low (f u))))
      (2 * (read (t - s) x (form Q (low (f s)) g) - read (t - s) x (diss Q (f s)))) (Ici s) s := by
  simpa only [low_square _ (show 2 ≤ k by omega), map_smul, map_sub, smul_eq_mul] using
    (h.square_source hk hsym).test hk hs x

theorem heat_source (hk : 4 ≤ k) (f : Sobolev k E) (hs : s ∈ Ico 0 t) :
    HasSource (fun t => HartleySpace.heat t f) s 0 := by
  refine hasSource hk ((HartleySpace.continuousOn_heat_const f).mono Icc_subset_Ici_self)
    continuousOn_const (low f) ?_ hs
  intro r hr
  simp [low_heat (show 2 ≤ k by omega) hr.1]

/-- Elementary comparison tool, so we need only right derivatives
on the open interval. -/
theorem compare_right {a b : ℝ} {F : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hder : ∀ s ∈ Ioo a b, ∃ d, HasDerivWithinAt F d (Ici s) s ∧ d ≤ 0) :
    F b ≤ F a := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have hae : Icc a b ∈ 𝓝[>] a := Icc_mem_nhdsGT hab
  apply ge_of_tendsto ((hc a ⟨le_rfl, hab.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem hae))
  filter_upwards [hae, self_mem_nhdsWithin] with z hz hz'
  apply image_le_of_liminf_slope_right_le_deriv_boundary
    (B := fun _ => F z) (B' := fun _ => 0)
    (hc.mono (Icc_subset_Icc_left hz.1)) le_rfl continuousOn_const
    (fun _ _ => hasDerivWithinAt_const ..) _ ⟨hz.2, le_rfl⟩
  intro s hs r hr
  obtain ⟨d, hd, h⟩ := hder s ⟨lt_of_lt_of_le hz' hs.1, hs.2⟩
  exact hd.liminf_right_slope_le (h.trans_lt hr)

/-! ## Reverse Poincaré -/

omit [FiniteDimensional ℝ E] in
theorem partial_heat (hk : 3 ≤ k) (ht : 0 ≤ t) (i : Fin 3) (f : Sobolev k E) :
    partialLow i (HartleySpace.heat t f) = HartleySpace.heat t (partialLow i f) := by
  have hw : (Weight.polynomial 2).up 1 ≤ .polynomial k := Weight.polynomial_mono hk
  refine ((f.hasHart.heat ht).partialDeriv hw i).eq
    ((f.hasHart.partialDeriv hw i).heat ht) fun ξ => ?_
  rw [smul_comm]
  simp [heatSymbol]

/-! ### Positivity and Jensen -/

theorem read_le (ht : 0 ≤ t) (x : R3) (f : X ℝ) {B : ℝ} (h : ∀ y, f y ≤ B) :
    read t x f ≤ B := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [read_zero]; exact h x
  rw [read_apply, show HartleySpace.heat t f = HartleySpace.heatTo _ t f from rfl,
    heatTo_eq _ ht, KernelOperators.heat_eq ht]
  have hi : Integrable (fun y => gaussianKernel t y • f (x - y)) :=
    integrable_heat (z := t) ht (by norm_num) (HartleySpace.memLp f) [] x
  have ga := integral_gaussianKernel (d := 3) (z := t) ht
  have gi := integrable_gaussianKernel (d := 3) (z := t) ht
  calc
    _ ≤ ∫ y : R3, gaussianKernel t y * B := integral_mono hi (gi.mul_const B)
      fun y => mul_le_mul_of_nonneg_left (h _) (gaussianKernel_nonneg ..)
    _ = B := by rw [integral_mul_const, ga, one_mul]

theorem read_le_add (ht : 0 ≤ t) (x : R3) (f g : X ℝ) {B : ℝ} (h : ∀ y, f y ≤ g y + B) :
    read t x f ≤ read t x g + B := by
  rw [← sub_le_iff_le_add', ← map_sub]
  apply read_le ht
  intro y
  rw [HartleySpace.sub_apply order2]
  exact sub_le_iff_le_add'.mpr (h y)

theorem read_mono (ht : 0 ≤ t) (x : R3) (f g : X ℝ) (h : ∀ y, f y ≤ g y) :
    read t x f ≤ read t x g := by
  simpa using read_le_add ht x f g (B := 0) (by simpa)

theorem read_nonneg (ht : 0 ≤ t) (x : R3) (f : X ℝ) (h : ∀ y, 0 ≤ f y) :
    0 ≤ read t x f := by
  rw [← map_zero (read t x)]
  exact read_mono ht x 0 f (by simpa only [HartleySpace.zero_apply order2])

theorem read_map (ht : 0 ≤ t) (x : R3) (L : E →L[ℝ] ℝ) (f : X E) :
    read t x (HartleySpace.map L f) = L (read t x f) := by
  rw [read_apply, read_apply, ← SobolevSolution.heat_map _ _ ht, HartleySpace.map_apply order2]

theorem read_jensen (ht : 0 ≤ t) (x : R3) (f : X E) {Q : E →L[ℝ] E →L[ℝ] ℝ}
    (hsym : ∀ a b, Q a b = Q b a) (hpos : ∀ a, 0 ≤ Q a a) :
    Q (read t x f) (read t x f) ≤ read t x (square Q f) := by
  let b := read t x f
  have h := read_le_add ht x ((2 : ℝ) • HartleySpace.map (Q b) f) (square Q f)
    (B := Q b b) (by
      intro y
      rw [HartleySpace.smul_apply order2, smul_eq_mul, HartleySpace.map_apply order2, square_apply]
      have hp := hpos (f y - b)
      simp only [map_sub, sub_apply, hsym (f y) b] at hp
      linarith)
  rw [map_smul, read_map ht, smul_eq_mul] at h
  unfold b at h
  linarith

variable (Q : E →L[ℝ] E →L[ℝ] ℝ)

theorem read_square_nonneg (hpos : ∀ a, 0 ≤ Q a a) (ht : 0 ≤ t) (x : R3) (f : X E) :
    0 ≤ read t x (square Q f) :=
  read_nonneg ht x _ fun y => by rw [square_apply]; exact hpos _

variable (t : ℝ) (x : R3) (f : Sobolev k E)

/-! ### Energy along the free heat flow -/

def energy (s : ℝ) : ℝ :=
  read (t - s) x (square Q (low (HartleySpace.heat s f)))

omit [FiniteDimensional ℝ E] in
theorem energy_zero : energy Q t x f 0 = read t x (square Q (low f)) := by
  rw [energy, sub_zero, HartleySpace.heat_zero]

omit [FiniteDimensional ℝ E] in
theorem continuous_energy : ContinuousOn (energy Q t x f) (Icc 0 t) := by
  unfold energy
  apply continuousOn_read (continuousOn_const.sub continuousOn_id) _ (fun s hs =>
    sub_nonneg.mpr hs.2)
  exact (continuous_square Q).comp_continuousOn (low.continuous.comp_continuousOn
    ((HartleySpace.continuousOn_heat_const f).mono Icc_subset_Ici_self))

theorem energy_deriv (hk : 4 ≤ k) (hsym : ∀ a b, Q a b = Q b a) (hs : s ∈ Ico 0 t) :
    HasDerivWithinAt (energy Q t x f)
      (-(2 * read (t - s) x (diss Q (HartleySpace.heat s f)))) (Ici s) s := by
  apply ((heat_source hk f hs).energy hk hsym hs.2 x).congr_deriv
  rw [map_zero, map_zero, zero_sub, mul_neg]

variable {t}

theorem energy_nonneg (hpos : ∀ a, 0 ≤ Q a a) (hs : s ≤ t) : 0 ≤ energy Q t x f s :=
  read_square_nonneg Q hpos (sub_nonneg.mpr hs) x _

/-- The dissipation at each step controls a squared partial after
heating, by Jensen and commutation. Integrating via the energy identity
(i.e. making a decreasing quantity) gives reverse Poincaré. -/
theorem reverse_poincare (hk : 4 ≤ k) (hsym : ∀ a b, Q a b = Q b a) (hpos : ∀ a, 0 ≤ Q a a)
    (ht : 0 ≤ t) (i : Fin 3) :
    2 * t * Q (read t x (partialLow i f)) (read t x (partialLow i f)) ≤
      read t x (square Q (low f)) := by
  let b := Q (read t x (partialLow i f)) (read t x (partialLow i f))
  let F s := energy Q t x f s + 2 * s * b
  have h : F t ≤ F 0 := by
    refine compare_right ht ?_ ?_
    · exact (continuous_energy Q t x f).add (by fun_prop)
    intro s hs
    refine ⟨_, (energy_deriv Q t x f hk hsym ⟨hs.1.le, hs.2⟩).fun_add
      (((hasDerivWithinAt_id s (Ici s)).const_mul _).mul_const _), ?_⟩
    have hr := sub_nonneg.mpr hs.2.le
    have h := read_jensen hr x (partialLow i (HartleySpace.heat s f)) hsym hpos
    have eq : read (t - s) x (partialLow i (HartleySpace.heat s f)) = read t x (partialLow i f) := by
      rw [partial_heat (show 3 ≤ k by omega) hs.1.le, read_heat hr hs.1.le, sub_add_cancel]
    rw [eq] at h
    have hd : b ≤ read (t - s) x (diss Q (HartleySpace.heat s f)) := by
      apply h.trans
      rw [diss, map_sum]
      exact Finset.single_le_sum
        (f := fun i => read (t - s) x (square Q (partialLow i (HartleySpace.heat s f))))
        (fun _ _ => read_square_nonneg Q hpos hr x _) (Finset.mem_univ i)
    linarith
  dsimp [F] at h
  rw [energy_zero] at h
  unfold b at h
  linarith [energy_nonneg Q x f hpos (le_refl t)]

theorem energy_le (hk : 2 ≤ k) (hsym : ∀ a b, Q a b = Q b a) (hpos : ∀ a, 0 ≤ Q a a)
    (hs : s ∈ Icc 0 t) :
    energy Q t x f s ≤ read t x (square Q (low f)) := by
  have hr := sub_nonneg.mpr hs.2
  rw [energy, low_heat hk hs.1]
  calc
    _ ≤ read (t - s) x (HartleySpace.heat s (square Q (low f))) := by
      apply read_mono hr
      intro y
      rw [square_apply]
      simpa only [read_apply] using read_jensen hs.1 y (low f) hsym hpos
    _ = _ := by rw [read_heat hr hs.1, sub_add_cancel]

abbrev pdFour (i : Fin 3) : Sobolev 5 E →L[ℝ] Sobolev 4 E :=
  HartleySpace.partialDeriv _ i

theorem pdFour_apply (i : Fin 3) (g : Sobolev 5 E) (y : R3) :
    pdFour i g y = partialDeriv i g y :=
  HartleySpace.partialDeriv_apply (v := .polynomial 4)
    (w := .polynomial 5) le_rfl i (cdOne (by decide) g) y

def hess (i j : Fin 3) (g : Sobolev 5 E) : X E := partialLow i (pdFour j g)

theorem hess_apply (i j : Fin 3) (g : Sobolev 5 E) (y : R3) :
    hess i j g y = partialDeriv i (partialDeriv j g) y := by
  rw [hess, partial_apply (k := 4) (by decide), funext (pdFour_apply j g)]

/-- Double application, splitting heat duration at the midpoint. -/
theorem hess_poincare (g : Sobolev 5 E) (hsym : ∀ a b, Q a b = Q b a)
    (hpos : ∀ a, 0 ≤ Q a a) (ht : 0 ≤ t) (i j : Fin 3) :
    t ^ 2 * Q (read t x (hess i j g)) (read t x (hess i j g)) ≤
      read t x (square Q (low g)) := by
  have ht' : 0 ≤ t / 2 := by positivity
  have ht2 : 2 * (t / 2) = t := by ring
  have h := reverse_poincare Q x (HartleySpace.heat (t / 2) (pdFour j g)) le_rfl hsym hpos ht' i
  rw [ht2, partial_heat (k := 4) (by decide) ht',
    read_heat ht' ht', add_halves] at h
  rw [sq, mul_assoc]
  apply (mul_le_mul_of_nonneg_left h ht).trans
  have e : low (pdFour j g) = partialLow j g := HartleySpace.ext fun y => by
    rw [low_apply (k := 4) (by decide), pdFour_apply, partial_apply (k := 5) (by decide)]
  rw [← smul_eq_mul t, ← map_smul, low_heat (k := 4) (by decide) ht', e]
  calc
    _ ≤ read (t / 2) x (HartleySpace.heat (t / 2) (square Q (low g))) := by
      apply read_mono ht'
      intro y
      rw [HartleySpace.smul_apply order2, smul_eq_mul, square_apply]
      simpa only [read_apply, ht2] using
        reverse_poincare Q y g (by decide) hsym hpos ht' j
    _ = _ := by rw [read_heat ht' ht', add_halves]

end Energy

/-!
## A localized Leray estimate

If d = div V and w = P d,
`H_r |w|² ≤ 4 H_r |d|² + C ‖V‖∞²/r` pointwise.

The error is low-frequency in origin: to get it, besides
solenoidality and the curl identity, use only
`√t ‖H_t w‖∞ ≤ K ‖V‖∞`, by Stokes kernel scaling. The proof
is via heat variance along the flows from d and w, exploiting
the curl identity and solenoidality at positive times to write the
bad part of the derivative of
`H_{r-t} ( |H_t w|² - 2 |H_t d|² )`
as a Hessian term.

Here `K` is a constant in the Stokes bound (`KernelBound`).
`local_vector` gives the argument, `local_leray` the result.
-/

abbrev Tensor := Mat 3 3 ℝ

/-- Stokes kernel sup estimate with constant K. -/
structure KernelBound (K : ℝ) : Prop where
  one_le : 1 ≤ K
  bound {t b : ℝ} (ht : 0 < t)
    (f : Sobolev 6 Tensor) (hf : ∀ x, ‖f x‖ ≤ b) (x : R3) :
    ‖HartleySpace.stokesTo (.polynomial 5) t f x‖ ≤ K * b / √t

variable {K : ℝ}

theorem KernelBound.pos (h : KernelBound K) : 0 < K := zero_lt_one.trans_le h.one_le

theorem exists_kernelBound : ∃ K, KernelBound K := by
  obtain ⟨C, hC, h⟩ := oseen_estimate₀ zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro t b ht f hf x
  have H := h ht
  rw [one_mul, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow] at H
  rw [stokesTo_eq _ ht]
  exact (H.apply hf x).trans (by rw [mul_left_comm, div_eq_mul_inv, mul_assoc])

/-! ### Pointwise cancellation -/

theorem curl_bound (u : R3 → R3) (x : R3) :
    ‖curl u x‖ ^ 2 ≤ 2 * ∑ i, ‖partialDeriv i u x‖ ^ 2 := by
  let a (i j : Fin 3) := partialDeriv i u x j
  have h : 0 ≤ ∑ i, ∑ j, (a i j + a j i) ^ 2 := by positivity
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [Finset.sum_comm (f := fun i j => (a j i) ^ 2)] at h
  have ss : ∑ i, ‖partialDeriv i u x‖ ^ 2 = ∑ i, ∑ j, (a i j) ^ 2 := by
    simp [a, EuclideanSpace.norm_sq_eq]
  rw [← ss] at h
  unfold a at h
  linear_combination h / 2 - pd_sq_eq_curl_sq_add u x

theorem stress_identity_scalar (u : Fin 3 → R3 → ℝ) (hu : ∀ i, ContDiff ℝ 2 (u i))
    (hd : ∀ x, ∑ i, partialDeriv i (u i) x = 0) (x : R3) :
    ∑ i, ∑ j, partialDeriv i (partialDeriv j (fun y => u j y * u i y)) x =
      ∑ i, ∑ j, partialDeriv i (u j) x * partialDeriv j (u i) x := by
  have df i := (hu i).differentiable (by norm_num)
  have ddf i j := (contDiff_partialDeriv (hu i) j (m := 1) (by norm_num)).differentiable one_ne_zero
  have inner i :
      (fun y => ∑ j, partialDeriv j (fun z => u j z * u i z) y) =
      (fun y => ∑ j, u j y * partialDeriv j (u i) y) := by
    funext y
    simp only [partialDeriv_mul _ (df _ y) (df _ y), Finset.sum_add_distrib, ← Finset.sum_mul, hd,
      zero_mul, zero_add]
  have row i :
      ∑ j, partialDeriv i (partialDeriv j (fun y => u j y * u i y)) x =
        (∑ j, partialDeriv i (u j) x * partialDeriv j (u i) x) +
          ∑ j, u j x * partialDeriv j (partialDeriv i (u i)) x := by
    rw [← partialDeriv_sum, inner, partialDeriv_sum, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_mul _ (df _ x) (ddf _ _ x), partialDeriv_comm i j (hu i).contDiffAt]
    · exact fun _ _ => (df _ x).mul (ddf _ _ x)
    · intro j _
      exact (contDiff_partialDeriv ((hu j).mul (hu i)) j (m := 1)
        (by norm_num)).differentiable one_ne_zero x
  simp only [row, Finset.sum_add_distrib, add_eq_left]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, ← partialDeriv_sum _ (fun i _ => ddf i i x),
    funext hd, partialDeriv_const, mul_zero]

theorem pointwise {u v : R3 → R3} (hu : ContDiff ℝ 2 u) (hd : coordDivergence u = 0)
    (hc : curl u = curl v) (x : R3) :
    (∑ i, ‖partialDeriv i u x‖ ^ 2) - 2 * ∑ i, ‖partialDeriv i v x‖ ^ 2 ≤
      ∑ i, ∑ j, partialDeriv i (partialDeriv j (fun y => u y j * u y i)) x := by
  have df := hu.differentiable (by norm_num)
  rw [pd_sq_eq_curl_sq_add, hc, stress_identity_scalar (fun i y => u y i)]
  · simp only [partialDeriv_val _ (df x)]
    linarith [curl_bound v x]
  · exact fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  · intro y
    simp only [partialDeriv_val _ (df y)]
    exact congrFun hd y

/-! ### Energy bound -/

abbrev vecQ : R3 →L[ℝ] R3 →L[ℝ] ℝ := dotCLM ℝ

theorem vec_sym (v w : R3) : vecQ v w = vecQ w v := dot_comm v w

theorem vec_self (v : R3) : vecQ v v = ‖v‖ ^ 2 := dot_self v

theorem vec_pos (v : R3) : 0 ≤ vecQ v v := by rw [vec_self]; exact sq_nonneg _

local notation "prodQ" => ContinuousLinearMap.mul ℝ ℝ

local notation "Vect" => Sobolev 5 R3

def stress (u : Vect) (i j : Fin 3) : Sobolev 5 ℝ :=
  HartleySpace.bilinear prodQ (HartleySpace.map (EuclideanSpace.proj j) u)
    (HartleySpace.map (EuclideanSpace.proj i) u)

theorem stress_bound (u : R3) {B : ℝ} (hb : ‖u‖ ≤ B) (i j : Fin 3) :
    (u j * u i) ^ 2 ≤ B ^ 2 * ‖u‖ ^ 2 := by
  rw [mul_pow, ← sq_abs (u j), ← sq_abs (u i)]
  gcongr
  · exact (PiLp.norm_apply_le u j).trans hb
  · exact PiLp.norm_apply_le u i

theorem stress_eq (u : Vect) (i j : Fin 3) :
    (stress u i j : R3 → ℝ) = fun y => u y j * u y i := by
  funext y
  have ho : 2 ≤ (Weight.polynomial 5).order := by decide
  rw [stress, HartleySpace.bilinear_apply ho, HartleySpace.map_apply ho, HartleySpace.map_apply ho]
  rfl

theorem hess_stress_bound {r B : ℝ} (hr : 0 < r) (x : R3) (u : Vect)
    (hb : 0 ≤ B) (hu : ∀ y, ‖u y‖ ≤ B) (i j : Fin 3) :
    read r x (hess i j (stress u i j)) ≤ B * √(read r x (square vecQ (low u))) / r := by
  let g := stress u i j
  have h : 0 ≤ read r x (square vecQ (low u)) := read_square_nonneg _ vec_pos hr.le x _
  rw [le_div_iff₀' hr]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow B, Real.sq_sqrt h]
  have hp := hess_poincare prodQ x g (fun a b => mul_comm ..)
    (fun a => mul_self_nonneg a) hr.le i j
  rw [sq (read r x _)]
  apply hp.trans
  rw [← smul_eq_mul, ← map_smul]
  apply read_mono hr.le
  intro y
  rw [HartleySpace.smul_apply order2, smul_eq_mul, square_apply, square_apply,
    low_apply (k := 5) (by decide), low_apply (k := 5) (by decide), vec_self]
  change g y * g y ≤ _
  rw [← sq, stress_eq]
  exact stress_bound _ (hu y) _ _

/-- The bad term for the energy derivative is controlled by
second derivatives on the stress. -/
theorem diss_bound {r B : ℝ} (hr : 0 < r) (x : R3) (u v : Vect)
    (hb : 0 ≤ B) (hu : ∀ y, ‖u y‖ ≤ B)
    (hd : coordDivergence u = 0) (hc : curl u = curl v) :
    read r x (diss vecQ u) - 2 * read r x (diss vecQ v) ≤
      9 * (B * √(read r x (square vecQ (low u))) / r) := by
  calc
    _ ≤ read r x (∑ i, ∑ j, hess i j (stress u i j)) := by
      rw [← smul_eq_mul, ← map_smul, ← map_sub]
      apply read_mono hr.le
      intro y
      simp only [HartleySpace.sub_apply order2, HartleySpace.smul_apply order2, smul_eq_mul,
        diss_apply (k := 5) _ _
          (by decide), vec_self, HartleySpace.sum_apply order2, hess_apply, stress_eq]
      exact pointwise (cdTwo (by decide) u) hd hc y
    _ ≤ _ := by
      simp_rw [map_sum]
      apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        hess_stress_bound hr x u hb hu i j).trans
      simp
      exact le_of_eq (by ring)

/-- Integrate against a `1 / √s` upper bound, absorb square root.
`F` here and below uses the signs suited to the one-sided bound. -/
theorem compare_variance (r B D Y : ℝ) (hr : 0 < r) (hY : 0 ≤ Y)
    (F : ℝ → ℝ) (hc : ContinuousOn F (Icc 0 r))
    (h0 : F 0 = 2 * D - Y) (hl : -(2 * B ^ 2 / r) ≤ F (r / 2))
    (hd : ∀ s ∈ Ioo 0 (r / 2), ∃ d, HasDerivWithinAt F d (Ici s) s ∧
      d ≤ 36 * B * √Y / (r * √s)) :
    Y ≤ 4 * D + 6000 * B ^ 2 / r := by
  let C := 72 * B * √Y / r
  have half : r / 2 ≤ r := by linarith
  have h : F (r / 2) - C * √(r / 2) ≤ F 0 - C * √0 := by
    apply compare_right (F := fun s => F s - C * √s) (by positivity)
      ((hc.mono (Icc_subset_Icc_right half)).sub (by fun_prop))
    intro s hs
    obtain ⟨d, fd, h⟩ := hd s hs
    refine ⟨_, fd.fun_sub (((Real.hasDerivAt_sqrt hs.1.ne').const_mul C).hasDerivWithinAt),
      sub_nonpos.mpr (h.trans ?_)⟩
    exact le_of_eq (by unfold C; ring)
  rw [h0, Real.sqrt_zero, mul_zero, sub_zero] at h
  have cross : 2 * (C * √(r / 2)) ≤ Y + 2592 * B ^ 2 / r := by
    have e := two_mul_le_add_sq (√(r / 2) * √Y) (36 * B)
    rw [mul_pow, Real.sq_sqrt (half_pos hr).le, Real.sq_sqrt hY] at e
    unfold C
    field_simp
    linear_combination 2 * e
  have : 0 ≤ B ^ 2 / r := by positivity
  linear_combination 2 * hl + 2 * h + cross + 3404 * this

/-- Compare localized energies of fields whose heated curls agree.
To control the square of `u`, use also that it is solenoidal and
controlled after heating (as in the Stokes bound). -/
theorem local_vector (u v : Vect) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ s : ℝ, 0 < s → ∀ y, ‖HartleySpace.heat s u y‖ ≤ B / √s)
    (hd : ∀ s : ℝ, 0 < s → coordDivergence (HartleySpace.heat s u) = 0)
    (hc : ∀ s : ℝ, 0 < s → curl (HartleySpace.heat s u) = curl (HartleySpace.heat s v))
    {r : ℝ} (hr : 0 < r) (x : R3) :
    read r x (square vecQ (low u)) ≤
      4 * read r x (square vecQ (low v)) + 6000 * B ^ 2 / r := by
  let F s := 2 * energy vecQ r x v s - energy vecQ r x u s
  have half : r / 2 ≤ r := by linarith
  have hp : 0 < r / 2 := half_pos hr
  refine compare_variance r B _ _ hr (read_square_nonneg vecQ vec_pos hr.le x _) F
    ((continuousOn_const.mul (continuous_energy vecQ r x v)).sub (continuous_energy _ _ _ _))
    (by simp [F, energy_zero]) ?_ ?_
  · have ev := energy_nonneg vecQ x v vec_pos half
    have eu : energy vecQ r x u (r / 2) ≤ 2 * B ^ 2 / r := by
      refine read_le (sub_nonneg.mpr half) x _ fun y => ?_
      rw [square_apply, low_apply (k := 5) (by decide), vec_self]
      apply (pow_le_pow_left₀ (norm_nonneg _) (hu _ hp y) 2).trans
      rw [div_pow, Real.sq_sqrt hp.le]
      exact le_of_eq (by ring)
    unfold F
    linear_combination eu + 2 * ev
  · intro s hs
    have sr := hs.2.trans_le half
    have der (f : Vect) := energy_deriv vecQ r x f (by decide) vec_sym ⟨hs.1.le, sr⟩
    refine ⟨_, ((der v).const_mul 2).fun_sub (der u), ?_⟩
    have spos := hs.1
    have h := diss_bound (sub_pos.mpr sr) x (HartleySpace.heat s u) (HartleySpace.heat s v)
      (by positivity : 0 ≤ B / √s) (hu s spos) (hd s spos) (hc s spos)
    have sq := Real.sqrt_le_sqrt
      (energy_le vecQ x u (by decide) vec_sym vec_pos ⟨spos.le, sr.le⟩)
    have step := div_le_div₀ (mul_nonneg (show 0 ≤ B / √s by positivity)
      (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left sq (by positivity))
      hp (show r / 2 ≤ r - s by linarith only [hs.2])
    unfold energy at step
    linear_combination 2 * h + 18 * step

/-! ### Localized Leray -/

abbrev Div : Sobolev 6 Tensor →L[ℝ] Vect := HartleySpace.matrixDivergence (.polynomial 5)

/-- Leray projection of the tensor divergence. -/
def projected : Sobolev 6 Tensor →L[ℝ] Vect := HartleySpace.leray.comp Div

theorem heat_projected (f : Sobolev 6 Tensor) {s : ℝ} (hs : 0 ≤ s) :
    HartleySpace.heat s (projected f) = HartleySpace.stokesTo (.polynomial 5) s f :=
  (HartleySpace.stokesTo_eq_heat (v := .polynomial 5) hs le_rfl f).symm

theorem curl_leray (u : Vect) : curl (HartleySpace.leray u) = curl u := by
  have h : (Weight.polynomial 4).up 1 ≤ .polynomial 5 := le_rfl
  have e (v : Vect) := funext (HartleySpace.curl_apply h (cdOne (by decide) v))
  rw [← e, ← e u, HartleySpace.curl_leray h]

/-- Localized energy estimate for `P div f`, via comparison to `div f`. -/
theorem local_leray (hK : KernelBound K) (f : Sobolev 6 Tensor)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ y, ‖f y‖ ≤ b)
    {r : ℝ} (hr : 0 < r) (x : R3) :
    read r x (square vecQ (low (projected f))) ≤
      4 * read r x (square vecQ (low (Div f))) + 6000 * (K * b) ^ 2 / r := by
  refine local_vector (projected f) (Div f) (mul_nonneg hK.pos.le hb) ?_ ?_ ?_ hr x
  · intro s hs
    rw [heat_projected f hs.le]
    exact hK.bound hs _ hf
  · intro s hs
    rw [heat_projected f hs.le, stokesTo_eq _ hs]
    exact coordDivergence_stokes (z := s) hs (by norm_num) (HartleySpace.memLp f)
  · intro s hs
    have e : HartleySpace.leray (HartleySpace.heat s (Div f)) = HartleySpace.heat s (projected f) :=
      HartleySpace.leray_heatTo hs.le (fun _ => le_rfl) (Div f)
    rw [← e, curl_leray]

/-! ### Comparison with potential dissipation -/

section

/-- Hilbert–Schmidt pairing; estimates also use operator norm. -/
def tensorQ : Tensor →L[ℝ] Tensor →L[ℝ] ℝ :=
  ∑ i, vecQ.bilinearComp (matDivCoeff i) (matDivCoeff i)

theorem tensor_apply (A B : Tensor) :
    tensorQ A B = ∑ i, dot (A (unitVec i)) (B (unitVec i)) := by
  simp [tensorQ, vecQ]

theorem tensor_sym (A B : Tensor) : tensorQ A B = tensorQ B A := by
  simp [tensor_apply, dot_comm]

theorem tensor_self (A : Tensor) : tensorQ A A = ∑ i, ‖A (unitVec i)‖ ^ 2 := by
  simp [tensor_apply, dot_self]

theorem tensor_pos (A : Tensor) : 0 ≤ tensorQ A A := by rw [tensor_self]; positivity

theorem tensor_bound (A B : Tensor) : tensorQ A B ≤ 3 * (‖A‖ * ‖B‖) := by
  rw [tensor_apply]
  have h (A : Tensor) (i : Fin 3) : ‖A (unitVec i)‖ ≤ ‖A‖ := by simpa using A.le_opNorm (unitVec i)
  calc
    _ ≤ ∑ _i : Fin 3, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (Real.le_norm_self _).trans
      exact (norm_dot_le ..).trans (mul_le_mul (h A i) (h B i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp

theorem tensor_trace_le (A : Fin 3 → Tensor) :
    ‖∑ i, A i (unitVec i)‖ ^ 2 ≤ 3 * ∑ i, tensorQ (A i) (A i) := by
  calc
    _ ≤ (∑ i, ‖A i (unitVec i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
    _ ≤ 3 * ∑ i, ‖A i (unitVec i)‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1)
        (fun i => ‖A i (unitVec i)‖)
    _ ≤ _ := by
      gcongr with i
      rw [tensor_self]
      exact Finset.single_le_sum (f := fun j => ‖A i (unitVec j)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end

theorem div_energy (f : Sobolev 6 Tensor) {r : ℝ} (hr : 0 ≤ r) (x : R3) :
    read r x (square vecQ (low (Div f))) ≤ 3 * read r x (diss tensorQ f) := by
  rw [← smul_eq_mul, ← map_smul]
  refine read_mono hr x _ _ fun y => ?_
  rw [square_apply, low_apply (k := 5) (by decide), vec_self, Div, HartleySpace.smul_apply order2,
    smul_eq_mul, diss_apply (k := 6) _ _ (by decide),
    HartleySpace.matrixDivergence_apply (v := .polynomial 5)
      (w := .polynomial 6) le_rfl (cdOne (by decide) f), matrixDivergence]
  exact tensor_trace_le (fun i => partialDeriv i f y)

theorem diss_nonneg (f : Sobolev 6 Tensor) {r : ℝ} (hr : 0 ≤ r) (x : R3) :
    0 ≤ read r x (diss tensorQ f) := by
  apply read_nonneg hr
  intro y
  rw [diss_apply (k := 6) _ _ (by decide)]
  exact Finset.sum_nonneg (fun _ _ => tensor_pos _)

end ViscosityControl.KochTataru

end

end OAI.MathematicalPhysics.NavierStokes
