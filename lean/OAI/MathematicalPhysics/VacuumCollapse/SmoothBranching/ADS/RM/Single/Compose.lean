module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI

/-!
# Single-scale calculus: composition and commutator

We now prove the composition theorem in `CapSys.API`. As in
`Algebra`, we work simultaneously in both levels of accuracy
(the basic, and the enhanced k ≥ 2).

The proof works at the level of *kernels*, not actions on special
test inputs. We write the actual kernel of a composition in a chart,
using also a larger cube (still covered by the hypotheses) and
absorbing the contribution from outside by rapid decay. We subtract
the expected principal term, given by a Euclidean convolution. We are
left with pointwise error bounds involving a pair of kernel
displacements adding up to the overall displacement. These work in
linked norms so that the translation estimate, in the enhanced regime,
comes with no further work.

We go on to the first commutator formula (spatial case): see
`rectangle` for the key algebraic cancellation, `twist_integral`
for the bracket contribution from linearizing principal kernel
convolution in the base, and `snap_comm` for the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

section
variable {b : Budget} {A B p r δ : Hy ℝ} {m n k : ℕ}
variable {E : Type} [NormedAddCommGroup E]
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable {d : Page}

/-! ## Exact split into local and exterior contributions -/

/-- Point reached from x with scaled backward displacement v. -/
def via [NormedSpace ℝ E] (p : ℝ) (x v : E) := x - p⁻¹ • v

section
variable [Period]

def innerRegion (c : ℝ) (s : d.Chart) : Set d.M :=
  {q | d.valid s q ∧ ‖d.focus s q‖ ≤ c}

variable (c : ℝ) (s : d.Chart) (p : ℝ) (X : d.Op I J) (Y : d.Op L I) (x y : d.Vec)

/-- Composition integrand in the chart region. -/
def wing (v : d.Vec) :=
  let t := via p x v
  if ‖t‖ ≤ c then block s p X x t * block s p Y t y else 0

def arcProd (z : d.M) :=
  kernel d X (d.pt s x) z * kernel d Y z (d.pt s y)

/-- Exterior contribution. -/
def spill :=
  (p ^ d.dim)⁻¹ • (d.half s x * d.half s y) •
    (∫ z in (innerRegion c s)ᶜ, arcProd s X Y x y z ∂d.waves.μ)

lemma region_meas [LocalGeoAPI] : MeasurableSet (innerRegion c s) :=
  (d.isOpen_valid s).measurableSet.inter
    (measurableSet_le (d.measurable_focus s).norm measurable_const)

end

lemma integral_via [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p) (x : V m) (f : V m → E) :
    ∫ v, f (via p x v) = p ^ m • ∫ y, f y := by
  have h := Measure.integral_comp_smul volume (fun v => f (x - v)) p⁻¹
  have e : Module.finrank ℝ (V m) = m := by simp [V]
  rw [e, inv_pow, inv_inv, abs_of_pos (pow_pos hp m), integral_sub_left_eq_self] at h
  exact h

section
variable [Period] [BaseAPI]

lemma integ_of_cont {f : d.M → E} (hf : Continuous f) : Integrable f d.waves.μ := by
  apply memLp_one_iff_integrable.mp
  cases d
  · exact Base.SAnalysis.memLp_area3 hf
  · exact Base.Periodic.memLp_cylVol hf

lemma integ_arcProd (s : d.Chart) {X : d.Op I J} {Y : d.Op L I}
    (hx : RegularKernel d X) (hy : RegularKernel d Y) (x y) :
    Integrable (arcProd s X Y x y) d.waves.μ :=
  integ_of_cont ((hx.cont.comp (continuous_const.prodMk continuous_id')).matrix_mul
    (hy.cont.comp (continuous_id'.prodMk continuous_const)))

variable [KernelAPI]

lemma arc_wrap (s : d.Chart) (X : d.Op I J) (Y : d.Op L I) (x y z) :
    arcProd s X Y x y (d.waves.wrap z) = arcProd s X Y x y z := by
  unfold arcProd
  rw [((kernel_per d X).2 _).wrap d z, (kernel_per d Y).1.wrap d z]

private lemma wing_eq (c : ℝ) (s : d.Chart) (p : ℝ)
    (X : d.Op I J) (Y : d.Op L I) (x y) :
    let K := {u : d.Vec | ‖u‖ ≤ c}
    let f := fun t => d.half s t ^ 2 • arcProd s X Y x y (d.waves.wrap (d.pt s t))
    wing c s p X Y x y =
      fun v => (((p ^ d.dim)⁻¹)^2 * (d.half s x * d.half s y)) • K.indicator f (via p x v) := by
  intro K f
  funext v
  unfold wing
  by_cases h : via p x v ∈ K
  · rw [Set.indicator_of_mem h]
    simp only [f, arc_wrap]
    simp only [block, chartKernel, arcProd, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ite_eq_left (show ‖via p x v‖ ≤ c from h)]
    congr 1
    ring
  · rw [Set.indicator_of_notMem h]
    simp only [smul_zero, ite_eq_right (show ¬ ‖via p x v‖ ≤ c from h)]

lemma block_split [LocalGeoAPI] {X : d.Op I J} {Y : d.Op L I}
    (hx : RegularKernel d X) (hy : RegularKernel d Y)
    {c p : ℝ} (hc : c ≤ 25/64) (hp : 0 < p) (s : d.Chart) (x y) :
    Integrable (wing c s p X Y x y) ∧
    block s p (X ⊚ Y) x y =
      (∫ v, wing c s p X Y x y v) + spill c s p X Y x y := by
  let K := {u : d.Vec | ‖u‖ ≤ c}
  have hm : MeasurableSet K := measurableSet_le (measurable_norm) measurable_const
  have hk : ∀ u ∈ K, ‖u‖ ≤ 25/64 := fun _ g => le_trans g hc
  have hi := integ_arcProd s hx hy x y
  have hir := (d.integrableOn_pt s hm hk _).mp hi.integrableOn
  rw [wing_eq]
  constructor
  · exact (((integrable_indicator_iff hm).mpr hir).comp_sub_left x |>.comp_smul
      (inv_ne_zero hp.ne')).smul (_ : ℝ)
  · rw [integral_smul, integral_via hp, integral_indicator hm, ← d.integral_pt s hm hk]
    have h := integral_add_compl (region_meas c s) hi
    rw [block, chartKernel, hx.kernel_mul hy]
    change _ • _ • (∫ z, arcProd s X Y x y z ∂d.waves.μ) = _
    rw [← h, smul_add, smul_add]
    apply congrArg₂ (·+·) _ rfl
    rw [smul_smul, smul_smul]
    congr 1
    field_simp

end

variable {a : Hy (d.Sym I J)} {f : Hy (d.Sym L I)}
variable {X : Hy (d.Op I J)} {Y : Hy (d.Op L I)}
variable {c c' : ℝ} {s : Hy d.Chart} {x y : Hy d.Vec}

/-! ## Exterior term

We may spend two powers on it, from decay in the first kernel.
-/

section
variable [LocalGeoAPI] [HPeriod]

lemma out_gap (b : Budget) (s : Hy d.Chart) (hc : c ≤ 25/64) (hw : c < c')
    (hx : Ev (‖x‖ ≤ c)) {z : Hy d.M} (hz : Ev (z ∉ innerRegion c' s)) :
    1 ≲[b] d.cdist (d.pt s x) z := by
  rcases near_or_far b s hc hw hx z with g | g
  · exact False.elim ((ev_not.mp hz) (g.mono fun h => ⟨h.1, h.2.le⟩))
  · exact g

lemma out_dot (hx : Swift d b A p (n+2) X) (hs : SnapRange b p r)
    {x y : Hy d.M} (he : 1 ≲[b] d.cdist x y) :
    Dot b (A * (r/p)^2) p n X x y :=
  Budget.Bound.trans (dot hx x y) <|
    dust_spend (j := 2) (cpn hs.hp x y) le_rfl (by ugrow [he, hs.hp, hs.hr, cne x y])

variable [KernelAPI]

lemma out_int (hx : Swift d b A p (n+2) X) (hy : Swift d b B p n Y)
    (hs : SnapRange b p r) (hn : 5 ≤ n) (hc : c ≤ 25/64) (hw : c < c')
    (ux : Ev (‖x‖ ≤ c)) (s : Hy d.Chart) (y : Hy d.Vec) :
    ‖∫ z in (innerRegion c' s)ᶜ, arcProd s X Y x y z ∂d.waves.μ‖ ≲[b]
      A * B * (r/p)^2 * p ^ d.dim / (1 + p*d.cdist (d.pt s x) (d.pt s y))^n := by
  refine b_congr (.of_forall (integral_indicator (region_meas ..).compl).symm) ?_
  apply d.tail_conv hs.ppos hn
  intro z
  by_cases hz : Ev (z ∈ (innerRegion c' s)ᶜ)
  · have g := (dot_iff ..).mpr (out_dot hx hs (out_gap b s hc hw ux hz))
    refine b_congr (hz.mono fun h => Set.indicator_of_mem h _) ?_
    unfold arcProd
    exact (b_mul g (hy.bound _ _)).trans (by ugrow [])
  · exact b_zero' ((ev_not.mpr hz).mono fun h => Set.indicator_of_notMem h _)

lemma spill_bound (hx : Swift d b A p (n+7) X) (hy : Swift d b B p (n+7) Y)
    (hs : SnapRange b p r) (hc : c ≤ 25/64) (hw : c < c') (s : Hy d.Chart)
    (ux : Ev (‖x‖ ≤ c)) (uy : Ev (‖y‖ ≤ c)) :
    ‖spill c' s p X Y x y‖ ≲[b] A * B * (r/p)^2 * dust n (p*‖x-y‖) := by
  have g := out_int (n := n+5) hx (hy.lower hs.ppos (by omega)) hs (by omega) hc hw ux s y
  have wx : Wide x := ux.mono fun h => h.trans hc
  have wy : Wide y := uy.mono fun h => h.trans hc
  unfold spill
  refine (b_smul .rfl (b_smul .rfl g)).trans ?_
  have tail := (dust_pt b (n+5) hs.hp s wx wy).1.trans
    (dust_lower b (pnn hs.hp _) (show n ≤ n+5 by omega))
  unfold dust at *
  ugrow [tail, half_bound b s wx, half_bound b s wy]

lemma spill_link (hx : Swift d b A p (n+7) X) (hy : Swift d b B p (n+7) Y)
    (hs : SnapRange b p r) (hc : c ≤ 25/64) (hw : c < c') (s : Hy d.Chart)
    {x y : Hy (Bool → d.Vec)} {h t : Hy d.Vec} (e : Pair c h t x y) :
    Link b k (tilt p r h) (A * B * (r/p) * dust n (p*‖t‖))
      (fun i => spill c' s p X Y (x i) (y i)) := by
  apply Link.tight (A := A * B * (r/p)^2 * dust n (p*‖t‖))
  · intro i
    apply (spill_bound hx hy hs hc hw s (e.left.norm i) (e.right.norm i)).trans
    exact .of_abs_le ((e.disp i).mono fun g => by rw [g])
  · ugrow [err_small hs]
  · intro _; ugrow [tilt_small b hs.hp r h]

end

/-! ## Integrating a double tail -/

lemma dust_triangle (b : Budget) (n : ℕ) (z v : Hy E) :
    dust n ‖v‖ * dust n ‖z-v‖ ≲[b] dust n ‖z‖ := by
  unfold dust
  apply Budget.Bound.of_abs_le
  apply Ev.of_forall
  intro
  have h : 1 + ‖z‖ ≤ (1 + ‖v‖) * (1 + ‖z-v‖) := by
    have h := norm_add_le v (z-v)
    rw [add_sub_cancel] at h
    nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg (z-v))]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h n)

lemma dust_double (n j : ℕ) (b : Budget) (v z : Hy E) :
    dust (n+j) ‖v‖ * dust (n+j) ‖z-v‖ ≲[b] dust n ‖z‖ * dust j ‖v‖ := by
  have h := dust_lower b (enn (z-v)) (show n ≤ n+j by omega)
  have g : Ev (dust (n+j) ‖v‖ = dust n ‖v‖ * dust j ‖v‖) :=
    .of_forall (dust_add ..)
  ugrow [h, g, dust_triangle b n z v]

lemma int_double [NormedSpace ℝ E] (hm : m ≤ 4) {z : Hy (V m)} {g : Hy (V m → E)}
    (h : ∀ v : Hy (V m), ‖g v‖ ≲[b] A * dust (n+5) ‖v‖ * dust (n+5) ‖z-v‖) :
    ‖∫ v, g v‖ ≲[b] A * dust n ‖z‖ := by
  apply b_int_tail (n := 5) (by omega)
  intro v
  refine (h v).trans ?_
  simpa only [mul_assoc, dust, div_eq_mul_inv] using
    (Budget.Bound.refl A).mul (dust_double n 5 b v z)

lemma link_double [NormedSpace ℝ E] (hm : m ≤ 4) {z : Hy (V m)}
    {g : Hy (Bool → V m → E)} (hi : ∀ i, Ev (Integrable (g i)))
    (h : ∀ v : Hy (V m),
      Link b k δ (A * dust (n+5) ‖v‖ * dust (n+5) ‖z-v‖) (fun i => g i v)) :
    Link b k δ (A * dust n ‖z‖) (fun i => ∫ v, g i v) where
  val i := int_double hm fun v => (h v).val i
  gap hk := by
    refine b_congr (((hi true).and (hi false)).mono fun g => (integral_sub g.1 g.2).symm) ?_
    refine (int_double (n := n) (z := z) (A := A * δ) hm ?_).trans (by ugrow [])
    intro v
    exact ((h v).gap hk).trans (by ugrow [])

/-! ## Convolution of principal terms -/

/-- Integrable with a given integral. -/
structure IntegralOf [NormedSpace ℝ E] (f : V m → E) (y : E) : Prop where
  integ : Integrable f
  eq : ∫ v, f v = y

lemma mul_kift {a : Hy (V m → Matrix J I ℂ)} {f : Hy (V m → Matrix I L ℂ)}
    (ha : Fleet b A n a) (hf : Fleet b B n f) (hm : m ≤ 4) (hn : 16 ≤ n) (z : Hy (V m)) :
    Ev (IntegralOf (fun v => kernelIFT a v * kernelIFT f (z-v))
      (kernelIFT (fun ξ => a ξ * f ξ) z)) := by
  have h := fleet_bilin (mm ℂ) ha hf hm hn
  simp only [mm_complex] at h
  have a' := fleet_ift (n := 8) (ha.lower hn) hm
  have f' := fleet_ift (n := 8) (hf.lower hn) hm
  have hi : Ev (Integrable (fun v => kernelIFT a v * kernelIFT f (z-v))) := by
    apply integ_tail (b := b) (A := A*B) (n := 8) (by omega)
    · filter_upwards [a'.continuous, f'.continuous] with _ a f
      exact a.matrix_mul (f.comp (continuous_const.sub continuous_id'))
    · intro v
      exact (b_mul (a'.val v) (f'.val' (z-v))).trans (by ugrow [])
  filter_upwards [hi, h] with _ i e
  exact ⟨i, (e _).symm⟩

/-- Convolution integrand for principal terms. -/
def tip (s : d.Chart) (a : d.Sym I J) (f : d.Sym L I) (x z v : d.Vec) :=
  principal s a x v * principal s f x (z-v)

lemma tip_integral [HPeriod] [LocalGeoAPI] (ha : Profile d b A r n k a)
    (hf : Profile d b B r n k f) (hn : 16 ≤ n) (s : Hy d.Chart) (hx : Wide x) (z : Hy d.Vec) :
    Ev (IntegralOf (tip s a f x z) (principal s (fun v ξ => a v ξ * f v ξ) x z)) := by
  unfold tip principal
  exact mul_kift (chart_fleet ha s hx) (chart_fleet hf s hx) (dim_le d) hn z

/-! ## Interior integrand

For given (scaled) displacement z we integrate in v with second
displacement z-v. The first kernel is expanded from x and the
second from t (at offset -v/p). We must therefore also take
account of shifting the base of the second principal.
-/

section
variable [NormedSpace ℝ E]

/-- The linked configuration, parametrized by *scaled* displacement z. -/
abbrev Run (p : Hy ℝ) (c : ℝ) (h z : Hy E) (x y : Hy (Bool → E)) :=
  Pair c h (p⁻¹ • z) x y

variable {u v z h : Hy E} {x y : Hy (Bool → E)}

lemma inv_disp (hp : Ev (1 ≤ p)) (z : Hy E) : Ev (p • p⁻¹ • z = z) :=
  (pos hp).mono fun g => smul_inv_smul₀ g.ne' _

lemma inv_dust (hp : Ev (1 ≤ p)) (n : ℕ) (z : Hy E) :
    Ev (dust n (p*‖p⁻¹ • z‖) = dust n ‖z‖) := by
  filter_upwards [scale_norm hp (p⁻¹ • z), inv_disp hp z] with _ e f
  rw [← e, f]

lemma inv_tail (b : Budget) (hp : Ev (1 ≤ p)) (n : ℕ) (z : Hy E) :
    dust n (p*‖p⁻¹ • z‖) ≲[b] dust n ‖z‖ :=
  .of_abs_le ((inv_dust hp n z).mono fun e => by rw [e])

lemma inv_cost (b : Budget) (p : Hy ℝ) (z : Hy E) : ‖p⁻¹ • z‖ ≲[b] ‖z‖/p := by
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow []

lemma run (hp : Ev (1 ≤ p)) (e : Pair c h z x y) : Run p c h (p • z) x y := by
  refine ⟨e.left, e.right, fun i => ?_⟩
  filter_upwards [pos hp, e.disp i] with _ hp e
  rw [e, inv_smul_smul₀ hp.ne']

lemma via_near {x : Hy E} (hc : c < c') (hx : Ev (‖x‖ ≤ c))
    (hv : ¬ p ≲[b] ‖v‖) : Ev (‖via p x v‖ ≤ c') := by
  have h : Ev (‖p⁻¹ • v‖ ≤ c'-c) := by
    by_contra hn
    have hh : Ev (c'-c ≤ ‖p⁻¹ • v‖) := (ev_not.mpr hn).mono le_of_not_ge
    apply hv
    ugrow [inv_cost b p v, hh, sub_pos.mpr hc]
  filter_upwards [hx, h] with _ h g
  exact (norm_sub_le ..).trans (by linarith only [h, g])

lemma via_split {x y : Hy E} (h : Ev (x-y = p⁻¹ • z)) (hu : Ev (z-v = u)) :
    Ev (via p x v - y = p⁻¹ • u) := by
  filter_upwards [h, hu] with _ h g
  unfold via
  rw [← g, smul_sub, ← h]
  abel

lemma run_split (hc : c < c') (e : Run p c h z x y)
    (hv : ¬ p ≲[b] ‖v‖) :
    Run p c' h v x (fun i => via p (x i) v) ∧
    Run p c' h (z-v) (fun i => via p (x i) v) y := by
  have g : Rail c' h (fun i => via p (x i) v) :=
    ⟨fun i => via_near hc (e.left.norm i) hv, by
      simpa only [via, sub_sub_sub_cancel_right] using e.left.shift⟩
  exact ⟨⟨e.left.widen hc.le, g, fun _ => .of_forall (sub_sub_cancel ..)⟩,
    ⟨g, e.right.widen hc.le, fun i => via_split (e.disp i) (.of_forall rfl)⟩⟩

end

section
variable [HPeriod]
variable {v u z h : Hy d.Vec}

lemma run_link (hx : Snap d b A p r n k X a) (hp : Ev (1 ≤ p))
    (s : Hy d.Chart) (hc : c < 1/8) {x y : Hy (Bool → d.Vec)} (e : Run p c h z x y) :
    Link b k (tilt p r h) (A * (r/p) * dust n ‖z‖)
      (fun i => block s p X (x i) (y i) - principal s a (x i) z) :=
  ((snap_link hx s hc e).mono (.mul .rfl (inv_tail b hp n z))).congr fun i =>
    (inv_disp hp z).mono fun g => by rw [g]

variable [LocalGeoAPI]

lemma block_at (hx : Swift d b A p n X) (hp : Ev (1 ≤ p)) (s : Hy d.Chart)
    (ux : Wide x) (uy : Wide y) (ex : Ev (x-y = p⁻¹ • v)) :
    ‖block s p X x y‖ ≲[b] A * dust n ‖v‖ := by
  refine (block_bound hx hp s ux uy).trans (.of_abs_le ?_)
  filter_upwards [ex, inv_dust hp n v] with _ e f; rw [e, f]

lemma wing_bound (hx : Swift d b A p n X) (hy : Swift d b B p n Y) (hp : Ev (1 ≤ p))
    (s : Hy d.Chart) (hc : c ≤ 25/64)
    (ux : Wide x) (uy : Wide y) (ex : Ev (x-y = p⁻¹ • z)) (hu : Ev (z-v = u)) :
    ‖wing c s p X Y x y v‖ ≲[b] A * B * dust n ‖v‖ * dust n ‖u‖ := by
  unfold wing
  by_cases h : Ev (‖via p x v‖ ≤ c)
  · have t : Wide (via p x v) := h.mono fun g => g.trans hc
    have g := block_at hy hp s t uy (via_split ex hu)
    have f := block_at (v := v) hx hp s ux t (.of_forall (sub_sub_cancel ..))
    exact (b_congr (h.mono fun h => ite_eq_left h) (b_mul f g)).trans (by ugrow [])
  · exact b_zero' ((ev_not.mpr h).mono fun h => ite_eq_right h)

variable {x y : Hy (Bool → d.Vec)}

lemma head_link (ha : Profile d b A r (n+10) k a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hc : c < 1/8) (e : Rail c h x) (v : Hy d.Vec) :
    Link b k (tilt p r h) (A * dust n ‖v‖) (fun i => principal s a (x i) v) :=
  (principal_panel ha hs.hr s).link hs.hp (e.large hc) v

variable [KernelAPI]

lemma block_link (hx : Snap d b A p r (n+10) k X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hc : c < 1/8) (e : Run p c h z x y) :
    Link b k (tilt p r h) (A * dust n ‖z‖) (fun i => block s p X (x i) (y i)) := by
  have f := run_link (n := n) (snap_lower hx hs.hp (by omega)) hs.hp s hc e
  have g := head_link hx.profile hs s hc e.left z
  exact ((f.mono (by ugrow [err_small hs])).add g).congr fun _ =>
    .of_forall (sub_add_cancel ..)

lemma shifted_link (hy : Snap d b B p r (n+10) k Y f) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hc : c < 1/8) {t : Hy (Bool → d.Vec)}
    (e₁ : Run p c h v x t) (e₂ : Run p c h u t y) :
    Link b k (tilt p r h) (B * (r/p) * (1+‖v‖) * dust n ‖u‖)
      (fun i => block s p Y (t i) (y i) - principal s f (x i) u) := by
  have f := run_link (n := n) (snap_lower hy hs.hp (by omega)) hs.hp s hc e₂
  have g := principal_sub hy.profile hs s (e₁.widen hc.le) u
  exact ((f.mono (by ugrow [])).sub (g.mono (by ugrow [inv_cost b p v]))).congr
    fun _ => .of_forall (by intro; abel)

lemma matched_link (hx : Snap d b A p r (n+11) k X a)
    (hy : Snap d b B p r (n+10) k Y f) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hc : c < 1/8) {t : Hy (Bool → d.Vec)}
    (e₁ : Run p c h v x t) (e₂ : Run p c h u t y) :
    Link b k (tilt p r h) (A * B * (r/p) * dust n ‖v‖ * dust n ‖u‖)
      (fun i => block s p X (x i) (t i) * block s p Y (t i) (y i)
        - principal s a (x i) v * principal s f (x i) u) := by
  have c₁ := run_link (n := n) (snap_lower hx hs.hp (by omega)) hs.hp s hc e₁
  have c₂ := block_link hy hs s hc e₂
  have c₃ := head_link (n := n+1) hx.profile hs s hc e₁.left v
  have c₄ := shifted_link hy hs s hc e₁ e₂
  refine (((c₁.mul c₂).mono ?_).add ((c₃.mul c₄).mono ?_)).congr ?_
  · ugrow []
  · have g : (1+‖v‖) * dust (n+1) ‖v‖ ≲[b] 1 * dust n ‖v‖ :=
      dust_one (enn v) le_rfl (by ugrow [])
    ugrow [g]
  · exact fun i => .of_forall (by intro; rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel])

end

lemma dust_far_two {v : Hy E} (n : ℕ) (hs : SnapRange b p r) (hv : p ≲[b] ‖v‖) :
    dust (n+2) ‖v‖ ≲[b] (r/p)^2 * dust n ‖v‖ := by
  have h := dust_spend (b := b) (A := 1) (B := (r/p)^2) (enn v) (n' := n) (j := 2)
    le_rfl (by ugrow [hv, hs.hp, hs.hr])
  simpa only [one_mul] using h

section
variable [HPeriod] [KernelAPI] [LocalGeoAPI]
variable {h z : Hy d.Vec} {x y : Hy (Bool → d.Vec)}

lemma wing_link (hx : Snap d b A p r (n+12) k X a) (hy : Snap d b B p r (n+12) k Y f)
    (hs : SnapRange b p r) (s : Hy d.Chart) (hc : c' < 1/8)
    (hw : c < c') (e : Run p c h z x y) (v : Hy d.Vec) :
    Link b k (tilt p r h) (A * B * (r/p) * dust n ‖v‖ * dust n ‖z-v‖)
      (fun i => wing c' s p X Y (x i) (y i) v - tip s a f (x i) z v) := by
  by_cases hv : p ≲[b] ‖v‖
  · have dv := dust_far_two n hs hv
    have du := dust_lower b (enn (z-v)) (show n ≤ n+2 by omega)
    have ex := e.left.large (hw.trans hc)
    have ey := e.right.large (hw.trans hc)
    apply Link.tight (A := A * B * dust (n+2) ‖v‖ * dust (n+2) ‖z-v‖)
    · intro i
      apply b_sub
      · exact wing_bound (hx.swift.lower hs.ppos (by omega))
          (hy.swift.lower hs.ppos (by omega)) hs.hp s (hc.le.trans (by norm_num))
          (ex.norm i) (ey.norm i) (e.disp i) (.of_forall rfl)
      · have a := head_link (n := n+2) hx.profile hs s (hw.trans hc) e.left v
        have f := head_link (n := n+2) hy.profile hs s (hw.trans hc) e.left (z-v)
        exact ((a.mul f).val i).trans (by ugrow [])
    · ugrow [du, dv, err_small hs]
    · intro _; ugrow [du, dv, tilt_small b hs.hp r h]
  · obtain ⟨g₁, g₂⟩ := run_split hw e hv
    refine (matched_link (snap_lower hx hs.hp (by omega)) (snap_lower hy hs.hp (by omega))
      hs s hc g₁ g₂).congr fun i => ?_
    filter_upwards [g₂.left.norm i] with _ g
    simp only [wing, ite_eq_left g, tip]

/-! ## Composition theorem -/

variable [BaseAPI]

lemma inside_link (hx : Snap d b A p r (n+17) k X a) (hy : Snap d b B p r (n+17) k Y f)
    (hs : SnapRange b p r) (s : Hy d.Chart) (hc : c' < 1/8)
    (hw : c < c') (e : Run p c h z x y) :
    Link b k (tilt p r h) (A * B * (r/p) * dust n ‖z‖)
      (fun i => block s p (X ⊚ Y) (x i) (y i)
        - principal s (fun v ξ => a v ξ * f v ξ) (x i) z
        - spill c' s p X Y (x i) (y i)) := by
  let g : Hy (Bool → d.Vec → Matrix J L ℂ) :=
    fun i => wing c' s p X Y (x i) (y i) - tip s a f (x i) z
  have hi (i : Bool) : Ev (IntegralOf (g i) (block s p (X ⊚ Y) (x i) (y i)
        - principal s (fun v ξ => a v ξ * f v ξ) (x i) z
        - spill c' s p X Y (x i) (y i))) := by
    have ti := tip_integral hx.profile hy.profile (by omega) s (e.left.big (hw.trans hc) i) z
    filter_upwards [hx.swift.reg, hy.swift.reg, hs.ppos, ti] with _ hx hy hp ti
    have w := block_split hx hy (hc.le.trans (by norm_num)) hp s (x i) (y i)
    refine ⟨w.1.sub ti.integ, ?_⟩
    simp only [g, Pi.sub_apply, integral_sub w.1 ti.integ, w.2, ti.eq]
    abel
  exact (link_double (dim_le d) (fun i => (hi i).mono IntegralOf.integ)
    (wing_link (n := n+5) hx hy hs s hc hw e)).congr (fun i => (hi i).mono IntegralOf.eq)

lemma snap_mul (hx : Snap d b A p r (n+64) k X a) (hy : Snap d b B p r (n+64) k Y f)
    (hs : SnapRange b p r) :
    Snap d b (A * B) p r n k (X ⊚ Y) (fun x ξ => a x ξ * f x ξ) := by
  apply linked
  · exact (hx.swift.mul hy.swift hs.ppos (by omega)).lower hs.ppos (by omega)
  · have := profilesAPI
    exact (hx.profile.mat_mul hy.profile).lower (by omega)
  intro s c hc h t x y e
  obtain ⟨c',hw,hc'⟩ := exists_between hc
  have i := inside_link (n := n) (snap_lower hx hs.hp (by omega))
    (snap_lower hy hs.hp (by omega)) hs s hc' hw (run hs.hp e)
  have g := spill_link (k := k) (n := n) (hx.swift.lower hs.ppos (by omega))
    (hy.swift.lower hs.ppos (by omega)) hs (hc.le.trans (by norm_num)) hw s e
  exact ((i.mono (.mul .rfl (dust_scale b n hs.hp t).1)).add g).congr
    fun _ => .of_forall (sub_add_cancel ..)

end

lemma opsAPI [BaseAPI] [KernelAPI] [LocalGeoAPI] : SnapAPI.Ops where
  dag h hs := by simpa only [adj_eq] using snap_dag h hs
  mul := snap_mul
  sbar h hn := by simpa only [bar_eq] using snap_bar h hn
  reflect := reflect_space
  reflect_cyl := reflect_cyl
  smatrix_mul := snap_smatrix

end

/-!
# Single-scale calculus: spatial first commutator

The key observation here concerns a pair of operators whose kernels
admit expansions as in `Snap`, enhanced regime. We assume enough
centrality to get a gain of r/p already at leading order in their
commutator. To identify the *next* coefficient we don't need the
first error kernels to have known structure (e.g. quantizations of
symbols). They cancel as well, up to:

* a cost from translating errors, which has another r/p according
  to our enhanced hypothesis;
* products of errors, also quadratic.

The surviving terms come from translating the *principal*
convolution kernels, and involve only first derivatives.

-/

variable {b : Budget} {A B p r : Hy ℝ} {m n : ℕ}
variable {I : Type} [Fintype I] {E : Type} [NormedAddCommGroup E]
variable {d : Page}

section
open scoped Ultra.Auction
/-! ## C¹ on phase space

To use covariance of the bracket we'll need joint continuous
differentiability. We can work in the open cube throughout.
-/

variable [NormedSpace ℝ E] {a : Hy (V m → V m → E)}

def window (m : ℕ) := {z : V m × V m | ‖z.1‖ < 1/8}

lemma open_win : IsOpen (window m) := isOpen_lt continuous_fst.norm continuous_const

lemma small_win {z : Hy (V m × V m)} (h : Ev (z ∈ window m)) : Small z.1 :=
  h.mono fun g => le_of_lt g

lemma cont_win {z : Hy (V m × V m)} (hz : Ev (z ∈ window m)) (ha : Fleet b A 1 (a z.1))
    (hl : ∀ x : Hy (V m), Small x →
      Fleet b (A * ‖x-z.1‖) 1 (a x - a z.1)) :
    Ev (ContinuousAt (Function.uncurry a) z) := by
  apply continuous_lip (b := b) (A := A) (hz.mono fun g => open_win.mem_nhds g)
  intro w hw
  refine b_congr (.of_forall (sub_add_sub_cancel _ (a z.1 w.2) _).symm) (b_add ?_ ?_)
  · apply ((hl _ (small_win hw)).val' w.2).trans
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]; aprice []
  · apply (fleet_lip ha le_rfl w.2 z.2).trans
    simp only [pow_one, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]; aprice []

lemma fleet_d1 {f : Hy (V m → E)} (h : Fleet b A 2 f) :
    Ev (Differentiable ℝ f) ∧ Fleet b A 1 (fderiv ℝ f) :=
  ⟨h.contDiff.mono fun g => g.differentiable (by norm_num),
   fun ξ => ((h ξ).fderiv (k := 1)).mono (by ugrow [])⟩

lemma partial_cont (h : Panel b A r 2 2 a) (hr : Ev (1 ≤ r)) :
    Ev (∀ z ∈ window m,
      DifferentiableAt ℝ (Function.uncurry a) z ∧
      ContinuousAt (Function.uncurry (dex a)) z ∧
      ContinuousAt (fun w => fderiv ℝ (a w.1) w.2) z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have sx := small_win hz
  refine ev_and.mpr ⟨h.differentiable le_rfl (by decide) sx z.2, ev_and.mpr ⟨?_, ?_⟩⟩
  · refine cont_win (A := A*r^2) hz
      ((h.dex_bound le_rfl hr sx).adjust (by ugrow [hr]) (by decide)) ?_
    exact fun x hx => (h.dex_lip le_rfl hx sx).lower (by decide)
  · have g := fleet_d1 (h.fleet (widen sx))
    refine cont_win (A := A*r) (a := fun x => fderiv ℝ (a x))
      hz (g.2.mono (by ugrow [hr])) ?_
    intro x hx
    apply (fleet_d1 (h.lip (widen hx) (widen sx))).2.congr
    filter_upwards [g.1, (fleet_d1 (h.fleet (widen hx))).1] with _ h₁ h₂
    exact funext fun _ => fderiv_sub (h₂ _) (h₁ _)

lemma Panel.c_one (h : Panel b A r 2 2 a) (hr : Ev (1 ≤ r)) :
    Ev (∀ z ∈ window m, ContDiffAt ℝ 1 (Function.uncurry a) z) := by
  filter_upwards [partial_cont h hr] with _ g z hz
  let D := fun w : V m × V m =>
    (dex a w.1 w.2).comp (ContinuousLinearMap.fst ℝ (V m) (V m)) +
    (fderiv ℝ (a w.1) w.2).comp (ContinuousLinearMap.snd ℝ (V m) (V m))
  apply contDiffAt_one_iff.mpr
  refine ⟨D, _, open_win.mem_nhds hz, fun w hw => ?_, fun w hw => ?_⟩
  · exact (((g w hw).2.1.clm_comp continuousAt_const).add
      ((g w hw).2.2.clm_comp continuousAt_const)).continuousWithinAt
  · apply (g w hw).1.hasFDerivAt.congr_fderiv
    unfold D dex
    exact ContinuousLinearMap.ext fun v => joint_deriv (g w hw).1 v.1 v.2

end

/-! ## The bracket profile and its chart formula -/

section
variable [NormedSpace ℝ E]

lemma fleet_linear {f : Hy (V m → E)} (h : Fleet b A (n+1) f) (L : V m →L[ℝ] ℝ) :
    Fleet b A n (fun ξ => L ξ • f ξ) := by
  intro ξ
  have g := jet_clm (b := b) (L := L) (.const _) n ξ
  exact (g.smul ((h ξ).of_le (.of_forall (Nat.le_succ _))) (.const _)).mono
    (by ugrow [tail_pay_one (b := b) n A 1 ξ])

lemma profile_linear [HPeriod] {a : Hy (d.M → d.Vec → E)}
    (h : Profile d b A r (n+1) 1 a) (L : d.Vec →L[ℝ] ℝ) :
    Profile d b A r n 1 (fun x ξ => L ξ • a x ξ) where
  fleet x := fleet_linear (h.fleet x) L
  lip x y := (fleet_linear (h.lip x y) L).congr (.of_forall (funext fun _ => smul_sub ..))
  quad hk := by omega
  diff hk := by omega

end

def curvature (i j : Fin 3) : V 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun ξ := -2 * (ξ ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))
    map_add' _ _ := by simp only [add_dotProduct, mul_add]
    map_smul' r _ := by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring
  }

local notation "S" => Page.space

def ip (p : ℝ) : ℂ := (Complex.I * p)⁻¹

section
variable [LocalGeoAPI] [HPeriod] {a f : Hy (Page.space.Sym I I)}
lemma poisson_profile [BaseAPI] (ha : Profile S b A r (n+2) 2 a)
    (hf : Profile S b B r (n+2) 2 f) (hr : Ev (1 ≤ r)) :
    Profile S b (A * B * r) r n 1 (spatialPoisson a f) := by
  have := profilesAPI
  have aa := (ha.adjust .rfl .rfl le_rfl (by decide)).freq_pd (n := n+1)
  have ff := (hf.adjust .rfl .rfl le_rfl (by decide)).freq_pd (n := n+1)
  unfold spatialPoisson
  refine Profile.add (Profile.sum (fun i _ => ?_))
    (Profile.sum (fun i _ => Profile.sum (fun j _ => ?_)))
  · refine Profile.sub ?_ ?_
    · exact (((aa i).lower (by omega)).mat_mul
        ((hf.frame hr i).lower (by omega))).mono (by ugrow [])
    · exact (((ha.frame hr i).lower (by omega)).mat_mul
        ((ff i).lower (by omega))).mono (by ugrow [])
  · exact (profile_linear ((aa i).mat_mul (ff j)) (curvature i j)).mono (by ugrow [hr])

lemma ipoisson_profile [BaseAPI] (ha : Profile S b A r (n+2) 2 a)
    (hf : Profile S b B r (n+2) 2 f) (hr : Ev (1 ≤ r)) (p : Hy ℝ) :
    Profile S b (A * B * (r/p)) r n 1 (ip p • spatialPoisson a f) := by
  have g : ‖ip p‖ ≲[b] p⁻¹ := by
    simp only [ip, norm_inv, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    ugrow []
  exact ((poisson_profile ha hf hr).const_smul_complex g).mono (by ugrow [])

end

def bx [NormedSpace ℝ E] (a : V m → V m → E) (x : V m) (i : Fin m) :=
  dx a x (Pi.single i 1)

abbrev bξ [NormedSpace ℝ E] (a : V m → V m → E) (x : V m) (i : Fin m) :=
  pd i (a x)

abbrev Square (m : ℕ) (I : Type) := V m → V m → Matrix I I ℂ

def pb (a f : Square m I) (x : V m) : V m → Matrix I I ℂ :=
  ∑ i, (bξ a x i * bx f x i - bx a x i * bξ f x i)

lemma bp_eq [NormedSpace ℝ E] {a : V m → V m → E} {x ξ : V m}
    (h : DifferentiableAt ℝ (Function.uncurry a) (x,ξ)) (i) :
    px i (Function.uncurry a) (x,ξ) = bx a x i ξ ∧
    pξ i (Function.uncurry a) (x,ξ) = bξ a x i ξ := by
  simp only [px, pξ, joint_deriv h, map_zero, add_zero, zero_add, bx, dx, dex]
  exact ⟨trivial, rfl⟩

section
variable [LocalGeoAPI] [HPeriod] {a f : Hy (Page.space.Sym I I)}
variable {x : Hy (V 3)}
lemma bp_chart [SymbolAlg] (ha : Profile S b A r 3 2 a) (hf : Profile S b B r 3 2 f)
    (hr : Ev (1 ≤ r)) (s : Hy SPatch) (hx : Ev (‖x‖ < 1/8)) :
    Ev (Page.space.chartSym s (spatialPoisson a f) x =
      pb (Page.space.chartSym s a) (Page.space.chartSym s f) x) := by
  have sx : Small x := hx.mono fun g => g.le
  apply Ev.mono _ (fun h => funext h)
  refine ev_forall.mpr fun ξ => ?_
  have ca := (panel (ha.lower (by decide)) s).c_one hr
  have cf := (panel (hf.lower (by decide)) s).c_one hr
  have da := (chart_panel (n := 1) ha hr s).differentiable le_rfl le_rfl sx ξ
  have df := (chart_panel (n := 1) hf hr s).differentiable le_rfl le_rfl sx ξ
  filter_upwards [hx, ca, cf, da, df] with _ hx ca cf da df
  refine (s.poisson_inChart (a := a) (c := f) (x,ξ) (ca _ hx) (cf _ hx)).trans ?_
  rw [pb, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (bp_eq da i).2 (bp_eq df i).1)
    (congrArg₂ (· * ·) (bp_eq da i).1 (bp_eq df i).2)

end

/-! ## First variation of the convolution

We perturb the principal kernels by first order in their base.
The perturbation integral computes an inverse Fourier transform
of the bracket, by first moments.

First we package an additive relation: integrating u produces
the value at z of the inverse transform of f (both integrable).
-/

section
variable [NormedSpace ℂ E]

structure Computes (z : V m) (u f : V m → E) : Prop extends IntegralOf u (kernelIFT f z) where
  rhs : Integrable f

variable {z : V m} {u v f g : V m → E}

lemma Computes.zero : Computes z (0 : V m → E) 0 where
  integ := integrable_zero _ _ _
  eq := by simp [kernelIFT]
  rhs := integrable_zero _ _ _

lemma Computes.add (h : Computes z u f) (k : Computes z v g) :
    Computes z (u+v) (f+g) where
  integ := h.integ.add k.integ
  eq := by
    rw [integral_add' h.integ k.integ, h.eq, k.eq, kift]
    exact (ift_add h.rhs k.rhs z).symm
  rhs := h.rhs.add k.rhs

lemma Computes.sub (h : Computes z u f) (k : Computes z v g) :
    Computes z (u-v) (f-g) where
  integ := h.integ.sub k.integ
  eq := by
    rw [integral_sub' h.integ k.integ, h.eq, k.eq, kift]
    exact (ift_sub h.rhs k.rhs z).symm
  rhs := h.rhs.sub k.rhs

lemma Computes.smul (h : Computes z u f) (c : ℂ) :
    Computes z (c • u) (c • f) where
  integ := h.integ.smul c
  eq := by
    simp only [Pi.smul_apply, integral_smul, h.eq, kift]
    exact (ift_smul ..).symm
  rhs := h.rhs.smul c

lemma computes_sum {ι : Type} {z : Hy (V m)} {u f : Hy (ι → V m → E)}
    (s : Finset ι) (h : ∀ i, Ev (Computes z (u i) (f i))) :
    Ev (Computes z (∑ i ∈ s, u i) (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .of_forall Computes.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).and ih).mono fun g => g.1.add g.2

end

lemma computes_mul {a f : Hy (V m → Matrix I I ℂ)} (ha : Fleet b A 16 a)
    (hf : Fleet b B 16 f) (hm : m ≤ 4) (z : Hy (V m)) :
    Ev (Computes z (fun v => kernelIFT a v * kernelIFT f (z-v)) (a * f)) := by
  have g := ha.bilinear (mm ℝ) hf
  simp only [mm_real] at g
  filter_upwards [mul_kift ha hf hm le_rfl z, fleet_integ g (by omega)]
    with _ h i
  exact ⟨h,i⟩

section
variable [NormedSpace ℂ E]

/-- Kernel derivative and moment formulae. -/
structure Formulas (p : ℝ) (a : V m → V m → E) (x : V m) : Prop where
  base (v z : V m) :
    dx (transform a) x v z = ∑ i, v i • kernelIFT (bx a x i) z
  moment (i) (z : V m) :
    (-(p⁻¹ • z)) i • transform a x z = ip p • kernelIFT (bξ a x i) z

lemma formulas [FiniteDimensional ℂ E] {a : Hy (V m → V m → E)}
    (h : Panel b A r 17 2 a) (hm : m ≤ 4) (hr : Ev (1 ≤ r))
    {x : Hy (V m)} (hx : Small x) (p : Hy ℝ) :
    Ev (Formulas p a x) := by
  have := fourierAPI
  filter_upwards [h.d_transform le_rfl hr (by omega) hx,
      (h.fleet (widen hx)).moment hm (by decide)] with _ d g
  constructor
  · intro v z
    simp only [bx, ← (d z).2, dx]
    exact coord_exp _ v
  · intro i z
    simp only [transform, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← neg_mul, mul_smul,
      g i z, ← smul_assoc]
    have e : -p⁻¹ • Complex.I = ip p := by
      simp only [ip, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_inv,
        mul_inv_rev, Complex.inv_I]
      ring
    rw [e]

end

/-- Linear response to offset -v/p. -/
def bend [NormedSpace ℝ E] (p : ℝ) (a : V m → V m → E) (x v u : V m) :=
  dx a x (-(p⁻¹ • v)) u

/-- First variation combination. -/
def twist (p : ℝ) (a f : Square m I) (x v u : V m) :=
  a x v * bend p f x v u - bend p a x u v * f x u

def twistConv (a f : Square m I) (x z : V m) (i : Fin m) (v : V m) :=
  kernelIFT (bξ a x i) v * kernelIFT (bx f x i) (z-v) -
    kernelIFT (bx a x i) v * kernelIFT (bξ f x i) (z-v)

lemma twist_expand {p : ℝ} {a f : Square m I} {x : V m}
    (ha : Formulas p a x) (hf : Formulas p f x) (z : V m) :
    (fun v => twist p (transform a) (transform f) x v (z-v)) =
      ip p • ∑ i, twistConv a f x z i := by
  funext v
  rw [twist, bend, bend, ha.base, hf.base, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_sub_distrib, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twistConv, smul_sub (ip p)]
  apply congrArg₂ (· - ·)
  · rw [Matrix.mul_smul, ← Matrix.smul_mul, ha.moment, Matrix.smul_mul]
  · rw [Matrix.smul_mul, ← Matrix.mul_smul, hf.moment, Matrix.mul_smul]

lemma bxi_fleet [NormedSpace ℝ E] {a : Hy (V m → V m → E)}
    {x : Hy (V m)} (h : Fleet b A 17 (a x)) (i : Fin m) :
    Fleet b A 16 (bξ a x i) :=
  fun ξ => ((h ξ).pd i (k := 16)).mono (by ugrow [])

lemma twist_computes {a f : Hy (Square m I)}
    (ha : Panel b A r 17 2 a) (hf : Panel b B r 17 2 f)
    (hm : m ≤ 4) (hr : Ev (1 ≤ r)) {x : Hy (V m)} (hx : Small x)
    (p : Hy ℝ) (z : Hy (V m)) :
    Ev (Computes z (fun v => twist p (transform a) (transform f) x v (z-v))
      (ip p • pb a f x)) := by
  have g : Ev (Computes z (∑ i, twistConv a f x z i) (pb a f x)) := by
    apply computes_sum
    intro i
    have l := computes_mul (bxi_fleet (ha.fleet (widen hx)) i)
      ((hf.dx_bound le_rfl hr hx (Pi.single i 1)).lower (by decide)) hm z
    have r := computes_mul ((ha.dx_bound le_rfl hr hx (Pi.single i 1)).lower (by decide))
      (bxi_fleet (hf.fleet (widen hx)) i) hm z
    exact (l.and r).mono fun h => h.1.sub h.2
  filter_upwards [g, formulas ha hm hr hx p, formulas hf hm hr hx p] with _ g a f
  rw [twist_expand a f]
  exact g.smul (ip p)

def twistAt (s : d.Chart) (p : ℝ) (a f : d.Sym I I) (x z v : d.Vec) :=
  twist p (principal s a) (principal s f) x v (z-v)

lemma twist_integral [LocalGeoAPI] [SymbolAlg] [HPeriod] {a f : Hy (Page.space.Sym I I)}
    (ha : Profile S b A r 19 2 a) (hf : Profile S b B r 19 2 f) (hr : Ev (1 ≤ r))
    (s : Hy Page.space.Chart) (p : Hy ℝ) {x : Hy (V 3)} (hx : Ev (‖x‖ < 1/8))
    (z : Hy (V 3)) :
    Ev (IntegralOf (twistAt s p a f x z)
      (principal s (ip p • spatialPoisson a f) x z)) := by
  have sx : Small x := hx.mono fun g => g.le
  have e := bp_chart (ha.lower (by decide)) (hf.lower (by decide)) hr s hx
  have g := twist_computes (chart_panel ha hr s) (chart_panel hf hr s) (dim_le S) hr sx p z
  unfold twistAt principal
  unfold transform at g
  filter_upwards [e,g] with _ e g
  rw [← e] at g
  exact g.toIntegralOf

/-! ## Cross centrality -/

lemma commute_integral {B : Matrix I I ℂ} {f : V m → Matrix I I ℂ}
    (h : ∀ z, Commute (f z) B) : Commute (∫ z, f z) B := by
  by_cases hi : Integrable f
  · let R : Matrix I I ℂ →L[ℂ] Matrix I I ℂ := (mm ℂ).flip B
    let L : Matrix I I ℂ →L[ℂ] Matrix I I ℂ := mm ℂ B
    have e : (fun z => R (f z)) = fun z => L (f z) :=
      funext fun z => by simp only [R, L, ContinuousLinearMap.flip_apply, mm_complex, (h z).eq]
    have g : R (∫ z, f z) = L (∫ z, f z) := by
      rw [← R.integral_comp_comm hi, ← L.integral_comp_comm hi, e]
    unfold Commute SemiconjBy
    simpa only [R,L,ContinuousLinearMap.flip_apply, mm_complex] using g
  · rw [integral_undef hi]
    exact Commute.zero_left _

section
variable [Period]

structure Cross (X Y : d.Op I I) (a f : d.Sym I I) : Prop where
  pp : ∀ x ξ y η, Commute (a x ξ) (f y η)
  pk : ∀ x ξ y z, Commute (a x ξ) (kernel d Y y z)
  kp : ∀ x ξ y z, Commute (f x ξ) (kernel d X y z)

variable {X Y : d.Op I I} {a f : d.Sym I I} {M : Matrix I I ℂ}
omit [Period] in
lemma commute_principal (h : ∀ x ξ, Commute (a x ξ) M) (s : d.Chart) (x v) :
    Commute (principal s a x v) M := by
  unfold principal kernelIFT
  exact (commute_integral fun _ => (h _ _).smul_left _).smul_left _

lemma commute_block (h : ∀ x y, Commute M (kernel d X x y)) (s : d.Chart) (p x y) :
    Commute M (block s p X x y) := by
  unfold block chartKernel
  exact ((h _ _).smul_right _).smul_right _

lemma Cross.pp' (h : Cross X Y a f) (s : d.Chart) (x v u) :
    Commute (principal s a x v) (principal s f x u) := by
  refine commute_principal (fun _ _ => Commute.symm ?_) _ _ _
  exact commute_principal (fun _ _ => (h.pp ..).symm) _ _ _

lemma Cross.pk' (h : Cross X Y a f) (s : d.Chart) (p x v y z) :
    Commute (principal s a x v) (block s p Y y z) :=
  commute_principal (fun _ _ => commute_block (h.pk _ _) _ _ _ _) _ _ _

lemma Cross.kp' (h : Cross X Y a f) (s : d.Chart) (p x v y z) :
    Commute (principal s f x v) (block s p X y z) :=
  commute_principal (fun _ _ => commute_block (h.kp _ _) _ _ _ _) _ _ _

end

/-! ## Rectangle cancellation

Lay out the two wings as paths in a parallelogram from x to y.
Opposite sides see the same scaled displacement; translating across
the parallelogram relates their kernels.

Here is an algebraic estimate at one such pair of displacements.
M and M' are kernels on opposite sides, approximated by a single
principal U and differing to first order by T. Likewise N, N' on
the other two sides.
-/

structure Sides (b : Budget) (A ε : Hy ℝ) (M M' U T : Hy E) : Prop where
  val : ‖U‖ ≲[b] A
  left : ‖M-U‖ ≲[b] A * ε
  right : ‖M'-U‖ ≲[b] A * ε
  sub : ‖M'-M-T‖ ≲[b] A * ε^2

lemma rectangle_eq {R : Type} [NonUnitalNonAssocRing R] (M M' U T N N' W D : R)
    (h : Commute U W) (f : Commute U N) (g : Commute W M') :
    M*N' - N*M' - (U*D - T*W) =
      (U*(N'-N-D) - (M'-M-T)*W) + ((M-U)*(N'-W) - (N-W)*(M'-U)) := by
  simp only [mul_sub, sub_mul, h.eq, f.eq, g.eq]
  abel

lemma rectangle {M M' U T N N' W D : Hy (Matrix I I ℂ)} {ε : Hy ℝ}
    (hM : Sides b A ε M M' U T) (hN : Sides b B ε N N' W D)
    (hc : Ev (Commute U W ∧ Commute U N ∧ Commute W M')) :
    ‖M*N' - N*M' - (U*D - T*W)‖ ≲[b] A * B * ε^2 := by
  refine b_congr (hc.mono fun h => rectangle_eq _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2)
    (b_add (b_sub ?_ ?_) (b_sub ?_ ?_))
  · exact (b_mul hM.val hN.sub).trans (by ugrow [])
  · exact (b_mul hM.sub hN.val).trans (by ugrow [])
  · exact (b_mul hM.left hN.right).trans (by ugrow [])
  · exact (b_mul hN.left hM.right).trans (by ugrow [])

variable {a f : Hy (d.Sym I I)} {X Y : Hy (d.Op I I)} {c c' : ℝ}
variable {x y u v z : Hy d.Vec}

section
variable [LocalGeoAPI] [KernelAPI] [HPeriod]

lemma run_sides (h : Snap d b A p r (n+10) 2 X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hc : c < 1/8) {x y : Hy (Bool → d.Vec)}
    (e : Run p c (-(p⁻¹ • u)) v x y) :
    Sides b (A * dust n ‖v‖ * (1+‖u‖)^2) (r/p)
      (block s p X (x false) (y false)) (block s p X (x true) (y true))
      (principal s a (x false) v) (bend p (principal s a) (x false) u v) := by
  have g := run_link (n := n) (snap_lower h hs.hp (by omega)) hs.hp s hc e
  have w := e.left.big hc
  have l := (e.left.widen hc.le).norm
  have hp := principal_panel h.profile hs.hr s
  have dn : ‖-(p⁻¹ • u)‖ ≲[b] ‖u‖/p := b_neg (inv_cost b p u)
  have dx := (norm_ev b e.left.shift).trans dn
  constructor
  · exact (fleet_val (hp.fleet (w false)) v).trans (by ugrow [])
  · exact (g.val false).trans (by ugrow [])
  · refine b_congr (.of_forall (sub_add_sub_cancel _ (principal s a (x true) v) _).symm)
      (b_add ((g.val true).trans (by ugrow [])) ?_)
    exact (fleet_val (hp.lip (w true) (w false)) v).trans (by ugrow [dx])
  · have j := g.gap le_rfl
    have t := fleet_val (hp.quad le_rfl (l false) (l true)) v
    refine b_congr ?_ (b_add (j.trans ?_) (t.trans ?_))
    · filter_upwards [e.left.shift] with _ g
      simp only [bend, tailX, Pi.sub_apply, g]
      abel
    · unfold tilt
      ugrow [hs.hp,dn]
    · ugrow [dx]

lemma via_sides (h : Snap d b A p r (n+10) 2 X a) (hs : SnapRange b p r)
    (s : Hy d.Chart) (hc : c < 1/8)
    (ux : Ev (‖x‖ ≤ c)) (uy : Ev (‖y‖ ≤ c))
    (ex : Ev (x-y = p⁻¹ • z)) (hu : Ev (z-v = u))
    (tv : Ev (‖via p x v‖ ≤ c)) (tu : Ev (‖via p x u‖ ≤ c)) :
    Sides b (A * dust n ‖v‖ * (1+‖u‖)^2) (r/p)
      (block s p X x (via p x v)) (block s p X (via p x u) y)
      (principal s a x v) (bend p (principal s a) x u v) := by
  apply run_sides h hs s hc (x := fun i => cond i (via p x u) x)
    (y := fun i => cond i y (via p x v))
  refine ⟨⟨Bool.rec ux tu, ?_⟩, ⟨Bool.rec tv uy, ?_⟩, ?_⟩
  · simp only [via, Bool.cond_true, Bool.cond_false]
    exact .of_forall (by intro; abel)
  · exact (via_split ex hu).mono (fun g => by simp [← g])
  · rintro (_|_)
    · exact .of_forall (sub_sub_cancel ..)
    · exact via_split ex (hu.mono fun g => by rw [← g, sub_sub_cancel])

end

lemma dust_sq (b : Budget) (n : ℕ) (u : Hy E) :
    (1+‖u‖)^2 * dust (n+2) ‖u‖ ≲[b] dust n ‖u‖ := by
  refine (dust_spend (n' := n) (j := 2) (B := 1) (enn u) le_rfl (by ugrow [])).trans
    (by simp only [one_mul]; exact .rfl)

lemma two_far {u v : Hy E} (n : ℕ) (hs : SnapRange b p r)
    (h : p ≲[b] ‖v‖ ∨ p ≲[b] ‖u‖) :
    dust (n+2) ‖v‖ * dust (n+2) ‖u‖ ≲[b] (r/p)^2 * dust n ‖v‖ * dust n ‖u‖ := by
  rcases h with hv | hu
  · exact (dust_far_two n hs hv).mul (dust_lower b (enn u) (by omega))
  · exact ((dust_lower b (enn v) (show n ≤ n+2 by omega)).mul
      (dust_far_two n hs hu)).trans (by ugrow [])

section
variable [LocalGeoAPI] [HPeriod]
lemma bend_bound (ha : Profile d b A r (n+10) 2 a)
    (hs : SnapRange b p r) (s : Hy d.Chart) (hx : Small x) (v u : Hy d.Vec) :
    ‖bend p (principal s a) x v u‖ ≲[b] A * (1+‖v‖) * dust n ‖u‖ := by
  have f := (principal_panel ha hs.hr s).dx_bound le_rfl hs.hr hx (-(p⁻¹ • v))
  exact (fleet_val f u).trans (by ugrow [b_neg (inv_cost b p v), err_small hs])

lemma principal_spare (ha : Profile d b A r (n+10) 2 a)
    (s : Hy d.Chart) (hx : Small x) (v : Hy d.Vec) :
    ‖principal s a x v‖ ≲[b] A / (1+‖v‖) * dust n ‖v‖ := by
  refine (fleet_val (principal_fleet (n := n+2) ha s (widen hx)) v).trans ?_
  ugrow [dust_sq b n v]

lemma twist_bound (ha : Profile d b A r (n+10) 2 a)
    (hf : Profile d b B r (n+10) 2 f)
    (hs : SnapRange b p r) (s : Hy d.Chart) (hx : Small x) (v u : Hy d.Vec) :
    ‖twist p (principal s a) (principal s f) x v u‖ ≲[b]
      A * B * dust n ‖v‖ * dust n ‖u‖ := by
  apply b_sub
  · exact (b_mul (principal_spare ha s hx v) (bend_bound hf hs s hx v u)).trans (by ugrow [])
  · exact (b_mul (bend_bound ha hs s hx u v) (principal_spare hf s hx u)).trans (by ugrow [])

variable [KernelAPI]

/-- The integrand estimate in the first commutator formula. -/
lemma wing_twist (hx : Snap d b A p r (n+12) 2 X a)
    (hy : Snap d b B p r (n+12) 2 Y f)
    (hs : SnapRange b p r) (h : Ev (Cross X Y a f))
    (s : Hy d.Chart) (hc : c' < 1/8) (hw : c < c')
    (ux : Ev (‖x‖ ≤ c)) (uy : Ev (‖y‖ ≤ c))
    (ex : Ev (x-y = p⁻¹ • z)) (hu : Ev (z-v = u)) :
    ‖wing c' s p X Y x y v - wing c' s p Y X x y u -
        twist p (principal s a) (principal s f) x v u‖ ≲[b]
      A * B * (r/p)^2 * dust n ‖v‖ * dust n ‖u‖ := by
  have ux' := ux.mono fun g => g.trans hw.le
  have uy' := uy.mono fun g => g.trans hw.le
  have hv : Ev (z-u = v) := hu.mono fun g => by rw [← g, sub_sub_cancel]
  by_cases far : p ≲[b] ‖v‖ ∨ p ≲[b] ‖u‖
  · have sx : Small x := ux'.mono fun g => g.trans hc.le
    have sy : Small y := uy'.mono fun g => g.trans hc.le
    have g := twist_bound (n := n+2) hx.profile hy.profile hs s sx v u
    refine (b_sub (b_sub ?_ ?_) g).trans (by ugrow [two_far n hs far])
    · exact wing_bound (hx.swift.lower hs.ppos (by omega)) (hy.swift.lower hs.ppos (by omega))
        hs.hp s (hc.le.trans (by norm_num)) (widen sx) (widen sy) ex hu
    · exact (wing_bound (n := n+2) (hy.swift.lower hs.ppos (by omega))
        (hx.swift.lower hs.ppos (by omega)) hs.hp s
        (hc.le.trans (by norm_num)) (widen sx) (widen sy) ex hv).trans (by ugrow [])
  · obtain ⟨nv,nu⟩ := not_or.mp far
    have tv := via_near hw ux nv
    have tu := via_near hw ux nu
    have M := via_sides (n := n+2) hx hs s hc ux' uy' ex hu tv tu
    have N := via_sides (n := n+2) hy hs s hc ux' uy' ex hv tu tv
    have g := rectangle M N (h.mono fun g => ⟨g.pp' .., g.pk' .., g.kp' ..⟩)
    refine (b_congr ?_ g).trans (by ugrow [dust_sq b n v, dust_sq b n u])
    filter_upwards [tv,tu] with _ tv tu
    simp only [wing, ite_eq_left tv, ite_eq_left tu, twist]

/-! ## Integration -/

lemma int_wing (hx : Snap d b A p r (n+17) 2 X a)
    (hy : Snap d b B p r (n+17) 2 Y f)
    (hs : SnapRange b p r) (h : Ev (Cross X Y a f))
    (s : Hy d.Chart) (hc : c' < 1/8) (hw : c < c')
    (ux : Ev (‖x‖ ≤ c)) (uy : Ev (‖y‖ ≤ c)) (ex : Ev (x-y = p⁻¹ • z)) :
    ‖∫ v, wing c' s p X Y x y v - wing c' s p Y X x y (z-v) -
      twistAt s p a f x z v‖ ≲[b] A * B * (r/p)^2 * dust n ‖z‖ :=
  int_double (dim_le d) fun _ => wing_twist hx hy hs h s hc hw ux uy ex (.of_forall rfl)

variable [BaseAPI]

lemma comm_lead (hx : Snap d b A p r (n+17) 2 X a)
    (hy : Snap d b B p r (n+17) 2 Y f)
    (hs : SnapRange b p r) (h : Ev (Cross X Y a f))
    (s : Hy d.Chart) (hc : c < 1/8)
    (ux : Ev (‖x‖ ≤ c)) (uy : Ev (‖y‖ ≤ c))
    {T : Hy (Matrix I I ℂ)}
    (ht : Ev (IntegralOf (twistAt s p a f x (p • (x-y))) T)) :
    ‖block s p (X ⊚ Y - Y ⊚ X) x y - T‖ ≲[b]
      A * B * (r/p)^2 * dust n (p * ‖x-y‖) := by
  obtain ⟨c',hw,hc'⟩ := exists_between hc
  have w := hc.le.trans (show (1:ℝ)/8 ≤ 25/64 by norm_num)
  have vx := hx.swift.lower hs.ppos (show n+7 ≤ n+17 by omega)
  have vy := hy.swift.lower hs.ppos (show n+7 ≤ n+17 by omega)
  have g := int_wing hx hy hs h s hc' hw ux uy
    (z := p • (x-y)) (hs.ppos.mono fun hp => (inv_smul_smul₀ hp.ne' _).symm)
  refine b_congr ?_ (b_add (g.trans (.mul .rfl (dust_scale b n hs.hp _).1))
    (b_sub (spill_bound vx vy hs w hw s ux uy)
      ((spill_bound vy vx hs w hw s ux uy).trans (by ugrow []))))
  filter_upwards [vx.reg, vy.reg, hs.ppos, ht] with _ vx vy hp ht
  have wc' : c' ≤ 25/64 := hc'.le.trans (by norm_num)
  have u := block_split vx vy wc' hp s x y
  have t := block_split vy vx wc' hp s x y
  have i := t.1.comp_sub_left (p • (x-y))
  have j := u.1.sub i
  rw [Pi.sub_def] at j
  rw [block_sub, u.2, t.2, integral_sub j ht.integ, integral_sub u.1 i,
    integral_sub_left_eq_self, ht.eq]
  abel

lemma comm_swift (hx : Snap d b A p r (n+96) 2 X a)
    (hy : Snap d b B p r (n+96) 2 Y f)
    (hs : SnapRange b p r) (h : Ev (Cross X Y a f)) :
    Swift d b (A * B * (r/p)) p n (X ⊚ Y - Y ⊚ X) := by
  have xy := snap_mul (n := n+32) hx hy hs
  have yx := snap_mul (n := n+32) hy hx hs
  refine snap_gain (snap_congr (snap_sub xy (snap_mono yx (by ugrow [])) (by omega))
    (.of_forall rfl) ?_) hs (by omega)
  exact h.mono fun g => sub_eq_zero.mpr (funext fun _ => funext fun _ => (g.pp ..).eq)

lemma snap_comm [SymbolAlg] {X Y : Hy (Page.space.Op I I)} {a f : Hy (Page.space.Sym I I)}
    (hx : Snap S b A p r (n+96) 2 X a)
    (hy : Snap S b B p r (n+96) 2 Y f)
    (hs : SnapRange b p r) (h : Ev (Cross X Y a f)) :
    Snap S b (A * B * (r/p)) p r n 1 (X ⊚ Y - Y ⊚ X) (ip p • spatialPoisson a f) where
  swift := comm_swift hx hy hs h
  profile := ipoisson_profile (hx.profile.lower (by omega)) (hy.profile.lower (by omega)) hs.hr p
  lead s c hc x y ux uy := by
    simp only [error_eq]
    refine (comm_lead (n := n) (snap_lower hx hs.hp (by omega))
      (snap_lower hy hs.hp (by omega)) hs h s hc ux uy ?_).trans (by unfold dust; ugrow [])
    exact twist_integral (hx.profile.lower (by omega)) (hy.profile.lower (by omega))
      hs.hr s p (ux.mono fun g => g.trans_lt hc) _
  jet hk := by omega

end

/-! ## Block scalar case -/

section
variable {ι : Type} (t : I → ι)

lemma commute_tag (M N : Matrix I I ℂ)
    (ho : ∀ i j, i ≠ j → M i j = 0)
    (hd : ∀ i j, t i = t j → M i i = M j j)
    (hn : ∀ i j, t i ≠ t j → N i j = 0) :
    Commute M N := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · by_cases h : t i = t j
    · rw [hd i j h, mul_comm]
    · rw [hn i j h, mul_zero, zero_mul]
  · intro _ _ h; rw [ho _ _ h, mul_zero]
  · intro _ _ h; rw [ho _ _ h.symm, zero_mul]

variable [Period] {X Y : d.Op I I} {a f : d.Sym I I}

omit [Fintype I] in
lemma kernel_tag (h : ∀ i j, t i.2 ≠ t j.2 → X.get i j = 0) (x y i j) (g : t i ≠ t j) :
    kernel d X x y i j = 0 := by
  have e : X.cell i j = 0 := MatOp.ext (fun u v => h (u.1,i) (v.1,j) g)
  rw [← kernel_cell d X i j x y () (), e, kernel_zero]
  rfl

lemma cross_tag
    (ho : ∀ x ξ i j, i ≠ j → a x ξ i j = 0 ∧ f x ξ i j = 0)
    (hd : ∀ x ξ i j, t i = t j →
      a x ξ i i = a x ξ j j ∧ f x ξ i i = f x ξ j j)
    (h : ∀ i j, t i.2 ≠ t j.2 → X.get i j = 0 ∧ Y.get i j = 0) :
    Cross X Y a f where
  pp x ξ y η := commute_tag t _ _ (fun _ _ g => (ho x ξ _ _ g).1)
    (fun _ _ g => (hd x ξ _ _ g).1)
    (fun _ _ g => (ho y η _ _ (mt (congrArg t) g)).2)
  pk x ξ _ _ := commute_tag t _ _ (fun _ _ g => (ho x ξ _ _ g).1)
    (fun _ _ g => (hd x ξ _ _ g).1)
    (kernel_tag t (fun _ _ g => (h _ _ g).2) _ _)
  kp x ξ _ _ := commute_tag t _ _ (fun _ _ g => (ho x ξ _ _ g).2)
    (fun _ _ g => (hd x ξ _ _ g).2)
    (kernel_tag t (fun _ _ g => (h _ _ g).1) _ _)

end

lemma commAPI [LocalGeoAPI] [KernelAPI] [BaseAPI] [SymbolAlg] : SnapAPI.Comm where
  comm h g hs hh hx hy := snap_comm h g hs
    ((hh.and (hx.and hy)).mono fun e => ⟨e.1, e.2.1, e.2.2⟩)
  comm_index t h g hs ho hd hop := snap_comm h g hs
    ((ho.and (hd.and hop)).mono fun e => cross_tag t e.1 e.2.1 e.2.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Single
