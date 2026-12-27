module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Comets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Ribs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Norm
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Single-row primitive

Given nonzero row v and upper-half-plane point z let p=(z,1),
u=p/⟨v,p⟩. On affine line ⟨v,w⟩=1 consider the integral
of mast(w) det(dw,w) from conjugate(u) to u. Dividing by 2i
gives a real vertical blade G, a primitive for the imaginary part
of the holomorphic Eisenstein kernel.

Here we give this computation at the level of ordinary derivatives;
the exterior derivative version follows easily. Our integral
formula also displays smooth dependence on the real row,
which will be used to justify lattice sums in weight two as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open Plate

variable {t : ℕ}
abbrev Hull (t : ℕ) := Blade (Plane t)
abbrev Col := ℂ × ℂ


lemma mast_deg (u) : Blade.Deg t (mast t u) := Blade.deg_wedge _

lemma mast_smul (c : ℂ) (u) : mast t (c • u) = c^t • mast t u := by
  unfold mast
  rw [show rib (c • u) = fun i : Fin t => c • rib u i from funext (rib_smul c u)]
  simpa using (Blade.wedge t).map_smul_univ (fun _ => c) (rib u)

lemma rib_star (u : Col) (i : Fin t) :
    Blade.barCov (rib u i) = rib (star u) i := by
  apply LinearMap.ext; intro
  simp

lemma mast_star (u) : Blade.bar (mast t u) = mast t (star u) := by
  simp [mast, Blade.wedge_apply, map_list_prod, List.map_ofFn, Function.comp_def, rib_star]

/-- Continuous generator map in the column variable. -/
def plume (i : Fin t) : Col →L[ℂ] Hull t :=
  LinearMap.toContinuousLinearMap {
    toFun u := Blade.of (rib u i)
    map_add' _ _ := by rw [rib_add, map_add]
    map_smul' _ _ := by rw [rib_smul, map_smul]; rfl
  }

private def mastList (l : List (Fin t)) (u : Col) : Hull t :=
  (l.map fun i => plume i u).prod

private lemma mast_list (u) : mast t u = mastList (List.finRange _) u := by
  rw [mast, Blade.wedge_apply, mastList, List.finRange, List.map_ofFn]
  rfl

private lemma mastList_smooth (l : List (Fin t)) {n} : ContDiff ℂ n (mastList l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih => exact (plume i).contDiff.mul ih


lemma mast_smooth (t : ℕ) {n} : ContDiff ℂ n (mast t) :=
  (show mast t = mastList (List.finRange _) from funext mast_list).symm ▸ mastList_smooth _

lemma mast_cont (t : ℕ) : Continuous (mast t) :=
  (mast_smooth _ (n := 1)).continuous

/-! ## Segment blade -/

open MeasureTheory

/-- Interpolation on columns. -/
def jib (a b : Col) (r : ℝ) : Col := (1 - (r : ℂ)) • a + (r : ℂ) • b

lemma jib_cont (a b) : Continuous (jib a b) := by unfold jib; fun_prop

def sail (t : ℕ) (a b : Col) : Hull t :=
  ∫ r in (0 : ℝ)..1, mast t (jib a b r)

/-- Map out of a sail integral. -/
lemma sail_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : Hull t →ₗ[ℝ] E) (a b) :
    L (sail t a b) = ∫ r in (0 : ℝ)..1, L (mast t (jib a b r)) :=
  (L.toContinuousLinearMap.intervalIntegral_comp_comm
    (((mast_cont _).comp (jib_cont a b)).intervalIntegrable ..)).symm

lemma sail_deg (a b) : Blade.Deg t (sail t a b) := by
  change ((Blade.part t).restrictScalars ℝ) (sail t a b) = _
  rw [sail_map]
  unfold sail
  refine intervalIntegral.integral_congr fun r _ => ?_
  exact mast_deg _



lemma sail_star (a b) : Blade.bar (sail t a b) = sail t (star a) (star b) := by
  change Blade.bar.toLinearMap (sail t a b) = _
  rw [sail_map, sail]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp [mast_star, jib]

lemma sail_symm (a b) : sail t a b = sail t b a := by
  have h (r) : jib b a (1-r) = jib a b r := by simp [jib, add_comm]
  simpa only [sail, h, sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun r => mast t (jib b a r)) 1)

lemma sail_smul (c : ℂ) (a b) : sail t (c • a) (c • b) = c^t • sail t a b := by
  have h (r) : jib (c • a) (c • b) r = c • jib a b r := by unfold jib; module
  simp_rw [sail, h, mast_smul, intervalIntegral.integral_smul]

private lemma weighted_cont (l : List (Fin t)) {k : ℝ → ℂ} (hk : Continuous k) (a b) :
    Continuous (fun r => k r • mastList l (jib a b r)) :=
  hk.smul ((mastList_smooth _ (n := 1)).continuous.comp (jib_cont a b))

private lemma weighted_mul {f : ℝ → Hull t} (c : Hull t) (hf : Continuous f) :
    ∫ r in (0 : ℝ)..1, c * f r = c * ∫ r in (0 : ℝ)..1, f r :=
  (ContinuousLinearMap.mul ℂ _ c).intervalIntegral_comp_comm (hf.intervalIntegrable ..)


private lemma weighted_smooth (l : List (Fin t)) {n} {k : ℝ → ℂ} (hk : Continuous k) :
    ContDiff ℂ n (fun p : Col × Col =>
      ∫ r in (0 : ℝ)..1, k r • mastList l (jib p.1 p.2 r)) := by
  induction l generalizing k with
  | nil => simp only [mastList,List.map_nil,List.prod_nil]; exact contDiff_const
  | cons i l ih =>
    have h1 : Continuous (fun r => k r * (1-r)) := hk.mul (by fun_prop)
    have h2 : Continuous (fun r => k r * r) := hk.mul (by fun_prop)
    convert! (((plume i).contDiff.comp contDiff_fst).mul (ih h1)).add
      (((plume i).contDiff.comp contDiff_snd).mul (ih h2)) using 1
    funext p
    have h1' := weighted_cont l h1 p.1 p.2
    have h2' := weighted_cont l h2 p.1 p.2
    simp only [Function.comp_apply]
    rw [← weighted_mul _ h1', ← weighted_mul _ h2',
      ← intervalIntegral.integral_add]
    swap; · exact (continuous_const.mul h1').intervalIntegrable ..
    swap; · exact (continuous_const.mul h2').intervalIntegrable ..
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [show mastList (i::l) (jib p.1 p.2 r) = plume i _ * mastList l _ from rfl, jib,
      map_add, map_smul, map_smul, add_mul]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]

lemma sail_smooth {n} : ContDiff ℂ n (Function.uncurry (sail t)) := by
  change ContDiff ℂ n (fun p : Col × Col => sail t p.1 p.2)
  simp only [sail, mast_list]
  simpa only [one_smul] using
    (weighted_smooth (t := t) (n := n) (List.finRange _) (k := fun _ => 1) continuous_const)


/-! ## The row kernels -/

open Complex (I)

/-- Normalized column. -/
def bow (v : Row ℝ) (z : ℂ) : Col := (chord v z)⁻¹ • (z, (1 : ℂ))

/-- Difference of line parameters. -/
def wake (v : Row ℝ) (z w : ℂ) : ℂ := (z-w) / (chord v z * chord v w)

/-- G kernel. -/
def buoy (t : ℕ) (v : Row ℝ) (z : ℂ) : Hull t :=
  (wake v z (conj z) / (2*I)) • sail t (bow v (conj z)) (bow v z)

/-- Holomorphic vertical kernel (wedge with dz for A). -/
def fleet (t : ℕ) (v : Row ℝ) (z : ℂ) : Hull t :=
  ((chord v z ^ (t+2))⁻¹) • mast t (z,1)

lemma chord_conj (v z) : chord v (conj z) = conj (chord v z) := by simp [chord]

lemma star_bow (v z) : star (bow v z) = bow v (conj z) := by apply Prod.ext <;> simp [bow, chord_conj]

lemma buoy_zero (z) : buoy t 0 z = 0 := by simp [buoy, wake]

lemma fleet_zero (z) : fleet t 0 z = 0 := by simp [fleet]

lemma buoy_real (v z) : Blade.bar (buoy t v z) = buoy t v z := by
  rw [buoy, Blade.bar_smul, sail_star, star_bow, star_bow, (starRingEnd_self_apply _), sail_symm]
  congr 1
  simp [wake, chord_conj, map_ofNat]
  rw [mul_comm (conj _), div_neg, ← neg_div, ← neg_div, neg_sub]

lemma fleet_bar (v z) : Blade.bar (fleet t v z) = fleet t v (conj z) := by
  simp [fleet, Blade.bar_smul, mast_star, chord_conj, show star (z, (1 : ℂ)) = (conj z, 1) by apply Prod.ext <;> simp]


lemma buoy_deg (v z) : Blade.Deg t (buoy t v z) :=
  (sail_deg ..).smul _

lemma bow_scale (c : ℝ) (v z) : bow (c • v) z = (c : ℂ)⁻¹ • bow v z := by
  rw [bow, bow, chord_smul, mul_inv, smul_smul]

lemma wake_scale (c : ℝ) (v z w) :
    wake (c • v) z w = ((c : ℂ)^2)⁻¹ * wake v z w := by
  rw [wake, wake, chord_smul, chord_smul, mul_mul_mul_comm (c : ℂ), sq, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv, mul_left_comm]

lemma buoy_scale (c : ℝ) (v z) :
    buoy t (c • v) z = ((c : ℂ)^(t+2))⁻¹ • buoy t v z := by
  rw [buoy, bow_scale, bow_scale, sail_smul, wake_scale,
    buoy, smul_smul, smul_smul, pow_add, mul_inv, inv_pow]
  congr 1
  ring

lemma compass_buoy {s : Set ℂ} (hs : ∀ z ∈ s, 0 < z.im) :
    Compass s ↑(t+2) (fun z v => buoy t v z) where
  smooth z hz v hv := by
    have h := chord_ne hv (hs z hz)
    have h' : chord v (conj z) ≠ 0 := by rw [chord_conj]; simpa
    have cj : ContDiff ℝ 2 (starRingEnd ℂ) := Complex.conjCLE.contDiff
    refine ContDiffAt.smul (f := fun p : ℂ × Row ℝ => wake p.2 p.1 (conj p.1) / (2*I))
      (g := fun p => sail t (bow p.2 (conj p.1)) (bow p.2 p.1)) ?_ ?_
    · unfold wake
      simp only [div_eq_mul_inv]
      fun_prop (disch := norm_num [h,h'])
    · refine ((sail_smooth (n := 2) (t := t)).restrict_scalars ℝ).contDiffAt.comp (z,v)
        (f := fun p : ℂ × Row ℝ => (bow p.2 (conj p.1), bow p.2 p.1)) ?_
      unfold bow
      fun_prop (disch := simp [h,h'])

  zero z _ := buoy_zero z
  scale z _ c hc := by
    refine ⟨_, ?_, fun v => buoy_scale c v z⟩
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    simp [abs_of_nonneg (by linarith : 0 ≤ c)]

/-! ## Differential of the primitive -/

variable {v : Row ℝ} {z w z₀ : ℂ}

lemma wake_sub (hz : chord v z ≠ 0) (hw : chord v w ≠ 0) (h₀ : chord v z₀ ≠ 0) :
    wake v z z₀ - wake v w z₀ = wake v z w := by
  unfold wake
  field_simp
  unfold chord
  ring

lemma wake_deriv (hz : chord v z ≠ 0) (h₀ : chord v z₀ ≠ 0) :
    HasDerivAt (fun z => wake v z z₀) ((chord v z ^ 2)⁻¹) z := by
  have h : HasDerivAt (chord v) (v 0 : ℂ) z := by
    simpa only [mul_one] using! (((hasDerivAt_id' z).const_mul (v 0 : ℂ)).add_const (v 1 : ℂ))
  convert! ((hasDerivAt_id' z).sub_const z₀).div (h.mul_const (chord v z₀))
    (mul_ne_zero hz h₀) using 1
  field_simp
  unfold chord
  ring

lemma bow_move (hz : chord v z ≠ 0) (h₀ : chord v z₀ ≠ 0) :
    bow v z = bow v z₀ + wake v z z₀ • ((v 1 : ℂ), -(v 0 : ℂ)) := by
  apply Prod.ext <;> simp [bow, wake] <;> field_simp <;> unfold chord <;> ring

/-- FTC on a complex segment. -/
lemma segment_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {F f : ℂ → E} (hF : ∀ z, HasDerivAt F (f z) z)

    (hf : Continuous f) (a b : ℂ) :
    F b - F a = (b-a) • ∫ r in (0:ℝ)..1, f ((1-(r:ℂ))*a + r*b) := by
  let p (r : ℝ) := (1-(r:ℂ))*a + r*b
  have dp (r) : HasDerivAt p (b-a) r := by
    convert! (((Complex.ofRealCLM.hasDerivAt).const_sub 1).mul_const a).add
      ((Complex.ofRealCLM.hasDerivAt).mul_const b) using 1
    simp; ring
  have d (r) : HasDerivAt (F ∘ p) ((b-a) • f (p r)) r :=
    (hF _).scomp _ (dp r)
  rw [← intervalIntegral.integral_smul]
  simpa [p] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun r _ => d r)
      ((continuous_const.smul (hf.comp (by unfold p; fun_prop))).intervalIntegrable ..)).symm



lemma fleet_primitive (t : ℕ) (h₀ : chord v z₀ ≠ 0) :
    ∃ F : ℂ → Hull t, (∀ z, chord v z ≠ 0 → HasDerivAt F (fleet t v z) z) ∧
      ∀ z w, chord v z ≠ 0 → chord v w ≠ 0 →
        F z - F w = wake v z w • sail t (bow v w) (bow v z) := by
  let col (s : ℂ) := bow v z₀ + s • ((v 1 : ℂ), -(v 0 : ℂ))
  let f := mast t ∘ col
  have df : Differentiable ℂ f :=
    ((mast_smooth _ (n := 1)).differentiable (by decide)).comp (by unfold col; fun_prop)
  obtain ⟨F,hF⟩ := df.isExactOn_univ
  refine ⟨fun z => F (wake v z z₀), fun z hz => ?_, fun z w hz hw => ?_⟩
  · convert! (hF _ trivial).scomp z (wake_deriv hz h₀) using 1
    change fleet t v z = _ • mast t (col (wake v z z₀))
    rw [← show bow v z = col _ from bow_move hz h₀, bow, mast_smul, fleet, smul_smul,
      inv_pow, pow_add, mul_inv, mul_comm ((chord v z ^ t)⁻¹)]
  · rw [segment_primitive (fun u => hF u trivial) df.continuous, wake_sub hz hw h₀]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    dsimp only [f, Function.comp_apply]
    congr 1
    rw [bow_move hw h₀, bow_move hz h₀, jib]
    unfold col
    module


/-- Given a blade a, the imaginary part of a dz (coefficients). -/
def heddle (a : Hull t) : ℂ →L[ℝ] Hull t :=
  LinearMap.toContinuousLinearMap {
    toFun h := (2*I)⁻¹ • (h • a - conj h • Blade.bar a)
    map_add' _ _ := by rw [map_add, add_smul, add_smul]; module
    map_smul' r h := by
      rw [RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
        mul_smul, mul_smul, ← smul_sub, smul_comm _ (r : ℂ)]
      exact IsScalarTower.algebraMap_smul ℂ r _
  }

lemma heddle_apply (a : Hull t) (h : ℂ) :
    heddle a h = (2*I)⁻¹ • (h • a - conj h • Blade.bar a) := rfl

def loom (t : ℕ) : Hull t →L[ℝ] ℂ →L[ℝ] Hull t :=
  LinearMap.toContinuousLinearMap {
    toFun := heddle
    map_add' a b := by ext1; simp [heddle_apply]; module
    map_smul' r a := by
      ext1
      rw [heddle_apply, map_smul, smul_comm _ r a, smul_comm _ r (Blade.bar a),
        ← smul_sub, smul_comm _ r]
      rfl
  }

lemma loom_apply (a : Hull t) (h : ℂ) :
    loom t a h = (2*I)⁻¹ • (h • a - conj h • Blade.bar a) := rfl



theorem buoy_deriv (t : ℕ) (v : Row ℝ) (hz : 0 < z.im) :
    HasFDerivAt (buoy t v) (loom t (fleet t v z)) z := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [fleet_zero, map_zero, funext (buoy_zero (t := t))]
    exact hasFDerivAt_const ..
  have h₀ := chord_ne hv hz
  have h' : chord v (conj z) ≠ 0 := by rw [chord_conj]; simpa
  obtain ⟨F, dF, e⟩ := fleet_primitive t h₀
  have d : HasFDerivAt (fun u => (2*I)⁻¹ • (F u - F (conj u))) (loom t (fleet t v z)) z := by
    have dz := (dF _ h₀).hasFDerivAt.restrictScalars ℝ
    have dw := (dF _ h').hasFDerivAt.restrictScalars ℝ
    rw [← fleet_bar] at dw
    convert! (dz.sub (dw.comp z Complex.conjCLE.hasFDerivAt)).const_smul ((2*I)⁻¹)
  apply d.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with u hu
  have h := chord_ne hv hu
  rw [e _ _ h (by rw [chord_conj]; simpa), buoy, smul_smul, div_eq_mul_inv, mul_comm (wake ..)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
