module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Firn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signed
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Lamp kernels

Build normalized A- and G-form coefficients on charts.
Here ordinary derivatives and smoothness; covariance, then
descent and exterior derivative later.

`wick`: A
`shine`: G

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate


open Plate

/-! ## Kernels -/

variable {D t : ℕ} [NeZero D]
variable (t) (c : Tile D → ℚ) (M : Label D)

/-- Vertical coefficient: A = dz ∧ this. -/
def galley (z : ℂ) : Hull t := ruche t c M z • mast t (z,1)

def wick (z : ℂ) : Hull t := ruche t c M z • dzw t z

/-- Single G summand. -/
def glow (z : ℂ) (v : Row ℤ) : Hull t :=
  amp t c M (tile D v) • buoy t (rowCast ℝ v) z

/-- G. -/
def shine (z : ℂ) : Hull t := ∑' v, glaze D (glow t c M z) v

lemma wick_eq (z) :
    wick t c M z = Blade.of (dz t) * galley t c M z := by
  rw [wick, dzw, galley, mul_smul_comm]

lemma glow_bar (z v) : Blade.bar (glow t c M z v) = glow t c M z v := by
  rw [glow, Blade.bar_smul, amp_real, buoy_real]

lemma glow_deg (z v) : Blade.Deg t (glow t c M z v) :=
  (buoy_deg ..).smul _


variable {c} {z : ℂ}

lemma galley_smooth (h : c 0 = 0) (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (galley t c M) z :=
  ((ruche_analytic t h M hz).contDiffAt.restrict_scalars ℝ).smul
    (((mast_smooth t).restrict_scalars ℝ).comp_contDiffAt z (contDiffAt_id.prodMk contDiffAt_const))

lemma wick_smooth (h : c 0 = 0) (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (wick t c M) z := by
  rw [funext (wick_eq t c M)]
  exact contDiffAt_const.mul (galley_smooth t M h hz)


lemma glow_normal (h : c 0 = 0)
    {s : Set ℂ} (hs : IsCompact s) (hh : ∀ z ∈ s, 0 < z.im) :
    NormalSeries s (fun z => glaze D (glow t c M z)) :=
  (compass_buoy hh).normal_glaze hs (by positivity) (amp_sum t h M)

lemma shine_hasSum (h : c 0 = 0) (hz : 0 < z.im) :
    HasSum (glaze D (glow t c M z)) (shine t c M z) :=
  ((glow_normal t M h (s := {z}) isCompact_singleton (by simpa)).summable rfl).hasSum

lemma shine_flurry (h : c 0 = 0) (hz : 0 < z.im) :
    HasFlurry (glow t c M z) (shine t c M z) :=
  hasFlurry_glaze (shine_hasSum t M h hz)

lemma shine_bar (h : c 0 = 0) (hz : 0 < z.im) :
    Blade.bar (shine t c M z) = shine t c M z := by
  have hh := shine_flurry t M h hz
  exact (hh.linear Blade.bar.toLinearMap).unique (hh.congr_fun (glow_bar t c M z))

lemma shine_degree (h : c 0 = 0) (hz : 0 < z.im) :
    Blade.Deg t (shine t c M z) := by
  have hh := shine_flurry t M h hz
  exact (hh.linear ((Blade.part t).restrictScalars ℝ)).unique (hh.congr_fun (glow_deg t c M z))


/-! ## Derivative -/

lemma loom_smul (a : ℂ) (ha : conj a = a) (x : Hull t) :
    loom t (a • x) = a • loom t x := by
  ext1 u
  rw [_root_.smul_apply, loom_apply, loom_apply, Blade.bar_smul, ha]
  module

def socket (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] Hull t :=
  (loom t).comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (mast t (z,1))).restrictScalars ℝ)

lemma socket_apply (a : ℂ) :
    socket t z a = loom t (a • mast t (z,1)) := rfl

variable (c)

lemma glow_deriv (hz : 0 < z.im) (v) :
    HasFDerivAt (fun z => glow t c M z v)
      (socket t z (comet (t+2) (amp t c M) z v)) z := by
  rw [socket_apply, comet, div_eq_mul_inv, mul_smul, loom_smul _ _ (amp_real ..),
      ← chord_cast, ← fleet]
  exact (buoy_deriv t (rowCast ℝ v) hz).const_smul (amp t c M (tile D v))


lemma glaze_deriv (hz : 0 < z.im) (v) :
    HasFDerivAt (fun z => glaze D (glow t c M z) v)
      (socket t z (glaze D (comet (t+2) (amp t c M) z) v)) z := by
  unfold glaze
  rw [map_avg]
  unfold avg
  apply HasFDerivAt.const_smul
  exact .fun_sum fun i _ => glow_deriv _ _ _ hz _

lemma glow_deriv_normal (h : c 0 = 0)
    {s : Set ℂ} (hs : IsCompact s) (hh : ∀ z ∈ s, 0 < z.im) :
    NormalSeries s (fun z v => socket t z (glaze D (comet (t+2) (amp t c M) z) v)) := by
  have hc : Continuous (fun z => mast t (z,1)) := (mast_cont t).comp (by fun_prop)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine (comet_normal_glaze (m := t+2) (by omega) (amp_sum t h M) hs hh).dominate
    (‖loom t‖ * C) ?_
  intro z hz v
  rw [socket_apply, mul_assoc, mul_comm C]
  refine ((loom t).le_opNorm _).trans ?_
  rw [norm_smul]
  gcongr
  exact hC z hz


lemma NormalSeries.deriv {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℂ → ι → E} {g : ℂ → E} {f' : ℂ → ι → ℂ →L[ℝ] E} {g' : ℂ →L[ℝ] E}
    {s : Set ℂ} (h : NormalSeries s f') (hs : s ∈ 𝓝 z)
    (hf : ∀ z ∈ s, HasSum (f z) (g z))
    (hd : ∀ z ∈ s, ∀ i, HasFDerivAt (fun z => f z i) (f' z i) z)
    (hg : HasSum (f' z) g') :
    HasFDerivAt g g' z := by
  rw [← hg.tsum_eq]
  obtain ⟨a,ha,_,hb⟩ := h
  refine hasFDerivAt_of_tendstoUniformlyOn
    (f := fun (v : Finset ι) z => ∑ i ∈ v, f z i) isOpen_interior
    (tendstoUniformlyOn_tsum (f := fun i z => f' z i) ha
      (fun i z hz => hb z (interior_subset hz) i))
    ?_ (fun z hz => hf z (interior_subset hz)) (mem_interior_iff_mem_nhds.mpr hs)
  intro v z hz
  exact .fun_sum (fun i _ => hd z (interior_subset hz) i)


variable {c}

lemma shine_deriv (h : c 0 = 0) (hz : 0 < z.im) :
    HasFDerivAt (shine t c M) (loom t (galley t c M z)) z := by
  obtain ⟨s,hs,hn,hp⟩ := exists_compact_subset
    (isOpen_lt continuous_const Complex.continuous_im) hz
  refine (glow_deriv_normal t c M h hs (fun _ hx => hp hx)).deriv
    (mem_interior_iff_mem_nhds.mp hn) (fun _ hx => shine_hasSum t M h (hp hx))
    (fun _ hx => glaze_deriv t c M (hp hx)) ?_
  rw [galley, ← socket_apply, ruche_eq _ h M hz]
  exact (socket t z).hasSum (comet_summable_glaze (by omega) (amp_sum t h M) hz).hasSum

lemma shine_smooth (h : c 0 = 0) (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (shine t c M) z := by
  have op := isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im
  apply ContDiffOn.contDiffAt _ (op.mem_nhds hz)
  rw [contDiffOn_infty_iff_fderiv_of_isOpen op]
  refine ⟨fun _ hx => (shine_deriv t M h hx).differentiableAt.differentiableWithinAt, ?_⟩
  have e : Set.EqOn (fderiv ℝ (shine t c M)) (loom t ∘ galley t c M) {x | 0 < x.im} :=
    fun _ hx => (shine_deriv t M h hx).fderiv
  rw [contDiffOn_congr e]
  exact fun x hx =>
    ((loom t).contDiff.comp_contDiffAt x (galley_smooth t M h hx)).contDiffWithinAt

/-
Covariance of G for the modular action.
Only the vertical component of the chart-transition derivative
matters.
-/

def hoist (A : Mat ℤ) : Col →ₗ[ℂ] Col where
  toFun u := (A 0 0 * u.1 + A 0 1 * u.2, A 1 0 * u.1 + A 1 1 * u.2)
  map_add' _ _ := by apply Prod.ext <;> simp <;> ring
  map_smul' _ _ := by apply Prod.ext <;> simp <;> ring

lemma hoist_def (A) (u : Col) :
    hoist A u = (A 0 0 * u.1 + A 0 1 * u.2, A 1 0 * u.1 + A 1 1 * u.2) := rfl

lemma hoist_star (A) (u : Col) : hoist A (star u) = star (hoist A u) := by
  apply Prod.ext <;> simp [hoist_def]

lemma hoist_jib (A) (a b : Col) (r) :
    hoist A (jib a b r) = jib (hoist A a) (hoist A b) r := by simp [jib]

variable {t}

lemma hoist_rib (L : Plane t →ₗ[ℝ] Plane t) (A : Mat ℤ)
    (h : ∀ x, (L x).2 = act A x.2) (u : Col) (i : Fin t) :
    (rib u i).comp L = rib (hoist A u) i := by
  apply LinearMap.ext; intro x
  simp [h, act_fst, act_snd, hoist_def]
  ring


lemma hoist_mast (L : Plane t →ₗ[ℝ] Plane t) (A : Mat ℤ)
    (h : ∀ x, (L x).2 = act A x.2) (u : Col) :
    Blade.pull L (mast t u) = mast t (hoist A u) := by
  simp [mast, Blade.wedge_apply, map_list_prod, List.map_ofFn, Function.comp_def, hoist_rib _ A h]

lemma hoist_sail (L : Plane t →ₗ[ℝ] Plane t) (A : Mat ℤ)
    (h : ∀ x, (L x).2 = act A x.2) (a b : Col) :
    Blade.pull L (sail t a b) = sail t (hoist A a) (hoist A b) := by
  change ((Blade.pull L).toLinearMap.restrictScalars ℝ) (sail t a b) = _
  rw [sail_map, sail]
  exact intervalIntegral.integral_congr fun r _ => by
    rw [← hoist_jib]
    exact hoist_mast L A h _

private lemma hoist_axis_aux (γ : Mob) (hz : 0 < z.im) :
    hoist γ (z,1) = md γ z • (mz γ z, (1 : ℂ)) := by
  have h := md_ne (det_pos γ) hz
  apply Prod.ext
  · simp [hoist_def, mz]; field_simp
  · simp [hoist_def, md]

lemma hoist_axis (γ : Mob) (hz : 0 < z.im) :
    hoist ↑(γ⁻¹) (mz γ z, 1) = (md γ z)⁻¹ • (z, (1 : ℂ)) := by
  rw [hoist_axis_aux _ (mz_pos (det_pos γ) hz), mz_inv_mz γ hz]
  congr 1
  exact eq_inv_of_mul_eq_one_left (by rw [← md_mul _ (det_pos γ) hz, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp)

/-- Reindex rows, using right multiplication by γ inverse. -/
def toss (γ : Mob) : Row ℤ ≃+ Row ℤ where
  toFun v := v ᵥ* ↑(γ⁻¹)
  invFun v := v ᵥ* ↑γ
  left_inv _ := by dsimp only; rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp
  right_inv _ := by dsimp only; rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]; simp
  map_add' _ _ := add_vecMul ..

lemma toss_chord (γ : Mob) (v) (hz : 0 < z.im) :
    chord (rowCast ℝ (toss γ v)) (mz γ z) =
      chord (rowCast ℝ v) z / md γ z := by
  rw [chord_cast, chord_cast, eq_div_iff (md_ne (det_pos γ) hz),
      ← vz_vecMul _ (det_pos γ) hz]
  rw [show toss γ v ᵥ* ↑γ = v from (toss γ).left_inv v]

lemma hoist_bow (γ : Mob) (v) (hz : 0 < z.im) :
    hoist ↑(γ⁻¹) (bow (rowCast ℝ (toss γ v)) (mz γ z)) =
      bow (rowCast ℝ v) z := by
  rw [bow, map_smul, hoist_axis γ hz, toss_chord γ v hz, div_eq_mul_inv, mul_inv,
      inv_inv, smul_smul, mul_assoc, mul_inv_cancel₀ (md_ne (det_pos γ) hz), mul_one]
  rfl

lemma toss_wake (γ : Mob) (v) (hz : 0 < z.im) :
    wake (rowCast ℝ (toss γ v)) (mz γ z) (conj (mz γ z)) =
      wake (rowCast ℝ v) z (conj z) := by
  rw [wake, wake, chord_conj, chord_conj, toss_chord γ v hz,
    Complex.sub_conj, Complex.sub_conj, mz_im]
  simp only [γ.property, Int.cast_one, one_mul, Complex.ofReal_mul, Complex.ofReal_div,
             ← Complex.mul_conj, map_div₀]
  have h := md_ne (det_pos γ) hz
  have h' : conj (md γ z) ≠ 0 := by simpa
  field_simp

lemma hoist_buoy (L : Plane t →ₗ[ℝ] Plane t) (γ : Mob)
    (h : ∀ x, (L x).2 = act ↑(γ⁻¹) x.2) (v) (hz : 0 < z.im) :
    Blade.pull L (buoy t (rowCast ℝ (toss γ v)) (mz γ z)) =
      buoy t (rowCast ℝ v) z := by
  rw [buoy, map_smul, toss_wake γ v hz, hoist_sail L _ h,
      ← star_bow, hoist_star, hoist_bow γ v hz, star_bow]
  rfl


lemma hoist_glow (c : Tile D → ℚ) (M : Label D)
    (L : Plane t →ₗ[ℝ] Plane t) (γ : Mob)
    (h : ∀ x, (L x).2 = act ↑(γ⁻¹) x.2) (v) (hz : 0 < z.im) :
    Blade.pull L (glow t c (tag γ M) (mz γ z) (toss γ v)) =
      glow t c M z v := by
  have ht : tile D (toss γ v) = display (incl D (red D γ⁻¹)) (tile D v) :=
    tile_vecMul v γ⁻¹
  rw [glow, map_smul, hoist_buoy L γ h v hz, ht, tag, ← map_inv, ← map_inv, amp_cov]
  rfl

lemma hoist_shine (hc : c 0 = 0) (M : Label D)
    (L : Plane t →ₗ[ℝ] Plane t) (γ : Mob)
    (h : ∀ x, (L x).2 = act ↑(γ⁻¹) x.2) (hz : 0 < z.im) :
    Blade.pull L (shine t c (tag γ M) (mz γ z)) =
      shine t c M z := by
  have s := (shine_flurry t (tag γ M) hc (mz_pos (det_pos γ) hz)).comp (toss γ)
  have p := s.linear ((Blade.pull L).toLinearMap.restrictScalars ℝ)
  exact p.unique ((shine_flurry t M hc hz).congr_fun fun v => hoist_glow c M L γ h v hz)

/-! ## Hyperoctahedral signs -/

open Edge

variable (g : Signed t)

lemma page_rib (u : Col) (i : Fin t) :
    (rib u i).comp g.page.toLinearMap = ((g.sgn i : ℤ) : ℂ) • rib u (g.perm i) := by
  apply LinearMap.ext; intro
  simp; ring

lemma page_mast (u : Col) :
    Blade.pull g.page.toLinearMap (mast t u) =
      ((Signed.sign g : ℤ) : ℂ) • mast t u := by
  calc
    _ = Blade.wedge t (fun i => ((g.sgn i : ℤ) : ℂ) • (rib u ∘ g.perm) i) := by
      simp [mast, Blade.wedge_apply, map_list_prod, List.map_ofFn, Function.comp_def, page_rib]
    _ = (∏ i, ((g.sgn i : ℤ) : ℂ)) • Blade.wedge t (rib u ∘ g.perm) :=
      (Blade.wedge t).map_smul_univ (fun i => ((g.sgn i : ℤ) : ℂ)) _
    _ = _ := by
      rw [(Blade.wedge t).map_perm, Signed.sign_apply]
      change _ • ((g.perm.sign : ℤ) • mast t u) = _
      rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
      simp [mul_comm, Units.coe_prod]


lemma page_wick (c : Tile D → ℚ) (M : Label D) (z) :
    Blade.pull g.page.toLinearMap (wick t c M z) =
      ((Signed.sign g : ℤ) : ℂ) • wick t c M z := by
  have : (dz t).comp g.page.toLinearMap = dz t := rfl
  rw [wick, dzw, map_smul, map_mul, Blade.pull_of, this, page_mast,
      mul_smul_comm, smul_comm]

lemma page_sail (a b : Col) :
    Blade.pull g.page.toLinearMap (sail t a b) =
      ((Signed.sign g : ℤ) : ℂ) • sail t a b := by
  change ((Blade.pull _).toLinearMap.restrictScalars ℝ) (sail t a b) = _
  rw [sail_map, sail, ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun _ _ => page_mast g _

lemma page_glow (c : Tile D → ℚ) (M : Label D) (z v) :
    Blade.pull g.page.toLinearMap (glow t c M z v) =
      ((Signed.sign g : ℤ) : ℂ) • glow t c M z v := by
  rw [glow, buoy, map_smul, map_smul, page_sail]
  module

lemma page_shine (h : c 0 = 0) (M : Label D) (hz : 0 < z.im) :
    Blade.pull g.page.toLinearMap (shine t c M z) =
      ((Signed.sign g : ℤ) : ℂ) • shine t c M z := by
  have s := shine_flurry t M h hz
  have p := s.linear ((Blade.pull g.page.toLinearMap).toLinearMap.restrictScalars ℝ)
  exact p.unique ((s.smul _).congr_fun (page_glow g c M z))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
