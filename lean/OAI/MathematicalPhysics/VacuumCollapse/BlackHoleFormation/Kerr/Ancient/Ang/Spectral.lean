module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang.Angle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterFourier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Angular ladder reduction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.KArith

open SmoothBranching.ADS
open scoped ContDiff

/-!
## Spectral projections as linear maps

Thin wrappers around SB Fourier completeness, parity and commutation.
Degree n here counts S³ harmonic degree; below it will usually be 2ℓ.
-/

section

open MeasureTheory

private lemma proj_exists (n : ℕ) :
    ∃ l : Sky →ₗ[ℂ] Sky, ∀ f, Continuous f → l f = S3.project n f := by
  let C : Submodule ℂ Sky :=
    { carrier := {f | Continuous f}
      add_mem' := Continuous.add
      zero_mem' := continuous_zero
      smul_mem' := fun c f h => Continuous.const_smul h c }
  have ok (f : C) : Integrable f.val prob3 := S3.ci f.property
  let p : C →ₗ[ℂ] Sky :=
    { toFun := fun f => S3.project n f.val
      map_add' := fun f g => S3.project_add (ok f) (ok g) n
      map_smul' := fun c f =>
        S3.project_clm (ok f) (ContinuousLinearMap.lsmul ℝ ℂ c) n }
  obtain ⟨l, hl⟩ := p.exists_extend
  exact ⟨l, fun f hf => LinearMap.congr_fun hl ⟨f,hf⟩⟩

def proj (n : ℕ) : Sky →ₗ[ℂ] Sky := (proj_exists n).choose

variable {f g : Sky}

lemma proj_eq (hf : Continuous f) (n : ℕ) : proj n f = S3.project n f :=
  (proj_exists n).choose_spec _ hf

lemma proj_deg (hf : Continuous f) (n : ℕ) : S3.HasDegree n (proj n f) :=
  proj_eq hf n ▸ S3.project_deg (S3.ci hf) n

lemma proj_of_deg {n : ℕ} (hf : S3.HasDegree n f) (m : ℕ) :
    proj m f = if m = n then f else 0 :=
  (proj_eq hf.1 m).trans (hf.project_of_deg m)

lemma proj_star (hf : Continuous f) (n : ℕ) : proj n (star f) = star (proj n f) := by
  have c : Continuous (star f) := hf.star
  rw [proj_eq c, proj_eq hf]
  exact S3.project_clm (S3.ci hf) Complex.conjCLE.toContinuousLinearMap n

lemma proj_neg_arg (hf : Continuous f) (n : ℕ) :
    proj n (fun q => f (-q)) = fun q => proj n f (-q) := by
  have c : Continuous (fun q => f (-q)) := hf.comp (S3.cd_neg (k := 0)).continuous
  rw [proj_eq c, proj_eq hf]
  have neg : (fun q : S3 => (-1) * q) = (fun q => -q) := by
    funext q
    rw [S3.antipode_mul, one_mul]
  change S3.project n (f ∘ (fun q => -q)) =
    S3.project n f ∘ (fun q => -q)
  rw [← neg]
  exact S3.project_left n (-1) f

lemma proj_ext (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n, proj n f = proj n g) : f = g :=
  S3.project_ext hf hg fun n => (proj_eq hf n).symm.trans ((h n).trans (proj_eq hg n))

lemma proj_odd (hf : Continuous f) (he : ∀ q, f (-q) = f q)
    {n : ℕ} (hn : Odd n) : proj n f = 0 := by
  have h := proj_neg_arg hf n
  rw [funext he] at h
  funext q
  have e := (congrFun h q).trans ((proj_deg hf n).parity q)
  rw [hn.neg_one_pow, neg_one_smul] at e
  exact neg_eq_self.mp e.symm

lemma proj_ext_even (hf : Continuous f) (hg : Continuous g)
    (he : ∀ q, f (-q) = f q) (he' : ∀ q, g (-q) = g q)
    (h : ∀ ℓ, proj (2*ℓ) f = proj (2*ℓ) g) : f = g := by
  refine proj_ext hf hg fun n => ?_
  rcases Nat.even_or_odd n with ⟨ℓ, rfl⟩ | hn
  · rw [← two_mul, h]
  · rw [proj_odd hf he hn, proj_odd hg he' hn]

lemma proj_qgrad (hf : Cm S3 1 f) (n : ℕ) (i : Fin 3) :
    proj n (qgrad i f) = qgrad i (proj n f) := by
  rw [qgrad_eq _ hf, qgrad_eq _ (proj_deg hf.continuous n).cm,
    proj_eq hf.continuous, proj_eq (S3.continuous_Qderiv hf i)]
  exact (S3.Qderiv_project hf i n).symm

lemma proj_ez (hf : Cm S3 1 f) (n : ℕ) : proj n (ez f) = ez (proj n f) := by
  simp only [ez, LinearMap.smul_apply, map_smul, proj_qgrad hf]

lemma proj_eth (hf : Cm S3 1 f) (n : ℕ) : proj n (eth f) = eth (proj n f) := by
  simp only [eth, ex, ey, LinearMap.smul_apply, LinearMap.add_apply, map_add, map_smul,
    proj_qgrad hf]

lemma proj_bareth (hf : Cm S3 1 f) (n : ℕ) :
    proj n (bareth f) = bareth (proj n f) := by
  simp only [bareth, ex, ey, LinearMap.smul_apply, LinearMap.sub_apply, map_sub, map_smul,
    proj_qgrad hf]

end

/-!
## Spin ladder identities

Here only the angular variables. With the half-angle normalization,
ex, ey, ez have unit cyclic brackets; eth adjusts the weight of the
vertical ez action. On one even Casimir eigenspace we compute the
raising-lowering composition, and verify the weight range by a
growth contradiction.
-/

@[expose] section
open scoped SmoothBranching.KArith.Vector

open Complex (I)
open MeasureTheory

def Weight (s : ℤ) (f : Sky) : Prop := ez f = (-I * s) • f

lemma rt_sq : rt ^ 2 = 1/2 := by
  rw [rt, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Complex.ofReal_ofNat, one_div]

lemma star_rt : star rt = rt := by simp [rt]

variable {f : Sky}

lemma cm_star {k : ℕ∞ω} (hf : Cm S3 k f) : Cm S3 k (star f) :=
  hf.postcomp Complex.conjCLE.contDiff

lemma qgrad_star (hf : Cm S3 1 f) (i : Fin 3) :
    qgrad i (star f) = star (qgrad i f) := by
  rw [qgrad_eq i (cm_star hf), qgrad_eq i hf]
  exact S3.Qderiv_clm hf Complex.conjCLE.toContinuousLinearMap i

lemma ez_star (hf : Cm S3 1 f) : ez (star f) = star (ez f) := by
  rw [ez, LinearMap.smul_apply, LinearMap.smul_apply, star_smul, qgrad_star hf]
  simp

lemma eth_star (hf : Cm S3 1 f) : eth (star f) = star (bareth f) := by
  simp [eth, bareth, ex, ey, rt, qgrad_star hf]

lemma bareth_star (hf : Cm S3 1 f) : bareth (star f) = star (eth f) := by
  rw [← star_star (bareth (star f)), ← eth_star (cm_star hf), star_star]

private lemma qgrad2 (hf : Cm S3 2 f) (i j : Fin 3) :
    qgrad i (qgrad j f) = Qderiv i (Qderiv j f) := by
  rw [qgrad_eq j (hf.of_le (by norm_num))]
  exact qgrad_eq _ (hf.frD S3.isDFrame j (by norm_num))

private lemma qgrad_bracket (hf : Cm S3 2 f) :
    qgrad 0 (qgrad 1 f) - qgrad 1 (qgrad 0 f) = (-2:ℂ) • qgrad 2 f ∧
    qgrad 1 (qgrad 2 f) - qgrad 2 (qgrad 1 f) = (-2:ℂ) • qgrad 0 f ∧
    qgrad 2 (qgrad 0 f) - qgrad 0 (qgrad 2 f) = (-2:ℂ) • qgrad 1 f := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [qgrad2 hf, qgrad2 hf, qgrad_eq _ (hf.of_le (by norm_num))]
    funext q
    rw [Pi.sub_apply, Qderiv_bracket (hf q), Fin.sum_univ_three]
    simp [eps3, cross3, Complex.real_smul]

lemma brackets (hf : Cm S3 2 f) :
    ex (ey f) - ey (ex f) = ez f ∧
    ey (ez f) - ez (ey f) = ex f ∧
    ez (ex f) - ex (ez f) = ey f := by
  obtain ⟨a,b,c⟩ := qgrad_bracket hf
  simp only [ex, ey, ez, LinearMap.smul_apply, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · kmodule ℂ [a]
  · kmodule ℂ [c]
  · kmodule ℂ [b]

lemma casimir (hf : Cm S3 2 f) :
    ex (ex f) + ey (ey f) + ez (ez f) = (1/4:ℂ) • S3.lap f := by
  simp only [ex, ey, ez, LinearMap.smul_apply, map_smul, qgrad2 hf, S3.lap, Fin.sum_univ_three]
  kmodule ℂ

variable {s : ℤ}

lemma Weight.conj (h : Weight s f) (hf : Cm S3 1 f) : Weight (-s) (star f) := by
  rw [Weight, ez_star hf, h, star_smul]
  simp

private lemma Weight.xy (h : Weight s f) (hf : Cm S3 2 f) :
    ez (ex f) = (-I * s) • ex f + ey f ∧
    ez (ey f) = (-I * s) • ey f - ex f := by
  obtain ⟨_,a,b⟩ := brackets hf
  rw [h, map_smul] at a b
  constructor
  · kmodule ℂ [b]
  · kmodule ℂ [a]

lemma weight_eth (h : Weight s f) (hf : Cm S3 2 f) : Weight (s+1) (eth f) := by
  obtain ⟨a,b⟩ := h.xy hf
  simp only [Weight, eth, LinearMap.smul_apply, LinearMap.add_apply, map_add, map_smul,
    a, b, Int.cast_add, Int.cast_one]
  kmodule ℂ [Complex.I_sq * (rt • ey f)]

lemma weight_bareth (h : Weight s f) (hf : Cm S3 2 f) : Weight (s-1) (bareth f) := by
  obtain ⟨a,b⟩ := h.xy hf
  simp only [Weight, bareth, LinearMap.smul_apply, LinearMap.sub_apply, map_sub, map_smul,
    a, b, Int.cast_sub, Int.cast_one]
  kmodule ℂ [Complex.I_sq * (rt • ey f)]

lemma deg_cmul {n : ℕ} (h : S3.HasDegree n f) (a : ℂ) :
    S3.HasDegree n (a • f) :=
  h.clm (ContinuousLinearMap.lsmul ℝ ℂ a)

lemma deg_qgrad {n : ℕ} (h : S3.HasDegree n f) (i : Fin 3) :
    S3.HasDegree n (qgrad i f) := by
  rw [qgrad_eq i h.cm]
  exact h.Qderiv i

structure Mode (ℓ : ℕ) (s : ℤ) (f : Sky) : Prop where
  deg : S3.HasDegree (2*ℓ) f
  wt  : Weight s f

variable {ℓ : ℕ}

namespace Mode

lemma cm (h : Mode ℓ s f) {k : ℕ∞ω} : Cm S3 k f := h.deg.cm

lemma cmul (h : Mode ℓ s f) (a : ℂ) : Mode ℓ s (a • f) where
  deg := deg_cmul h.deg a
  wt := by rw [Weight, map_smul, h.wt, smul_comm]

lemma conj (h : Mode ℓ s f) : Mode ℓ (-s) (star f) :=
  ⟨h.deg.clm Complex.conjCLE.toContinuousLinearMap, h.wt.conj h.cm⟩

lemma up (h : Mode ℓ s f) : Mode ℓ (s+1) (eth f) where
  wt := weight_eth h.wt h.cm
  deg := deg_cmul ((deg_cmul (deg_qgrad h.deg 1) (-1/2)).add
    (deg_cmul (deg_cmul (deg_qgrad h.deg 0) (1/2)) I)) rt

lemma down (h : Mode ℓ s f) : Mode ℓ (s-1) (bareth f) where
  wt := weight_bareth h.wt h.cm
  deg := deg_cmul ((deg_cmul (deg_qgrad h.deg 1) (-1/2)).sub
    (deg_cmul (deg_cmul (deg_qgrad h.deg 0) (1/2)) I)) rt

lemma trace (h : Mode ℓ s f) :
    ex (ex f) + ey (ey f) =
      ((s:ℂ)^2 - ℓ * (ℓ+1:ℂ)) • f := by
  have e := casimir (f := f) h.cm
  have lift (a : ℝ) : a • f = (a:ℂ) • f := funext fun _ => Complex.real_smul
  rw [h.deg.lap, lift, h.wt, map_smul, h.wt] at e
  push_cast at e
  kmodule ℂ [e, Complex.I_sq * (((s:ℂ)^2) • f)]

end Mode

/-- Coefficient of the lowering-after-raising composition. -/
def step (ℓ : ℕ) (s : ℤ) : ℝ :=
  ((s:ℝ) * (s+1) - ℓ * (ℓ+1)) / 2

lemma step_ne (hl : -(ℓ:ℤ) ≤ s) (hu : s < ℓ) : step ℓ s ≠ 0 := by
  have a : 0 < (ℓ:ℝ) - s := sub_pos.mpr (by exact_mod_cast hu)
  have b : 0 < (ℓ:ℝ) + s + 1 := by exact_mod_cast (by omega : (0:ℤ) < ℓ + s + 1)
  refine ne_of_lt ?_
  rw [step]
  karith [a * b]

lemma Mode.lower_raise (h : Mode ℓ s f) :
    bareth (eth f) = (step ℓ s : ℂ) • f := by
  have e := (brackets h.cm).1
  rw [h.wt] at e
  have t := h.trace
  simp only [bareth, eth, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  rw [map_smul, map_smul]
  rw [smul_comm I rt, ← smul_sub, smul_smul, ← sq, rt_sq,
    map_add, map_smul, map_add, map_smul, step]
  push_cast
  kmodule ℂ [e * I, t, Complex.I_sq * ey (ey f), Complex.I_sq * ((s:ℂ) • f)]

lemma Mode.raise_lower (h : Mode ℓ s f) :
    eth (bareth f) = (step ℓ (-s) : ℂ) • f := by
  have h' := h.conj.lower_raise
  rw [eth_star h.cm, bareth_star h.down.cm] at h'
  apply star_injective
  rw [h', star_smul, Complex.star_def, Complex.conj_ofReal]

lemma Weight.proj_mode (h : Weight s f) (hf : Cm S3 1 f) (ℓ : ℕ) :
    Mode ℓ s (proj (2*ℓ) f) where
  deg := proj_deg hf.continuous _
  wt := by rw [Weight, ← proj_ez hf, h, map_smul]

private lemma growth_zero {a b x C : ℝ} (ha : 0 < a) (hb : a < b)
    (hg : ∀ k : ℕ, b ^ k * x ≤ a ^ (k + 3) * C) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (a^3*C/x) ((one_lt_div ha).mpr hb)
  rw [div_pow, div_lt_div_iff₀ hx (pow_pos ha _)] at hk
  have h := hg k
  rw [pow_add] at h
  karith [h,hk]

/-- Outside the weight range, vertical derivatives grow faster than the
Peter bound allows. -/
lemma Mode.vanish (h : Mode ℓ s f) (hs : ℓ < s.natAbs) : f = 0 := by
  let c := 2 * I * s
  have d : qgrad 2 f = c • f := by
    have w := h.wt
    rw [Weight, ez, LinearMap.smul_apply] at w
    dsimp only [c]
    kmodule ℂ [w]
  have it (k : ℕ) : Qderivs (List.replicate k 2) f = c ^ k • f := by
    induction k with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ k ih =>
      rw [List.replicate_succ, Qderivs_cons, ih, pow_succ,
        ← qgrad_eq _ (h.cmul (c ^ k)).cm, map_smul, d, smul_smul]
  have hb : ((2*ℓ : ℕ) : ℝ) + 1 < ‖c‖ := by
    have hs' : (↑(2*ℓ : ℕ) : ℤ) + 1 < 2 * |s| := by
      rcases le_total s 0 with h | h
      · rw [abs_of_nonpos h]; omega
      · rw [abs_of_nonneg h]; omega
    dsimp only [c]
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_intCast, mul_one]
    exact_mod_cast hs'
  funext q
  refine norm_le_zero_iff.mp (growth_zero (C := ∫ p, ‖f p‖ ∂prob3)
    (by positivity) hb (fun k => ?_))
  have hk := S3.bound_Qderivs_project_complex (S3.ci h.deg.1)
    (2*ℓ) (List.replicate k 2) q
  rwa [h.deg.2, it, Pi.smul_apply, norm_smul, norm_pow, List.length_replicate] at hk

end

/-!
## Trivializing spin slots on each mode

Lower to spin zero by normalized ladder operators (chosen so
raising has coefficient one on the nonnegative side). Negative
weights are by conjugation. Then raising and lowering reduce to
scalar coefficients, and no information is lost even on the low
modes.
-/

section

private def lowerPos (ℓ : ℕ) : ℕ → (Sky →ₗ[ℂ] Sky)
  | 0 => LinearMap.id
  | n+1 => (step ℓ n : ℂ)⁻¹ • ((lowerPos ℓ n).comp bareth)

private def sandwich (l : Sky →ₗ[ℂ] Sky) : Sky →ₗ[ℂ] Sky where
  toFun f := star (l (star f))
  map_add' f g := by rw [star_add, map_add, star_add]
  map_smul' c f := by rw [star_smul, map_smul, star_smul, star_star]; rfl

/-- Spin-removing potential map on mode ℓ and spin s. -/
def lower (ℓ : ℕ) (s : ℤ) : Sky →ₗ[ℂ] Sky :=
  if 0 ≤ s then lowerPos ℓ s.toNat else sandwich (lowerPos ℓ (-s).toNat)

lemma lower_zero (ℓ : ℕ) : lower ℓ 0 = LinearMap.id := by simp [lower, lowerPos]

variable {f : Sky} {s : ℤ} {ℓ : ℕ}

lemma lower_star (ℓ : ℕ) (s : ℤ) (f : Sky) :
    lower ℓ (-s) (star f) = star (lower ℓ s f) := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · rw [lower, lower, ite_eq_left (neg_nonneg.mpr h.le), ite_eq_right h.not_ge]
    exact (star_star _).symm
  · rw [neg_zero, lower_zero]; rfl
  · rw [lower, lower, ite_eq_right (neg_neg_of_pos h).not_ge, ite_eq_left h.le, neg_neg]
    change star (lowerPos ℓ s.toNat (star (star f))) = _
    rw [star_star]

lemma lower_succ (ℓ : ℕ) (hs : 0 ≤ s) (f : Sky) :
    lower ℓ (s+1) f = (step ℓ s : ℂ)⁻¹ • lower ℓ s (bareth f) := by
  rw [lower, lower, ite_eq_left (by omega), ite_eq_left hs,
    show (s+1).toNat = s.toNat+1 by omega, lowerPos, Int.toNat_of_nonneg hs]
  rfl

lemma Mode.lower_mode (h : Mode ℓ s f) : Mode ℓ 0 (lower ℓ s f) := by
  have pos (s : ℤ) (f : Sky) (hs : 0 ≤ s) (h : Mode ℓ s f) : Mode ℓ 0 (lower ℓ s f) := by
    induction s, hs using Int.leInduction generalizing f with
    | base => rw [lower_zero]; exact h
    | succ s hs ih =>
      have d := h.down
      rw [add_sub_cancel_right] at d
      rw [lower_succ ℓ hs]
      exact (ih _ d).cmul _
  rcases le_total 0 s with hs|hs
  · exact pos s f hs h
  · have a := pos _ _ (neg_nonneg.mpr hs) h.conj
    rw [lower_star] at a
    simpa only [neg_zero, star_star] using a.conj

lemma step_sym (ℓ : ℕ) (s : ℤ) : step ℓ (-(s+1)) = step ℓ s := by
  unfold step
  push_cast
  karith

private lemma step_ne' (hs : 0 ≤ s) (hu : s < ℓ) : (step ℓ s : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (step_ne (by omega) hu)

lemma Mode.lower_bareth_pos (hs : 0 ≤ s) (h : Mode ℓ (s+1) f) :
    lower ℓ s (bareth f) = (step ℓ s : ℂ) • lower ℓ (s+1) f := by
  by_cases hu : s < ℓ
  · rw [lower_succ ℓ hs, smul_smul, mul_inv_cancel₀ (step_ne' hs hu), one_smul]
  · rw [h.vanish (by omega)]
    simp

lemma Mode.zero_of_lower (h : Mode ℓ s f) (hz : lower ℓ s f = 0) : f = 0 := by
  have pos (s : ℤ) (f : Sky) (hs : 0 ≤ s) (h : Mode ℓ s f)
      (hz : lower ℓ s f = 0) : f = 0 := by
    induction s, hs using Int.leInduction generalizing f with
    | base => rw [lower_zero] at hz; exact hz
    | succ s hs ih =>
      by_cases hu : s < ℓ
      · have d := h.down
        rw [add_sub_cancel_right] at d
        have z := ih (bareth f) d (by rw [h.lower_bareth_pos hs, hz, smul_zero])
        have e := h.raise_lower
        rw [z, map_zero, step_sym] at e
        exact (smul_eq_zero.mp e.symm).resolve_left (step_ne' hs hu)
      · exact h.vanish (by omega)
  rcases le_total 0 s with hs|hs
  · exact pos s f hs h hz
  · apply star_injective
    rw [star_zero]
    exact pos _ _ (neg_nonneg.mpr hs) h.conj (by rw [lower_star, hz, star_zero])

lemma raiseCoeff_neg (hs : s < 0) : raiseCoeff ℓ s = step ℓ s := by
  rw [raiseCoeff, ite_eq_left hs, eig, step]
  split
  · subst s; push_cast; karith
  · split
    · subst s; push_cast; karith
    · karith

lemma raiseCoeff_pos (hs : 0 ≤ s) (hu : s < ℓ) : raiseCoeff ℓ s = 1 := by
  rw [raiseCoeff, ite_eq_right hs.not_gt, ite_eq_right (by omega)]

lemma Mode.lower_eth (h : Mode ℓ s f) :
    lower ℓ (s+1) (eth f) = (raiseCoeff ℓ s : ℂ) • lower ℓ s f := by
  rcases lt_or_ge s 0 with hs|hs
  · let t := -(s+1)
    have ht : t+1 = -s := by dsimp [t]; omega
    have h' : Mode ℓ (t+1) (star f) := ht.symm ▸ h.conj
    have e := h'.lower_bareth_pos (by dsimp [t]; omega)
    dsimp only [t] at e ht
    rw [bareth_star h.cm, ht, lower_star, lower_star, step_sym] at e
    rw [raiseCoeff_neg hs]
    apply star_injective
    rw [e, star_smul, Complex.star_def, Complex.conj_ofReal]
  · rcases lt_trichotomy s ℓ with hu|hu|hu
    · rw [raiseCoeff_pos hs hu, lower_succ ℓ hs, h.lower_raise, map_smul,
        smul_smul, inv_mul_cancel₀ (step_ne' hs hu), Complex.ofReal_one]
    · rw [raiseCoeff, ite_eq_right hs.not_gt, ite_eq_left (by omega), h.up.vanish (by omega)]
      simp
    · rw [h.vanish (by omega)]
      simp

lemma Mode.lower_bareth (h : Mode ℓ s f) :
    lower ℓ (s-1) (bareth f) = (raiseCoeff ℓ (-s) : ℂ) • lower ℓ s f := by
  have e := h.conj.lower_eth
  rw [eth_star h.cm, show -s+1 = -(s-1) by omega, lower_star, lower_star] at e
  apply star_injective
  rw [e, star_smul, Complex.star_def, Complex.conj_ofReal]

/-- Scalarized Fourier coefficient (itself a harmonic of weight zero). -/
@[expose]
def coeff (ℓ : ℕ) (s : ℤ) := (lower ℓ s).comp (proj (2*ℓ))

lemma coeff_star (hf : Continuous f) (ℓ : ℕ) (s : ℤ) :
    coeff ℓ (-s) (star f) = star (coeff ℓ s f) := by
  rw [coeff, LinearMap.comp_apply, proj_star hf, lower_star]
  rfl

namespace Weight

lemma coeff_mode (h : Weight s f) (hf : Cm S3 1 f) (ℓ : ℕ) :
    Mode ℓ 0 (coeff ℓ s f) :=
  (h.proj_mode hf ℓ).lower_mode

lemma coeff_vanish (h : Weight s f) (hf : Cm S3 1 f) (hs : ℓ < s.natAbs) :
    coeff ℓ s f = 0 := by
  rw [coeff, LinearMap.comp_apply, (h.proj_mode hf ℓ).vanish hs, map_zero]

lemma coeff_eth (h : Weight s f) (hf : Cm S3 1 f) (ℓ : ℕ) :
    coeff ℓ (s+1) (eth f) = (raiseCoeff ℓ s : ℂ) • coeff ℓ s f := by
  rw [coeff, LinearMap.comp_apply, proj_eth hf]
  exact (h.proj_mode hf ℓ).lower_eth

lemma coeff_bareth (h : Weight s f) (hf : Cm S3 1 f) (ℓ : ℕ) :
    coeff ℓ (s-1) (bareth f) = (raiseCoeff ℓ (-s) : ℂ) • coeff ℓ s f := by
  rw [coeff, LinearMap.comp_apply, proj_bareth hf]
  exact (h.proj_mode hf ℓ).lower_bareth

lemma zero_of_coeff (h : Weight s f) (hf : Cm S3 1 f)
    (he : ∀ q, f (-q) = f q) (hz : ∀ ℓ, coeff ℓ s f = 0) : f = 0 := by
  apply proj_ext_even hf.continuous continuous_zero he (fun _ => rfl)
  intro ℓ
  rw [map_zero]
  exact (h.proj_mode hf ℓ).zero_of_lower (hz ℓ)

end Weight

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Ang
