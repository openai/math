module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.KLT

/-!
# Damping

* Fourier formulas for the damped electric measurements and pole:
  `cone_tide`, `cone_spin`. Exact radial and angular plane-wave computation;
  integrate radius first to get rational rather than oscillatory kernels.
* Comparison of these with the operators. Their high-accuracy agreement
  on pulses reduces to a denominator estimate on the tested spectrum;
  the numerator's parallel-incidence zero and the logarithmic angular
  bound suffice.
* Combined with the packet approximations (`Waterline`, `PulseLaw`)
  this gives `Damping`.

ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side ZoomCalc.ZReel

section
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

/-! ## Latitude

The integrand is affine on each horizontal slice; integrate in height. -/

def axisN : V := Pi.single 2 1

def pane : Spectrum2 :=
  diagonal (fun i => if i = 2 then 1 else -1)

lemma pane_orth : paneᵀ * pane = 1 := by
  rw [pane, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  apply congrArg
  funext i
  split <;> simp

def mirrorN (u : KS2) : KS2 :=
  ⟨pane *ᵥ u.1, (dot_mulVec _ _ _ pane_orth).trans u.2⟩

lemma pane_add (v : V) : v + pane *ᵥ v = (2 * v 2) • axisN := by
  funext i
  rw [pane, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, axisN, Pi.single_apply]
  split
  · subst i
    rw [one_mul, mul_one, two_mul]
  rw [neg_one_mul, add_neg_cancel, mul_zero]

lemma axis_dot (v : V) : axisN ⬝ᵥ v = v 2 := by
  rw [axisN, single_dotProduct, one_mul]

section
variable [KAreaSym] [KAreaPolar] [KAreaRender]

lemma latitude (s : KS2) {H : V → KC} (hH : Lifts H) (F : K → KC)
    (hf : ∀ z n m, s.1 ⬝ᵥ n = z → s.1 ⬝ᵥ m = z →
      n + m = (2*z) • s.1 → H n + H m = 2*F z) :
    ∫ᶻ n, H n.1 ∂kProb2 = (2 : KC)⁻¹ * ∫ᶻ z in -1..1, F z := by
  obtain ⟨q, hq⟩ := rot_transitive axisN s.1 (by rw [axis_dot, axisN, Pi.single_eq_same]) s.2
  have d (v : V) : s.1 ⬝ᵥ (q.rotate *ᵥ v) = v 2 := by
    rw [← hq, dot_mulVec _ _ _ (rot_orth q), axis_dot]
  have h : Lifts (fun u : KS2 => H u.1) := by zmove [hH]; zside
  rw [kProb_integral h, kArea2_mass, ← kArea2_rotate q h]
  let J (u : KS2) := H (q.rotate *ᵥ u.1)
  change _ • integralZ kArea2 J = _
  have l : Lifts J := by unfold J mulVec; zmove [hH]; zside
  have e : 2 * integralZ kArea2 J =
      (2 * K.pi) • ((2 : KC) * ∫ᶻ z in -1..1, F z) := by
    have p := kArea_comp_matrix pane mirrorN l (fun _ => rfl)
    rw [two_mul, ← congrArg (integralZ kArea2 J + ·) p, ← integralZ_add,
      kArea2_longitude, ← integralZ_const_mul_c, ← integralZ_smul]
    · refine integralZ_congr' fun z hz => ?_
      rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)] at hz
      suffices ∀ θ, J (KS2.longitude θ z) + J (mirrorN (KS2.longitude θ z)) = 2*F z by
        simp only [this, integralZ_const, boxZ_mass_k, sub_zero]
      intro θ
      have hv := KS2.longitude_z θ (abs_le.mpr hz)
      unfold J mirrorN
      dsimp only
      refine hf _ _ _ ((d _).trans hv) ?_ ?_
      · rw [d, pane, mulVec_diagonal, ite_eq_left rfl, one_mul, hv]
      · rw [← mulVec_add, pane_add, mulVec_smul, hq, hv]
    · unfold J mirrorN mulVec
      dsimp only
      zmove [hH] <;> zside
  have π : (K.pi : KC) ≠ 0 := by exact_mod_cast K.pi_ne_zero
  rw [KC.smul_def] at e ⊢
  push_cast at e ⊢
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (by norm_num) π)]
  linear_combination e/2
end

def den (U : ℝ) (a : K) : KC := little U - KC.I * a

def detD (U : ℝ) (w : K) (k : V) : KC :=
  den U w ^ 2 + (k ⬝ᵥ k : K)

@[scoped zmove]
lemma move_den (U : ℝ) {X R : Type} [Reps X R] {S : Set X} :
    ∀ {a}, LiftsOn a S → LiftsOn (fun x => den U (a x)) S := by
  unfold den
  zmove

@[scoped zmove]
lemma move_detD (U : ℝ) {X R : Type} [Reps X R] {S : Set X} :
    ∀ {w k}, LiftsOn w S → LiftsOn k S → LiftsOn (fun x => detD U (w x) (k x)) S := by
  unfold detD
  zmove

lemma den_re (U : ℝ) (a : K) : (den U a).re = little U := by simp [den]
lemma den_ne (U : ℝ) (a : K) : den U a ≠ 0 := by
  intro h
  have g := den_re U a
  rw [h, KC.zero_re] at g
  exact (mon_pos _).ne g

lemma den_zero (U : ℝ) : den U 0 = little U := by simp [den]

lemma den_shift (U : ℝ) (w l z : K) :
    den U (w + l*z) = den U w - KC.I * l * z := by
  rw [den, KC.ofK_add, KC.ofK_mul, mul_add, ← sub_sub, mul_assoc]; rfl

lemma detD_factor (U : ℝ) (w : K) (k : V) :
    detD U w k = den U (w + krad k*1) * den U (w + krad k*(-1)) := by
  rw [detD, ← krad_sq, den_shift, den_shift]
  push_cast
  linear_combination (krad k : KC)^2 * KC.I_sq

lemma detD_ne (U : ℝ) (w : K) (k : V) : detD U w k ≠ 0 := by
  rw [detD_factor]
  exact mul_ne_zero (den_ne _ _) (den_ne _ _)

lemma dif_cast {f : K → K} {x u a : K} (h : HasDifZ f x u a) :
    HasDifZ (fun t => (f t : KC)) x u (a : KC) :=
  h.linear (Algebra.linearMap K KC)

lemma dif_z (x : K) : HasDifZ (fun z : K => (z : KC)) x 1 1 := by
  rw [← KC.ofK_one]
  exact dif_cast .id

lemma dif_den (U : ℝ) (w l x : K) :
    HasDifZ (fun z => (den U (w + l*z))⁻¹) x 1 (KC.I * l * ((den U (w + l*x))⁻¹)^2) := by
  have h : HasDifZ (fun z => den U (w + l*z)) x 1 (-(KC.I*l)) := by
    simp only [den_shift]
    simpa using (HasDifZ.const (den U w)).sub ((HasDifZ.const (KC.I*l)).mul (dif_z x))
  simpa only [neg_neg, div_eq_mul_inv, ← inv_pow] using h.inv (den_ne _ _)

lemma dif_frac (U : ℝ) (w l x : K) :
    HasDifZ (fun z : K => (z : KC) * (den U (w + l*z))⁻¹) x 1 (den U w * ((den U (w + l*x))⁻¹)^2) := by
  have e := (dif_z x).mul (dif_den U w l x)
  have h := den_shift U w l x
  have h' := den_ne U (w + l*x)
  have g : 1*(den U (w + l*x))⁻¹ + (x : KC) * (KC.I * l * ((den U (w + l*x))⁻¹)^2) =
      den U w * ((den U (w + l*x))⁻¹)^2 := by
    field_simp
    linear_combination h
  rwa [g] at e

section
variable [IntegrationTheory] (U : ℝ) (w : K) (k : V)

lemma lat_one :
    ∫ᶻ z in -1..1, ((den U (w + krad k*z))⁻¹)^2 = 2 * (detD U w k)⁻¹ := by
  apply mul_left_cancel₀ (den_ne U w)
  rw [← integralZ_const_mul_c, integralZ_eq_sub _ _ (fun z _ => dif_frac U w (krad k) z),
    detD_factor, KC.ofK_neg, KC.ofK_one]
  · field_simp [den_ne]
    simp only [den]
    push_cast
    ring
  all_goals zmove; exact fun _ _ => den_ne _ _

lemma lat_two :
    ∫ᶻ z in -1..1, ((z : K) : KC)*((den U (w + krad k*z))⁻¹ + den U w * ((den U (w + krad k*z))⁻¹)^2)
      = 2 * KC.I * krad k * (detD U w k)⁻¹ := by
  have d (z : K) :
      HasDifZ (fun z : K => (z : KC) * ((z : KC)*(den U (w + krad k*z))⁻¹)) z 1
        ((z : KC)*((den U (w + krad k*z))⁻¹ + den U w * ((den U (w + krad k*z))⁻¹)^2)) := by
    simpa only [one_mul, mul_add] using (dif_z z).mul (dif_frac U w (krad k) z)
  rw [integralZ_eq_sub _ _ (fun z _ => d z), detD_factor, KC.ofK_neg, KC.ofK_one]
  · field_simp [den_ne]
    simp only [den]
    push_cast
    ring
  all_goals zmove; exact fun _ _ => den_ne _ _

end

lemma along {k n : V} {z} (h : (KSph.toSph k).1 ⬝ᵥ n = z) : k ⬝ᵥ n = krad k * z := by
  rw [← h, ← smul_eq_mul, ← smul_dotProduct, KSph.krad_smul_toSph]

section
variable [IntegrationTheory] [KAreaSym] [KAreaPolar] [KAreaRender] (U : ℝ) (w : K) (k : V)

lemma avg_one :
    ∫ᶻ n, ((den U (w + k ⬝ᵥ n.1))⁻¹)^2 ∂kProb2 = (detD U w k)⁻¹ := by
  rw [latitude (KSph.toSph k) (H := fun n => ((den U (w + k ⬝ᵥ n))⁻¹)^2) _
    (fun z => ((den U (w + krad k*z))⁻¹)^2), lat_one, inv_mul_cancel_left₀ two_ne_zero]
  · intro _ _ _ hn hm _
    rw [along hn, along hm, two_mul]
  · zmove; exact fun _ _ => den_ne _ _

lemma avg_two (L : V →ₗ[K] KC) :
    ∫ᶻ n, ((den U (w + k ⬝ᵥ n.1))⁻¹ + den U w * ((den U (w + k ⬝ᵥ n.1))⁻¹)^2)
        * L n.1 ∂kProb2 =
      KC.I * (detD U w k)⁻¹ * L k := by
  rw [latitude (KSph.toSph k)
    (H := fun n => ((den U (w + k ⬝ᵥ n))⁻¹ + den U w * ((den U (w + k ⬝ᵥ n))⁻¹)^2) * L n) _
    (fun z => ((z : KC)*((den U (w + krad k*z))⁻¹ + den U w * ((den U (w + krad k*z))⁻¹)^2)) *
      L (KSph.toSph k).1), integralZ_mul_const_c, lat_two]
  · have h : L k = (krad k : KC) * L (KSph.toSph k).1 := by
      rw [← KC.smul_def, ← map_smul, KSph.krad_smul_toSph]
    rw [h]
    ring
  · intro _ _ _ hn hm h
    rw [along hn, along hm, ← mul_add, ← map_add, h, map_smul, KC.smul_def, KC.ofK_mul, KC.ofK_ofNat]
    ring
  · refine LiftsOn.mul ?_ (LiftsOn.id.linear L)
    zmove; exact fun _ _ => den_ne _ _

end

/-! ## Radial Laplace integrals -/

def fog (U : ℝ) (r : K) := K.exp (-little U * r)
def vapor (U : ℝ) (r a : K) := (fog U r : KC) * KC.phase (r*a)

lemma ok_fog (U : ℝ) {r : K} (h : 0 ≤ r) : ExpOK (-little U * r) :=
  .of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mon_pos _).le) h)

@[scoped zmove]
lemma move_fog (U : ℝ) {X R : Type} [Reps X R] {S : Set X} {r : X → K}
    (hr : LiftsOn r S) (h : ∀ x ∈ S, 0 ≤ r x) :
    LiftsOn (fun x => fog U (r x)) S :=
  .exp (.mul (.const _) hr) (fun x hx => ok_fog U (h x hx))

abbrev reachZ (U : ℝ) := boxZ 0 (Rmax U)

lemma reach_pos {U : ℝ} {r} (h : r ∈ (reachZ U).set) : 0 ≤ r := by
  rw [reachZ, boxZ_set_k, Set.uIcc_of_le (show (0 : K) ≤ Rmax U from (mon_pos _).le)] at h
  exact h.1

lemma vapor_zero (U : ℝ) (a : K) : vapor U 0 a = 1 := by simp [vapor, fog]

lemma vapor_top {U : ℝ} (hU : 0 < U) (a : K) : vapor U (Rmax U) a = 0 := by
  suffices h : fog U (Rmax U) = 0 by rw [vapor, h, KC.ofK_zero, zero_mul]
  rw [fog, neg_mul, little, Rmax]
  exact by_contra fun hn => by
    zprice [hU, exp_neg_support (mul_nonneg (mon_pos _).le (mon_pos _).le) hn]

@[scoped zmove]
lemma move_vapor (U : ℝ) {X R : Type} [Reps X R] {S : Set X} {r a : X → K}
    (hr : LiftsOn r S) (ha : LiftsOn a S) (h : ∀ x ∈ S, 0 ≤ r x) :
    LiftsOn (fun x => vapor U (r x) (a x)) S := by
  unfold vapor
  zmove [hr, ha]
  exact h

section
variable {U : ℝ} [ElemTheory]

lemma vapor_has (a : K) (r) (hr : r ∈ Set.uIoo 0 (Rmax U)) :
    HasDifZ (fun t => vapor U t a) r 1 (-den U a * vapor U r a) := by
  rw [Set.uIoo_of_le (show (0 : K) ≤ Rmax U from (mon_pos _).le)] at hr
  have h : HasDifZ (fun t => t) r 1 1 := .id
  have f : HasDifZ (fun t => fog U t) r 1 (fog U r * (-little U)) := by
    simpa only [zero_mul, mul_one, zero_add, fog] using
      ((HasDifZ.const (-little U)).mul h).exp (ok_fog U hr.1.le)
  unfold vapor den
  have d {f : K → KC} {x y} (h : HasDifZ f r 1 x) (e : x = y) : HasDifZ f r 1 y := e ▸ h
  refine d ((dif_cast f).mul (h.mul (.const a)).phase) ?_
  rw [one_mul, mul_zero, add_zero, KC.ofK_mul, KC.ofK_neg]
  ring

variable [IntegrationTheory] (hU : 0 < U)
include hU

lemma vapor_int (a : K) :
    ∫ᶻ r, vapor U r a ∂reachZ U = (den U a)⁻¹ := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (den_ne U a))
  rw [← integralZ_const_mul_c, reachZ, integralZ_eq_sub _ _ (vapor_has a), vapor_top hU, vapor_zero,
    neg_mul, mul_inv_cancel₀ (den_ne _ _), zero_sub]
  all_goals zmove; rw [← boxZ_set_k]; exact fun _ => reach_pos

lemma vapor_ray (a : K) :
    ∫ᶻ r, ((r : K) : KC) * vapor U r a ∂reachZ U = ((den U a)⁻¹)^2 := by
  have h : (∫ᶻ r, vapor U r a -
      den U a * ((r : KC) * vapor U r a) ∂reachZ U) = 0 := by
    rw [reachZ, integralZ_eq_sub (f := fun r => (r : KC) * vapor U r a), vapor_top hU,
      mul_zero, KC.ofK_zero, zero_mul, sub_zero]
    · zmove; rw [← boxZ_set_k]; exact fun _ => reach_pos
    · zmove; rw [← boxZ_set_k]; exact fun _ => reach_pos
    · intro r hr
      have d := (dif_z r).mul (vapor_has a r hr)
      rwa [one_mul, neg_mul, mul_neg, mul_left_comm, ← sub_eq_add_neg] at d
  rw [integralZ_sub, integralZ_const_mul_c, vapor_int hU, sub_eq_zero] at h
  apply mul_left_cancel₀ (den_ne U a)
  rw [← h, sq, mul_inv_cancel_left₀ (den_ne _ _)]

end

/-! ## Cone averages for plane sources -/

/-- Average of the two shifted wave inverses at the difference mode. -/
def whiten (U : ℝ) (z : Pairing) :=
  2⁻¹ * ((detD U z.ω z.k)⁻¹ + (detD U (-z.ω) z.k)⁻¹)

def chordT (T : K) (z : Pairing) := KC.phase ((z.e - z.f)*T)

open scoped Pairing
open Collar (put tail)

@[scoped zmove]
lemma lifts_whiten (U : ℝ) : Lifts (whiten U) := by
  unfold whiten
  zmove <;> try zside
  all_goals exact fun _ _ => detD_ne _ _ _

@[scoped zmove]
lemma move_chordT {X R : Type} [Reps X R] {S : Set X} :
    ∀ {T z}, LiftsOn T S → LiftsOn z S → LiftsOn (fun x => chordT (T x) (z x)) S := by
  unfold chordT
  zmove

def sea (U : ℝ) (z : Pairing) (n : KS2) (r : K) : KC :=
  (2 : KC)⁻¹ * ((r : KC) * vapor U r (z.ω + z.k ⬝ᵥ n.1) +
    (r : KC) * vapor U r (-z.ω + z.k ⬝ᵥ n.1))

def massS (U : ℝ) (r : K) := (1 + little U * r) * fog U r / K.pi

section
variable [IntegrationTheory] [KAreaSym] [KAreaPolar] [KAreaRender] [ElemTheory] {U : ℝ}

lemma sea_avg (hU : 0 < U) (z : Pairing) :
    ∫ᶻ n, (∫ᶻ r, sea U z n r ∂reachZ U) ∂kProb2 = whiten U z := by
  simp only [sea, integralZ_const_mul_c, integralZ_add, vapor_ray hU, avg_one, whiten]

lemma mass_avg (hU : 0 < U) (k : V) (L : V →ₗ[K] KC) :
    ∫ᶻ n, (∫ᶻ r, (massS U r : KC) *
      (KC.phase (r * (k ⬝ᵥ n.1)) * L n.1) ∂reachZ U) ∂kProb2 =
        (detD U 0 k)⁻¹ * (KC.I / K.pi * L k) := by
  have h (n r) :
      (massS U r : KC) * (KC.phase (r*(k ⬝ᵥ n)) * L n) =
        (K.pi : KC)⁻¹ * ((vapor U r (0 + k ⬝ᵥ n) +
          den U 0 * ((r : KC) * vapor U r (0 + k ⬝ᵥ n))) * L n) := by
    rw [massS, den_zero, zero_add, vapor]
    push_cast
    ring
  simp_rw [h]
  simp only [integralZ_const_mul_c]
  simp only [integralZ_mul_const_c, integralZ_add, integralZ_const_mul_c,
    vapor_int hU, vapor_ray hU, avg_two]
  ring
end

def lensDot (D : Spectrum) : Spectrum →ₗ[K] K where
  toFun := Spectrum.dot D
  map_add' A B := by
    simp only [Spectrum.dot, Ext.EE.pair, Prod.fst_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
      Prod.snd_add, Pi.add_apply]
    rw [add_add_add_comm]
  map_smul' c A := by
    simp only [Spectrum.dot, Ext.EE.pair, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul,
      Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, mul_add, mul_left_comm _ c, Finset.mul_sum]

lemma hum_at (z : Pairing) (T r : K) (n : V) :
    hum z.m (put T (r • n)) = KC.phase ((-z.ω)*T + r*(z.k ⬝ᵥ n)) := by
  rw [hum, Pairing.m, Collar.dot_put, dotProduct_smul, smul_eq_mul]

lemma sea_fact (z : Pairing) (U : ℝ) (T r : K) (n : KS2) (g : KC) :
    ((r * fog U r / 2 : K) : KC) *
      (hum z.m (put (T - r) (r • n.1)) * g + hum z.m (put (T + r) (r • n.1)) * g) =
      sea U z n r * (chordT T z * g) := by
  have h (x : K) : (-z.ω)*(T - r) + r*x = r*(z.ω + x) + (-z.ω)*T := by ring
  have h' (x : K) : (-z.ω)*(T + r) + r*x = r*(-z.ω + x) + (-z.ω)*T := by ring
  rw [hum_at, hum_at, h, h', KC.phase_add, KC.phase_add, sea, vapor, vapor, chordT,
    show -z.ω = z.e - z.f by rw [Pairing.ω, neg_sub]]
  push_cast
  ring

lemma mix_re (a : K) (u v : KC) :
    a * (u.re + v.re) = ((a : KC) * (u + v)).re := by simp

-- Carry common background through the analytic proofs.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
  [KAreaRender] [KAreaSym] [KAreaPolar] [SpinTheory]
set_option linter.unusedSectionVars false
variable {p U : ℝ} {x : Rad}

section
variable (hx : RadBand p x)
include hx

lemma cone_tide (hU : 0 < U) (T : K) (D : Spectrum) :
    Spectrum.dot D (flatTide U x T) =
      (bothWays fun z => whiten U z * (chordT T z * swell x (D, 0) z)).re := by
  change lensDot D _ = _
  simp only [flatTide, map_integralZ, map_smul, map_add, smul_eq_mul, ← integralZ_const_mul]
  simp only [lensDot, LinearMap.coe_mk, AddHom.coe_mk, read_tide hx, heard, bothWays,
    ← fog.eq_def, mix_re, ← integralZ_add, ← integralZ_const_mul_c, sea_fact, ← re_integralZ]
  apply congrArg
  zreel [0, 0, 0, -2*p, 0, -2*p] => [3, 4, 5, 6, 2]
  · unfold sea
    zmove [lifts_swell hx] <;> try zside
    all_goals exact fun _ g => reach_pos g.1
  · intro _ _ hn
    obtain ⟨a, b, _⟩ := swell_hit (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
    exact ⟨trivial, trivial, trivial, (tone_shell hx a).price, trivial, (tone_shell hx b).price⟩
  · refine integralZ_congr' fun _ _ => integralZ_congr' fun _ _ =>
      integralZ_congr' fun _ _ => integralZ_congr' fun _ _ => ?_
    simp only [integralZ_mul_const_c, ← reachZ.eq_def, sea_avg hU]

end

/-- Time slice by compact-window Fourier inversion. -/
lemma slice {C : K → KC} (hU : 0 < U) (hc : Width (0.0003*U) C)
    (s b : KS3) (e : K) :
    (∫ᶻ T in -Tmax U..Tmax U, ∫ᶻ f, chordT T (s, e, b, f) * C f) =
      ((2*K.pi : K) : KC) * C e := by
  have a : 0 < Tmax U := mon_pos _
  have ha := (neg_nonpos.mpr a.le).trans a.le
  rw [← volumeZ_eq_boxZ]
  · exact (hc.invert e).trans (KC.smul_def ..)
  · obtain ⟨p, hp⟩ := hc.compact
    unfold Lifts
    zreel [p]
    · zmove [hc.lift]; zside
    · exact fun _ _ _ _ hn => hp _ (right_ne_zero_of_mul hn)
  · exact fun _ => ha
  · intro t hn
    have ht : Price (-(0.0003*U)) t :=
      hc.test (e*t) (fun f => by change KC.phase ((e - f)*t)*_ = _; rw [sub_mul, mul_comm f]; rfl) hn
    rw [boxZ_set_k, Set.uIcc_of_le ha]
    suffices h : |t| ≤ Tmax U from abs_le.mp h
    by_contra! hv
    have hp := ht.abs.of_le a.le hv.le
    unfold Tmax at hp
    zprice [hp, hU]

structure Cost (U p : ℝ) : Prop where
  pos : 0 < p
  gap : 10^30*p ≤ U

lemma Cost.strict (h : Cost U p) : 0 < U := by zprice [h.pos, h.gap]

def salt (U : ℝ) (x : Rad) (v : V) (z : Pairing) (n : KS2) (r : K) :=
  (massS U r : KC) * (KC.phase (r * (z.k ⬝ᵥ n.1)) * gust v (duet x z) n.1)

lemma salt_hit {v : V} {z n r} (h : salt U x v z n r ≠ 0) :
    duet x z ≠ 0 :=
  gust_hit (right_ne_zero_of_mul (right_ne_zero_of_mul h))

lemma salt_avg (hU : 0 < U) (x : Rad) (v : V) (s b : KS3) (e : K) :
    ∫ᶻ n, (∫ᶻ r, salt U x v (s, e, b, e) n r ∂reachZ U) ∂kProb2 =
      whiten U (s, e, b, e) * swell x (0, v) (s, e, b, e) := by
  refine (mass_avg hU (deltaK e e s b) (gustL v (duet x (s, e, b, e)))).trans ?_
  rw [← gust_swell]
  have hw : Pairing.ω (s, e, b, e) = 0 := sub_self e
  rw [whiten, hw, neg_zero, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]
  rfl

section
variable (hx : RadBand p x)
include hx

lemma lift_salt (v : V) :
    LiftsOn (fun y : Pairing × KS2 × K => salt U x v y.1 y.2.1 y.2.2)
      {y | y.2.2 ∈ (reachZ U).set} := by
  unfold salt massS
  zmove [lifts_duet hx] <;> try zside
  exact fun _ h => reach_pos h

lemma tone_energy {f : K → K} (hf : Arc f)
    (hd : ∀ t ∈ delta, High (2*p) (f t - f 0)) (s : KS3) :
    Arc (fun t => tone x (f t) s) := by
  apply arc_supp
  intro i hi hn
  obtain ⟨a, ha, h⟩ := tone_shell hx hn
  exact Arc.smul (.mul (.const _) (rel_root hf (fun t ht => h.change (by
    have g := (hd t ht).sub (hd i hi)
    rw [sub_sub_sub_cancel_right] at g
    exact g.mono ha.2)))) ((sails_load hx).energy hf hd s)

lemma width_salt (c : Cost U p) (v : V) (s b : KS3) (e : K)
    (n : KS2) (r : K) (hr : r ∈ (reachZ U).set) :
    Width (0.0003*U) (fun f => salt U x v (s, e, b, f) n r) where
  lift := by zmove [lift_salt hx v (U := U)]; exact fun _ _ => hr
  compact := ⟨-2*p, fun _ hn => (paid_duet hx _ (salt_hit hn)).2⟩
  move := by
    intro f hf hd
    have h := tone_energy hx hf (fun t ht => (hd t ht).mono (by zprice [c.pos, c.gap])) b
    unfold salt duet Pairing.e Pairing.f Pairing.s Pairing.b
    dsimp only
    zmove [h, hf]
    intro t ht
    change Price 0 (r * (deltaK e (f t) s b ⬝ᵥ n.1) - r * (deltaK e (f 0) s b ⬝ᵥ n.1))
    rw [← mul_sub, ← sub_dotProduct, deltaK, deltaK, sub_sub_sub_cancel_right, ← sub_smul]
    rw [reachZ, boxZ_set_k, Set.uIcc_of_le (show (0 : K) ≤ Rmax U from (mon_pos _).le)] at hr
    have hp := (Price.mon _).of_le hr.1 hr.2
    zprice [hp, hd t ht, price_spot b, c.strict, show chord2 n.1 = 1 from n.2]

end

/-- Time-sliced integral. -/
def diagWays (g : Pairing → KC) :=
  ∫ᶻ s, (∫ᶻ e, ∫ᶻ b, ((2*K.pi : K) : KC) * g (s, e, b, e) ∂kProb3) ∂kProb3

def dotL (v : V) : V →ₗ[K] K where
  toFun := dotProduct v
  map_add' := dotProduct_add v
  map_smul' _ _ := dotProduct_smul ..

lemma cone_spin (hx : RadBand p x) (c : Cost U p) (v : V) :
    v ⬝ᵥ flatSpin U x =
      (diagWays fun z => whiten U z * swell x (0, v) z).re := by
  change dotL v _ = _
  simp only [flatSpin, map_integralZ, map_smul, smul_eq_mul, ← integralZ_const_mul,
    ← fog.eq_def, ← massS.eq_def]
  have h (r : K) (n : KS2) (T : K) :
      massS U r * dotL v (cross3 n.1 (tail (flatSource x (put T (r • n.1)) 0))) =
      (bothWays fun z => chordT T z * salt U x v z n r).re := by
    change _ * (v ⬝ᵥ _) = _
    have g (a : K) (b : KC) : a*b.re = ((a : KC)*b).re := by simp
    rw [read_spin hx, heard, g]
    simp only [bothWays, ← integralZ_const_mul_c]
    apply congrArg
    refine integralZ_congr' fun _ _ => integralZ_congr' fun _ _ =>
      integralZ_congr' fun _ _ => integralZ_congr' fun _ _ => ?_
    rw [hum_at, KC.phase_add, Pairing.ω, neg_sub, mul_assoc, mul_left_comm]
    rfl
  simp only [h, ← re_integralZ, bothWays, diagWays]
  apply congrArg
  zreel [0, 0, 0, 0, -2*p, 0, -2*p] => [4, 5, 6, 2, 1, 3]
  · zmove [lift_salt hx v (U := U)]
    exact fun _ h => h.1
  · intro _ _ hn
    have hz := paid_duet hx _ (salt_hit (right_ne_zero_of_mul hn))
    exact ⟨trivial, trivial, trivial, trivial, hz.1, trivial, hz.2⟩
  · refine integralZ_congr' fun s _ => integralZ_congr' fun e _ => integralZ_congr' fun b _ => ?_
    rw [← salt_avg c.strict]
    simp only [← integralZ_const_mul_c]
    exact integralZ_congr' fun n _ => integralZ_congr' fun r hr =>
      slice c.strict (width_salt hx c v s b e n r hr) s b e

end

/-! ## Putting the formulas on the same footing

* Tide: in the pair-mode representation (`bothWays`), integrate
  the numerator times phase in T. We have
  - flat reading (`flat_accum`) with multiplier `whiten`;
  - operator pairing (`reg_tide`) with `gray`.
* Spin: constant test; in the time-sliced representation (`diagWays`)
  just use the time-independent numerator and
  - flat reading (`cone_spin`) with multiplier `whiten`;
  - operator pairing (`reg_static`) with `gray`.
-/

open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

open Filter
open scoped Pairing

/-- In our operator in place of `whiten`. -/
def gray (h : K) (z : Pairing) : KC :=
  ((ratio z.e z.f * (sash h (gap z.s z.b) / (z.e * z.f)) : K) : KC)

def mark (x : Rad) (h : K) (D : Bell) (z : Pairing) :=
  gray h z * swell x D z

lemma mark_eq (x : Rad) (h : K) (D : Bell) (z : Pairing) :
    mark x h D z =
      (4*K.pi) • (4*K.pi) • kip (load x z.e z.s)
        (note (sash h) 0 z.e z.f z.s z.b D (load x z.f z.b)) := by
  rw [note, mul_zero, KC.phase_zero, one_smul, raw, kip_real_right, kip_real_right]
  rw [mark, gray, swell, tone, tone, mulVec_smul, kip_real_left, kip_real_right,
    ← KC.smul_def]
  simp only [smul_smul]
  refine congrArg (fun c : K => c • _) ?_
  rw [gate, chip, chip, weight, weight]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

-- Carry common background through the analytic proofs.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
  [KAreaRender] [KAreaSym] [KAreaPolar] [SpinTheory] [PolarTheory] [KGeom]
set_option linter.unusedSectionVars false
variable {p U : ℝ} {x : Rad}

lemma mark_phase (x : Rad) (h : K) (D : Bell) (s b : KS3) (e f T : K) :
    (4*K.pi) • (4*K.pi) • kip (load x e s)
        (note (sash h) T e f s b D (load x f b)) =
      chordT T (s, e, b, f) * mark x h D (s, e, b, f) := by
  rw [note_phase, kip_smul_right, ← mul_sub, mul_comm T, mark_eq]
  rw [mul_smul_comm, mul_smul_comm]
  rfl

@[local zmove]
lemma arc_khel :
    ∀ {v w : K → Hel}, Arc v → Arc w → Arc (fun t => kip (v t) (w t)) := by
  simp only [kip_hel]
  zmove

section
variable (hx : RadBand p x)
include hx

lemma lifts_mark (h : K) : Lifts (fun p : Bell × Pairing => mark x h p.1 p.2) := by
  simp only [mark_eq]
  have hy := sails_load hx
  zmove [hy.lift, at_note (coat_sash h) hy]; zside

lemma reg_pair {χ : Tune} (h : K) (hl : Lifts χ) :
    kip2 x (regOp h χ x) =
      ∫ᶻ s, (∫ᶻ e, ∫ᶻ T, ∫ᶻ b,
        (∫ᶻ f, chordT T (s, e, b, f) * mark x h (χ T) (s, e, b, f)) ∂kProb3) ∂kProb3 := by
  unfold regOp
  rw [kip2_load hx (launch_band (coat_sash h) hx hl), load_launch hx]
  simp only [voyage, stroke, kip_real_right, kip_integralZ_right, ← integralZ_smul, mark_phase]

lemma paid_swell {z : Pairing} {D : Bell} (h : swell x D z ≠ 0) :
    z.Paid (-2*p) :=
  let g := swell_hit h
  ⟨(tone_shell hx g.1).price, (tone_shell hx g.2.1).price⟩

lemma mark_width (h : K) (D : Bell) (e : K) (s b : KS3) :
    Width (2*p) (fun f => mark x h D (s, e, b, f)) where
  lift := by zmove [lifts_mark hx h]; zside
  compact := ⟨_, fun _ hn => (paid_swell hx (right_ne_zero_of_mul hn)).2⟩
  move := by
    intro g ag hg
    simp only [mark_eq, Pairing.e, Pairing.s, Pairing.f, Pairing.b]
    refine Arc.smul (.const _) (.smul (.const _) (arc_khel (.const _) ?_))
    have hy := sails_load hx
    apply arc_supp
    intro i hi hn
    obtain ⟨a, ha, hf⟩ := hy.cut (note_hit hn).in_ne
    simp only [note, mul_zero, KC.phase_zero, one_smul]
    exact Arc.smul (.const (sash h (gap s b)))
      (arc_raw (.const _) ag (.const _) (.const _) (.const _) (hy.energy ag hg b)
        (fun _ _ => (note_hit hn).back hf)
        (firm_walk ag hi hf (fun t ht => (hg t ht).price.mono ha.2)))

lemma reg_static (h : K) (D : Bell) :
    kip2 x (regOp h (fun _ => D) x) =
      diagWays fun z => gray h z * swell x D z := by
  rw [reg_pair hx h (.const D), diagWays]
  refine integralZ_congr' fun s _ => integralZ_congr' fun e _ => ?_
  zreel [-(2*p), 0] => [2]
  · zreel [-2*p]
    · zmove [lifts_mark hx h]; zside
    · exact fun _ _ _ _ hn =>
        (paid_swell hx (right_ne_zero_of_mul (right_ne_zero_of_mul hn))).2
  · intro y _ hn
    have hw := mark_width hx h D e s y.2
    exact ⟨hw.test (e*y.1) (fun f => by change KC.phase ((e - f)*y.1)*_ = _; rw [sub_mul, mul_comm f]; rfl)
      hn, trivial⟩
  · exact integralZ_congr' fun b _ => ((mark_width hx h D e s b).invert e).trans (KC.smul_def ..)

end

def pingT (x : Rad) (χ : Signal) (T : K) (z : Pairing) :=
  chordT T z * swell x (χ T, 0) z

def echoT (x : Rad) (χ : Signal) (z : Pairing) :=
  ∫ᶻ T, pingT x χ T z

section
variable {χ : Signal} {r : ℝ} (ht : Tide.Test r χ)
    (hx : RadBand p x)
include ht

lemma cut_swell {T : K} {z} (hn : swell x (χ T, 0) z ≠ 0) : Price 0 T :=
  ht.cut (fun h => (swell_hit hn).2.2 (by rw [h]; rfl))

lemma width_echo {z} (hn : echoT x χ z ≠ 0) :
    Price (-r) z.ω := by
  have w : Width r (fun T => swell x (χ T, 0) z) := by
    refine ⟨?_, ⟨_, fun _ => cut_swell ht⟩, ?_⟩
    · unfold swell
      zmove [ht.reg.liftsOn]
    · intro g ag hg
      have a : Arc (fun t => χ (g t)) := ht.reg.hol _ trivial ag hg
      unfold swell
      zmove [a]
  exact w.test 0 (fun t => by rw [pingT, chordT, zero_sub, ← neg_mul, Pairing.ω, neg_sub]; rfl) hn

include hx

lemma paid_splash {z} {T} (hn : swell x (χ T, 0) z ≠ 0) :
    z.Paid (-2*p) ∧ Price 0 T :=
  ⟨paid_swell hx hn, cut_swell ht hn⟩

lemma lifts_pingT :
    Lifts (fun v : K × Pairing => pingT x χ v.1 v.2) := by
  unfold pingT
  zmove [lifts_swell hx, ht.reg.liftsOn] <;> zside

lemma lifts_echo : Lifts (echoT x χ) := by
  unfold echoT Lifts
  zreel [0]
  · zmove [lifts_pingT ht hx]; zside
  · exact fun _ _ _ _ hn => cut_swell ht (right_ne_zero_of_mul hn)

omit ht hx in
lemma gray_echo (h : K) (z : Pairing) :
    gray h z * echoT x χ z =
      ∫ᶻ T, chordT T z * mark x h (χ T, 0) z := by
  simp only [echoT, pingT, ← integralZ_const_mul_c, mul_left_comm (gray h z), mark]

lemma lifts_gray_echo (h : K) :
    Lifts (fun z => gray h z * echoT x χ z) := by
  simp only [gray_echo]
  unfold Lifts
  zreel [0]
  · zmove [lifts_mark hx h, ht.reg.liftsOn] <;> zside
  · exact fun _ _ _ _ hn => cut_swell ht (right_ne_zero_of_mul (right_ne_zero_of_mul hn))

lemma reg_tide (h : K) :
    kip2 x (regOp h (tideOnly χ) x) =
      bothWays fun z => gray h z * echoT x χ z := by
  rw [reg_pair (χ := tideOnly χ) hx h (ht.reg.liftsOn.pair (.const (0 : V)))]
  unfold bothWays tideOnly
  simp only [gray_echo]
  zreel [0, -2*p, 0, 0, -2*p] => [1, 2, 4, 5]
  · zmove [lifts_mark hx h, ht.reg.liftsOn] <;> zside
  · intro _ _ hn
    obtain ⟨⟨a, b⟩, c⟩ := paid_splash ht hx (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
    exact ⟨trivial, a, c, trivial, b⟩
  · rfl

lemma flat_accum (hU : 0 < U) :
    (∫ᶻ T, Spectrum.dot (χ T) (flatTide U x T)) =
      (bothWays fun z => whiten U z * echoT x χ z).re := by
  simp only [cone_tide hx hU, bothWays, ← re_integralZ, echoT, pingT, ← integralZ_const_mul_c]
  apply congrArg
  zreel [0, 0, -2*p, 0, -2*p] => [2, 3, 4, 5]
  · zmove [lifts_swell hx, ht.reg.liftsOn] <;> zside
  · intro _ _ hn
    obtain ⟨⟨a, b⟩, c⟩ := paid_splash ht hx (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
    exact ⟨c, trivial, a, trivial, b⟩
  · rfl

lemma lifts_flat_tide_test (hU : 0 < U) :
    Lifts (fun T => Spectrum.dot (χ T) (flatTide U x T)) := by
  simp only [cone_tide hx hU, bothWays]
  apply LiftsOn.re
  zreel [0, -2*p, 0, -2*p]
  · zmove [lifts_swell hx, ht.reg.liftsOn] <;> zside
  · intro _ _ _ _ hn
    obtain ⟨a, b⟩ := paid_swell hx (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
    exact ⟨trivial, a, trivial, b⟩

end

/-! ## Denominator estimate -/

def gainD (U : ℝ) := 0.00001*U

section
variable {z : Pairing}

lemma det_expansion (w : K) (hw : w^2 = z.ω^2) :
    detD U w z.k =
      ((z.e*z.f*gap z.s z.b : K) : KC) +
      little U * (little U - 2*KC.I*w) := by
  rw [Pairing.k, detD, deltaK_sq, ← Pairing.ω, ← hw, den]
  push_cast
  linear_combination (w : KC)^2 * KC.I_sq

lemma price_D (he : Shell p z.e) (hf : Shell p z.f) (w : K) (hw : w^2 = z.ω^2) :
    Price (-4*p) ((gap z.s z.b : KC) * (detD U w z.k)⁻¹) := by
  have h : (detD U w z.k).re = z.e*z.f*gap z.s z.b + little U * little U := by
    rw [det_expansion w hw]
    simp
  have hh : z.e*z.f*gap z.s z.b ≤ (detD U w z.k).re := by
    rw [h]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have h₀ := mul_nonneg (mul_nonneg he.pos.le hf.pos.le) (gap_nn z.s z.b)
  zprice +sign [hh, h₀, he.low, hf.low, detD_ne U w z.k]

variable (c : Cost U p)
variable (he : Shell p z.e) (hf : Shell p z.f)
include he hf

lemma price_white : Price (-4*p) ((gap z.s z.b : KC) * whiten U z) := by
  rw [whiten, mul_left_comm, mul_add]
  have h₁ := price_D (U := U) he hf _ rfl
  have h₂ := price_D (U := U) he hf _ (neg_sq _)
  zprice [h₁.add h₂]

lemma price_gray (h : K) : Price (-4*p) ((gap z.s z.b : KC) * gray h z) := by
  rw [gray, ← KC.ofK_mul, mul_left_comm, ← mul_div_assoc, mul_comm (gap z.s z.b)]
  zprice [price_ratio z.e z.f, price_weight_sash h (gap_nn z.s z.b), he.low, hf.low]

include c
lemma distal (hfurther : ¬Price (gainD U) (jump z.s z.b))
    (w : K) (hw : w^2 = z.ω^2) :
    Price (gainD U) ((z.e*z.f : K)⁻¹ - ((gap z.s z.b : KC) * (detD U w z.k)⁻¹)) := by
  have hi : Price (-(2*gainD U) - 4*p) (detD U w z.k)⁻¹ := by
    have hg := price_D (U := U) he hf w hw
    unfold gap at hg
    zprice [hg, hfurther]
  have hn : ((z.e*z.f : K) : KC) ≠ 0 := by exact_mod_cast mul_ne_zero he.pos.ne' hf.pos.ne'
  have hw' : Price (-2*p) w := by
    unfold Pairing.ω at hw
    zprice [hw, he.price, hf.price]
  rw [KC.ofK_inv, show (((z.e*z.f : K) : KC))⁻¹ - ((gap z.s z.b : KC) * (detD U w z.k)⁻¹) =
      (little U * (little U - 2*KC.I*w)) * (detD U w z.k)⁻¹ * ((z.e*z.f : K) : KC)⁻¹ by
    field_simp [detD_ne]
    rw [det_expansion w hw, KC.ofK_mul]
    ring]
  unfold gainD at *
  unfold little
  zprice [c.pos, c.gap, hi, hw', he.low, hf.low]

lemma distal_gray {a : ℝ} (ha : gainD U ≤ a) (hr : ratio z.e z.f = 1)
    (hfurther : ¬Price (gainD U) (jump z.s z.b)) :
    Price (gainD U) ((gap z.s z.b : KC) * (gray (mon a) z - whiten U z)) := by
  have hg : ¬Price (a + a) (gap z.s z.b) := by
    intro h
    unfold gap at h
    zprice [h, hfurther, ha]
  have hr' : (gap z.s z.b : KC) * gray (mon a) z = (((z.e*z.f)⁻¹ : K) : KC) := by
    have hn : gap z.s z.b ≠ 0 := fun e => hg (by rw [e]; exact .zero)
    rw [gray, ← KC.ofK_mul, hr, one_mul, sash_exact (.mon _) (gap_nn _ _) hg,
      ← mul_div_assoc, mul_inv_cancel₀ hn, one_div]
  rw [mul_sub, hr', whiten, mul_left_comm, mul_add]
  let x : KC := ((z.e*z.f)⁻¹ : K)
  suffices ∀ (y u : KC), Price (gainD U) (x - y) → Price (gainD U) (x - u) →
      Price (gainD U) (x - 2⁻¹*(y + u)) from
    this _ _ (distal c he hf hfurther _ rfl) (distal c he hf hfurther _ (neg_sq _))
  intro y u hy hu
  rw [show x - 2⁻¹*(y + u) = 2⁻¹*((x - y) + (x - u)) by ring]
  zprice [hy.add hu]

end

/-- Common currency for wave and static comparison. The density is
either a time-tested amplitude or a static amplitude at equal energies. -/
structure Sample (p : ℝ) (z : Pairing) (value : KC) : Prop where
  ready : value ≠ 0 → Shell p z.e ∧ Shell p z.f ∧ ratio z.e z.f = 1
  fee : ∀ s, 0 ≤ s → Price s (jump z.s z.b) → Price (s - 40*p) value

lemma sample_price (c : Cost U p) {z : Pairing} {value : KC}
    (h : Sample p z value) {a : ℝ} (ha : gainD U ≤ a) :
    Price (gainD U - 44*p)
      (gap z.s z.b • (gray (mon a) z * value - whiten U z * value)) := by
  rw [← sub_mul, KC.smul_def, ← mul_assoc]
  by_cases hz : value = 0
  · rw [hz, mul_zero]; exact .zero
  obtain ⟨he, hf, hr⟩ := h.ready hz
  by_cases hd : Price (gainD U) (jump z.s z.b)
  · rw [mul_sub]
    exact (((price_gray he hf _).sub (price_white (U := U) he hf)).mul
      (h.fee _ (by unfold gainD; zprice [c.strict]) hd)).mono (by zprice [])
  exact ((distal_gray c he hf ha hr hd).mul
    (h.fee 0 le_rfl (price_jump _ _))).mono (by zprice [c.pos])

lemma polar_three {q a : ℝ} {g : KS3 → K → KS3 → KC}
    (l : Lifts (fun z : KS3 × K × KS3 => g z.1 z.2.1 z.2.2))
    (hs : ∀ s e b, g s e b ≠ 0 → Price a e)
    (hp : ∀ s e b, Price (q - a) (gap s b • g s e b)) :
    Price q (∫ᶻ s, (∫ᶻ e, ∫ᶻ b, g s e b ∂kProb3) ∂kProb3) := by
  zreel [0, a]
  · zmove [l]; zside
  · intro _ _ hn
    obtain ⟨_, _, h⟩ := hit hn
    exact ⟨trivial, hs _ _ _ h⟩
  · rw [kProb_mass]; exact ⟨.one, trivial⟩
  · intro _ _
    rw [cardK, Nat.cast_one, one_mul, zero_add]
    exact angle_price _ (by zmove [l]; zside) (hp _ _)

lemma price_bothWays {q a : ℝ} {g : Pairing → KC} (l : Lifts g)
    (hs : ∀ z, g z ≠ 0 → z.Paid a)
    (hp : ∀ z, Price (q - a - a) (gap z.s z.b • g z)) :
    Price q (bothWays g) := by
  unfold bothWays
  refine polar_three (a := a) ?_ ?_ ?_
  · unfold Lifts
    zreel [a]
    · zmove [l]; zside
    · exact fun _ _ _ _ h => (hs _ h).2
  · intro _ _ _ h
    obtain ⟨_, _, h⟩ := hit h
    exact (hs _ h).1
  · intro s e b
    rw [← integralZ_smul]
    refine fee a (by zmove [l]; zside) ?_ (fun f => hp (s, e, b, f))
    exact fun _ h => (hs _ (smul_ne_zero_iff.mp h).2).2

lemma price_diagWays {q a : ℝ} {g : Pairing → KC} (l : Lifts g)
    (hs : ∀ z, g z ≠ 0 → z.Paid a)
    (hp : ∀ z, z.e = z.f → Price (q - a) (gap z.s z.b • g z)) :
    Price q (diagWays g) := by
  unfold diagWays
  refine polar_three (a := a) (by zmove [l]; zside)
    (fun _ _ _ h => (hs _ (right_ne_zero_of_mul h)).1) ?_
  intro s e b
  rw [← mul_smul_comm, ← zero_add (q - a)]
  exact Price.mul (by zprice []) (hp (s, e, b, e) rfl)

/-! ## Comparing on a pulse -/

section
variable {u : K} (hx : PulseGood U p u x)
include hx

lemma pulse_cost : Cost U p := ⟨hx.pos, hx.gap⟩

lemma price_tone {e : K} (he : Shell p e) (s : KS3) :
    Price (-3*p) (tone x e s) := by
  have h : Price (-p) (weight e) := by
    unfold weight root
    zprice [he.price]
  exact (h.smul (price_load hx.rad hx.price e s)).mono (by zprice [])

lemma fee_swell {D : Bell} (hD : Price (-p) D) (z : Pairing) {s : ℝ}
    (hs : 0 ≤ s) (hj : Price s (jump z.s z.b)) :
    Price (s - 40*p) (swell x D z) := by
  by_cases h : swell x D z = 0
  · rw [h]; exact .zero
  obtain ⟨hn, hm, _⟩ := swell_hit h
  have he := tone_shell hx.rad hn
  have hf := tone_shell hx.rad hm
  have g := price_face (p := 2*p) (by zprice [hx.pos])
    (he.price.mono (by zprice [])) (hf.price.mono (by zprice []))
    (by zprice [hx.pos, hs]) hj hD
  exact ((price_tone hx he _).kip (price_mat g (price_tone hx hf _))).mono (by zprice [hx.pos])

lemma sample_swell {D : Bell} (hD : Price (-p) D) (z : Pairing) (h : z.e = z.f) :
    Sample p z (swell x D z) where
  fee _ := fee_swell hx hD _
  ready hn := by
    have he := tone_shell hx.rad (swell_hit hn).1
    rw [← h]
    refine ⟨he, he, ?_⟩
    obtain ⟨_, _, he⟩ := he
    exact ratio_one he (by rw [sub_self]; exact .zero)

lemma sample_echo {χ : Signal} {r : ℝ} (ht : Tide.Test r χ) (hχ : Price (-p) χ)
    (high : ∀ y, x y ≠ 0 → High r (erg y)⁻¹) (z : Pairing) :
    Sample p z (echoT x χ z) where
  ready hn := by
    obtain ⟨_, _, h⟩ := hit hn
    obtain ⟨e, f, _⟩ := swell_hit (right_ne_zero_of_mul h)
    have he := tone_shell hx.rad e
    refine ⟨he, tone_shell hx.rad f, ?_⟩
    obtain ⟨_, _, he⟩ := he
    have g := high _ (load_hit (tone_hit e)).2
    rw [erg_here he.1] at g
    have w := width_echo ht hn
    unfold Pairing.ω at w
    exact ratio_one he (by zprice [g, he, w])
  fee s hs hj := by
    refine fee 0 (by zmove [lifts_pingT ht hx.rad]; zside)
      (fun _ h => cut_swell ht (right_ne_zero_of_mul h)) ?_
    rw [sub_zero, ← zero_add (s - 40*p)]
    exact fun T => (Price.phase _).mul (fee_swell hx ⟨hχ T, .zero⟩ _ hs hj)

lemma pass {χ : Tune} (hl : Lifts χ) (target : K)
    (h : ∀ a, gainD U ≤ a → Price (eGain*U)
      ((kip2 x (regOp (mon a) χ x)).re - target)) :
    Price (eGain*U) ((kip2 x (wash χ x)).re - target) := by
  obtain ⟨a, ha, hb⟩ := ((eventually_ge_atTop (gainD U)).and
    (wash_pair hx.pos.le hx.rad hx.rad hl (eGain*U))).exists
  have g := hb.re
  rw [KC.sub_re] at g
  exact (g.sub_symm).sub_trans (h a ha)

lemma spin_flat {v : V} (hv : Price 0 v) :
    Price (eGain*U) ((kip2 x (wash (poleOnly v) x)).re - v ⬝ᵥ flatSpin U x) := by
  refine pass hx (LiftsOn.const (0, v)) _ ?_
  intro a ha
  have c := pulse_cost hx
  rw [cone_spin hx.rad c, reg_static hx.rad, ← KC.sub_re]
  simp only [diagWays, ← integralZ_sub, ← mul_sub]
  refine Price.re (price_diagWays (a := -2*p)
    (g := fun z => gray (mon a) z * swell x (0, v) z - whiten U z * swell x (0, v) z) ?_ ?_ ?_)
  · refine LiftsOn.sub (show Lifts (mark x _ _) from ?_) ?_
    · zmove [lifts_mark hx.rad (mon a)]; zside
    · zmove [lifts_swell hx.rad]; zside
  · intro z hn
    rw [← sub_mul] at hn
    exact paid_swell hx.rad (right_ne_zero_of_mul hn)
  · intro z h
    have hd : Price (-p) ((0, v) : Bell) := ⟨.zero, hv.mono (by zprice [hx.pos])⟩
    exact (sample_price c (sample_swell hx hd z h) ha).mono (by
      unfold gainD eGain; zprice [hx.pos, hx.gap])

lemma tide_flat {χ : Signal} {r : ℝ} (ht : Tide.Test r χ) (hχ : Price (-p) χ)
    (high : ∀ y, x y ≠ 0 → High r (erg y)⁻¹) :
    Price (eGain*U) ((kip2 x (wash (tideOnly χ) x)).re -
      ∫ᶻ T, Spectrum.dot (χ T) (flatTide U x T)) := by
  refine pass (χ := tideOnly χ) hx (ht.reg.liftsOn.pair (.const (0 : V))) _ ?_
  intro a ha
  have c := pulse_cost hx
  rw [reg_tide ht hx.rad, flat_accum ht hx.rad c.strict, ← KC.sub_re]
  simp only [bothWays, ← integralZ_sub]
  refine Price.re (price_bothWays (a := -2*p)
    (g := fun z => gray (mon a) z * echoT x χ z - whiten U z * echoT x χ z)
    ((lifts_gray_echo ht hx.rad _).sub ((lifts_whiten _).mul (lifts_echo ht hx.rad))) ?_ ?_)
  · intro z hn
    rw [← sub_mul] at hn
    obtain ⟨he, hf, _⟩ := (sample_echo hx ht hχ high z).ready (right_ne_zero_of_mul hn)
    exact ⟨he.price, hf.price⟩
  · intro z
    exact (sample_price c (sample_echo hx ht hχ high z) ha).mono (by
      unfold gainD eGain; zprice [hx.pos, hx.gap])
end

lemma water (w : Waterline) (q : K) {u} (hx : PulseGood U p u x)
    {r : ℝ} {χ : Signal} (ht : Tide.Test r χ)
    (high : ∀ y, x y ≠ 0 → High r (erg y)⁻¹) (hχ : Price (-p) χ) :
    Price (eGain*U/2) ((kip2 x (wash (tideOnly χ) x)).re -
      ∫ᶻ T, Spectrum.dot (χ T) (shrinkSpectrum u (w.tide q u x (q + u*T)))) := by
  refine ((tide_flat hx ht hχ high).mono (by unfold eGain; zprice [(pulse_cost hx).strict])).sub_trans
    (Price.sub_symm ?_)
  rw [← integralZ_sub]
  have l : Lifts (fun T => w.tide q u x (q + u*T)) :=
    w.lifts (x := fun _ => x) (fun _ _ => ⟨_, le_rfl, hx⟩)
      (.const _) (.const _) (hx.rad.band.lifts.comp (.snd .id) (fun _ _ => trivial))
      (.add (.const _) (.mul (.const _) .id))
  have z (v : Spectrum) : Spectrum.dot 0 v = 0 := by simp [Spectrum.dot, Ext.EE.pair]
  refine fee 0 ?_ ?_ ?_
  · refine LiftsOn.sub ?_ (lifts_flat_tide_test ht hx.rad (pulse_cost hx).strict)
    unfold Spectrum.dot Ext.EE.pair shrinkSpectrum
    zmove [ht.reg.liftsOn, l]
  · exact fun _ hn => ht.cut (fun h => hn (by rw [h, z, z, sub_self]))
  · intro T
    by_cases h : χ T = 0
    · rw [h, z, z, sub_self]; exact .zero
    have hw := w.near hx q ((ht.cut h).mono (by zprice [hx.pos]))
    change Price _ (lensDot _ _ - lensDot _ _)
    rw [← map_sub]
    exact (aux (hχ T) hw).mono (by unfold eGain; zprice [hx.pos, hx.gap])
where
  aux {A B : Spectrum} {s t : ℝ} (ha : Price s A) (hb : Price t B) :
      Price (s + t) (lensDot A B) :=
    .add (.sum fun i _ => .sum fun j _ => (ha.1 i j).mul (hb.1 i j))
      (.sum fun i _ => .sum fun j _ => .sum fun k _ => .sum fun l _ =>
        (ha.2 i j k l).mul (hb.2 i j k l))

attribute [local instance] actualTide

omit [Zoom] [KAreaRender] [KAreaSym] [KAreaPolar] [KGeom] in
theorem damping_provider [KBridgeTheory] [KmanTheory] [PulseLaw] : @Damping actualTide where
  damp_tide w q hx _ ht := water w q hx ht
  damp_spin hx hv := by
    refine (spin_flat hx hv).sub_trans (Price.sub_symm ?_)
    rw [← dotProduct_sub]
    zprice [hv, PulseLaw.pp_flat hx]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Mult.damping_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
