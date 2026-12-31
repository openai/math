module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Translation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Auxiliary Littlewood–Paley multipliers

All the specific multipliers used in the proofs can be taken to be
rescalings of fixed smooth profiles. In addition to the standard LP
multipliers we need primitive and derivative symbols, and a cutoff
which can separate a band from the exterior of a slightly larger band.

From the profile estimates (`KernelAPI`), we obtain the L² and
commutator estimates and resolution of the identity. Also the exact
identities and `bandKit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith Ultra.Grow

open MeasureTheory Set Micro Cyl Gauge Ultra Zoom
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open scoped ComplexConjugate

abbrev MSym := Λ 4 → ℂ
abbrev Profile := V 4 → ℂ

structure FinSym (s : MSym) : Prop where
  finite : (Function.support s).Finite
  real (j : Λ 4) : s (-j) = conj (s j)

/-- Self-adjoint. -/
def SA (s : MSym) := ∀ j, conj (s j) = s j

def Supported (C k : ℝ) (s : MSym) :=
  Function.support s ⊆ freqSet C k

def sample (k : ℝ) (p : Profile) (j : Λ 4) :=
  p (k⁻¹ • freq j)

structure Profile.Good (p : Profile) : Prop where
  real (x : V 4) : p (-x) = conj (p x)
  cd : ContDiff ℝ ∞ p
  radialBound : ∃ R : ℝ, ∀ x : V 4, p x ≠ 0 → eucl x ≤ R

namespace Profile.Good

variable {p : Profile}

lemma compact (h : p.Good) : HasCompactSupport p := by
  obtain ⟨R, g⟩ := h.radialBound
  exact .of_support_subset_isCompact (isCompact_closedBall 0 R) (fun x hx =>
    Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le
      ((norm_le_eucl _).trans (g x hx))))

lemma finite (h : p.Good) {k : ℝ} (hk : 0 < k) :
    FinSym (sample k p) := by
  constructor
  · obtain ⟨R, g⟩ := h.radialBound
    apply (freqBall 4 (k*R)).finite_toSet.subset
    intro j hj
    have b := g (k⁻¹ • freq j) hj
    rw [eucl_smul, abs_of_pos (inv_pos.mpr hk), inv_mul_le_iff₀ hk] at b
    exact mem_freqBall.mpr ((norm_le_eucl _).trans b)
  · intro j
    rw [sample, freq_neg, smul_neg, h.real]
    rfl

lemma ofReal {f : V 4 → ℝ} (h : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x)
    (R : ℝ) (hr : ∀ x, f x ≠ 0 → eucl x ≤ R) :
    Profile.Good (fun x => (f x : ℂ)) :=
  ⟨fun x => by rw [he, Complex.conj_ofReal], Complex.ofRealCLM.contDiff.comp h,
    R, fun x hx => hr x (Complex.ofReal_ne_zero.mp hx)⟩

lemma times (h : p.Good) {q : Profile} (hc : ContDiff ℝ ∞ q)
    (hr : ∀ x, q (-x) = conj (q x)) :
    Profile.Good (fun x => q x * p x) :=
  let ⟨R, g⟩ := h.radialBound
  ⟨fun x => by rw [hr, h.real, map_mul], hc.mul h.cd,
    R, fun x hx => g x (right_ne_zero_of_mul hx)⟩

end Profile.Good

structure Scaled (k : Hy ℝ) (s : Hy MSym) : Prop where
  one : Ev (1 ≤ k)
  profile : ∃ p : Profile, p.Good ∧ Ev (s = sample k p)

structure AnnOp (C : ℝ) (k : Hy ℝ) (s : Hy MSym) : Prop extends Scaled k s where
  width : 1 ≤ C
  support : Ev (Supported C k s)
  sa : Ev (SA s)

lemma Scaled.fin {k : Hy ℝ} {s : Hy MSym} (h : Scaled k s) : Ev (FinSym s) := by
  obtain ⟨p, g, e⟩ := h.profile
  filter_upwards [h.one, e] with _ hk he
  rw [he]
  exact g.finite (by positivity)

lemma Scaled.bound {k : Hy ℝ} {s : Hy MSym} (h : Scaled k s) :
    ∃ C : ℝ, Ev (∀ j, ‖s j‖ ≤ C) := by
  obtain ⟨p, g, e⟩ := h.profile
  obtain ⟨C, b⟩ := g.compact.exists_bound_of_continuous g.cd.continuous
  exact ⟨C, e.mono fun he j => by rw [he]; exact b _⟩

/-! Standard LP operators. -/

def lowSym (k : ℝ) (j : Λ 4) : ℂ := lpLowSym k (freq j)
def dyadSym (k : ℝ) (j : Λ 4) : ℂ := lpBandSym k (freq j)
def psiSym (k : ℝ) (j : Λ 4) : ℂ := lpBandRoot k (freq j)

lemma low_sa (k : ℝ) : SA (lowSym k) := fun _ => Complex.conj_ofReal _
lemma dyad_sa (k : ℝ) : SA (dyadSym k) := fun _ => Complex.conj_ofReal _
lemma psi_sa (k : ℝ) : SA (psiSym k) := fun _ => Complex.conj_ofReal _

lemma psi_sq_sym (k : ℝ) (j : Λ 4) :
    psiSym k j ^ 2 = dyadSym k j := by rw [psiSym, dyadSym, lpBandSym, Complex.ofReal_pow]

lemma finite_freqSet (C k : ℝ) : (freqSet C k).Finite :=
  (freqBall 4 (C*k)).finite_toSet.subset (fun _ h =>
    mem_freqBall.mpr ((norm_le_brk _).trans h.2))

section

variable {k : ℝ}

lemma low_fin (hk : 0 < k) : FinSym (lowSym k) := by
  refine ⟨(freqBall 4 (2*k)).finite_toSet.subset ?_, fun j => ?_⟩
  · intro j h
    have l := lpLowSym_support hk (Complex.ofReal_ne_zero.mp h)
    exact mem_freqBall.mpr ((norm_le_eucl _).trans l.le)
  · rw [low_sa, lowSym, freq_neg, lpLowSym_neg]; rfl

lemma dyad_support (hk : 1 ≤ k) : Supported 3 k (dyadSym k) := by
  intro j h
  obtain ⟨l,r⟩ := lpBandSym_brk hk (Complex.ofReal_ne_zero.mp h)
  exact ⟨by rarith [l, hk], r⟩

lemma psi_support (hk : 1 ≤ k) : Supported 3 k (psiSym k) := by
  intro j h
  apply dyad_support hk
  rw [Function.mem_support, ← psi_sq_sym]
  exact pow_ne_zero _ h

lemma dyad_fin (hk : 1 ≤ k) : FinSym (dyadSym k) :=
  ⟨(finite_freqSet ..).subset (dyad_support hk), fun j => by
    rw [dyad_sa, dyadSym, freq_neg, lpBandSym_neg]; rfl⟩

lemma psi_fin (hk : 1 ≤ k) : FinSym (psiSym k) :=
  ⟨(finite_freqSet ..).subset (psi_support hk), fun j => by
    rw [psi_sa, psiSym, freq_neg, lpBandRoot_neg]; rfl⟩

end

section

variable {k : Hy ℝ}

lemma low_scaled (hk : Ev (1 ≤ k)) : Scaled k (lowSym k) :=
  ⟨hk, _, .ofReal (contDiff_lpLowSym 1) (lpLowSym_neg _) (2*1)
    (fun _ h => (lpLowSym_support zero_lt_one h).le),
    .of_forall (funext fun j => congrArg _ (lpLowSym_dilate k (freq j)))⟩

lemma psi_ann (hk : Ev (1 ≤ k)) : AnnOp 3 k (psiSym k) := by
  refine ⟨⟨hk, ?_⟩, by norm_num, hk.mono psi_support, .of_forall (psi_sa _)⟩
  have b (x : V 4) (h : lpLowRoot 1 x ≠ 0) : eucl x ≤ 2*1 :=
    (lpLowSym_support zero_lt_one (by rw [lpLowSym]; exact pow_ne_zero _ h)).le
  by_cases h : Ev (k = 1)
  · refine ⟨_, .ofReal (contDiff_lpLowRoot 1) (lpLowRoot_neg _) _ b, ?_⟩
    filter_upwards [h] with _ e
    funext j; rw [psiSym, lpBandRoot, ite_eq_left e]; rfl
  · refine ⟨_, .ofReal contDiff_lpMother lpMother_neg _ (fun x hx =>
      b x (left_ne_zero_of_mul hx)), ?_⟩
    filter_upwards [ev_not.mpr h] with _ e
    funext j; rw [psiSym, lpBandRoot, ite_eq_right e]; rfl

lemma dyad_ann (hk : Ev (1 ≤ k)) : AnnOp 3 k (dyadSym k) := by
  obtain ⟨p, g, e⟩ := (psi_ann hk).profile
  refine ⟨⟨hk, _, g.times g.cd g.real, ?_⟩,
    by norm_num, hk.mono dyad_support, .of_forall (dyad_sa _)⟩
  filter_upwards [e] with _ he
  funext j; rw [← psi_sq_sym, he, pow_two]; rfl

end

/-! Window separating a band from the exterior of a larger band. -/

namespace Window

def plate (C : ℝ) (hole : Bool) (x : V 4) : ℝ :=
  Real.smoothTransition (2 - eucl x ^ 2 / C^2) *
    if hole then Real.smoothTransition (4 * C^2 * eucl x ^ 2 - 1) else 1

lemma cd_sq : ContDiff ℝ ∞ (fun x : V 4 => eucl x ^ 2) := by
  simp only [eucl_sq]
  exact .sum fun i _ => (contDiff_apply ℝ ℝ i).pow _

lemma plate_even (C : ℝ) (h : Bool) (x : V 4) :
    plate C h (-x) = plate C h x := by simp only [plate, eucl_neg]

lemma cd (C : ℝ) (h : Bool) : ContDiff ℝ ∞ (plate C h) := by
  have t : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine (t.comp (contDiff_const.sub (cd_sq.div_const _))).mul ?_
  cases h
  · exact contDiff_const
  · exact t.comp ((contDiff_const.mul cd_sq).sub contDiff_const)

variable {C : ℝ}

lemma outer (hC : 1 ≤ C) {h : Bool} {x : V 4} (p : plate C h x ≠ 0) :
    eucl x ^ 2 ≤ 2 * C^2 := by
  by_contra! g
  have l := (lt_div_iff₀ (by positivity : 0 < C^2)).mpr g
  apply p
  rw [plate, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr l.le), zero_mul]

lemma inner {x : V 4} (p : plate C true x ≠ 0) :
    1 ≤ 4 * C^2 * eucl x ^ 2 := by
  by_contra! g
  apply p
  rw [plate, ite_eq_left rfl, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr g.le), mul_zero]

lemma good (hC : 1 ≤ C) (h : Bool) :
    Profile.Good (fun x => (plate C h x : ℂ)) := by
  refine .ofReal (cd C h) (plate_even C h) (2*C) ?_
  intro x p
  apply le_of_sq_le_sq _ (by positivity)
  rarith [outer hC p, sq_nonneg C]

variable {k : ℝ} {j : Λ 4}

lemma sq_rescale (hk : 1 ≤ k) (j : Λ 4) :
    brk (freq j) ^ 2 = 1 + eucl (k⁻¹ • freq j) ^ 2 * k ^ 2 := by
  have kp : 0 < k := by positivity
  rw [brk_sq_eucl, eucl_smul, abs_of_pos (inv_pos.mpr kp), ← mul_pow, mul_right_comm,
      inv_mul_cancel₀ kp.ne', one_mul]

lemma plate_one (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hj : j ∈ freqSet C k) (h : Bool) (hh : h = true → C < k) :
    plate C h (k⁻¹ • freq j) = 1 := by
  have cp : 0 < C := by positivity
  have kp : 0 < k := by positivity
  have e := sq_rescale hk j
  have up : eucl (k⁻¹ • freq j) ^ 2 / C^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos kp)
    rarith [pow_le_pow_left₀ (brk_nonneg _) hj.2 2, e]
  rw [plate, Real.smoothTransition.one_of_one_le (by rarith [up]), one_mul]
  split
  next he =>
    apply Real.smoothTransition.one_of_one_le
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos kp)
    have lo := (div_le_iff₀ cp).mp hj.1
    have ne : j ≠ 0 := by
      rintro rfl
      rw [freq_zero, brk_zero, one_mul] at lo
      exact (hh he).not_ge lo
    have b : 2 ≤ brk (freq j) :=
      le_trans (by rarith [Real.two_le_pi]) ((two_pi_le_norm_freq ne).trans (norm_le_brk _))
    have high : brk (freq j) ^ 2 ≤ 2 * eucl (k⁻¹ • freq j) ^ 2 * k^2 := by
      rarith [e, pow_le_pow_left₀ (by norm_num) b 2]
    rarith [pow_le_pow_left₀ kp.le lo 2, high * sq_nonneg C]
  next => rfl

lemma plate_support (hC : 1 ≤ C) (hk : 1 ≤ k) {h : Bool}
    (p : plate C h (k⁻¹ • freq j) ≠ 0) (hh : C < k → h = true) :
    j ∈ freqSet (2*C) k := by
  have e := sq_rescale hk j
  constructor
  · rw [div_le_iff₀ (by positivity)]
    rcases lt_or_ge C k with l | l
    · rw [hh l] at p
      apply le_of_sq_le_sq _ (mul_nonneg (brk_nonneg _) (by positivity))
      rarith [inner p * sq_nonneg k, e * (C^2), sq_nonneg C]
    · rarith [l, hC, one_le_brk (freq j) * zero_le_one.trans hC]
  · apply le_of_sq_le_sq _ (by positivity)
    have ge : 1 ≤ C*k := one_le_mul_of_one_le_of_one_le hC hk
    rarith [e, outer hC p * sq_nonneg k, one_le_pow₀ ge (n:=2)]

end Window

def win (C k : ℝ) (j : Λ 4) : ℂ :=
  Window.plate C (decide (C < k)) (k⁻¹ • freq j)

lemma win_one {C k : ℝ} (hC : 1 ≤ C) (hk : 1 ≤ k)
    {j} (hj : j ∈ freqSet C k) : win C k j = 1 := by
  rw [win, Window.plate_one hC hk hj _ of_decide_eq_true, Complex.ofReal_one]

lemma pin {A : Type*} [Finite A] (x : Hy A) : ∃ a : A, Ev (x = a) :=
  std_zero_iff.mp (Std.of_mem_finite (.const _) (.of_forall (finite_univ))
    (.of_forall (mem_univ x)))

lemma win_ann {C : ℝ} {k : Hy ℝ} (hC : 1 ≤ C) (hk : Ev (1 ≤ k)) :
    AnnOp (2*C) k (win C k) := by
  refine ⟨⟨hk, ?_⟩, by rarith [hC], hk.mono ?_, .of_forall (fun _ => Complex.conj_ofReal _)⟩
  · obtain ⟨b, e⟩ := pin (decide (C < k))
    refine ⟨_, Window.good hC b, e.mono ?_⟩
    intro _ hb
    funext j; rw [win, hb]; rfl
  · intro _ h j p
    exact Window.plate_support hC h (Complex.ofReal_ne_zero.mp p) decide_eq_true

/-! Derivative and primitive. -/

def slope (i : Fin 4) (x : V 4) := Complex.I * (x i : ℂ)

lemma slope_cd (i : Fin 4) : ContDiff ℝ ∞ (slope i) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))

lemma slope_real (i : Fin 4) (x : V 4) : slope i (-x) = conj (slope i x) := by
  rw [slope, slope, Pi.neg_apply, Complex.ofReal_neg, mul_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul]

def dSym (C k : ℝ) (i : Fin 4) : MSym :=
  sample k (fun x => slope i x * (Window.plate C false x : ℂ))

lemma dScaled {C : ℝ} {k : Hy ℝ} (hC : 1 ≤ C) (hk : Ev (1 ≤ k)) (i : Fin 4) :
    Scaled k (dSym C k i) :=
  ⟨hk, _, (Window.good hC false).times (slope_cd i) (slope_real i), .of_forall rfl⟩

lemma slope_norm (i : Fin 4) {k : ℝ} (hk : 1 ≤ k) (x : V 4) :
    (k : ℂ) * slope i (k⁻¹ • x) = Complex.I * x i := by
  rw [slope, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      mul_left_comm, mul_inv_cancel_left₀]
  exact_mod_cast (by positivity : k ≠ 0)

lemma dSym_eq {C k : ℝ} (hC : 1 ≤ C) (hk : 1 ≤ k) (i : Fin 4)
    {j} (hj : j ∈ freqSet C k) :
    (k : ℂ) * dSym C k i j = Complex.I * freq j i := by
  rw [dSym, sample, Window.plate_one hC hk hj false (by simp), Complex.ofReal_one, mul_one]
  exact slope_norm i hk _

namespace Primitive

def den (C : ℝ) (x : V 4) : ℝ := eucl x ^ 2 + (1 - Window.plate C true x)^2

lemma den_pos (C : ℝ) (x : V 4) : 0 < den C x := by
  by_cases p : Window.plate C true x = 0
  · rw [den, p]
    positivity
  · have n : eucl x ≠ 0 := fun e => by rarith [Window.inner p, e * (C^2 * eucl x)]
    unfold den
    positivity

lemma den_cd (C : ℝ) : ContDiff ℝ ∞ (den C) :=
  Window.cd_sq.add ((contDiff_const.sub (Window.cd C true)).pow _)

def prof (C : ℝ) (i : Fin 4) (x : V 4) : ℂ :=
  (-(den C x)⁻¹ : ℝ) * (slope i x * (Window.plate C true x : ℂ))

lemma good {C : ℝ} (hC : 1 ≤ C) (i : Fin 4) : Profile.Good (prof C i) := by
  have g := (Window.good hC true).times (slope_cd i) (slope_real i)
  have cd := ((den_cd C).inv (fun x => (den_pos C x).ne')).neg
  apply g.times (Complex.ofRealCLM.contDiff.comp cd)
  intro x
  have e : den C (-x) = den C x := by rw [den, eucl_neg, Window.plate_even]; rfl
  change ((-(den C (-x))⁻¹ : ℝ) : ℂ) = _
  rw [e]; exact (Complex.conj_ofReal _).symm

lemma symbol {C : ℝ} {x : V 4} (p : Window.plate C true x = 1) :
    ∑ i, slope i x * prof C i x = 1 := by
  have step (i) : slope i x * prof C i x =
      ((den C x)⁻¹ : ℝ) * ((x i : ℂ)^2) := by
    rw [prof, p, Complex.ofReal_one, mul_one, mul_left_comm, ← sq, slope,
        mul_pow, Complex.I_sq, Complex.ofReal_neg, neg_one_mul, neg_mul_neg]
  simp only [step, ← Finset.mul_sum]
  have e : ∑ i, x i ^ 2 = den C x := by
    rw [den, p, sub_self, zero_pow (by decide), add_zero, eucl_sq]
  have g : (den C x)⁻¹ * ∑ i, x i ^ 2 = 1 := by
    rw [e, inv_mul_cancel₀ (den_pos C x).ne']
  simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one]
    using congrArg Complex.ofReal g

end Primitive

def pSym (C k : ℝ) (i : Fin 4) := sample k (Primitive.prof C i)

lemma pScaled {C : ℝ} {k : Hy ℝ} (hC : 1 ≤ C) (hk : Ev (1 ≤ k)) (i : Fin 4) :
    Scaled k (pSym C k i) :=
  ⟨hk, _, Primitive.good hC i, .of_forall rfl⟩

lemma pSym_eq {C k : ℝ} (hC : 1 ≤ C) (hk : C < k)
    {j} (hj : j ∈ freqSet C k) :
    ∑ i, Complex.I * freq j i * pSym C k i j = (k : ℂ) := by
  have g := Primitive.symbol (Window.plate_one hC (hC.trans hk.le) hj true (fun _ => hk))
  simp only [← slope_norm _ (hC.trans hk.le), pSym, sample, mul_assoc, ← Finset.mul_sum]
  rw [g, mul_one]

/-! Band geometry. -/

lemma freq_neg_mem {j : Λ 4} {C k} (h : j ∈ freqSet C k) : -j ∈ freqSet C k := by
  change brk (freq (-j)) ∈ Icc _ _
  rw [freq_neg, brk_neg]; exact h

lemma add_freq {C k l : ℝ} (hC : 1 ≤ C) (hl : 1 ≤ l) (hk : 2 * C^2 * l ≤ k)
    {i j} (hi : i ∈ freqSet C k) (hj : j ∈ freqSet C l) :
    i + j ∈ freqSet (2*C) k := by
  have cp : 0 < C := by positivity
  change brk _ ∈ Icc _ _
  rw [freq_add]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have b := brk_sub_le (freq i + freq j) (freq j)
    rw [add_sub_cancel_right] at b
    rarith [(div_le_iff₀ cp).mp hi.1, b * cp.le, hj.2 * cp.le, hk]
  · have lk : l ≤ k :=
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
        (by norm_num) (one_le_pow₀ hC))).trans hk
    rarith [lk * cp.le, brk_add_le (freq i) (freq j), hi.2, hj.2]

section

variable {k l : Hy ℝ} {C D : ℝ}

lemma freq_same {j : Hy (Λ 4)} (hC : 1 ≤ C) (hk : Ev (1 ≤ k))
    (hj : Ev (j ∈ freqSet C k)) :
    brk (freq j) ≐ k := by
  have up := hj.mono (fun h => h.2)
  have lo := hj.mono (fun h => h.1)
  have hc : Ev (1 ≤ C) := .of_forall hC
  ugrow [up, lo, hk, hc]

lemma sep_large (hk : Ev (1 ≤ k)) (h : l ≺ k) (R : ℝ) :
    Ev (R*l < k) := by
  have g : R*l ≺ k := by ugrow [h]
  filter_upwards [g.lt, hk] with _ e p
  rw [abs_of_pos (by positivity : 0 < k)] at e
  exact (le_abs_self _).trans_lt e

lemma freq_disjoint (hC : 1 ≤ C) (hD : 1 ≤ D) (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l))
    (h : ¬ k ≐ l) :
    Ev (Disjoint (freqSet C k) (freqSet D l)) := by
  simp only [Set.disjoint_left]
  apply ev_forall.mpr; intro j
  rw [ev_imp, ev_not]
  exact fun x y => h ((freq_same hC hk x).symm.trans (freq_same hD hl y))

lemma low_fix_band (hk : Ev (1 ≤ k)) (h : l ≺ k) (D : ℝ) :
    Ev (∀ j ∈ freqSet D l, lowSym k j = 1) := by
  filter_upwards [hk, sep_large hk h D] with _ p e j g
  rw [lowSym, lpLowSym_eq_one (by positivity)
      ((eucl_le_brk _).trans (g.2.trans e.le)), Complex.ofReal_one]

lemma low_zero_band (hD : 1 ≤ D) (hk : Ev (1 ≤ k)) (hl : Ev (1 ≤ l)) (h : k ≺ l) :
    Ev (∀ j ∈ freqSet D l, lowSym k j = 0) := by
  filter_upwards [hk, sep_large hl h (3*D)] with _ p e j g
  have b : 3*k ≤ brk (freq j) :=
    le_trans ((le_div_iff₀ (by positivity : 0 < D)).mpr (by rarith [e])) g.1
  rw [lowSym, lpLowSym_eq_zero (by positivity)
      (by rarith [b, p, brk_le_one_add_eucl (freq j)]), Complex.ofReal_zero]

end

/-! Finite multipliers. -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def mult (s : MSym) : (V 4 → E) →ₗ[ℝ] V 4 → E :=
  Physical.lift (diagOp s)

lemma mult_low (k : ℝ) : mult (E:=E) (lowSym k) = low k := rfl
lemma mult_psi (k : ℝ) : mult (E:=E) (psiSym k) = psi k := rfl
lemma mult_dyad (k : ℝ) : mult (E:=E) (dyadSym k) = dyad k := rfl

lemma finite_synth {s : MSym} (h : (Function.support s).Finite) :
    Reg ∞ (synth s) := by
  refine ⟨tper_synth s, ?_⟩
  have e := synth_sum h.toFinset (a:=s) (fun j hj => by
    by_contra g
    exact hj (h.mem_toFinset.mpr g))
  rw [funext e]
  exact ContDiff.sum fun i _ => (contDiff_osc i).mul contDiff_const

namespace FinSym

variable {s : MSym} (hs : FinSym s)

include hs

lemma flip : flipConj s = s := by
  funext j
  rw [flipConj_apply, hs.real, starRingEnd_self_apply]

lemma finite_diag (a : MSym) : (Function.support (diagOp s a)).Finite :=
  hs.finite.subset fun j h z => h (by rw [diagOp_apply, z, zero_mul])

lemma star_diag (f : V 4 → ℂ) :
    star (synth (diagOp s (analyze f))) = synth (diagOp s (analyze (star f))) := by
  rw [← synth_flipConj, flipConj_diagOp, hs.flip, flipConj_analyze]

lemma project (u : V 4 → E) (L : E →L[ℝ] ℂ) :
    L ∘ mult s u = synth (diagOp s (analyze (L ∘ u))) := by
  rw [mult, Physical.lift_eq]
  exact Physical.act_project (fun f => hs.star_diag f) L.toLinearMap u

lemma clm (u : V 4 → E) (L : E →L[ℝ] F) :
    mult s (L ∘ u) = L ∘ mult s u := by
  rw [mult, mult, Physical.lift_eq, Physical.lift_eq]
  exact (Physical.act_natural (fun f => hs.star_diag f) L.toLinearMap u).symm

lemma reg (u : V 4 → E) : Reg ∞ (mult s u) := by
  apply reg_dual; intro L
  have g : Reg ∞ (complexRay L ∘ mult s u) := by
    rw [hs.project]
    exact finite_synth (hs.finite_diag _)
  exact g.clm Complex.reCLM

lemma analyze_mult (u : V 4 → E) (L : E →L[ℝ] ℂ) :
    analyze (L ∘ mult s u) = diagOp s (analyze (L ∘ u)) := by
  rw [hs.project, analyze_synth (summable_of_hasFiniteSupport (hs.finite_diag _))]

lemma ray (u : V 4 → E) (L : E →L[ℝ] ℝ) (j : Λ 4) :
    rayAnalyze L (mult s u) j = s j * rayAnalyze L u j := by
  rw [ray_eq, ray_eq, hs.analyze_mult, diagOp_apply]

lemma band {C k} (b : Supported C k s) (u : V 4 → E) : Band C k (mult s u) := by
  refine ⟨(hs.reg u).p, (hs.reg u).d, fun L j h => b ?_⟩
  intro z
  exact h (by rw [hs.ray, z, zero_mul])

lemma keep {C k} {u : V 4 → E} (b : Band C k u) : Band C k (mult s u) := by
  refine ⟨(hs.reg u).p, (hs.reg u).d, fun L j h => b.band L ?_⟩
  intro z
  exact h (by rw [hs.ray, z, mul_zero])

end FinSym

/-! Kernel identity. -/

def kern (s : MSym) (x : V 4) := (synth s (-x)).re

namespace FinSym

variable {s : MSym} (hs : FinSym s)

include hs

lemma kern_reg : Reg ∞ (kern s) :=
  have g := finite_synth hs.finite
  (Reg.mk g.p.comp_neg (g.d.comp contDiff_id.neg)).clm Complex.reCLM

lemma kern_complex (x : V 4) : (kern s x : ℂ) = synth s (-x) := by
  apply Complex.conj_eq_iff_re.mp
  change star (synth s) (-x) = _
  rw [← synth_flipConj, hs.flip]

lemma kern_even (h : SA s) (x : V 4) : kern s (-x) = kern s x := by
  have e : (fun j => s (-j)) = s := funext fun j => (hs.real j).trans (h j)
  rw [kern, kern, neg_neg, synth_neg s, e]

private lemma kern_integral {f : V 4 → ℂ} (hf : Reg 0 f) (y : V 4) :
    (∫ x, synth s (-x) * f (x+y) ∂tvol) = synth (diagOp s (analyze f)) y := by
  let t := hs.finite.toFinset
  have ts : ∀ j ∉ t, s j = 0 := by
    intro j hj; by_contra g
    exact hj (hs.finite.mem_toFinset.mpr g)
  have td : ∀ j ∉ t, diagOp s (analyze f) j = 0 := by
    intro j hj; rw [diagOp_apply, ts j hj, zero_mul]
  simp only [synth_sum t ts, synth_sum t td, Finset.sum_mul, osc_at_neg]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro j _
    rw [diagOp_apply, mul_left_comm (osc j y), ← hf.p.analyze_comp_add (tor_int hf.c),
        analyze_eq (f:=fun x => f (x+y)) (tor_int (hf.shift y).c), ← integral_const_mul]
    congr 1; funext x
    rw [mul_comm _ (s j), mul_assoc]
  · intro j _
    exact tor_int (((continuous_osc _).mul continuous_const).mul (hf.shift y).c)

lemma kernel {u : V 4 → E} (hu : Reg 0 u) :
    mult s u = avg (kern s) u := by
  funext y
  apply ext_dual; intro L
  apply Complex.ofReal_injective
  change (complexRay L ∘ mult s u) y = complexRay L (avg (kern s) u y)
  rw [hs.project, ← hs.kern_integral (hu.clm _), avg_apply,
      ← ContinuousLinearMap.integral_comp_comm (φ:=fun x => kern s x • u (x+y)) _
        (tor_int (hs.kern_reg.c.smul (hu.shift y).c))]
  congr 1; funext x
  rw [map_smul, Complex.real_smul, hs.kern_complex]
  rfl

lemma centered {u : V 4 → E} (hu : Reg 0 u) (y : V 4) :
    mult s u y = ∫ x, kern s (x-y) • u x ∂tvol := by
  have g := hs.kern_reg.base.smul (hu.shift y)
  rw [hs.kernel hu, avg_apply]
  refine (g.p.integral_comp_add (-y)).symm.trans ?_
  simp only [Pi.smul_apply', sh, sub_eq_add_neg, neg_add_cancel_right]

lemma adj (h : SA s) {z : V 4 → ℝ} {u : V 4 → E} (hz : Reg 0 z) (hu : Reg 0 u) :
    test z (mult s u) = test (mult s z) u := by
  simp only [test_def, hs.centered hz, hs.centered hu, ← integral_smul]
  rw [tor_swap]
  · congr 1; funext x
    rw [← integral_smul_const]
    congr 1; funext y
    rw [smul_comm, ← smul_assoc, ← hs.kern_even h, neg_sub]
  · exact (hz.c.comp continuous_fst).smul
      ((hs.kern_reg.c.comp (continuous_snd.sub continuous_fst)).smul
        (hu.c.comp continuous_snd))

end FinSym

lemma dyad_partial (u : V 4 → E) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), dyad (2^i) u) = low (2^n) u := by
  rw [low, ← lpBandC_sum, map_sum, LinearMap.sum_apply]; rfl

lemma dyad_band {k : ℝ} (hk : 1 ≤ k) (u : V 4 → E) : Band 3 k (dyad k u) :=
  (dyad_fin hk).band (dyad_support hk) u

lemma psi_band {k : ℝ} (hk : 1 ≤ k) (u : V 4 → E) : Band 3 k (psi k u) :=
  (psi_fin hk).band (psi_support hk) u

/-! Higher level multiplier estimates.
The kernel API here is local to these proofs. -/

local notation "Fld(" E ")" => Hy (V 4 → E)

class KernelAPI : Prop where
  low_approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : V 4 → E} : Reg 0 u → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      ∀ x, ‖u x - low (2^n) u x‖ ≤ ε
  growth {k : Hy ℝ} {s : Hy MSym} {B : Budget}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : Fld(E)} {d : ℕ} {A : Hy ℝ} :
    Scaled k s → TR 0 u →
      Growth B k d u A → Growth B k d (mult s u) A

lemma Reg.resolution [KernelAPI] {u : V 4 → E} (hu : Reg 0 u) :
    Resolution u (fun k => dyad k u) := by
  refine ⟨hu, fun h => (dyad_band h.one_le u).reg.base, ?_⟩
  intro ε hε
  obtain ⟨n, g⟩ := KernelAPI.low_approx hu ε hε
  exact ⟨n+1, Nat.succ_pos n, fun x => by rw [dyad_partial]; exact g x⟩

section
variable {k : Hy ℝ} {u : Fld(E)} {z : Fld(ℝ)} {s : Hy MSym}

lemma TR.select_near [KernelAPI] (hu : TR 0 u) {N : Hy ((V 4 → E) → ℝ)}
    (hn : Ev (Admits N)) (hk : Ev (1 ≤ k)) {ε : ℝ} (he : 0 < ε) :
    ∃ l : Hy ℝ, Ev (Dyadic l) ∧
      N u ≲ logFee l ^ 2 * N (dyad l u) ∧
      N u ≲ (l/k + k/l)^ε * N (dyad l u) :=
  select_resolution (hu.mono fun g => g.resolution) hn hk he

lemma TR.select_center [KernelAPI] (hu : TR 0 u) {N : Hy ((V 4 → E) → ℝ)}
    (hn : Ev (Admits N)) (hk : Ev (1 ≤ k)) :
    ∃ l : Hy ℝ, Ev (Dyadic l) ∧ N u ≲ (l/k + k/l) * N (dyad l u) :=
  let ⟨l,g,_,b⟩ := hu.select_near hn hk zero_lt_one
  ⟨l, g, by simpa only [Real.rpow_one] using b⟩

lemma TR.select_test [KernelAPI] (hu : TR 0 u) (hz : TR 0 z) (hk : Ev (1 ≤ k)) :
    ∃ l : Hy ℝ, Ev (Dyadic l) ∧ ‖test z u‖ ≲ (l/k + k/l) * ‖test z (dyad l u)‖ :=
  hu.select_center (hz.c.mono fun g => .test g) hk

omit [FiniteDimensional ℝ E] in
lemma Admits.left {u : V 4 → E} (hu : Continuous u) :
    Admits (fun z => ‖Spaces.test z u‖) := by
  simp only [test_def]
  exact integral ((ContinuousLinearMap.lsmul ℝ ℝ).flip.continuous.comp hu)

omit [FiniteDimensional ℝ E] in
lemma TR.select_left [KernelAPI] (hu : TR 0 u) (hz : TR 0 z) (hk : Ev (1 ≤ k)) :
    ∃ l : Hy ℝ, Ev (Dyadic l) ∧ ‖test z u‖ ≲ (l/k + k/l) * ‖test (dyad l z) u‖ :=
  hz.select_center (hu.c.mono fun g => .left g) hk

omit [FiniteDimensional ℝ E] in
lemma TR.congr {m : ℕ∞ω} {v : Fld(E)} (hu : TR m u) (e : Ev (u = v)) :
    TR m v := by
  filter_upwards [hu, e] with _ g p
  rw [← p]; exact g

omit [FiniteDimensional ℝ E] in
lemma TR.two (hu : TR ∞ u) : TR 2 u := hu.lower (by decide)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma Growth.congr {B : Budget} {d : ℕ} {A : Hy ℝ} {v : Fld(E)}
    (h : Growth B k d u A) (e : Ev (u = v)) :
    Growth B k d v A := by
  intro y
  have g : Ev (‖u y‖ = ‖v y‖) := by filter_upwards [e] with _ p; rw [p]
  ugrow [g, h y]

namespace Scaled

lemma reg (h : Scaled k s) (u : Fld(E)) : TR ∞ (mult s u) :=
  h.fin.mono fun g => g.reg u

lemma keep (h : Scaled k s) {C : ℝ} {l : Hy ℝ} (hu : Ev (Band C l u)) :
    Ev (Band C l (mult s u)) :=
  (h.fin.and hu).mono fun g => g.1.keep g.2

lemma kernel (h : Scaled k s) (hu : TR 0 u) : Ev (mult s u = avg (kern s) u) :=
  (h.fin.and hu).mono fun g => g.1.kernel g.2

lemma adj (h : Scaled k s) (sa : Ev (SA s)) (hz : TR 0 z) (hu : TR 0 u) :
    Ev (test z (mult s u) = test (mult s z) u) := by
  filter_upwards [h.fin, sa, hz, hu] with _ g b p q
  exact g.adj b p q

variable [KernelAPI]

lemma loc (h : Scaled k s) : LocalK k (kern s) where
  cont := h.fin.mono fun g => g.kern_reg.c
  bound hu b := (KernelAPI.growth h hu b).congr (h.kernel hu)

lemma l2_basic (h : Scaled k s) {B : Budget} (hu : TR 0 u) {A : Hy ℝ}
    (b : u ≲g[B, L2 tvol] A) :
    mult s u ≲g[B, L2 tvol] A := by
  apply l2_test_reg (h.reg u).base
  intro z hz c
  have tr : TR 0 (avg z u) := (hz.and hu).mono fun g => reg_avg g.1.c g.2
  have g : Growth B k 0 (avg z u) A := by
    intro y
    simp only [avg_test, pow_zero]
    exact test_bound c (l2_shift hu b y)
  have bd := h.loc.bound tr g 0
  simp only [pow_zero, one_mul] at bd
  refine Budget.Bound.trans ?_ bd
  apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [h.kernel hu, h.loc.cont, hz.c, hu.c] with _ e p q v
  rw [e, test_avg p q v]

lemma l2 (h : Scaled k s) {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [GRel R B]
    (hu : TR 0 u) {A : Hy ℝ}
    (b : GBound R (L2 tvol) u A) :
    GBound R (L2 tvol) (mult s u) A :=
  b.via_same le_rfl fun _ => h.l2_basic hu

end Scaled

lemma Osc.comm [KernelAPI] [Zoom] {D l : Hy ℝ} {a : Hy Coeff}
    (h : Osc k u D) (ha : Macro a) (g : Scaled l s) (price : k ≲[subp] l) :
    mult s (wave a u) - wave a (mult s u) ≲g[subp, L2 tvol] k * D := by
  have e := g.kernel h.reg.base
  have f := g.kernel (ha.tr_wave h.reg)
  refine (h.comm_avg ha g.one price g.loc
    (((g.reg u).lower (by decide)).congr e) ((g.reg _).two.congr f)).congr ?_
  filter_upwards [e, f] with _ p q
  rw [p, q]

lemma AnnOp.band {C : ℝ} (h : AnnOp C k s) (u : Fld(E)) :
    Ev (Band C k (mult s u)) :=
  (h.fin.and h.support).mono fun g => g.1.band g.2 u

lemma AnnOp.adj {C : ℝ} (h : AnnOp C k s) (hz : TR 0 z) (hu : TR 0 u) :
    Ev (test z (mult s u) = test (mult s z) u) :=
  h.toScaled.adj h.sa hz hu

end

/-! Exact identities. -/

variable [KernelAPI]

section

variable {u v : V 4 → E}

/-- Uniqueness using just the approximate identity. -/
lemma ray_zero (hu : Reg 0 u) (h : ∀ L j, rayAnalyze L u j = 0) : u = 0 := by
  have cut (s : MSym) (hs : FinSym s) : mult s u = 0 := by
    funext x
    apply ext_dual; intro L
    apply Complex.ofReal_injective
    change (complexRay L ∘ mult s u) x = complexRay L 0
    have e : analyze (complexRay L ∘ u) = 0 := funext fun j => h L j
    rw [hs.project, e, map_zero, map_zero, Pi.zero_apply, map_zero]
  funext x
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, g⟩ := KernelAPI.low_approx hu ε hε
  simpa only [← mult_low, cut _ (low_fin (pow_pos (by norm_num : (0:ℝ)<2) n)),
    Pi.zero_apply, sub_zero, zero_add] using g x

lemma ray_ext (hu : Reg 0 u) (hv : Reg 0 v)
    (h : ∀ L j, rayAnalyze L u j = rayAnalyze L v j) : u = v := by
  refine sub_eq_zero.mp (ray_zero (hu.sub hv) ?_)
  intro L j
  rw [map_sub, Pi.sub_apply, h, sub_self]

namespace FinSym

variable {s t : MSym}

lemma commute (hs : FinSym s) (ht : FinSym t) (u : V 4 → E) :
    mult s (mult t u) = mult t (mult s u) := by
  apply ray_ext (hs.reg _).base (ht.reg _).base
  intro L j
  rw [hs.ray, ht.ray, ht.ray, hs.ray, mul_left_comm]

lemma fix_band (hs : FinSym s) {C k} (h : ∀ j ∈ freqSet C k, s j = 1)
    (hu : Band C k u) : mult s u = u := by
  apply ray_ext (hs.reg _).base hu.reg.base
  intro L j
  rw [hs.ray]
  by_cases g : rayAnalyze L u j = 0
  · rw [g, mul_zero]
  · rw [h _ (hu.band L g), one_mul]

lemma zero_band (hs : FinSym s) {C k} (h : ∀ j ∈ freqSet C k, s j = 0)
    (hu : Band C k u) : mult s u = 0 := by
  apply ray_zero (hs.reg u).base
  intro L j
  rw [hs.ray]
  by_cases g : rayAnalyze L u j = 0
  · rw [g, mul_zero]
  · rw [h _ (hu.band L g), zero_mul]

lemma mult_pd (hs : FinSym s) (hu : Reg 1 u) (i : Fin 4) :
    mult s (pd i u) = pd i (mult s u) := by
  have r := (hs.reg u).mono (m:=1) (by decide)
  apply ray_ext (hs.reg _).base (r.pd i le_rfl)
  intro L j
  rw [hs.ray, ray_pd L hu, ray_pd L r, diffOp_apply, diffOp_apply, hs.ray, mul_left_comm]

end FinSym

lemma psi_sq {k : ℝ} (hk : 1 ≤ k) (u : V 4 → E) : psi k (psi k u) = dyad k u := by
  rw [← mult_psi, ← mult_dyad]
  apply ray_ext ((psi_fin hk).reg _).base ((dyad_fin hk).reg _).base
  intro L j
  rw [(psi_fin hk).ray, (psi_fin hk).ray, (dyad_fin hk).ray,
    ← mul_assoc, ← sq, psi_sq_sym]

lemma d_formula {C k} (hC : 1 ≤ C) (hk : 1 ≤ k) (hu : Band C k u) (i : Fin 4) :
    k • mult (dSym C k i) u = pd i u := by
  have g : FinSym (dSym C k i) :=
    ((Window.good hC false).times (slope_cd i) (slope_real i)).finite (by positivity)
  have h := hu.reg.mono (m:=1) (by decide)
  apply ray_ext ((g.reg u).base.scale k) (h.pd i le_rfl)
  intro L j
  rw [map_smul, Pi.smul_apply, g.ray, ray_pd L h, diffOp_apply,
      Complex.real_smul, ← mul_assoc]
  by_cases b : rayAnalyze L u j = 0
  · rw [b, mul_zero, mul_zero]
  · rw [dSym_eq hC hk i (hu.band L b)]

lemma p_formula {C k} (hC : 1 ≤ C) (hk : C < k) (hu : Band C k u) :
    k • u = ∑ i, pd i (mult (pSym C k i) u) := by
  have g (i) : FinSym (pSym C k i) := (Primitive.good hC i).finite (by rarith [hC,hk])
  have r (i) := ((g i).reg u).mono (m:=1) (by decide)
  apply ray_ext (hu.reg.base.scale k) (Reg.sum fun i _ => (r i).pd i le_rfl)
  intro L j
  rw [map_smul, Pi.smul_apply, Complex.real_smul, map_sum, Finset.sum_apply]
  suffices h : (k:ℂ) * rayAnalyze L u j =
      (∑ i, Complex.I * freq j i * pSym C k i j) * rayAnalyze L u j by
    rw [h, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [ray_pd L (r i), diffOp_apply, (g i).ray, mul_assoc]
  by_cases b : rayAnalyze L u j = 0
  · rw [b, mul_zero, mul_zero]
  · rw [pSym_eq hC hk (hu.band L b)]

end

lemma scalar_band_finite (C k : ℝ) :
    FiniteDimensional ℝ (bandSpace (E:=ℝ) C k) := by
  let := (finite_freqSet C k).fintype
  let L := ContinuousLinearMap.id ℝ ℝ
  let T : (bandSpace (E:=ℝ) C k) →ₗ[ℝ] (freqSet C k → ℂ) :=
    { toFun := fun x j => rayAnalyze L x.val j
      map_add' := fun x y => funext fun j =>
        congrFun (map_add (rayAnalyze L) x.val y.val) j
      map_smul' := fun a x => funext fun j =>
        congrFun (map_smul (rayAnalyze L) a x.val) j }
  apply FiniteDimensional.of_injective T
  apply (injective_iff_map_eq_zero T).mpr
  intro x h
  have b : Band C k x.val := x.property
  have hy (j) : rayAnalyze L x.val j = 0 := by
    by_contra g
    exact g (congrFun h ⟨j, b.band L g⟩)
  apply Subtype.ext
  apply ray_zero b.reg.base
  intro M j
  have e : M ∘ x.val = M 1 • x.val := by
    funext y
    change M _ = M 1 * _
    rw [mul_comm]
    simpa only [smul_eq_mul, mul_one] using M.map_smul (x.val y) 1
  change rayAnalyze L (M ∘ x.val) j = 0
  rw [e, map_smul, Pi.smul_apply, hy, smul_zero]

omit [KernelAPI] in
lemma zero_of_test {u : V 4 → E} (hu : Reg 0 u)
    (h : ∀ z, Reg 0 z → test z u = 0) : u = 0 := by
  apply ext_dual_f; intro L
  have g := hu.clm L
  have e := test_self g.c
  rw [test_clm g.c hu.c, h _ g, map_zero] at e
  have l := L_valid.self (tor_l2 g.c)
  rw [sq_eq_zero_iff.mp e.symm] at l
  exact (zero_of_torus_L2 g.p g.c l).trans (funext fun _ => (map_zero L).symm)

omit [KernelAPI] in
lemma test_ext {u v : V 4 → E} (hu : Reg 0 u) (hv : Reg 0 v)
    (h : ∀ z, Reg 0 z → test z u = test z v) : u = v :=
  sub_eq_zero.mp (zero_of_test (hu.sub hv) (fun z g => by
    rw [test_sub g.c hu.c hv.c, h z g, sub_self]))

omit [KernelAPI] [FiniteDimensional ℝ E] in
private lemma scale_atom {k C} (hk : 1 ≤ k) {z : V 4 → E}
    (hz : Band C k z) {a : Coeff} (ha : ContDiff ℝ 1 a) :
    ∃ c : ℝ, c ≠ 0 ∧ Atom a C k k (c • z) := by
  obtain ⟨s, p⟩ := tor_l2 hz.continuous
  obtain ⟨d, q⟩ := tor_l2
    (wave_cd' (n:=0) ha (hz.smooth.of_le (by decide))).continuous
  let t := max (s*k) (max 1 d)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans (le_max_right ..))
  have kp : 0 < k := by positivity
  have e := Real.sqrt_mul_self kp.le
  refine ⟨t⁻¹, by positivity, hk, le_rfl, hz.smul _, (L_valid.smul _ p).lmono ?_, ?_⟩
  · rw [e, abs_of_pos (by positivity), inv_mul_le_iff₀ ht,
        ← div_eq_mul_inv, le_div_iff₀ kp]
    exact le_max_left ..
  · rw [wave_smul, e]
    apply (L_valid.smul _ q).lmono
    apply le_trans _ hk
    rw [abs_of_pos (by positivity), inv_mul_le_iff₀ ht, mul_one]
    exact (le_max_right _ _).trans (le_max_right ..)

lemma yt_separated {w : ℝ → ℝ} (hw : ∀ k ≥ 1, 0 < w k)
    {a : Coeff} (ha : ContDiff ℝ 1 a) :
    (Yt (E:=E) a w).Separated := by
  intro u h
  change YBall _ _ _ _ at h
  have r := Reg.mk0 h.per h.continuous
  have g (k) (hk : 1 ≤ k) : dyad k u = 0 := by
    apply zero_of_test (dyad_band hk u).reg.base
    intro z hz
    rw [← mult_dyad, (dyad_fin hk).adj (dyad_sa k) hz r, mult_dyad]
    have dz : Band 4 k (dyad k z) :=
      (dyad_band hk z).mono (by positivity) (by norm_num) (by norm_num)
    obtain ⟨c, hc, b⟩ := scale_atom hk dz ha
    by_contra ne
    have le := h.bound b
    rw [smul_test] at le
    exact (mul_pos (abs_pos.mpr (hw k hk).ne')
      (norm_pos_iff.mpr (smul_ne_zero hc ne))).not_ge le
  funext x
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, _, f⟩ := r.resolution.approx ε hε
  specialize f x
  rw [Finset.sum_eq_zero (fun i _ => g _ (one_le_pow₀ (by norm_num))),
      Pi.zero_apply, sub_zero] at f
  rwa [zero_add]

lemma bandKit : BandKit E where
  dyad_band := dyad_band
  psi_band := psi_band
  psi_sq := psi_sq
  band_shift := Band.shift
  band_pds := Band.pds
  yt_separated := yt_separated
  wave_cd := wave_cd
  wave_per := wave_per
  wave_ibp L _ ha hs hc _ _ hp hq hu hv :=
    wave_ibp L ⟨ha,hc⟩ hs ⟨hp,hu⟩ ⟨hq,hv⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
