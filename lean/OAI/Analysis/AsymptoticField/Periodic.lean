module

public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.JetTactic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Periodic Fourier coefficients in Col

All periodic nearly internal functions (positive period) are determined
by their Fourier coefficients on the hyperintegers. We'll give inversion
in the form needed for reassembling modes in Paper III: if the spectrum
is contained in an integer window `irange a b`, sum over the window.

For uniqueness we use a Fejér kernel. One can use a logarithmic
integral bound (in this field logarithmic costs are harmless), not
positivity of the kernel. No smoothness is needed: the two geometric sums in the
kernel pay, respectively, for the logarithmic singularity and for
killing the tail; near zero we use continuity. This argument also
gives a norm bound via coefficient decay.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField
open Set

variable [Scale]

/-! ## Trigonometric functions: regularity -/

theorem hasDerivAt_csin (x : 𝓡) : HasDerivAt csin (ccos x) x := by
  simpa [csin, ccos, cim_mul] using! cim.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_wave x)

theorem hasDerivAt_ccos (x : 𝓡) : HasDerivAt ccos (-csin x) x := by
  simpa [csin, ccos, cre_mul] using! cre.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_wave x)

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {S P : Set X} {f : X → 𝓡}

@[fun_prop]
lemma NearlyInternalOn.ccos (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun t => ccos (f t)) S := hf.wave.cre

@[fun_prop]
lemma NearlyInternalOn.csin (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun t => csin (f t)) S := hf.wave.cim

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {x v : X} {df : 𝓡} {A : ℝ}

@[fun_prop]
lemma RegularOn.ccos (hf : RegularOn f S) : RegularOn (fun t => ccos (f t)) S := hf.wave.cre

@[fun_prop]
lemma RegularOn.csin (hf : RegularOn f S) : RegularOn (fun t => csin (f t)) S := hf.wave.cim

@[fun_prop]
lemma RegularAt.ccos (hf : RegularAt f x) : RegularAt (fun t => ccos (f t)) x := hf.wave.cre

@[fun_prop]
lemma RegularAt.csin (hf : RegularAt f x) : RegularAt (fun t => csin (f t)) x := hf.wave.cim

lemma regular_ccos : Regular ccos := RegularOn.id.ccos
lemma regular_csin : Regular csin := RegularOn.id.csin

lemma CDR.dirDerivWithin_ccos (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun t => ccos (f t)) x = -csin (f x) * dirDerivWithin S v f x := by
  rw [(regular_ccos.cdr uniqueDiffOn_univ trivial).dirDerivWithin_after hf,
    dirDerivWithin_as_smul_deriv,
    (hasDerivAt_ccos _).deriv, smul_eq_mul, mul_comm]

lemma CDR.dirDerivWithin_csin (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun t => csin (f t)) x = ccos (f x) * dirDerivWithin S v f x := by
  rw [(regular_csin.cdr uniqueDiffOn_univ trivial).dirDerivWithin_after hf,
    dirDerivWithin_as_smul_deriv,
    (hasDerivAt_csin _).deriv, smul_eq_mul, mul_comm]

@[jet_rule]
lemma HasRegularDerivAlongAt.ccos (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => ccos (f t)) (-csin (f x) * df) :=
  ⟨hf.reg.ccos, by rw [hf.reg.cdr.dirDerivWithin_ccos, hf.eqn]⟩

@[jet_rule]
lemma HasRegularDerivAlongAt.csin (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => csin (f t)) (AsymptoticField.ccos (f x) * df) :=
  ⟨hf.reg.csin, by rw [hf.reg.cdr.dirDerivWithin_csin, hf.eqn]⟩

lemma cjet_ccos (z : 𝓡) : JetBound {v | ‖v‖ ≤ 1} ccos z 1 := (cjet_wave z).cre
lemma cjet_csin (z : 𝓡) : JetBound {v | ‖v‖ ≤ 1} csin z 1 := (cjet_wave z).cim

@[jet_rule]
lemma JetBound.ccos (hf : JetBound P f x A) (h : A ≤ 1) :
    JetBound P (fun t => ccos (f t)) x 1 := (hf.wave h).cre

@[jet_rule]
lemma JetBound.csin (hf : JetBound P f x A) (h : A ≤ 1) :
    JetBound P (fun t => csin (f t)) x 1 := (hf.wave h).cim

end

/-! ### Characters -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {S : Set X} {p : X} {f g : X → 𝓡}

@[fun_prop] theorem NearlyInternalOn.cchar (P : 𝓡)
    (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S) :
    NearlyInternalOn (fun x => cchar P (f x) (g x)) S := by
  simp only [AsymptoticField.cchar, div_eq_mul_inv]
  fun_prop

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

@[fun_prop] theorem RegularOn.cchar (P : 𝓡) (hf : RegularOn f S) (hg : RegularOn g S) :
    RegularOn (fun x => cchar P (f x) (g x)) S := by
  simp only [AsymptoticField.cchar, div_eq_mul_inv]
  fun_prop

@[fun_prop] theorem RegularAt.cchar (P : 𝓡) (hf : RegularAt f p) (hg : RegularAt g p) :
    RegularAt (fun x => cchar P (f x) (g x)) p := by
  simp only [AsymptoticField.cchar, div_eq_mul_inv]
  fun_prop

end

theorem regular_cchar (P k : 𝓡) : Regular (cchar P k) :=
    RegularOn.cchar P (RegularOn.const k) RegularOn.id

/-- Fourier multiplier of differentiation. -/
def cfreq (P k : 𝓡) : 𝓒 := (2 * cpi * k / P) • cI

theorem hasDerivAt_cchar (P k x : 𝓡) :
    HasDerivAt (cchar P k) (cfreq P k * cchar P k x) x := by
  simpa only [mul_one, cfreq, smul_mul_assoc] using!
    (hasDerivAt_wave _).scomp x ((hasDerivAt_id' x).const_mul (2 * cpi * k / P))

private theorem norm_argument (P k : 𝓡) : ‖2 * cpi * k / P‖ = ‖k‖ / ‖P‖ := by
  rw [norm_div, norm_mul, norm_two_mul_cpi, one_mul]

theorem norm_cfreq (P k : 𝓡) : ‖cfreq P k‖ = ‖k‖ / ‖P‖ := by
  rw [cfreq, norm_smul, norm_cI, norm_argument, mul_one]

variable {P k : 𝓡}

theorem cfreq_ne_zero (hP : P ≠ 0) (hk : k ≠ 0) : cfreq P k ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_cfreq]; positivity)

@[simp] theorem cfreq_neg (P k : 𝓡) : cfreq P (-k) = -cfreq P k := by
  rw [cfreq, cfreq, mul_neg _ k, neg_div, neg_smul]

/-! ## Fourier coefficients -/

variable {f g : 𝓡 → 𝓒}

private theorem carrier (k : 𝓡) (hf : NearlyInternalOn f (uIcc 0 P)) :
    NearlyInternalOn (fun t => cchar P (-k) t * f t) (uIcc 0 P) :=
  (NearlyInternalOn.cchar P (NearlyInternalOn.const _) NearlyInternalOn.id).mul hf

theorem pcf_add (hf : NearlyInternalOn f (uIcc 0 P)) (hg : NearlyInternalOn g (uIcc 0 P)) (k : 𝓡) :
    pcf P (fun t => f t + g t) k = pcf P f k + pcf P g k := by
  simp only [pcf, mul_add, intervalIntegral_add (carrier k hf) (carrier k hg), smul_add]

theorem pcf_cmul (z : 𝓒) (hf : NearlyInternalOn f (uIcc 0 P)) (k : 𝓡) :
    pcf P (fun t => z * f t) k = z * pcf P f k := by
  simp only [pcf, mul_left_comm _ z, intervalIntegral_const_mul (carrier k hf), mul_smul_comm]

theorem pcf_zero (P : 𝓡) (f : 𝓡 → 𝓒) : pcf P f 0 = P⁻¹ • intervalIntegral 0 P f := by simp [pcf]

theorem pcf_star (hf : NearlyInternalOn f (uIcc 0 P)) (k : 𝓡) :
    pcf P (fun t => star (f t)) k = star (pcf P f (-k)) := by
  rw [pcf, pcf, star_smul, star_trivial, ← intervalIntegral_star (carrier (-k) hf)]
  simp only [neg_neg, star_mul', star_cchar]

theorem pcf_shift_freq (P : 𝓡) (f : 𝓡 → 𝓒) (m k : 𝓡) :
    pcf P (fun t => cchar P m t * f t) k = pcf P f (k - m) := by
  simp only [pcf, ← mul_assoc, ← cchar_add_left, show -k + m = -(k - m) by ring]

theorem norm_pcf_le (hP : P ≠ 0) (hf : NearlyInternalOn f (uIcc 0 P)) {A : ℝ}
    (h : ∀ x ∈ uIcc 0 P, ‖f x‖ ≤ A) (k : 𝓡) : ‖pcf P f k‖ ≤ A := by
  rw [pcf, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hP)]
  simpa using norm_intervalIntegral_le (A := A) (carrier k hf) (fun x hx => by simpa using h x hx)

theorem NearlyInternalOn.pcf {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {F : X → 𝓡 → 𝓒} {k : X → 𝓡}
    (hF : NearlyInternalOn (fun p : X × 𝓡 => F p.1 p.2) (S ×ˢ uIcc 0 P)) (hk : NearlyInternalOn k S) :
    NearlyInternalOn (fun x => pcf P (F x) (k x)) S :=
  (NearlyInternalOn.const _).smul (NearlyInternalOn.intervalIntegral_const ((NearlyInternalOn.cchar P
    (hk.neg.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd).mul hF))

theorem ni_pcf (hf : NearlyInternalOn f (uIcc 0 P)) : NearlyInternal (pcf P f) :=
  NearlyInternalOn.pcf (hf.comp NearlyInternalOn.id.snd (fun _ h => h.2)) NearlyInternalOn.id

theorem isNIFunctional_pcf (P k : 𝓡) :
    IsNIFunctional (uIcc 0 P) (fun f => pcf P f k) where
  congr h := congrArg _ (intervalIntegral_congr fun x hx => congrArg _ (h hx))
  add hf hg := pcf_add hf hg k
  smul hf r := by simpa only [Algebra.smul_def] using pcf_cmul (algebraMap 𝓡 𝓒 r) hf k
  ni hn := hn.pcf (.const _)

theorem pcf_sub (hf : NearlyInternalOn f (uIcc 0 P)) (hg : NearlyInternalOn g (uIcc 0 P)) (k : 𝓡) :
    pcf P (fun t => f t - g t) k = pcf P f k - pcf P g k := by
  exact (isNIFunctional_pcf P k).sub hf hg

theorem pcf_translate (hf : NearlyInternal f) (hp : Function.Periodic f P) (hk : k ∈ cInt) (x : 𝓡) :
    pcf P (fun t => f (x + t)) k = cchar P k x * pcf P f k := by
  let g t := cchar P (-k) t * f t
  have hg : NearlyInternal g :=
    (NearlyInternalOn.cchar P (NearlyInternalOn.const _) NearlyInternalOn.id).mul hf
  have pg : Function.Periodic g P := (cchar_periodic P (neg_mem hk)).mul hp
  have hi : NearlyInternalOn (fun t => g (x + t))
    (uIcc 0 P) := hg.after ((NearlyInternalOn.const _).add NearlyInternalOn.id)
  rw [pcf, pcf, mul_smul_comm]
  change _ = P⁻¹ • (cchar P k x * intervalIntegral 0 P g)
  rw [← intervalIntegral_shift_period hg pg x, ← intervalIntegral_const_mul hi]
  refine congrArg (P⁻¹ • ·) ?_
  apply intervalIntegral_congr
  intro t _
  dsimp only [g]
  rw [cchar_add, mul_assoc, cchar_neg_left P k x, mul_inv_cancel_left₀ (cchar_ne_zero P k x)]

/-- Differentiation multiplies periodic Fourier coefficients by `cfreq`. -/
theorem pcf_deriv (hf : NearlyInternalOn f (uIcc 0 P)) (hg : NearlyInternalOn g (uIcc 0 P))
    (hd : ∀ t ∈ uIcc 0 P, HasDerivWithinAt f (g t) (uIcc 0 P) t)
    (he : f P = f 0) (hk : k ∈ cInt) :
    pcf P g k = cfreq P k * pcf P f k := by
  have h : intervalIntegral 0 P (fun t => cchar P (-k) t * g t -
      cfreq P k * (cchar P (-k) t * f t)) = 0 := by
    rw [intervalIntegral_eq_sub (carrier k hf), cchar_period P (neg_mem hk), cchar_zero, he, sub_self]
    intro t ht
    rw [sub_eq_neg_add, ← neg_mul (cfreq P k), ← mul_assoc, ← cfreq_neg]
    exact (hasDerivAt_cchar P (-k) t).hasDerivWithinAt.mul (hd t ht)
  rw [intervalIntegral_sub (carrier k hg) ((NearlyInternalOn.const _).mul (carrier k hf)),
      intervalIntegral_const_mul (carrier k hf), sub_eq_zero] at h
  rw [pcf, pcf, h, mul_smul_comm]

open Classical in
theorem pcf_const (hP : P ≠ 0) (z : 𝓒) (hk : k ∈ cInt) :
    pcf P (fun _ => z) k = if k = 0 then z else 0 := by
  split
  next h => rw [h, pcf_zero, intervalIntegral_const, sub_zero, inv_smul_smul₀ hP]
  next h =>
    have H := pcf_deriv (P := P) (NearlyInternalOn.const z) (NearlyInternalOn.const 0)
      (fun t _ => (hasDerivAt_const t z).hasDerivWithinAt) rfl hk
    rw [← mul_eq_zero_iff_left (cfreq_ne_zero hP h), ← H]
    simp [pcf]

open Classical in
theorem pcf_cchar (hP : P ≠ 0) {m : 𝓡} (hm : m ∈ cInt) (hk : k ∈ cInt) :
    pcf P (cchar P m) k = if k = m then 1 else 0 := by
  simpa [pcf_const hP 1 (sub_mem hk hm), sub_eq_zero] using
    pcf_shift_freq P (fun _ => 1) m k

section
variable {F : 𝓡 → 𝓡 → 𝓒}

theorem pcf_intervalIntegral {a b : 𝓡}
    (hF : NearlyInternalOn (Function.uncurry F) (uIcc 0 P ×ˢ uIcc a b)) (k) :
    pcf P (fun x => intervalIntegral a b (F x)) k =
      intervalIntegral a b (fun t => pcf P (fun x => F x t) k) :=
  ((isNIFunctional_pcf P k).comm_intervalIntegral (f := fun t x => F x t) hF.swapPair).symm

theorem pcf_swap (h : NearlyInternal (Function.uncurry F)) (k l) :
    pcf P (fun t => pcf P (F t) l) k =
      pcf P (fun u => pcf P (fun t => F t u) k) l := by
  let g t u := cchar P (-l) u * F t u
  have n : NearlyInternalOn (Function.uncurry g) (uIcc 0 P ×ˢ uIcc 0 P) :=
    (NearlyInternalOn.cchar _ (.const _) NearlyInternalOn.id.snd).mul (h.mono (subset_univ _))
  refine ((isNIFunctional_pcf P k).smul
    (NearlyInternalOn.intervalIntegral_const n) P⁻¹).trans (congrArg (P⁻¹ • ·)
    ((pcf_intervalIntegral n k).trans (intervalIntegral_congr fun u _ => ?_)))
  exact pcf_cmul _ (h.after (NearlyInternalOn.id.prod (.const _))) _

end

theorem pcf_isum {P a b : 𝓡} {f : 𝓡 → 𝓡 → 𝓒}
    (hf : NearlyInternalOn (fun q : 𝓡 × 𝓡 => f q.1 q.2) (uIcc 0 P ×ˢ irange a b))
    (k : 𝓡) :
    pcf P (fun x => isum a b (f x)) k =
      isum a b (fun j => pcf P (fun x => f x j) k) := by
  exact ((isNIFunctional_pcf P k).comm_isum (f := fun j x => f x j) hf.swapPair).symm

/-- The indicated finite spectrum, with zero continuation outside. -/
theorem pcf_synthesis {a b k : 𝓡} {c : 𝓡 → 𝓒} (hP : P ≠ 0)
    (hc : NearlyInternalOn c (irange a b)) (hk : k ∈ cInt)
    (hs : k ∉ irange a b → c k = 0) :
    pcf P (fun x => isum a b (fun j => cchar P j x * c j)) k = c k := by
  classical
  have h j (hj : j ∈ irange a b) :
      pcf P (fun x => cchar P j x * c j) k = if j = k then c k else 0 := by
    rw [pcf_shift_freq P (fun _ => c j), pcf_const hP _ (sub_mem hk hj.1)]
    simp only [sub_eq_zero, eq_comm (a := k)]
    split
    · exact congrArg _ ‹j = k›
    · rfl
  rw [pcf_isum]
  · by_cases hk' : k ∈ irange a b
    · rw [isum_eq_single hk' (fun j hj ne => (h j hj).trans (ite_eq_right ne)),
        h k hk', ite_eq_left rfl]
    · rw [hs hk', ← isum_zero a b]
      exact isum_congr fun j hj => (h j hj).trans (ite_eq_right fun (he : j = k) => hk' (he ▸ hj))
  · exact (NearlyInternalOn.cchar P NearlyInternalOn.id.snd NearlyInternalOn.id.fst).mul
      (hc.comp NearlyInternalOn.id.snd (fun _ h => h.2))

/-! ### Fejér argument -/

private theorem lower_char (hP : 0 < P) {t : 𝓡} (ht : |t| ≤ P / 2) :
    ‖t‖ ≤ ‖cchar P 1 t - 1‖ * ‖P‖ := by
  have h2 : 0 < (2 : 𝓡) := zero_lt_two
  rw [← div_le_iff₀ (norm_pos_iff.mpr hP.ne'), cchar, mul_one,
    div_mul_eq_mul_div]
  have hx : |2 * cpi * t / P| ≤ cpi := by
    rw [abs_div, abs_mul, abs_of_pos hP, abs_of_pos two_mul_cpi_pos, div_le_iff₀ hP,
      mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' h2).mp ht) cpi_pos.le
  rw [norm_wave_sub_one hx, norm_argument]

private def block (P N t : 𝓡) : 𝓒 :=
  isum 1 N (fun j => cchar P j t)

private theorem block_ni (P N) : NearlyInternal (block P N) :=
  NearlyInternalOn.isum (NearlyInternalOn.cchar P NearlyInternalOn.id.snd NearlyInternalOn.id.fst)

private theorem block_periodic (P N) : Function.Periodic (block P N) P :=
  fun _ => isum_congr fun _ hj => cchar_periodic P hj.1 _

variable {N : 𝓡}

private theorem block_size (hN : N ∈ cInt) (h : 0 < N) :
    isize 1 N = N := by
  rw [isize_int (one_mem _) hN (by simpa using h.le), add_sub_cancel_right]

private theorem block_norm (hN : N ∈ cInt) (h : 0 < N) (t) :
    ‖block P N t‖ ≤ ‖N‖ := by
  simpa only [block, block_size hN h, mul_one] using
    norm_isum_bound (a := 1) (b := N)
      (NearlyInternalOn.cchar P NearlyInternalOn.id (NearlyInternalOn.const t))
      (fun _ _ => (norm_cchar ..).le)

private theorem pull_mul {a b : 𝓡} {f : 𝓡 → 𝓒} (hf : NearlyInternalOn f (irange a b)) (z : 𝓒) :
    isum a b (fun i => z * f i) = z * isum a b f :=
  isum_map hf ((NearlyInternalOn.const _).mul NearlyInternalOn.id) (mul_sub _)

private theorem block_width (hP : 0 < P) (N) {t} (ht : |t| ≤ P / 2) :
    ‖t‖ * ‖block P N t‖ ≤ ‖P‖ := by
  apply (mul_le_mul_of_nonneg_right (lower_char hP ht) (norm_nonneg _)).trans
  rw [mul_right_comm, ← norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  have hch (S : Set 𝓡) : NearlyInternalOn (fun j => cchar P j t) S :=
    NearlyInternalOn.cchar P NearlyInternalOn.id (NearlyInternalOn.const t)
  rw [block, ← pull_mul (hch _), isum_of_primitive (hch _)]
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp)
  · intro j _
    rw [add_comm, cchar_add_left, sub_mul, one_mul]

private theorem block_product_pcf (hg : NearlyInternal g) (P N k) :
    pcf P (fun t => block P N t * g t) k =
      isum 1 N (fun j => pcf P g (k - j)) := by
  have eq t :
      block P N t * g t = isum 1 N (fun j => cchar P j t * g t) := by
    rw [mul_comm, block, ← pull_mul
      (NearlyInternalOn.cchar P NearlyInternalOn.id (NearlyInternalOn.const t))]
    exact isum_congr fun _ _ => mul_comm ..
  simp only [eq]
  rw [pcf_isum]
  · exact isum_congr fun _ _ => pcf_shift_freq ..
  · exact (NearlyInternalOn.cchar P NearlyInternalOn.id.snd NearlyInternalOn.id.fst).mul
      (hg.after NearlyInternalOn.id.fst)

private theorem pcf_center_bound (hg : NearlyInternal g) (hp : Function.Periodic g P)
    (hP : 0 < P) {A : ℝ}
    (hb : ∀ t, |t| ≤ P / 2 → ‖t‖ * ‖g t‖ ≤ ‖P‖ * A)
    {k : 𝓡} (hk : k ∈ cInt) :
    ‖pcf P g k‖ ≤ A := by
  have hc : NearlyInternal (fun t => cchar P (-k) t * g t) :=
    (NearlyInternalOn.cchar P (NearlyInternalOn.const _) NearlyInternalOn.id).mul hg
  rw [pcf, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hP.ne'),
    ← intervalIntegral_period hc ((cchar_periodic P (neg_mem hk)).mul hp) (-(P / 2)),
    show -(P / 2) + P = P / 2 by rw [neg_add_eq_sub, sub_eq_of_eq_add (add_halves _).symm]]
  refine norm_intervalIntegral_le_of_center (hc.mono (subset_univ _)) 0 fun t ht => ?_
  rw [uIcc_of_le (neg_le_self (half_pos hP).le)] at ht
  simpa using hb t (abs_le.mpr ht)

private theorem exists_int_large (A : ℝ) : ∃ N ∈ cInt, 0 < N ∧ A ≤ ‖N‖ := by
  obtain ⟨N, hN, hp, e⟩ := exists_int_norm (max 1 A) (le_max_left ..)
  exact ⟨N, hN, hp, by rw [e]; exact le_max_right ..⟩

private theorem block_small (hg : NearlyInternal g) (hg0 : g 0 = 0) (hP : 0 < P)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N ∈ cInt, 0 < N ∧ ∀ t, |t| ≤ P / 2 →
      ‖block P N t‖ * ‖g t‖ ≤ ‖N‖ * ε := by
  have hc : ContinuousAt g 0 := (continuousOn_univ.mp hg.continuousOn).continuousAt
  obtain ⟨δ, hd, hb⟩ := Metric.continuousAt_iff.mp hc ε he
  obtain ⟨A, hA⟩ := (hg.mono (subset_univ (uIcc (-(P / 2)) (P / 2)))).interval_bounded
  obtain ⟨N, hN, hp, h⟩ := exists_int_large ((‖P‖ / δ * A) / ε)
  refine ⟨N, hN, hp, fun t ht => ?_⟩
  rcases lt_or_ge ‖t‖ δ with ht' | ht'
  · refine mul_le_mul (block_norm hN hp t) ?_ (norm_nonneg _) (norm_nonneg _)
    simpa [hg0] using (hb (x := t) (by simpa)).le
  · apply le_trans _ ((div_le_iff₀ he).mp h)
    refine mul_le_mul ?_ (hA t (Icc_subset_uIcc (abs_le.mp ht))) (norm_nonneg _)
      (div_nonneg (norm_nonneg _) hd.le)
    rw [le_div_iff₀' hd]
    exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans (block_width hP N ht)

/-- Pairing with the unnormalized Fejér kernel
(square the oscillatory block, modulate the result by `-(N+1)`). -/
private def receive (P N : 𝓡) (g : 𝓡 → 𝓒) :=
  pcf P (fun t => block P N t * (block P N t * g t)) (N + 1)

private theorem receive_sub (hf : NearlyInternal f) (hg : NearlyInternal g) (P N) :
    receive P N (fun t => f t - g t) = receive P N f - receive P N g := by
  simp only [receive, mul_sub]
  have h := block_ni P N
  exact pcf_sub ((h.mul (h.mul hf)).mono (subset_univ _))
    ((h.mul (h.mul hg)).mono (subset_univ _)) _

private theorem receive_const (hP : P ≠ 0) (hN : N ∈ cInt) (hp : 0 < N) (c) :
    receive P N (fun _ => c) = N • c := by
  classical
  rw [receive, block_product_pcf ((block_ni P N).mul (.const c)),
    ← show isum 1 N (fun _ => c) = N • c by rw [isum_const, block_size hN hp]]
  refine isum_congr fun j hj => ?_
  have hm : N + 1 - j ∈ irange 1 N :=
    ⟨sub_mem (add_mem hN (one_mem _)) hj.1, by simpa [le_sub_comm] using hj.2.2, by simp [hj.2.1]⟩
  rw [block_product_pcf (.const c), isum_eq_single hm, sub_self, pcf_const hP c (zero_mem _),
    ite_eq_left rfl]
  exact fun _ hl ne => (pcf_const hP c (sub_mem hm.1 hl.1)).trans
    (ite_eq_right (sub_ne_zero.mpr ne.symm))

private theorem receive_bound (hg : NearlyInternal g) {A : ℝ} (ha : 0 ≤ A)
    (s : Finset 𝓡)
    (h : ∀ k ∈ cInt, ∃ p ∈ s, max 1 ‖k - p‖ * ‖pcf P g k‖ ≤ A) (hN : N ∈ cInt) (hp : 0 < N) :
    ‖receive P N g‖ ≤ ‖N‖ * A := by
  have ni {f} (hf : NearlyInternal f) (k) :
    NearlyInternalOn (fun j => pcf P f (k - j)) (irange 1 N) :=
    (ni_pcf (hf.mono (subset_univ _))).after ((NearlyInternalOn.const k).sub .id)
  rw [receive, block_product_pcf ((block_ni P N).mul hg)]
  refine (norm_isum_bound (ni ((block_ni P N).mul hg) _) (M := A) (fun j hj => ?_)).trans_eq
    (by rw [block_size hN hp])
  rw [block_product_pcf hg]
  classical
  let b := N + 1 - j
  refine norm_isum_le_of_centers (ni hg b) (s.image (b - ·)) ha fun l hl => ?_
  obtain ⟨p, hp, h⟩ := h (b - l) (sub_mem (sub_mem (add_mem hN (one_mem _)) hj.1) hl.1)
  refine ⟨_, Finset.mem_image_of_mem _ hp, ?_⟩
  rw [norm_sub_rev, sub_right_comm]
  exact h

private theorem receive_small (hg : NearlyInternal g) (hg0 : g 0 = 0) (hp : Function.Periodic g P)
    (hP : 0 < P) {ε : ℝ} (he : 0 < ε) :
    ∃ N ∈ cInt, 0 < N ∧ ‖receive P N g‖ ≤ ‖N‖ * ε := by
  obtain ⟨N, hN, hpN, hb⟩ := block_small hg hg0 hP he
  refine ⟨N, hN, hpN, ?_⟩
  have hD := block_ni P N
  have hd := block_periodic P N
  refine pcf_center_bound (hD.mul (hD.mul hg)) (hd.mul (hd.mul hp)) hP
    (fun t ht => ?_) (add_mem hN (one_mem _))
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul (block_width hP N ht) (hb t ht)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Sharp estimate from harmonic decay of Fourier coefficients.

Apply a large Fejér kernel to `f` centered at `x`. It receives `f x` up to
an arbitrarily small error (`receive_const`, `receive_small`). On the other hand,
only a hyperfinite block of coefficients contributes, so the output is controlled
by their decay via `norm_isum_le_of_centers` (`receive_bound`). -/
theorem norm_le_of_pcf_decay (hf : NearlyInternal f) (hp : Function.Periodic f P)
    (hP : 0 < P) {A : ℝ} (s : Finset 𝓡)
    (h : ∀ k ∈ cInt, ∃ p ∈ s, max 1 ‖k - p‖ * ‖pcf P f k‖ ≤ A)
    (x) : ‖f x‖ ≤ A := by
  have ha : 0 ≤ A := by
    obtain ⟨_, _, e⟩ := h 0 (zero_mem _)
    exact le_trans (by positivity) e
  let d t := f x - f (x + t)
  have hn : NearlyInternal (fun t => f (x + t)) :=
    hf.after ((NearlyInternalOn.const x).add NearlyInternalOn.id)
  have hd : NearlyInternal d := (NearlyInternalOn.const _).sub hn
  have hd0 : d 0 = 0 := by simp only [d, add_zero, sub_self]
  have hdP : Function.Periodic d P := fun t => by simp only [d, ← add_assoc, hp _]
  refine le_of_forall_gt_imp_ge_of_dense fun ε he => ?_
  obtain ⟨N, hN, hpN, b⟩ := receive_small hd hd0 hdP hP (ha.trans_lt he)
  rw [receive_sub (.const _) hn] at b
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr hpN.ne'), ← norm_smul,
    ← receive_const hP.ne' hN hpN]
  refine um_pass b ((receive_bound hn ha s (fun k hk => ?_) hN hpN).trans
    (mul_le_mul_of_nonneg_left he.le (norm_nonneg _)))
  simpa [pcf_translate hf hp hk] using h k hk

theorem eq_zero_of_pcf (hf : NearlyInternal f) (hp : Function.Periodic f P) (hP : 0 < P)
    (hv : ∀ k ∈ cInt, pcf P f k = 0) (x : 𝓡) : f x = 0 := by
  refine norm_le_zero_iff.mp (norm_le_of_pcf_decay hf hp hP {0} (fun k hk => ?_) x)
  simp [hv k hk]

/-- A periodic nearly internal function is determined by its spectrum. -/
theorem eq_of_pcf (hf : NearlyInternal f) (hg : NearlyInternal g)
    (hpf : Function.Periodic f P) (hpg : Function.Periodic g P) (hP : 0 < P)
    (hc : ∀ k ∈ cInt, pcf P f k = pcf P g k) :
    f = g := by
  funext x
  refine sub_eq_zero.mp (eq_zero_of_pcf (hf.sub hg) (hpf.sub hpg) hP
    (fun k hk => ?_) x)
  rw [pcf_sub (hf.mono (subset_univ _)) (hg.mono (subset_univ _)), hc k hk, sub_self]

variable {a b : 𝓡}

/-- Inversion for spectrum in a hyperinteger interval. -/
theorem pcf_inversion (hf : NearlyInternal f) (hp : Function.Periodic f P) (hP : 0 < P)
    (hv : ∀ k ∈ cInt, k ∉ irange a b → pcf P f k = 0) (x : 𝓡) :
    isum a b (fun k => cchar P k x * pcf P f k) = f x := by
  have hc : NearlyInternal (pcf P f) := ni_pcf (hf.mono (subset_univ _))
  have hn : NearlyInternal (fun t => isum a b (fun k => cchar P k t * pcf P f k)) :=
    NearlyInternalOn.isum ((NearlyInternalOn.cchar P NearlyInternalOn.id.snd
      NearlyInternalOn.id.fst).mul (hc.after NearlyInternalOn.id.snd))
  refine congrFun (eq_of_pcf hn hf ?_ hp hP (fun k hk => ?_)) x
  · intro t
    exact isum_congr fun k hk => by rw [cchar_periodic P hk.1]
  · exact pcf_synthesis hP.ne' (hc.mono (subset_univ _)) hk (hv k hk)

theorem norm_le_of_pcf (hf : NearlyInternal f) (hp : Function.Periodic f P) (hP : 0 < P)
    (hv : ∀ k ∈ cInt, k ∉ irange a b → pcf P f k = 0)
    {B : ℝ} (hc : ∀ k ∈ irange a b, ‖pcf P f k‖ ≤ B) (x : 𝓡) :
    ‖f x‖ ≤ ‖isize a b‖ * B := by
  rw [← pcf_inversion hf hp hP hv x]
  refine norm_isum_bound ?_ (fun k hk => by simpa using hc k hk)
  exact (NearlyInternalOn.cchar P NearlyInternalOn.id (NearlyInternalOn.const _)).mul
    ((ni_pcf (hf.mono (subset_univ _))).mono (subset_univ _))

end AsymptoticField

end

end OAI.Analysis
