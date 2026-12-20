module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Base

/-!
# Radix powers

Integer approximations additive eventually on each fixed finite list of inputs.
Applied to scalar shifts in the positive lattice and to radix powers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tape
open Filter Topology

namespace Approx

def basis := Module.Free.chooseBasis ℚ ℝ

def round (x : ℝ) (i : ℕ) : ℝ := (⌊x * (i+1 : ℕ)⌋ : ℝ) / (i+1 : ℕ)

def lin (i : ℕ) : ℝ →ₗ[ℚ] ℝ := basis.constr ℚ fun j => round (basis j) i

lemma lin_basis (i : ℕ) (j) : lin i (basis j) = round (basis j) i :=
  basis.constr_basis ..

lemma tendsto_round (x : ℝ) : Tendsto (round x) limFilter (𝓝 x) := by
  have h : Tendsto (fun i : ℕ => ((i+1 : ℕ) : ℝ)) limFilter atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).mono_left limFilter_le
  have ha : Tendsto (fun i => x - 1 / ((i+1 : ℕ) : ℝ)) limFilter (𝓝 x) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds
  · intro i
    have hp : 0 < ((i+1 : ℕ) : ℝ) := by positivity
    unfold round
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact fun _ => (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

lemma tendsto_lin (x : ℝ) : Tendsto (fun i => lin i x) limFilter (𝓝 x) := by
  have hx : x ∈ Submodule.span ℚ (Set.range basis) := by rw [basis.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simpa only [lin_basis] using tendsto_round (basis j)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul a x _ hx => simpa only [map_smul] using hx.const_smul a

/-- Integral eventually even multiplied by fixed rational. -/
lemma eventually_integer (x : ℝ) :
    ∀ q : ℚ, ∀ᶠ i in limFilter, ∃ z : ℤ, lin i (q • x) * n i = (z : ℝ) := by
  have hx : x ∈ Submodule.span ℚ (Set.range basis) := by rw [basis.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    intro q
    have hnum : (q.num : ℝ) = q.den * (q : ℝ) := by exact_mod_cast (Rat.den_mul_eq_num q).symm
    filter_upwards [(eventually_ge_atTop q.den).filter_mono limFilter_le] with i hi
    obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos hi
    refine ⟨q.num * ⌊basis j * (i+1 : ℕ)⌋ * k, ?_⟩
    rw [map_smul, lin_basis, Rat.smul_def, round, n, Nat.factorial_succ, hk]
    push_cast
    rw [hnum]
    field_simp
  | zero =>
    intro q
    exact Eventually.of_forall fun i => ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro q
    filter_upwards [hx q, hy q] with i hi hi'
    obtain ⟨z, hz⟩ := hi
    obtain ⟨w, hw⟩ := hi'
    exact ⟨z + w, by rw [smul_add, map_add, add_mul, hz, hw, Int.cast_add]⟩
  | smul a x _ hx =>
    intro q
    simpa only [← mul_smul] using hx (q*a)

def val (x : ℝ) (i : ℕ) : ℕ := ⌊lin i x * n i⌋.toNat

lemma val_zero (i) : val 0 i = 0 := by simp [val]

lemma val_eq {x : ℝ} (hx : 0 ≤ x) :
    ∀ᶠ i in limFilter, (val x i : ℝ) = lin i x * n i := by
  obtain rfl | hpos := hx.eq_or_lt
  · simp [val_zero]
  filter_upwards [eventually_integer x 1, (tendsto_lin x).eventually (le_mem_nhds hpos)] with i h hi
  obtain ⟨z, hz⟩ := h
  rw [one_smul] at hz
  have hz0 : (0 : ℝ) ≤ z := hz ▸ mul_nonneg hi (n_pos_real i).le
  rw [val, hz, Int.floor_intCast]
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast hz0)

end Approx

variable (p : Nat.Primes) {s t : ℝ}

/-- Natural exponent with log-rate `t` (clamped at 0). -/
def radixExp (t : ℝ) := Approx.val (max t 0 / lg p)

lemma radixExp_zero (i) : radixExp p 0 i = 0 := by simp [radixExp, Approx.val_zero]

lemma eventually_radixExp_add (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᶠ i in limFilter, radixExp p (s + t) i = radixExp p s i + radixExp p t i := by
  simp only [radixExp, max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), add_div]
  have a := div_nonneg hs (lg_pos p).le
  have b := div_nonneg ht (lg_pos p).le
  filter_upwards [Approx.val_eq a, Approx.val_eq b, Approx.val_eq (add_nonneg a b)]
    with i h h' h''
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, h, h', h'', map_add, add_mul]

lemma eventually_radixExp_le (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᶠ i in limFilter, radixExp p s i ≤ radixExp p t i := by
  filter_upwards [eventually_radixExp_add p hs (sub_nonneg.mpr hst)] with i hi
  rw [add_sub_cancel] at hi
  exact hi ▸ Nat.le_add_right _ _

lemma tendsto_radixExp' (t : ℝ) :
    Tendsto (fun i => (radixExp p t i : ℝ) / n i) limFilter (𝓝 (max t 0 / lg p)) := by
  refine (Approx.tendsto_lin _).congr' ?_
  filter_upwards [Approx.val_eq (div_nonneg (le_max_right t 0) (lg_pos p).le)] with i hi
  rw [radixExp, hi, mul_div_cancel_right₀ _ (n_pos_real i).ne']

lemma tendsto_radixExp (ht : 0 ≤ t) :
    Tendsto (fun i => (radixExp p t i : ℝ) / n i) limFilter (𝓝 (t / lg p)) :=
  by simpa only [max_eq_left ht] using tendsto_radixExp' p t

lemma tendsto_radix (t : ℝ) :
    Tendsto (fun i => Real.log (↑((p : ℕ) ^ radixExp p t i)) / n i)
      limFilter (𝓝 (max t 0)) := by
  have h := (tendsto_radixExp' p t).mul_const (lg p)
  rw [div_mul_cancel₀ _ (lg_pos p).ne'] at h
  simpa only [Nat.cast_pow, Real.log_pow, div_mul_eq_mul_div, lg] using h

/-- Tape modulus `p^t`, using rounded exponent. -/
def radix (t : ℝ) : Modulus where
  val i := (p : ℕ) ^ radixExp p t i
  pos _ := pow_pos p.prop.pos _
  bd := ⟨_, (tendsto_radix p t).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma width_radix (ht : 0 ≤ t) : (radix p t).width = t :=
  (tendsto_nhds_unique (radix p t).tendsto_width (tendsto_radix p t)).trans (max_eq_left ht)

lemma radix_val (t : ℝ) (i) : (radix p t).val i = (p : ℕ) ^ radixExp p t i := rfl

lemma radix_zero (i) : (radix p 0).val i = 1 := by rw [radix_val, radixExp_zero, pow_zero]

lemma eventually_radix_add (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᶠ i in limFilter, (radix p (s + t)).val i = (radix p s).val i * (radix p t).val i := by
  filter_upwards [eventually_radixExp_add p hs ht] with i hi
  simp only [radix_val, hi, pow_add]

lemma eventually_radix_dvd (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᶠ i in limFilter, (radix p s).val i ∣ (radix p t).val i :=
  (eventually_radixExp_le p hs hst).mono fun _ h => pow_dvd_pow _ h

lemma coprime_radix {p q : Nat.Primes} (h : p ≠ q) (s t : ℝ) (i) :
    Nat.Coprime ((radix p s).val i) ((radix q t).val i) :=
  ((Nat.coprime_primes p.prop q.prop).mpr (fun e => h (Subtype.ext e))).pow _ _

end OAI.NumberTheory.BSD.RADCOM.Tape
