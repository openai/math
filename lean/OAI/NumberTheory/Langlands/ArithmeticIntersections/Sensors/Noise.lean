module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Residues
public import OAI.NumberTheory.Langlands.FinLaw.Map
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The auxiliary observable in the height proof

Replace y by q*y plus independent noise. We use a single (very large)
auxiliary split prime and only its first residue digit at all the places
above it. The noise gives residue witnesses both there and at the small
places. Since the noise can be taken of size O(q^(1/D)), no unit
balancing of the archimedean bounds is required here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open SensorSample _root_.NumberField Real Filter

variable {F : Type} [Field F] [NumberField F]
  {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
local notation "D" => Module.finrank ℚ F

def Moment (y : A → 𝓞 F) (d : (F →+* ℂ) → ℝ) : Prop :=
  ∀ σ, (FinLaw.unif A).expect (fun a =>
    posLog (‖σ (y a : F)‖ * exp (-d σ)) ^ 2) ≤ 1

def arch (d : (F →+* ℂ) → ℝ) : ℝ := (FinLaw.unif _).expect d

lemma Moment.house_le {y : A → 𝓞 F} {r : ℝ} (h : ∀ a, house (y a : F) ≤ exp r) :
    Moment y (fun _ => r) := by
  intro σ
  apply FinLaw.expect_le
  intro a _
  have h0 : ‖σ (y a : F)‖ ≤ exp r := (norm_embedding_le_house ..).trans (h a)
  rw [exp_neg, ← div_eq_mul_inv, (posLog_eq_zero_iff _).mpr ?_]
  · simp
  rwa [abs_of_nonneg (by positivity), div_le_one (exp_pos _)]

lemma Moment.pad {y : A → 𝓞 F} {d : (F →+* ℂ) → ℝ} {z : B → 𝓞 F}
    {q : ℕ} {C : ℝ} (hy : Moment y d) (hq : 0 < q) (hC : 0 ≤ C)
    (hz : ∀ σ : F →+* ℂ, ∀ b, ‖σ (z b : F)‖ ≤ exp (d σ) * q * C) :
    Moment (fun ab : A × B => (q : 𝓞 F) * y ab.1 + z ab.2)
      (fun σ => d σ + log q + log (1+C)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hC' : 0 < 1+C := by positivity
  intro σ
  rw [FinLaw.unif_prod, FinLaw.expect_prod]
  refine le_trans ?_ (hy σ)
  apply FinLaw.expect_mono
  intro a _
  apply FinLaw.expect_le
  intro b _
  refine pow_le_pow_left₀ posLog_nonneg ?_ _
  rw [posLog_eq_log_max_one (by positivity), posLog_eq_log_max_one (by positivity)]
  apply log_le_log (by positivity)
  refine max_le (le_max_left ..) ?_
  dsimp only
  rw [exp_neg, ←div_eq_mul_inv, div_le_iff₀ (exp_pos _), exp_add, exp_add, exp_log hq',
    exp_log hC', exp_neg, ← div_eq_mul_inv]
  let M := max 1 (‖σ (y a : F)‖ / exp (d σ))
  have hy' : ‖σ (y a : F)‖ ≤ M * exp (d σ) := (div_le_iff₀ (exp_pos _)).mp (le_max_right ..)
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_add, map_mul,
    map_natCast, map_natCast]
  calc
    _ ≤ _ := norm_add_le ..
    _ ≤ q * (M * exp (d σ)) + M * (exp (d σ)*q*C) := add_le_add
      (by rw [norm_mul, Complex.norm_natCast]; gcongr)
      ((hz _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..)))
    _ = _ := by unfold M; ring

section
omit [Finite A] [Nonempty A] [Finite B] [Nonempty B] [NumberField F]
/-- The observable contains a fair bit exchange. -/
def Bit (y : A → 𝓞 F) : Prop :=
  ∃ f : A → A, Function.Involutive f ∧ ∀ a, y a + 1 = y (f a) ∨ y (f a) + 1 = y a

def bitVal (b : Bool) : 𝓞 F := if b then 1 else 0

lemma bit_bitVal : Bit (bitVal (F := F)) := by
  use (!·)
  simp [Function.Involutive, Bool.forall_bool, bitVal]

lemma Bit.add (y : A → 𝓞 F) {z : B → 𝓞 F} (hz : Bit z) :
    Bit (fun ab : A × B => y ab.1 + z ab.2) := by
  obtain ⟨f,hf,h⟩ := hz
  exact ⟨fun ab => (ab.1,f ab.2), fun ab => Prod.ext rfl (hf _), fun ab => by
    simpa only [add_assoc, add_right_inj] using h ab.2⟩

end

lemma arch_const (c : ℝ) : arch (F := F) (fun _ => c) = c := FinLaw.expect_const ..

lemma arch_add (d : (F →+* ℂ) → ℝ) (c : ℝ) :
    arch (fun σ => d σ + c) = arch d + c := by
  simp [arch, FinLaw.expect_add]

private lemma eventually_small {d : (F →+* ℂ) → ℝ} (hd : 0 ≤ arch d) (σ : F →+* ℂ) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (1 / D : ℝ) ≤ exp (d σ) * q := by
  have hpos : 0 < D := Module.finrank_pos
  rcases eq_or_lt_of_le (show 1 ≤ D from hpos) with h|h
  · have hd0 : 0 ≤ d σ := by
      rw [show d = fun _ => d σ from
        funext fun τ => congrArg d (Fintype.card_le_one_iff.mp
          ((Embeddings.card ..).le.trans h.ge) τ σ), arch_const] at hd
      exact hd
    filter_upwards with q
    rw [← h, Nat.cast_one, div_one, rpow_one]
    exact le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr hd0)
  · have h' : (0 : ℝ) < 1 - 1 / D :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast h))
    filter_upwards [((tendsto_rpow_neg_atTop h').comp tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds (exp_pos (d σ))), eventually_gt_atTop 0] with q hq hp
    change (q : ℝ) ^ (-(1 - 1 / D : ℝ)) ≤ _ at hq
    rwa [neg_sub, rpow_sub (by positivity), rpow_one, div_le_iff₀ (by positivity)] at hq

variable (F)

/-- Single-field constant for the archimedean bound on auxiliary observables. -/
lemma noise :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset (FinPlace F)) (m : FinPlace F → ℕ)
      (d : (F →+* ℂ) → ℝ), 0 ≤ arch d →
      ∀ᶠ q : ℕ in atTop, ∀ t : Finset (FinPlace F),
        t.card ≤ Module.finrank ℚ F → (∀ w ∈ t, w.q = q) →
        ∃ (A : Lab finiteKit) (z : A → 𝓞 F),
          Bit z ∧
          (∀ w ∈ s, UniformMod z w (m w)) ∧
          (∀ w ∈ t, UniformMod z w 1) ∧
          ∀ σ : F →+* ℂ, ∀ a, ‖σ (z a : F)‖ ≤ exp (d σ) * q * C := by
  obtain ⟨H,hH,h⟩ := exists_residues F
  refine ⟨1 + D*H, by positivity, fun s m d hd => ?_⟩
  obtain ⟨A,y,hy,-⟩ := h s m
  have he : ∀ᶠ q : ℕ in atTop, ∀ σ : F →+* ℂ, ∀ a, ‖σ (y a : F)‖ + 1 ≤ exp (d σ) * q :=
    eventually_all.mpr fun σ => eventually_all.mpr fun a =>
      (tendsto_natCast_atTop_atTop.const_mul_atTop (exp_pos _)).eventually (eventually_ge_atTop _)
  filter_upwards [he, eventually_all.mpr (eventually_small hd)] with q h1 h2
  intro t hcard hq
  obtain ⟨B,x,hx,hb⟩ := h t fun _ => 1
  let f (ab : A × B) := y ab.1 + x ab.2
  refine ⟨(A.prod B).prod (Lab.ofFinite Bool), _, bit_bitVal.add f,
    fun w hw => ((hy w hw).add x).add bitVal,
    fun w hw => ((hx w hw).add' y).add bitVal, ?_⟩
  rintro σ ⟨⟨a,b⟩,i⟩
  have hxb : ‖σ (x b : F)‖ ≤ H * (D * (exp (d σ) * q)) := by
    refine ((norm_embedding_le_house ..).trans (hb b)).trans
      (mul_le_mul_of_nonneg_left ?_ hH.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (t.card : ℝ) ≤ D by exact_mod_cast hcard)
      (by positivity))
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun w hw => by rw [hq w hw, Nat.cast_one]; exact h2 σ
  change ‖σ ↑(y a + x b + (bitVal i : 𝓞 F))‖ ≤ _
  have hi : ‖σ (bitVal (F := F) i : F)‖ ≤ 1 := by cases i <;> simp [bitVal]
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_add, map_add, map_add]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) hi).trans ?_)
  linarith [h1 σ a]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
