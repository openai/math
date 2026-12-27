module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse

/-!
# Moment and frequency selection for impulses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Filter Module Function
open Weight (wt)
open scoped Topology

section

/-- The q-weight moment functional. -/
def moment (q : ℕ) : (ℕ → ℂ) →ₗ[ℂ] ℂ :=
  listen (fun z => wt q z)

variable (q : ℕ) {p r : ℂ → Prop} {f g : ℕ → ℂ} {z : ℂ}

theorem Tone.moment_eq (h : Tone z f) : moment q f = wt q z * f 0 :=
  h.listen_eq _

theorem moment_add (f g : ℕ → ℂ) :
    moment q (fun n => f n + g n) = moment q f + moment q g :=
  map_add ..

theorem moment_mul (a : ℂ) (f : ℕ → ℂ) :
    moment q (fun n => a * f n) = a * moment q f :=
  map_smul _ a _

@[simp] theorem moment_const (a : ℂ) : moment q (fun _ => a) = 0 := by
  rw [(Tone.const a).moment_eq]; simp

theorem Wave.leibniz (h : Wave p f) (k : Wave r g) :
    moment q (fun n => f n * g n) = f 0 * moment q g + g 0 * moment q f := by
  induction h with
  | zero => simp
  | add _ _ a b => simp only [add_mul, moment_add, a, b]; ring
  | @tone z f hz _ hf =>
    induction k with
    | zero => simp
    | add _ _ a b => simp only [mul_add, moment_add, a, b]; ring
    | @tone w g hw _ hg =>
      change moment q (f*g) = _
      rw [(hf.mul hg).moment_eq, hf.moment_eq, hg.moment_eq, Weight.wt_mul q hz hw,
        Complex.ofReal_add, Pi.mul_apply]
      ring

theorem Wave.moment_dilate (h : Wave p f) (d : ℕ) :
    moment q (fun n => f (d*n)) = d * moment q f := by
  induction h with
  | zero => simp
  | add _ _ a b => rw [moment_add, moment_add, a, b, mul_add]
  | tone _ _ hf =>
    rw [(hf.dilate d).moment_eq, hf.moment_eq, Weight.wt_pow, mul_zero]
    push_cast
    ring

end

namespace Impulse

/-- An impulse whose effect is taking weight moment along powers of `y`.
Pass to increasingly divisible powers to stay near the identity. -/
theorem exists_moment (q : ℕ) (y : GalAbs ℚ) :
    ∃ t : Impulse, ∀ f, Wave (fun _ => True) (fun n => f (y^n)) →
      t.apply f = moment q (fun n => f (y^n)) := by
  let S : (GalAbs ℚ → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun f d := (d.factorial : ℂ)⁻¹ * moment q (fun n => f ((y ^ d.factorial)^n))
      map_add' _ _ := by ext; simp [moment_add, mul_add]
      map_smul' _ _ := by ext; simp [moment_mul]; ring }
  refine ⟨⟨mean atTop ∘ₗ S, ⟨?_, ?_⟩⟩, ?_⟩
  · intro f g h
    apply mean_congr
    filter_upwards [(tendsto_factorial y).eventually (smaller_powers h)] with d he
    simp [S, he]
  · intro f g hf hg
    change mean atTop (S _) = f 1 • mean atTop (S g) + g 1 • mean atTop (S f)
    rw [← map_smul, ← map_smul (mean _), ← map_add]
    apply mean_congr
    filter_upwards [(tendsto_factorial y).eventually hf,
      (tendsto_factorial y).eventually hg] with d h k
    simp [S, h.leibniz q k]; ring
  · intro f h
    apply mean_eq
    filter_upwards with d
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, ← pow_mul]
    rw [h.moment_dilate, inv_mul_cancel_left₀]
    exact_mod_cast d.factorial_ne_zero

variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {r : GalAbs ℚ → End ℂ M} {H : Subgroup (GalAbs ℚ)}

/-- No weight zero: some impulse acts invertibly. -/
theorem exists_injective (q : ℕ) {y} (hr : RepOn r H) (hy : y ∈ H)
    (weight : ∀ z, (r y).HasEigenvalue z → wt q z ≠ 0) :
    ∃ t : Impulse, Injective (kick r t) := by
  obtain ⟨t, ht⟩ := exists_moment q y
  have gen {z x} (h : x ∈ (r y).maxGenEigenspace z) :
      kick r t x = (wt q z : ℂ) • x := by
    apply test_rows
    intro e
    have a := ht (fun g => e (r g x))
    simp only [hr.pow hy] at a
    rw [row_kick, a (wave_pow (hr.injective hy) e x).any, (tone_pow _ _ h).moment_eq]
    simp
  refine ⟨t, LinearMap.injective_iff_surjective.mpr ?_⟩
  intro x
  induction x using genInduction (r y) with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ a b =>
    obtain ⟨x, rfl⟩ := a
    obtain ⟨w, rfl⟩ := b
    exact ⟨x+w, map_add ..⟩
  | gen z hz x hx =>
    refine ⟨(wt q z : ℂ)⁻¹ • x, ?_⟩
    rw [map_smul, gen hx, inv_smul_smul₀]
    exact_mod_cast weight z hz

/-- Select weights under conjugation. -/
def trim (t : Impulse) (q : ℕ) (keep : ℝ → Prop) (x : GalAbs ℚ) : Impulse :=
  collect (listen ({z | keep (wt q z)}.indicator (fun _ => 1))) (fun n => t.turn (x^n))

section

variable (t : Impulse) (q : ℕ) (keep : ℝ → Prop)
  (ho : ∀ᶠ y in 𝓝 1, y ∈ H) (hr : RepOn r H) {x : GalAbs ℚ} (hx : x ∈ H)

include ho hr hx

theorem row_trim (e : M →ₗ[ℂ] ℂ) (v) :
    e (kick r (t.trim q keep x) v) =
      listen ({z | keep (wt q z)}.indicator (fun _ => 1))
        (fun n => e ((r x ^ n) (kick r t ((r x⁻¹ ^ n) v)))) := by
  rw [trim, row_collect]
  congr 1
  funext n
  rw [kick_turn _ _ ho hr (H.pow_mem hx n), ← inv_pow, hr.pow hx, hr.pow (H.inv_mem hx)]

/-- Avoidance by weight differences implies zero action. -/
theorem trim_avoid (h : ∀ z w, (r x).HasEigenvalue z → (r x).HasEigenvalue w →
    ¬ keep (wt q z - wt q w)) :
    kick r (t.trim q keep x) = 0 := by
  apply LinearMap.ext
  intro v
  apply test_rows
  intro e
  rw [row_trim _ _ _ ho hr hx, LinearMap.zero_apply, map_zero]
  have a : Wave (fun z => ¬ keep (wt q z))
      (fun n => e ((r x ^ n) (kick r t ((r x⁻¹ ^ n) v)))) := by
    apply wave_bridge (hr.injective hx) (hr.injective (H.inv_mem hx))
    intro z w hz hw
    obtain ⟨hn, hwi⟩ := eigen_inv (hr.cancel hx) hw
    rw [Weight.wt_mul q (eigen_ne_zero (hr.injective hx) hz) hn]
    simpa [Weight.wt_inv] using h z w⁻¹ hz hwi
  rw [a.listen_eq (c := 0), zero_mul]
  intro z _ hz
  exact Set.indicator_of_notMem (show z ∉ {z | keep (wt q z)} from hz) _

end

end Impulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
