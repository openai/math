module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basic estimates for subexponential growth

Closure rules (products, domination), compact uniformization from local hypotheses,
and useful extraction of decay bounds after multiplication by a decaying exponential.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Asymptotics
open scoped Topology

variable {I J E F X : Type*}

section Basic
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {l : Filter I} {t : I → ℝ}
  {v : I → E} {w : I → F}

theorem slow_iff : Slow l t v ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ i in l, ‖v i‖ ≤ C * Real.exp (ε * |t i|) := by
  simp_rw [Slow, isBigO_iff, Real.norm_of_nonneg (Real.exp_nonneg _)]

theorem Slow.bound (hv : Slow l t v) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖v i‖ ≤ C * Real.exp (ε * |t i|) :=
  slow_iff.mp hv ε hε

theorem slow_iff' : Slow l t v ↔
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ᶠ i in l, ‖v i‖ ≤ C * Real.exp (ε * |t i|) := by
  simp_rw [Slow, isBigO_iff', Real.norm_of_nonneg (Real.exp_nonneg _)]

theorem slow_principal_iff {s : Set I} : Slow (𝓟 s) t v ↔
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ i ∈ s, ‖v i‖ ≤ C * Real.exp (ε * |t i|) := by
  simp_rw [slow_iff', eventually_principal]

theorem slow_time : Slow l t t := by
  rw [slow_iff]
  intro ε hε
  refine ⟨ε⁻¹, Eventually.of_forall fun i => ?_⟩
  rw [Real.norm_eq_abs, le_inv_mul_iff₀ hε]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem Slow.of_isBigO (hv : Slow l t v) (hw : w =O[l] v) : Slow l t w :=
  fun ε h => hw.trans (hv ε h)

theorem Slow.of_le (hv : Slow l t v) (hw : ∀ᶠ i in l, ‖w i‖ ≤ ‖v i‖) : Slow l t w :=
  hv.of_isBigO (.of_bound 1 (by simpa only [one_mul]))

theorem Slow.of_le_real {g : I → ℝ} (hg : Slow l t g)
    (hw : ∀ᶠ i in l, ‖w i‖ ≤ g i) : Slow l t w :=
  hg.of_le (hw.mono fun _ h => h.trans (le_abs_self _))

theorem Slow.congr (hv : Slow l t v) {w : I → E} (hw : v =ᶠ[l] w) : Slow l t w :=
  fun ε h => (hv ε h).congr' hw .rfl

theorem Slow.mono (hv : Slow l t v) {m : Filter I} (hm : m ≤ l) : Slow m t v :=
  fun ε h => (hv ε h).mono hm

theorem Slow.comp (hv : Slow l t v) {m : Filter J} {r : J → I} (hr : Tendsto r m l) :
    Slow m (fun j => t (r j)) (fun j => v (r j)) :=
  fun ε h => (hv ε h).comp_tendsto hr

theorem Slow.time_le (hv : Slow l t v) {s : I → ℝ} {A B : ℝ} (hA : 0 < A)
    (hst : ∀ᶠ i in l, |t i| ≤ A * |s i| + B) : Slow l s v := by
  intro ε hε
  have h := div_pos hε hA
  refine (hv _ h).trans (.of_bound (Real.exp (ε / A * B)) ?_)
  filter_upwards [hst] with i hi
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _),
    mul_comm (Real.exp _), ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ ε / A * (A * |s i| + B) := mul_le_mul_of_nonneg_left hi h.le
    _ = _ := by rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hA.ne']

theorem Slow.of_bound {C : ℝ} (hv : ∀ᶠ i in l, ‖v i‖ ≤ C) : Slow l t v :=
  fun ε h => ((isBigO_one_iff ℝ).mpr ⟨C, hv⟩).trans <| isBigO_of_le _ fun i => by
    rw [norm_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.one_le_exp (mul_nonneg h.le (abs_nonneg _))

theorem slow_const (a : E) : Slow l t (fun _ => a) :=
  .of_bound (Eventually.of_forall fun _ => le_refl ‖a‖)

theorem Slow.of_tendsto {a : E} (hv : Tendsto v l (𝓝 a)) : Slow l t v :=
  (slow_const (1 : ℝ)).of_isBigO (hv.isBigO_one _)

theorem Slow.norm (hv : Slow l t v) : Slow l t (fun i => ‖v i‖) :=
  fun ε h => (hv ε h).norm_left

theorem Slow.neg (hv : Slow l t v) : Slow l t (fun i => -v i) :=
  fun ε h => (hv ε h).neg_left

theorem Slow.add {u : I → E} (hv : Slow l t v) (hu : Slow l t u) :
    Slow l t (fun i => v i + u i) :=
  fun ε h => (hv ε h).add (hu ε h)

theorem Slow.sub {u : I → E} (hv : Slow l t v) (hu : Slow l t u) :
    Slow l t (fun i => v i - u i) :=
  fun ε h => (hv ε h).sub (hu ε h)

theorem Slow.prodMk (hv : Slow l t v) (hw : Slow l t w) :
    Slow l t (fun i => (v i, w i)) :=
  fun ε h => (hv ε h).prod_left (hw ε h)

theorem slow_sum {f : J → I → E} {s : Finset J} (hf : ∀ j ∈ s, Slow l t (f j)) :
    Slow l t (fun i => ∑ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact slow_const _
  | @insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]
    exact (hf _ (Finset.mem_insert_self ..)).add <| ih fun _ hj =>
      hf _ (Finset.mem_insert_of_mem hj)

theorem slow_pi_iff [Fintype J] {G : J → Type*} [∀ j, SeminormedAddCommGroup (G j)]
    {f : I → (j : J) → G j} : Slow l t f ↔ ∀ j, Slow l t (fun i => f i j) :=
  ⟨fun h j ε hε => isBigO_pi.mp (h ε hε) j,
    fun h ε hε => isBigO_pi.mpr fun j => h j ε hε⟩

variable {R : Type*} [SeminormedRing R]

theorem Slow.mul {f g : I → R} (hf : Slow l t f) (hg : Slow l t g) :
    Slow l t (fun i => f i * g i) := by
  intro ε h
  simpa only [← Real.exp_add, ← add_mul, add_halves] using
    (hf _ (half_pos h)).mul (hg _ (half_pos h))

theorem Slow.pow {f : I → R} (hf : Slow l t f) (n : ℕ) :
    Slow l t (fun i => f i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact slow_const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem Slow.smul [Module R E] [IsBoundedSMul R E] {f : I → R}
    (hf : Slow l t f) (hv : Slow l t v) : Slow l t (fun i => f i • v i) :=
  (hf.norm.mul hv.norm).of_le_real <| Eventually.of_forall fun _ => norm_smul_le ..

theorem Slow.le_exp (hv : Slow l t v) (ht : Tendsto (fun i => |t i|) l atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ‖v i‖ ≤ Real.exp (ε * |t i|) := by
  obtain ⟨C, h⟩ := hv.bound (half_pos hε)
  have h' := (Real.tendsto_exp_atTop.comp
    (ht.const_mul_atTop (half_pos hε))).eventually (eventually_ge_atTop C)
  filter_upwards [h, h'] with i hi hi'
  refine hi.trans ?_
  calc
    _ ≤ Real.exp (ε / 2 * |t i|) * Real.exp (ε / 2 * |t i|) :=
      mul_le_mul_of_nonneg_right hi' (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← add_mul, add_halves]

theorem Slow.decay [NormedSpace ℝ E] (hv : Slow l t v)
    (ht : Tendsto (fun i => |t i|) l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Real.exp (-(ε * |t i|)) • v i) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (half_pos hε)))
  filter_upwards [hv.le_exp ht (half_pos hε)] with i hi
  simp only [Function.comp_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hi (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem slow_nat_iff {n : I → ℕ} :
    Slow l (fun i => n i) v ↔ ∀ r : ℝ, 1 < r → v =O[l] fun i => r ^ n i := by
  constructor
  · intro h r hr
    have h' := h _ (Real.log_pos hr)
    simpa only [Nat.abs_cast, mul_comm (Real.log _), Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans hr)] using h'
  · intro h ε hε
    simpa only [Nat.abs_cast, mul_comm ε, Real.exp_nat_mul] using h _ (Real.one_lt_exp_iff.mpr hε)

variable [TopologicalSpace X] {K : Set X}

theorem isBigO_prod_nhdsSet {f : I × X → E} {g : I × X → F}
    (hK : IsCompact K) (h : ∀ x ∈ K, f =O[l ×ˢ 𝓝 x] g) :
    f =O[l ×ˢ 𝓝ˢ K] g := by
  refine hK.induction_on (p := fun S => f =O[l ×ˢ 𝓝ˢ S] g) ?_ ?_ ?_ ?_
  · rw [nhdsSet_empty, prod_bot]; exact isBigO_bot ..
  · intro S T hST hT
    exact hT.mono (prod_mono le_rfl (nhdsSet_mono hST))
  · intro S T hS hT
    rw [nhdsSet_union, prod_sup]
    exact hS.sup hT
  · intro x hx
    obtain ⟨C, hC⟩ := isBigO_iff.mp (h x hx)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp hC
    exact ⟨interior v, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hv),
      .of_bound C (mem_prod_iff.mpr ⟨u, hu, v, subset_interior_iff_mem_nhdsSet.mp
        (Set.Subset.refl _), huv⟩)⟩

theorem Slow.compact {f : I × X → E} {t : I × X → ℝ} (hK : IsCompact K)
    (h : ∀ x ∈ K, Slow (l ×ˢ 𝓝 x) t f) : Slow (l ×ˢ 𝓝ˢ K) t f :=
  fun ε he => isBigO_prod_nhdsSet hK fun x hx => h x hx ε he

end Basic

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter I} {t : I → ℝ} {f : I → E → F}

/-- The local growth estimates hold uniformly on compact sets. -/
theorem SlowCAt.compact {K : Set E} (hK : IsCompact K)
    (h : ∀ x ∈ K, SlowCAt l t f x) (j : ℕ) :
    Slow (l ×ˢ 𝓝ˢ K) (fun p => t p.1)
      (fun p => iteratedFDeriv ℝ j (f p.1) p.2) :=
  Slow.compact hK fun x hx => (h x hx).jet j
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
