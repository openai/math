module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Base
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Vanishing orders and pivot tests
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open scoped RealInnerProductSpace
open Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {α β x : V} {A : Set (Finset V)}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V} {g : V ≃ₗᵢ[ℝ] V}
variable {y z v : V} {s : ℝ}
open Filter Topology
open scoped Real

def Van (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => f t / t ^ n) (𝓝[>] 0) (𝓝 c)

section

variable {f g : ℝ → ℝ} {n m : ℕ}

lemma Van.mul (h : Van f n) (k : Van g m) : Van (fun t => f t * g t) (n + m) := by
  obtain ⟨a, ha, ta⟩ := h
  obtain ⟨b, hb, tb⟩ := k
  refine ⟨_, mul_pos ha hb, ?_⟩
  simpa only [pow_add, div_mul_div_comm] using ta.mul tb

lemma van_zero (cf : ContinuousAt f 0) (p : 0 < f 0) : Van f 0 :=
  ⟨_, p, by simpa using cf.tendsto.mono_left nhdsWithin_le_nhds⟩

lemma van_prod {I : Type*} (s : Finset I) (f : I → ℝ → ℝ) (n : I → ℕ)
    (h : ∀ i ∈ s, Van (f i) (n i)) :
    Van (fun t => ∏ i ∈ s, f i t) (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact van_zero continuousAt_const zero_lt_one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h _ (by simp)).mul (ih (fun j e => h _ (by simp [e])))

lemma Van.eventually_pos (h : Van f n) : ∀ᶠ t in 𝓝[>] 0, 0 < f t := by
  obtain ⟨c, hc, tc⟩ := h
  filter_upwards [self_mem_nhdsWithin, tc.eventually (lt_mem_nhds hc)] with t ht ht'
  exact (div_pos_iff_of_pos_right (pow_pos ht n)).mp ht'

lemma Van.lesser (h : Van f n) (lt : m < n) :
    Tendsto (fun t => f t / t ^ m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, _, tc⟩ := h
  have tw := (tendsto_id (α := ℝ) (x := 𝓝 0)).pow (n - m)
  rw [zero_pow (by omega)] at tw
  have q := tc.mul (tw.mono_left nhdsWithin_le_nhds)
  rw [mul_zero] at q
  refine q.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change _ * t ^ _ = _
  rw [pow_sub₀ _ ht.ne' lt.le]
  field_simp

end

lemma chord_nonneg (a : ℝ) : 0 ≤ chord a := norm_nonneg _

lemma chord_zero (a : ℝ) :
    chord a = 0 ↔ ∃ k : ℤ, a = k * (2 * π) := by
  rw [chord, norm_eq_zero, sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
  refine exists_congr (fun k => ?_)
  rw [mul_comm Complex.I, ← mul_assoc,
    mul_left_inj' Complex.I_ne_zero]
  norm_cast

@[simp] lemma chord_zero_zero : chord 0 = 0 := by simp [chord]

lemma chord_add {a : ℝ} (h : chord a = 0) (b : ℝ) : chord (a + b) = chord b := by
  rw [chord, norm_eq_zero, sub_eq_zero] at h
  rw [chord, Complex.ofReal_add, mul_add, Complex.exp_add, ← h, one_mul, chord]

lemma chord_neg (a : ℝ) : chord (-a) = chord a := by
  rw [chord, chord, ← Complex.norm_conj (1 - Complex.exp (Complex.I * (a : ℂ)))]
  simp [← Complex.exp_conj]

lemma chord_close {a : ℝ} (h : a ≠ 0) (lt : |a| < 2 * π) : chord a ≠ 0 := by
  intro hz
  obtain ⟨k, rfl⟩ := (chord_zero _).mp hz
  have nk : k ≠ 0 := by rintro rfl; simp at h
  have q : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast show (1 : ℤ) ≤ |k| by have := abs_pos.mpr nk; omega
  rw [abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at lt
  exact lt.not_ge (le_mul_of_one_le_left (by positivity) q)

lemma chord_cont : Continuous chord := by unfold chord; fun_prop

lemma chord_van {n : ℕ} {a b : ℝ} (hn : n ≠ 0) (hb : b ≠ 0) :
    Van (fun t => chord (a + b * t ^ n)) (if chord a = 0 then n else 0) := by
  split
  next h =>
    simp only [chord_add h]
    have d : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (↑(b * y) : ℂ)))
        (Complex.I * b) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul b).ofReal_comp.const_mul Complex.I).cexp
    refine ⟨‖Complex.I * b‖, by simp [hb], ?_⟩
    have p : Tendsto (fun t : ℝ => t ^ n) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · simpa [hn] using (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto.pow n
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact (pow_pos ht _).ne'
    refine (((hasDerivAt_iff_tendsto_slope_zero.mp d).norm).comp p).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Function.comp_apply, chord, norm_smul, norm_sub_rev, div_eq_inv_mul,
      norm_inv, Real.norm_of_nonneg (pow_pos ht n).le]
    simp
  next h =>
    refine van_zero (chord_cont.continuousAt.comp (by fun_prop)) ?_
    simpa [hn] using (chord_nonneg a).lt_of_ne (Ne.symm h)

lemma density_nonneg (S : Finset V) (x : V) : 0 ≤ density S x :=
  Finset.prod_nonneg (fun _ _ => chord_nonneg _)

lemma density_van (h : ∀ α ∈ S, ⟪α, y⟫ ≠ 0) (x : V) :
    Van (fun t => density S ((2 * π) • x + t • y)) (contact x S) := by
  simp only [contact, Finset.card_filter]
  apply van_prod S
  intro α ha
  rw [show (∃ z : ℤ, ⟪α, x⟫ = z) ↔ chord (2 * π * ⟪α, x⟫) = 0 from by
    rw [chord_zero]
    refine exists_congr fun z => ?_
    rw [mul_comm, mul_left_inj' (by positivity)]]
  simpa [inner_add_right, real_inner_smul_right, mul_comm] using
    chord_van (a := 2 * π * ⟪α, x⟫) (n := 1) (by decide) (h α ha)

lemma Roots.positive (r : Roots R) : ∃ x, 0 < density R x := by
  obtain ⟨y, h⟩ := r.regular
  obtain ⟨t, p⟩ := (density_van h 0).eventually_pos.exists
  exact ⟨_, p⟩

/-- The pivot assertion on a finite family of densities: a functional taking
nonnegative values, positive somewhere, and nonzero on at most one Weyl orbit. -/
def Pick (R : Finset V) (A : Set (Finset V)) : Prop :=
  ∃ S ∈ A, ∃ l : Module.Dual ℝ (V → ℝ),
    0 < l (density S) ∧ ∀ T ∈ A,
      0 ≤ l (density T) ∧ (l (density T) ≠ 0 → Conj R S T)

lemma Van.congr {f g : ℝ → ℝ} {n : ℕ} (h : Van f n) (e : f =ᶠ[𝓝[>] 0] g) :
    Van g n := by
  obtain ⟨a, ha, ta⟩ := h
  exact ⟨a, ha, ta.congr' (e.mono fun t ht => by simp only [ht])⟩

lemma pick_curve (af : A.Finite) (q : ℝ → V) (scale : ℝ → ℝ)
    (cost : Finset V → ℕ) (good : Finset V → Prop)
    (h : ∀ S ∈ A, good S → Van (fun t => scale t * density S (q t)) (cost S))
    (bad : ∀ S ∈ A, ¬ good S → ∀ t, density S (q t) = 0)
    (win : ∃ U ∈ A, good U ∧
      ∀ T ∈ A, good T → cost T ≤ cost U → Conj R U T) : Pick R A := by
  obtain ⟨U, hu, gu, orbit⟩ := win
  obtain ⟨S, ⟨hs, gs⟩, low⟩ :=
    (measure cost).wf.has_min {T ∈ A | good T} ⟨U, hu, gu⟩
  have le : cost S ≤ cost U := not_lt.mp (low U ⟨hu, gu⟩)
  let f (t : ℝ) (T : A) := scale t * density T.val (q t) / t ^ cost S
  have step (T : A) : ∃ a : ℝ, Tendsto (fun t => f t T) (𝓝[>] 0) (𝓝 a) ∧
      0 ≤ a ∧ (a ≠ 0 ↔ good T.val ∧ cost T.val = cost S) := by
    unfold f
    by_cases g : good T.val
    · rcases (not_lt.mp (low T.val ⟨T.property, g⟩) : cost S ≤ cost T.val).eq_or_lt with e | lt
      · obtain ⟨a, ha, ta⟩ := h _ T.property g
        exact ⟨a, e.symm ▸ ta, ha.le, iff_of_true ha.ne' ⟨g, e.symm⟩⟩
      exact ⟨0, (h _ T.property g).lesser lt, le_rfl, by simp [lt.ne']⟩
    exact ⟨0, by simp [bad _ T.property g],
      le_rfl, by simp [g]⟩
  choose a ta pos neq using step
  let eval : Module.Dual ℝ (V → ℝ) →ₗ[ℝ] (A → ℝ) :=
    { toFun := fun l T => l (density T.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have := af.to_subtype
  have lim : Tendsto f (𝓝[>] 0) (𝓝 a) := tendsto_pi_nhds.mpr ta
  obtain ⟨l, hl⟩ : a ∈ LinearMap.range eval := by
    apply (LinearMap.range eval).closed_of_finiteDimensional.mem_of_tendsto lim
    apply Eventually.of_forall
    intro t
    refine ⟨(scale t / t ^ cost S) • LinearMap.proj (q t), ?_⟩
    ext T
    change scale t / t ^ cost S * density T.val (q t) = f t T
    unfold f
    ring
  have eq (T) (ht : T ∈ A) : l (density T) = a ⟨T, ht⟩ := congrFun hl ⟨T, ht⟩
  refine ⟨S, hs, l, ?_, fun T ht => ?_⟩
  · rw [eq S hs]
    exact lt_of_le_of_ne (pos _) ((neq ⟨S, hs⟩).mpr ⟨gs, rfl⟩).symm
  · rw [eq T ht]
    refine ⟨pos _, fun n => (orbit S hs gs le).symm.trans ?_⟩
    obtain ⟨g, e⟩ := (neq _).mp n
    exact orbit T ht g (le_trans e.le le)

lemma ContactTest.pick (c : ContactTest R) (r : Roots R) (a : Collection R A)
    (ne : A.Nonempty) : Pick R A := by
  obtain ⟨x, S, hs, orbit⟩ := c A a ne
  obtain ⟨y, h⟩ := r.regular
  apply pick_curve a.finite (fun t => (2 * π) • x + t • y) (fun _ => 1)
    (contact x) (fun _ => True)
  · intro T ht _
    simp only [one_mul]
    exact density_van (fun _ e => h _ ((a.full ht).sub e)) x
  · simp
  exact ⟨S, hs, trivial, fun _ ht _ => orbit _ ht⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
