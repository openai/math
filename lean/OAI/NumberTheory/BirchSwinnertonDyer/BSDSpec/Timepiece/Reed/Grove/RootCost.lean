module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Grove.Factors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.DiscTree
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Root-counting optimization and its continuum limit
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Reed

namespace Grove

open Filter Topology

variable {I : Type} [Fintype I] [Nonempty I]
  (d : I → ℝ) (c : I → I → ℝ)

/-! ## Continuous profile -/

theorem objective_le (x : ℝ) (t : I → ℝ) (r : ℝ) :
    objective d c x t ≤ r ↔
      0 ≤ r ∧ ∀ i, d i - x * ∑ j, c i j * t j ≤ r := by
  simp [objective, Finset.sup'_le_iff]

omit [Nonempty I] in
private lemma simplexWeights_eq_range :
    simplexWeights I = Set.range (fun t : Convexity.StdSimplex ℝ I => (t.weights : I → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext t
  simp [simplexWeights]

private lemma simplexWeights_nonempty : (simplexWeights I).Nonempty := by
  rw [simplexWeights_eq_range]
  exact Set.range_nonempty _

theorem profile_min (x : ℝ) :
    IsLeast (objective d c x '' simplexWeights I) (profile d c x) := by
  have cont : Continuous (objective d c x) := by unfold objective; fun_prop
  have hc : IsCompact (simplexWeights I) := by
    rw [simplexWeights_eq_range]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous
  exact (hc.image cont).isLeast_sInf (simplexWeights_nonempty.image _)

/-- Feasible proportions. -/
theorem profile_le (x r : ℝ) :
    profile d c x ≤ r ↔
      ∃ t ∈ simplexWeights I, 0 ≤ r ∧ ∀ i, d i - x * ∑ j, c i j * t j ≤ r := by
  simp only [← objective_le]
  have h := profile_min d c x
  obtain ⟨t, ht, e⟩ := h.1
  refine ⟨fun hr => ⟨t, ht, e.le.trans hr⟩, ?_⟩
  rintro ⟨_, ht', hr⟩
  exact (h.2 (Set.mem_image_of_mem _ ht')).trans hr

theorem profile_nonneg (x : ℝ) : 0 ≤ profile d c x := by
  obtain ⟨_, _, h, _⟩ := (profile_le d c x _).mp le_rfl
  exact h

def total := ∑ i, ∑ j, c i j

variable {c} (hc : ∀ i j, 0 ≤ c i j)

include hc

omit [Nonempty I] in
theorem total_nonneg : 0 ≤ total c :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc i j

omit [Nonempty I] in
theorem row_le_total (i : I) : ∑ j, c i j ≤ total c :=
  Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => hc k j) (Finset.mem_univ i)

/-- A loss of at most `total c * z` ending no more than z steps to the left. -/
private theorem swing (x y z : ℝ) (hz : 0 ≤ z) (hx : y - x ≤ z) :
    profile d c x ≤ profile d c y + total c * z := by
  obtain ⟨t, ht, h₀, hd⟩ := (profile_le d c y _).mp le_rfl
  refine (profile_le d c x _).mpr ⟨t, ht, add_nonneg h₀ (mul_nonneg (total_nonneg hc) hz),
    fun i => ?_⟩
  have lo : 0 ≤ ∑ j, c i j * t j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc i j) (ht.1 j)
  have hi : ∑ j, c i j * t j ≤ total c := (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (hc i j) ((Finset.single_le_sum (fun k _ => ht.1 k)
      (Finset.mem_univ j)).trans_eq ht.2)).trans (row_le_total hc i)
  linarith [hd i, mul_le_mul hx hi lo hz]

theorem profile_anti : Antitone (profile d c) := by
  intro y x hyx
  simpa using swing d hc x y 0 le_rfl (sub_nonpos.mpr hyx)

theorem profile_lip : LipschitzWith ⟨total c, total_nonneg hc⟩ (profile d c) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ total c * |x-y|
  rw [abs_le]
  constructor
  · linarith [swing d hc y x _ (abs_nonneg _) (le_abs_self _)]
  · linarith [swing d hc x y _ (abs_nonneg (x-y)) (by rw [abs_sub_comm]; exact le_abs_self _)]

omit hc

/-! ## Discrete optimum

Instead of counts we use assignments of roots to labels; relabeling the roots
doesn't affect the value.
-/

variable (c)

def discrete (n : ℕ) :=
  Finset.univ.inf' Finset.univ_nonempty fun u : Fin n → I =>
    max 0 (Finset.univ.sup' Finset.univ_nonempty fun i =>
      d i - ∑ l, c i (u l))

theorem discrete_le (n : ℕ) (r : ℝ) :
    discrete d c n ≤ r ↔
      ∃ u : Fin n → I, 0 ≤ r ∧ ∀ i, d i - ∑ l, c i (u l) ≤ r := by
  simp [discrete, Finset.inf'_le_iff, Finset.sup'_le_iff]

theorem discrete_nonneg (n : ℕ) : 0 ≤ discrete d c n := by
  obtain ⟨_, h, _⟩ := (discrete_le d c n _).mp le_rfl
  exact h

private theorem frequencies {n : ℕ} (u : Fin n → I) :
    ∃ t ∈ simplexWeights I, ∀ i, ∑ l, c i (u l) = (n : ℝ) * ∑ j, c i j * t j := by
  classical
  by_cases hn : n = 0
  · subst n
    obtain ⟨t, ht⟩ := simplexWeights_nonempty (I := I)
    exact ⟨t, ht, by simp⟩
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let t j := (∑ l, if u l = j then (1:ℝ) else 0) / n
  refine ⟨t, ⟨fun j => by unfold t; positivity, ?_⟩, fun i => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_comm]
    simp [hn]
  unfold t
  rw [Finset.mul_sum]
  simp only [mul_div_assoc', mul_div_cancel₀ _ h]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp

variable {d c}

theorem profile_le_discrete (n : ℕ) {T : I → ℝ} {k : ℝ} (hk : 0 < k)
    (hT : ∀ i, k * d i ≤ T i) :
    profile d c (n / k) ≤ discrete T c n / k := by
  obtain ⟨u, h₀, h⟩ := (discrete_le T c n _).mp le_rfl
  obtain ⟨t, ht, e⟩ := frequencies c u
  refine (profile_le ..).mpr ⟨t, ht, div_nonneg h₀ hk.le, fun i => ?_⟩
  rw [div_mul_eq_mul_div, ← e, sub_le_iff_le_add, ← add_div, le_div_iff₀ hk, mul_comm]
  exact (hT i).trans (sub_le_iff_le_add.mp (h i))

include hc

private theorem round_down {t : I → ℝ} (ht : t ∈ simplexWeights I) (n : ℕ) :
    ∃ u : Fin n → I, ∀ i, (n : ℝ) * ∑ j, c i j * t j ≤ ∑ l, c i (u l) + total c := by
  let q j := ⌊n * t j⌋₊
  have h : ∑ j, q j ≤ n := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (ht.1 j)))
    rw [← Finset.mul_sum, ht.2, mul_one] at h
    exact_mod_cast h
  let e : ((Σ j, Fin (q j)) ⊕ Fin (n - ∑ j, q j)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, Nat.add_sub_of_le h])
  obtain ⟨z⟩ := ‹Nonempty I›
  refine ⟨fun l => Sum.elim Sigma.fst (fun _ => z) (e.symm l), fun i => ?_⟩
  apply le_trans _ (add_le_add le_rfl (row_le_total hc i))
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  apply le_trans _ (add_le_add (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => hc i z)) le_rfl)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← add_one_mul, mul_left_comm, mul_comm (c i j)]
  exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hc i j)

theorem discrete_le_profile (n : ℕ) {T : I → ℝ} {k : ℝ} (hk : 0 < k)
    (hT : ∀ i, T i ≤ k * d i + 1) :
    discrete T c n / k ≤ profile d c (n / k) + (total c + 1) / k := by
  rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne']
  obtain ⟨t, ht, h₀, h⟩ := (profile_le d c (n / k) _).mp le_rfl
  obtain ⟨u, hu⟩ := round_down hc ht n
  have := total_nonneg hc
  refine (discrete_le ..).mpr ⟨u, by positivity, fun i => ?_⟩
  have h' := mul_le_mul_of_nonneg_right (h i) hk.le
  rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hk.ne'] at h'
  linarith [hu i, hT i]

omit hc

/-! ## Riemann sums and the limit -/

private theorem sums {f : ℝ → ℝ} (hf : Antitone f) (hf₀ : ∀ x, 0 ≤ f x)
    {k : ℝ} (hk : 0 < k) (n : ℕ) :
    let I := ∫ x in 0..(n / k), f x
    let R := (∑ i ∈ Finset.range (n+1), f (i / k)) / k
    I ≤ R ∧ R ≤ I + f 0 / k := by
  have g : AntitoneOn (fun x => f (x/k)) (Set.Icc 0 (0 + n)) :=
    fun _ _ _ _ h => hf (div_le_div_of_nonneg_right h hk.le)
  have l := g.integral_le_sum
  have r := g.sum_le_integral
  simp only [zero_add, intervalIntegral.integral_comp_div _ hk.ne', zero_div,
    smul_eq_mul] at l r
  constructor
  · rw [le_div_iff₀ hk, mul_comm, Finset.sum_range_succ]
    exact l.trans (le_add_of_nonneg_right (hf₀ _))
  · rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne', mul_comm,
      Finset.sum_range_succ', Nat.cast_zero, zero_div]
    exact add_le_add r le_rfl

variable {A : Type} {F : Filter A} {k : A → ℝ} {n : A → ℕ} {L : ℝ}
  (hL : 0 < L) (hk : Tendsto k F atTop)
  (hn : Tendsto (fun a => (n a : ℝ) / k a) F (𝓝 L))

include hL hk hn

private theorem riemann {f : ℝ → ℝ} (hf : Antitone f) (hf₀ : ∀ x, 0 ≤ f x) :
    Tendsto
      (fun a => (∑ i ∈ Finset.range (n a + 1), f (i / k a)) / (n a + 1))
      F (𝓝 ((∫ x in 0..L, f x) / L)) := by
  let J r := ∫ x in 0..r, f x
  have cont : Continuous J := intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable) 0
  have h₁ : Tendsto (fun a => J (n a / k a)) F (𝓝 (J L)) :=
    (cont.tendsto _).comp hn
  have h₂ : Tendsto (fun a => J (n a / k a) + f 0 / k a) F (𝓝 (J L)) := by
    simpa using h₁.add ((tendsto_const_nhds (x := f 0)).div_atTop hk)
  have hp := hk.eventually (eventually_gt_atTop 0)
  have h₃ : Tendsto (fun a => (∑ i ∈ Finset.range (n a + 1), f (i / k a)) / k a) F (𝓝 (J L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      (hp.mono fun a ha => (sums hf hf₀ ha (n a)).1)
      (hp.mono fun a ha => (sums hf hf₀ ha (n a)).2)
  have h₄ : Tendsto (fun a => ((n a : ℝ) + 1) / k a) F (𝓝 L) := by
    simpa only [add_div, add_zero] using hn.add ((tendsto_const_nhds (x := 1)).div_atTop hk)
  refine (h₃.div h₄ hL.ne').congr' (hp.mono fun a ha => ?_)
  simp only [Pi.div_apply]
  field_simp

include hc

theorem discrete_limit {T : A → I → ℝ}
    (h₀ : ∀ a i, k a * d i ≤ T a i)
    (h₁ : ∀ a i, T a i ≤ k a * d i + 1) :
    Tendsto
      (fun a => (∑ i ∈ Finset.range (n a + 1), discrete (T a) c i) / (k a * (n a + 1)))
      F (𝓝 ((∫ x in 0..L, profile d c x) / L)) := by
  have lo := riemann hL hk hn (profile_anti d hc) (profile_nonneg d c)
  have hi := lo.add ((tendsto_const_nhds (x := total c + 1)).div_atTop hk)
  rw [add_zero] at hi
  have hp := hk.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [hp] with a ha
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => profile_le_discrete i ha (h₀ a)
  · filter_upwards [hp] with a ha
    rw [← div_div, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
      Finset.sum_div]
    apply (Finset.sum_le_sum fun i _ => discrete_le_profile hc i ha (h₁ a)).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm _ ((total c + 1) / k a)]
    push_cast
    exact le_rfl

end Grove
end BSDSpec.Timepiece.Reed

/-! ## Leading terms in a good direction -/

namespace BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

namespace Grove

open Jump

variable {p : Nat.Primes}

/-! ## Length calculus: clearing along one quotient -/

section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Module (LocalInt (Cp p)) X] [Module (LocalInt (Cp p)) Y]
  {A B : Submodule (LocalInt (Cp p)) X}

/-- Length via evaluation, when a leading term can be cleared. -/
theorem clear_cost (h : A ≤ B) (f : X →ₗ[LocalInt (Cp p)] Y) :
    vLength p A B =
      vLength p (A ⊓ LinearMap.ker f) (B ⊓ LinearMap.ker f) +
      vLength p (A.map f) (B.map f) := by
  let D := B ⊓ LinearMap.ker f
  have g : A ⊔ D ≤ B := sup_le h inf_le_left
  have e : A ⊓ D = A ⊓ LinearMap.ker f := by rw [← inf_assoc, inf_of_le_left h]
  rw [← e, ← vLength_add p le_sup_left g, vLength_exchange]
  congr 1
  have hm := Submodule.map_mono (f := f) h
  apply le_antisymm
  · refine vLength_le_detect p f g hm
      (fun x hx => Submodule.mem_map.mpr ⟨x, hx, rfl⟩) ?_
    intro x hx hfx
    obtain ⟨a, ha, ea⟩ := Submodule.mem_map.mp hfx
    exact Submodule.mem_sup.mpr ⟨a, ha, x-a, ⟨B.sub_mem hx (h ha),
      LinearMap.mem_ker.mpr (by rw [map_sub, ea, sub_self])⟩, by abel⟩
  · refine vLength_le_lift p f hm g ?_ ?_
    · intro x hx
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, LinearMap.mem_ker.mp hz.2, add_zero]
      exact Submodule.mem_map.mpr ⟨a, ha, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨x, hx, by simp⟩

theorem pulled_cost (h : A ≤ B) (f : X →ₗ[LocalInt (Cp p)] Y)
    {A' B' : Submodule (LocalInt (Cp p)) Y} (g : A' ≤ B')
    (lo : ∀ x, f x ∈ A' ↔ x ∈ A) (hi : ∀ x, f x ∈ B' ↔ x ∈ B)
    (sur : ∀ y ∈ B', ∃ x, f x = y) :
    vLength p A' B' = vLength p A B := by
  apply le_antisymm
  · refine vLength_le_lift p f g h (fun x => (lo x).mpr) ?_
    intro y hy
    obtain ⟨x, rfl⟩ := sur y hy
    exact ⟨x, (hi x).mp hy, by simp⟩
  · exact vLength_le_detect p f h g (fun x => (hi x).mpr) (fun x _ => (lo x).mp)

end

/-! ## The leading coefficient ideal -/

variable {I : Type} [Fintype I] [Nonempty I] (b : I → Ball (Cp p)) (T : I → ℝ)

local notation "K" => Cp p

/-- The contact matrix. -/
def canopy (i j : I) := contact p (b i) (b j)

def tested (n : ℕ) :=
  deep p n 0 ⊓ ⨅ i, pass n (b i) (T i)

omit [Fintype I] [Nonempty I] in
theorem mem_tested {n : ℕ} {f : Poly p n} :
    f ∈ tested b T n ↔ f ∈ deep p n 0 ∧ ∀ i, f ∈ pass n (b i) (T i) := by
  rw [tested, Submodule.mem_inf, Submodule.mem_iInf]

omit [Fintype I] [Nonempty I] in
theorem centered (i j : I) :
    canopy b i j ≤ gain (b j).center (b i) := by
  refine le_gain.mpr ⟨contact_left .., ?_⟩
  rw [chord_comm]
  exact (le_contact.mp le_rfl).2

theorem assign (r : Center K) :
    ∃ j, ∀ i, gain r (b i) ≤ canopy b i j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => gain r (b i)) Finset.univ_nonempty
  refine ⟨j, fun i => ?_⟩
  obtain ⟨h₁, h₁'⟩ := le_gain.mp (le_refl (gain r (b i)))
  obtain ⟨h₂, h₂'⟩ := le_gain.mp (hj i (Finset.mem_univ i))
  rw [chord_comm] at h₁'
  exact le_contact.mpr ⟨⟨h₁, h₂⟩, (le_min h₁' h₂').trans (chord_min ..)⟩

theorem entry_floor {n : ℕ} :
    tested b T n ≤ deep p n (discrete T (canopy b) n) := by
  intro f hf
  obtain ⟨r, z, h⟩ := exists_roots f
  rw [mem_tested, h.coeff] at hf
  rw [h.coeff]
  simp only [h.pass_iff] at hf
  choose u hu using fun j => assign b (r j)
  generalize valp p z = v at *
  cases v with
  | top => exact le_top
  | coe x =>
    simp only [WithTop.coe_le_coe] at *
    exact (discrete_le ..).mpr ⟨u, hf.1, fun i =>
      (sub_le_sub_left (Finset.sum_le_sum fun j _ => hu j i) _).trans (hf.2 i)⟩

/-- The functional giving the leading coefficient in a chosen direction. -/
def lead (q : Center K) (n : ℕ) := (atPoint (n := n) q).restrictScalars (LocalInt K)

theorem full_image (q : Center K) (n : ℕ) (d : ℝ) :
    (deep p n d).map (lead q n) = valModule p K d := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨r, z, h⟩ := exists_roots f
    change (d : WithTop ℝ) ≤ valp p (atPoint q f)
    rw [h.val]
    exact ((h.coeff d).mp hf).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => chord_nonneg q (r i)))
  · intro x hx
    obtain ⟨j, e⟩ := single_at n q
    refine Submodule.mem_map.mpr ⟨_, mem_deep.mpr (fun i => ?_), e x⟩
    by_cases hi : i = j
    · subst i; rw [Pi.single_eq_same]; exact hx
    · simp [hi]

variable {q : Center (Cp p)} (hq : ∀ i, chord p q (b i).center = 0)

include hq

/-- Exact leading coefficient ideal of the degree-`n` tested lattice.
Thus also valid for real depths and thresholds, even if not principal. -/
theorem tested_image (n : ℕ) :
    (tested b T n).map (lead q n) = valModule p K (discrete T (canopy b) n) := by
  apply le_antisymm
  · rw [← full_image q n]
    exact Submodule.map_mono (entry_floor ..)
  · intro x hx
    rw [mem_valModule] at hx
    obtain ⟨u, hu₀, hu⟩ := (discrete_le T (canopy b) n _).mp le_rfl
    obtain ⟨f, h⟩ := exists_poly (fun l => (b (u l)).center) x
    have hf : f ∈ tested b T n := by
      rw [mem_tested, h.coeff]
      simp only [h.pass_iff]
      refine ⟨(WithTop.coe_le_coe.mpr hu₀).trans hx, fun i =>
        (WithTop.coe_le_coe.mpr ?_).trans hx⟩
      exact (sub_le_sub_left (Finset.sum_le_sum fun l _ => centered b i (u l)) _).trans (hu i)
    refine mem_of_val_le p (Submodule.mem_map.mpr ⟨f, hf, rfl⟩) ?_
    change valp p (atPoint q f) ≤ _
    simp [h.val, hq]

omit [Fintype I] [Nonempty I] in
theorem tested_raise {n : ℕ} (f : Poly p n) :
    raise q f ∈ tested b T (n+1) ↔ f ∈ tested b T n := by
  rw [mem_tested, mem_tested, deep_raise]
  refine and_congr_right' (forall_congr' (fun i => ?_))
  have h : gain q (b i) = 0 := le_antisymm
    (WithTop.coe_le_coe.mp (by rw [coe_gain, hq]; exact min_le_right ..)) (gain_nonneg ..)
  simpa [h] using pass_raise q f (b i) (T i)

omit [Fintype I] [Nonempty I] in
private theorem kernel_cost (n : ℕ) :
    vLength p (tested b T (n+1) ⊓ LinearMap.ker (lead q (n+1)))
        (deep p (n+1) 0 ⊓ LinearMap.ker (lead q (n+1))) =
      vLength p (tested b T n) (deep p n 0) := by
  have e (f : Poly p n) : raise q f ∈ LinearMap.ker (lead q (n+1)) := by
    apply LinearMap.mem_ker.mpr
    change atPoint q (raise q f) = 0
    simp [at_raise, bracket, mul_comm]
  refine pulled_cost inf_le_left ((raise q).restrictScalars _)
    (inf_le_inf_right _ inf_le_left) ?_ ?_ ?_
  · intro f
    rw [Submodule.mem_inf, LinearMap.restrictScalars_apply, tested_raise b T hq, and_iff_left (e f)]
    exact Iff.rfl
  · intro f
    rw [Submodule.mem_inf, LinearMap.restrictScalars_apply, deep_raise, and_iff_left (e f)]
  · intro g hg
    change g ∈ LinearMap.range (raise q)
    rw [range_raise]
    exact hg.2

omit hq

private theorem leading_zero (q : Center K) :
    LinearMap.ker (lead q 0) = ⊥ := by
  refine le_bot_iff.mp ?_
  intro f hf
  change atPoint q f = 0 at hf
  rw [at_zero] at hf
  simpa [funext_iff]

/-- Exact valuation length by clearing leading terms. -/
theorem tested_cost (n : ℕ) :
    vLength p (tested b T n) (deep p n 0) =
    ENNReal.ofReal (∑ i ∈ Finset.range (n+1), discrete T (canopy b) i) := by
  obtain ⟨q, hq⟩ := fresh_center (fun i => (b i).center)
  have h (m : ℕ) : tested b T m ≤ deep p m 0 := inf_le_left
  induction n with
  | zero =>
    rw [clear_cost (h _) (lead q _), tested_image b T hq, full_image,
      vLength_valModule p (discrete_nonneg ..), leading_zero]
    simp
  | succ n ih =>
    rw [clear_cost (h _) (lead q _), tested_image b T hq, full_image,
      vLength_valModule p (discrete_nonneg ..), sub_zero, kernel_cost b T hq, ih,
      Finset.sum_range_succ _ (n+1), ENNReal.ofReal_add
        (Finset.sum_nonneg fun _ _ => discrete_nonneg ..) (discrete_nonneg ..)]

/-! ## Connection with degree boxes -/

section

variable (m : Unit → ℕ)

def sole : Box m ≃ Fin (m () + 1) where
  toFun j := j ()
  invFun j := fun | () => j
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_sole : Nat.card (Box m) = m () + 1 := by
  rw [Nat.card_congr (sole m), Nat.card_fin]

def pack : Poly p (m ()) ≃ₗ[LocalInt K] ArrayPoly p m where
  toFun f j := f (sole m j)
  invFun g j := g ((sole m).symm j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem packed_test (a : Ball K) (f : Poly p (m ())) (r : ℝ) :
    pack m f ∈ testLat m (fun _ => a) r ↔ f ∈ pass (m ()) a r := by
  rw [← tested_rows, ← probe_rows]
  have e [Fintype (Box m)] (u : ∀ i, Poly p (m i)) :
      (∑ j, pack m f j * ∏ i, u i (j i)) = ∑ j, f j * u () j := by
    classical
    rw [← (sole m).symm.sum_comp]
    simp
    rfl
  simp only [Tested, e]
  exact ⟨fun h u hu => h (fun | () => u) (fun | () => hu), fun h _ hu => h _ (hu ())⟩

def bundle : Lat p m :=
  ballLat p m 0 ⊓ ⨅ i, testLat m (fun _ => b i) (T i)

theorem bundle_cost :
    (vLength p (bundle b T m) (ballLat p m 0)).toReal =
    ∑ i ∈ Finset.range (m () + 1), discrete T (canopy b) i := by
  have cube f : pack m f ∈ ballLat p m 0 ↔ f ∈ deep p (m ()) 0 := by
    rw [mem_ballLat, mem_deep]
    symm
    exact (sole m).surjective.forall
  have bot f : pack m f ∈ bundle b T m ↔ f ∈ tested b T (m ()) := by
    simp only [bundle, Submodule.mem_inf, cube, Submodule.mem_iInf, packed_test, mem_tested]
  have h : tested b T (m ()) ≤ deep p (m ()) 0 := inf_le_left
  have g : bundle b T m ≤ ballLat p m 0 := inf_le_left
  rw [pulled_cost h (pack m).toLinearMap g bot cube (fun y _ => (pack m).surjective y),
      tested_cost, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => discrete_nonneg ..)]

end

open Filter Topology Classical

variable (d : I → ℝ)

def average (L : ℝ) := (∫ x in 0..L, profile d (canopy b) x) / L

/-- The limit, for any scaling filter, with optional rounding up. -/
theorem bundle_limit {A : Type} {F : Filter A} {k : A → ℝ} {m : A → Unit → ℕ} {L : ℝ}
    (hL : 0 < L) (hk : Tendsto k F atTop)
    (hn : Tendsto (fun a => (m a () : ℝ) / k a) F (𝓝 L)) {T : A → I → ℝ}
    (h₀ : ∀ a i, k a * d i ≤ T a i)
    (h₁ : ∀ a i, T a i ≤ k a * d i + 1) :
    Tendsto (fun a =>
      (vLength p (bundle b (T a) (m a)) (ballLat p (m a) 0)).toReal /
        (k a * Nat.card (Box (m a)))) F (𝓝 (average b d L)) := by
  simp only [bundle_cost, card_sole, Nat.cast_add, Nat.cast_one]
  exact discrete_limit (fun i j => contact_nonneg ..) hL hk hn h₀ h₁

/-! ## Reindexing the family as a finite set -/

variable {M : Type} (μ : M)

def family := Finset.univ.image fun i => oneTest μ (b i) (d i)

omit [Nonempty I] in
theorem mem_family (s : Test K M) :
    s ∈ family b d μ ↔ ∃ i, oneTest μ (b i) (d i) = s := by
  simp [family]

omit [Nonempty I]

theorem on_family : ∀ s ∈ family b d μ, s.On (fun _ : Unit => μ) := by
  intro s hs
  obtain ⟨i, rfl⟩ := (mem_family ..).mp hs
  intro ν h
  refine ⟨(), ?_⟩
  by_contra he
  exact h (_root_.ite_eq_right (Ne.symm he))

theorem inf_family {X : Type*} [SemilatticeInf X] [OrderTop X] (f : Test K M → X) :
    (family b d μ).inf f = Finset.univ.inf (fun i => f (oneTest μ (b i) (d i))) := by
  rw [family, Finset.inf_image]
  rfl

theorem family_bundle (m : Unit → ℕ) (f : ℝ → ℝ) :
    ballLat p m 0 ⊓ (family b d μ).inf (fun s =>
      testLat m (s.balls ∘ fun _ => μ) (f s.cost)) =
    bundle b (fun i => f (d i)) m := by
  rw [inf_family]
  simp [bundle, oneTest, Function.comp_def, Finset.inf_eq_iInf]

end Grove
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
