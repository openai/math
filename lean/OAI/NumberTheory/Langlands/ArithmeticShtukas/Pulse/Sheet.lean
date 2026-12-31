module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Single
public import OAI.NumberTheory.Langlands.StepFunctions
public import OAI.Analysis.Langlands.Turns

/-!
# Folding a sheet: basic identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

open Analysis.Langlands

open Classical Set

variable {ι κ κ' : Type} {M : Type*} [CommMonoid M]
  (S : Sheet ι κ) [Fintype κ] [Fintype κ']
  {P : ℝ} (θ : Equiv.Perm ι) (β : ℤ → M)

lemma count_pos (u : ℝ) (i : ι) :
    0 < S.count u i ↔ ∃ a, S.color a = i ∧ u ∈ S.band a := by
  rw [Nat.pos_iff_ne_zero, count, Ne, Finset.sum_eq_zero_iff_of_nonneg (by intros; exact Nat.zero_le _)]
  simp

lemma turn_pos (h : 0 < P) (n : ℤ) (u : ℝ) (i : ι) :
    0 < S.turn P θ n u i ↔
      ∃ a, (θ ^ n) (S.color a) = i ∧ n ∈ turns P (S.lo a) (S.hi a) u := by
  simp only [turn, count_pos, band, mem_turns h, Equiv.Perm.eq_inv_iff_eq]

/-- All contributing turns. -/
def roll (P : ℝ) (u : ℝ) : Finset ℤ :=
  Finset.univ.biUnion fun a => turns P (S.lo a) (S.hi a) u

lemma turns_subset (P : ℝ) (u : ℝ) (a : κ) : turns P (S.lo a) (S.hi a) u ⊆ S.roll P u :=
  fun _ hn => Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hn⟩

lemma roll_bound (h : 0 < P) (x z : ℝ) :
    ∃ s : Finset ℤ, ∀ u ∈ Icc x z, S.roll P u ⊆ s := by
  choose s hs using fun a => turns_bound h (S.lo a) (S.hi a) x z
  exact ⟨_, fun u hu => Finset.biUnion_mono (fun a _ => hs a u hu)⟩

lemma turn_zero (h : 0 < P) {u : ℝ} {n : ℤ} (hn : n ∉ S.roll P u) (i : ι) :
    S.turn P θ n u i = 0 := by
  by_contra e
  obtain ⟨a,_,ha⟩ := (S.turn_pos θ h n u i).mp (Nat.pos_of_ne_zero e)
  exact hn (S.turns_subset P u a ha)

lemma fold_eq (h : 0 < P) {u : ℝ} {s : Finset ℤ} (hs : S.roll P u ⊆ s) (i : ι) :
    S.fold P θ β u i = ∏ n ∈ s, β n ^ S.turn P θ n u i := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro n hn
  apply hs
  by_contra e
  exact hn (by simp only [S.turn_zero θ h e, pow_zero])

lemma times_eq (h : 0 < P) {u : ℝ} {s : Finset ℤ} (hs : S.roll P u ⊆ s) (i : ι) :
    S.times P θ u i = ∑ n ∈ s, S.turn P θ n u i := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  apply hs
  by_contra e
  exact hn (S.turn_zero θ h e _)

lemma fold_const (h : 0 < P) (b : M) (u : ℝ) (i : ι) :
    S.fold P θ (fun _ => b) u i = b ^ S.times P θ u i := by
  rw [S.fold_eq θ _ h (Finset.Subset.refl _), Finset.prod_pow_eq_pow_sum,
    S.times_eq θ h (Finset.Subset.refl _)]

lemma fold_map {N : Type*} [CommMonoid N] (h : 0 < P) (f : M →* N) (u : ℝ) (i : ι) :
    f (S.fold P θ β u i) = S.fold P θ (fun n => f (β n)) u i := by
  simp only [S.fold_eq θ _ h (Finset.Subset.refl _), map_prod, map_pow]

lemma fold_prod (h : 0 < P) (u : ℝ) (i : ι) :
    S.fold P θ β u i =
      ∏ a, ∏ n ∈ turns P (S.lo a) (S.hi a) u,
        if (θ ^ n) (S.color a) = i then β n else 1 := by
  simp only [S.fold_eq θ β h (Finset.Subset.refl _), turn, count, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [band, ← mem_turns h, Equiv.Perm.eq_inv_iff_eq]
  rw [← Finset.prod_subset (S.turns_subset P u a) (by intro n _ hn; simp [hn])]
  refine Finset.prod_congr rfl fun n hn => ?_
  by_cases e : (θ ^ n) (S.color a) = i <;> simp [e,hn]

lemma times_sum (h : 0 < P) (u : ℝ) (i : ι) :
    S.times P θ u i =
      ∑ a, ∑ n ∈ turns P (S.lo a) (S.hi a) u,
        if (θ ^ n) (S.color a) = i then 1 else 0 := by
  simp only [S.times_eq θ h (Finset.Subset.refl _), turn, count]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [band, ← mem_turns h, Equiv.Perm.eq_inv_iff_eq]
  rw [← Finset.sum_subset (S.turns_subset P u a) (by intro n _ hn; simp [hn])]
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

lemma sum_times [Fintype ι] (h : 0 < P) (u : ℝ) :
    ∑ i, S.times P θ u i = ∑ a, (turns P (S.lo a) (S.hi a) u).card := by
  simp only [S.times_sum θ h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_comm]; simp

lemma fold_single (h : 0 < P) (j : ι) (a z u : ℝ) (i : ι) :
    (single j a z).fold P θ β u i =
      ∏ n ∈ turns P a z u, if (θ ^ n) j = i then β n else 1 := by
  rw [fold_prod _ _ _ h, Fintype.prod_unique]
  rfl

lemma times_single (h : 0 < P) (j : ι) (a z u : ℝ) (i : ι) :
    (single j a z).times P θ u i =
      ∑ n ∈ turns P a z u, if (θ ^ n) j = i then 1 else 0 := by
  rw [times_sum _ _ h, Fintype.sum_unique]
  rfl

lemma times_single_le (h : 0 < P) (j : ι) (a z u : ℝ) (i : ι) {m : ℕ}
    (le : z - a ≤ m * P) : (single j a z).times P θ u i ≤ m := by
  rw [times_single _ h, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  exact (Finset.card_filter_le ..).trans (turns_card_le h _ le)

lemma turn_mono (P : ℝ) {Z : Sheet ι κ'} (le : Z.count ≤ S.count) :
    Z.turn P θ ≤ S.turn P θ := fun _ _ _ => le _ _

lemma times_mono (h : 0 < P) {Z : Sheet ι κ'} (le : Z.count ≤ S.count) :
    Z.times P θ ≤ S.times P θ := by
  intro u i
  rw [Z.times_eq θ h (Finset.subset_union_left (s₂ := S.roll P u)),
    S.times_eq θ h (Finset.subset_union_right (s₁ := Z.roll P u))]
  exact Finset.sum_le_sum fun _ _ => le _ _

lemma fold_dvd (h : 0 < P) {Z : Sheet ι κ'} (le : Z.count ≤ S.count) (u : ℝ) (i : ι) :
    Z.fold P θ β u i ∣ S.fold P θ β u i := by
  rw [Z.fold_eq θ β h (Finset.subset_union_left (s₂ := S.roll P u)),
    S.fold_eq θ β h (Finset.subset_union_right (s₁ := Z.roll P u))]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_dvd_pow _ (le _ _)

lemma step_count : Step S.count := by
  have h : Step (fun u a => u ∈ S.band a) := StepOn.pi (fun _ => Step.mem_Ioc ..)
  refine h.of_fiber fun u _ v _ e => funext fun i => Finset.sum_congr rfl fun a _ => ?_
  exact if_congr (and_congr_right' (Iff.of_eq (congrFun e a))) rfl rfl

lemma step_turn (P : ℝ) (n : ℤ) : Step (S.turn P θ n) := by
  have h := S.step_count.comp (g := fun u => u + n * P) (mapsTo_univ _ univ)
    (fun a => by simp only [← le_sub_iff_add_le]; exact Step.mem_Iic _)
  exact h.map (fun v i => v ((θ ^ n)⁻¹ i))

lemma step_turns (h : 0 < P) (x z : ℝ) :
    StepOn (fun u n => S.turn P θ n u) (Icc x z) := by
  obtain ⟨s,hs⟩ := S.roll_bound h x z
  have t : StepOn (fun u (n : s) => S.turn P θ n u) (Icc x z) :=
    StepOn.pi (fun _ => (S.step_turn ..).stepOn)
  refine t.of_fiber fun u hu v hv e => funext fun n => ?_
  by_cases hn : n ∈ s
  · exact congrFun e ⟨n,hn⟩
  · funext i
    exact (S.turn_zero θ h (fun k => hn (hs u hu k)) _).trans
      (S.turn_zero θ h (fun k => hn (hs v hv k)) _).symm

lemma step_times (h : 0 < P) (x z : ℝ) : StepOn (S.times P θ) (Icc x z) :=
  (S.step_turns θ h x z).map (fun f i => ∑ᶠ n, f n i)

lemma step_fold (h : 0 < P) (x z : ℝ) : StepOn (S.fold P θ β) (Icc x z) :=
  (S.step_turns θ h x z).map (fun f i => ∏ᶠ n, β n ^ f n i)

lemma fold_split_single (h : 0 < P) (j : ι) {a b z : ℝ} (hab : a ≤ b) (hbz : b ≤ z)
    (u : ℝ) :
    (single j a z).fold P θ β u =
      (single j a b).fold P θ β u * (single j b z).fold P θ β u := by
  have dis : Disjoint (turns P a b u) (turns P b z u) := Finset.disjoint_left.mpr fun _ hx hy =>
    ((mem_turns h).mp hx).2.not_gt (((mem_turns h).mp hy).1)
  have e : turns P a z u = turns P a b u ∪ turns P b z u := by
    ext
    rw [Finset.mem_union, mem_turns h, mem_turns h, mem_turns h, ← mem_union, Ioc_union_Ioc_eq_Ioc hab hbz]
  funext i
  simp only [fold_single _ _ h, e, Finset.prod_union dis, Pi.mul_apply]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
