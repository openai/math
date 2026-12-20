module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Tor
public import OAI.NumberTheory.RankCircuits.Mean
public import Mathlib.Order.Filter.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Finitely additive law of sample tuples

First take finite means, uniform on tuples from grids of factorial
size. Then average those means with a fixed mean extending limits.
Thus we can use the same outer averaging consistently for all finite
index sets. Working on bounded functions (total linear extension
for convenience). Invariance includes translation of tuples and shears;
also consistency on subsets. Exceptional events forcing nonconstant
affine equations are null.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Rand
open C11EC OAI.NumberTheory.RankCircuits Mean Filter

private lemma tail_exists : ∃ M : Mean ℕ, ∀ f g : ℕ → ℝ, f =ᶠ[atTop] g → M.avg f = M.avg g := by
  let test (f : ℕ → ℝ) := ∀ᶠ n in atTop, 0 ≤ f n
  obtain ⟨M,h⟩ := Mean.exists_by_tests test (Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ _ hf hg ↦ (hf.and hg).mono fun _ hh ↦ add_nonneg hh.1 hh.2)
    (fun _ hf _ hb ↦ let ⟨n, hn⟩ := hf.exists; hn.trans (hb n))
  have le f g (he : f =ᶠ[atTop] g) : M.avg f ≤ M.avg g := by
    rw [← sub_nonneg, ← M.sub]
    refine h _ (he.mono fun _ e ↦ sub_nonneg.mpr e.le) ?_
    obtain ⟨n, hn⟩ := eventually_atTop.mp he
    obtain ⟨c,hc⟩ := ((Set.finite_Iio n).image (fun i ↦ |g i - f i|)).bddAbove
    refine ⟨max c 0, fun i ↦ ?_⟩
    rcases lt_or_ge i n with h|h
    · exact le_max_of_le_left (hc ⟨i,h,rfl⟩)
    · simp [hn i h]
  exact ⟨M, fun _ _ he ↦ le_antisymm (le _ _ he) (le _ _ he.symm)⟩

public abbrev Ω (ι : Type) := ι → Γ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private local instance (n : ℕ) : NeZero n.factorial := ⟨n.factorial_pos.ne'⟩
private abbrev G (n : ℕ) := Γ.grid n.factorial

open scoped BigOperators
open Classical
private abbrev incl {n} (a : ι → G n) : Ω ι := fun i ↦ a i

private def grid (f : Ω ι → ℝ) (n : ℕ) : ℝ := 𝔼 a : ι → G n, f (incl a)

private lemma grid_bdd {f : Ω ι → ℝ} (hf : Bounded f) : Bounded (grid f) :=
  let ⟨c,h⟩ := hf
  ⟨c, fun _ ↦ (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ h _))⟩

public section

def law : Mean (Ω ι) where
  avg f := tail_exists.choose.avg (fun n ↦ grid f n)
  const c := by simp [grid]
  add f g := by simp [grid, Finset.expect_add_distrib]
  const_mul c f := by simp [grid, ← Finset.mul_expect]
  mono hf hg h := tail_exists.choose.mono (grid_bdd hf) (grid_bdd hg)
    (fun _ ↦ Finset.expect_le_expect fun _ _ ↦ h _)

scoped notation "𝖤" => OAI.NumberTheory.BSD.RADCOM.C11.Rand.law.avg

private lemma eq_of_grid {f : Ω ι → ℝ} {g : Ω κ → ℝ} (h : grid f =ᶠ[atTop] grid g) :
    𝖤 f = 𝖤 g :=
  tail_exists.choose_spec _ _ h

lemma eventually_grid (z : Γ) : ∀ᶠ n : ℕ in atTop, z ∈ Γ.grid n.factorial :=
  let ⟨m, hm, hz⟩ := Γ.exists_grid z
  (eventually_ge_atTop m).mono fun _ h ↦ Γ.grid_mono (Nat.dvd_factorial hm h) hz

lemma avg_invariant (f : Ω ι → ℝ) (r : Ω ι → Ω ι) (hr : Function.Injective r)
    (he : ∀ᶠ n : ℕ in atTop, ∀ b : Ω ι,
      (∀ i, b i ∈ Γ.grid n.factorial) → ∀ i, r b i ∈ Γ.grid n.factorial) :
    𝖤 (fun b ↦ f (r b)) = 𝖤 f := by
  refine eq_of_grid (he.mono fun n h ↦ ?_)
  let g (b : ι → G n) (i) : G n := ⟨_, h (incl b) (fun i ↦ (b i).property) i⟩
  have hg : Function.Injective g := by
    intro a b e
    have e' : r (incl a) = r (incl b) := congrArg incl e
    exact funext fun i ↦ Subtype.ext (congrFun (hr e') i)
  exact Fintype.expect_bijective g (Finite.injective_iff_bijective.mp hg) _ _ fun _ ↦ rfl

lemma avg_translate (f : Ω ι → ℝ) (z : Ω ι) : 𝖤 (fun b ↦ f (b + z)) = 𝖤 f :=
  avg_invariant f _ (add_left_injective z)
    ((eventually_all.mpr fun i ↦ eventually_grid (z i)).mono fun _ h _ hb i ↦
      (Γ.grid _).add_mem (hb i) (h i))

private lemma expect_restrict {α : Type} [Fintype α] [AddGroup α]
    (f : (κ → α) → ℝ) (r : κ → ι) (hr : Function.Injective r) :
    𝔼 a : ι → α, f (a ∘ r) = 𝔼 b, f b := by
  have h b : 𝔼 a : ι → α, f (a ∘ r + b) = 𝔼 a : ι → α, f (a ∘ r) := by
    let x := Function.extend r b 0
    refine Fintype.expect_equiv (Equiv.addRight x) _ _ fun a ↦ congrArg f (funext fun i ↦ ?_)
    change a (r i) + b i = a (r i) + x (r i)
    simp [x, hr.extend_apply]
  have h' (a : ι → α) : 𝔼 b, f (a ∘ r + b) = 𝔼 b, f b :=
    Fintype.expect_equiv (Equiv.addLeft (a ∘ r)) _ _ fun _ ↦ rfl
  simpa only [h, h', Fintype.expect_const] using Finset.expect_comm
    Finset.univ Finset.univ (fun b (a : ι → α) ↦ f (a ∘ r + b))

lemma avg_restrict (f : Ω κ → ℝ) (r : κ → ι) (hr : Function.Injective r) :
    𝖤 (fun b ↦ f (b ∘ r)) = 𝖤 f :=
  eq_of_grid (Eventually.of_forall fun n ↦
    expect_restrict (fun b : κ → G n ↦ f (incl b)) r hr)

private def miss (S : Set (Ω ι)) (b : Ω ι) : ℝ := if b ∈ S then 0 else 1

omit [Fintype ι] in
private lemma miss_bdd (S : Set (Ω ι)) : Bounded (miss S) :=
  ⟨1, fun _ ↦ by unfold miss; split <;> norm_num⟩

/-- Almost sure filter for the tuple mean. -/
def sure : Filter (Ω ι) where
  sets := {S | 𝖤 (miss S) ≤ 0}
  univ_sets := law.le_const (miss_bdd _) (fun _ ↦ by simp [miss])
  sets_of_superset {S T} hS h :=
    (law.mono (miss_bdd T) (miss_bdd S) (fun b ↦ by
      by_cases hb : b ∈ S
      · simp [miss, hb, h hb]
      · rw [miss, miss, ite_eq_right hb]
        split <;> norm_num)).trans hS
  inter_sets {S T} hS hT := by
    simp only [Set.mem_ofPred_eq] at hS hT ⊢
    refine le_trans ?_ (add_nonpos hS hT)
    rw [← law.add]
    refine law.mono (miss_bdd _) ((miss_bdd _).add (miss_bdd _)) fun b ↦ ?_
    by_cases hs : b ∈ S <;> by_cases ht : b ∈ T <;> simp [miss, hs, ht]

lemma avg_mono {f g : Ω ι → ℝ} (hf : Bounded f) (hg : Bounded g)
    (h : ∀ᶠ b in sure, f b ≤ g b) :
    𝖤 f ≤ 𝖤 g := by
  let S := {b | f b ≤ g b}
  change 𝖤 (miss S) ≤ 0 at h
  obtain ⟨C,hC⟩ := hf.sub hg
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [← sub_nonpos, ← law.sub]
  refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos h0 h)
  rw [← law.const_mul]
  refine law.mono (hf.sub hg) ((miss_bdd _).const_mul _) fun b ↦ ?_
  unfold miss
  split
  · rw [mul_zero]; exact sub_nonpos.mpr ‹b ∈ S›
  · rw [mul_one]; exact (le_abs_self _).trans (hC b)

lemma sure_ne_of_translate (f : Ω ι → Γ)
    (h : ∀ z, ∃ v, ∀ b, f (b + v) = f b + z) (x : Γ) :
    ∀ᶠ b in sure, f b ≠ x := by
  choose v hv using h
  let m := miss {b | f b ≠ x}
  change 𝖤 m ≤ 0
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / 𝖤 m)
  obtain ⟨T, -, hT⟩ := (Set.infinite_univ (α := Γ)).exists_subset_card_eq n
  have hb : 𝖤 (fun b ↦ ∑ z ∈ T, m (b + v z)) ≤ 1 := by
    apply law.le_const
    · exact Bounded.sum (fun z _ ↦ (miss_bdd _).comp (fun b ↦ b + v z))
    · intro b
      simp only [m, miss, Set.mem_ofPred_eq, hv, ne_eq, ite_not, ← eq_neg_add_iff_add_eq]
      rw [Finset.sum_ite_eq']
      split <;> norm_num
  simp only [law.sum, avg_translate, Finset.sum_const, hT, nsmul_eq_mul] at hb
  exact ((div_lt_iff₀ hp).mp hn).not_ge hb

lemma sure_ne (i : ι) (x : Γ) : ∀ᶠ b in sure, b i ≠ x :=
  sure_ne_of_translate (fun b ↦ b i) (fun z ↦ ⟨fun _ ↦ z, fun _ ↦ rfl⟩) x

lemma sure_injective : ∀ᶠ b : Ω ι in sure, Function.Injective b := by
  change ∀ᶠ b in sure, ∀ ⦃i j⦄, b i = b j → i = j
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ ↦ hij
  · have h := sure_ne_of_translate (fun b ↦ b i - b j)
      (fun z ↦ ⟨Pi.single i z, fun _ ↦ by simp [Ne.symm hij]; abel⟩) 0
    simpa [hij, sub_eq_zero] using h

end
end OAI.NumberTheory.BSD.RADCOM.C11.Rand
