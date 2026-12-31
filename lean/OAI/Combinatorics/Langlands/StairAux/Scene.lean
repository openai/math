module

public import OAI.Combinatorics.Langlands.StairAux.Atoms
public import OAI.NumberTheory.Langlands.PagesBasic
import OAI.NumberTheory.Langlands.Reading.CosetPage

/-!
# Showing chains on pages

A `Scene` shows the chain of a `Plan` as successive layers on a page.
For any one extra subgroup there is such a page showing that subgroup
at the same time. Variations of the scene change neither the slope
point, nor its small modulations by layer.
-/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.StairAux

open NumberTheory.Langlands

variable {D ι G : Type} [AddCommGroup G]

/-- Recorded digits for a set of "gain" digits. -/
def flip : StairSide → Set D → Set D
  | .line => id
  | .col => (·ᶜ)

def Shows (s : StairSide) (p : Page G D) (X : AddSubgroup G) (u : Set D) : Prop :=
  p.part (flip s u) = (Reading.coset X).part

variable [Fintype ι] {s : StairSide} {ys : ι → Set (AddSubgroup G)} {n : ℕ} {cost : ℝ}

structure Scene (z : Plan s ys n cost) where
  D : Type
  [fin : Fintype D]
  page : Page G D
  layer : D → ℕ
  bound : ∀ d, layer d ≤ n
  shows : ∀ j, Shows s page (z.X j) {d | layer d < j}

namespace Scene

attribute [instance] fin

theorem exists_showing [Finite G] (z : Plan s ys n cost) (Y : AddSubgroup G) :
    ∃ (r : Scene z) (u : Set r.D), Shows s r.page Y u := by
  classical
  have chain : IsChain (· ≤ ·) (Set.range z.X) := by
    cases s <;> exact z.ordered.1.isChain_range
  have one : IsChain (· ≤ ·) ({Y} : Set _) := by
    intro x hx y hy ne
    exact (ne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)).elim
  obtain ⟨D, inst, p, v, hv, bot, top, eq⟩ := Reading.exists_coset_page _ _ chain one
  let u j := flip s (v (z.X j))
  have mono : Monotone u := by
    cases s with
    | line => exact hv.comp z.ordered.1
    | col => exact fun _ _ h ↦ Set.compl_subset_compl.mpr (hv (z.ordered.1 h))
  have u0 : u 0 = ∅ := by cases s <;> simp [u, z.ordered.2.1, top, bot, flip]
  have un : u (n+1) = Set.univ := by cases s <;> simp [u, z.ordered.2.2, top, bot, flip]
  have mem (d : D) : d ∈ u (n+1) := by rw [un]; trivial
  have ex (d : D) : ∃ i, d ∈ u (i+1) := ⟨_, mem d⟩
  let layer d := Nat.find (ex d)
  have inv (t : Set D) : flip s (flip s t) = t := by cases s <;> simp [flip]
  have chain_show (j) : Shows s p (z.X j) {d | layer d < j} := by
    have cut : {d | layer d < j} = u j := by
      ext d
      cases j with
      | zero => simp [u0]
      | succ j =>
        exact ⟨fun h ↦ mono (show layer d+1 ≤ _ from h) (Nat.find_spec (ex d)),
          fun h ↦ Nat.lt_succ_of_le (Nat.find_min' _ h)⟩
    rw [cut, Shows, show flip s (u j) = _ from inv _]
    exact eq _ (Or.inl ⟨_, rfl⟩)
  refine ⟨⟨D, p, layer, fun d ↦ Nat.find_min' _ (mem d), chain_show⟩,
    flip s (v Y), ?_⟩
  change Shows s p _ _
  rw [Shows, inv]
  exact eq Y (Or.inr rfl)

def level (s : StairSide) (n i : ℕ) : ℝ :=
  match s with
  | .line => n - (i : ℝ)
  | .col => i

theorem level_inj : Function.Injective (level s n) := by
  intro i j
  cases s <;> simp [level]

private theorem cut_layer (P : ℕ → Prop) (down : ∀ i j, i < j → P j → P i) (n : ℕ) :
    ∃ k, ∀ i ≤ n, P i ↔ i < k := by
  classical
  by_cases h : ∃ i, ¬P i
  · refine ⟨Nat.find h, fun i _ ↦ ⟨fun p ↦ ?_, fun lt ↦ not_not.mp (Nat.find_min h lt)⟩⟩
    by_contra! ge
    exact Nat.find_spec h (ge.eq_or_lt.elim (fun e ↦ e.symm ▸ p) (fun l ↦ down _ _ l p))
  · exact ⟨n+1, fun i hi ↦ iff_of_true (not_not.mp (fun np ↦ h ⟨_, np⟩)) (by omega)⟩

variable {z : Plan s ys n cost} (r r' : Scene z)

def slope : r.D → ℝ := level s n ∘ r.layer

theorem bounds (d : r.D) : 0 ≤ r.slope d ∧ r.slope d ≤ n := by
  cases s <;> simp [slope, level, r.bound d]

private theorem bump (b : ℕ → ℝ) (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    r.page.point (b ∘ r.layer + r.slope) =
    r'.page.point (b ∘ r'.layer + r'.slope) := by
  apply BookPoint.ext
  funext t
  let c := flip s {i | t ≤ b i + level s n i}
  have down (i j : ℕ) (h : i < j) : j ∈ c → i ∈ c := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    cases s with
    | line =>
      change t ≤ b j + (n - (j : ℝ)) → t ≤ b i + (n - (i : ℝ))
      intro h'
      linarith [(hb i).1, (hb j).2]
    | col =>
      change ¬ t ≤ b j + j → ¬ t ≤ b i + i
      intro h' h''
      linarith [(hb j).1, (hb i).2]
  obtain ⟨k, hk⟩ := cut_layer (· ∈ c) down n
  have cut (r : Scene z) :
      (r.page.point (b ∘ r.layer + r.slope)).cut t = (Reading.coset (z.X k)).part := by
    rw [Page.cut_point, ← r.shows k]
    congr 1
    ext d
    cases s with
    | line => exact hk _ (r.bound d)
    | col => exact not_iff_not.mp ((hk _ (r.bound d)).trans not_not.symm)
  exact (cut r).trans (cut r').symm

theorem slope_eq : r.page.point r.slope = r'.page.point r'.slope := by
  rw [← zero_add r.slope, ← zero_add r'.slope]
  exact bump r r' (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)

def seat : r.D → ι := z.who ∘ r.layer

def intent (i : ι) : r.D → ℝ := (flip s {d | r.seat d = i}).indicator 1

theorem intent_eq (i : ι) :
    r.page.point (r.intent i + r.slope) = r'.page.point (r'.intent i + r'.slope) := by
  let M := flip s {j | z.who j = i}
  have eq (r : Scene z) : r.intent i = M.indicator (1 : ℕ → ℝ) ∘ r.layer := by
    ext d
    cases s <;> rfl
  rw [eq r, eq r']
  exact bump _ _ _ (fun j ↦ by by_cases hj : j ∈ M <;> simp [hj])

end Scene
end OAI.Combinatorics.Langlands.StairAux
