module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Goods
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Splitting a family: one loss, and the rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.SharedCat

namespace WSys

variable {C : Type*} [Category* C]

/-- Inks for groups of branches, and single and pair prices. -/
structure Roster (W : WSys C) (ι : Type*) where
  ink : Finset ι → W.Ink
  rate : ι → ℝ
  energy : ι → ι → ℝ

namespace Roster

variable {W : WSys C} {ι : Type*}

def swap (r : W.Roster ι) : W.swap.Roster ι where
  ink s := W.swapInk (r.ink s)
  rate := r.rate
  energy := r.energy

def width (r : W.Roster ι) (s : Finset ι) : ℝ := ∑ i ∈ s, r.rate i

lemma width_insert [DecidableEq ι] (r : W.Roster ι) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    r.width (insert i s) = r.rate i + r.width s := Finset.sum_insert hi

@[simp] lemma width_singleton (r : W.Roster ι) (i : ι) : r.width {i} = r.rate i := by simp [width]

variable [Abelian C] [Length C] [Length.Complete C]

/-- Classes whose restriction on each branch already lies in the high radial tail. -/
def watch (r : W.Roster ι) (s : Finset ι) (R : Quad) (t : ℝ) : Subobject (W.obj R) :=
  ⨅ i ∈ s, (r.ink {i} R ⊔ W.F R t)

lemma watch_le (r : W.Roster ι) {i : ι} {s : Finset ι} (hi : i ∈ s) (R : Quad) (t : ℝ) :
    r.watch s R t ≤ r.ink {i} R ⊔ W.F R t :=
  iInf₂_le i hi

lemma watch_anti (r : W.Roster ι) (s : Finset ι) (R : Quad) : Antitone (r.watch s R) :=
  fun _ _ h => iInf_mono fun _ => iInf_mono fun _ => sup_le_sup_left (W.F_anti _ h) _

variable [DecidableEq ι]

def index (r : W.Roster ι) (s : Finset ι) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s.erase i, (r.energy i j - r.rate i * r.rate j)) / 2

/-- Certificates for single vs group. -/
structure Law (r : W.Roster ι) (d M : ℝ) : Prop where
  margin : 1 ≤ M
  symm (i j : ι) : r.energy i j = r.energy j i
  strong (s : Finset ι) : W.Strong d (r.ink s) (r.width s)
  splice {i : ι} {s : Finset ι} : i ∉ s →
    W.Splice d (r.ink {i}) (r.ink s) (r.ink (insert i s))
      (r.rate i) (r.width s) M (∑ j ∈ s, r.energy i j)

variable {r : W.Roster ι} {d M : ℝ}

lemma watch_insert (r : W.Roster ι) (i : ι) (s : Finset ι) (R : Quad) (t : ℝ) :
    r.watch (insert i s) R t = (r.ink {i} R ⊔ W.F R t) ⊓ r.watch s R t :=
  Finset.iInf_insert i s _

namespace Law

variable (h : r.Law d M)
include h

lemma swap : r.swap.Law d M where
  margin := h.margin
  symm := h.symm
  strong s := (h.strong s).swap
  splice hi := (h.splice hi).swap

lemma width_nonneg (s : Finset ι) : 0 ≤ r.width s := (h.strong s).nonneg

lemma single (i : ι) : W.Strong d (r.ink {i}) (r.rate i) := by simpa using h.strong {i}

lemma antitone : Antitone r.ink := by
  intro s t st
  have more (u : Finset ι) : r.ink (u ∪ s) ≤ r.ink s := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u _ ih =>
      rw [Finset.insert_union]
      by_cases hi : i ∈ u ∪ s
      · rwa [Finset.insert_eq_of_mem hi]
      · exact (h.splice hi).right.trans ih
  simpa only [Finset.union_eq_left.mpr st] using more t

lemma le_watch (s : Finset ι) (R : Quad) (t : ℝ) :
    r.ink s R ⊔ W.F R t ≤ r.watch s R t :=
  le_iInf₂ fun _ hi => sup_le_sup_right (h.antitone (Finset.singleton_subset_iff.mpr hi) R) _

lemma index_insert {i : ι} {s : Finset ι} (hi : i ∉ s) :
    r.index (insert i s) =
    r.index s + (∑ j ∈ s, r.energy i j) - r.rate i * r.width s := by
  let f (x y : ι) := r.energy x y - r.rate x * r.rate y
  have row (j) (hj : j ∈ s) : (∑ k ∈ (insert i s).erase j, f j k) =
      f i j + ∑ k ∈ s.erase j, f j k := by
    have ne : i ≠ j := fun e => hi (e ▸ hj)
    rw [Finset.erase_insert_of_ne ne, Finset.sum_insert]
    · unfold f
      rw [h.symm i j, mul_comm (r.rate i) (r.rate j)]
    · exact fun a => hi (Finset.mem_of_mem_erase a)
  have col : (∑ j ∈ s, f i j) = (∑ j ∈ s, r.energy i j) - r.rate i * r.width s := by
    rw [width, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold index
  change (∑ x ∈ insert i s, ∑ y ∈ (insert i s).erase x, f x y) / 2 =
    (∑ x ∈ s, ∑ y ∈ s.erase x, f x y) / 2 + _ - _
  rw [Finset.sum_insert hi, Finset.erase_insert hi, Finset.sum_congr rfl row, Finset.sum_add_distrib,
    col]
  ring

/-! ### One loss

The γ estimate on its own would give cumulative loss down the recursion tree.
Apply that estimate only to the intersection of the **unfiltered** ideals.
Use β to get there with simultaneous corrections. -/

private lemma raw_tight (e : W.Exact d) (s : Finset ι) (t : ℝ) :
    ∀ᶠ R in Quad.huge, (⨅ i ∈ s, r.ink {i} R) ≤ r.ink s R ⊔ W.F R t := by
  obtain ⟨w, b, k⟩ := raw_kernel s r.ink ((h.strong ∅).zero e (by simp [width]))
    (fun _ _ hi _ => ⟨_, _, (h.splice hi).toKnot⟩)
  exact (Quad.eventually_focus w b t).mono fun _ x => k x

lemma beta {i : ι} {s : Finset ι} (hi : i ∈ s) {R : Quad} {t : ℝ}
    (c : R.Focus (r.width s) ((M - 1) * r.width s) t) :
    W.F R (t + (M - 1) * r.width s) ≤
      (r.ink {i} R ⊓ W.F R t) ⊔ (r.ink (s.erase i) R ⊓ W.F R t) := by
  have eq := r.width_insert (s := s.erase i) (i := i) (by simp)
  rw [Finset.insert_erase hi] at eq
  rw [eq] at c ⊢
  exact (h.splice (by simp)).beta c

/-- Loss in testing congruence by individual branches. -/
theorem tight (e : W.Exact d) (s : Finset ι) (t : ℝ) :
    ∀ᶠ R in Quad.huge,
      r.watch s R (t + (M - 1) * r.width s) ≤ r.ink s R ⊔ W.F R t := by
  filter_upwards [Quad.eventually_focus (r.width s) ((M - 1) * r.width s) t,
    h.raw_tight e s t] with R c g
  refine (corrections s (fun i => r.ink {i} R) (fun i => r.ink (s.erase i) R ⊓ W.F R t)
    _ ?_ ?_).trans (sup_le g (iSup₂_le fun _ _ => inf_le_right.trans le_sup_right))
  · intro i hi
    exact (r.watch_le hi R _).trans
      (sup_le le_sup_left ((h.beta hi c).trans (sup_le_sup_right inf_le_left _)))
  · intro i _ j hj ne
    exact inf_le_left.trans (h.antitone
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨ne.symm, hj⟩)) R)

/-! ### The index -/

private lemma watch_union (e : W.Exact d) {i : ι} {s : Finset ι} (hi : i ∉ s) (t : ℝ) :
    ∀ᶠ R in Quad.huge,
      (r.ink {i} R ⊔ W.F R t) ⊔ r.watch s R t = r.ink {i} R ⊔ r.ink s R := by
  let u := t - (M - 1) * r.width s
  let w := r.rate i + r.width s
  filter_upwards [h.tight e s u, Quad.eventually_focus w ((M - 1) * w) (u - (M - 1) * w)]
    with R g c
  rw [show u + (M - 1) * r.width s = t from sub_add_cancel ..] at g
  have b := (h.splice hi).beta c
  rw [sub_add_cancel] at b
  have f : W.F R u ≤ r.ink {i} R ⊔ r.ink s R :=
    b.trans (sup_le_sup inf_le_left inf_le_left)
  have v := g.trans (sup_le le_sup_right f)
  have j := h.le_watch s R t
  exact le_antisymm (sup_le (sup_le le_sup_left (le_sup_right.trans (j.trans v))) v)
    (sup_le_sup le_sup_left (le_sup_left.trans j))

theorem cost_watch (e : W.Exact d) (s : Finset ι) (t : ℝ) :
    ∀ᶠ R in Quad.huge, cost (r.watch s R t) =
      d * (r.width s * (t - R.x.lo - R.y.lo) - r.width s ^ 2 / 2 - r.index s) := by
  induction s using Finset.induction_on with
  | empty =>
    exact Eventually.of_forall fun R => by simp [watch, index, width]
  | @insert i s hi ih =>
    filter_upwards [ih, (h.single i).cost_huge e t, h.watch_union e hi t,
      Quad.eventually_wide (M * (r.rate i + r.width s))] with R g j u w
    have a := cost_inf_add_cost_sup (r.ink {i} R ⊔ W.F R t) (r.watch s R t)
    rw [← watch_insert, u, (h.splice hi).wide w, j, g] at a
    rw [r.width_insert hi, h.index_insert hi]
    exact (eq_sub_of_add_eq a).trans (by ring)

/-- Rank contributed by the radial tail from t, testing modulo the later tail
on each branch individually. -/
theorem rank (e : W.Exact d) (s : Finset ι) {t T : ℝ} (l : t + (M - 1) * r.width s ≤ T) :
    ∀ᶠ R in Quad.huge, dirDist (W.F R t) (r.watch s R T) =
      d * ((T - t) * r.width s - r.index s) := by
  filter_upwards [h.cost_watch e s T, (h.strong s).cost_huge e t, h.tight e s t] with R g j k
  have u : W.F R t ⊔ r.watch s R T = r.ink s R ⊔ W.F R t :=
    le_antisymm (sup_le le_sup_right ((r.watch_anti s R l).trans k))
      (sup_le ((le_sup_left.trans (h.le_watch s R T)).trans le_sup_right) le_sup_left)
  have a := cost_sup_add_dirDist (W.F R t) (r.watch s R T)
  rw [u, g, j, add_comm] at a
  exact (eq_sub_of_add_eq a).trans (by ring)

end Law
end Roster
end WSys
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
