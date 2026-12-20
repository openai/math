module
public import OAI.NumberTheory.BSD.C04.First.Profiles.Labels
public import OAI.NumberTheory.BSD.C04.First.Geometry.Chart
public import OAI.NumberTheory.BSD.C04.Assembly.Index
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
# Arrays for detection

An array assigns a finite set of labels to each axis. Tests are placed at
all lifts of all tuples from the array. `Fills` says that off a set S of
*marked* axes the array has a designated size, for filling by
`DownRep.cut_eq_grid`. For profile detection, each marked axis has a single
label, and for wall detection it has L² labels. The filling axes have many
more: we use L³.

The bill of a test point at a given index is the total thickness of the
walls incident to the point.

* Construction `exists_wall_array`: a wall appearing on an axis has a
  detecting array.
* `exists_wall_array_fresh`: moreover, when the wall is absent from the
  index we can choose the array to have bill zero on all lifts, for large L.
* `exists_triangle_array`: detect all three walls simultaneously.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C04.First
open Label

variable {ι : Type}

section Charges
variable [Fintype ι] {pr : Set Nat.Primes}

open Classical in
/-- The sum of thicknesses at incident walls. -/
def bill (ξ : TIndex ι pr) (j : ℕ) (x : ι → Pt) : ℝ :=
  ξ.1.sum fun w t => if Hit j w x then t else (0 : ℝ)

variable {ξ : TIndex ι pr}

theorem bill_nonneg (h : 0 ≤ ξ) (j : ℕ) (x : ι → Pt) : 0 ≤ bill ξ j x := by
  apply Finsupp.sum_nonneg'
  intro w
  split
  · exact_mod_cast h.1 w
  · exact le_rfl

theorem bill_bounded (h : 0 ≤ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, bill ξ j x ≤ C := by
  refine ⟨ξ.1.sum (fun _ t => (t : ℝ)), Finsupp.sum_nonneg' (fun w => ?_), fun j x => ?_⟩
  · exact_mod_cast h.1 w
  · refine Finset.sum_le_sum fun w _ => ?_
    dsimp only
    split
    · exact le_rfl
    · exact_mod_cast h.1 w

theorem bill_zero {j x} (h : ∀ w ∈ ξ.1.support, ¬ Hit j w x) :
    bill ξ j x = 0 :=
  Finset.sum_eq_zero fun w hw => ite_eq_right (h w hw)

theorem le_bill_of_hit (h : 0 ≤ ξ) {j w x} (hw : Hit j w x) :
    (ξ.1 w : ℝ) ≤ bill ξ j x := by
  by_cases hs : w ∈ ξ.1.support
  · unfold bill Finsupp.sum
    refine le_trans ?_ (Finset.single_le_sum ?_ hs)
    · simp [hw]
    · intro v _
      dsimp only
      split
      · exact_mod_cast h.1 v
      · exact le_rfl
  · rw [Finsupp.notMem_support_iff.mp hs, Rat.cast_zero]
    exact bill_nonneg h ..

theorem bill_add (ξ η : TIndex ι pr) (j x) :
    bill (ξ + η) j x = bill ξ j x + bill η j x := by
  unfold bill
  rw [Prod.fst_add, Finsupp.sum_add_index']
  · simp
  · intro w
    by_cases h : Hit j w x <;> simp [h]

theorem bill_wall {j} {w : Wall ι} {x} (h : Hit j w x) (t : ℚ) :
    bill (TIndex.wall (pr := pr) w t) j x = t := by
  rw [bill, TIndex.wall_fst, Finsupp.sum_single_index, ite_eq_left h]
  simp

end Charges

/-- Lift all tuples in an array to full points. -/
def lifts [Fintype ι] [DecidableEq ι] (c : Chart ι) (G : ι → Finset Pt) : Finset (ι → Pt) :=
  ((Set.Finite.pi' fun i => (G i).finite_toSet).preimage'
    (f := c.act) fun _ _ => c.act_finite _).toFinset

variable {S : Finset ι} {G : ι → Finset Pt}

theorem mem_lifts [Fintype ι] [DecidableEq ι] {c : Chart ι} {x} :
    x ∈ lifts c G ↔ ∀ i, c.act x i ∈ G i := by
  rw [lifts, Set.Finite.mem_toFinset]
  rfl

/-- Entries in a given subgroup. -/
def AllIn (G : ι → Finset Pt) (A : AddSubgroup Pt) : Prop :=
  ∀ i, ∀ p ∈ G i, p ∈ A

theorem AllIn.lift [Fintype ι] [DecidableEq ι] {E : Geo} {c : Chart ι}
    (h : AllIn G (ShaFiniteness.Algebraic E)) {x} (hx : x ∈ lifts c G) :
    ∀ i, x i ∈ ShaFiniteness.Algebraic E :=
  (c.act_algebraic E x).mp fun i => h _ _ (mem_lifts.mp hx i)

/-- Filling cardinality requirement. -/
def Fills (S : Finset ι) (m : ℕ) (G : ι → Finset Pt) : Prop :=
  ∀ i, i ∉ S → (G i).card = m

/-- Marked cardinality requirement. -/
def Many (S : Finset ι) (n : ℕ) (G : ι → Finset Pt) : Prop :=
  ∀ i ∈ S, (G i).card = n

/-- Choices on marked axes. -/
abbrev Marks (S : Finset ι) (G : ι → Finset Pt) := (i : S) → G i

theorem Many.card [DecidableEq ι] {n} (h : Many S n G) :
    Fintype.card (Marks S G) = n ^ S.card := by
  rw [Fintype.card_pi]
  simp [show ∀ i : S, (G i).card = n from fun i => h i i.2]

/-- Pad with zeros. -/
def Marks.point [DecidableEq ι] (x : Marks S G) : ι → Pt :=
  fun i => if hi : i ∈ S then x ⟨i,hi⟩ else 0

theorem Marks.point_eq [DecidableEq ι] (x : Marks S G) (i : S) :
    x.point i = x i :=
  dite_eq_left i.2

theorem Marks.point_mem [DecidableEq ι] (x : Marks S G) (i) (hi : i ∈ S) :
    x.point i ∈ G i := by
  rw [Marks.point, dite_eq_left hi]
  exact (x _).property

theorem AllIn.point [DecidableEq ι] {A : AddSubgroup Pt} (h : AllIn G A)
    (x : Marks S G) (i) : x.point i ∈ A := by
  by_cases hi : i ∈ S
  · exact h i _ (x.point_mem i hi)
  · rw [Marks.point, dite_eq_right hi]
    exact A.zero_mem

/-- Choices on free axes. -/
abbrev Free (S : Finset ι) (G : ι → Finset Pt) :=
  (i : ↥((S : Set ι)ᶜ)) → G i

def Free.point [DecidableEq ι] (x : Free S G) (q : ι → Pt) : ι → Pt :=
  fun i => if hi : i ∈ S then q i else x ⟨i,hi⟩

theorem Free.point_mark [DecidableEq ι] (x : Free S G) (q : ι → Pt) (i) (hi : i ∈ S) :
    x.point q i = q i := dite_eq_left hi

theorem Free.point_free [DecidableEq ι] (x : Free S G) (q : ι → Pt) (i : ↥((S : Set ι)ᶜ)) :
    x.point q i = x i := dite_eq_right i.2

theorem Free.point_mem [DecidableEq ι] (x : Free S G) {q : ι → Pt}
    (h : ∀ i ∈ S, q i ∈ G i) (i) :
    x.point q i ∈ G i := by
  rw [Free.point]
  split
  · exact h i ‹_›
  · exact (x _).property

/-- Array requirements to create a detecting patch on S. -/
structure Patched (E : Geo) (S : Finset ι) (j : ℕ) (G : ι → Finset Pt) : Prop where
  alg : AllIn G (ShaFiniteness.Algebraic E)
  fills : Fills S (L j ^ 3) G
  many : Many S (L j ^ 2) G

private theorem exists_fill_of_grid {E : Geo} {m : ℕ} (S : Finset ι)
    (D : ι → Finset Pt) (hD : AllIn D (ShaFiniteness.Algebraic E))
    (g : ι → Fin m → Pt) (hgi : ∀ i, Function.Injective (g i))
    (hga : ∀ i k, g i k ∈ ShaFiniteness.Algebraic E) :
    ∃ G, AllIn G (ShaFiniteness.Algebraic E) ∧ Fills S m G ∧
      (∀ i ∈ S, G i = D i) ∧
      (∀ i, i ∉ S → (G i : Set Pt) = Set.range (g i)) := by
  classical
  refine ⟨fun i => if i ∈ S then D i else Finset.univ.map ⟨g i, hgi i⟩, ?_, ?_, ?_, ?_⟩
  · intro i p hp
    by_cases hi : i ∈ S
    · exact hD _ _ (by simpa [hi] using hp)
    · simp only [hi, ite_false, Finset.mem_map] at hp
      obtain ⟨k, -, rfl⟩ := hp
      exact hga i k
  · intro i hi
    simp [hi]
  · intro i hi
    simp [hi]
  · intro i hi
    simp [hi]

theorem exists_profile_array {E : Geo} (S : Finset ι) (q : ι → Pt)
    (hq : ∀ i, q i ∈ ShaFiniteness.Algebraic E) (m : ℕ) :
    ∃ G, AllIn G (ShaFiniteness.Algebraic E) ∧ Fills S m G ∧
      ∀ i ∈ S, G i = {q i} := by
  obtain ⟨g, hg, hga⟩ := Chart.alg_grid E m
  have hD : AllIn (fun i => {q i}) (ShaFiniteness.Algebraic E) := by simpa [AllIn] using hq
  obtain ⟨G, h, h', h'', -⟩ := exists_fill_of_grid S _ hD (fun _ => g)
    (fun _ => hg) (fun _ => hga)
  exact ⟨G, h, h', h''⟩

variable [Fintype ι] [DecidableEq ι] {c : Chart ι} {j : ℕ} {i : ι} {k : ℤ}

private theorem exists_div_array {E : Geo} (c : Chart ι) (j : ℕ)
    (S : Finset ι) (k : ι → ℤ)
    (g : ι → Fin (L j ^ 3) → Pt) (hgi : ∀ i, Function.Injective (g i))
    (hga : ∀ i l, g i l ∈ ShaFiniteness.Algebraic E) :
    ∃ G, Patched E S j G ∧
      (∀ i ∈ S, G i = divs j (c.v i) (k i)) ∧
      (∀ i, i ∉ S → (G i : Set Pt) = Set.range (g i)) := by
  have h : AllIn (fun i => divs j (c.v i) (k i)) (ShaFiniteness.Algebraic E) :=
    fun _ _ hp => ShaFiniteness.grid_algebraic E _ (divs_grid hp)
  obtain ⟨G, ha, hf, hd, hg⟩ := exists_fill_of_grid S _ h g hgi hga
  exact ⟨G, ⟨ha, hf, fun i hi => by rw [hd _ hi, card_divs]⟩, hd, hg⟩

theorem hit_of_lift (e : G i = divs j (c.v i) k) {x} (hx : x ∈ lifts c G) :
    Hit j ((c.v i).wall k) x :=
  (hit_wall ..).mpr (e ▸ mem_lifts.mp hx i)

theorem exists_wall_array (E : Geo) (c : Chart ι) (j : ℕ) (i : ι) (k : ℤ) :
    ∃ G, Patched E {i} j G ∧ G i = divs j (c.v i) k := by
  obtain ⟨g, hg, hga⟩ := Chart.alg_grid E (L j ^ 3)
  obtain ⟨G, h, hd, -⟩ := exists_div_array c j {i} (fun _ => k) (fun _ => g)
    (fun _ => hg) (fun _ => hga)
  exact ⟨G, h, hd i (by simp)⟩

omit [DecidableEq ι] in
theorem eventually_not_hit_parallel {w : Wall ι} {v : Col ι} (h : w ≠ v.wall k)
    (hp : w.col.Parallel v) :
    ∀ᶠ j in atTop, ∀ x, Hit j (v.wall k) x → ¬ Hit j w x := by
  obtain ⟨k', rfl⟩ := Wall.exists_wall_eq hp
  filter_upwards [ev_disjoint_divs v (k' := k') fun he => h (congrArg _ he.symm)] with j hj x
  rw [hit_wall, hit_wall]
  exact fun hx hx' => Finset.disjoint_left.mp hj hx hx'

/-- A fresh-wall array, avoiding the bill eventually. -/
theorem exists_wall_array_fresh (E : Geo) (c : Chart ι) (i : ι) (k : ℤ)
    {pr : Set Nat.Primes} (ξ : TIndex ι pr) (hz : ξ.1 ((c.v i).wall k) = 0) :
    ∃ G : ℕ → ι → Finset Pt, (∀ j, Patched E {i} j (G j)) ∧
      (∀ j, G j i = divs j (c.v i) k) ∧
      ∀ᶠ j in atTop, ∀ x ∈ lifts c (G j), bill ξ j x = 0 := by
  have aux (j) : ∃ G, Patched E {i} j G ∧ G i = divs j (c.v i) k ∧
      ∀ x ∈ lifts c G, ∀ w ∈ ξ.1.support, Hit j w x → w.col.Parallel (c.v i) := by
    obtain ⟨g, hg, hga, hp⟩ := c.avoid E (L j ^ 3) i _ (divs j (c.v i) k).finite_toSet
      ξ.1.support (L j) (L_pos j) (fun w => target j w.col w.label)
    obtain ⟨G, h, hd, hr⟩ := exists_div_array c j {i} (fun _ => k) g hg hga
    have e := hd i (by simp)
    refine ⟨G, h, e, fun x hx => hp x ?_ ?_⟩
    · rw [← e]
      exact mem_lifts.mp hx i
    · intro i' hi'
      rw [← hr i' (by simpa)]
      exact mem_lifts.mp hx i'
  choose G h e hp using aux
  refine ⟨G, h, e, ?_⟩
  have ev : ∀ᶠ j in atTop, ∀ w ∈ ξ.1.support, w.col.Parallel (c.v i) →
      ∀ x, Hit j ((c.v i).wall k) x → ¬ Hit j w x :=
    ξ.1.support.eventually_all.mpr fun w hw => eventually_all.mpr fun hpar =>
      eventually_not_hit_parallel
        (ne_of_mem_of_not_mem hw (Finsupp.notMem_support_iff.mpr hz)) hpar
  filter_upwards [ev] with j hj x hx
  exact bill_zero fun w hw hit =>
    hj w hw (hp j x hx w hw hit) x (hit_of_lift (e j) hx) hit

omit [DecidableEq ι] in
theorem hit_add {v₁ v₂ v₃ : Col ι} {k₁ k₂ : ℤ} {x}
    (e : ∀ i, v₃ i = v₁ i + v₂ i)
    (h₁ : Hit j (v₁.wall k₁) x) (h₂ : Hit j (v₂.wall k₂) x) :
    Hit j (v₃.wall (k₁ + k₂)) x := by
  rw [hit_wall, mem_divs] at h₁ h₂ ⊢
  simp only [e, add_smul, Finset.sum_add_distrib, smul_add, h₁, h₂]
  unfold target
  rw [← map_add]
  exact congrArg _ (Prod.ext (funext e).symm rfl)

theorem exists_triangle_array (E : Geo) (c : Chart ι) (j : ℕ)
    {i r : ι} (hne : i ≠ r) (k : ℤ)
    (hi : c.v i = Col.axis i) (hr : c.v r = Col.axis r) :
    ∃ G, Patched E {i, r} j G ∧
      ∀ x ∈ lifts c G,
        Hit j ((Col.axis i).wall k) x ∧
        Hit j ((Col.axis r).wall (-k)) x ∧
        Hit j ((Col.pair i r).wall 0) x := by
  obtain ⟨g, hg, hga⟩ := Chart.alg_grid E (L j ^ 3)
  obtain ⟨G, h, hd, -⟩ := exists_div_array c j {i, r} (fun p => if p = i then k else -k)
    (fun _ => g) (fun _ => hg) (fun _ => hga)
  refine ⟨G, h, fun x hx => ?_⟩
  have h₁ := hit_of_lift (hd i (by simp)) hx
  have h₂ := hit_of_lift (hd r (by simp)) hx
  rw [hi, ite_eq_left rfl] at h₁
  rw [hr, ite_eq_right hne.symm] at h₂
  exact ⟨h₁, h₂, by simpa only [add_neg_cancel] using hit_add (Col.pair_apply hne) h₁ h₂⟩

end OAI.NumberTheory.BSD.C04.First
