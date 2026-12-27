module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq

/-!
# Revealing simultaneous coordinates on a slot

For guard transport one needs the spotlight (change to window coordinates,
elsewhere inverting pins) **at the same time on all relevant axes**, not
just the étale coordinates. Detection after such comparison works under
simple anchoring hypotheses (`Stable` axiswise):

* A spectator can be tested after inverting the coordinate.
* In the anchored case the two tests amount to (a) looking on the
  window quotient, and (b) away (inverting the coordinate).
  More precisely: for `X` our slot, `c` the window cut and
  `q + nc` killing `X` (`q` disjoint from `c`),
  the guard vanishing `g` to be proved is detected by tests
  `g + q` and `g + mc` (`both`). In the first test `q` covers
  restriction through the quotient for `nc`. In the second we don't
  have to further quotient by `q`; we can just budget the cost of
  the ordinary-coordinate round-trip into `mc`.
* For several axes these pairs of tests still detect: `axes`. Take
  `m` large enough (per axis) to cover round-trip for any spotlight,
  i.e., regardless of which axes are tested with windows. To discharge
  simultaneous tests: a spotlight on the chosen joint window, with
  round-trip costs only on the complementary axes (`spot`); then pay
  the cost to pass through this quotient (`pay`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD P2 P3 Patch SharedCat QSlot
open scoped BSD.SharedCat.Cut

namespace BSD.P4.Reveal

variable {I T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C : Type*} [Category* C] [Abelian C]
  {g c : Cut T} {X : T ⥤ C}

/-- A spectator (c regular); or anchored by a kill that splits as a window
cut plus an away cut. -/
@[expose] public def Stable (X : T ⥤ C) (c : Cut T) : Prop :=
  Reg X c ∨ ∃ q, ∃ n : ℕ, Killed X (q + n • c) ∧ CartSq X q c

/-- Test shift (d,e), paid as d to reveal the window, or e for a spectator
or the away part. -/
private def Test (X : T ⥤ C) (c : Cut T) (m : ℕ) (d e : Cut T) : Prop :=
  (∃ n : ℕ, Killed X (d + n • c)) ∨ m • c ≤ e

public lemma both {p q : Cut T} (hc : CartSq X p q)
    (hp : Killed X (g + p)) (hq : Killed X (g + q)) : Killed X g := by
  intro t
  have aux {d : Cut T} (h : Killed X (g + d)) :
      inc X g t ≫ X.map (stepR t d) = 0 ≫ X.map (stepR t d) := by
    rw [zero_comp, inc, ← X.map_comp]
    exact h.eq_zero _ (by change t - g + (g.val + _) ≤ _; rw [← add_assoc, sub_add_cancel])
  exact (hc t).hom_ext (aux hp) (aux hq)

private lemma axis (h : Stable X c) (m : ℕ)
    (all : ∀ d e, Test X c m d e → Killed X (g + (d + e))) : Killed X g := by
  have hOut : Killed X (g + m • c) := by simpa using all 0 _ (.inr le_rfl)
  rcases h with r|⟨q,n,hk,hc⟩
  · intro t
    have := (r.nsmul m).mono_map (stepR t (m • c)) le_rfl
    rw [← cancel_mono (X.map (stepR t (m • c))), zero_comp, inc, ← X.map_comp]
    exact hOut.eq_zero _ (by change t - g + (g.val + _) ≤ _; rw [← add_assoc, sub_add_cancel])
  · have hIn : Killed X (g + q) := by simpa using all q 0 (.inl ⟨_,hk⟩)
    have a (k : ℕ) : CartSq X q (k • c) := by
      induction k with
      | zero => simpa using CartSq.zero_right X q
      | succ k ih => rw [succ_nsmul]; exact ih.add_right hc
    exact both (a m) hIn hOut

private lemma axes {cs : I → Cut T} (h : ∀ i, Stable X (cs i))
    (m : I → ℕ) (s : Finset I)
    (all : ∀ d e : I → Cut T, (∀ i ∈ s, Test X (cs i) (m i) (d i) (e i)) →
      Killed X (g + ∑ i ∈ s, (d i + e i))) : Killed X g := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simpa using all 0 0 (by simp)
  | @insert i s hi ih =>
    refine axis (h i) (m i) fun a b hab => ih fun d e de => ?_
    have hne (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hi hj
    have z := all (Function.update d i a) (Function.update e i b) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa using hab
      · simpa [hne j hj] using de j hj)
    rwa [Finset.sum_insert hi, Function.update_self, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl (g := fun j => d j + e j) (fun j hj => by simp [hne j hj])] at z

/-- If the complementary d-shift reveals on a further quotient, its
guards pull back after paying d. -/
public lemma pay {d : Cut T} {qs : List (Cut T)}
    (reveal : ∀ q ∈ qs, Killed X (q + d)) (seen : Killed (QSlot X qs) g) :
    Killed X (g + d) := by
  intro t
  let f := inc X d t
  have hf : Kills X qs f := by
    intro q hq
    unfold f inc
    rw [← X.map_comp]
    refine (reveal q hq).eq_zero _ ?_
    change t - d - q + (q.val + d) ≤ _
    rw [← add_assoc, sub_add_cancel, sub_add_cancel]
  have h : t - (g+d : Cut T).val + g ≤ t - d := by
    change t - (g.val + d) + _ ≤ _
    rw [add_comm g.val, ← sub_sub, sub_add_cancel]
  let a := homOfLE ((le_add_of_nonneg_right g.2).trans h)
  rw [show inc X (g+d) t = X.map a ≫ f from X.map_comp _ _,
    ← π_desc X qs f hf, (π X qs).naturality_assoc, seen.eq_zero _ h, zero_comp, comp_zero]

variable {A : Type} [Preorder A] {N : Net I T} [Finite I]
variable {F G : T ⥤ A ⥤ C} {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] {ps : List (Cut T)}

private lemma spot {is : List I} (w : Spotlight u v s is)
    (h : Killed (QSlot F ps) g) (p : N.Live is F ps) (q : N.Live is G ps) :
    Killed (QSlot G ps) (g + (w.cost + w.cost)) := by
  intro t
  let y := t - (w.cost + w.cost : Cut T).val
  have last : y + w.cost.val + w.cost.val ≤ t :=
    (add_assoc ..).le.trans (sub_add_cancel _ _).le
  have eq : t - (g + (w.cost + w.cost) : Cut T).val = y - g := by
    rw [add_comm g]
    exact (sub_sub _ _ _).symm
  have aux (x : T) (e : x = y - g) (f : x ⟶ t) : (QSlot G ps).map f = 0 := by
    subst x
    refine ((QSlot G ps).map_comp (homOfLE (sub_le_self y g.2))
      (homOfLE (((le_add_of_nonneg_right w.cost.2).trans
        (le_add_of_nonneg_right w.cost.2)).trans last))).trans ?_
    rw [← w.out_back_app p q le_rfl last, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun _ _ => ?_
    rw [← Category.assoc, ← inc, h.comp_zero, zero_comp]
  exact aux _ eq _

/-- Detect simultaneously across all axes. -/
public theorem transfer (w : ∀ is, Spotlight u v s is)
    (b : ∀ i, Stable (QSlot G ps) (N.c i))
    (h : Killed (QSlot F ps) g) : Killed (QSlot G ps) g := by
  classical
  let := Fintype.ofFinite I
  let m (i) := Finset.univ.sup fun a : Finset I =>
    (w a.toList).k i + (w a.toList).k i
  refine axes b m Finset.univ fun d e t => ?_
  let a := Finset.univ.filter fun i => ¬ (m i • N.c i ≤ e i)
  let w' := w a.toList
  choose! n hn using (show ∀ i ∈ a.toList, ∃ n : ℕ,
      Killed (QSlot G ps) (d i + n • N.c i) from fun i hi =>
    (t i (Finset.mem_univ i)).resolve_right
      (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2)
  let qs := a.toList.map (fun i => n i • N.c i)
  have live (Y : T ⥤ A ⥤ C) : N.Live a.toList Y (qs ++ ps) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact ⟨n i, killed _ (List.mem_append_left _ (List.mem_map_of_mem hi))⟩
  have seen := spot w'
    (h.res (killed_of_subset F (List.subset_append_right qs ps))) (live _) (live _)
  rw [Finset.sum_add_distrib, add_comm (∑ i, d i), ← add_assoc]
  refine pay (qs := qs) ?_ (((seen.of_iso (appendIso G qs ps))).mono (add_le_add_right ?_ _))
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    rw [add_comm]
    exact (hn i hi).mono (add_le_add_left
      (Finset.single_le_sum (f := d) (fun _ _ => zero_le) (Finset.mem_univ i)) _)
  · rw [Spotlight.cost, ← Net.cost_add, Net.cost_eq, Net.subcost]
    apply Finset.sum_le_sum
    intro i hi
    by_cases ha : m i • N.c i ≤ e i
    · refine le_trans ?_ ha
      apply nsmul_le_nsmul_left zero_le
      exact Finset.le_sup (f := fun a : Finset I =>
        (w a.toList).k i + (w a.toList).k i) (Finset.mem_univ a)
    · have he : i ∈ a.toList := by simpa [a]
      rw [Pi.add_apply, w'.free _ he, zero_add, zero_nsmul]
      exact zero_le

end BSD.P4.Reveal

end OAI.NumberTheory.BirchSwinnertonDyer
