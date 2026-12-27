module

public import Mathlib.Data.Fin.Tuple.Sort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix.Lane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

/-!
# One-call sorting switch

A short tape suffices to realize a sorting permutation. Given addresses
and output records, test monotonicity of key with addresses as secondary
key. This test is local. With tape check there is then exactly one
permutation.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
noncomputable section
open scoped Classical

variable {A B : Type} {g p D : ℕ} {r : Rate}

private def combined (a : A → Fin D) (x : Word g → A) (i : Word g) :=
  finProdFinEquiv (a (x i), i)

/-- Sort by key, breaking ties by index. -/
def arranged (a : A → Fin D) (x : Word g → A) (i : Word g) :=
  x (Tuple.sort (combined a x) i)

lemma shuffle_arranged (a : A → Fin D) (x : Word g → A) : Shuffle x (arranged a x) := by
  exact .relabel x _

lemma monotone_arranged (a : A → Fin D) (x : Word g → A) :
    Monotone (fun i ↦ a (arranged a x i)) := by
  have w : Monotone (fun i : Fin (D * 2^g) ↦ (finProdFinEquiv.symm i).1) :=
    fun _ _ h ↦ Nat.div_le_div_right h
  intro i j l
  simpa [Function.comp,combined,arranged] using w (Tuple.monotone_sort (combined a x) l)

/-- Local assertion at the verifier. -/
private abbrev Ordered (a : A → Fin D) (y : Word g → A) (t : Word g → Word g) : Prop :=
  Monotone (fun i ↦ finProdFinEquiv (a (y i), t i))

private def tape (e : A → BitVec p) (x y : Word g → A)
    (t : Word g → Word g) : TagTape g p :=
  (t, fun i ↦ e (x i), fun i ↦ e (y i))

private lemma ordered_iff (a : A → Fin D) (x y : Word g → A)
    {e : A → BitVec p} (ie : Function.Injective e) (t : Word g → Word g) :
    Ordered a y t ∧ (tape e x y t).Valid ↔
    arranged a x = y ∧ ⇑(Tuple.sort (combined a x)) = t := by
  constructor
  · rintro ⟨ord, bij, h⟩
    have yx (i) : y i = x (t i) := ie (h i)
    have f : Monotone (combined a x ∘ Equiv.ofBijective t bij) := by
      simp only [Ordered,yx] at ord
      exact ord
    have eq (i) : Tuple.sort (combined a x) i = t i :=
      congrArg Prod.snd (finProdFinEquiv.injective
        (congrFun (Tuple.unique_monotone (Tuple.monotone_sort _) f) i))
    exact ⟨funext (fun i ↦ by rw [arranged,eq,yx]), funext eq⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨Tuple.monotone_sort (combined a x),
      (Tuple.sort (combined a x)).bijective,fun _ ↦ rfl⟩

lemma wired_concat : Wired (fun x : Fin D × Word g ↦ finProdFinEquiv x) := by
  refine .of_finVal (.natBits fun i ↦ ?_)
  have e (x : Fin D × Word g) :
      (finProdFinEquiv x).val.testBit i =
        if i < g then x.2.val.testBit i else x.1.val.testBit (i-g) := by
    change (x.2.val + _).testBit i = _
    rw [add_comm,Nat.testBit_two_pow_mul_add _ x.2.isLt]
  by_cases h : i < g
  · simp_rw [e,_root_.ite_eq_left h]
    exact (Wired.bit _).comp (Wired.finVal.comp Wired.id.snd)
  · simp_rw [e,_root_.ite_eq_right h]
    exact (Wired.bit _).comp (Wired.finVal.comp Wired.id.fst)

variable [View B] [Fintype B] {m n k : ℕ}

private lemma easy_target [View A] {u : B → A} (h : Easy k (fun _ : B ↦ 1))
    (w : Runs m u) (t : A) :
    Easy (k+m) (fun x ↦ if u x = t then 1 else 0) := by
  have p : Runs m (fun x ↦ (x,u x)) := Reads.both w
  simpa [ite_and] using (h.map_runs p).pull
    (Wired.id.pair (.const t)) Wired.id.fst (fun _ ↦ rfl)

private lemma easy_order {u : B → Fin n → Fin D}
    (h : Easy k (fun _ : B ↦ 1))
    (w : Runs m u) (l : D ≤ 2^p) (hn : 0 < n) :
    Easy (k+(m+n*(64*(p+1)))) (fun x ↦ if Monotone (u x) then 1 else 0) := by
  cases n with
  | zero => omega
  | succ n =>
    let test (a : Fin (n+1) → Fin D) (i : Fin n) :=
      decide (a i.castSucc ≤ a i.succ)
    have wt : Runs ((n+1)*(64*(p+1))) test := by
      refine (Reads.pi_const (c := 64*(p+1)) ?_).mono
        (Nat.mul_le_mul_right _ (by simp))
      intro i
      let val (j : Fin (n+1)) (a : Fin (n+1) → Fin D) := (a j).val
      have wv (j) : Wired (val j) := Wired.finVal.comp (Wired.id.app _)
      have b (j a) : val j a < 2^p := (a j).isLt.trans_le l
      rw [← zero_add (64*(p+1))]
      exact (Reads.wired _ ((wv i.castSucc).pair (wv i.succ))).trans
        (Honors.nat_le (b _) (b _)).reads
    simpa [test, Fin.monotone_iff_le_succ, funext_iff] using
      easy_target h (w.trans wt) (fun _ ↦ true)

private abbrev Play (g : ℕ) (A : Type) :=
  ((Word g → A) × (Word g → A)) × (Word g → Word g)

variable [View A] [Fintype A] {a : A → Fin D}

private lemma easy_check (h : Ready r) (box : Box r.p A)
    (wa : Runs (128*r.p) a) (l : D ≤ 2^r.p) :
    Easy (2^r.g * r.price)
      (fun p : Play r.g A ↦ if Ordered a p.1.2 p.2 then 1 else 0) := by
  let key (p : Play r.g A) (i : Word r.g) := finProdFinEquiv (a (p.1.2 i), p.2 i)
  have w : Runs (Fintype.card (Word r.g) * (128*r.p)) key := by
    refine Reads.pi_const fun i ↦ ?_
    have z : Runs (128*r.p) (fun p : Play r.g A ↦ a (p.1.2 i)) := by
      rw [← zero_add (128*r.p)]
      exact Runs.trans (Reads.wired _ (Wired.id.fst.snd.app i)) wa
    exact (Reads.pair z (Reads.wired _ (Wired.id.snd.app i))).map wired_concat
  have ld : D * 2^r.g ≤ 2^(r.p+r.p) := by
    rw [pow_add]; exact Nat.mul_le_mul l (Nat.pow_le_pow_right (by decide) h.width)
  have b := box.fun_type (Word r.g)
  have c := ((Box.fin _).mono h.width).fun_type (Word r.g)
  have e := easy_order ((b.prod b).prod c).easy w ld (Nat.two_pow_pos _)
  unfold Ordered
  refine e.mono ?_
  simp only [Word,Fintype.card_fin,← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have hp := h.pos
  have := h.toPriced.plenty
  omega

/-- One short sorting switch. -/
lemma switch (h : Ready r) (box : Box r.p A)
    (wa : Runs (128*r.p) a) (l : D ≤ 2^r.p) :
    Route r (2^r.g) (arranged (g := r.g) a) := by
  obtain ⟨e,we,ie⟩ := box.thin.pack
  have w : Wired (fun p : Play r.g A ↦ tape e p.1.1 p.1.2 p.2) :=
    Wired.id.snd.pair (.pair (.pi fun i ↦ we.comp (Wired.id.fst.fst.app i))
      (.pi fun i ↦ we.comp (Wired.id.fst.snd.app i)))
  refine ⟨Light.one h.fan
    ((OpenFor.apply_wired (easy_check h box wa l) w).sum_right.congr ?_), shuffle_arranged a⟩
  rintro ⟨x,y⟩
  have eq (t) :
      (if Ordered a y t then 1 else 0) * (tape e x y t).wt =
        (if arranged a x = y ∧ ⇑(Tuple.sort (combined a x)) = t then 1 else 0) := by
    simp only [← ordered_iff a x y ie]
    by_cases u : Ordered a y t <;> simp [TagTape.wt,u]
  simp [eq,ite_and,Finset.sum_ite_irrel]

lemma switch_wired (h : Ready r) (box : Box r.p A)
    (wa : Wired a) (l : D ≤ 2^r.p) :
    Route r (2^r.g) (arranged (g := r.g) a) :=
  switch h box ((Reads.wired _ wa).mono (Nat.zero_le _)) l

lemma leaf : Leaf := by
  intro r h A _ _ box a wa
  refine ⟨_, switch_wired h box wa (Nat.pow_le_pow_right (by decide) h.width), fun x hx i ↦ ?_⟩
  let e : Equiv.Perm (Word r.g) :=
    Equiv.ofBijective _ (((shuffle_arranged a x).map a).bij hx)
  have p : e = 1 := e.monotone_iff.mp (monotone_arranged a x)
  exact DFunLike.congr_fun p i

end
noncomputable section
open scoped Classical

/-! ## Counting tools for sorted switches -/

variable {A C I J : Type} [Fintype I] [Fintype J] {n d m : ℕ}

/-- Count satisfying a predicate, independent of decidable instance. -/
def tally (P : I → Prop) := ∑ i, if P i then 1 else 0

lemma tally_sum (P : I → Prop) [DecidablePred P] :
    tally P = ∑ i, if P i then 1 else 0 := by
  unfold tally
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : P i <;> simp [h]

lemma tally_bool (P : I → Bool) : tally (fun i ↦ P i = true) = ∑ i, (P i).toNat := by
  rw [tally_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by cases P i <;> rfl

lemma tally_filter (P : I → Prop) [DecidablePred P] :
    tally P = (Finset.univ.filter P).card := by simp [tally_sum]

lemma tally_card (P : I → Prop) [DecidablePred P] :
    tally P = Fintype.card {i // P i} := by simp [tally_filter,Fintype.card_subtype]

lemma tally_const (P : Prop) [Decidable P] :
    tally (fun _ : I ↦ P) = if P then Fintype.card I else 0 := by
  by_cases h : P <;> simp [tally,h]

lemma tally_true (P : I → Prop) (h : ∀ i, P i) : tally P = Fintype.card I := by simp [tally,h]

lemma tally_false (P : I → Prop) (h : ∀ i, ¬ P i) : tally P = 0 := by simp [tally,h]

lemma tally_le_card (P : I → Prop) : tally P ≤ Fintype.card I := by
  rw [tally_filter]
  exact Finset.card_le_univ _

lemma tally_not (P : I → Prop) : tally P + tally (fun i ↦ ¬ P i) = Fintype.card I := by
  simp [tally_filter,Finset.card_filter_add_card_filter_not]

lemma tally_le_add {P Q R : I → Prop} (h : ∀ i, P i → Q i ∨ R i) :
    tally P ≤ tally Q + tally R := by
  unfold tally
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    by_cases z : P i
    · rcases h i z with hz | hz <;> simp [z,hz]
    · simp [z]

lemma tally_le_one {P : I → Prop} (h : ∀ i j, P i → P j → i = j) : tally P ≤ 1 := by
  rw [tally_filter]
  exact Finset.card_le_one.mpr fun i hi j hj ↦ h i j (by simpa using hi) (by simpa using hj)

lemma tally_equiv (e : I ≃ J) (P : I → Prop) (Q : J → Prop)
    (h : ∀ i, P i ↔ Q (e i)) : tally P = tally Q := by
  unfold tally
  exact Fintype.sum_equiv e _ _ (fun i ↦ by simp [h])

lemma Shuffle.count {x : I → A} {y : J → A} (s : Shuffle x y) (P : A → Prop) :
    tally (fun j ↦ P (y j)) = tally (fun i ↦ P (x i)) := by
  obtain ⟨e,h⟩ := s
  exact tally_equiv e _ _ (fun i ↦ by rw [h])

lemma tally_prod (P : I × J → Prop) :
    tally P = ∑ i, tally (fun j ↦ P (i,j)) := by
  unfold tally
  rw [Fintype.sum_prod_type]

lemma tally_prod' (P : I × J → Prop) :
    tally P = ∑ j, tally (fun i ↦ P (i,j)) := by
  unfold tally
  rw [Fintype.sum_prod_type,Finset.sum_comm]

lemma tally_le_keys {col : I → J} {n : ℕ} (h : ∀ j, tally (fun i ↦ col i = j) ≤ n)
    (P : J → Prop) :
    tally (fun i ↦ P (col i)) ≤ tally P * n := by
  calc
    _ = ∑ j, if P j then tally (fun i ↦ col i = j) else 0 := by
      unfold tally
      simp_rw [Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single (col i)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
    _ ≤ _ := by
      rw [tally_sum P,Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ by by_cases z : P j <;> simp [z,h]

lemma mono_tally_lt [Preorder C] {f : Fin n → C} (h : Monotone f) (i : Fin n) (c : C) :
    i.val < tally (fun j ↦ f j < c) ↔ f i < c := by
  rw [tally_filter]
  exact Tuple.lt_card_lt_iff_apply_lt_of_monotone h

/-- Row-major split into batches. -/
def grid (e : m*d = n) : Fin m × Fin d ≃ Fin n :=
  finProdFinEquiv.trans (finCongr e)

lemma grid_val (e : m*d = n) (i : Fin m) (j : Fin d) :
    (grid e (i,j)).val = j.val + d * i.val := by rfl

lemma grid_row (e : m*d = n) {i j : Fin m} (h : i < j) (a b : Fin d) :
    grid e (i,a) < grid e (j,b) := by
  have l : d*i.val + d ≤ d*j.val := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  rw [Fin.lt_def, grid_val, grid_val]
  omega

lemma grid_col (e : m*d = n) (i : Fin m) {a b : Fin d} (h : a ≤ b) :
    grid e (i,a) ≤ grid e (i,b) := by
  rw [Fin.le_def, grid_val, grid_val]
  omega

/-- Scatter one batch at a time, round-robin to d columns.
Any particular color occurs almost the same number of times per column. -/
lemma scatter [PartialOrder C] (e : m*d = n) {f : Fin n → C}
    (h : Monotone f) (c : C) (a : Fin d) :
    d * tally (fun i ↦ f (grid e (i,a)) = c) ≤ tally (fun i ↦ f i = c) + d := by
  let ok (a) (i) := f (grid e (i,a)) = c
  have pair (b : Fin d) : tally (ok a) ≤ tally (ok b) + 1 := by
    have unique (i j) (hi : ok a i ∧ ¬ok b i) (hj : ok a j ∧ ¬ok b j) : ¬ i < j := by
      intro ij
      unfold ok at hi hj
      rcases le_total a b with l | l
      · exact hi.2 (le_antisymm ((h (grid_row e ij b a).le).trans hj.1.le)
          (hi.1.ge.trans (h (grid_col e i l))))
      · exact hj.2 (le_antisymm ((h (grid_col e j l)).trans hj.1.le)
          (hi.1.ge.trans (h (grid_row e ij a b).le)))
    refine (tally_le_add (Q := ok b) (R := fun i ↦ ok a i ∧ ¬ok b i)
      (fun i h ↦ by by_cases t : ok b i <;> simp [t,h])).trans ?_
    exact Nat.add_le_add_left (tally_le_one (fun i j hi hj ↦
      le_antisymm (le_of_not_gt (unique j i hj hi)) (le_of_not_gt (unique i j hi hj)))) _
  rw [← tally_equiv (grid e) (fun p ↦ ok p.2 p.1) _ (fun _ ↦ Iff.rfl), tally_prod']
  simpa [ok,Finset.sum_add_distrib] using (Finset.sum_le_sum (s := Finset.univ) fun b _ ↦ pair b)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Radix
