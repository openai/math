module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys

/-!
# Low-degree cell cochains

Degree one: tuples on vertices; closed iff the pairs match on edges
(when both vertices of every live edge are live).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys

noncomputable section
open DC

variable {R U ι : Type} [Ring R] [Preorder U] [LinearOrder ι]
  (X : Sys R U) (S : Strip U ι)

lemma p_zero (n : ℤ) (bad : ∀ s, S.live s → n ≠ s.card) (x) :
    (X.cell S).total.p n x = 0 := by
  funext s h
  rw [cell_p, ite_eq_right (bad _ h.down)]
  rfl

lemma cls_low {n : ℤ} (bad : ∀ s, S.live s → n - 1 ≠ s.card) (x)
    (hx : (X.cell S).total.p n x = x) (dx : (X.cell S).total.d x = 0)
    (z : (X.cell S).total.cls n x = 0) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := (X.cell S).total.exists_primitive (n - 1)
    (sub_add_cancel ..) hx dx z
  rw [← hy, p_zero X S _ bad, map_zero]

lemma cls_one (no : ¬ S.live ∅) (x)
    (hx : (X.cell S).total.p 1 x = x) (dx : (X.cell S).total.d x = 0)
    (z : (X.cell S).total.cls 1 x = 0) : x = 0 :=
  X.cls_low S (fun s hs e ↦ no (by
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rwa [this] at hs)) x hx dx z

lemma ext_one (x y) (hx : (X.cell S).total.p 1 x = x)
    (hy : (X.cell S).total.p 1 y = y)
    (e : ∀ i h, x {i} h = y {i} h) : x = y := by
  refine X.cell_ext S x y hx hy (fun s h eq ↦ ?_)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  exact e i h

lemma ext_two (x y) (hx : (X.cell S).total.p 2 x = x)
    (hy : (X.cell S).total.p 2 y = y)
    (e : ∀ i j, i < j → ∀ h, x {i,j} h = y {i,j} h) : x = y := by
  apply X.cell_ext S x y hx hy
  intro s h eq
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  rcases lt_or_gt_of_ne hij with lt|lt
  · exact e i j lt h
  · revert h; rw [Finset.pair_comm]; exact e _ _ lt

lemma cochain_res (x : (X.cell S).total) {s t u : Finset ι} (e : s = t)
    (hs : S.live s) (ht : S.live t) (hu : S.live u) (a : s ⊆ u) (b : t ⊆ u) :
    X.res (S.anti hs hu a) (x s ⟨hs⟩) = X.res (S.anti ht hu b) (x t ⟨ht⟩) := by
  cases e; rfl

lemma d_vertex (x) (he : S.live ∅) (i h) :
    (X.cell S).total.d x {i} h =
      X.res (S.anti he h.down (Finset.empty_subset _)) (x ∅ ⟨he⟩) := by
  rw [cell_d, Finset.sum_singleton]
  rw [dite_eq_left (by simpa)]
  have sign : Cell.sign {i} i = 1 := by simp [Cell.sign, Finset.filter_singleton]
  rw [sign, one_smul]
  exact X.cochain_res S x (by simp) _ _ _ (Finset.erase_subset ..) (by simp)

lemma d_pair (x) {i j} (lt : i < j) (hi : S.live {i}) (hj : S.live {j}) (h) :
    (X.cell S).total.d x {i,j} h =
      X.res (S.anti hj h.down (by simp)) (x {j} ⟨hj⟩) -
      X.res (S.anti hi h.down (by simp)) (x {i} ⟨hi⟩) := by
  have a : ({i,j} : Finset ι).erase i = {j} := Finset.erase_insert (by simp [lt.ne])
  have b : ({i,j} : Finset ι).erase j = {i} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simp [lt.ne'])]
  have p : Cell.sign {i,j} i = 1 := by
    simp [Cell.sign, Finset.filter_insert, Finset.filter_singleton, not_lt.mpr lt.le]
  have q : Cell.sign {i,j} j = -1 := by
    simp [Cell.sign, Finset.filter_insert, Finset.filter_singleton, lt]
  rw [cell_d, Finset.sum_insert (by simp [lt.ne]), Finset.sum_singleton,
    dite_eq_left (a.symm ▸ hj), dite_eq_left (b.symm ▸ hi), p, q, one_smul, neg_one_smul, ← sub_eq_add_neg]
  exact congrArg₂ (· - ·)
    (X.cochain_res S x a _ _ _ (Finset.erase_subset ..) (by simp))
    (X.cochain_res S x b _ _ _ (Finset.erase_subset ..) (by simp))

lemma cell_closed_one_iff
    (live : ∀ i j, S.live {i,j} → S.live {i} ∧ S.live {j})
    (x) (hx : (X.cell S).total.p 1 x = x) :
    (X.cell S).total.d x = 0 ↔
      ∀ i j, i < j → ∀ h : S.live {i,j},
      X.res (S.anti (live i j h).1 h (by simp)) (x {i} ⟨(live i j h).1⟩) =
      X.res (S.anti (live i j h).2 h (by simp)) (x {j} ⟨(live i j h).2⟩) := by
  constructor
  · intro e i j lt h
    symm
    rw [← sub_eq_zero, ← X.d_pair S x lt _ _ ⟨h⟩, e]
    rfl
  · intro k
    refine X.ext_two S ((X.cell S).total.d x) 0
      ((X.cell S).total.homog_d (i := 1) (j := 2) rfl hx) (map_zero _) ?_
    intro i j lt h
    rw [X.d_pair S x lt (live i j h.down).1 (live i j h.down).2, k i j lt h.down, sub_self]
    rfl

/-- Degree one cochains can be constructed from vertex values. -/
lemma exists_one (z : ∀ i h, X.val (S.area {i} h)) :
    ∃ x, (X.cell S).total.p 1 x = x ∧ ∀ i h, x {i} ⟨h⟩ = z i h := by
  have k (s) (h : S.live s) :
      ∃ y : X.val (S.area s h), ∀ i (e : {i} = s) hi,
        y = X.res (S.anti hi h e.le) (z i hi) := by
    by_cases n : ∃ i, {i} = s
    · obtain ⟨i,rfl⟩ := n
      refine ⟨z i h, fun j e hj ↦ ?_⟩
      have : j = i := by simpa using e
      subst j
      rw [X.res_self]
    · exact ⟨0, fun i e _ ↦ (n ⟨i,e⟩).elim⟩
  choose y eq using k
  let x : (X.cell S).total := fun s h ↦ y s h.down
  refine ⟨(X.cell S).total.p 1 x, (X.cell S).total.pp_self _ _, ?_⟩
  intro i h
  rw [cell_p, ite_eq_left (by simp)]
  exact (eq {i} h i rfl h).trans (X.res_self _)

/-- Boundary filling from vanishing of first cohomology. -/
lemma fill (h₀ : S.live ∅) (van : (X.cell S).total.Van 1)
    (z : ∀ i h, X.val (S.area {i} h))
    (compat : ∀ i j, i < j → ∀ h : S.live {i,j}, ∀ hi hj,
      X.res (S.anti hi h (by simp)) (z i hi) =
        X.res (S.anti hj h (by simp)) (z j hj)) :
    ∃ y, ∀ i h, X.res (S.anti h₀ h (Finset.empty_subset _)) y = z i h := by
  obtain ⟨x,hx,e⟩ := X.exists_one S z
  have dx : (X.cell S).total.d x = 0 := by
    refine (X.cell_closed_one_iff S (fun i j h ↦
      ⟨S.mid h₀ h (by simp) (by simp), S.mid h₀ h (by simp) (by simp)⟩) x hx).2 ?_
    intro i j lt h
    rw [e,e]
    apply compat i j lt h
  obtain ⟨y,rfl⟩ := ((X.cell S).total.van_iff _).mp van x hx dx
  exact ⟨y ∅ ⟨h₀⟩, fun i h ↦ (X.d_vertex S y h₀ i ⟨h⟩).symm.trans (e i h)⟩

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys
