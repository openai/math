module

public import OAI.NumberTheory.Langlands.Cube.Core
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cubical vertices, edges and faces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

variable {n : ℕ}

/-- Distance from the source vertex. -/
def level (s : Vtx n) : ℕ := ∑ i, if s i then 1 else 0

abbrev Layer (n k : ℕ) := {s : Vtx n // level s = k}

/-- The arrows going into cubical differentials. -/
structure Edge (s t : Vtx n) : Prop where
  le : s ≤ t
  codim : codim s = codim t + 1

theorem sign_zero {s t : Vtx n} (h : ¬ Edge s t) : sign s t = 0 := by
  by_contra H
  exact h ⟨(edge_of_ne H).1, (edge_of_ne H).2⟩

section

variable {A : Type*} [AddCommGroup A]

/-- Extend-by-zero with the Koszul sign. -/
def inc (s t : Vtx n) (f : Edge s t → A) : A := by
  classical exact if h : Edge s t then sign s t • f h else 0

variable {s t : Vtx n}

lemma inc_zero (h : ¬ Edge s t) (f : Edge s t → A) : inc s t f = 0 :=
  dite_eq_right h

lemma inc_edge (h : Edge s t) (f : Edge s t → A) :
    inc s t f = sign s t • f h := dite_eq_left h

end

variable {s t : Vtx n}

theorem level_add_codim (s : Vtx n) : level s + codim s = n := by
  rw [level, codim, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, (1 : ℕ) := Finset.sum_congr rfl fun i _ => by cases s i <;> rfl
    _ = _ := by rw [Finset.sum_const]; simp

theorem Edge.level (h : Edge s t) : level t = level s + 1 := by
  have := h.codim
  have := level_add_codim s
  have := level_add_codim t
  omega

private lemma false_step (h : s ≤ t) (i) :
    (if t i then 0 else 1 : ℕ) ≤ if s i then 0 else 1 := by
  specialize h i
  revert h
  cases s i <;> cases t i <;> simp

theorem codim_anti (h : s ≤ t) : codim t ≤ codim s :=
  Finset.sum_le_sum fun i _ => false_step h i

theorem eq_of_codim (h : s ≤ t) (e : codim s ≤ codim t) : s = t := by
  funext i
  by_contra w
  apply not_lt_of_ge e
  refine Finset.sum_lt_sum (fun j _ => false_step h j) ⟨i, Finset.mem_univ _, ?_⟩
  specialize h i
  revert h w
  cases s i <;> cases t i <;> simp

variable (i : Fin (n+1)) (b : Bool)

@[simp] lemma face_i (s) : face i b s i = b :=
  Fin.insertNth_apply_same ..

@[simp] lemma face_succ (s j) : face i b s (i.succAbove j) = s j :=
  Fin.insertNth_apply_succAbove ..

lemma codim_face (s) : codim (face i b s) = codim s + if b then 0 else 1 := by
  unfold codim
  rw [Fin.sum_univ_succAbove _ i, add_comm]
  simp

lemma face_le {c} : face i b s ≤ face i c t ↔ b ≤ c ∧ s ≤ t := by
  constructor
  · exact fun h => ⟨by simpa using h i, fun j => by simpa using h (i.succAbove j)⟩
  · rintro ⟨bc, st⟩ j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simpa using bc
    · simpa using st k

lemma edge_same : Edge (face i b s) (face i b t) ↔ Edge s t := by
  constructor
  · rintro ⟨le, c⟩
    rw [codim_face, codim_face] at c
    exact ⟨((face_le i b).mp le).2, by omega⟩
  · rintro ⟨le, c⟩
    exact ⟨(face_le i b).mpr ⟨le_rfl, le⟩, by rw [codim_face, codim_face, c]; omega⟩

lemma edge_cross : Edge (face i false s) (face i true t) ↔ s = t := by
  constructor
  · rintro ⟨le, c⟩
    simp [codim_face] at c
    exact eq_of_codim ((face_le i false).mp le).2 c.le
  · rintro rfl
    exact ⟨(face_le ..).mpr ⟨by decide, le_rfl⟩, by simp [codim_face]⟩

lemma not_edge_back : ¬ Edge (face i true s) (face i false t) := by
  intro h
  exact (by decide : ¬ true ≤ false) ((face_le ..).mp h.le).1

/-- Specific edge in direction j. -/
structure Step (s t : Vtx n) (j : Fin n) : Prop where
  src : s j = false
  tgt : t j = true
  same : ∀ k, k ≠ j → s k = t k

lemma face_step (s) : Step (face i false s) (face i true s) i :=
  ⟨by simp, by simp, Fin.succAboveCases i (fun h => (h rfl).elim) (fun _ _ => by simp)⟩

/-- A vertex as its coordinate at i and remaining coordinates. -/
def faceEquiv : (Bool × Vtx n) ≃ Vtx (n+1) := Fin.insertNthEquiv (fun _ => Bool) i

lemma Edge.step (h : Edge s t) : ∃ j, Step s t j := by
  have ne : s ≠ t := by rintro rfl; simpa using h.codim
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    refine ⟨j, ?_⟩
    obtain ⟨⟨b,s⟩, rfl⟩ := (faceEquiv j).surjective s
    obtain ⟨⟨c,t⟩, rfl⟩ := (faceEquiv j).surjective t
    change Edge (face j b s) (face j c t) at h
    change face j b s j ≠ face j c t j at hj
    rw [face_i, face_i] at hj
    have le := ((face_le ..).mp h.le).1
    have : b = false ∧ c = true := by revert le hj; cases b <;> cases c <;> decide
    obtain ⟨rfl,rfl⟩ := this
    obtain rfl := (edge_cross _).mp h
    exact face_step ..

variable {j : Fin n}

lemma Step.sum {A : Type*} [AddCommMonoid A] (st : Step s t j)
    (f : Fin n → Bool → A) (a : A)
    (h : f j false = a + f j true) :
    (∑ k, f k (s k)) = a + ∑ k, f k (t k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), st.src,
      ← Finset.add_sum_erase _ (fun k => f k (t k)) (Finset.mem_univ j), st.tgt,
      h, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun k hk => congrArg _ (st.same k (Finset.mem_erase.mp hk).1)

lemma Step.ne (h : Step s t j) : s j ≠ t j := by rw [h.src, h.tgt]; decide

lemma Step.edge (h : Step s t j) : Edge s t where
  le k := by
    obtain rfl | w := eq_or_ne k j
    · rw [h.src, h.tgt]; exact (by decide : false ≤ true)
    · exact (h.same k w).le
  codim := by
    rw [add_comm]
    exact h.sum (fun _ b => if b then 0 else 1) 1 rfl

lemma Step.sign (h : Step s t j) : sign s t = parity s j := by
  rw [Cube.sign, ite_eq_left ⟨h.edge.le, h.edge.codim⟩, Finset.sum_eq_single j, ite_eq_left h.ne]
  · intro k _ w; simp [h.same k w]
  · simp

lemma Step.face_step (h : Step s t j) : Step (face i b s) (face i b t) (i.succAbove j) where
  src := by simp [h.src]
  tgt := by simp [h.tgt]
  same := Fin.succAboveCases i (fun _ => by simp) (fun k w => by
    simpa using h.same k (fun e => w (congrArg _ e)))

lemma parity_sq (s : Vtx n) (j) : parity s j * parity s j = 1 := by
  rw [parity, ← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma Edge.sign_sq (h : Edge s t) : sign s t * sign s t = 1 := by
  obtain ⟨_, h⟩ := h.step
  rw [h.sign, parity_sq]

end OAI.NumberTheory.Langlands.Cube
