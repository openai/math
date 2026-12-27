module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Compatible
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Density from grids

* General field lemma refining mathlib transvection induction: only one specified
  diagonal with the given determinant is needed (all entries but one equal to 1).
* Finite products of self-grid maps are dense in |det|=1.
* Bookkeeping of their dyadic denominators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Matrix Filter
open scoped Topology

variable {α : Type*} [DecidableEq α] [Fintype α]

section Generation

variable {K : Type*} [Field K]

lemma two_place_diagonal {i j : α} (h : i ≠ j) {x : K} (hx : x ≠ 0) :
    diagonal (fun k => if k = i then x else if k = j then x⁻¹ else 1) =
      transvection i j (x-1) * transvection j i 1 *
        transvection i j (x⁻¹-1) * transvection j i (-x) := by
  set D : Matrix α α K := diagonal _
  suffices E : D * transvection j i x * transvection i j (-(x⁻¹-1)) =
      transvection i j (x-1) * transvection j i 1 by
    rw [← E, Matrix.mul_assoc (D * _), transvection_mul_transvection_same _ _ h,
      neg_add_cancel, transvection_zero, Matrix.mul_one, Matrix.mul_assoc,
      transvection_mul_transvection_same _ _ h.symm, add_neg_cancel,
      transvection_zero, Matrix.mul_one]
  rw [Matrix.mul_assoc]
  ext a b
  unfold D
  rw [diagonal_mul]
  simp only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    single_mul_single_same, Matrix.add_apply, one_apply, single_apply]
  rcases eq_or_ne a i with rfl | ha
  · simp [h.symm]
    split_ifs <;> field_simp <;> ring
  rcases eq_or_ne a j with rfl | ha'
  · simp [h,h.symm]
    split_ifs <;> field_simp <;> ring
  · simp [ha,ha',ha.symm,ha'.symm]

lemma pivot_induction (P : Matrix α α K → Prop) (M : Matrix α α K)
    (hM : M.det ≠ 0) (p : α)
    (hd : P (diagonal (fun k ↦ if k = p then M.det else 1)))
    (ht : ∀ i j, i ≠ j → ∀ c, P (transvection i j c))
    (hm : ∀ A B, P A → P B → P (A*B)) :
    P M := by
  refine diagonal_transvection_induction P M ?_ (fun t ↦ ht _ _ t.hij _) hm
  suffices ∀ (s : Finset α), p ∉ s → ∀ D : α → K, (diagonal D).det = M.det →
      (∀ k, k ≠ p → k ∉ s → D k = 1) → P (diagonal D) by
    intro D h
    refine this (Finset.univ.erase p) (by simp) D h ?_
    exact fun k hk h => (h (by simp [hk])).elim
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    intro D h he
    rw [det_diagonal, Finset.prod_eq_single p (fun k _ h ↦ he k h (by simp)) (by simp)] at h
    convert hd using 2
    funext k
    split
    · subst k; exact h
    · exact he k (by assumption) (by simp)
  | @insert i s hi ih =>
    intro D h he
    rw [Finset.mem_insert,not_or] at hs
    have hip := Ne.symm hs.1
    have hn : D i ≠ 0 := by
      rw [det_diagonal] at h
      exact Finset.prod_ne_zero_iff.mp (h.symm ▸ hM) i (Finset.mem_univ _)
    let E : α → K := fun k ↦ if k = i then 1 else if k = p then D i * D k else D k

    let F : α → K := fun k ↦ if k = i then D i else if k = p then (D i)⁻¹ else 1
    have heq : diagonal D = diagonal F * diagonal E := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      dsimp only [F, E]
      split_ifs
      · subst k; simp
      · rw [inv_mul_cancel_left₀ hn]
      · rw [_root_.one_mul]
    have hf : (diagonal F).det = 1 ∧ P (diagonal F) := by
      dsimp only [F]
      rw [two_place_diagonal hip hn]
      constructor
      · simp only [det_mul, det_transvection_of_ne _ _ hip,
          det_transvection_of_ne _ _ hip.symm, _root_.one_mul]
      · exact hm _ _ (hm _ _ (hm _ _ (ht _ _ hip _) (ht _ _ hip.symm _))
          (ht _ _ hip _)) (ht _ _ hip.symm _)
    rw [heq,det_mul,hf.1, _root_.one_mul] at h
    rw [heq]
    refine hm _ _ hf.2 (ih hs.2 E h ?_)
    intro k hp hk
    by_cases hki : k = i
    · simp [E,hki]
    · simp [E,hki,hp,he k hp (by simp [hki,hk])]

end Generation

/-- Finite product of compatible self-grid matrices. -/
inductive GridWord : Matrix α α ℝ → Prop
  | of {g r} : GridIso g r r → GridWord g
  | mul {g g'} : GridWord g → GridWord g' → GridWord (g * g')

namespace GridWord

variable {g : Matrix α α ℝ}

lemma one : GridWord (1 : Matrix α α ℝ) := .of (.one 0)

lemma inv (h : GridWord g) : GridWord g⁻¹ := by
  induction h with
  | of h => exact .of h.inv
  | mul _ _ ih jh => rw [Matrix.mul_inv_rev]; exact jh.mul ih

lemma abs_det (h : GridWord g) : |g.det| = 1 := by
  induction h with
  | of h => simp [h.abs_det]
  | mul _ _ ih jh => simp [det_mul,abs_mul,ih,jh]

lemma det (h : GridWord g) : g.det ≠ 0 :=
  abs_ne_zero.mp (h.abs_det ▸ one_ne_zero)

lemma grid (h : GridWord g) (k : ℤ) :
    ∃ l, GridMap g (fun _ ↦ l) (fun _ ↦ k) := by
  induction h generalizing k with
  | @of g r h =>
    obtain ⟨a,ha⟩ := (Set.finite_range r).bddBelow
    obtain ⟨b,hb⟩ := (Set.finite_range r).bddAbove
    refine ⟨b+(k-a), (h.fwd.shift (k-a)).mono
      (fun i ↦ add_le_add (hb ⟨i,rfl⟩) le_rfl) (fun i ↦ ?_)⟩
    have hai : a ≤ r i := ha ⟨i,rfl⟩
    change k ≤ r i + (k-a)
    omega
  | mul _ _ ih jh =>
    obtain ⟨l,hl⟩ := ih k
    obtain ⟨m,hm⟩ := jh l
    exact ⟨m,hl.mul hm⟩

lemma grid' (h : GridWord g) (l : ℤ) :
    ∃ k, GridMap g (fun _ ↦ l) (fun _ ↦ k) := by
  obtain ⟨m,hm⟩ := h.grid 0
  exact ⟨l-m, by simpa using hm.shift (l-m)⟩

lemma diagSign {d : α → ℝ} (hd : ∀ i, |d i| = 1) : GridWord (diagonal d) := by
  have h : GridMap (diagonal d) 0 0 := by
    intro i j
    rw [diagonal_apply]
    split
    · simp only [Pi.zero_apply, sub_self]
      have h : (1:ℝ) ∈ dyGrid 0 := by simpa using two_mem_dyGrid 0
      rcases (abs_eq (by norm_num)).mp (hd i) with h'|h'
      · exact h'.symm ▸ h
      · rw [h']; exact (dyGrid 0).neg_mem h
    · exact (dyGrid _).zero_mem
  refine .of (.ofLeftInv h h ?_)
  rw [diagonal_mul_diagonal]
  simp [← sq, ← sq_abs (d _), hd]

lemma elementary {i j : α} (h : i ≠ j) {x : ℝ} {k : ℤ} (hx : x ∈ dyGrid k) :
    GridWord (transvection i j x) := by
  let r : α → ℤ := fun p ↦ if p=i then k else 0
  have hg (t) (ht : t ∈ dyGrid k) : GridMap (transvection i j t) r r := by
    refine (GridMap.one r).add ?_
    intro a b
    rw [single_apply]

    split
    next hh => rcases hh with ⟨rfl,rfl⟩; simpa [r,h.symm]
    · exact (dyGrid _).zero_mem
  refine .of (.ofLeftInv (hg x hx) (hg (-x) ((dyGrid k).neg_mem hx)) ?_)
  rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]

private lemma tendsto_approx (x : ℝ) :
    Tendsto (fun n : ℕ ↦ dyFloor (-n) x) atTop (𝓝 x) := by
  have hi : Tendsto (fun n : ℕ ↦ (2:ℝ)^(-(n:ℤ))) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have hl := (tendsto_const_nhds (x := x)).sub hi
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n ↦ sub_le_comm.mp (sub_dyFloor (-n) x).2.le) (fun _ ↦ dyFloor_le ..)

/-- Approximate any absolute determinant one matrix by grid words. -/
lemma approx (hg : |g.det| = 1) :
    ∃ w : ℕ → Matrix α α ℝ, (∀ n, GridWord (w n)) ∧ Tendsto w atTop (𝓝 g) := by
  cases isEmpty_or_nonempty α
  · rw [show g = 1 from Subsingleton.elim ..]
    exact ⟨fun _ ↦ 1,fun _ ↦ one,tendsto_const_nhds⟩
  let P (g : Matrix α α ℝ) :=
    ∃ w : ℕ → Matrix α α ℝ, (∀ n, GridWord (w n)) ∧ Tendsto w atTop (𝓝 g)
  refine pivot_induction P g (abs_ne_zero.mp (hg ▸ one_ne_zero)) (Classical.arbitrary α) ?_ ?_ ?_
  · refine ⟨fun _ ↦ _,fun _ ↦ diagSign ?_,tendsto_const_nhds⟩
    intro i
    split
    · exact hg
    · exact abs_one

  · intro i j h x
    have hc : Continuous (transvection i j (R := ℝ)) := by
      apply continuous_matrix
      intro a b
      simp only [transvection,Matrix.add_apply,single_apply]
      split <;> fun_prop
    exact ⟨_, fun n ↦ elementary h (dyFloor_mem ..), (hc.tendsto x).comp (tendsto_approx x)⟩
  · rintro A B ⟨u,hu,tu⟩ ⟨v,hv,tv⟩
    exact ⟨_,fun n ↦ (hu n).mul (hv n), tu.mul tv⟩

/-- A sequentially closed submonoid condition checked on self-grid matrices extends
to all matrices of absolute determinant one. -/
lemma extend (P : Matrix α α ℝ → Prop)
    (hc : ∀ g, |g.det| = 1 → ∀ w : ℕ → Matrix α α ℝ, Tendsto w atTop (𝓝 g) →
      (∀ n, |(w n).det| = 1) → (∀ n, P (w n)) → P g)
    (hm : ∀ a b, |a.det| = 1 → |b.det| = 1 → P a → P b → P (a*b))
    (hb : ∀ a r, GridIso a r r → P a)
    (hg : |g.det| = 1) : P g := by
  obtain ⟨w,hw,tw⟩ := approx hg
  refine hc g hg w tw (fun n ↦ (hw n).abs_det) fun n ↦ ?_
  have hn := hw n
  generalize w n = a at hn ⊢
  induction hn with
  | of ha => exact hb _ _ ha
  | mul ha hb ia ib => exact hm _ _ ha.abs_det hb.abs_det ia ib

end GridWord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
