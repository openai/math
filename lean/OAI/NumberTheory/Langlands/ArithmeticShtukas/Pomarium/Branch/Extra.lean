module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.BranchGoal
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Installing a split-off test

We may add to a node another test at an existing width, if the new exact test
functor splits off from a finite power of the old one. The basis assumptions are
preserved: there are box estimates on the new test by splitting, and for
recovery one can use exactly the same old tests. Regular rows stay regular
by naturality of the splitting.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Branch

open CategoryTheory LatticeModifications.Tree
open scoped Ac

variable {V : Ac.{0}} {I : Type} {w : I → ℝ} {N : Node w V}
  {E : N.Act ⥤ N.Coef} {r : I} {n : ℕ}

/-- Add a test E at the width of r. -/
@[expose] public def extra (N : Node w V) (E : N.Act ⥤ N.Coef) (r : I) :
    Node (fun t : Option I => w (t.getD r)) V where
  Act := N.Act
  P := N.P
  Coef := N.Coef
  Q := N.Q
  Γ
    | none => E
    | some i => N.Γ i
  H := N.H

/-! ### Prices -/

open Limits Preadditive
open scoped ZeroObject

lemma mass_factor {C : TriCat.{0}} (P : Price C) {A B : C}
    (u : Fin n → (A ⟶ B)) (v : Fin n → (B ⟶ A)) :
    ∃ (X : C) (i : A ⟶ X) (p : X ⟶ A), P.mass X = n * P.mass B ∧
      i ≫ p = ∑ k, u k ≫ v k := by
  induction n with
  | zero => exact ⟨0, 0, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨X, i, p, h, h'⟩ := ih (fun k => u k.succ) (fun k => v k.succ)
    refine ⟨B ⊞ X, biprod.lift (u 0) i, biprod.desc (v 0) p, ?_, ?_⟩
    · rw [P.mass_biprod, h, Nat.cast_succ]
      ring
    · rw [biprod.lift_desc, Fin.sum_univ_succ, h']

lemma ge (sp : Split n E (N.Γ r)) {A p} (h : N.Q.Ge p ((N.Γ r).obj A)) :
    N.Q.Ge p (E.obj A) := by
  intro t ht
  refine N.Q.high_of_orth fun Y hY f => ?_
  rw [← Category.id_comp f, ← sp.total, sum_comp]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Category.assoc, N.Q.orth (h ht) hY ((sp.down k).app A ≫ f), comp_zero]

lemma low (sp : Split n E (N.Γ r)) {A p} (h : N.Q.Low p ((N.Γ r).obj A)) :
    N.Q.Low p (E.obj A) := by
  refine N.Q.low_of_orth fun Y hY f => ?_
  rw [← Category.comp_id f, ← sp.total, comp_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Category.assoc, N.Q.orth hY h (f ≫ (sp.up k).app A), zero_comp]

lemma mass (sp : Split n E (N.Γ r)) (A) :
    N.Q.mass (E.obj A) ≤ n * N.Q.mass ((N.Γ r).obj A) := by
  obtain ⟨X, i, p, h, h'⟩ := mass_factor N.Q
    (fun k => (sp.up k).app A) (fun k => (sp.down k).app A)
  rw [← h]
  exact N.Q.mass_le_of_retract ⟨i, p, h'.trans (sp.total A)⟩

lemma pure_extra (sp : Split n E (N.Γ r)) {A} (h : N.Pure r A) :
    (extra N E r).Pure none A :=
  ⟨ge sp h.1, low sp h.2⟩

variable {Seed : ℝ → N.Act → Prop} {d : ℕ}

lemma boxes_extra {b} (sp : Split n E (N.Γ r)) (he : TriCat.Exact E) (h : N.Boxes d b) :
    (extra N E r).Boxes d b := by
  classical
  constructor
  · exact fun | none => he | some i => h.exact i
  · rintro z p A (_ | i) hA
    · exact ge sp (h.eval_ge r hA)
    · exact h.eval_ge i hA
  · rintro z p A (_ | i) hA
    · exact low sp (h.eval_low r hA)
    · exact h.eval_low i hA
  · rintro z (_ | i)
    · obtain ⟨C, hC, hcost⟩ := h.eval_cost z r
      refine ⟨(n + 1 : ℝ) * C, by positivity, fun A => (mass sp A).trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (hcost A) (N.Q.mass_nonneg _)
        (by positivity)
    · exact h.eval_cost z i
  · intro z x a δ ha hδ
    obtain ⟨s, hs, hrec⟩ := h.recover_lower z x ha hδ
    refine ⟨s.image some, ?_, fun A p {_} hε ht =>
      hrec A p hε (fun i hi => ht _ (Finset.mem_image_of_mem some hi))⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hs i hi
  · intro z x a δ ha hδ
    obtain ⟨s, hs, hrec⟩ := h.recover_upper z x ha hδ
    refine ⟨s.image some, ?_, fun A p {_} hε ht =>
      hrec A p hε (fun i hi => ht _ (Finset.mem_image_of_mem some hi))⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact hs i hi

lemma raw_extra {c A} (h : N.Raw Seed c A) : (extra N E r).Raw Seed c A := by
  induction h with
  | seed ha hs => exact .seed ha hs
  | zero h => exact .zero h
  | ext h _ _ i j => exact .ext h i j
  | susp h _ i => exact .susp h i

public lemma basis_extra [Abel V] [Measured V] (sp : Split n E (N.Γ r))
    (he : TriCat.Exact E) (h : N.Basis Seed d) :
    (extra N E r).Basis Seed d where
  boxes := h.boxes.imp (fun _ => boxes_extra sp he)
  zeroth := h.zeroth
  positive := by
    rintro a A (_ | i) hA ha
    · exact pure_extra sp (h.positive r hA ha)
    · exact h.positive i hA ha
  generate := by
    intro c x z A hz hx hs hA ε hε
    obtain ⟨P, Q, ext, raw, cost⟩ := h.generate hz hx hs hA ε hε
    exact ⟨P, Q, ext, raw_extra raw, cost⟩

/-! ### Regularity -/

variable {M : Type}

lemma gen_split {A B A' B' : V} {v : M → Mor A B} {v' : M → Mor A' B'}
    (a : Fin n → Mor A A') (b : Fin n → Mor B B') (u : Fin n → Mor B' B)
    (sq : ∀ k m, v m ≫ₐ b k = a k ≫ₐ v' m) (total : ∑ k, u k ≫ₐ b k = aid _)
    (h : Generates v) : Generates v' := by
  intro C f g e
  have eb (k) : b k ≫ₐ f = b k ≫ₐ g := by
    refine h fun m => ?_
    rw [← Mor.seq_assoc, sq, Mor.seq_assoc, e, ← Mor.seq_assoc, ← sq, Mor.seq_assoc]
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← total, Mor.sum_seq, Mor.sum_seq]
  simp_rw [Mor.seq_assoc, eb]

public lemma regular_extra {A B : N.Act} {v : M → (A ⟶ B)} {l : ℝ}
    (sp : Split n E (N.Γ r)) (h : N.Regular v l) :
    (extra N E r).Regular v l := by
  rintro (_ | i) hi
  · have g := h r hi
    refine ⟨pure_extra sp g.source, pure_extra sp g.target, ?_⟩
    refine gen_split (v' := fun m => N.H.map (N.Coef.packMor (E.map (v m))))
      (v := fun m => N.H.map (N.Coef.packMor ((N.Γ r).map (v m))))
      (fun k => N.H.map (N.Coef.packMor ((sp.down k).app A)))
      (fun k => N.H.map (N.Coef.packMor ((sp.down k).app B)))
      (fun k => N.H.map (N.Coef.packMor ((sp.up k).app B))) ?_ ?_ g.generates
    · intro k m
      rw [← N.H.map_seq, ← N.H.map_seq]
      exact congrArg (fun f => N.H.map (N.Coef.packMor f)) ((sp.down k).naturality (v m))
    · simp_rw [← N.H.map_seq]
      rw [← N.H.map_sum, ← N.H.map_aid]
      exact congrArg (fun f => N.H.map (N.Coef.packMor f)) (sp.total B)
  · have g := h i hi
    exact ⟨g.source, g.target, g.generates⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Branch
