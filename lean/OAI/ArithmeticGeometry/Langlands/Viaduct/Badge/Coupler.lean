module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Leg
import OAI.NumberTheory.Langlands.Grid.Expr
import OAI.NumberTheory.Langlands.Port.Swap

/-!
# Changing sleeve
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Port

variable {ι : Type} {X Y Z : W}

/-- An operation on one port fixes the others. -/
lemma fixed {p : Port X Z} {q : Port Y Z} (h : p.Apart q) (d : IsoA Y Y) :
    p.trans (.ofIso (q.insertIso d)) = p := by
  obtain ⟨a, rfl, rfl⟩ := h
  rw [trans_assoc, insertIso_trans, ← ofIso_trans_port, ← trans_assoc]
  rw [insertIso_inr, ofIso_tensor, inl_trans_tensor]
  rw [trans_assoc]
  exact refl_trans _

variable {R : ι → W} (u : Sleeve R X) (v : Sleeve R Y)

private lemma braidSet (s : Finset ι) [DecidableEq ι] :
    ∃ e : IsoA (X ⊗ₒ Y) (X ⊗ₒ Y), ∀ i,
      ((u.p i).tensor (v.p i)).trans (.ofIso e) =
        if i ∈ s then (ofIso (tBraid (R i) (R i))).trans ((u.p i).tensor (v.p i))
        else (u.p i).tensor (v.p i) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨.refl _, fun i => ?_⟩
      rw [ite_eq_right (Finset.notMem_empty i)]
      exact trans_refl _
  | @insert i s fresh ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨e.trans (((u.p i).tensor (v.p i)).insertIso (tBraid ..)), fun j => ?_⟩
      rw [ofIso_trans, ← trans_assoc, he]
      by_cases h : j = i
      · subst j
        rw [ite_eq_right fresh, ite_eq_left (Finset.mem_insert_self ..), ofIso_trans_port]
      · have g := (u.apart h).tensor (v.apart h)
        simp only [Finset.mem_insert, h, false_or]
        split
        · rw [trans_assoc, fixed g]
        · rw [fixed g]

lemma sleeve_transfer (s : Finset ι) :
    ∃ e : IsoA (X ⊗ₒ Y) (X ⊗ₒ Y),
      (∀ i ∈ s, ((u.p i).trans (.inl ..)).trans (.ofIso e) = (v.p i).trans (.inr ..)) ∧
      (∀ i ∉ s, ((u.p i).trans (.inl ..)).trans (.ofIso e) = (u.p i).trans (.inl ..)) := by
  classical
  obtain ⟨e, he⟩ := braidSet u v s
  refine ⟨e, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← inl_trans_tensor _ (v.p i), trans_assoc, he, ite_eq_left hi, ← trans_assoc]
    rw [show (inl _ _).trans (.ofIso (tBraid (R i) (R i))) = inr _ _ from inl_ofIso ..,
      inr_trans_tensor]
  · rw [← inl_trans_tensor _ (v.p i), trans_assoc, he, ite_eq_right hi]

lemma coupler (s : Finset ι) :
    ∃ p : Port X (X ⊗ₒ Y),
      (∀ i ∈ s, (u.p i).trans p = (v.p i).trans (.inr ..)) ∧
      (∀ i ∉ s, (u.p i).trans p = (u.p i).trans (.inl ..)) := by
  obtain ⟨e, he, he'⟩ := sleeve_transfer u v s
  refine ⟨(inl X Y).trans (.ofIso e), fun i hi => ?_, fun i hi => ?_⟩
  · rw [← trans_assoc, he i hi]
  · rw [← trans_assoc, he' i hi]

open Grid

lemma rk_grid_same {κ : Type} {C : κ → W} {X' Y' : W} (B : WireSys W)
    (P : ∀ i j, B.pred (R i ⊗ₒ C j))
    (u₁ : Sleeve R X) (v₁ : Sleeve C Y) (u₂ : Sleeve R X') (v₂ : Sleeve C Y')
    (mx : B.mass X = 1) (my : B.mass Y = 1)
    (mx' : B.mass X' = 1) (my' : B.mass Y' = 1)
    (w : Expr (ι × κ)) :
    rk (w.eval (grid B P u₁ v₁)) = rk (w.eval (grid B P u₂ v₂)) := by
  classical
  obtain ⟨p, hp, _⟩ := coupler u₁ u₂ (w.inks.image Prod.fst)
  obtain ⟨q, hq, _⟩ := coupler v₁ v₂ (w.inks.image Prod.snd)
  have hx : B.mass (X ⊗ₒ X') = 1 := by simp [mx, mx']
  have hy : B.mass (Y ⊗ₒ Y') = 1 := by simp [my, my']
  rw [← rk_grid_post B P u₁ v₁ p q mx my hx hy,
    ← rk_grid_post B P u₂ v₂ (.inr ..) (.inr ..) mx' my' hx hy]
  refine congrArg rk (w.eval_congr_inks fun e he => ?_)
  dsimp only [grid, Sleeve.post]
  rw [hp _ (Finset.mem_image_of_mem _ he), hq _ (Finset.mem_image_of_mem _ he)]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
