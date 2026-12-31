module

public import OAI.NumberTheory.Langlands.ED.Physical.Torches
public import OAI.NumberTheory.Langlands.ED.Amplify.Arena

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type}

open Amplify

variable {P : MP d} {Q : MP e} {S : MP (d ⊕ e)}

lemma follow_rect (h : Rect P) (r : Trail d) : Rect (follow r P) := by
  induction r with
  | nil => exact h
  | cons x r ih =>
    have t := ((ih.deriv x.1 x.2).add (ih.deriv x.2 x.1)).smul (-1)
    rw [neg_one_smul] at t
    exact t

lemma follow_real (h : RealPoly P) (r : Trail d) : RealPoly (follow r P) := by
  induction r with
  | nil => exact h
  | cons x r ih =>
    intro W
    simp only [follow,edge,Pi.neg_apply,Pi.add_apply,dxy_conj ih,map_neg,map_add]
    rw [add_comm]

lemma follow_left [Fintype d] (h : PolySplit P Q S) (r : Trail d) :
    PolySplit (follow r P) Q (follow (slide leftRow r) S) := by
  induction r with
  | nil => exact h
  | cons x r ih =>
    intro W V
    change edge (leftRow x.1) (leftRow x.2) (follow (slide leftRow r) S) _ = _
    simp only [edge,follow,Pi.neg_apply,Pi.add_apply]
    rw [ih.left, ih.left]
    ring

lemma follow_right [Fintype e] (h : PolySplit P Q S) (r : Trail e) :
    PolySplit P (follow r Q) (follow (slide rightRow r) S) := by
  induction r with
  | nil => exact h
  | cons x r ih =>
    intro W V
    change edge (rightRow x.1) (rightRow x.2) (follow (slide rightRow r) S) _ = _
    simp only [edge,follow,Pi.neg_apply,Pi.add_apply]
    rw [ih.right, ih.right]
    ring

lemma slide_comp (i : (f → ℂ) → (d → ℂ)) (j : (d → ℂ) → (e → ℂ)) (r : Trail f) :
    slide j (slide i r) = slide (j ∘ i) r := by
  induction r <;> simp_all [slide]
  rfl

lemma follow_relabel [Fintype d]
    {i : (f → ℂ) → (d → ℂ)} {j : (f → ℂ) → (e → ℂ)}
    {σ : d → e} (h : Relabel σ P Q)
    (w : ∀ x, rowAct (markMatrix σ) (i x) = j x) (r : Trail f) :
    Relabel σ (follow (slide i r) P) (follow (slide j r) Q) := by
  induction r with
  | nil => exact h
  | cons x r ih =>
    intro W
    change edge (i x.1) (i x.2) (follow (slide i r) P) W =
      edge (j x.1) (j x.2) (follow (slide j r) Q) _
    simp only [edge,Pi.neg_apply,Pi.add_apply]
    rw [ih.deriv,ih.deriv (i x.2),w,w]


variable (a b c g u v : d → ℂ)

lemma conjugate_pair (r : RealPoly P) :
    dxy b v (dxy a u P) 0 =
      conj (dxy v b (dxy u a P) 0) := by
  rw [← dxy_conj (dxy_conj r a u),star_zero]

/-- Current leaving a splice. -/
lemma splice (h : Rect P) (r : RealPoly P) :
    dxy g a (edge b c P) 0 =
    dxy g c (dxy b a P) 0 + conj (dxy b g (dxy a c P) 0) := by
  rw [edge,dxy_neg,dxy_add,Pi.neg_apply,Pi.add_apply,
    h.dxy_swap_right g a b c,Pi.neg_apply,
    show dxy g a (dxy c b P) 0 = conj (dxy a g (dxy b c P) 0) from conjugate_pair _ _ _ _ r]
  rw [h.dxy_swap_left a g b c,Pi.neg_apply,map_neg]
  ring

lemma spill (h : Rect P) :
    dxy g v (dxy a u (edge b c P)) 0 =
    dxy g c (dxy b v (dxy a u P)) 0 + dxy g v (dxy a b (dxy c u P)) 0 := by
  rw [edge,dxy_neg,dxy_add,dxy_neg,dxy_add,Pi.neg_apply,Pi.add_apply]
  rw [dxy_comm a u P b c,(h.deriv a u).dxy_swap_right g v b c,Pi.neg_apply]
  rw [h.dxy_swap_right a u c b,dxy_neg,Pi.neg_apply]
  ring

end OAI.NumberTheory.Langlands.ED.Physical
