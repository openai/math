module

public import OAI.NumberTheory.Langlands.BiproOps
public import OAI.NumberTheory.Langlands.GradeBasic
public import OAI.NumberTheory.Langlands.LayoutImage
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Direct sums of gradings and error budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}

variable {μ : Type*} {F F' P P' : ι → C}

section

variable [Finite ι]

@[simp] theorem Layout.image_pi (L : ∀ i, Layout (F i) κ) (k) :
    (pi L).image k = Sb.prodPi fun i => (L i).image k := by
  simp [pi, image, RelA.pi_push]

namespace Layout

variable (L : ∀ i, Layout (F i) κ)

@[simp] theorem obj_pi : (pi L).obj = bipro fun i => (L i).obj := rfl

@[simp] theorem split_pi : (pi L).split = .pi fun i => (L i).split := rfl

@[simp] theorem pack_pi : (pi L).pack = .pi fun i => (L i).pack := rfl

end Layout

namespace Grading

open bipro

private theorem sup_prodPi (s : Finset κ) (A : κ → ∀ i, Sb (F i)) :
    (s.sup fun k => Sb.prodPi (A k)) = Sb.prodPi fun i => s.sup fun k => A k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp [Sb.prodPi_sup, ih]

variable [Fintype κ] [LinearOrder κ] (G : ∀ i, Grading (F i) (F' i) κ)

/-- Termwise direct sum. -/
def pi : Grading (bipro F) (bipro F') κ where
  split := .pi fun i => (G i).split
  cut k := .pi fun i => (G i).cut k
  range := by simp [range]
  mulVal := by simp [mulVal]
  ker := by simp [ker, sup_prodPi]
  total := by simp [sup_prodPi, total]

@[simp] theorem split_pi : (pi G).split = .pi fun i => (G i).split := rfl

@[simp] theorem cut_pi (k) : (pi G).cut k = .pi fun i => (G i).cut k := rfl

theorem maps_incl_pi (i) : (G i).Maps (pi G) (incl F i) (incl F' i) :=
  fun k => RelA.maps_incl_pi (fun i => (G i).cut k) i

theorem maps_proj_pi (i) : (pi G).Maps (G i) (proj F i) (proj F' i) :=
  fun _ => RelA.maps_proj_pi _ i

theorem blockwise_pi : (pi G).Blockwise (bipro.split F) (bipro.split F') :=
  fun _ => RelA.blockwise_pi _

theorem Blockwise.pi {G : ∀ i, Grading (F i) (F' i) κ}
    {S : ∀ i, Split (F i) μ} {T : ∀ i, Split (F' i) μ}
    (h : ∀ i, (G i).Blockwise (S i) (T i)) :
    (pi G).Blockwise (.pi S) (.pi T) :=
  fun k => RelA.pi_blockwise fun i => h i k

theorem grSub_prodPi (A : ∀ i, Sb (F i)) :
    (pi G).grSub (Sb.prodPi A) = Sb.prodPi fun i => (G i).grSub (A i) := by
  simp [grSub, RelA.pi_push, sup_prodPi]

theorem grRel_pi (H : ∀ i, Grading (P i) (P' i) κ) (R : ∀ i, RelA (F i) (P i)) :
    (pi G).grRel (pi H) (RelA.pi R) = RelA.pi fun i => (G i).grRel (H i) (R i) :=
  RelA.eq_pi _
    (fun i => (maps_incl_pi G i).rel (maps_incl_pi H i) (RelA.maps_incl_pi R i))
    (fun i => (maps_proj_pi G i).rel (maps_proj_pi H i) (RelA.maps_proj_pi R i))

end Grading

end

variable [Fintype ι] (ℓ : Length C ℝ)

namespace RelA

variable (R : ∀ i, RelA (F i) (P i))

theorem rank_pi : (pi R).rank ℓ = ∑ i, (R i).rank ℓ := by
  simp [rank, Length.sb_prodPi, Finset.sum_sub_distrib]

theorem len_pi : ℓ.sb (pi R).sb = ∑ i, ℓ.sb (R i).sb := by
  simp [len_eq_dom, Length.sb_prodPi, Finset.sum_add_distrib]

theorem defect_pi : (pi R).defect ℓ = ∑ i, (R i).defect ℓ := by
  simp [defect, rank_pi, Length.apply_bipro, two_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem dist₁_pi (R' : ∀ i, RelA (F i) (P i)) :
    (pi R).dist₁ ℓ (pi R') = ∑ i, (R i).dist₁ ℓ (R' i) := by
  simp only [dist₁_eq, ← pi_inf, len_pi, two_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

end RelA

namespace Layout

variable {L M : ∀ i, Layout (F i) κ}

theorem defect_pi (L : ∀ i, Layout (F i) κ) :
    (pi L).defect ℓ = ∑ i, (L i).defect ℓ :=
  RelA.defect_pi ℓ (fun i => (L i).pack)

variable {ℓ} {ε : ι → ℝ}

theorem Aligns.pi (h : ∀ i, (L i).Aligns ℓ (M i) (ε i)) :
    (pi L).Aligns ℓ (pi M) (∑ i, ε i) := by
  choose R hb hd ha ha' using h
  simp only [Aligns, obj_pi, split_pi, pack_pi]
  refine ⟨.pi R, RelA.pi_blockwise hb, ?_, ?_, ?_⟩
  · rw [RelA.defect_pi]
    exact Finset.sum_le_sum fun i _ => hd i
  · rw [← RelA.pi_seq, RelA.dist₁_pi]
    exact Finset.sum_le_sum fun i _ => ha i
  · rw [RelA.flip_pi, ← RelA.pi_seq, RelA.dist₁_pi]
    exact Finset.sum_le_sum fun i _ => ha' i

theorem Refines.pi {M : ∀ i, Layout (F i) μ} {f : κ → μ}
    (h : ∀ i, (L i).Refines ℓ (M i) f (ε i)) :
    (pi L).Refines ℓ (pi M) f (∑ i, ε i) := by
  rw [Refines, map_pi]
  exact Aligns.pi h

end Layout

namespace Grading

variable {ℓ} [Fintype κ] [LinearOrder κ] {G : ∀ i, Grading (F i) (P i) κ}
variable {L : ∀ i, Layout (F i) μ} {M : ∀ i, Layout (P i) μ} {ε : ι → ℝ}

theorem Copies.pi (h : ∀ i, (G i).Copies ℓ (L i) (M i) (ε i)) :
    (pi G).Copies ℓ (.pi L) (.pi M) (∑ i, ε i) := by
  choose U V S T H R hb hd ha ha' using h
  refine ⟨_, _, _, _, Grading.pi H, .pi R, Blockwise.pi hb, ?_,
    Layout.Aligns.pi ha, ?_⟩
  · rw [grRel_pi, RelA.defect_pi]
    exact Finset.sum_le_sum fun i _ => hd i
  · rw [grRel_pi]
    exact Layout.Aligns.pi ha'

end Grading

variable {ℓ}

theorem Length.Spans.prodPi {A : ∀ i, κ → Sb (F i)} {δ : ι → ℝ}
    (h : ∀ i, ℓ.Spans (A i) (δ i)) :
    ℓ.Spans (fun k => Sb.prodPi fun i => A i k) (∑ i, δ i) := by
  intro B hb
  let C' := Sb.prodPi fun i => (bipro.incl F i).pull B
  have hc : C' ≤ B := Sb.prodPi_le_iff.mpr fun _ => le_rfl
  refine (sub_le_sub_left (ℓ.sb_mono hc) _).trans ?_
  rw [Length.apply_bipro, Length.sb_prodPi, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => h i _ fun k => Sb.prodPi_le_iff.mp (hb k) i

end OAI.NumberTheory.Langlands
