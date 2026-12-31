module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Packing
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Leakage estimates
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y Z : C}

theorem rk_sum_le {I : Type} (s : Finset I) (a : I → Mor X Y) :
    (len C).rk (∑ i ∈ s, a i) ≤ ∑ i ∈ s, (len C).rk (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact ((len C).rk_add_le ..).trans (add_le_add le_rfl ih)

theorem leak_pre (f : Mor X Y) (g : Mor Y Z)
    {A : Sb X} {B : Sb Y} (h : f.push A ≤ B) (S : Sb Z) :
    leak (f ≫ₐ g) A S ≤ leak g B S := by
  apply Length.rk_le_of_range_le
  rw [Mor.seq_assoc, Mor.range_seq, Mor.range_seq B.incl, Sb.range_incl,
    Sb.range_incl, Mor.seq_push]
  exact Mor.push_mono _ h

private theorem through (f : Mor X Y) (g : Mor Y Z) (B : Sb Y) :
    (len C).rk (f ≫ₐ g) ≤ (len C).rk (f ≫ₐ B.proj) + (len C).rk (B.incl ≫ₐ g) := by
  let S := f.range ⊓ B
  have h := (len C).rk_seq_add f B.proj
  have h₁ := (len C).sb_push_add g S

  rw [Sb.ker_proj] at h
  rw [(len C).rk_incl_seq]
  have hs : (len C).sb S ≤ (len C).sb (g.push B) + (len C).sb (f.range ⊓ g.ker) := by
    rw [← h₁]
    exact add_le_add ((len C).sb_mono (g.push_mono inf_le_right))
      ((len C).sb_mono (inf_le_inf inf_le_left le_rfl))
  rw [← add_le_add_iff_right ((len C).sb (f.range ⊓ g.ker)), (len C).rk_seq_add, ← h,
    add_assoc]
  exact add_le_add le_rfl hs

theorem leak_seq (f : Mor X Y) (g : Mor Y Z) (A : Sb X) (B : Sb Y) (S : Sb Z) :
    leak (f ≫ₐ g) A S ≤ leak f A B + leak g B S := by
  simpa only [leak, Mor.seq_assoc] using through (A.incl ≫ₐ f) (g ≫ₐ S.proj) B

theorem leak_repr (f : Mor X Y) {I J : C} (a : Mor I X) (b : Mor Y J) :
    leak f a.range b.ker = (len C).rk (a ≫ₐ f ≫ₐ b) := by
  let g := f ≫ₐ b.ker.proj
  have e : leak f a.range b.ker = (len C).rk (a ≫ₐ g) := by
    rw [leak, (len C).rk_incl_seq, Length.rk, Mor.range_seq]
  rw [e, (len C).rk_eq_quot_ker, (len C).rk_eq_quot_ker (a ≫ₐ f ≫ₐ b)]
  simp only [g, Mor.ker_seq, Sb.ker_proj]

variable [Tensor C] {U V : C}

/-- Loss between spectated subobjects. -/
def loss (f : Mor (X ⊗ₒ U) (Y ⊗ₒ V)) (A : Sb U) (B : Sb V) :=
  leak f ((tLeft X).sub A) ((tLeft Y).sub B)

theorem loss_sum {I : Type} (s : Finset I) (f : I → Mor (X ⊗ₒ U) (Y ⊗ₒ V))
    (A : Sb U) (B : Sb V) :
    loss (∑ i ∈ s, f i) A B ≤ ∑ i ∈ s, loss (f i) A B := by
  simp only [loss, leak, Mor.sum_seq, Mor.seq_sum]
  exact rk_sum_le ..

variable [TensorMeasured C]

theorem cost_eq (f : Mor (X ⊗ₒ U) (Y ⊗ₒ V)) (A : Sb U) (B : Sb V) :
    loss f A B = (len C).rk (X ◁ₐ A.incl ≫ₐ f ≫ₐ Y ◁ₐ B.proj) := by
  rw [loss, ← Sb.range_incl A, ← Sb.ker_proj B,
    (tLeft_exact _).sub_range, (tLeft_exact _).sub_ker, leak_repr,
    Sb.range_incl, Sb.ker_proj]
  rfl

theorem loss_post (f : Mor (X ⊗ₒ U) (Y ⊗ₒ V)) (g : Mor Y Z) (A : Sb U) (B : Sb V) :
    loss (f ≫ₐ g ▷ₐ V) A B ≤ loss f A B := by
  rw [cost_eq, cost_eq, Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr g _,
    ← Mor.seq_assoc f, ← Mor.seq_assoc]
  exact (len C).rk_seq_le_left ..

end OAI.ArithmeticGeometry.Langlands.Script.Generic
