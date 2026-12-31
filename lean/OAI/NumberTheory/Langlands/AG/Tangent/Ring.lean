module

public import OAI.NumberTheory.Langlands.AG.Tangent.Principal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Algebra.Rat

/-!
# The charge ring
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}


variable {M : Span G} {N : Span H}

def relations (M : Span G) : Ideal (Chars M) where
  carrier := {x | Dzero M x}
  zero_mem' := Dzero.zero
  add_mem' := Dzero.add
  smul_mem' x _ := Dzero.mul_left x

abbrev Charge (M : Span G) := Chars M ⧸ relations M

def cls (M : Span G) : Chars M →ₐ[ℝ] Charge M :=
  Ideal.Quotient.mkₐ _ _

lemma cls_eq_zero {x} : cls M x = 0 ↔ Dzero M x :=
  Ideal.Quotient.eq_zero_iff_mem

lemma cls_surjective : Function.Surjective (cls M) := Ideal.Quotient.mk_surjective

def incl (M : Span G) : M →ₗ[ℝ] Charge M :=
  (cls M).toLinearMap.comp (SymmetricAlgebra.ι ℝ M)

def line (L : ELine G) (h : wt L ∈ M) : Charge M := incl M ⟨wt L,h⟩

@[simp] lemma cls_charLine (L : ELine G) (h : wt L ∈ M) : cls M (charLine L h) = line L h := rfl

namespace Test

variable (i : Test M N)

def change : Charge M →ₐ[ℝ] Charge N :=
  Ideal.quotientMapₐ _ i.pull (fun _ h => Dzero.pull h i)

@[simp] lemma change_cls (x : Chars M) : i.change (cls M x) = cls N (i.pull x) := rfl

@[simp] lemma change_incl (x : M) : i.change (incl M x) = incl N (i.lin x) :=
  congrArg (cls N) (i.pull_ι x)

@[simp] lemma change_line (L : ELine G) (h : wt L ∈ M) :
    i.change (line L h) = line (L.pull i.g) (i.measured h) :=
  congrArg (cls N) (i.pull_charLine L h)

end Test

lemma charge_empty (e : IsEmpty X.Pt) (z : Charge M) : z = 0 := by
  obtain ⟨z, rfl⟩ := cls_surjective z
  exact cls_eq_zero.mpr (.empty e)

lemma detect (L : ELine G) (hL : wt L ∈ M) {E : EQC G}
    (s : E ⟶ L.sheaf) (hE : E.val.IsBundle) {z : Charge M} (hz : z ≠ 0) :
    ∃ (Y : Space k) (H : GD Y) (N : Span H) (i : Test M N), Reduced Y ∧
      ImageLine N (L.pull i.g) ((EQC.pull i.g).map s) ∧ i.change z ≠ 0 := by
  obtain ⟨z, rfl⟩ := cls_surjective z
  by_contra! h
  exact hz (cls_eq_zero.mpr (.image L hL s hE
    (fun i e p => cls_eq_zero.mp (h _ _ _ i e p))))

lemma eliminate (L K : ELine G) (hL : wt L ∈ M) (hK : wt K ∈ M)
    (s : L.sheaf ⟶ K.sheaf) {z : Charge M}
    (h : ∀ {Y : Space k} {H : GD Y} {N : Span H} (i : Test M N), Reduced Y →
      (EQC.pull i.g).map s = 0 → i.change z = 0) :
    (line L hL - line K hK) * z = 0 := by
  obtain ⟨z, rfl⟩ := cls_surjective z
  rw [← cls_charLine, ← cls_charLine, ← map_sub, ← map_mul, cls_eq_zero]
  exact Dzero.difference _ _ _ _ s (fun i e p => cls_eq_zero.mp (h i e p))

end OAI.NumberTheory.Langlands.AG.Tangent
