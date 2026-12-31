module

public import OAI.NumberTheory.Langlands.DG.Strict.Ext
public import OAI.NumberTheory.Langlands.DG.Arity.Graded
public import OAI.NumberTheory.Langlands.DG.ExtEnh
public import OAI.NumberTheory.Langlands.DG.Vec.ExtFF

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

open DGCat

variable {C : DGCat.{0}} {i j : C.Obj} {I : Type} {n : I → ℤ}

/-- A graded family in an Ext-space such that evaluation has the basis property. -/
def Spans (b : ∀ a, C.Ext i j (n a)) : Prop :=
  ∀ (Y : vec.Obj) m, Function.Bijective (fun f : vec.Ext (C.hom i j) Y m =>
    fun a => appH f (add_comm m (n a)) (b a))

theorem spans_basis {I : ℤ → Type} (b : ∀ m, Module.Basis (I m) ℚ (C.Ext i j m)) :
    Spans (fun a : Sigma I => b a.1 a.2) :=
  fun Y m => basis_ext b Y (d := fun n => n + m) (add_comm m)

/-- Evaluation at j, right adjoint, value at i: arrows of b exhibit
that value as a graded product. -/
def Projects (D : DGCat) (b : ∀ a, C.Ext i j (n a)) : Prop :=
  ∀ (R : Enh C D) (Y : D.Obj) (v : R.ob j ⟶ Y),
    (vert D (K := C.bar) j).Coreflects (Y := R) v →
    GProds (fun a => (R.extMap (b a)).post v)

/-- Mate formula: value of a left extension. -/
theorem Projects.sums {D : DGCat} {b : ∀ a, C.Ext i j (n a)}
    (p : Projects D b) (h : ∀ Y, (vert D (K := C.bar) j).HasCoreflection Y)
    (L : Enh C D) (X : D.Obj) (u : X ⟶ L.ob i)
    (r : (vert D (K := C.bar) i).Reflects (Y := L) u) :
    GSums (fun a => (L.extMap (b a)).pre u) := by
  intro Y
  obtain ⟨R,v,c⟩ := h Y
  have h₁ : Function.Bijective (fun f : L ⟶ R => u ≫ atV f i) := r R
  have h₂ := (p R Y v c X).comp h₁
  have h₃ : Function.Bijective (fun f : L ⟶ R => atV f j ≫ v) := c L
  rw [← h₃.of_comp_iff]
  convert h₂ using 1
  funext f a
  change ((L.extMap (b a)).pre u).post (atV f j ≫ v) =
    ((R.extMap (b a)).post v).pre (u ≫ atV f i)
  rw [Ext.pre_post, Ext.post_comp, Obj.nat_ext, Ext.pre_post, Ext.pre_comp]

end Left
end OAI.NumberTheory.Langlands.DG
