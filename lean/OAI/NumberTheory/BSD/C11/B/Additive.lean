module

public import OAI.NumberTheory.BSD.C11.B.Atlas
public import OAI.NumberTheory.BSD.C11.A.Slate.Data

/-! # Assigning an additive Euler term -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Atlas
open ShaFiniteness QHerm

variable {G : Stage} [G.Tensor] [G.Full] {X : G.Obj} {ι : Type}
  (A : Atlas X ι) (e : Biform ι)

/-- Slate by assigning a letter Euler term. -/
abbrev additive : Slate X ι where
  toScript := A.toScript
  e w := Biform.blocks w.coord (fun _ => e)
  bLaw := A.bLaw

lemma e_additive_symm (hs : ∀ U V, e U V = e V U) (w : Word X ι) (U V) :
    (A.additive e).e w U V = (A.additive e).e w V U := by
  simp only [Biform.blocks_apply]
  exact Finset.sum_congr rfl fun _ _ => hs ..

variable [Fintype ι] [DecidableEq ι]

lemma e_additive_one :
    (A.additive e).e (.one ..) = e := by
  ext U V
  simp only [Biform.blocks_apply, Fintype.sum_unique]
  rfl

lemma e_additive_split (w : Word X ι) (x y : QCol w.axis) :
    (A.additive e).e w (rankOne x) (rankOne y) =
      ∑ i, (A.additive e).e (.one ..) (rankOne (w.localize x i)) (rankOne (w.localize y i)) := by
  rw [A.e_additive_one]
  simp only [Biform.blocks_apply, submatrix_rankOne]
  rfl

end OAI.NumberTheory.BSD.C11.Atlas
