module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port.Haven

/-!
# Tests at a port and span. Extension by a frill.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort CategoryTheory

variable {B : Basin}

structure Atoll (B : Basin) where
  d : Port
  h : ℝ
  le : h ≤ 20*d.T

namespace Atoll
variable (D : Atoll B)

abbrev full (B : Basin) (d : Port) : Atoll B :=
  ⟨d,_,le_rfl⟩

abbrev home (B : Basin) (d : Port) : Atoll B :=
  ⟨d,_,d.span_le B⟩

@[reducible] def c : Cove B := (D.d.haven B).narrow D.le


abbrev Test := D.c.Test
abbrev Lit (Y : Primary) := Entry D.d.S Y
abbrev Step := D.c.Step

end Atoll

namespace Atoll

variable {D : Atoll B} {a b : D.Test}

/-- A window extension with disjoint added support. -/
structure Frill (a b : D.Test) where
  s : Set (ℝ → ℝ)
  clip : b.Clip a s
  rect : RectSector b.face s
  cover : a.times ⊆ s

namespace Frill
variable (f : Frill a b)

@[reducible] def enter : D.Step a b := .inv _ f.clip
@[reducible] def leave : D.Step b a := .arr f.clip.le

lemma split {C : Type*} [Category* C] [Preadditive C] {X : Pond D.c.domain D.c.W C}
    (h : X.Laws) :
    (Expr.single f.enter).eval X.val ≫ (Expr.single f.leave).eval X.val = 𝟙 _ := by
  rw [Expr.eval_single,Expr.eval_single]
  exact (h.inv_arr f.clip).trans (h.cut_eq_id f.clip.sector' f.cover)

end Frill
end Atoll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
