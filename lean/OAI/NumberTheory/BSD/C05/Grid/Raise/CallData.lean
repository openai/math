module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.Direction
public import OAI.NumberTheory.BSD.C05.Grid.Raise.PTest
public import OAI.NumberTheory.BSD.C05.Var.Border.Cell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05

/-- An equal-width pencil for raising. We keep the doubled width `Q`
as data to simplify lifting these along padding. -/
structure Brush (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)] where
  a : FLbl M ι
  b : FLbl M ι
  pencil : a.Pencil b
  P : DWidth ι
  Q : DWidth ι
  deg_a : a.deg = P
  deg_b : b.deg = P
  add : P + P = Q

open ShaFiniteness Stage Filter Topology HeckeWeil.AR
open scoped Matrix

variable {M : MarkAlg} {ι : Bool → Type} {ok : DFace ι → Prop}

namespace Brush

variable [∀ b, Finite (ι b)] (s : Brush M ι)

@[implicit_reducible] def test (f : {f // ok f}) (W : DWidth ι) : PTest M ι ok :=
  .pencil f s.a s.b s.pencil W (W+s.P) (W+s.P) (W+s.Q)
    (by rw [s.deg_a]) (by rw [s.deg_b])
    (by rw [s.deg_b, add_assoc, s.add]) (by rw [s.deg_a, add_assoc, s.add])

variable {C : Stage} (f : {f // ok f}) (W : DWidth ι)

theorem valid (X : Diagram M ι ok C) : ((s.test f W).row X).Valid :=
  PTest.valid_pencil ..

theorem lex {X : Diagram M ι ok C} (h : X.Pencils) : ((s.test f W).row X).Lex :=
  Rep.pencils_iff_lex.mp h _ trivial

@[simp] theorem shift_test (T) : (s.test f W).shift T = s.test f (W+T) := by
  simp only [test, PTest.shift, PTest.pencil.injEq]
  simp [add_right_comm W T]

end Brush

namespace Rep

variable {C : Stage} {J : Type*} {κ : Bool → Type} [∀ b, Fintype (ι b)]

structure CallData (k : C.Scalars Kalg) (X : J → Diagram M ι ok C) (l : Filter J)
    (r : ℝ) (Z : DCols κ ι) (H : ∀ b, (κ b → ℝ) → ℝ → ℝ) : Prop where
  rels (j : J) : (X j).Rels k
  point (j : J) (f : {f // ok f}) (hf : f.val.Point) (W) :
    ((X j).cell f W).vol = f.val.b * r
  inactive_point (j : J) (s : Brush M ι) (f : {f // ok f}) (hf : f.val.Point) (W) :
    ((s.test f W).row (X j)).Lex
  inactive (j : J) (s : Brush M ι) (f : {f // ok f}) {b u}
      (hf : f.val.Direction b u) (h : (s.P b).quad u = 0) (W) :
    ((s.test f W).row (X j)).Lex
  ldefect_point (τ : PTest M ι ok) (hf : τ.base.val.Point) (T : J → DWidth ι) :
    Tendsto (fun j => ((τ.shift (T j)).row (X j)).ldefect) l (𝓝 0)
  ldefect (τ : PTest M ι ok) {b u} (hf : τ.base.val.Direction b u) (T : J → DWidth ι)
      (h : Z b *ᵥ u = 0 ∨ Tendsto (fun j => (T j b).quad u) l atTop) :
    Tendsto (fun j => ((τ.shift (T j)).row (X j)).ldefect) l (𝓝 0)
  curve (f : {f // ok f}) {b u} (hf : f.val.Direction b u) (W)
      (s : J → Brush M ι)
      (h : Z b *ᵥ u = 0 ∨ Tendsto (fun j => ((s j).P b).quad u) l atTop) :
    Tendsto (fun j => len (((s j).test f W).row (X j)).g.ker) l
      (𝓝 (f.val.b * H b (Z b *ᵥ u) ((W b).quad u)))

end Rep
end OAI.NumberTheory.BSD.C05
