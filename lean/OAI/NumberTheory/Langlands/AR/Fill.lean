module

public import OAI.NumberTheory.Langlands.AR.Hom
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
# Density and filling 2-cells

Between exact Hom data from a filled system, cells are specified just
by a row transformation satisfying subobject tests. This interface also
records subquotient density of generic and window realizations, for
use e.g. in verifying identities of cells just on rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ}

/-- Subquotient generation. -/
structure Filled (R : AR n) : Prop where
  gen : R.gen.SubquotDense
  loc (v) (Y : R.L v) : ∃ X a b, a ≤ b ∧
    ∃ (Z : R.L v) (i : Mor Z (R.win v X a b)) (p : Mor Z Y), i.Monic ∧ p.Epic

namespace Hom

variable {R S T : AR n}

/-- Exact component functors. -/
structure Exact (F : Hom R S) : Prop where
  gen : F.gen.Exact
  loc (v) : (F.loc v).Exact

theorem Scales.exact {F : Hom R S} {r} (h : F.Scales r) : F.Exact :=
  ⟨h.gen.exact, fun v => (h.loc v).exact⟩

theorem exact_id (R : AR n) : (id R).Exact :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩

theorem Exact.seq {F : Hom R S} {G : Hom S T} (h : F.Exact) (k : G.Exact) :
    (F.seq G).Exact :=
  ⟨fun _ _ _ _ _ e => k.gen (h.gen e), fun v _ _ _ _ _ e => k.loc v (h.loc v e)⟩

/-- Compatibility of a row transformation with all subobjects. -/
structure Sends (F G : Hom R S) (t : AT F.row G.row) : Prop where
  gen {X} (u : Sb (R.gen X)) :
    (S.gen.map (t.app X)).push (F.genSub u) ≤ G.genSub u
  loc (v) {X a b} (u : Sb (R.win v X a b)) :
    (((S.win v).map (t.app X)).seg a b).push (F.winSub v u) ≤ G.winSub v u

end Hom

/-- Density theorem on cells. -/
class FillTheorem : Prop where
  sends {I : Type} {n : I → ℝ} {R S : AR n} {F G : Hom R S}
    (c : F.Cell G) : F.Sends G c.row
  cell_ext_row {I : Type} {n : I → ℝ} {R S : AR n} {F G : Hom R S}
    (d : R.Filled) (f : F.Exact) (g : G.Exact)
    {c c' : F.Cell G} (h : c.row = c'.row) : c = c'
  isIso_of_inverse_row {I : Type} {n : I → ℝ} {R S : AR n} {F G : Hom R S}
    (c : F.Cell G) (d : R.Filled) (f : F.Exact) (g : G.Exact)
    (c' : G.Cell F) (h₁ : c.row.seq c'.row = .id _) (h₂ : c'.row.seq c.row = .id _) :
    c.IsIso
  exists_cell {I : Type} {n : I → ℝ} {R S : AR n} {F G : Hom R S}
    {t : AT F.row G.row} (h : F.Sends G t) (d : R.Filled) (f : F.Exact) (g : G.Exact) :
    ∃ c : F.Cell G, c.row = t

namespace Hom

alias Cell.sends := FillTheorem.sends
alias Cell.ext_row := FillTheorem.cell_ext_row
alias Cell.isIso_of_inverse_row := FillTheorem.isIso_of_inverse_row
alias Sends.exists_cell := FillTheorem.exists_cell

variable [FillTheorem] {R S : AR n} {F G : Hom R S} {t : AT F.row G.row}

/-- The cell specified by a row transformation. -/
@[instance_reducible]
def Sends.cell (h : F.Sends G t) (d : R.Filled) (f : F.Exact) (g : G.Exact) : F.Cell G :=
  let c := (h.exists_cell d f g).choose
  have e : c.row = t := (h.exists_cell d f g).choose_spec
  { row := t
    gen := c.gen
    loc := c.loc
    gen_sq := by rw [← e]; exact c.gen_sq
    loc_sq := by rw [← e]; exact c.loc_sq }

@[simp] theorem Sends.cell_row (h : F.Sends G t) (d : R.Filled) (f : F.Exact) (g : G.Exact) :
    (h.cell d f g).row = t := rfl

end Hom
end OAI.NumberTheory.Langlands.AR
