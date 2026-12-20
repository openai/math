module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Path
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Check

/-! Building stencil patterns publicly by circuits. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Cable width totals, per base and signed direction. -/
@[oom_inline] abbrev Totals (f : Format c) := f.B → Report c (Port f.D)

/-- Public level from reported totals (clipped). -/
def level (w : Totals f) : Fin (rad c + 1) :=
  let sums := fun b => ∑ d, (w b d).val
  let count := ∑ b, if 0 < sums b then 1 else 0
  let q := (∑ b, sums b) / (count * Fintype.card t.Z) + 1
  ⟨min q (rad c), Nat.lt_succ_of_le (min_le_right ..)⟩

@[wire_rule] lemma level_gates : Gates t.level (toll c ⌜200000⌝) := by
  unfold level
  wire; oom

/-- Stencil locations per base. -/
@[oom_inline] abbrev Loc := f.B → t.stencil.H → f.B × t.Y

/-- Finite window data. -/
@[oom_inline] abbrev Data := Fin (rad c + 1) ×
  (t.stencil.H → Report c (Port f.D) × (Port f.D → Vec t.k))

/-- Pattern data before plugging in addresses. -/
@[oom_inline] abbrev Local := f.B → Press.Local t.g t.k f.D t.D t.stencil.H

/-- Short data per base determining stencil rule input: global level plus totals and pack
shifts from a neighborhood. No addresses. -/
def data (g : t.PackedGraph) (w : Totals f) (loc : t.Loc) : f.B → t.Data :=
  let sources := fun b => (w b, fun d => (g.dart b d).2.2)
  let found := batch sources (fun p : f.B × t.stencil.H => (loc p.1 p.2).1)
  let q := t.level w
  fun b => (q, fun h => found (b, h))

/-- Window from finite data. -/
def window (x : t.Data) : Window t.k f.D t.stencil.H where
  μ h d := ((x.2 h).1 d).val / (Fintype.card t.Z : ℝ)
  shift h := (x.2 h).2
  level := x.1.val

/-- Therefore arbitrary stencil rule by tabulation. -/
def rules (x : f.B → t.Data) : t.Local :=
  tabulate c (fun d => t.stencil.rule (t.window d)) x

/-- Plug in locations. -/
def assemble (loc : t.Loc) (rules : t.Local) : t.Pat :=
  t.stencil.assemble loc rules

/-- Public design: pattern from graph and totals. -/
def design (g : t.PackedGraph) (w : Totals f) : t.Pat :=
  let loc := t.locations g
  t.assemble loc (t.rules (t.data g w loc))

@[wire_rule] lemma data_gates :
    Gates (fun p : t.PackedGraph × Totals f × t.Loc => t.data p.1 p.2.1 p.2.2)
      (toll c ⌜210000⌝) := by
  unfold data; wire; oom

set_option synthInstance.maxSize 1024 in -- `oom` for `width` of local data
@[wire_rule] lemma rules_gates : Gates t.rules (toll c ⌜200000⌝) := by
  unfold rules; wire; oom

@[wire_rule] lemma assemble_gates :
    Gates (fun p : t.Loc × t.Local => t.assemble p.1 p.2) (toll c ⌜200000⌝) := by
  unfold assemble Stencil.assemble; wire; oom

@[wire_rule] lemma design_gates :
    Gates (fun p : t.PackedGraph × Totals f => t.design p.1 p.2)
      (toll c ⌜220000⌝) := by
  unfold design; wire; oom

variable (r : Fabric f.D f.B t.Z)

/-- Correct if totals correct and load bound (level clipping inert). -/
lemma design_eq (w : Totals f) (hw : ∀ b d, (w b d).val = r.total b d)
    (cap : ∀ z, r.load z ≤ f.loadCap) :
    t.design r.graph w = t.stencil.pattern r := by
  have hl : (t.level w).val = r.level := by
    have eq : (∑ b, if 0 < ∑ d, r.total b d then 1 else 0) = #{b | r.live b} := by
      simp [Fabric.live]
    dsimp only [level]
    simp_rw [hw, eq]
    exact min_eq_left ((r.level_le _ cap).trans (by oom))
  unfold design Stencil.pattern
  refine congrArg (t.stencil.assemble _) (funext fun b => ?_)
  refine congrArg t.stencil.rule ?_
  simp [window, data, batch, Stencil.window, locations, hw, hl, funext_iff, Fabric.mean]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn
