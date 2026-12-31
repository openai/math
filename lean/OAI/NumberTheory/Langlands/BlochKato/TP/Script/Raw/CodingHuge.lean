module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.Ambient
public import OAI.NumberTheory.Langlands.UltralimitEmbedding
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Ambient embedding of a coded grid in an unbounded ultralimit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] {U : UFrame I}
variable {P : Type}

namespace Raw

local notation "P₀" => U.ranked C
local notation "P∞" => U.huge (ULPlan.weight (U.ranked C))

variable (U) in
/-- Ultraproduct master object (wires in it are not required bounded). -/
@[instance_reducible] def huge (a : ∀ i, Raw (C i) P) :
    Raw (P∞).cat P where
  Y := (P∞).obj (fun i => (a i).Y) trivial
  w p := (P∞).sub _ (fun i => (a i).w p)

namespace Coding

variable [SemilatticeSup P] [Nonempty P]
variable {a : ∀ i, Raw (C i) P} {g : Grid (U.ranked C).cat P}
variable (c : Coding a g)

def ambient : g.Ambient (P₀).up (huge U a).Y where
  out p := (P∞).map _ _ (c.out p)
  monic p := (P∞).map_monic _ _ ((c.onto p).mono fun _ => And.left)
  inc h := by
    obtain ⟨f, e, t⟩ := c.map h
    rw [← e, ULPlan.up_map, ← ULPlan.map_seq]
    exact (P∞).map_congr_ae _ _ t
  faithful := (P₀).up_faithful
  full := (P₀).up_full
  exactF := (P₀).up_exact

theorem ambient_out (p : P) :
    c.ambient.out p = (P∞).map _ _ (c.out p) := rfl

theorem ambient_w :
    c.ambient.w = (huge U a).w := by
  funext p
  rw [Grid.Ambient.w, c.ambient_out, ← ULPlan.sub_range]
  apply (P∞).sub_congr_ae (huge U a).Y
  exact (c.onto p).mono fun _ => And.right

end Coding
end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
