module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Counter.Pool
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Bandwidth for angular factor algebras

In solving the optical equation we extend the grammar to momentum
space, via a pool of angular factors. We budget width for these
factors **jointly** with the spectator variables.

We often construct the angular factor algebra by listing seeds
that meet the width budget. We can simply take the union of seeds
needed for different packets of the solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Avg Counter Lucid ZoomCalc

variable [Zoom] {β ρ : Type}

/-- Centers for the aperture. -/
structure Ports (Ω : Panel β ρ → Port) (b w : ℝ) : Prop where
  price (c z) : z ∈ Ω c → Price (-b) z.2
  low (c z) : z ∈ Ω c → Low b z.2
  wide (c) : Avg.Wide w (Ω c)

/-- A family of angular factors. -/
abbrev Factors (β ρ : Type) := Set (Panel β ρ → OH)

/-- Put an angular factor in spectator form. -/
abbrev joint (s : Panel β ρ → OH) : Backdrop β ρ :=
  fun b z => s (b, z.1) z.2

abbrev BroadOn (Ω : Panel β ρ → Port) (w : ℝ) (f : Backdrop β ρ) : Prop :=
  ∀ (c : Panel β ρ), ∀ z ∈ Ω c, Hol (f c.1) (disc w (c.2, z))

structure Bandwidth (Ω : Panel β ρ → Port) (w : ℝ) (A : Ether β ρ) : Prop where
  fluid : A.Fluid
  broad (f) : A f → BroadOn Ω w f

structure Qualified (Ω : Panel β ρ → Port) (w : ℝ) (s : Factors β ρ) : Prop where
  width : ∃ v, ∀ f ∈ s, ∀ b, UniformZ v (joint f b)
  broad : ∀ f ∈ s, BroadOn Ω w (joint f)

variable {Ω : Panel β ρ → Port} {w w' : ℝ} {A : Ether β ρ}

theorem Bandwidth.mono (h : Bandwidth Ω w A) (hw : w ≤ w') : Bandwidth Ω w' A where
  fluid := h.fluid
  broad f hf c z hz := (h.broad f hf c z hz).mono (disc_anti hw)

theorem Bandwidth.covers (h : Bandwidth Ω w A) : A.Covers Ω w := by
  intro f hf c z hz
  refine (h.broad f hf c z hz).comp ((Hol.const c.2).pair .id) ?_
  intro _ he
  exact High.pair (show High w (c.2 - c.2) from (sub_self c.2).symm ▸ High.zero) he

namespace Qualified

variable {s t : Factors β ρ}

theorem empty : Qualified Ω w (∅ : Factors β ρ) :=
  ⟨⟨0, fun _ h => h.elim⟩, fun _ h => h.elim⟩

theorem subset (h : Qualified Ω w t) (e : s ⊆ t) : Qualified Ω w s where
  width := h.width.imp fun _ hw f hf => hw f (e hf)
  broad f hf := h.broad f (e hf)

theorem union (h : Qualified Ω w s) (g : Qualified Ω w t) : Qualified Ω w (s ∪ t) where
  width := by
    obtain ⟨v, hv⟩ := h.width
    obtain ⟨u, hu⟩ := g.width
    refine ⟨max v u, ?_⟩
    rintro f (hf|hf) b
    · exact (hv f hf b).mono' (le_max_left _ _)
    · exact (hu f hf b).mono' (le_max_right _ _)
  broad f hf := Or.elim hf (h.broad f) (g.broad f)

theorem range {α : Type} [Finite α] (f : α → Panel β ρ → OH)
    (width : ∀ i, ∃ v, ∀ b, UniformZ v (joint (f i) b))
    (broad : ∀ i, BroadOn Ω w (joint (f i))) :
    Qualified Ω w (Set.range f) where
  width := by
    choose v hv using width
    obtain ⟨u, hu⟩ := (Set.finite_range v).bddAbove
    refine ⟨u, ?_⟩
    rintro _ ⟨i, rfl⟩ b
    exact (hv i b).mono' (hu (Set.mem_range_self i))
  broad := by rintro _ ⟨i, rfl⟩; exact broad i

theorem bandwidth [Finite ρ] [ArcTheory] [TransferTheory] [FilterTheory]
    (h : Qualified Ω w s) : Bandwidth Ω w (Pool.ether s) where
  fluid := by obtain ⟨_, hv⟩ := h.width; exact Pool.fluid hv
  broad f hf c z hz := Pool.broad (i := Prod.mk c.1) hf (fun g hg => h.broad g hg c z hz)

end Qualified

/-- A momentum shell, uniform in spacetime. -/
abbrev shell (b : ℝ) : Port := {z | Price (-b) z.2 ∧ Low b z.2}

theorem shell_wide {b : ℝ} (hb : 0 ≤ b) (hw : b ≤ w) : Wide w (shell b) := by
  intro z hz y hy
  have hd : High b (y.2 - z.2) := (High.snd hy).mono hw
  constructor
  · rw [← sub_add_cancel y.2 z.2]
    exact (hd.price.mono (neg_le_self hb)).add hz.1
  · intro h
    apply hz.2
    rw [← sub_sub_cancel y.2 z.2]
    exact h.sub hd

theorem shell_ports {b : ℝ} (hb : 0 ≤ b) (hw : b ≤ w) :
    Ports (fun _ : Panel β ρ => shell b) b w :=
  ⟨fun _ _ h => h.1, fun _ _ h => h.2, fun _ => shell_wide hb hw⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
