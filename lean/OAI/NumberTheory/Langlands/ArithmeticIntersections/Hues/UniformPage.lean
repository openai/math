module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Satin
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.ToneTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.PlainShows
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.Digit.ShellClosure

/-!
# Uniform depth for the remark in H1.6.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology
open Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}


variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {U : Tilt p (Cp p) → DShell p D} {w : ℝ} {e : Digit.End}

/-- The model input is constant on sufficiently deep classical disks. -/
def OnDeepDisks (V : Set (BLine K)) (U : K → DShell p D) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, pt x ∈ V → ∀ y, pt y ∈ V → dist x y ≤ δ →
    IsShell (U x) ∧ IsShell (U y) ∧ EqOn (U x) (U y) (slit p) ∧
      (physical p D).dSq (U x) (U y) = 0

theorem Printed.deep (h : Printed S V U w e) (hw : 0 ≤ w)
    {W} (hs : W ⊆ V) (he : EvenTone S W) :
    OnDeepDisks W U := by
  have := shellAPI
  have hz := (((h.plain hw).shows hw).showsOn.presented).mono hs
  have d := he.eqOn hz
  rw [glint, eventually_inf_principal] at d
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformity_basis_dist.eventually_iff.mp d
  refine ⟨δ/2, half_pos hδ, fun x hx y hy hxy => ?_⟩
  have eq : EqOn (U x) (U y) (slit p) := hd (x := (x,y))
    (hxy.trans_lt (half_lt_self hδ)) ⟨hx,hy⟩
  exact ⟨hz.isShell hx, hz.isShell hy, eq, physical_dSq_zero_of_eqOn (hz.isShell hx) eq⟩


/-- For the input on a fixed strict affinoid, the coefficients qualify with
the `satin` tag (see `satin_wRegOn`); the uniformity is on the whole affinoid. -/
theorem Printed.satin_deep (h : Printed (satin V) V U w e) (hw : 0 ≤ w) :
    OnDeepDisks V U :=
  h.deep hw Subset.rfl evenTone_satin

/-- Even for line inputs given with germ regularity, there is uniformity on
compact subsets. -/
theorem Printed.compact_deep (h : Printed (line K) V U w e) (hw : 0 ≤ w)
    {W} (hs : W ⊆ V) (hc : IsCompact W) :
    OnDeepDisks W U :=
  h.deep hw hs (evenTone_line hc)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
