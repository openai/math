module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIEuler

/-!
# Costs for action entries

Representing the data of a smooth physical perturbation. Temporal weights
through any order are controlled by physical-side derivatives through one
order higher; local estimate on a compact tile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

public section

open RM Micro Set
open scoped FastInstances FastInstances.Normed

class FreightAPI : Prop where
  rep [Period] {u} (hu : Entry u) :
    CRep (entryData u) (Pack.enc Pack.state ∘ doubleState (graph u))
  add [Period] {u v} (hu : Entry u) (hv : Entry v) :
    entryData (u + v) = entryData u + entryData v
  smul [Period] (r : ℝ) {u} (hu : Entry u) :
    entryData (r • u) = r • entryData u
  global_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ [Period] {u}, Entry u → ∀ s : ℝ,
    Ball (temp k) (entryData u)
      (C * dNorm (k+1) (iSlabVol (Icc s (s + Period.len))) u)
  tile_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ [Period] {u}, Entry u → ∀ i,
    Ball (temp k) (tile i (entryData u))
      (C * dNorm (k+1) (iSlabVol (unroll i)) u)

variable [StabilizerAPI] [EdgeAPI] [Period] {u v : ESU → Phase}

theorem Entry.zero : Entry 0 :=
  ⟨fun _ => rfl, cm_const, fun p _ => StabilizerAPI.zero p, fun p _ => EdgeAPI.edge_zero p⟩

theorem Entry.add (hu : Entry u) (hv : Entry v) : Entry (u + v) :=
  ⟨fun p => congrArg₂ (· + ·) (hu.per p) (hv.per p), hu.smooth.add hv.smooth,
   fun p hp => StabilizerAPI.add (hu.adm p hp) (hv.adm p hp),
   fun p hp => EdgeAPI.edge_add (hu.wall p hp) (hv.wall p hp)⟩

theorem Entry.sub (hu : Entry u) (hv : Entry v) : Entry (u - v) :=
  ⟨fun p => congrArg₂ (· - ·) (hu.per p) (hv.per p), hu.smooth.sub hv.smooth,
   fun p hp => StabilizerAPI.sub (hu.adm p hp) (hv.adm p hp),
   fun p hp => EdgeAPI.edge_sub (hu.wall p hp) (hv.wall p hp)⟩

theorem Entry.smul (r : ℝ) (hu : Entry u) : Entry (r • u) :=
  ⟨fun p => congrArg (r • ·) (hu.per p), (cm_const (y := r)).smul hu.smooth,
   fun p hp => StabilizerAPI.smul r (hu.adm p hp),
   fun p hp => EdgeAPI.edge_smul r (hu.wall p hp)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
