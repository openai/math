module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeBound
public import OAI.AlgebraicGeometry.ZilberPink.OptimalListing
public import OAI.AlgebraicGeometry.ZilberPink.Pink.AtomPeriods
public import OAI.AlgebraicGeometry.ZilberPink.Assembly.Listing
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.DegreeEstimates
import OAI.AlgebraicGeometry.ZilberPink.Transfer.Bound
import OAI.AlgebraicGeometry.ZilberPink.Transfer.TorusPoints
import OAI.AlgebraicGeometry.ZilberPink.Pink.Countable

/-!
# Concluding via the correspondences
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

namespace Assembly

open DegreeEstimates Pink

def Domains : Prop :=
  ∀ Q : Qualification, Pairs Q → Atoms Q → Transfers Q

def Periods : Prop :=
  ∃ Q : Qualification, Pairs Q ∧ Atoms Q ∧
    ∀ T : Tile, T.Spec → Ready Q T → Extracts T

theorem from_correspondences [Family.DegreeEstimates] (d : Domains) (p : Periods) (l : Listing) :
    DegreeBound ∧ OptimalListing := by
  obtain ⟨Q,pairs,atoms,endpt⟩ := p
  have bridges : Transfers Q := d Q pairs atoms
  constructor
  · intro S _ special cm mixed
    obtain ⟨spec,tr,-⟩ := bridges mixed
    exact ⟨spec, fun _ hj => tr.recursiveBound hj
      (fun b hb => l.bounds _ b.spec (endpt _ b.spec hb))⟩
  intro S _ _ _ special canon
  have count : TorusCountable := fun s D K => (s.S D K).countable_torus
  obtain ⟨cm,mixed,rational⟩ := canon.isMixed count
  obtain ⟨spec,-,bridgeQ⟩ := bridges mixed
  obtain ⟨defd,tr⟩ := bridgeQ rational
  refine ⟨spec,fun _ hj qj => l.algorithm hj qj spec defd (tr.affine hj ?_)⟩
  intro _ b hb i
  exact ⟨endpt _ b.spec hb.1,b.defined_Qaff i qj hb.2⟩
