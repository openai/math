module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.VaporAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log LegTwist

variable {C : Context} {B : Bead C}

abbrev Spec.edge (s : Spec) (τ : ℕ) : Cut Leg :=
  ⟨τ • s.leg, nsmul_nonneg s.leg_pos.le τ⟩

namespace Day

variable (d : B.Day)

lemma cuts_leg (τ) : d.cuts τ = [legCut () (B.edge τ)] :=
  congrArg (fun x => [x]) ((hub C).tw_legCut d.k ()
    ((hub C).beadFibre (hub_light C) B.toSpec τ))

lemma moored (τ) : d.watch.Moored (d.cuts τ) () := by
  rewrite [d.cuts_leg]
  exact d.watch.moored_leg ..

abbrev wisp (τ) (m : Brume d.p) : d.hall 1 τ ⟶ d.hall 1 τ :=
  d.watch.brume 1 (d.moored τ) m

abbrev wispPeer (τ) (m : Brume d.p) :=
  (d.beadView 1 τ).peer (d.beadView 1 τ) ((Γmap (d.wisp τ m)).app d.zero)

end BSD.P4.Bead.Day

end

end OAI.NumberTheory.BirchSwinnertonDyer
