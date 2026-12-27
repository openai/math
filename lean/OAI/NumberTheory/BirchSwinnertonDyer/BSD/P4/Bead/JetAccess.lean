module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeaderJet
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet

/-!
# Accessors for opaque bead jet functions

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log

variable {C : Context} (B : Bead C) (V : Primary) (p : Nat.Primes) (τ : ℕ)

lemma jetD_eq :
    B.jetD V p τ = (B.header.dVP V p τ).push (B.indexEval p) := by
  exact (B.record p).pos_eq V τ

lemma jetN_eq :
    B.jetN V p τ = (B.header.nVP V p τ).push (B.indexEval p) := by
  exact (B.record p).neg_eq V τ

lemma jetF_eq :
    B.jetF V p = (B.header.fVP V p).push (B.indexEval p) := by
  exact (B.record p).sub_eq V

lemma jetJ_eq :
    B.jetJ V p = (B.header.jVP V p).push (B.indexEval p) := by
  exact (B.record p).quo_eq V

lemma beta_eq (i : V.obj.ι) :
    B.beta V p i τ = (B.indexEval p).map (B.header.betaVP V p τ i) := by
  exact (B.record p).beta_eq V τ i

lemma jet_eq :
    B.jet p τ = ((B.indexEval p).mapEndAlgHom ℚ_[p] _).comp (B.header.jetVP p τ) := by
  exact (B.record p).jet_eq τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
