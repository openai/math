module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.PulseSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.FrobSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NotePulse
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Construct
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NotePerfect
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasisLift
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.UVDim
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.FFree

/-!
# Proof of PulseTheory
-/

noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp PulseAux
open OAI.AlgebraicGeometry.FunctionFieldBSD

variable {k : Type} [CommRing k]
  {X Y : AGp (Sp k)} {B : Biext X Y}

private lemma basis [DualTheory] [IsDomain k] [IsPrincipalIdealRing k]
    (U : X.UVE) (h : DualPair X Y B.pic) :
    Nonempty (Y.TanBasis (Fin U.n)) := by
  have := h.right.smooth
  have := Lift.FFree.pid k (Y.Tan (Sp.pt (.id k)))
  let K := FractionRing k
  let i := algebraMap k K
  apply Y.exists_tanBasis_of_finrank i
  rw [← (Y.lieTan _).finrank_eq]
  let c := X.cart (Sp.map i)
  let d := Y.cart (Sp.map i)
  have e : (Sp.map i).pt (Sp.pt (.id K)) = Sp.pt i := by simp
  rw [← (d.d e).finrank_eq]
  exact (h.fiber c d).dim.trans (U.dim_cart c)

private lemma adj [RigidTheory] [FVAdjunction] [IsLocallyNoetherian (Sp k)]
    (h : DualPair X Y B.pic) (p : ℕ) [Fact p.Prime] (hp : (p : k) = 0) :
    Nonempty (Adjunction p B) := by
  have q : (p : Γ(Sp k, ⊤)) = 0 := by
    rw [← map_natCast Sp.global, hp, map_zero]
  let f := (Sp k).iterateFrobenius p q 1
  let c := X.cart f
  let d := Y.cart f
  have fv : Nonempty (SBend B (B.base c d) c.fr d.versch) := by
    apply exists_bend h.left (h.right.of_cart d)
    rw [Biext.base_pic]
    exact FVAdjunction.fr h.left h.right h.bi c d
  have vf : Nonempty (SBend (B.base c d) B c.versch d.fr) := by
    apply exists_bend (h.left.of_cart c) h.right
    rw [Biext.base_pic]
    exact FVAdjunction.versch h.left h.right h.bi c d
  exact ⟨⟨q, _, _, c, d, fv.some, vf.some⟩⟩

public instance pulseTheory [DualTheory] [RigidTheory] [FVAdjunction] [Crystal.AS] :
    PulseTheory where
  exists_pulse B U dual p _ hk := by
    obtain ⟨b⟩ := basis U dual
    obtain ⟨n⟩ := exists_lieNote B dual U b
    obtain ⟨a⟩ := adj dual p hk
    exact n.pulse a

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
