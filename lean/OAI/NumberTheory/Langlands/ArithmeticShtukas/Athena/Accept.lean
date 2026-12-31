module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.SuitableInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherAPI.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Vestibule.Site
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Music
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Concerto
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus.Recording
import OAI.NumberTheory.Langlands.Donor.CycloPolicy
import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Recital

/-! # Playing and recording each donor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Athena

open CategoryTheory.Langlands

variable (W : Athena g)
variable [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K]
variable [Festival.VoucherAPI] [Concerto] [RankQuotients.{0}] [W.T.SecantLaws]

theorem accept_at (pass : W.f.Headliner)
    (m : Marking W.B) (suit : W.f.SuitableInk m) (d : Donor W.T.K) (h : d.p ∉ g.S₀)
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
      [StarTensor C] [WindowTensor C]
    {V : TFun W.B.R.N (FB C)} {v}
    (att : (V.seq (genT C)).wireSys.Attained) :
    letI := W.center d.p
    ∀ s : SkySample (W.B.prime d.p) C, s.Actual → s.e = d.eval →
      s.projection = V → W.f.soloist s = W.vocalist d.p d.eval (V := V) v →
      ∃ w, W.Music d h v w ∧
        w.mixer = (s.tour m).mixer ∧
        ∃ t : Still W.T.D.sub.sys s.projection, s.Portrays t ∧ HEq t w.still := by
  let := W.center d.p
  intro s act site cast sings
  obtain ⟨_, bravo, playbill, runs, mix, ⟨x, u, concert⟩⟩ :=
    Dusk.recital W.toVestibule W.T pass m suit d att act site cast sings
  let w : W.Welcome d x.sample.projection :=
    ⟨u.mixer, u.still, u.cantata,
     fun _ hs => u.raw _ (d.good_le_policyLevel hs),
     fun _ hs => u.owns _ (d.good_le_policyLevel hs)⟩
  refine ⟨w, ⟨bravo, playbill, runs, fun S hs => ?_⟩, mix, _, concert.portrait, HEq.rfl⟩
  exact Bandstand.Invited.mk d h hs x.sample concert _ (w.plays (W.f.lift.vocal x.sample) h S hs)

end Athena
end OAI.NumberTheory.Langlands.ArithmeticShtukas
