module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
Concrete adapter of `Audition` to the Vocal framework of Paper 4.
Only actual-system observations: `d : P.Mic` is concrete data to evaluate
members of a candidate family that we later certify.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FundamentalCurve EN Filter
variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit}

structure Pit (S : FieldSetup F) (L : T.Lock) (R : RateAtlas K) where
  staff : KitRep K B.R.N
  ban : Finset Nat.Primes
  rep : T.Z → Idele S.E → Prop
  airy (D : WireSys B.R.N) [D.Complete] [D.Independent] (w : PosReal)
      {M : Lab finiteKit} : D.Flag (staff.wire (R w M)) → Prop

namespace Pit

open CategoryTheory.Langlands

variable {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}

abbrev audition (P : Pit S L R) : Audition S L R :=
  ⟨P.ban, P.staff.wire, P.airy, P.rep⟩

variable [GenericKit.{0}] [T.ProductLaws]
variable (P : Pit S L R)

/-- A candidate measurement tuple. -/
structure Mic where
  p : Nat.Primes
  scope : S.Scope p
  C : Ac.{0}
  [abel : Abel C]
  [tau : TauDepth C]
  [measured : Measured C]
  [complete : LengthComplete C]
  [core : LocalCore C]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [tensorMeas : TensorMeasured (FG C)]
  g : TFun B.R.N (FB C)
  tuner : Tuner
  geo : Geo K
  choir : Choir R geo p
  vocal : Vocal (P.staff.seq g.core) geo
  r : Recording L (g.seq (genT C)).wireSys p

attribute [instance] Mic.abel Mic.tau Mic.measured Mic.complete Mic.core Mic.sem
  Mic.tail Mic.tensorMeas

variable {P}
namespace Mic
variable [VelocityKit.{0}]
variable (d : P.Mic)

abbrev sys : WireSys B.R.N := (d.g.seq (genT d.C)).wireSys

abbrev singer : Vocalist R d.p d.C :=
  ⟨d.tuner, d.geo, d.choir, _, d.vocal⟩


/-- Observer's flag on a beam. -/
abbrev hears {A : Lab K} (x : RayBeam (State d.geo A)) :
    d.sys.Flag (P.staff.wire A) := d.vocal.score x.dir

abbrev ear : P.audition.Ear where
  p := d.p
  l := d.scope
  D := d.sys
  complete := inferInstance
  r := d.r
  signal m w _ z t := d.hears ((d.choir.sing m z t).take w)

end Mic
end Pit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
