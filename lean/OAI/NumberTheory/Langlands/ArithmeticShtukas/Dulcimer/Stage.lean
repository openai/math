module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI

/-!
# The dulcimer deployment for P4

Config supplies determinant parameters and arithmetic height
resources. Here we don't need the cyclic list or packet shapes.
Independently fix a leg set and auxiliary panels, tilt and eyes,
preserving conductor, rank and splitter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open CategoryTheory.Langlands

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]

structure Shell (g : Config F) where
  Leg : Type
  [fin : Fintype Leg]
  [dec : DecidableEq Leg]
  aux : PanelData
  tilt : Option (FieldSetup.Binding g.setup.Main g.setup.conductor)
  eyes : Option (FieldSetup.OculusRows g.setup.Main
    (g.setup.n ^ 2 * Module.finrank ℚ F - 1))

attribute [instance] Shell.fin Shell.dec

abbrev setup (g : Config F) (b : Shell g) : FieldSetup F :=
  { g.setup with Leg := b.Leg, legs := b.fin, legDec := b.dec, aux := b.aux,
                 tilt := b.tilt, eyes := b.eyes }

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup

variable {B : Base} [HaveSun] [B.R.Full] [SlopeTensor B.R]
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}

def scope {T : Tower B} (g : Config F) (b : Shell g) (P : PlaceTower)
    (d : Donor T.K) (h : d.p ∉ g.S₀) (hv : Nonempty ((setup g b).Scope d.p)) :
    (setup g b).Scope d.p :=
  let l := g.scope P d h
  { hv.some with v := l.v, τ := l.τ, norm := l.norm }

variable (T : Tower B) [HasPicard T.K] [LevelPolicy T.K]
variable (f : Festival B P R) (g : Config F) (b : Shell g) (S : Finset Nat.Primes)

def pit : Pit (setup g b) (T.levelLock S) R where
  staff := f.rep
  ban := S
  rep := Bandstand.rep T g
  airy := (bandstand T f g S).airy

variable [GenericKit.{0}] [T.ProductLaws]

def mic (d : Donor T.K) [(B.prime d.p).Central] (h : d.p ∉ g.S₀)
    (hv : Nonempty ((setup g b).Scope d.p))
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
    (s : SkySample (B.prime d.p) C)
    (r : Recording (T.levelLock S) (s.projection.seq (genT C)).wireSys d.p) :
    (pit T f g b S).Mic where
  p := d.p
  scope := scope g b P d h hv
  C := C
  g := s.projection
  tuner := f.tuner
  geo := f.sky.fiber s.e
  choir := f.choir s.e
  vocal := f.lift.vocal s
  r := r

inductive Invited : (pit T f g b S).Mic → Prop
  | mk (d : Donor T.K) [(B.prime d.p).Central] (h : d.p ∉ g.S₀)
      (hv : Nonempty ((setup g b).Scope d.p)) (hs : d.p ∉ S)
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
      (s : SkySample (B.prime d.p) C)
      {t : Still T.D.sub.sys s.projection} {a : Cantata d s.projection}
      (hc : Bandstand.Concert T f d s t a)
      (r) (hr : r.Plays t a) : Invited (mic T f g b S d h hv s r)

def crowd : Set (pit T f g b S).Mic := {d | Invited T f g b S d}

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

/-- Dulcimer forecast display from a headliner. -/
class FestivalLaw : Prop where
  multitalented
    [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
    {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.Grouping] [B.R.GroupingEval]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]
    [HasPicard T.K] [Picard T.K] [Absorption T.K] [ScopeAPI T] [Hushing T] [LevelPolicy T.K]
    {F : Type} [Field F] [NumberField F]
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    {f : Festival B P R} (g : Config F) [AuthenticPolicy g T.K]
    (b : Shell g) {S : Finset Nat.Primes} :
    (∃ n, g.split = P.K n) → f.Headliner → g.S₀ ⊆ S →
      (pit T f g b S).Multitalented (crowd T f g b S) (KF T.K g.i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
