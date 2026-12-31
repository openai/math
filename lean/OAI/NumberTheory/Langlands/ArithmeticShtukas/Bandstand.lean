module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Certified
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Hosts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Playback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Scope
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FoamGLift
public import OAI.ArithmeticGeometry.Langlands.FoamSpray.FoamBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LockSubtotal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Refrain
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.Portrait
public import OAI.NumberTheory.Langlands.Soloist

/-! Fixed arithmetic pit for a multi-rate festival. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [HaveSun] [B.R.Full] [SlopeTensor B.R]
variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable (T : Tower B) [HasPicard T.K] [LevelPolicy T.K] (f : Festival B P R) (g : Config F)
variable (S : Finset Nat.Primes)

def Bandstand.rep (a : T.Z) (x : Idele g.E) : Prop :=
  ∃ z, ZF.subtype T.K g.i z = a ∧ IdeleClass.mk g.E x = (picard T.K g.i z)⁻¹

def bandstand : Pit g.setup (T.levelLock S) R where
  staff := f.rep
  ban := S
  rep := Bandstand.rep T g
  airy D _ _ w M x := ∃ _ : f.lift.Sound,
    (f.lift.spray 1).Foam D (A := R w M) x

namespace Bandstand

open CategoryTheory.Langlands

variable [GenericKit.{0}]
variable [T.ProductLaws]

section
variable (d : Donor T.K) [(B.prime d.p).Central]
variable (h : d.p ∉ g.S₀)
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
variable (s : SkySample (B.prime d.p) C)
variable (r : Recording (T.levelLock S) (s.projection.seq (genT C)).wireSys d.p)

def mic : (bandstand T f g S).Mic where
  p := d.p
  scope := g.scope P d h
  C := C
  g := s.projection
  tuner := f.tuner
  geo := f.sky.fiber s.e
  choir := f.choir s.e
  vocal := f.lift.vocal s
  r := r

structure Concert (t : Still T.D.sub.sys s.projection) (a : Cantata d s.projection) :
    Prop where
  actual : s.Actual
  site : s.e = d.eval
  chorus : Chorus d t a
  portrait : s.Portrays t
  mixed : ∃ mix, (f.lift.vocal s).Hosts (f.choir s.e) mix ∧ mix.Valid ∧
    ∀ {U g}, mix.watch U g → a.Refrain U g

end

inductive Invited : (bandstand T f g S).Mic → Prop
  | mk (d : Donor T.K) [(B.prime d.p).Central] (h : d.p ∉ g.S₀) (hs : d.p ∉ S)
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
      (s : SkySample (B.prime d.p) C)
      {t : Still T.D.sub.sys s.projection} {a : Cantata d s.projection}
      (hc : Concert T f d s t a)
      (r) (hr : r.Plays t a) : Invited (mic T f g S d h s r)

def crowd : Set (bandstand T f g S).Mic := {e | Invited T f g S e}

variable [VelocityKit.{0}]

def Sanctioned : Prop :=
  ∀ S, g.S₀ ⊆ S → (bandstand T f g S).Certified (crowd T f g S)

end Bandstand

end OAI.NumberTheory.Langlands.ArithmeticShtukas
