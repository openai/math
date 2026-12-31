module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Transfer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Quote
public import OAI.NumberTheory.Langlands.AbelClimb
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyTower
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Quoting a sensor on a joint coupon

Here the width compatibility is from the coastal/kernel argument and
the **other** coupon fees agree. No reverse compatibility needed.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

open Stand
open scoped Ac

class AltitudeKit : Prop where
  climb [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    (x : Years K S) (U : UFrame I) [U.CI] (m : S.Records) :
    Climb (len (coeff x U m).C) (fun _ => True)

variable [AltitudeKit] [U.CI]

omit [AltitudeKit] in
private theorem complete (x : Years K S) (m : S.Records) :
    LengthComplete (coeff x U m).C :=
  inferInstanceAs (LengthComplete (plank U (x.lamp m)).cat)

variable {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
    {wide : Qty → Prop} {fee : Qty → M → ℝ}
    {j : Face}

lemma due_assembly
    {c : Recipe U (x.lamp m) M} (g : c.Good (m.station U j) wide fee)
    {ℓ b y k n} (w : wide ℓ)
    (sw : Swell (x.machine m) (m.station U j) ℓ b y k n) :
    Assembly Ω (c.k ℓ b) (fun z => n * fee ℓ z) (due x U m c Ω ℓ b).cash := by
  let : LengthComplete (bowl U (x.lamp m)).C := complete x m
  exact collect_spec <| ((g.earns w sw).captures Ω).exists_assembly
    (AltitudeKit.climb x U m) (fun _ => trivial)

variable {P : PairYears K S} {s : P.Slides} {r : ℝ}
  (h : P.Regular U r s)

theorem coupon [GammaWidthLaw] {bt n} (a : P.Both U bt n F m)
    {Y : Gleaner P.wide U m} {Z : Gleaner P.yr U m}
    (partners : Partners h F Y Z)
    {R : Row M (Stand.venue P.wide U F m).C.Obj}
    {T : Row M (Stand.venue P.yr U F m).C.Obj}
    {v : (P.yr.scenery.noonSeeds m U F).Obj} (z : R.src ≅ (gen P.wide U F m).obj v)
    (z' : T.src ≅ (gen P.yr U F m).obj v)
    {p} (mix : P.Sampled U F m p) {ow ob}
    {c : Recipe U (P.wide.lamp m) M} {d : Recipe U (P.yr.lamp m) M}
    (gc : c.Good (m.station U j) wide fee)
    (gd : d.Good (m.station U j) wide fee)
    (cross : Cross h m j wide c d)
    {ℓ b y k t} (w : wide ℓ)
    (sw : Swell (P.yr.machine m) (m.station U j) ℓ b y k t)
    {f : Tape (P.yr.scenery.machine m) (throughNoon P.yr.scenery m U F v p).box b}
    (ew : Earns P.wide U m F c Ω R v z.hom ⟨p,ow⟩ ℓ b f)
    (eb : Earns P.yr U m F d Ω T v z'.hom ⟨p,ob⟩ ℓ b f) :
    let Γ := see P.wide U F m Y ⟨p,ow⟩
    let X : (Stand.venue P.yr U F m).C.Obj ⥤ (Stand.venue P.wide U F m).C.Obj :=
      (P.widen U .direct F m).h
    Quote Y.metal Ω r
      (R.map Γ)
      ((T.map X).map Γ)
      (Γ.map (z.hom ≫ (P.resize U F m .direct).app v ≫ X.map z'.inv)) := by
  let := complete (U := U) P.wide m
  let := complete (U := U) P.yr m
  have receipt := transfer h a (GammaWidthLaw.gamma h a) partners z z' mix ew eb
  exact quoted partners.1 h.scales (due_assembly gc w sw) (due_assembly gd w sw) (cross w sw) receipt

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
