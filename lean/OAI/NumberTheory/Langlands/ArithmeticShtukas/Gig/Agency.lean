module
public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Checkout.Funding
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate

/-!
# Underwriting an approval at an actual atrium

Prop-kit, independent of venue/calendar/angle. Keeping growth and sprint
here to expose the calibration law to the same clients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open ArithmeticIntersections Arith LatticeModifications Supply Theme Oasis Filter _root_.Topology Anchor Almanac Stereo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  [Wires.ExtensionKit.{0, 0}]

structure Agency (W : Atrium S) (D : Daylight S) : Prop where
  grow : GrowLaw
  sprint : SprintKit
  policy {p} (hp : S.Strong p) (e : (W.B.prime p).Eval)
      (l : S.Scope p) (a : S.QuakeShape) :
    Policy (W.o p e) (l := l) (a := a) D (W.act p e).ask

variable {W : Atrium S} {D : Daylight S}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {g : Dial l a} {d : Deck U}
  {f : Face} {s : I → Schedule S.clock}
  {t : Terrain l fun _ => a} {q : ℝ}
  {G : Foundry W.bg S} {L : G.Shop} {X Y : I → WireSys W.bg.N}
  {A : (W.bg.theme S X).Patch} {K : Career L U X}

lemma Agency.fund (w : Agency W D) (hp : S.Strong p)
    {r : Mission.Run Y (W.o p e) l (fun _ => a)}
    (h : Checkout D g d f s (pitch U r) r.site t q)
    (u : d.Under f) (c : d.Covers g.pair.face)
    (fuel : A.Fueled U (W.bg.fuel S) s)
    (ok : A.OK d K.m) (face : K.f = g.pair.face) :
    K.Funded ⟨W.o p e,l,a,r,g.b⟩ D d.epoch g.n g.High (g.price t) := by
  let := w.grow
  let := w.sprint
  exact h.funds (w.policy hp e l a) u c fuel ok face

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
