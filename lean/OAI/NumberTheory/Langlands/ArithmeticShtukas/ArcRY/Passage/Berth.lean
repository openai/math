module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage.Weave
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Header
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Recore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark

/-!
# Arithmetic activation through a passage
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY.Passage

open Filter Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (X : Spark g) (r : Passage p y U V)
    {B : Backdrop} {m : Place.Actual B p} (t : Timbral m)

abbrev rise (C : Cabin) : Alps.Rise l (fun _ => g.slot l) J :=
  ⟨r.isle g l X.colors,C⟩

abbrev Flagship := ∀ C, (r.rise l X C).Forms t

abbrev Launchers (G : WireSys B.N) :=
  ∀ (C : Cabin) (j : J), G.Spec (t.sys ((r.rise l X C).host j))

variable {t} {G : WireSys B.N}
    (a : ((B.script g.setup G).theme I).Pad U)
    (σ : r.Launchers l X t G)

/-- Exact arithmetic compatibility with old pad a. -/
structure Active (n : r.Flagship l X t) : Prop where
  status (C) : (r.rise l X C).Status t X.face {(a.roll r.leg (n C)).card} (n C)
  scale (C j) : (n C).scale j = a.data.scale (r.leg.base j)
  declared : ∀ᶠ i in U.f, ∀ᶠ j in (r.leg.over i).f, ∀ C w,
    (n C).plan j w = (σ C j).sp (a.data.plan i w)
  recopy (h : t.Valid) {C D : Cabin} (e : D.Reindex C) :
    t.recopy h (r.rise l X C).host (fun _ => e) (n C) = n D

end ArcRY.Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas
