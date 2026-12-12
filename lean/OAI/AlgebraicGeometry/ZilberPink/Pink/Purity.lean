module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalGroup
public import OAI.AlgebraicGeometry.ZilberPink.Period.System
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb

/-!
# A multiplicative purity criterion

For periods on products in the effective Zilber-Pink proof.
On a rational representation carrying both Hodge variations and dyadic
realizations, we test Galois actions at algebraic points on the
weight-graded level. Up to the weight action via cyclotomic character,
they should come from some reductive group D over ℚ, without being
contained in any parabolic associated to a nontrivial ℚ-cocharacter.

This will substitute for other sources of weight purity in proving the
weightCondition property needed for Part M of Zilber–Pink.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Period Filter _root_.Topology Arith.Local PeriodBounds.MarkedSystems

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Purity

def cyc (σ : GalC) : ℂˣ :=
  Units.map (stdEmbInt 2).toMonoidHom (cyclotomicCharacter ℂ 2 σ)

def loop {H : Hall} {s : H.Mark} {E : IntermediateField ℚ ℂ}
    (h : ∀ a, H.loc s a ∈ E) (σ : GalC) (hσ : Fixes σ E) :
    H.Route (H.loc s) (H.loc s) :=
  H.via σ.toRingHom (fun a => hσ ⟨_,h a⟩)

abbrev dyad {n : Type} [DecidableEq n] [Fintype n] : GL n ℚ_[2] →* GL n ℂ :=
  GeneralLinearGroup.map (stdEmb 2)

/-- Cocharacter-parabolic test (at zero). -/
def Extends {G : QGrp} (u : ℂˣ →* G) (d : G) : Prop :=
  ∃ f : ℂ → G, Regular f ∧ ∀ t : ℂˣ, f t = u t * d * (u t)⁻¹

/-- Nontrivial rational cocharacter. -/
structure Test {G : QGrp} (u : ℂˣ →* G) : Prop where
  ne : u ≠ 1
  regular : Regular u
  gal (σ t) : u (twist σ t) = G.gal σ (u t)

abbrev tendZero : Filter ℂˣ := comap Units.val (𝓝 0)

section
variable {n : Type} [DecidableEq n] [Fintype n] {D : QGrp}
variable (ρ : D.Rep n) (w : ℂˣ →* GL n ℂ)

/-- On weight-graded, g acts via w(z)ρ(d). -/
def Graded (g : GL n ℂ) (z : ℂˣ) (d : D) : Prop :=
  Tendsto (fun t => w t * g * (w t)⁻¹) tendZero (𝓝 (w z * ρ.rep d))

variable {H : Hall}

structure ClearAt (V : ArithmeticSystem 2 H n) (s : H.Mark) (E : IntermediateField ℚ ℂ)
    (h : ∀ a, H.loc s a ∈ E) : Prop where
  graded (σ hσ) (z : ℂˣ) : z^2 = cyc σ →
    ∃ d, Graded ρ w (dyad (V.tr s s (loop h σ hσ))) z d
  escape (u : ℂˣ →* D) : Test u →
    ∃ σ hσ z d, z^2 = cyc σ ∧
      Graded ρ w (dyad (V.tr s s (loop h σ hσ))) z d ∧ ¬ Extends u d

structure Clear (V : Panel 2 H n) : Prop where
  red : D.Red
  regular : Regular w
  gal (σ t) : w (twist σ t) = twist σ (w t)
  wt (s) :
    ∃ a, Tendsto (fun t => w t * (V.fiber s).action (t,t)) tendZero (𝓝 a)
  clearAt (s E) : FiniteDimensional ℚ (E : IntermediateField ℚ ℂ) →
    ∀ h, ClearAt ρ w V.toArithmeticSystem s E h

end

end Purity

/-- Multiplicative purity criterion. -/
def Purity {i : FI} (X : AffineSystem i) : Prop :=
  ∃ (D : QGrp) (ρ : D.Rep X.n), ∃ w, Purity.Clear ρ w X.V
