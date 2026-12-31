module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Compact response on the zoom field

See also `CRRaw`. Here are the operators and estimates needed most, in the regime
where the solve itself is perturbative in Price.

In transferring between K and the reals we allow slight variations in radial
boundaries; the annulus here is slightly more stringent, and the belt is narrowed
a little. The belt carries an extra collar to make germ operations straightforward.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix
open ZoomCalc AxK EE.Spot

section

variable [Zoom]

abbrev KFieldM := KV 4 → KMat 4 4
abbrev KFieldV := KV 4 → KV 4

def kSourceAnn : Set (KV 4) :=
  {x | srad x ∈ Set.Icc 2.6 4}

def kBelt : Set (KV 4) :=
  {x | srad x ∈ Set.Icc 2.4 5 ∨ High 0 (srad x - 2.4) ∨ High 0 (srad x - 5)}

/-- Of same price as the tenth power of the radius from `CRRaw`. -/
def radius10 (h : K) (x : KV 4) : K :=
  h ^ 9 + (srad x - 3)^10 + (x 3)^10

section

variable {E : Type} [Prices E]

/-- Price-only Y bound on the belt. There is no Hölder seminorm. -/
def KY (h : K) (p : ℝ) (f : KV 4 → E) : Prop :=
  ∀ x ∈ kBelt, ∀ q : ℝ, ExactPrice (10*q) (radius10 h x) →
    Price (p - q/2) (f x)

variable [Sub E] [SMul K E] [Arcs E]

structure KY1 (h : K) (p : ℝ) (f : KV 4 → E) : Prop where
  bound : ∀ x ∈ kBelt, Price p (f x)
  der : ∀ i, KY h p (Cal.D i f)

structure KX (h : K) (p : ℝ) (f : KV 4 → E) : Prop where
  bound : ∀ x ∈ kBelt, Price p (f x)
  der : ∀ i, KY1 h p (Cal.D i f)

end

structure KSymM (S : KFieldM) : Prop where
  symm : ∀ x, (S x).IsSymm
  toric : ∀ x, ToricAt S x
  rev : ∀ x, ReversibleAt S x

structure KSymV (H : KFieldV) : Prop where
  time : ∀ x, StationaryAt H x
  axial : ∀ z x, H (rot z x) = rotM z *ᵥ H x
  rev : ∀ x, H (AxK.rev x) = revM *ᵥ H x

structure KSourceM (w : ℝ) (S : KFieldM) : Prop extends KSymM S where
  lifts : Lifts S
  hol : ∀ x, Hol S (disc w x)
  support : Function.support S ⊆ kSourceAnn

structure KSourceV (w : ℝ) (H : KFieldV) : Prop extends KSymV H where
  lifts : Lifts H
  hol : ∀ x, Hol H (disc w x)
  support : Function.support H ⊆ kSourceAnn

/-- Perturbative regime. -/
structure LightCore (w : ℝ) (h a : K) : Prop where
  pos : 0 < h
  high : High 0 h
  width : Low w h
  spin : High 0 a

structure Light (w : ℝ) (h a Λ : K) (S : KFieldM) (H : KFieldV) : Prop
    extends LightCore w h a where
  sourceS : KSourceM w S
  sourceH : KSourceV w H
  cosmo : High 0 Λ
  highS : ∃ p > 0, KY h p S
  highH : ∃ p > 0, KY1 h p H

def kSolves (a Λ : K) (S : KFieldM) (H : KFieldV) (g : KFieldM) : Prop :=
  Set.EqOn (DeT.redDen Λ (vol g) g (KerrK.bl a) H) S kBelt

structure KSol (w : ℝ) (a Λ : K) (S : KFieldM) (H : KFieldV) (g : KFieldM) : Prop where
  lifts : LiftsOn g kBelt
  hol : ∀ x ∈ kBelt, Hol g (disc w x)
  metric : ∀ x ∈ kBelt, IsMetricAt g x
  toric : ∀ x ∈ kBelt, ToricAt g x
  rev : ∀ x ∈ kBelt, ReversibleAt g x
  solves : kSolves a Λ S H g

end

class KRespond where
  kcr [Zoom] : (h a Λ : K) → KFieldM → KFieldV → KFieldM

export KRespond (kcr)

class LightTheory [KRespond] : Prop where
  zero [Zoom] {w : ℝ} {h a : K} :
    LightCore w h a →
    Set.EqOn (kcr h a 0 0 0) (KerrK.bl a) kBelt
  sol [Zoom] {w : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV} :
    Light w h a Λ S H →
    KSol w a Λ S H (kcr h a Λ S H)
  lip [Zoom] {w p : ℝ} {h a Λ Λ' : K} {S S' : KFieldM} {H H' : KFieldV} :
    Light w h a Λ S H → Light w h a Λ' S' H' →
    Price p (Λ - Λ') → KY h p (S - S') → KY1 h p (H - H') →
    KX h p (kcr h a Λ S H - kcr h a Λ' S' H')
  gauge [Zoom] {w p : ℝ} {h a Λ : K} {S : KFieldM} {H : KFieldV} :
    Light w h a Λ S H →
    let g := kcr h a Λ S H
    KY h p (divDen g S) →
    KX h p (DeT.w g (KerrK.bl a) - H)
  edit [Zoom] {w : ℝ} {h a Λ : K} {S S' k : KFieldM} {H H' : KFieldV} :
    Light w h a Λ S H → Light w h a Λ S' H' →
    KSourceM w k → (∃ p > 0, KX h p k) →
    kSolves a Λ S' H' (kcr h a Λ S H + k) →
    Set.EqOn (kcr h a Λ S' H') (kcr h a Λ S H + k) kBelt
  lifts [Zoom] {P R : Type} [Reps P R] {U : Set P}
      {w : ℝ} {h a : K} {Λ : P → K} {S : P → KFieldM} {H : P → KFieldV} :
    (∀ t ∈ U, Light w h a (Λ t) (S t) (H t)) →
    LiftsOn Λ U →
    LiftsOn (Function.uncurry S) (U ×ˢ Set.univ) →
    LiftsOn (Function.uncurry H) (U ×ˢ Set.univ) →
    LiftsOn (fun z => kcr h a (Λ z.1) (S z.1) (H z.1) z.2) (U ×ˢ kBelt)
  arc [Zoom] {w : ℝ} {h a : K} {Λ : K → K} {S : K → KFieldM} {H : K → KFieldV} :
    (∀ t ∈ delta, Light w h a (Λ t) (S t) (H t)) →
    Arc Λ → (∀ x, Arc fun t => S t x) → (∀ x, Arc fun t => H t x) →
    ∀ x ∈ kBelt, Arc (fun t => kcr h a (Λ t) (S t) (H t) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
