module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette

/-!
# Transfer to and from bulk localization

For the reflecting proof, ADS qecho and qpre.

* Restriction: a field localized in spacetime (`Plan.Bulk`), viewed along
a stamped front which itself obeys radial localization, gives a radially
localized field. This holds through the full radial segment with both
endpoints, using the no-hit lemma there.
* Transition lemma at an interior box: spread a family of radially
localized fields back into spacetime, switching to a plan with narrow
width at the primary mark. Pulling frequencies gives exactly allowed
frequencies (the narrow width kills any uncertainty in the missing,
normal, component). This is the local ingredient for handing off
pulses to low-frequency data after introducing narrower strips.

Exports `[Channel.Transfer]` (proved separately). Use alongside
`[Channel.Theory]` for general radial localization lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Echo

open Wave.Lab
open Echo.Rays (Dir)

variable [Request] [Design] [Block] [Loom]

/-- Normalize the null coordinate at `y`, by the span of one box. -/
def param (Q : Plan) (σ : Dir) (y z : KESU) : K :=
  (Rays.co z σ - Rays.co y σ) / Box.spanAt Q.s.L Q.p (Rays.co y σ)

def nDir (z : KESU) : KS2 :=
  KSph.toSph (Rays.n z)

class Transfer : Prop where
  /-- Restriction of a bulk field to an almost radial graph. -/
  restrict {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      {P : Plan} {σ : Dir} {k r w : ℝ} {f : TField A} {ν : Phase} {t : Channel.Field K} :
    P.Bulk k f → P.Valid k → Good P →
    Price 0 ν → Cool P σ r t → 2 * k ≤ r → 2 * k < w →
    Cost w (Set.Icc 0 (K.pi / 2)) (fun θ x n => t θ x n - σ.val * x) →
    Cool P σ r (fun θ x n =>
      stamp ν f θ (ktx (t θ x n) ((K.sin x / (1 + K.cos x)) • n.1)))

  /-- Frequency test at a box of the new plan `Q`, where we have local
  agreement with a family `f` on radial segments. -/
  transition {P Q : Plan} {k k' : ℝ} {σ : Dir} {y : KESU} {j : K}
      {f : K → Channel.Field K} {ν c : Phase} {g : Phase → KESU → K} :
    P.Valid k → Q.Valid k' → Q.Refines P → Good P →
    Rays.χ y ∈ middle P →
    IntK j → Price (2 * k) (Rays.co y σ - K.pi * j) →
    Price (2 * k) (Q.s.L (Rays.co y σ)) →
    (∀ a, Price 0 a → Mid P σ (f a)) →
    LiftsOn (fun z => (f z.1).flat z.2) (Box.tile K ×ˢ belt (middle P)) →
    (∀ θ, ∀ x ∈ middle P, ∀ n, Hol (fun a => f a θ x n) (Box.tile K)) →
    Price 0 ν →
    (∀ z, Rays.Adj Q.s.L Q.p y z → ∀ θ,
      g θ z = f (param Q σ y z) (θ - z.1 • ν + c) (Rays.χ z) (nDir z)) →
    ∀ {l : Phase} {η : Box.Patch}, l.Label →
      Box.Saw Q.s.L Q.p y (fun z => Phase.coeff (fun θ => (g θ z : KC)) l) η →
      Rays.Allow Q y l (Box.dual Q.s.L Q.p y η)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel
