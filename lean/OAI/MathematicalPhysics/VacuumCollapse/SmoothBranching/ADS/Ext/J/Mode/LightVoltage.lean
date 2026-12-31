module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLight

/-!
# Square-energy estimates for field operators

These complement the laws in `LightTheory`. They apply to general
backgrounds. We also give the stability under `L` of analytic
dependence on labels in narrow families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Emission

variable [Zoom]

/-- Energy estimates in a balanced window. -/
structure Power (w P R : ℝ) (l : Label) : Prop where
  deriv {u : K4 → KC} (hu : Window P R l u) (i : Fin 4)
    {r} : Energy r u → Energy (r - R) (Cal.D i u)
  of_price {u : K4 → KC} (hu : Window P R l u)
    {r} : Price r u → Energy r u
  of_priceM {u : MF} (hu : Window P R l u)
    {r} : Price r u → Energies r u
  priceM {p : Plane} (bal : InBalance p w P R l)
    {u : MF} (hu : Window P R l u)
    {r} : Energies r u → Price (r - 2 * R) u
  jet {u : MF} (hu : Window P R l u) (a : Invoice.Spot)
    {r} : Energies r u → Energy (r - a.weight * R) (fun X => jet4 u X a)
  L {G : Rest} (hg : G.Valid) (base : ∀ X : K4, Price 0 (X 2) → Price 0 (G.base X))
    {u : MF} (hu : Window P R l u)
    {r} : Energies r u → Energies (r - 2 * R) (G.L u)

  sub_L {G H : Rest} (hg : G.Valid) (hh : H.Valid) {e : ℝ}
    (base : ∀ X : K4, Price 0 (X 2) →
      Price 0 (G.base X) ∧ Price 0 (H.base X) ∧ Price e (G.base X - H.base X))
    {u : MF} (hu : Window P R l u)
    {r} : Energies r u → Energies (r - 2 * R + e) (G.L u - H.L u)

/-- Field energy calculus. -/
class EnergyTheory : Prop where
  laws [Zoom] : EnergyLaws
  addM [Zoom] {l : Label} {u v : MF} (hu : Profile l u) (hv : Profile l v)
    {r} : Energies r u → Energies r v → Energies r (u + v)
  power [Zoom] {w P R : ℝ} {l : Label} (h : Balanced w P R l) : Power w P R l
  stripArc_L [Zoom] {w P R : ℝ} {G : Rest} (hg : G.Valid)
    {l : K → Label} (hl : Arc l) {u : K → MF}
    (hu : ∀ z ∈ delta, Balanced w P R (l z) ∧ Price 0 (l z).ell ∧ Window P R (l z) (u z))
    (ha : StripArc (fun z => (l z).ell) u) :
    StripArc (fun z => (l z).ell) (fun z => G.L (u z))

namespace Balanced
export EnergyTheory (power)
end Balanced

namespace Energy

variable {p q : ℝ} {u : K4 → KC}

theorem mono (h : Energy p u) (hle : q ≤ p) : Energy q u :=
  Price.mono h ((mul_le_mul_iff_right₀ zero_lt_two).mpr hle)

theorem neg (h : Energy p u) : Energy p (-u) := by
  simpa only [Energy, Pi.neg_apply, KC.neg_re, KC.neg_im, neg_sq] using h

theorem zero [EnergyTheory] : Energy p 0 :=
  EnergyTheory.laws.zero p

end Energy

namespace Energies

variable {p q : ℝ} {u : MF}

theorem mono (h : Energies p u) (hle : q ≤ p) : Energies q u :=
  fun i j => (h i j).mono hle

theorem neg (h : Energies p u) : Energies p (-u) :=
  fun i j => (h i j).neg

theorem zero [EnergyTheory] : Energies p 0 :=
  fun _ _ => Energy.zero

end Energies

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode
