module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Parade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Unboost

/-!
# Cart covectors beneath a boosted wave

Unboosted polarization representatives used to read reception rows of the
GH transition. All real (K) valued. The badge is close to a pair of physical
TT polarizations times their transported amplitude. We also give exact identities
at window points, including the tilt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false

@[expose] public section
noncomputable section

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

open T.Glide

namespace Kit

variable (k : Kit m K) (h : Hue m) (a : Coord K)

/-- Principal null covector, unboosted. -/
def du : K4 := (k.b.jac h a)⁻¹ᵀ *ᵥ Pi.single 0 1

/-- Polarization covectors. -/
def cov (i : Fin 2) : K4 :=
  let P := (k.b.wing h).pol 0 a
  k.unit • ((k.b.jac h a)⁻¹ᵀ *ᵥ SW.Rosen.co (P * Pᵀ)⁻¹ P 0 i)

/-- Transport amplitude. -/
def amp : K :=
  let P := (k.b.wing h).pol 0 a
  (root (root (P * Pᵀ)⁻¹.det))⁻¹

end Kit

namespace Skin

variable (s : Skin m) (A : Ann K) (h : Hue m)
local notation "u" => s.kit.du h
local notation "C" => s.kit.cov h
local notation "w" => s.kit.amp h

/-- Pointwise ordinary screen certificate, through any lit point. -/
structure RibbonAt (a : Coord K) (g : Geo.Mat K) : Prop where
  null : u a ⬝ᵥ (g⁻¹ *ᵥ u a) = 0
  orth (i) : C a i ⬝ᵥ (g⁻¹ *ᵥ u a) = 0
  pair (i j) : C a i ⬝ᵥ (g⁻¹ *ᵥ C a j) = if i = j then 1 else 0
  du : Price (-s.fee) (u a)
  cov : Price (-s.fee) (C a)
  amp : ExactPrice 0 (w a)
  approx (v) : Price 0 v → ∀ j, Price (10 ^ 9 * s.f * db m)
    (s.kit.badge h v j a - (w a • SW.pols (C a) j).map (algebraMap K KC))

structure Ribbon : Prop where
  bound {a} : s.b.Lit h a → s.RibbonAt h a (A.gCart ((s.b.chart h).pos a))
  lifts : LiftsOn u {a | s.b.Lit h a} ∧ LiftsOn C {a | s.b.Lit h a} ∧
    LiftsOn w {a | s.b.Lit h a}
  width {a} : s.b.Lit h a →
    let D := disc (s.f * (2.02 * h.band.scale)) a
    Hol u D ∧ Hol C D ∧ Hol w D
  hol {X : Type} [Arcs X] {f : X → Coord K} {D : Set X} :
    (∀ x ∈ D, s.b.Lit h (f x)) →
    Hol ((s.b.wing h).pol 0 ∘ f) D →
    Hol (fun x => (s.b.jac h (f x))⁻¹) D →
    Hol (u ∘ f) D ∧ Hol (C ∘ f) D ∧ Hol (w ∘ f) D
  slide {φ a b} : Axial φ → s.b.Lit h a → s.b.Lit h b →
    (s.b.chart h).pos b = φ.iso.pos ((s.b.chart h).pos a) →
    u b = φ.iso.m *ᵥ u a ∧ (∀ i, C b i = φ.iso.m *ᵥ C a i) ∧ w b = w a

end Skin

/-- Reading boosted TT tests. -/
structure Unboost.Logo (u : Unboost) (w : Window) (z : K4)
    (b : Fin 2 → KM) (a : K) : Prop where
  amp : w.amp z = algebraMap K KC a
  badge (i) : b i = (u.unit ^ 2 * w.amp z) • (u.J⁻¹ᵀ * u.tilt i * u.J⁻¹)
  test (f i) : EE.pair (w.h z i) (w.F f z) =
    (w.e z)⁻¹ * (w.jac z).det * w.scale / w.amp z * EE.pair (b i) (f (w.chart z))

variable [E.Size]

def Skin.Logo (s : Skin m) (i : Mode m K) (z : K4) : Prop :=
  let r := score i
  let a := s.boost r z
  (s.unboost i z).Logo (s.window i) z (fun j => s.kit.badge r.anchor (s.kit.vel r) j a)
    (s.kit.amp r.anchor a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
