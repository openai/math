module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Fields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinConditions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistDefs

/-!
# Through a rotating screen

Hypotheses and conclusions for the packet near the waist, in physical
scale and with an orthogonal change of transverse frame.

We call `u` (coordinate 0) the label and `t` (coordinate 3) the time
along the beam. Here `X` as a suffix on fields indicates the physical,
rotated version; the prefix `g`, `p` or `h` indicates background, slow
perturbation or oscillatory perturbation, respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER
open Filter
open scoped Topology

/-- Restore physical scaling in a local master chart. -/
def natural (G : X 4 → Mat 4) (y : X 4) := Real.exp (-2*y 0) • G y

def Ambient.g (B : Ambient) := natural B.metric

namespace Tube
variable (g : Tube) (O : Mat 2)

def mapX (x : X 4) : X 4 := g.emb (turn O x)

def gX : X 4 → Mat 4 := pullMetric (g.mapX O) g.base.g

def pX (Q : Fields) : X 4 → Mat 4 :=
  pullMetric (g.mapX O) (natural fun y => unpack (g.push Q.p y))

def hX (Q : Fields) (x : X 4 × ℝ) : Mat 4 :=
  pullMetric (g.mapX O) (natural fun y => unpack (g.push (fun z => Q.h (z, x.2)) y)) x.1

/-- Geometric hypotheses on the **unrotated** tube embedding near the waist.
`x` is on axis. -/
structure FermiPoint (x : X 4) : Prop where
  time (i) : i ≠ 0 → pullMetric g.emb g.base.g x 3 i = 0
  screen (i j) : pullMetric g.emb g.base.g x (tx i) (tx j) = if i = j then 1 else 0
  conn (k i j) : x 3 = 0 → i ≠ 0 → j ≠ 0 → christ (pullMetric g.emb g.base.g) x k i j = 0
  scale : x 3 = 0 → Raw.z (g.base.a (g.emb x)) = -Pi.single 0 1

end Tube

namespace Test

variable {P ι : Type} {N : ℕ}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  (T : Test ι) (p : ℋ P)

/-- A test with uniform time costs and through the shutter. -/
structure Shuttered : Prop extends T.Valid where
  uniform : T.UniformCosts
  waistTime : T.At 0
  taper_eq : Ev (T.taper = Shutter.T T.s.r T.s.ℓ)

def Label (u : ℋ ℝ) : Prop := Ev (|u| ≤ 8*T.s.r)

/-- The retained coefficients are power small apart from the kick. -/
structure AnnOK (a : ℋ (P → Ann N)) : Prop where
  orth : Ev (∀ᶠ v in 𝓝 p, (a v).O.tp.mm (a v).O = Mat.one 2)
  w : T.K.g.Sym ⊤ (fun v => (a v).w) p (T.w 0) 1 Mask.simple
  O : T.K.g.Sym ⊤ (fun v => (a v).O) p (T.w 0) 1 Mask.simple
  c (u : ℋ ℝ) (hu : T.Label u) :
    T.J p (fun v => (a v).c) u 0 (fun _ => T.R) (T.s.ℓ ^ (0.015 : ℝ))

structure Fermi (g : ℋ (P → Tube)) : Prop where
  point (u : ℋ ℝ) (hu : T.Label u) :
    Ev (∀ᶠ z : P × (ℝ × ℝ) in 𝓝 (p, (u, 0)), (g z.1).FermiPoint (axisPt z.2))
  emb (x : ℋ (X 4)) (hx : T.In x) (ht : Ev (|x 3| ≤ T.s.ℓ)) :
    T.J p (fun v => (g v).emb) x 0 (fun _ => T.R) 1 ∧
    ordinary.Dom ((g p).emb x 0) 1

/-! ## Potential estimates delivered by the construction -/

/-- A hollow-core point; the annulus is outside this region. -/
def Hollow (x : ℋ (X 4)) : Prop :=
  T.Label (x 0) ∧ Ev (‖xx x‖ ≤ T.s.ℓ ∧ |x 3| ≤ T.s.ℓ)

def hollowCap [Cur] : X 4 := ixt T.R (fun _ => T.s.ℓ⁻¹) T.s.ℓ⁻¹

def hollowLoss : ℋ ℝ := T.R ^ (10^35 : ℝ)

/-- Estimates for the slow metric perturbation: only component 00 has large
transverse gradient; `grad` identifies this gradient throughout the hollow,
`center` and `jets` more precisely on the axis at the waist. In particular
we also control the mixed derivative as needed for the lens.

Cost choices: `core` retains the better time cost; for the precise estimates
we allow `ℓ⁻¹` per additional time derivative. -/
structure WaistEst (a : ℋ (P → Ann N)) (P₀ : ℋ (P → X 4 → Mat 4)) : Prop where
  all (x : ℋ (X 4)) (hx : T.Hollow x) :
    T.J p P₀ x 0 (T.s.core T.R) (T.s.ℓ * T.hollowLoss * T.taper (x 0) ^ 2)
  rest (x : ℋ (X 4)) (hx : T.Hollow x) (i j : Fin 4) (h : i ≠ 0 ∨ j ≠ 0) :
    T.J p (fun v y => P₀ v y i j) x 0 (T.s.core T.R)
      (T.s.ℓ ^ 2 * T.hollowLoss * T.taper (x 0) ^ 2)
  grad (x : ℋ (X 4)) (hx : T.Hollow x) (i : Fin 2) :
    T.J p (fun v y => pd (tx i) (P₀ v) y 0 0 -
      Shutter.W T.s.r (y 0) * (a v).w i)
      x 0 T.hollowCap (T.s.ℓ ^ (0.012 : ℝ) * T.taper (x 0) ^ 2)
  mixed (x : ℋ (X 4)) (hx : T.Hollow x) (i : Fin 2) :
    T.J p (fun v y => pd 3 (pd (tx i) (P₀ v)) y 0 0)
      x 0 T.hollowCap (T.s.ℓ ^ (0.07 : ℝ) * T.taper (x 0) ^ 2)
  center (u : ℋ ℝ) (hu : T.Label u) (i : Fin 2) :
    T.J p (fun v y => pd (tx i) (P₀ v) (ixt y 0 0) 0 0 -
      Shutter.W T.s.r y * (a v).w i)
      u 0 (fun _ => T.R) (T.s.ℓ ^ (0.07 : ℝ) * T.taper u ^ 2)
  jets (u : ℋ ℝ) (hu : T.Label u) (j : Fin N) (i : Fin 2) :
    T.J p (fun v y =>
      T.s.ℓ ^ (j.val+1) *
        pds (List.replicate (j.val+1) (tx 0)) (pd (tx i) (P₀ v)) (ixt y 0 0) 0 0
      - Shutter.W T.s.r y * (a v).c y j i)
      u 0 (fun _ => T.R) (T.s.ℓ ^ (0.07 : ℝ) * T.taper u ^ 2)

/-- Estimates for the oscillatory perturbation: components with neither
index 0 are a full order smaller (here allowing the worse time cost). -/
structure HollowEst (h : ℋ (P → X 4 × ℝ → Mat 4)) : Prop where
  all (x : ℋ (X 4)) (hx : T.Hollow x) (ψ : ℋ ℝ) :
    T.J p h (x, ψ) 0 (ang (T.s.core T.R))
      (T.s.ℓ ^ (1.5 : ℝ) * T.hollowLoss * T.taper (x 0))
  rest (x : ℋ (X 4)) (hx : T.Hollow x) (ψ : ℋ ℝ) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) :
    T.J p (fun v z => h v z i j) (x, ψ) 0 (ang T.hollowCap)
      (T.s.ℓ ^ (2.5 : ℝ) * T.hollowLoss * T.taper (x 0))

end Test
end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
