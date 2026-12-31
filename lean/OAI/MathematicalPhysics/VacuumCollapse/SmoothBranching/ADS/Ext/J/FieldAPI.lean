module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetAMACombat

/-!
# Profile toolkit

Laws for the fields of the station calculations. In particular:

* Einstein operators, second variation, and transformations of
  fields, including Green/slope identities.
* Slot algebra and automatic joint liftability of solvers.
* Bands for the hard strategy.
* Penrose tapes and price widths.

For use, assume `[ProfileTheory]`. Get the laws with:

* `h.field` at a valid rest, and `h.fieldLive`, `h.fieldCost`,
  `h.fieldRecord`.
* `h.field` at a coat; also `h.fieldCloth`.
* `h.fieldTape`, `h.fieldSite`, `h.fieldHard` at a valid plane.
* `h.fieldStage`, `h.fieldHard` at a valid stage.
* `Rest.liftsOn_answer` (moving-background version).

The specifications are here and in Laws, Tape, Width.
Utilities independent of `ProfileTheory` include:

* Character (regularity and frequency laws),
  Pave (pave integral, pairing and pocket source),
  Transform (operations, including normalization conventions).
* Sleeve, Window and Ratio (analytic widths, and hard-band basics).

See ADS jfabric, jbelt, janchor; F E2/4/12.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

namespace Rest

variable [Zoom] (G : Rest)

/-! ## Nonstationary fields -/

/-- `Valid` without stationarity. -/
structure Live : Prop where
  reg : Reg G.g
  sym : SymF G.g
  neg : ∀ X, (G.g X).det < 0
  det : ∀ X, ExactPrice 0 (G.g X).det

theorem Valid.live {G : Rest} (h : G.Valid) : G.Live :=
  ⟨h.reg,h.sym,h.neg,h.det⟩

local notation "VF" => K4 → Fin 4 → KC

/-- The (complex) density of the rest. -/
abbrev groundDen : MF :=
  EE.Spot.density (G.lam : KC) G.mu G.gc

/-- The (real) density. -/
abbrev realDen : Metric :=
  EE.Spot.density G.lam (EE.Spot.vol G.g) G.g

/-- Local identities, also available at nonstationary backgrounds. -/
structure LiveLaw : Prop where
  reg_gc : Reg G.gc
  sym_gc : SymF G.gc
  reg_mu : Reg G.mu
  mu_ne_zero (X) : G.mu X ≠ 0
  reg_mu_inv : Reg (fun X => (G.mu X)⁻¹)
  reg_inv : Reg (fun X => (G.gc X)⁻¹)
  reg_base (i) : Reg (fun X => G.base X i)
  metricAt (X) : EE.Spot.IsMetricAt G.g X
  metricAt_c (X) : EE.Spot.IsMetricAt G.gc X
  volumeAt (X) : EE.Spot.IsVolumeAt G.gc G.mu X
  density_zero {X} (h : G.Vacuum X) : EE.Spot.density (G.lam : KC) G.mu G.gc X = 0
  div_L {u X} (hu : Reg u) (su : SymF u) (h : G.Vacuum X) :
    EE.Spot.divDen G.gc (G.L u) X = 0
  L_lie {u : VF} (hu : Reg u) :
    G.L (EE.Spot.lieCov u G.gc) =
      EE.Spot.lieDen u (EE.Spot.density (G.lam : KC) G.mu G.gc)
  sym_lie (u : VF) : SymF (EE.Spot.lieCov u G.gc)
  L_zero : G.L 0 = 0
  L_add {u v} (hu : Reg u) (hv : Reg v) : G.L (u + v) = G.L u + G.L v
  L_sub {u v} (hu : Reg u) (hv : Reg v) : G.L (u - v) = G.L u - G.L v
  L_smul {u} (hu : Reg u) (c : KC) : G.L (c • u) = c • G.L u
  L_bar {u} (hu : Reg u) : G.L (bar u) = bar (G.L u)
  reg_L {u} (hu : Reg u) : Reg (G.L u)
  sym_L {u} (hu : Reg u) (su : SymF u) : SymF (G.L u)
  short_L {u} (hu : Reg u) (qu : Short u) : Short (G.L u)
  pen {a} (ha : a ≠ 0) : (G.pen a).Live
  pen_vacuum {a} (ha : a ≠ 0) (X) :
    (G.pen a).Vacuum X ↔ G.Vacuum (dil a X)
  pen_gc (a) : (G.pen a).gc = penF a G.gc
  pen_mu {a} (ha : a ≠ 0) (X) : (G.pen a).mu X = G.mu (dil a X)
  L_pen {a u} (ha : a ≠ 0) (hu : Reg u) (su : SymF u) :
    (G.pen a).L (penF a u) = penDen a (G.L u)
  rev_gc (hg : G.Reversible) : revF G.gc = G.gc
  rev_mu (hg : G.Reversible) (X) : G.mu (rev X) = G.mu X
  L_rev (hg : G.Reversible) {u} (hu : Reg u) (su : SymF u) :
    G.L (revF u) = revF (G.L u)
  lie_rev (hg : G.Reversible) {u : VF} (hu : Reg u) :
    revF (EE.Spot.lieCov u G.gc) =
      EE.Spot.lieCov (fun X i => revWeight i • u (rev X) i) G.gc
  div_cur {u v} (hu : Reg u) (hv : Reg v) (su : SymF u) (sv : SymF v) (X) :
    ∑ i, Cal.D i (fun Y => G.cur u v Y i) X =
      EE.pair (u X) (G.L v X) - EE.pair (v X) (G.L u X)
  -- density
  density_vacuum (X) : G.groundDen X = 0 ↔ G.Vacuum X
  density_vacuum_real (X) : G.realDen X = 0 ↔ G.Vacuum X
  christ_cast (X i j k) :
    algebraMap K KC (EE.Spot.christ G.g X i j k) = EE.Spot.christ G.gc X i j k
  density_cast (X) : (G.realDen X).map (algebraMap K KC) = G.groundDen X
  L_cast {u : Metric} (hu : Reg u) (X) :
    (EE.Spot.linDensity G.lam (EE.Spot.vol G.g) G.g u X).map (algebraMap K KC) =
      G.L (fun Y => (u Y).map (algebraMap K KC)) X
  density_pen {a} (ha : a ≠ 0) :
    (G.pen a).groundDen = penDen a G.groundDen
  reg_density : Reg G.groundDen
  sym_density : SymF G.groundDen
  bar_density : bar G.groundDen = G.groundDen
  rev_density (hg : G.Reversible) : revF G.groundDen = G.groundDen
  still_density (hg : Still G.g) : Still G.groundDen
  reg_realDen : Reg G.realDen
  sym_realDen : SymF G.realDen
  rev_realDen (hg : G.Reversible) : revF G.realDen = G.realDen
  still_realDen (hg : Still G.g) : Still G.realDen

/-! ## Station covariance for expansions -/

/-- Site, reversal and conjugation on the Euler and Lagrangian series. -/
structure RecordLaw : Prop where
  site_scrap {p : Plane} {w} (hp : p.Valid w) (y) {σ : Type} [Finite σ] {g : Series σ MF}
      (head : g 0 = G.gc) (reg : ∀ I, Reg (g I)) (sym : ∀ I, SymF (g I)) (lam I) :
    (G.site p y).scrap lam ⟨fun i => p.siteF y (g i)⟩ I = p.siteDen y (G.scrap lam g I)
  site_paper {p : Plane} {w} (hp : p.Valid w) (y) {σ : Type} [Finite σ] {g : Series σ MF}
      (head : g 0 = G.gc) (reg : ∀ I, Reg (g I)) (sym : ∀ I, SymF (g I)) (lam I) :
    (G.site p y).paper lam ⟨fun i => p.siteF y (g i)⟩ I = p.centered y (G.paper lam g I)
  rev_scrap (hr : G.Reversible) {σ : Type} [Finite σ] {g : Series σ MF}
      (head : g 0 = G.gc) (reg : ∀ I, Reg (g I)) (sym : ∀ I, SymF (g I)) (lam I) :
    G.scrap lam ⟨fun i => revF (g i)⟩ I = revF (G.scrap lam g I)
  rev_paper (hr : G.Reversible) {σ : Type} [Finite σ] {g : Series σ MF}
      (head : g 0 = G.gc) (reg : ∀ I, Reg (g I)) (sym : ∀ I, SymF (g I)) (lam I) :
    G.paper lam ⟨fun i => revF (g i)⟩ I = fun X => G.paper lam g I (rev X)
  bar_scrap {σ : Type} [Finite σ] {g : Series σ MF} (reg : ∀ I, Reg (g I))
      (lam : Series σ KC) (I) :
    G.scrap ⟨fun i => conj (lam i)⟩ ⟨fun i => bar (g i)⟩ I = bar (G.scrap lam g I)
  bar_paper {σ : Type} [Finite σ] {g : Series σ MF} (reg : ∀ I, Reg (g I))
      (lam : Series σ KC) (I) :
    G.paper ⟨fun i => conj (lam i)⟩ ⟨fun i => bar (g i)⟩ I =
      fun X => conj (G.paper lam g I X)

end Rest

/-! ## API -/

class ProfileTheory : Prop where
  live [Zoom] {G : Rest} :
    G.Live → G.LiveLaw ∧ G.CostLaw
  rest [Zoom] {G : Rest} :
    G.Valid → G.FieldLaws ∧ G.RecordLaw
  coat [Zoom] {G : Rest} {r w} :
    G.Coat r w → G.CoatLaw r w ∧ G.ClothLaw r w
  plane [Zoom] {p : Plane} {w} :
    p.Valid w → TapeLaw p w ∧ SiteLaw p ∧ HardLaw p w
  stage [Zoom] [Request] [Design] [Forecast] {s : Stage} :
    s.Valid → StageLaw s
  /-- Moving-background version of the slot liftability rule. -/
  liftsOn_answer [Zoom] {A R : Type} [Reps A R] {s : Set A}
    {G : A → Rest}
    {l : A → Label} {Y f : A → MF} {a : A → KC}
    {S : A → MF → Prop} {r w c : ℝ}
    {wG : ℝ} (valid : ∀ t ∈ s, (G t).Valid)
    (uniform : ∀ t ∈ s, UniformZ wG (G t).g)
    (gl : LiftsOn (Function.uncurry fun t => (G t).g) (s ×ˢ Set.univ))
    (lam : LiftsOn (fun t => (G t).lam) s)
    (box : ∀ t ∈ s, Rest.Boxed r w (S t))
    (pass : ∀ t ∈ s, (G t).Pass (l t) (Y t) (S t) c)
    (ll : LiftsOn l s)
    (yl : LiftsOn (Function.uncurry Y) (s ×ˢ Set.univ))
    (fl : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (al : LiftsOn a s)
    (hf : ∀ t ∈ s, S t (f t)) (sf : ∀ t ∈ s, SymF (f t))
    (ha : ∀ t ∈ s, Y t = 0 → a t = 0) :
    LiftsOn (Function.uncurry fun t => ((G t).answer (Y t) (f t) (a t)).1) (s ×ˢ Set.univ) ∧
      LiftsOn (fun t => ((G t).answer (Y t) (f t) (a t)).2) s

namespace Rest
export ProfileTheory (liftsOn_answer)
end Rest

variable [ProfileTheory] [Zoom]

section
variable {G : Rest}

theorem Rest.Live.fieldLive (h : G.Live) : G.LiveLaw :=
  (ProfileTheory.live h).1

theorem Rest.Live.fieldCost (h : G.Live) : G.CostLaw :=
  (ProfileTheory.live h).2

end

section
variable {G : Rest}

theorem Rest.Valid.field (h : G.Valid) : G.FieldLaws :=
  (ProfileTheory.rest h).1

theorem Rest.Valid.fieldRecord (h : G.Valid) : G.RecordLaw :=
  (ProfileTheory.rest h).2

end

section
variable {G : Rest} {r w}

theorem Rest.Coat.field (h : G.Coat r w) : G.CoatLaw r w :=
  (ProfileTheory.coat h).1

theorem Rest.Coat.fieldCloth (h : G.Coat r w) : G.ClothLaw r w :=
  (ProfileTheory.coat h).2

end

section
variable {p : Plane} {w}

theorem Plane.Valid.fieldTape (h : p.Valid w) : TapeLaw p w :=
  (ProfileTheory.plane h).1

theorem Plane.Valid.fieldSite (h : p.Valid w) : SiteLaw p :=
  (ProfileTheory.plane h).2.1

theorem Plane.Valid.fieldHard (h : p.Valid w) : HardLaw p w :=
  (ProfileTheory.plane h).2.2

end

section
variable [Request] [Design] [Forecast] {s : Stage}

theorem Stage.Valid.fieldStage (h : s.Valid) : StageLaw s :=
  ProfileTheory.stage h

end

theorem Rest.Valid.fieldLive {G : Rest} (h : G.Valid) : G.LiveLaw :=
  h.live.fieldLive

theorem Rest.Valid.fieldCost {G : Rest} (h : G.Valid) : G.CostLaw :=
  h.live.fieldCost

theorem Stage.Valid.fieldHard [Request] [Design] [Forecast] {s : Stage} (h : s.Valid) :
    HardLaw s.toPlane s.bandN :=
  h.fieldStage.hardLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
