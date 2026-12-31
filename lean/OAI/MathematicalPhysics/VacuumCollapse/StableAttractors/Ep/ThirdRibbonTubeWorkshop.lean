module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCasing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Input
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Geometry

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily

-- internal

/-!
# Tube builder estimates

The main geometric contract.
Compare `CalibrationAPI` (finer
ruling comparisons; also retarded determination).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon

variable [Epoch]

/-- On axis, read the label covector; on constructed tubes, minus the ruling momentum. -/
def conormal (b : Tube) (z : ℝ × ℝ) :=
  jac b.back (b.emb (ixt z.1 0 z.2)) 0

namespace Reed
variable {n : ℕ}

/-- Properties of a tube built to spec:

* geometry as required for the solver;
* chart estimates (`Drawn`);
* pocket, footprint, rough location bound for assembly;
* extra frame / metric estimates. -/
structure Product (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : Prop where
  test : (D.test A).Valid
  geometry : (D.test A).Geometry D.p (D.draw A σ)
  drawn : D.Drawn A σ (D.draw A σ)
  pocket : Ev (Album.PocketAt A.c (D.draw A σ) D.p)
  footprint {x : ℋ (X 4)} : On A x →
    Footprint A (D.L D.p) (x 3) ((D.draw A σ D.p).emb x + A.c.offset)
  short {x : ℋ (X 4)} : On A x → Ev (‖(D.draw A σ D.p).emb x‖ < K.val)
  bounds {x : ℋ (X 4)} (hx : (D.test A).In x) :
    let b : ℋ Tube := D.draw A σ D.p
    ordinary.Dom (b.frm x) 1 ∧ ordinary.Dom (b.frm x).inv 1 ∧
    ordinary.Dom (b.dj A.c.s x) 1 ∧ ordinary.Dom (b.djFrame A.c.s x) 1
  compact {u t : ℋ ℝ} (hx : On A (ixt u 0 t)) (ht : ordinary.Dom t 1) :
    ordinary.Sym 1 (conormal (D.draw A σ D.p)) (u, t) 1 1
  warm {u t : ℋ ℝ} (hx : On A (ixt u 0 t)) (hw : ¬ Frost A t) :
    K.g.Sym 1 (conormal (D.draw A σ D.p)) (u, t) 1 1
  ready : ScaleGeom.Ready (D.test A) D.p (D.draw A σ)
  more : ScaleGeom.Bounds (D.test A) (D.draw A σ D.p)
  approx : (D.test A).Fades D.p (fun q x =>
    let b := D.draw A σ q
    let W := (jac ((D.L q).center A.c.center).chart (X.cons (x 3) Cyl.focus)).tp
    b.frm x - ScaleGeom.axFrame (ScaleGeom.gOf b x) (W 0) (W 2) (W 3))

/-- Specialize to interior construction; add clearance properties. -/
structure InnerProduct (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : Prop
    extends D.Product A σ where
  placed {x : ℋ (X 4)} (hx : On A x) :
    let L : ℋ Loom := D.L D.p
    let z : ℋ (X 4) := (D.draw A σ D.p).emb x + A.c.offset
    D.Pose (z 0) ∧ FitsCase A (x 3) z (L.back z) ∧
      (Frost A (x 3) → Ices A (D.fwd A (D.draw A σ) D.p x + A.c.offset) (L.back z)) ∧
      Fleck (z 0) (x 3 + A.c.center)

end Reed

/-- The builder can be applied through every eligible plot. -/
structure Workshop : Prop extends Catalogued where
  span {h R : ℋ ℝ} :
    Ev (h ∈ Set.Icc 0.8 0.98) → Ev (RI ≤ R ∧ R ≤ RX) →
    GoodSpan K (ribbonSpan h) R
  test {n} {D : Reed n} {l : ℋ Kit.Lens} :
    Ev l.Ok → D.Valid →
    (D.test (rail l)).Valid ∧ (D.test (xRail l)).Valid
  inner {n} {D : Reed n} {l : ℋ Kit.Lens} {σ : ℋ (X n → Seed)} :
    Ev l.Ok → D.Inner (rail l) → D.Loaded (rail l) σ →
    D.InnerProduct (rail l) σ
  outer {n} {D : Reed n} {l : ℋ Kit.Lens} {σ : ℋ (X n → Seed)} :
    Ev l.Ok → D.Outer (xRail l) → D.Loaded (xRail l) σ →
    D.Product (xRail l) σ

/-! ## Seed reuse -/

/-- With seed frozen we have the plotted hypotheses for free. -/
theorem Reed.loaded_const {n : ℕ} {A : ℋ Rail} {σ : ℋ Seed} {D : Reed n}
    (h : SeedOK A D.R σ) : D.Loaded A (fun _ => σ) := /-impl-/
  { base := h
    freeze _ := .const _
    plotted _ u hu := (h.high u hu).comp (f := Prod.snd) (x := (D.p, u)) .snd_proj }

/-- Also works in extension with larger slow cap. -/
theorem seed_bump {l : ℋ Kit.Lens} {σ : ℋ Seed} {r r' : ℋ ℝ}
    (h : SeedOK (rail l) r σ) (hr : K.g.Dom r r') :
    SeedOK (rail l) r' σ ∧ SeedOK (xRail l) r' σ := /-impl-/ by
  constructor <;> exact ⟨h.compact, h.key, fun u hu =>
    (h.high u hu).cost fun _ => hr, h.low⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
