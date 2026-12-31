module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs

/-!
# Physical interior facts

In addition to the comparison information in `Merger.ITracks`, these are the claims
about the exact solution in chamber I. As there, we include a small fixed margin
to the past, useful when making gluings.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter PDE PDE.Ein
open scoped ContDiff Matrix.Norms.Elementwise

/-- Vacuum solution with the given data. -/
class IFacts [Run] [IField] : Prop where
  smooth : ∀ᶠ n in atTop, ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
    ContDiffAt ℝ ∞ (IField.phys n) p ∧ Sliced (IField.phys n p)
  vac : ∀ᶠ n in atTop, ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
    Coord.ricci (IField.phys n) p = Run.lambda n • IField.phys n p
  data : ∀ᶠ n in atTop, ∀ x, rad x < 0.1302 →
    let g := IField.phys n
    let G := slice g 0
    let H := slice (pd 0 g) 0
    (dataH G x, dataK G H x) = Run.d n x

/-- Base gauge condition near the rim. -/
class IGauge [IField] [BiGauge] : Prop where
  gauge : ∀ᶠ n in atTop, ∀ p : V 4, -IField.margin < p 0 → rad (sp p) < 0.1302 →
    0.124 < rad (sp p) → C BiGauge.i (IField.phys n) p = 0

/-- Pre-launch choice of past margin (positive and fixed). -/
class IZone where
  a : ℝ
  pos : 0 < a

class IRule [IZone] [IField] : Prop where
  eq : IField.margin = IZone.a

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
