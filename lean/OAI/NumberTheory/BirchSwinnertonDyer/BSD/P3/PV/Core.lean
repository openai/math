module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Nuclear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic

/-! # Curvature, normalization and values: setup -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace Filter
open Vol ArcCat Germ

variable {S : Probe} [S.Saturated] {U : Opens ℂ}

open MeasureTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Paired Potential
open scoped ENNReal Topology


lemma on_top (D : Disk) : D.set ⊆ (⊤ : Opens ℂ) := Set.subset_univ _

abbrev atPt (z : ℂ) : ArcCat ⊤ S ⥤ Ban ℂ S := eval z (U := ⊤) (Set.mem_univ _)

abbrev plane (S : Probe) [S.Saturated] := Pair (ArcCat ⊤ S) ℤ

variable (F : plane S)

abbrev diff (t : Tag) (j : ℤ) := (F.blocks - Blocks.basic F.R).get t j

def u (j : ℤ) (z : ℂ) := Det.D ((atPt z).map (F.blocks.p j))

def Φ (z : ℂ) : ℝ := ∑' j, (-1)^(j+1) * (u F j z).toReal

def μ : Mass where
  pos := Measure.sum fun j : {j : ℤ // Odd j} ↦ riesz (u F j)
  neg := Measure.sum fun j : {j : ℤ // Even j} ↦ riesz (u F j)

def absSum (z : ℂ) : ℝ≥0∞ := ∑' j, (u F j z).abs

def totalCost (z : ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑' j, ocost ((atPt z).map (diff F .p j)) (-t)

/-- Recurrence and compatibility of differential. -/
structure Recurrent : Prop where
  column : ∀ t j, Column (diff F t j)
  bound (t : Tag) (D : Disk) (hD : 0 < D.r) :
    ∃ p : Growth, ∀ r : ℝ, 0 ≤ r →
      ∑' j, ∑' k : ℕ,
        (k+1:ℝ≥0∞) * ocost ((expands D (on_top D)).map (diff F t j) k)
          (-r - 2 * Real.log (k+1)) ≤ ENNReal.ofReal (p r)

structure Hyp : Prop extends Recurrent F where
  growth : ∃ p : Growth, ∀ z t, 0 ≤ t → totalCost F z t ≤ ENNReal.ofReal (p (‖z‖+t))
  decay : ∃ c : ℝ, 1 < c ∧ ∃ p : Growth, ∀ z : ℂ, |z.im| ≤ c * z.re →
    ∀ t, 0 ≤ t → totalCost F z t ≤ ENNReal.ofReal (p t / (1+‖z‖)^2)

/-- Invariant needed for disk-length formulas. -/
structure Admissible : Prop where
  nuclear : ∀ j, NColumn (diff F .p j)
  subharmonic : ∀ j, Subharmonic (u F j)
  proper : ∀ j, ∃ z, u F j z ≠ ⊥
  finite : ∀ K, IsCompact K → ∑' j, riesz (u F j) K < ∞

/-- Plane regularity (no growth bounds). -/
structure Regularity : Prop extends Admissible F where
  polar : ∃ g : ℂ → EReal, Subharmonic g ∧ (∃ z, g z ≠ ⊥) ∧
    ∀ z, g z ≠ ⊥ → absSum F z < ∞ ∧
      HasSum (fun j => (-1)^(j+1) * (u F j z).toReal) (Φ F z)
  curvature : HasCurvature (Φ F) (μ F)

/-- Output, before evaluating on disks. The area bounds use unnormalized volume. -/
structure Bounds : Prop extends Regularity F where
  growth : ∃ p : Growth, ∀ r, 0 ≤ r →
    ∫⁻ z in Metric.closedBall (0:ℂ) r, absSum F z ≤ ENNReal.ofReal (p r)
  decay : ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
    ∫⁻ z in Metric.closedBall (r:ℂ) (r/2), absSum F z ≤ ENNReal.ofReal C

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
