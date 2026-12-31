module

public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotentialStation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Tube
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FieldAndPacketColumns
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Surface
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField.Trig
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Eval


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.EmissionCurve

open Analysis.AsymptoticField Set FiberEquations
open LayerPotential (Coord)
open scoped Matrix FastPack Topology

variable [Scale]

namespace Shoal

/-- Admissible spatial tile: any full line of cap between base and one. -/
class Admits (ξ : Tile 𝓡) : Prop where
  full : ξ.dom = univ
  cap : ∃ X, base ≤ X ∧ X ≤ 1 ∧ ξ.cap = rad X

theorem Admits.mem (ξ : Tile 𝓡) [Admits ξ] (x : 𝓡) : x ∈ ξ.dom := by
  rw [Admits.full]
  exact trivial

instance : Admits zTile where
  full := zTile_dom
  cap := by
    refine ⟨‖K‖⁻¹, ?_, ?_, rfl⟩
    · rw [norm_cpowN, ← Real.exp_neg, Real.exp_le_exp]
      norm_num [Ex.K]
    · rw [norm_cpowN, ← Real.exp_neg, Real.exp_le_one_iff]
      norm_num [Ex.K]

instance : Admits Tile.angular where
  full := rfl
  cap := ⟨1, Real.exp_le_one_iff.mpr (by norm_num), le_rfl, rfl⟩

abbrev sheet (τ ξ α : Tile 𝓡) := (τ.prod ξ).prod α

lemma Admits.fits [EmissionCurve] [Params] [Props] (τ ξ : Tile 𝓡) [Admits ξ] :
    Fits (τ.prod ξ) := by
  obtain ⟨X, -, h, e⟩ := Admits.cap (ξ := ξ)
  exact ⟨fun hv => le_trans (e.subset hv.2) (h.trans one_le_span)⟩

def part (u : 𝓒 →L[𝓡] 𝓡) (v : Water 𝓒) : Water 𝓡 :=
  (u v.1, fun k => u (v.2 k))

def parts : Set (𝓒 →L[𝓡] 𝓡) := {cre, cim}

lemma cre_mem : cre ∈ parts := Or.inl rfl
lemma cim_mem : cim ∈ parts := Or.inr rfl

lemma parts_ext {z w} (h : ∀ u ∈ parts, u z = u w) : z = w :=
  cext (h _ cre_mem) (h _ cim_mem)

lemma parts_water {a b : Water 𝓒} (h : ∀ u ∈ parts, part u a = part u b) : a = b :=
  Prod.ext (parts_ext fun u hu => congrArg Prod.fst (h u hu))
    (funext fun k => parts_ext fun u hu => congrArg (·.2 k) (h u hu))

lemma parts_air {a b : Air 𝓒} (h : ∀ u ∈ parts, a.via u = b.via u) : a = b :=
  Prod.ext (parts_ext fun u hu => congrArg Prod.fst (h u hu))
    (Prod.ext (parts_ext fun u hu => congrArg (·.2.1) (h u hu))
      (Prod.ext (parts_ext fun u hu => congrArg (·.2.2.1) (h u hu))
        (parts_ext fun u hu => congrArg (·.2.2.2) (h u hu))))

/-- Two-patch periodization. -/
def fold (p : 𝓡) (f : 𝓡 → 𝓒) (x : 𝓡) :=
  cshade p x • f (csaw p x) +
    (1 - cshade p x) • f (csaw p (x - p / 2) + p / 2)

variable [EmissionCurve]

/-- Periodize in both variables. -/
def stamp (f : Coord → 𝓒) (z : Coord) : 𝓒 :=
  fold per (fun x => fold (2 * cpi) (fun a => f (x, a)) z.2) z.1

/-- Periodize, take a real-linear component (usually real or imaginary part). -/
def view (u : 𝓒 →L[𝓡] 𝓡) (f : (𝓡 × 𝓡) × 𝓡 → 𝓒) (t : 𝓡) (z : Coord) :=
  u (stamp (fun w => f ((t, w.1), w.2)) z)

variable (τ ξ α : Tile 𝓡)

def SeaSpec (t : 𝓡) (p : AsymptoticVector3)
    (L : Pair (TrigonometricField (sheet τ ξ α)) →L[𝓒] Water 𝓒) : Prop :=
  ∀ f u, u ∈ parts → t ∈ τ.dom → p ∈ domain →
    part u (L f) = off (view u f.1 t) (view u f.2 t) p

def SolverSpec (s : Side)
    (L : Pair (TrigonometricField (sheet τ ξ α)) →L[𝓒] Air
      (TrigonometricField (sheet τ ξ α).sky)) : Prop :=
  ∀ f u, u ∈ parts → ∀ t ∈ τ.dom, ∀ x a h, ‖h‖ < Column.reach →
    let w := bank s (view u f.1 t) (view u f.2 t) (Gap.coord (x, a) h)
    (L f).via (fun g => u (g (((t, x), a), h))) = Air.cyl a w.1 w.2

end Shoal

open Shoal

variable [EmissionCurve] {τ ξ α : Tile 𝓡}

/-- Exterior potential and velocity. Valid at t in domain, p off surface. -/
def sea (t : 𝓡) (p : AsymptoticVector3) : Pair (TrigonometricField (sheet τ ξ α)) →L[𝓒] Water 𝓒 :=
  Classical.epsilon (SeaSpec τ ξ α t p)

/-- Branches of jump solution on full collar. Input (potential jump, flux jump)
should be periodic; otherwise we implicitly periodize. -/
def solve (s : Side) : Pair (TrigonometricField (sheet τ ξ α)) →L[𝓒] Air
    (TrigonometricField (sheet τ ξ α).sky) :=
  Classical.epsilon (SolverSpec τ ξ α s)

namespace Shoal

/-- Exterior data (Cartesian target coordinates). -/
def water (u : 𝓒 →L[𝓡] 𝓡) (f : Pair (TrigonometricField (sheet τ ξ α)))
    (q : 𝓡 × AsymptoticVector3) : Water 𝓡 :=
  part u (sea q.1 q.2 f)

/-- Branch data (collar coordinates). -/
def shore (u : 𝓒 →L[𝓡] 𝓡) (s : Side) (f : Pair (TrigonometricField (sheet τ ξ α)))
    (q : 𝓡 × AsymptoticVector3) : Water 𝓡 :=
  let y := q.2
  let a := (solve s f).via fun g => u (g (((q.1, y 0), y 1), y 2))
  (a.φ, Trip.cart (y 1) a.v)

/-- Vacuum with dummy parameter. -/
def pool (u : 𝓒 →L[𝓡] 𝓡) (f : Pair (TrigonometricField (sheet τ ξ α))) : Gap.Vacuum :=
  (fun q => water u f (q.1.1, q.2), fun s q => shore u s f (q.1.1, q.2))

section
variable {b : Tile ((𝓡 × 𝓡) × 𝓡)}

def Rounds (g : TrigonometricField b) : Prop :=
  g.ZPeriodic per ∧ g.Periodic (0, 2 * cpi)

def RoundsSky (g : TrigonometricField b.sky) : Prop :=
  g.ZPeriodic per ∧ g.Periodic ((0, 2 * cpi), 0)

/-- Data for the potential estimate with widths U (time directions),
X (x width), A (angular width), size M. Flux jump decomposition witness l,F,g.
The x-divergence part may cost more by a radius factor. -/
structure Budget [Params] (f : Pair (TrigonometricField b)) (l F g : TrigonometricField b)
    (t : 𝓡) (U : Set 𝓡) (X A M : ℝ) : Prop where
  widths : Range U X A
  jump : Rounds f.1
  part0 : Rounds l
  partX : Rounds F
  partA : Rounds g
  eqn : f.2 = l + TrigonometricField.pd ex F + TrigonometricField.pd ea g
  jet_jump (x a) : JetBound (box U X A) f.1 ((t, x), a) M
  jet0 (x a) : JetBound (box U X A) l ((t, x), a) M
  jetX (x a) : JetBound (box U X A) F ((t, x), a) (‖r x‖ * M)
  jetA (x a) : JetBound (box U X A) g ((t, x), a) M

/-- No source in an axial band (valuation radius `Y`). -/
def Absent (t x : 𝓡) (Y : ℝ) (g : TrigonometricField b) : Prop :=
  ∀ x', ‖x' - x‖ < Y → ∀ a, ∀ᶠ y in 𝓝 ((t, x'), a), g y = 0

structure SkyBound (a : Air (TrigonometricField b.sky))
    (q : ((𝓡 × 𝓡) × 𝓡) × 𝓡) (U : Set 𝓡) (X A M V : ℝ) :
    Prop where
  φ : JetBound (box U X A ×ˢ rad base) a.φ q M
  v : a.v.All fun g : TrigonometricField b.sky => JetBound (box U X A ×ˢ rad base) g q V

end

/-- Exterior estimates for potential and velocity, including decay. -/
structure SeaBound [Params] (f : Pair (TrigonometricField (sheet τ ξ α)))
    (q : 𝓡 × AsymptoticVector3) (Y : ℝ) (U : Set 𝓡) (X A M : ℝ) : Prop where
  φ : JetBound (U ×ˢ rad Y) (fun y => (sea y.1 y.2 f).1) q M
  v : JetBound (U ×ˢ rad Y) (fun y => (sea y.1 y.2 f).2) q (M / min X A)
  decay : JetBound (U ×ˢ rad Y) (fun y => (sea y.1 y.2 f).1) q (M * span / Y)
  decay_v : JetBound (U ×ˢ rad Y) (fun y => (sea y.1 y.2 f).2) q (M * span / Y ^ 2)

def derivative (f : Pair (TrigonometricField (sheet τ ξ α))) :
    Pair (TrigonometricField (sheet τ ξ α)) :=
  (TrigonometricField.pd et f.1, TrigonometricField.pd et f.2)

end Shoal

end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
