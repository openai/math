module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.CRRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Forms

/-!
# Weighted spaces and equations for the stationary inverse problems

There are two examples (`S` screen and `B` bolt) and two tensor ranks (`v` covector
and `m` covariant two-tensor). Equations are for smooth fields up to boundaries,
or sometimes through a finite regularity. Hölder norms have a weight at spatial
infinity and in the bolt problem also a weight near a prospective source circle.
An outer boundary for truncated problems can be moved to infinity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Filter Ax Chart Reduced

/-! ## Parameters and charts -/

abbrev Goodα (α : ℝ) := α ∈ Set.Ioc 0 0.01
abbrev GoodP (p : ℝ) := p ∈ Set.Icc 0.7 0.8
abbrev GoodH (h : ℝ) := h ∈ Set.Ioc 0 1
abbrev GoodR (R : ℝ) := R = 0 ∨ 10 ≤ R

def screenDom (R : ℝ) : Set (V 4) :=
  {x | 3 ≤ srad x ∧ (R = 0 ∨ srad x ≤ R)}

def boltDom (R : ℝ) : Set (V 4) :=
  {x | 2 < srad x ∧ (R = 0 ∨ srad x ≤ R)}

def boltTrim (R : ℝ) : Set (V 4) :=
  {x | 2.1 ≤ srad x ∧ (R = 0 ∨ srad x ≤ R)}

def wickTrim : Set (V 4) :=
  {x | rho x ≤ 0.15}

def inversion : M₄ :=
  Matrix.diagonal (vec4 1 (-1) (-1) (-1))

/-- Screen fields. Symmetry (in the tensor case) and differentiability are
imposed as germ conditions, even on boundaries. Invariance is required only
on the domain. -/
structure SRegular (k : Rank) (n : ℕ∞ω) (R : ℝ) (f : V 4 → k.R) : Prop where
  symm : ∀ x ∈ screenDom R, ∀ᶠ y in 𝓝 x, k.Symm (f y)
  near_cd : ∀ x ∈ screenDom R, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y
  time : ∀ x ∈ screenDom R, StationaryAt f x
  parity : ∀ x ∈ screenDom R, k.pull inversion (f (inversion *ᵥ x)) = f x

/-- Fields on bolt domains. Invariance on exterior piece, Wick component
determined by continuity and linkage. -/
structure BRegular (k : Rank) (n : ℕ∞ω) (R : ℝ) (f : Pair k) : Prop where
  symm : ∀ x ∈ boltDom R, ∀ᶠ y in 𝓝 x, k.Symm (f.1 y)
  near_cd : ∀ x ∈ boltDom R, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f.1 y
  both : ∀ x ∈ boltDom R, k.Both f.1 x
  wick_symm : ∀ x ∈ wickDom, k.Symm (f.2 x)
  wick_cd : ∀ x ∈ wickDom, ContDiffAt ℝ n f.2 x
  linked : Linked f

abbrev SOK (k : Rank) := SRegular k ∞
abbrev SWeak (k : Rank) := SRegular k 2

abbrev BOK (k : Rank) := BRegular k ∞
abbrev BWeak (k : Rank) := BRegular k 2

/-! ## Equations -/

variable {𝕜 : Type} [RCLike 𝕜]

/-- The linearized form, both problems. -/
def LForm (k : Rank) (g : MS (Fin 4) 𝕜) : JetTwo (k.Ten 𝕜) → k.Ten 𝕜 :=
  Rank.rec (motive := fun k => JetTwo (k.Ten 𝕜) → k.Ten 𝕜)
    (vecForm g) (waveForm g) k

lemma linear_LForm (k : Rank) (g : MS (Fin 4) 𝕜) :
    IsLinearMap 𝕜 (LForm k g) := by
  cases k with
  | m => exact linear_waveForm _
  | v => exact linear_vecForm _

/-- Coefficient form, real-linear. -/
def LC (k : Rank) (g : MS (Fin 4) 𝕜) : JetTwo (k.Ten 𝕜) →L[ℝ] k.Ten 𝕜 :=
  ((linear_LForm k g).mk' _).toContinuousLinearMap.restrictScalars ℝ

def L (k : Rank) : Binary k k 𝕜 :=
  fun g u x => LForm k (jetTwo g x) (jetTwo u x)

def schwarzOp (k : Rank) (u : V 4 → k.R) :=
  L k (Kerr.bl 0) u

def boltOp (k : Rank) (u : Pair k) : Pair k :=
  (schwarzOp k u.1, L k (model 0).2 u.2)

def SEq (k : Rank) (R : ℝ) (u f : V 4 → k.R) :=
  Set.EqOn (schwarzOp k u) f (screenDom R)

def BEq (k : Rank) (R : ℝ) (u f : Pair k) :=
  Set.EqOn (boltOp k u).1 f.1 (boltDom R) ∧ Set.EqOn (boltOp k u).2 f.2 wickDom

def Outer {E : Type*} [Zero E] (R : ℝ) (u : V 4 → E) :=
  R ≠ 0 → ∀ x, srad x = R → u x = 0

/-! ## Bounds -/

/-- Data for measurement in a single chart. -/
structure Zone where
  set : Set (V 4)
  p : ℝ
  r : V 4 → ℝ
  l : V 4 → ℝ

def screenZ (p R : ℝ) : Zone :=
  ⟨screenDom R, p, srad, srad⟩

def boltLen (h : ℝ) (x : V 4) :=
  min (srad x) (4 * radius h x)

def boltZ (h R : ℝ) : Zone :=
  ⟨boltTrim R, 0.8, srad, boltLen h⟩

def wickZ : Zone :=
  ⟨wickTrim, 0.8, fun _ => 1, fun _ => 1⟩

namespace Zone

variable (Z : Zone)

/-- Discount on the highest derivative (also on the right hand side). -/
def σ (x : V 4) := √(Z.l x / Z.r x)

def w (x : V 4) := Z.r x ^ Z.p

def top (x : V 4) := Z.w x * Z.r x ^ 2 * Z.σ x

variable {E : Type*} [NormedAddCommGroup E]

/-- `P x` is the quantity being measured on a neighborhood of `x`. -/
structure Bound (α C : ℝ) (P : V 4 → V 4 → E) : Prop where
  bound : ∀ x ∈ Z.set, ‖P x x‖ ≤ C
  holder : ∀ x ∈ Z.set, ∀ y ∈ Z.set, dist y x ≤ Z.l x / 64 →
    ‖P x y - P x x‖ ≤ C * (dist y x / Z.l x) ^ α

variable [NormedSpace ℝ E]

def scaled (x : V 4) (s : JetTwo E) : JetTwo E :=
  (Z.w x • s.1, (Z.w x * Z.r x) • s.2.1, Z.top x • s.2.2)

def xQty (u : V 4 → E) (x y : V 4) := Z.scaled x (jetTwo u y)

def yQty (u : V 4 → E) (x y : V 4) := Z.top x • u y

def BdX (α C : ℝ) (u : V 4 → E) := Z.Bound α C (Z.xQty u)

def BdY (α C : ℝ) (u : V 4 → E) := Z.Bound α C (Z.yQty u)

end Zone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev SBdX (α p R C : ℝ) (u : V 4 → E) := (screenZ p R).BdX α C u

abbrev SBdY (α p R C : ℝ) (u : V 4 → E) := (screenZ p R).BdY α C u

structure BBdX {k : Rank} (α h R C : ℝ) (u : Pair k) : Prop where
  fst : (boltZ h R).BdX α C u.1
  snd : wickZ.BdX α C u.2

structure BBdY {k : Rank} (α h R C : ℝ) (u : Pair k) : Prop where
  fst : (boltZ h R).BdY α C u.1
  snd : wickZ.BdY α C u.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine
