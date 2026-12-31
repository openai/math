module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchLuma
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# The raw restoration problem

This is the raw, i.e. uncompleted Einstein system on a private disk,
with *arbitrary* forcing of good price, width and sharp class.
Restore the metric to an approximate solution, allowing defects.
For an exact solution one needs restrictions on the forcing; when
using this for the calibration of the first private year we get
these (to sufficient accuracy) via Ward identities. We package
the treatment of defects (constraints, phase residual) as a
sufficient criterion: good prices on divergence and on the phase
moments let us improve any assumed accuracy price. See ADS
`tprivate`, private Ward recovery.

The system is posed in the physical Atlas chart, with all tensors
(and densities) in that chart; in particular no D-unit scaling.
We present inputs and outputs with fiber dependence suppressed.
In their arguments we use meridian ring coords Z, then phases ψ
in cycles *after* fiber translation, *before* angular modulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block]

abbrev Sheet (A : Type) := KV 2 → KV 2 → A
abbrev Tensor := Sheet (KMat 4 4)

structure Space where
  center : KV 2
  wind : KV 2
  slope : KMat 2 2
  region : Set (KV 2)

variable {A : Type} (c : Space)

/-- Regularity. Width is given in compact units.
Lifts are joint in Z and ψ. -/
structure Page (w : ℝ) [AddCommGroup A] [Module K A] [Arcs A] {R : Type} [Reps A R]
    (f : Sheet A) : Prop where
  lifts : LiftsOn (Function.uncurry f) (c.region ×ˢ Set.univ)
  width {Z} : Z ∈ c.region → ∀ ψ, Hol (fun z => f z ψ) (disc (w - rVal) Z)
  reg : Luma.Reg c.wind c.region f

namespace Space

def Cost [Prices A] (p : ℝ) (f : Sheet A) : Prop :=
  ∀ ⦃Z⦄, Z ∈ c.region → ∀ ψ, Price p (f Z ψ)

def Sym (f : Tensor) : Prop :=
  ∀ ⦃Z⦄, Z ∈ c.region → ∀ ψ, (f Z ψ).IsSymm

def atlas (Z u : KV 2) : KV 4 :=
  stack2 u (c.center + rZ • Z)

/-- Unsuppressed field (with spectator phase offsets φ). -/
def view (f : Sheet A) (φ : KV 2) (p : KV 4) : A :=
  f (rZ⁻¹ • (bot2 p - c.center)) (φ + c.slope *ᵥ top2 p)

def density (g : Tensor) : Tensor :=
  fun Z ψ => EE.Spot.density 0 (EE.Spot.vol (c.view g ψ)) (c.view g ψ) (c.atlas Z 0)

def divDen (g h : Tensor) : Sheet (KV 4) :=
  fun Z ψ => EE.Spot.divDen (c.view g ψ) (c.view h ψ) (c.atlas Z 0)

end Space

def moment (g h : Tensor) (i : Hand) : K :=
  ∫ᶻ Z in (fun _ => -2)..(fun _ => 2),
    ∫ᶻ ψ, EE.pair (h Z ψ) (difZ (g Z) ψ (Pi.single i 1)) ∂unitZ

structure Allowed (w : ℝ) (f : Tensor) : Prop where
  page : Page c w f
  sym : c.Sym f
  cost : c.Cost (s 520) f

/-- Ward criterion: here `h` denotes the *residual*. -/
def Recover (g h : Tensor) : Prop :=
  ∀ (q : ℝ), 0 ≤ q → c.Cost q h →
    c.Cost (q + s 510) (c.divDen g h) →
    (∀ i, Price (q + s 510) (moment g h i)) →
    ∃ q' > q, c.Cost q' h

structure Works (w : ℝ) (active : Tensor) (restore : Tensor → Tensor) : Prop where
  page {f} : Allowed c w f → Page c w (restore f)
  sym {f} : Allowed c w f → c.Sym (restore f)
  near {f p} : Allowed c w f → c.Cost p f → c.Cost (p - s 510) (restore f - active)
  lip {f g p} : Allowed c w f → Allowed c w g → c.Cost p (f - g) →
    c.Cost (p - s 510) (restore f - restore g)
  recover {f} : Allowed c w f → Recover c (restore f) (c.density (restore f) - f)

def Restorable (w : ℝ) (active : Tensor) : Prop :=
  ∃ restore, Works c w active restore

structure Ready (w : ℝ) (active : Tensor) : Prop where
  page : Page c w active
  sym : c.Sym active
  cost : c.Cost 0 active
  det {Z} : Z ∈ c.region → ∀ ψ, Low 0 (active Z ψ).det
  vacuum {Z} : Z ∈ c.region → ∀ ψ, c.density active Z ψ = 0
  restorable : Restorable c w active

/-! ### Unsuppressed fields -/

namespace Space

def ring (p : KV 4) : KV 2 := rZ⁻¹ • (bot2 p - c.center)
def shift (φ : KV 2) (p : KV 4) := φ + c.slope *ᵥ top2 p

@[simp] theorem ring_atlas (Z u : KV 2) : c.ring (c.atlas Z u) = Z := by
  unfold ring atlas
  rw [bot2_stack2, add_sub_cancel_left, inv_smul_smul₀ (mon_pos rVal).ne']

theorem view_eq (f : Sheet A) (φ p) :
    c.view f φ p = f (c.ring p) (c.shift φ p) := rfl

theorem view_atlas (f : Sheet A) (φ Z u) :
    c.view f φ (c.atlas Z u) = f Z (φ + c.slope *ᵥ u) := by
  rw [view_eq, ring_atlas, shift, atlas, top2_stack2]

private theorem translate (f : Sheet A) (φ : KV 2) (p v : KV 4) :
    c.view f (c.shift φ p) (c.atlas (c.ring p) 0 + v) = c.view f φ (p + v) := by
  have bt (q) : bot2 (q + v) = bot2 q + bot2 v := ext2 rfl rfl
  have tp (q) : top2 (q + v) = top2 q + top2 v := ext2 rfl rfl
  unfold view ring atlas shift
  rw [bt, bot2_stack2, smul_inv_smul₀ (mon_pos rVal).ne', add_sub_cancel, bt]
  rw [tp, top2_stack2, zero_add, tp, Matrix.mulVec_add, add_assoc]

section

open EE.Spot

variable {x y : KV 4} {f g : KV 4 → KMat 4 4}

private theorem translate_dm (h : ∀ v, f (x + v) = g (y + v)) :
    dm f x = dm g y := by
  have b : f x = g y := by simpa only [add_zero] using h 0
  ext i j k
  rw [dm_apply, dm_apply, Cal.D_zoom, Cal.D_zoom]
  have he : HasDifZ (fun u => f u j k) x (Pi.single i 1) =
      HasDifZ (fun u => g u j k) y (Pi.single i 1) := by
    funext z
    simp only [HasDifZ, h, b]
  rw [difZ, difZ, he, b]

private theorem translate_ddm (h : ∀ v, f (x + v) = g (y + v)) :
    ddm f x = ddm g y := by
  funext i j
  have h' (v) : dm f (x + v) j = dm g (y + v) j := by
    exact congrFun (translate_dm (fun u => by rw [add_assoc, add_assoc, h])) j
  exact congrFun (translate_dm h') i

theorem view_density (f : Tensor) (φ : KV 2) (p : KV 4) :
    c.view (c.density f) φ p =
      EE.Spot.density 0 (vol (c.view f φ)) (c.view f φ) p := by
  have b := translate c f φ p 0
  rw [add_zero, add_zero] at b
  rw [view_eq, Space.density]
  unfold EE.Spot.density vol
  rw [translate_dm (translate c f φ p), translate_ddm (translate c f φ p), b]

theorem view_divDen (g t : Tensor) (φ : KV 2) (p : KV 4) :
    c.view (c.divDen g t) φ p =
      EE.Spot.divDen (c.view g φ) (c.view t φ) p := by
  have b := translate c g φ p 0
  have b' := translate c t φ p 0
  rw [add_zero, add_zero] at b b'
  rw [view_eq, Space.divDen]
  unfold EE.Spot.divDen christ
  rw [translate_dm (translate c g φ p), translate_dm (translate c t φ p), b, b']

end

end Space

/-! ### Comparing with computational Cartesian tensors -/

def polar (A : KMat 2 2) (p : KV 4) : KV 4 :=
  stack2 (A *ᵥ top2 p) (Atlas.mer (bot2 p))

/-- Cartesian coordinates, with the fiber frame changed from
`Atlas.frame` to `A` (this accommodates a screw). -/
def cart (A : KMat 2 2) (p : KV 4) : KV 4 :=
  AxK.polar (polar A p)

def jac (A : KMat 2 2) (p : KV 4) : KMat 4 4 :=
  AxK.polarJac (polar A p) * diag2 A (Atlas.merJac (bot2 p))

/-- The Cartesian metric represents the field, at zero spectator
phase offsets. -/
def Realizes (A : KMat 2 2) (g : Tensor) (G : KV 4 → KMat 4 4) : Prop :=
  ∀ ⦃p⦄, c.ring p ∈ c.region →
    c.view g 0 p = (jac A p)ᵀ * G (cart A p) * jac A p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward
