module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway.Tiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# The central tangent plane

Prelude to the Ray construction, in the annular packet construction
of ADS (`dann`, short chords). We make a triangular choice of screen
coordinates on a depth-tangent ray at the section, preparing exact
trace, polarization and pitch normalizations.

* `Kit` contains inputs to explicit formulas; used over the zoom
  field and also over the reals as part of rendering.
* `Setup` contains the inputs and hypotheses for constructing one
  sector. We introduce formulas and prove their properties in stages;
  packaging into the final Chord structure is later.
* For the screen, we apply a small null rotation in the meridional
  frame (keeping the radial vector), project to the section along the
  ray, and choose the label coefficients of the tilt accordingly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
open Ultra ZoomCalc T.Glide Set
open scoped Matrix

/-- Convenience bundle of prerequisites for the sector construction. -/
class Loom : Prop where
  toArcTheory : ArcTheory
  toElemTheory : ElemTheory
  toGenericTheory : GenericTheory
  toTransferTheory : TransferTheory
  toFilterTheory : FilterTheory
  toSolveTheory : SolveTheory
  toMeridianTheory : MeridianTheory
  toPocketTheory : PocketTheory
  toLocate : Locate

theorem loom [ArcTheory] [ElemTheory] [GenericTheory] [TransferTheory]
    [FilterTheory] [SolveTheory] [MeridianTheory] [PocketTheory] [Locate] : Loom := by constructor <;> infer_instance

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.Runway.loom

open scoped Shore ZoomCalc.FPrice ZoomCalc.KRing ZoomCalc.ZRead KArith
open Ultra ZoomCalc T.Glide Set
open scoped Matrix

attribute [local instance] Loom.toArcTheory Loom.toElemTheory Loom.toGenericTheory
  Loom.toTransferTheory Loom.toFilterTheory Loom.toSolveTheory Loom.toMeridianTheory
  Loom.toPocketTheory Loom.toLocate

structure Kit (R : Type) where
  g : Vec R → Mat R
  χ : R
  π : R
  ℓ : R
  y : R
  k : R
  f : Flyer R

namespace Kit
variable {R : Type} [Field R] (r : Kit R)

/-- A center point. -/
def origin (z : R × R) : Vec R := ![z.1, z.2, 0, r.y]

def g₀ : Mat R := r.g (r.origin (0, 0))

def κ : R := r.k * r.π

variable [Roots R]

def v : Vec R := forward r.g₀ false r.κ

def P : Vec R := heading r.g₀ false r.κ

def e (i : Fin 4) : Vec R := (frame r.g₀ false).col i

def α : R := r.P ⬝ᵥ r.e 1
def β : R := r.P ⬝ᵥ r.e 0

/-- Projection to section along velocity (on tangent vectors). -/
def sectionProj (u : Vec R) : Vec R := u - (u 3 / r.v 3) • r.v

/-- Unit axial screen vector, adapted to pitch by null rotation. -/
def U : Vec R := r.e 2 - (r.κ / r.α) • r.e 1

def Z : Vec R := r.sectionProj r.U

def X : Vec R := r.sectionProj (r.e 3)

/-- Coefficients of the launch phase and screen-coordinate tilt,
chosen so section tangents for screen labels are Z and X. -/
def q : R := r.P 1
def θ : R := r.P 2
def bz : R := (r.Z 1)⁻¹
def bx : R := (r.X 2)⁻¹
def by' : R := -r.bz * r.X 1 * r.bx

end Kit

structure Setup [Zoom] [Loom] where
  p : Pattern
  y : K
  k : K
  f : Flyer K
  h : p.Valid
  pocket : p.b.Pocket (y / p.b.a)
  angle : k ∈ Icc 0 5
  fly : f.Safe p.b p.cost

namespace Setup
variable [Zoom] [Loom] (s : Setup)

def r : Kit K := ⟨s.p.b.gPocket, s.p.d.χ, s.p.d.pi, s.p.ℓ, s.y, s.k, s.f⟩

structure Signal (m : Hy (Kit ℝ)) : Prop where
  g : ModelsOn s.r.g m.g {x | Hall s.p.cost x}
  χ : Reads s.r.χ m.χ
  π : Reads s.r.π m.π
  ℓ : Reads s.r.ℓ m.ℓ
  y : Reads s.r.y m.y
  k : Reads s.r.k m.k
  f : ModelsOn s.r.f.run m.f.run (Flyer.routes s.p.cost)

end Setup

/-! ## Simple estimates -/

variable [Zoom]

theorem bounded6 {x : K} (h : |x| ≤ 6) : Price 0 x :=
  (Price.ofNat 6).of_abs_le (h.trans (le_abs_self _))

theorem substantial {x : K} (h : x ∈ Icc 0.1 6) : ExactPrice 0 x :=
  ⟨bounded6 (by kshore [h]),
   (show Low 0 (0.1 : K) by zprice []).of_abs_le (by kshore [h])⟩

theorem speck {x : K} (h : High 0 x) : |x| ≤ 0.0001 := by
  exact (h.abs_lt (show Low 0 (0.0001 : K) by zprice [])).le.trans (by kshore)

theorem root_bounds {x : K} (h : x ∈ Icc 0.999 1.001) :
    x.sqrt ∈ Icc 0.999 1.001 := by
  have e := K.sq_sqrt (show 0 ≤ x by kshore [h])
  constructor
  · by_contra! a
    kshore [h, e, a * (K.sqrt_nonneg x)]
  · kshore [h, e, sq_nonneg (x.sqrt - 1)]

theorem g_price {g : Mat K} (h : Meridian.Close g) : Price 0 g := by
  intro i j
  apply bounded6
  have t : |(Meridian.mink : Mat K) i j| ≤ 1 := by
    have z : |(0 : K)| ≤ 1 := by kshore
    have o : |(1 : K)| ≤ 1 := by kshore
    have m : |(-1 : K)| ≤ 1 := by kshore
    fin_cases i <;> fin_cases j <;> first | exact z | exact o | exact m
  kshore [h.bound i j, t]

theorem g_inv_price [MeridianTheory] {g : Mat K} (h : Meridian.Close g) : Price 0 g⁻¹ := by
  have d := MeridianTheory.isFrame h false
  rw [d.g_inv]
  unfold Meridian.nullGram
  zprice [d.price]

namespace Setup
open scoped KArith.Vector
variable [Loom] (s : Setup)

theorem room :
    0 < s.p.cost ∧ 1e12 * s.p.cost ≤ s.p.buffer ∧
    1e12 * s.p.buffer ≤ s.p.pitch ∧
    10 * s.p.pitch ≤ s.p.fee ∧ s.p.broad = 1e4 * s.p.buffer :=
  ⟨s.h.cost_pos, s.h.buffer_ge, by karith [s.h.room_ge, s.h.pitch_ge], s.h.fee_ge, rfl⟩

theorem k_price : Price 0 s.r.k := bounded6 (by change |s.k| ≤ _; kshore [s.angle])
theorem χ : ExactPrice s.p.buffer s.r.χ := s.h.χ
theorem π : ExactPrice s.p.pitch s.r.π := s.h.pi
theorem length : ExactPrice s.p.fee s.r.ℓ := s.h.length

theorem κ : Price s.p.pitch s.r.κ := by
  unfold Kit.κ
  fprice [s.k_price, s.π]

theorem air : Airport s.p.b s.p.cost := ⟨s.h.regular, s.h.cost_pos⟩

theorem hall (z) : Hall s.p.cost (s.r.origin z) := High.zero

theorem origin (z) : s.r.g (s.r.origin z) = s.r.g₀ := by
  rw [show s.r.origin z = slide z.1 z.2 (s.r.origin (0, 0)) by
    ext i; fin_cases i <;> simp [Kit.origin, slide]]
  exact s.air.shift (s.hall _) ..

theorem close : Meridian.Close s.r.g₀ := s.air.close (s.hall _)

theorem frame : Meridian.IsFrame s.r.g₀ false := MeridianTheory.isFrame s.close false

theorem dir : Meridian.IsDirection s.r.g₀ false s.r.κ :=
  MeridianTheory.isDirection s.close false (speck (s.κ.high (by karith [s.room])))

theorem dir₀ : Meridian.IsDirection s.r.g₀ false 0 :=
  MeridianTheory.isDirection s.close false (by kshore)

theorem g₀ : Price 0 s.r.g₀ := g_price s.close
theorem v2 : s.r.v 2 = 0 := s.dir.tangent
theorem P0 : s.r.P 0 = 1 := s.dir.leading
theorem null : s.r.P ⬝ᵥ s.r.v = 0 := s.dir.null
theorem dual : s.r.g₀⁻¹ *ᵥ s.r.P = -s.r.v := s.dir.dual
theorem momentum : s.r.g₀ *ᵥ s.r.v = -s.r.P := (neg_neg _).symm
theorem axial : s.r.P ⬝ᵥ s.r.e 2 = s.r.κ := s.dir.pitch
theorem radial : s.r.P ⬝ᵥ s.r.e 3 = 0 := s.dir.radial

theorem v_range (i) : |s.r.v i - Meridian.stdRay false i| ≤ 0.01 :=
  s.dir.forward_bound i
theorem v3 : s.r.v 3 ∈ Icc 0.99 1.01 := by
  kshore [(show |s.r.v 3 - 1| ≤ 0.01 from s.v_range 3)]
theorem vy : ExactPrice 0 (s.r.v 3) := substantial (by kshore [s.v3])

theorem v : Price 0 s.r.v := by
  intro i
  have t : |Meridian.stdRay false i| ≤ (1 : K) := by
    fin_cases i <;> norm_num [Meridian.stdRay, Meridian.sign]
  exact bounded6 (by kshore [s.v_range i, t])

theorem P : Price 0 s.r.P := by
  rw [← neg_neg s.r.P, ← s.momentum]
  fprice [s.g₀, s.v]

theorem q : Price 0 s.r.q := s.P.apply 1
theorem θ : Price 0 s.r.θ := s.P.apply 2

theorem e (i) : Price 0 (s.r.e i) := fun j => s.frame.price j i

theorem e12 : s.r.e 1 2 = 0 := s.frame.tangent 1 (by decide)

theorem e_range (i j) : |s.r.e i j - Meridian.stdFrame false j i| ≤ 0.01 :=
  s.frame.bound j i

theorem α_range : s.r.α ∈ Icc 0.95 1.05 := by
  have e := s.e_range 1
  have h : ∀ i, |s.r.P i - Meridian.stdHeading false i| ≤ 0.01 := s.dir.bound
  unfold Kit.α dotProduct
  rw [Fin.sum_univ_four, s.e12, s.P0]
  have a : |s.r.e 1 0 - 1 / 2| ≤ 0.01 := e 0
  have b : |s.r.e 1 1 - 0| ≤ 0.01 := e 1
  have c : |s.r.e 1 3 - -1 / 2| ≤ 0.01 := e 3
  have d : |s.r.P 1 - 0| ≤ 0.01 := h 1
  have g : |s.r.P 3 - -1| ≤ 0.01 := h 3
  rw [abs_le] at a b c d g
  kshore [a, d * b, g * c]

theorem α : ExactPrice 0 s.r.α := substantial (by kshore [s.α_range])

theorem gram (i j) : s.r.e i ⬝ᵥ s.r.g₀ *ᵥ s.r.e j = Meridian.nullGram i j := by
  rw [← s.frame.basis, mul_assoc]
  rfl

/-- Decompose the ray in the meridional frame. -/
theorem decomposition :
    s.r.v = s.r.α • s.r.e 0 + s.r.β • s.r.e 1 - s.r.κ • s.r.e 2 := by
  let M := Geo.frame s.r.g₀ false
  have t : Mᵀ *ᵥ s.r.P = ![s.r.β, s.r.α, s.r.κ, 0] := by
    rw [Matrix.mulVec_transpose]
    ext i; fin_cases i
    · rfl
    · rfl
    · exact s.axial
    · exact s.radial
  nth_rw 1 [← neg_neg s.r.v]
  rw [← s.dual, s.frame.g_inv, ← Matrix.mulVec_mulVec, t, ← Matrix.mulVec_mulVec]
  change -(M *ᵥ _) = _
  have u : Meridian.nullGram *ᵥ ![s.r.β, s.r.α, s.r.κ, 0] =
      ![-s.r.α, -s.r.β, s.r.κ, 0] := by
        ext i; fin_cases i <;> simp [Meridian.nullGram, Matrix.mulVec]
  rw [u]
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Kit.e, M]
  karith

theorem beta : s.r.β = s.r.κ ^ 2 / (2 * s.r.α) := by
  have t := s.null
  rw [s.decomposition, dotProduct_sub, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, s.axial] at t
  change s.r.α * s.r.β + s.r.β * s.r.α - s.r.κ * s.r.κ = 0 at t
  kring [s.α.ne_zero, t]

theorem β : Price (2 * s.p.pitch) s.r.β := by
  rw [s.beta]
  fprice [s.α, s.κ]

theorem alpha : Price s.p.pitch (s.r.α - 1) := by
  have t : (s.r.g₀ *ᵥ s.r.e 0) 0 = -1 := neg_eq_iff_eq_neg.mp s.dir₀.leading
  have u : (s.r.g₀ *ᵥ s.r.v) 0 = -1 := neg_eq_iff_eq_neg.mp s.dir.leading
  rw [s.decomposition, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul] at u
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, t, smul_eq_mul] at u
  rw [show s.r.α - 1 = s.r.β * (s.r.g₀ *ᵥ s.r.e 1) 0 - s.r.κ * (s.r.g₀ *ᵥ s.r.e 2) 0 by karith [u]]
  fprice [s.β, s.κ, s.g₀, s.e] with [s.room]

theorem v_pitch : Price s.p.pitch (s.r.v - s.r.e 0) := by
  rw [s.decomposition, sub_right_comm, add_sub_right_comm,
    show s.r.α • s.r.e 0 - s.r.e 0 = (s.r.α - 1) • s.r.e 0 by kmodule K]
  fprice [s.alpha, s.β, s.κ, s.e] with [s.room]

/-! ## Screen vectors -/

theorem P_U : s.r.P ⬝ᵥ s.r.U = 0 := by
  rw [Kit.U, dotProduct_sub, s.axial, dotProduct_smul]
  change s.r.κ - (s.r.κ / s.r.α) * s.r.α = _
  rw [div_mul_cancel₀ _ s.α.ne_zero, sub_self]

theorem P_proj (u) : s.r.P ⬝ᵥ s.r.sectionProj u = s.r.P ⬝ᵥ u := by
  rw [Kit.sectionProj, dotProduct_sub, dotProduct_smul, s.null, smul_zero, sub_zero]

theorem P_X : s.r.P ⬝ᵥ s.r.X = 0 := (s.P_proj _).trans s.radial
theorem P_Z : s.r.P ⬝ᵥ s.r.Z = 0 := (s.P_proj _).trans s.P_U

theorem gram_proj_left (u) {w} (h : s.r.P ⬝ᵥ w = 0) :
    s.r.sectionProj u ⬝ᵥ s.r.g₀ *ᵥ w = u ⬝ᵥ s.r.g₀ *ᵥ w := by
  rw [Kit.sectionProj, sub_dotProduct, smul_dotProduct, dot_dual s.close.symm s.r.v,
     s.momentum, neg_dotProduct, h]
  simp

theorem gram_proj {u w} (h : s.r.P ⬝ᵥ u = 0) (g : s.r.P ⬝ᵥ w = 0) :
    s.r.sectionProj u ⬝ᵥ s.r.g₀ *ᵥ s.r.sectionProj w = u ⬝ᵥ s.r.g₀ *ᵥ w := by
  rw [s.gram_proj_left u ((s.P_proj _).trans g), dot_dual s.close.symm,
    dotProduct_comm, s.gram_proj_left w h, dot_dual s.close.symm, dotProduct_comm]

theorem XX : s.r.X ⬝ᵥ s.r.g₀ *ᵥ s.r.X = 1 :=
  (s.gram_proj s.radial s.radial).trans (s.gram 3 3)

theorem ZX : s.r.Z ⬝ᵥ s.r.g₀ *ᵥ s.r.X = 0 := by
  refine (s.gram_proj s.P_U s.radial).trans ?_
  rw [Kit.U, sub_dotProduct, smul_dotProduct, s.gram, s.gram]
  simp [Meridian.nullGram]

theorem XZ : s.r.X ⬝ᵥ s.r.g₀ *ᵥ s.r.Z = 0 := by
  rw [dot_dual s.close.symm, dotProduct_comm, s.ZX]

theorem ZZ : s.r.Z ⬝ᵥ s.r.g₀ *ᵥ s.r.Z = 1 := by
  refine (s.gram_proj s.P_U s.P_U).trans ?_
  simp only [Kit.U, sub_dotProduct, smul_dotProduct, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_smul, s.gram]
  simp [Meridian.nullGram]

theorem proj3 (u) : s.r.sectionProj u 3 = 0 := by
  simp [Kit.sectionProj, div_mul_cancel₀ _ s.vy.ne_zero]

theorem X3 : s.r.X 3 = 0 := s.proj3 _
theorem Z3 : s.r.Z 3 = 0 := s.proj3 _

theorem X2 : s.r.X 2 = s.r.e 3 2 := by simp [Kit.X, Kit.sectionProj, s.v2]

theorem ez : s.r.e 2 = (K.sqrt (s.r.g₀ 1 1))⁻¹ • Pi.single 1 1 := rfl

theorem Z2 : s.r.Z 2 = 0 := by
  simp [Kit.Z, Kit.sectionProj, Kit.U, s.v2, s.e12, s.ez]

theorem X : Price 0 s.r.X := by
  unfold Kit.X Kit.sectionProj
  fprice [s.e, s.vy, s.v]

theorem U_pitch : Price s.p.pitch (s.r.U - s.r.e 2) := by
  rw [Kit.U, sub_right_comm, sub_self, zero_sub]
  fprice [s.e, s.κ, s.α]

theorem Z_pitch : Price s.p.pitch (s.r.Z - s.r.e 2) := by
  have t := s.U_pitch.apply 3
  simp [s.ez] at t
  rw [Kit.Z, Kit.sectionProj, sub_right_comm]
  fprice [s.U_pitch, t, s.vy, s.v]

theorem Z : Price 0 s.r.Z := by
  rw [← sub_add_cancel s.r.Z (s.r.e 2)]
  fprice [s.Z_pitch, s.e] with [s.room]

/-! ## Tolerances for the tilt coefficients -/

theorem root : K.sqrt (s.r.g₀ 1 1) ∈ Icc 0.999 1.001 := by
  apply root_bounds
  have h : |s.r.g₀ 1 1 - 1| ≤ 2e-4 := s.close.bound 1 1
  kshore [h]

omit [Loom] in
private theorem z_inv {u : K} (h : u ∈ Icc 0.999 1.001) :
    u⁻¹ ∈ Icc 0.998 1.002 := by
  constructor
  · rw [← one_div, le_div_iff₀ (by kshore [h] : 0 < u)]
    kshore [h]
  · rw [← one_div, div_le_iff₀ (by kshore [h] : 0 < u)]
    kshore [h]

theorem Z1 : s.r.Z 1 ∈ Icc 0.995 1.005 := by
  have h := speck ((s.Z_pitch.apply 1).high s.h.pitch_pos)
  simp [s.ez] at h
  kshore [h, z_inv s.root]

private theorem ex_range :
    |s.r.e 3 0| ≤ 0.01 ∧ |s.r.e 3 1| ≤ 0.01 ∧
    |s.r.e 3 2 - 1| ≤ 0.01 ∧ |s.r.e 3 3| ≤ 0.01 := by
  rw [← sub_zero (s.r.e 3 0), ← sub_zero (s.r.e 3 1), ← sub_zero (s.r.e 3 3)]
  exact ⟨s.e_range 3 0, s.e_range 3 1, s.e_range 3 2, s.e_range 3 3⟩

private theorem row_error (i) :
    |(s.r.g₀ *ᵥ s.r.e 3) i - (Meridian.mink *ᵥ s.r.e 3) i| ≤ 0.001 := by
  rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_four]
  obtain ⟨a, b, c, d⟩ := s.ex_range
  rw [abs_le] at a b c d
  have g (j) := abs_le.mp (show |(s.r.g₀ - Meridian.mink : Mat K) i j| ≤ 2e-4 from s.close.bound i j)
  kshore [g 0 * a, g 1 * b, g 2 * c, g 3 * d]

private theorem ex_unit : |(s.r.e 3 2) ^ 2 - 1| ≤ 0.003 := by
  obtain ⟨a, b, c, d⟩ := s.ex_range
  rw [abs_le] at a b c d
  have h : |s.r.e 3 ⬝ᵥ (s.r.g₀ *ᵥ s.r.e 3 - Meridian.mink *ᵥ s.r.e 3)| ≤ 0.002 := by
    have r i := abs_le.mp (s.row_error i)
    rw [dotProduct, Fin.sum_univ_four]
    simp only [Pi.sub_apply]
    kshore [r 0 * a, r 1 * b, r 2 * c, r 3 * d]
  have t : s.r.e 3 ⬝ᵥ s.r.g₀ *ᵥ s.r.e 3 = 1 := s.gram 3 3
  rw [dotProduct_sub, t] at h
  simp [Meridian.mink, dotProduct, Fin.sum_univ_four, Matrix.mulVec] at h
  kshore [h, a * a, b * b, d * d]

theorem X2_range : s.r.X 2 ∈ Icc 0.995 1.005 := by
  rw [s.X2]
  have h := abs_le.mp s.ex_range.2.2.1
  kshore [h * h, s.ex_unit]

private theorem ex_cross : |s.r.e 3 1| ≤ 0.001 := by
  have g : s.r.e 2 ⬝ᵥ s.r.g₀ *ᵥ s.r.e 3 = 0 := s.gram 2 3
  have n : K.sqrt (s.r.g₀ 1 1) ≠ 0 := by kshore [s.root]
  simp [s.ez, smul_dotProduct, n] at g
  have t := s.row_error 1
  rw [g] at t
  simpa [Meridian.mink, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using t

theorem X1 : |s.r.X 1| ≤ 0.002 := by
  have hv : 0 < s.r.v 3 := by kshore [s.v3]
  have t : s.r.e 3 3 / s.r.v 3 ∈ Icc (-0.02) 0.02 :=
    ⟨(le_div_iff₀ hv).mpr (by kshore [s.v3, s.ex_range.2.2.2]),
     (div_le_iff₀ hv).mpr (by kshore [s.v3, s.ex_range.2.2.2])⟩
  have w : |s.r.v 1 - 0| ≤ 0.01 := s.v_range 1
  simp only [Kit.X, Kit.sectionProj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  kshore [s.ex_cross, t * abs_le.mp w]

omit [Loom] in
private theorem tilt_range {u : K} (h : u ∈ Icc 0.995 1.005) :
    u⁻¹ ∈ Icc 0.99 1.01 := by
  have p : 0 < u := by kshore [h]
  rw [← one_div]
  exact ⟨(le_div_iff₀ p).mpr (by kshore [h]), (div_le_iff₀ p).mpr (by kshore [h])⟩

theorem bz_range : s.r.bz ∈ Icc 0.99 1.01 := tilt_range s.Z1
theorem bx_range : s.r.bx ∈ Icc 0.99 1.01 := tilt_range s.X2_range

theorem by_range : |s.r.by'| ≤ 0.01 := by
  unfold Kit.by'
  kshore [s.bz_range * abs_le.mp s.X1 * s.bx_range]

theorem bz : ExactPrice 0 s.r.bz := substantial (by kshore [s.bz_range])
theorem bx : ExactPrice 0 s.r.bx := substantial (by kshore [s.bx_range])
theorem by' : Price 0 s.r.by' := bounded6 (by kshore [s.by_range])

theorem tilt_Z : s.r.bz * s.r.Z 1 = 1 :=
  inv_mul_cancel₀ (by kshore [s.Z1])
theorem tilt_X : s.r.bx * s.r.X 2 = 1 :=
  inv_mul_cancel₀ (by kshore [s.X2_range])
theorem tilt_cross : s.r.bz * s.r.X 1 + s.r.by' * s.r.X 2 = 0 := by
  unfold Kit.by'
  kring +merge [s.tilt_X]

/-! ## Reading the coefficients -/

namespace Signal
variable {s} {m : Hy (Kit ℝ)} (h : s.Signal m)
include h

theorem origin {z} {t : Hy (ℝ × ℝ)} (r : Reads z t) :
    Reads (s.r.origin z) (m.origin t) := by unfold Kit.origin; zread [r, h.y]

theorem g₀ : Reads s.r.g₀ m.g₀ := h.g (s.hall _) (h.origin (.pair .zero .zero))

theorem κ : Reads s.r.κ m.κ := h.k.mul h.π

theorem v : Reads s.r.v m.v :=
  MeridianTheory.reads_forward h.g₀ s.close false h.κ

theorem P : Reads s.r.P m.P := (h.g₀.mulVec h.v).neg

theorem e (i) : Reads (s.r.e i) (m.e i) :=
  fun j => (MeridianTheory.reads_frame h.g₀ s.close false) j i

theorem α : Reads s.r.α m.α := by unfold Kit.α; zread [h.P, h.e]

theorem proj {u} {t : Hy (Vec ℝ)} (r : Reads u t) :
    Reads (s.r.sectionProj u) (m.sectionProj t) := by
  unfold Kit.sectionProj
  zread [r, h.v]
  exact s.vy.ne_zero

theorem U : Reads s.r.U m.U := by
  unfold Kit.U
  zread [h.κ, h.α, h.e]
  exact s.α.ne_zero

theorem Z : Reads s.r.Z m.Z := h.proj h.U
theorem X : Reads s.r.X m.X := h.proj (h.e _)
theorem q : Reads s.r.q m.q := h.P 1
theorem θ : Reads s.r.θ m.θ := h.P 2
theorem bz : Reads s.r.bz m.bz := (h.Z 1).inv (by kshore [s.Z1])
theorem bx : Reads s.r.bx m.bx := (h.X 2).inv (by kshore [s.X2_range])
theorem by' : Reads s.r.by' m.by' := (h.bz.neg.mul (h.X 1)).mul h.bx

end Signal
end Setup

open DSL

/-! ## Phase and labels on the section

Specify the phase by our triangular description of the labels. Its
only quadratic term is depth squared over twice χ.
-/

namespace Kit
variable {R : Type} [Field R] [Roots R] (r : Kit R)

def x (l : Launch R) : R := (l 2 - r.y) / r.bx

def ax (l : Launch R) : R := (l 1 - r.by' * r.x l) / r.bz

def vertex (l : Launch R) : Vec R :=
  let x := r.x l
  let z := r.ax l
  ![l 0 - r.q * z - r.θ * x - x ^ 2 / (2 * r.χ), z, x, r.y]

def label (u : Vec R) : Launch R :=
  ![u 0 + r.q * u 1 + r.θ * u 2 + u 2 ^ 2 / (2 * r.χ),
    r.bz * u 1 + r.by' * u 2, r.y + r.bx * u 2]

def shift (t z : R) : Launch R := ![t + r.q * z, r.bz * z, 0]

def slide (t z : R) (a : Coord R) : Coord R :=
  (a.1 + r.shift t z, a.2)

def mark (z : R × R) : Launch R := ![z.1 + r.q * z.2, r.bz * z.2, r.y]
def star (z : R × R) : Coord R := (r.mark z, 0)

/-- Tangent to section under label variation, given current depth x. -/
def dvx (d : Launch R) : R := d 2 / r.bx
def dvz (d : Launch R) : R := (d 1 - r.by' * r.dvx d) / r.bz
def dv (x : R) (d : Launch R) : Vec R :=
  ![d 0 - r.q * r.dvz d - r.θ * r.dvx d - (x / r.χ) * r.dvx d, r.dvz d, r.dvx d, 0]

/-- Tangent frame map and inverse at a star. -/
def J (d : Coord R) : Vec R := r.dv 0 d.1 + d.2 • r.v

def M (u : Vec R) : Coord R :=
  let w := r.sectionProj u
  (![r.P ⬝ᵥ u, r.bz * w 1 + r.by' * w 2, r.bx * w 2], u 3 / r.v 3)

end Kit

namespace Setup
variable [Loom] (s : Setup)

theorem vertex₂ (l) : s.r.vertex l 2 = s.r.x l := rfl
theorem vertex₃ (l) : s.r.vertex l 3 = s.r.y := rfl

theorem vertex_label (u : Vec K) (hu : u 3 = s.r.y) :
    s.r.vertex (s.r.label u) = u := by
  have x : s.r.x (s.r.label u) = u 2 := by simp [Kit.x, Kit.label, s.bx.ne_zero]
  have z : s.r.ax (s.r.label u) = u 1 := by
    rw [Kit.ax, x]
    simp [Kit.label, s.bz.ne_zero]
  simp only [Kit.vertex, x, z]
  ext i; fin_cases i
  · simp [Kit.label]; karith
  · rfl
  · rfl
  · exact hu.symm

theorem x_slide (l) (t z) : s.r.x (l + s.r.shift t z) = s.r.x l := by simp [Kit.x, Kit.shift]

theorem vertex_slide (l) (t z) :
    s.r.vertex (l + s.r.shift t z) = slide t z (s.r.vertex l) := by
  have e : s.r.ax (l + s.r.shift t z) = s.r.ax l + z := by
    rw [Kit.ax, s.x_slide, Kit.ax]
    rw [Pi.add_apply, add_sub_right_comm, add_div]
    simp [Kit.shift, s.bz.ne_zero]
  simp only [Kit.vertex, e, s.x_slide]
  ext i; fin_cases i
  · simp [slide, Kit.shift]; karith
  · rfl
  · exact (add_zero _).symm
  · exact (add_zero _).symm

theorem x_mark (z) : s.r.x (s.r.mark z) = 0 := by simp [Kit.x, Kit.mark]

theorem vertex_mark (z) : s.r.vertex (s.r.mark z) = s.r.origin z := by
  rw [show s.r.mark z = s.r.label (s.r.origin z) by simp [Kit.mark, Kit.label, Kit.origin]]
  exact s.vertex_label _ rfl

theorem pivot : s.r.star (0, 0) = (Geo.pivot s.r.y, 0) := by
  simp [Kit.star, Kit.mark, Geo.pivot]

end Setup

section
variable {A : Type} [Add A] [SMul K A] {f : A → K} {x v : A} {d : K}

theorem deriv_mul (c : K) (h : HasDifZ f x v d) :
    HasDifZ (fun u => c * f u) x v (c * d) := by
  simpa using (HasDifZ.const c).mul h

theorem deriv_div (c : K) (h : HasDifZ f x v d) :
    HasDifZ (fun u => f u / c) x v (d / c) := by
  simpa [div_eq_mul_inv] using h.mul (.const c⁻¹)
end

namespace Setup
open scoped ZoomCalc.ZMove
variable [Loom] (s : Setup)

theorem hol_x {S} : Hol s.r.x S := by
  unfold Kit.x
  simp only [div_eq_mul_inv]
  exact ((Hol.id.apply 2).sub (.const _)).mul (.const _)

theorem hol_vertex {S} : Hol s.r.vertex S := by
  unfold Kit.vertex Kit.ax
  simp only [div_eq_mul_inv]
  zmove
  exact s.hol_x

theorem deriv_x (l d) : HasDifZ s.r.x l d (s.r.dvx d) := by
  apply deriv_div
  simpa using ((HasDifZ.id (x := l) (v := d)).apply 2).sub (.const s.r.y)

theorem deriv_vertex (l d) : HasDifZ s.r.vertex l d (s.r.dv (s.r.x l) d) := by
  have x := s.deriv_x l d
  have e := HasDifZ.id (x := l) (v := d)
  have z : HasDifZ s.r.ax l d (s.r.dvz d) := deriv_div _ ((e.apply 1).sub (deriv_mul _ x))
  apply hasDifZ_pi_iff.mpr
  intro i; fin_cases i
  · have t := deriv_div (2 * s.r.χ) (x.pow 2)
    norm_num at t
    rw [show 2 * s.r.x l * s.r.dvx d / (2 * s.r.χ) = (s.r.x l / s.r.χ) * s.r.dvx d by kring] at t
    exact (((e.apply 0).sub (deriv_mul _ z)).sub (deriv_mul _ x)).sub t
  · exact z
  · exact x
  · exact HasDifZ.const _

theorem P_dv (x d) :
    s.r.P ⬝ᵥ s.r.dv x d = d 0 - x / s.r.χ * s.r.dvx d := by
  simp [Kit.dv, Kit.q, Kit.θ, dotProduct, Fin.sum_univ_four, s.P0]
  karith

theorem dv3 (x d) : s.r.dv x d 3 = 0 := rfl

/-- At the center, the section tangent is characterized by its
heading and tilt components. -/
theorem dv_eq (d : Launch K) (u : Vec K) (hy : u 3 = 0) (hp : s.r.P ⬝ᵥ u = d 0)
    (hz : s.r.bz * u 1 + s.r.by' * u 2 = d 1)
    (hx : s.r.bx * u 2 = d 2) : s.r.dv 0 d = u := by
  have x : s.r.dvx d = u 2 := by simp [Kit.dvx, ←hx, s.bx.ne_zero]
  have z : s.r.dvz d = u 1 := by simp [Kit.dvz, ←hz, x, s.bz.ne_zero]
  simp only [Kit.dv, x, z, ←hp]
  ext i; fin_cases i
  · simp [Kit.q, Kit.θ, dotProduct, Fin.sum_univ_four, hy, s.P0]; karith
  · rfl
  · rfl
  · exact hy.symm

theorem dv_Z : s.r.dv 0 (Wing.unit 1).1 = s.r.Z :=
  s.dv_eq _ _ s.Z3 s.P_Z (by rw [s.Z2, mul_zero, add_zero, s.tilt_Z]; rfl)
    (by rw [s.Z2, mul_zero]; rfl)

theorem dv_X : s.r.dv 0 (Wing.unit 2).1 = s.r.X :=
  s.dv_eq _ _ s.X3 s.P_X s.tilt_cross s.tilt_X

theorem dv_zero : s.r.dv 0 0 = 0 :=
  s.dv_eq _ _ rfl (by simp) (by simp) (by simp)

theorem J_Z : s.r.J (Wing.unit 1) = s.r.Z := by
  rw [Kit.J, s.dv_Z, show (Wing.unit 1).2 = 0 from rfl, zero_smul, add_zero]

theorem J_X : s.r.J (Wing.unit 2) = s.r.X := by
  rw [Kit.J, s.dv_X, show (Wing.unit 2).2 = 0 from rfl, zero_smul, add_zero]

theorem Jv : s.r.J (0, 1) = s.r.v := by simp [Kit.J, s.dv_zero]

theorem J3 (d) : s.r.J d 3 = d.2 * s.r.v 3 := by simp [Kit.J, s.dv3]

theorem JM (u) : s.r.J (s.r.M u) = u := by
  rw [Kit.J, s.dv_eq _ _ (s.proj3 u) (s.P_proj u) rfl rfl, Kit.sectionProj]
  exact sub_add_cancel ..

theorem MJ (d) : s.r.M (s.r.J d) = d := by
  have y : s.r.J d 3 / s.r.v 3 = d.2 := by rw [s.J3, mul_div_cancel_right₀ _ s.vy.ne_zero]
  have w : s.r.sectionProj (s.r.J d) = s.r.dv 0 d.1 := by
    rw [Kit.sectionProj, y, Kit.J, add_sub_cancel_right]
  refine Prod.ext ?_ y
  simp only [Kit.M, w]
  ext i; fin_cases i
  · change s.r.P ⬝ᵥ s.r.J d = d.1 0
    rw [Kit.J, dotProduct_add, dotProduct_smul, s.null, s.P_dv]; simp
  · simp [Kit.dv, Kit.dvz, mul_div_cancel₀ _ s.bz.ne_zero]
  · simp [Kit.dv, Kit.dvx, mul_div_cancel₀ _ s.bx.ne_zero]

variable {r : ℝ}

theorem dv {u d} (hu : Price s.p.buffer u) (hd : Price r d) :
    Price r (s.r.dv u d) := by
  have x : Price r (s.r.dvx d) := by unfold Kit.dvx; fprice [hd, s.bx]
  have z : Price r (s.r.dvz d) := by unfold Kit.dvz; fprice [hd, s.bz, s.by', x]
  unfold Kit.dv
  zprice [x, z, hd, s.q, s.θ, hu, s.χ]

theorem J {d} (hd : Price r d) : Price r (s.r.J d) := by
  rw [Kit.J]
  exact (s.dv .zero hd.fst).add ((hd.snd.smul s.v).mono (by karith))

theorem M {u} (hu : Price r u) : Price r (s.r.M u) := by
  have w : Price r (s.r.sectionProj u) := by unfold Kit.sectionProj; fprice [hu, s.vy, s.v]
  simp only [Kit.M]
  zprice [w, hu, s.P, s.vy, s.bz, s.bx, s.by']

theorem dx {l : Launch K} (hl : Price r (l 2 - s.r.y)) : Price r (s.r.x l) := by
  unfold Kit.x; fprice [hl, s.bx]

theorem vertex_delta (z l) :
    let d := l - s.r.mark z
    s.r.vertex l - s.r.origin z =
      s.r.dv (s.r.x l / 2) d := by
  intro d
  have x : s.r.dvx d = s.r.x l := rfl
  have t : s.r.dvz d = s.r.ax l - z.2 := by
    rw [Kit.dvz, x, Kit.ax]
    change ((l 1 - s.r.bz * z.2) - _) / _ = _
    kring +merge [s.bz.ne_zero]
  simp only [Kit.dv, t, x]
  ext i; fin_cases i
  · simp [Kit.vertex, Kit.origin, d, Kit.mark, Matrix.vecHead]
    kring +merge
  · rfl
  · exact sub_zero _
  · exact sub_self _

theorem vertex_disc {z l} (hr : s.p.buffer ≤ r) (hl : l ∈ disc r (s.r.mark z)) :
    s.r.vertex l ∈ disc r (s.r.origin z) := by
  obtain ⟨q, hq, hd⟩ := mem_disc.mp hl
  have x : Price q (s.r.x l) := s.dx (hd.apply 2)
  rw [mem_disc, s.vertex_delta]
  exact (s.dv (by fprice [x] with [hr, hq]) hd).high hq

namespace Signal
variable {s} {m : Hy (Kit ℝ)} (h : s.Signal m)
include h

theorem mark {z} {t : Hy (ℝ × ℝ)} (p : Reads z t) :
    Reads (s.r.mark z) (m.mark t) := by
  unfold Kit.mark; zread [p, h.q, h.bz, h.y]

theorem star {z} {t : Hy (ℝ × ℝ)} (p : Reads z t) :
    Reads (s.r.star z) (m.star t) := (h.mark p).pair .zero

theorem M : ModelsOn s.r.M m.M univ := by
  intro u _ t p
  unfold Kit.M
  zread [h.proj p, p, h.v, h.P, h.bz, h.bx, h.by']
  exact s.vy.ne_zero

theorem x {l} {t : Hy (Launch ℝ)} (p : Reads l t) : Reads (s.r.x l) (m.x t) :=
  ((p 2).sub h.y).div h.bx s.bx.ne_zero

theorem vertex {l} {t : Hy (Launch ℝ)} (p : Reads l t) :
    Reads (s.r.vertex l) (m.vertex t) := by
  unfold Kit.vertex Kit.ax
  zread [p, h.y, h.x p, h.q, h.θ, h.bz, h.by', h.χ]
  · exact s.bz.ne_zero
  · exact mul_ne_zero (by karith) s.χ.ne_zero

end Signal

/-! ## Families of concentric discs -/

variable {l : Launch K} {a : Coord K} {u : Vec K} {z : K × K}

/-- Corridor of star discs at a given fee. -/
def Aisle (r : ℝ) (a : Coord K) : Prop :=
  High r (a.1 2 - s.r.y) ∧ High r a.2

theorem window (ha : a ∈ s.p.window s.y) : s.Aisle s.p.broad a := ha

theorem launch_window (hl : l ∈ s.p.labels s.y) : (l, 0) ∈ s.p.window s.y :=
  ⟨hl, High.zero⟩

/-- Choose a mark requiring only the third launch-label component
to change. -/
def peg (l : Launch K) : K × K :=
  let z := l 1 / s.r.bz
  (l 0 - s.r.q * z, z)

theorem peg_price (hl : Price r (l 2 - s.r.y)) :
    Price r (l - s.r.mark (s.peg l)) := by
  intro i; fin_cases i
  · simp [Kit.mark, peg]
  · simp [Kit.mark, peg, mul_div_cancel₀ _ s.bz.ne_zero]
  · exact hl

theorem peg_disc (hl : High r (l 2 - s.r.y)) :
    l ∈ disc r (s.r.mark (s.peg l)) := by
  obtain ⟨q, hq, h⟩ := hl
  exact (s.peg_price h).high hq

theorem star_disc (hl : a.1 ∈ disc r (s.r.mark z)) (hd : High r a.2) :
    a ∈ disc r (s.r.star z) := by
  rw [Kit.star, disc_prod]; exact ⟨hl, by simpa [mem_disc] using hd⟩

theorem star_time (ha : a ∈ disc r (s.r.star z)) : High r a.2 := by
  simpa [Kit.star] using (mem_disc.mp ha).snd

theorem aisle (ha : a ∈ disc r (s.r.star z)) : s.Aisle r a :=
  ⟨(mem_disc.mp ha).fst.apply 2, s.star_time ha⟩

theorem star (z) : s.Aisle r (s.r.star z) := s.aisle mem_disc_self

namespace Aisle
variable {s}

theorem mono (h : s.Aisle r a) {q : ℝ} (e : q ≤ r) : s.Aisle q a := ⟨h.1.mono e, h.2.mono e⟩

theorem star (h : s.Aisle r a) : a ∈ disc r (s.r.star (s.peg a.1)) :=
  s.star_disc (s.peg_disc h.1) h.2

theorem launch (h : s.Aisle r a) : s.Aisle r (a.1, 0) := ⟨h.1, High.zero⟩

theorem slide (h : s.Aisle r a) (t z) : s.Aisle r (s.r.slide t z a) := by
  refine ⟨?_, h.2⟩
  change High _ ((a.1 2 + 0) - _)
  rw [add_zero]; exact h.1

theorem near (h : s.Aisle r a) {b} (hb : b ∈ disc r a) : s.Aisle r b :=
  s.aisle (disc_subset h.star hb)

end Aisle

theorem region (hu : u ∈ disc s.p.broad (s.r.origin z)) : u ∈ s.p.region s.y := by
  have h := mem_disc.mp hu
  refine ⟨?_, h.apply 3⟩
  simpa [Kit.origin] using h.apply 2

theorem origin_price (h : Price r (u 2)) (g : Price r (u 3 - s.r.y)) :
    Price r (u - s.r.origin (u 0, u 1)) := by
  intro i; fin_cases i
  · simp [Kit.origin]
  · simp [Kit.origin]
  · simpa [Kit.origin] using h
  · exact g

theorem region_disc (hu : u ∈ s.p.region s.y) :
    u ∈ disc s.p.broad (s.r.origin (u 0, u 1)) := by
  obtain ⟨⟨r, hr, h⟩, ⟨q, hq, g⟩⟩ := hu
  exact (s.origin_price (h.mono (min_le_left ..)) (g.mono (min_le_right ..))).high (lt_min hr hq)

theorem region_hall (hu : u ∈ s.p.region s.y) : Hall s.p.cost u :=
  hu.1.mono (by karith [s.room])

theorem star_seed (hu : u ∈ disc r (s.r.origin z)) :
    s.r.star (u 0, u 1) ∈ disc r (s.r.star z) := by
  apply s.star_disc _ High.zero
  rw [mem_disc, high_pi_iff]
  have h₀ : High r (u 0 - z.1) := (mem_disc.mp hu).apply 0
  have h₁ : High r (u 1 - z.2) := (mem_disc.mp hu).apply 1
  intro i; fin_cases i
  · change High _ (u 0 + s.r.q * u 1 - (z.1 + s.r.q * z.2))
    rw [add_sub_add_comm, ←mul_sub]
    zprice [h₀, h₁, s.q]
  · change High _ (s.r.bz * u 1 - s.r.bz * z.2)
    rw [←mul_sub]
    zprice [h₁, s.bz]
  · simp [Kit.star, Kit.mark]

theorem target (ha : a ∈ disc s.p.broad (s.r.mark z, s.r.y)) :
    a ∈ s.p.targets s.y :=
  ⟨(mem_disc.mp ha).fst.apply 2, (mem_disc.mp ha).snd⟩

theorem target_disc (ha : a ∈ s.p.targets s.y) :
    a ∈ disc s.p.broad (s.r.mark (s.peg a.1), s.r.y) := by
  rw [disc_prod]
  exact ⟨s.peg_disc ha.1, ha.2⟩

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Runway
