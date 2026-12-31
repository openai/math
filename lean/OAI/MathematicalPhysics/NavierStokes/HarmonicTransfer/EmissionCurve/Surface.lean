module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Core
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.OrderedFiberEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Symbol properties of the frozen wall

Surface coordinates and some inverse factors are genuine periodic symbols
at the period scale. We first record scalar versions and then their field
counterparts with an evaluation lemma. In particular, this makes it easy
to recognize the surface under changes of tile. The surface
uses the coordinate `Frame.z` of normalized arclength, called
x in the flight.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.EmissionCurve
open Analysis.AsymptoticField FiberEquations Set Filter Topology
open scoped FastPack

/-! ## Fields -/

section
variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  (b : Tile X)

def wrap (f : 𝓡 → 𝓡) : TrigonometricField b :=
  TrigonometricField.build b (fun x => f (Frame.z x))

/-- The axial cap respects the symbol length. -/
class Fits [Params] : Prop where
  z_cap {x : X} : x ∈ b.cap → ‖Frame.z x‖ ≤ span

variable [EmissionCurve]

def surface : Wall (TrigonometricField b) :=
  .mk (wrap b r) (wrap b z) (wrap b nr) (wrap b nz)

/-- Reciprocal radius. -/
def ri : TrigonometricField b := wrap b (fun x => (r x)⁻¹)

/-- Reciprocal meridian Jacobian. -/
def gi : TrigonometricField b := wrap b (fun x => (g x)⁻¹)

def wall : Wall (Packet b) :=
  (surface b).via (Pack.single 0)

def riPkt : Packet b := Pack.single 0 (ri b)

def giPkt : Packet b := Pack.single 0 (gi b)

end

/-! ## Symbols -/
variable [Scale] [Params] [EmissionCurve]

structure Symbol (f : 𝓡 → 𝓡) (A : 𝓡 → ℝ) : Prop where
  reg : Regular f
  periodic : Function.Periodic f per
  jet (x) : JetBound cap f x (A x)
  bounded : ∃ M, ∀ x, A x ≤ M

variable {f : 𝓡 → 𝓡} {A : 𝓡 → ℝ}

theorem Symbol.dx (hf : Symbol f A) :
    Symbol (dirDerivWithin univ 1 f) (fun x => A x / span) where
  reg := hf.reg.cd uniqueDiffOn_univ _
  periodic x := by
    rw [dirDerivWithin_univ, dirDerivWithin_univ, ← fderiv_comp_add_right, funext hf.periodic]
  jet x := by
    simpa only [norm_one, one_mul] using
      (hf.jet x).dirDerivWithin_of_ball_subset span_pos'
        (fun _ => mem_closedBall_zero_iff.mp) 1
  bounded := by
    obtain ⟨M, hM⟩ := hf.bounded
    exact ⟨_, fun x => div_le_div_of_nonneg_right (hM x) span_pos'.le⟩

section
variable [Props]

theorem symbol_r : Symbol r (fun x => ‖r x‖) :=
  ⟨regular_r, periodic_r, jet_r, _, r_le⟩

theorem symbol_z : Symbol z (fun _ => span) :=
  ⟨regular_z, periodic_z, jet_z, _, fun _ => le_rfl⟩

theorem symbol_nr : Symbol nr (fun _ => 1) :=
  ⟨regular_nr, periodic_nr, jet_nr, _, fun _ => le_rfl⟩

theorem symbol_nz : Symbol nz (fun _ => 1) :=
  ⟨regular_nz, periodic_nz, jet_nz, _, fun _ => le_rfl⟩

theorem symbol_ri : Symbol (fun x => (r x)⁻¹) (fun x => ‖r x‖⁻¹) :=
  ⟨regular_r.inv (fun x _ => (r_pos x).ne'),
    fun x => congrArg Inv.inv (periodic_r x), fun x => (jet_r x).inv (r_pos x).ne' le_rfl,
    _, fun x => inv_le_one_of_one_le₀ (one_le_r x)⟩

theorem symbol_g : Symbol g (fun _ => 1) where
  reg := (regular_nr.mul symbol_z.dx.reg).sub (regular_nz.mul symbol_r.dx.reg)
  periodic := (periodic_nr.mul symbol_z.dx.periodic).sub (periodic_nz.mul symbol_r.dx.periodic)
  jet x := by
    refine (((jet_nr x).mul (symbol_z.dx.jet x)).sub
      ((jet_nz x).mul (symbol_r.dx.jet x))).mono ?_
    rw [one_mul, one_mul, div_self span_pos'.ne']
    exact max_le le_rfl ((div_le_one span_pos').mpr (r_le x))
  bounded := ⟨_, fun _ => le_rfl⟩

theorem symbol_gi : Symbol (fun x => (g x)⁻¹) (fun _ => 1) where
  reg := symbol_g.reg.inv (fun x _ => (g_pos x).ne')
  periodic x := congrArg Inv.inv (symbol_g.periodic x)
  jet x := by
    simpa only [inv_one] using (symbol_g.jet x).inv (g_pos x).ne' (norm_g x).ge
  bounded := ⟨_, fun _ => le_rfl⟩

/-- Axial curvature improvement in the narrow region. -/
theorem symbol_ddz :
    Symbol (dirDerivWithin univ 1 (dirDerivWithin univ 1 z)) (fun x => ‖r x‖ / span ^ 2) :=
  ⟨symbol_z.dx.dx.reg, symbol_z.dx.dx.periodic, jet_ddz, _,
    fun x => div_le_div_of_nonneg_right (r_le x) (sq_nonneg _)⟩

end

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {b : Tile X}

/-- Symbol property combined with the evaluation formula. -/
structure Stamp (F : TrigonometricField b) (f : 𝓡 → 𝓡) (A : 𝓡 → ℝ) : Prop where
  symbol : Symbol f A
  apply {x} : x ∈ b.dom → F x = f (Frame.z x)

theorem Symbol.stamp (hf : Symbol f A) (b : Tile X) [Fits b] :
    Stamp (wrap b f) f A := by
  refine ⟨hf, fun {_} hx => TrigonometricField.build_apply ?_ hx⟩
  have h : (Tile.full span span_pos').Fits (fun y => f y) := by
    obtain ⟨M, hM⟩ := hf.bounded
    exact ⟨hf.reg.ofReal, M, fun y _ => ((hf.jet y).mono (hM y)).ofReal⟩
  exact h.comp (.linear Frame.z (fun _ _ => trivial) (fun _ h => Fits.z_cap h))

namespace Stamp
variable {F : TrigonometricField b}

theorem star (hf : Stamp F f A) : star F = F :=
  TrigonometricField.ext fun _ hx => by rw [TrigonometricField.star_apply, hf.apply hx]; simp

theorem periodic (hf : Stamp F f A) : F.ZPeriodic per :=
  fun _ hx hx' => by
    rw [hf.apply hx', hf.apply hx, map_add, map_smul, Frame.z_ez, smul_eq_mul, mul_one,
      hf.symbol.periodic _]

theorem norm_le (hf : Stamp F f A) {M : ℝ} (h : ∀ x, A x ≤ M) : ‖F‖ ≤ M := by
  refine TrigonometricField.norm_le fun x hx => ?_
  rw [hf.apply hx]
  simpa using (hf.symbol.jet (Frame.z x)).norm.trans (h _)

theorem germ (hf : Stamp F f A) {x} (hx : x ∈ b.dom) :
    F =ᶠ[𝓝 x] (fun y => (f (Frame.z y) : 𝓒)) :=
  mem_of_superset (b.isOpen.mem_nhds hx) fun _ => hf.apply

theorem jet (hf : Stamp F f A) {x} (hx : x ∈ b.dom) :
    JetBound (Frame.z ⁻¹' cap) F x (A (Frame.z x)) := by
  have := b.model
  have := b.finite
  refine ((hf.symbol.jet _).ofReal.comp ?_).congr (hf.germ hx)
  refine (PositiveOrderJetBound.id ?_ (Subset.refl _)).clm Frame.z (fun _ => id)
  exact show ‖Frame.z (0 : X)‖ ≤ span by rw [map_zero, norm_zero]; exact span_pos'.le

theorem pd_apply (hf : Stamp F f A) (v : X) {x} (hx : x ∈ b.dom) :
    TrigonometricField.pd v F x = dirDerivWithin univ (Frame.z v) f (Frame.z x) := by
  have := b.model
  have := b.finite
  have h : RegularAt Frame.z x := RegularAt.id.clm _
  have k := (hf.symbol.jet (Frame.z x)).reg
  rw [TrigonometricField.pd_apply _ _ hx, dirDerivWithin_univ,
    (hf.germ hx).fderiv_eq, ← dirDerivWithin_univ,
    k.ofReal.cdr.dirDerivWithin_after h.cdr,
      k.cdr.dirDerivWithin_ofReal, dirDerivWithin_univ (f := Frame.z),
    ContinuousLinearMap.fderiv]

theorem dz (hf : Stamp F f A) :
    Stamp (TrigonometricField.dz F) (dirDerivWithin univ 1 f) (fun x => A x / span) :=
  ⟨hf.symbol.dx, fun hx => by rw [hf.pd_apply _ hx, Frame.z_ez]⟩

theorem pd_eq_zero (hf : Stamp F f A) {v} (hv : Frame.z v = 0) : TrigonometricField.pd v F = 0 :=
  TrigonometricField.ext fun _ hx => by rw [hf.pd_apply _ hx, hv,
    dirDerivWithin_zero_dir, TrigonometricField.zero_apply]; simp

theorem dt (hf : Stamp F f A) : TrigonometricField.dt F = 0 :=
  hf.pd_eq_zero Frame.z_et

end Stamp

/-! ## Surface fields -/

variable [Props] (b) [Fits b]

theorem stamp_R : Stamp (surface b).R r (fun x => ‖r x‖) :=
  symbol_r.stamp b

theorem stamp_Z : Stamp (surface b).Z z (fun _ => span) :=
  symbol_z.stamp b

theorem stamp_nr : Stamp (surface b).nr nr (fun _ => 1) :=
  symbol_nr.stamp b

theorem stamp_nz : Stamp (surface b).nz nz (fun _ => 1) :=
  symbol_nz.stamp b

theorem stamp_ri : Stamp (ri b) (fun x => (r x)⁻¹) (fun x => ‖r x‖⁻¹) :=
  symbol_ri.stamp b

theorem stamp_gi : Stamp (gi b) (fun x => (g x)⁻¹) (fun _ => 1) :=
  symbol_gi.stamp b

theorem stamp_ddZ :
    Stamp (TrigonometricField.dz (TrigonometricField.dz (surface b).Z))
      (dirDerivWithin univ 1 (dirDerivWithin univ 1 z)) (fun x => ‖r x‖ / span ^ 2) :=
  ⟨symbol_ddz, (stamp_Z b).dz.dz.apply⟩

theorem stamp_g :
    Stamp ((surface b).g TrigonometricField.dz 0) g (fun _ => 1) := by
  refine ⟨symbol_g, fun {x} hx => ?_⟩
  simp only [Wall.g, Wall.er, Wall.ez, zero_mul, add_zero,
    TrigonometricField.sub_apply, TrigonometricField.mul_apply,
    (stamp_nr b).apply hx, (stamp_nz b).apply hx, (stamp_Z b).dz.apply hx, (stamp_R b).dz.apply hx,
    g, map_sub, map_mul]

theorem surface_R_mul_ri : (surface b).R * ri b = 1 :=
  TrigonometricField.ext fun _ hx => by
    rw [TrigonometricField.mul_apply, (stamp_R b).apply hx, (stamp_ri b).apply hx,
      ← map_mul, mul_inv_cancel₀ (r_pos _).ne', map_one, TrigonometricField.one_apply]

theorem surface_g_mul_gi : (surface b).g TrigonometricField.dz 0 * gi b = 1 :=
  TrigonometricField.ext fun _ hx => by
    rw [TrigonometricField.mul_apply, (stamp_g b).apply hx, (stamp_gi b).apply hx,
      ← map_mul, mul_inv_cancel₀ (g_pos _).ne', map_one, TrigonometricField.one_apply]

theorem surface_arclength :
    TrigonometricField.dz (surface b).R ^ 2 + TrigonometricField.dz (surface b).Z ^ 2 =
      algebraMap 𝓡 (TrigonometricField b) (c ^ 2) :=
  TrigonometricField.ext fun _ hx => by
    rw [TrigonometricField.add_apply, TrigonometricField.pow_apply,
      TrigonometricField.pow_apply, (stamp_R b).dz.apply hx,
      (stamp_Z b).dz.apply hx, ← map_pow, ← map_pow, ← map_add, arclength,
      TrigonometricField.algebraMap_apply]

theorem norm_surface_R : ‖(surface b).R‖ ≤ span :=
  (stamp_R b).norm_le r_le

theorem norm_surface_Z : ‖(surface b).Z‖ ≤ span :=
  (stamp_Z b).norm_le fun _ => le_rfl

theorem norm_surface_nr : ‖(surface b).nr‖ ≤ 1 :=
  (stamp_nr b).norm_le fun _ => le_rfl

theorem norm_surface_nz : ‖(surface b).nz‖ ≤ 1 :=
  (stamp_nz b).norm_le fun _ => le_rfl

theorem norm_surface_dR : ‖TrigonometricField.dz (surface b).R‖ ≤ 1 :=
  (stamp_R b).dz.norm_le fun _ => (div_le_one span_pos').mpr (r_le _)

theorem norm_surface_dZ : ‖TrigonometricField.dz (surface b).Z‖ ≤ 1 :=
  (stamp_Z b).dz.norm_le fun _ => (div_self span_pos'.ne').le

theorem norm_surface_dnr : ‖TrigonometricField.dz (surface b).nr‖ ≤ 1 / span :=
  (stamp_nr b).dz.norm_le fun _ => le_rfl

theorem norm_surface_dnz : ‖TrigonometricField.dz (surface b).nz‖ ≤ 1 / span :=
  (stamp_nz b).dz.norm_le fun _ => le_rfl

theorem norm_ri : ‖ri b‖ ≤ 1 :=
  (stamp_ri b).norm_le fun _ => inv_le_one_of_one_le₀ (one_le_r _)

theorem norm_gi : ‖gi b‖ ≤ 1 :=
  (stamp_gi b).norm_le fun _ => le_rfl

theorem norm_surface_g : ‖(surface b).g TrigonometricField.dz 0‖ ≤ 1 :=
  (stamp_g b).norm_le fun _ => le_rfl

theorem norm_surface_gSlope : ‖(surface b).gSlope TrigonometricField.dz‖ ≤ 1 / span :=
  um_sub (um_mul_left (norm_surface_nr b) (norm_surface_dnz b))
    (um_mul_left (norm_surface_nz b) (norm_surface_dnr b))

/-! ## Packet versions -/

section
omit [Props] [Params] [Fits b]

theorem wall_R : (wall b).R = Pack.single 0 (surface b).R := rfl
theorem wall_Z : (wall b).Z = Pack.single 0 (surface b).Z := rfl
theorem wall_nr : (wall b).nr = Pack.single 0 (surface b).nr := rfl
theorem wall_nz : (wall b).nz = Pack.single 0 (surface b).nz := rfl

theorem wall_g : (wall b).g Packet.dz 0 = Pack.single 0 ((surface b).g TrigonometricField.dz 0) := by
  simp only [Wall.g, Wall.er, Wall.ez, zero_mul, add_zero, wall_R, wall_Z, wall_nr, wall_nz,
    Packet.dz, TrigonometricField.dz, Packet.pd_single,
      Pack.single_mul_single, add_zero, Pack.single_sub]

end

theorem wall_R_mul_ri : (wall b).R * riPkt b = 1 := by
  rw [wall_R, riPkt, Pack.single_mul_single, add_zero, surface_R_mul_ri]
  rfl

theorem wall_g_mul_gi : (wall b).g Packet.dz 0 * giPkt b = 1 := by
  rw [wall_g, giPkt, Pack.single_mul_single, add_zero, surface_g_mul_gi]
  rfl

theorem wall_arclength :
    Packet.dz (wall b).R ^ 2 + Packet.dz (wall b).Z ^ 2 =
      algebraMap 𝓡 (Packet b) (c ^ 2) := by
  rw [wall_R, wall_Z, Packet.pd_single, Packet.pd_single, sq, sq, Pack.single_mul_single,
    Pack.single_mul_single, add_zero, ← Pack.single_add, ← sq, ← sq, surface_arclength]
  rfl

/-! ## Fits instances -/

instance fits_base (τ : Tile 𝓡) : Fits (τ.prod zTile) where
  z_cap hv := le_trans hv.2
    ((inv_le_one_of_one_le₀ (show 1 ≤ ‖K‖ by
      rw [norm_cpowN, Real.one_le_exp_iff]; norm_num [Ex.K])).trans one_le_span)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

instance fits_prod (d : Tile Y) : Fits (b.prod d) where
  z_cap {v} hv := Fits.z_cap (x := v.1) hv.1

end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
