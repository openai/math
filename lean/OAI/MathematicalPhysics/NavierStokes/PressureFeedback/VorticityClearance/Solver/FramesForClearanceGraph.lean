module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Stage
import Mathlib.LinearAlgebra.Matrix.SchurComplement


open OAI.Analysis.AsymptoticField OAI.LinearAlgebra.CrossProduct
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open Geo (fb bar scale)
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

-- Common solver hypotheses.

namespace Graph

variable [Scale]

/-! ## Matrix algebra and pointwise derivatives -/

def horiz : AsymptoticMatrix3 := Matrix.diagonal ![1, 1, 0]

lemma split : horiz + vert = 1 := by
  rw [horiz, vert, Matrix.diagonal_add, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> simp [asymptoticUnitVec]

lemma horiz_mulVec (u : AsymptoticVector3) : horiz *ᵥ u = u - u 2 • asymptoticUnitVec 2 := by
  rw [show horiz = 1 - vert from eq_sub_of_add_eq split, Matrix.sub_mulVec, Matrix.one_mulVec,
    vert_mulVec]

/-- Change to depth coordinates for an operator between label spaces. -/
def coat (r : ℝ) (A : AsymptoticMatrix3) := (scale r)⁻¹ * A * scale r

lemma coat_one (r : ℝ) : coat r 1 = 1 := by
  rw [coat, mul_one, Matrix.nonsing_inv_mul _ (by simp)]

lemma coat_add (d : ℝ) (A B : AsymptoticMatrix3) : coat d (A + B) = coat d A + coat d B := by
  simp only [coat, mul_add, add_mul]

lemma coat_sub (r : ℝ) (A B : AsymptoticMatrix3) : coat r (A - B) = coat r A - coat r B := by
  simp only [coat, mul_sub, sub_mul]

lemma coat_det (r : ℝ) (A : AsymptoticMatrix3) : (coat r A).det = A.det := by
  simp [coat]

/-- Forward response and motion identity. Here Q is the slope,
F the old frame and P the material frame. -/
lemma respond {F P Q : AsymptoticMatrix3}
    (h : P * (1 - horiz * Q) = F * (1 + vert * Q))
    (hf : IsUnit F.det) {u w}
    (hu : u = F *ᵥ (vert *ᵥ w) + P *ᵥ (horiz *ᵥ w)) :
    ((1 - Q * horiz) * F⁻¹) *ᵥ u = w := by
  have inv : (F * vert + P * horiz) * (1 - Q * horiz) = F := by
    have slide : horiz * (1 - Q * horiz) = (1 - horiz * Q) * horiz := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    rw [add_mul, mul_assoc P, slide, ← mul_assoc P, h, mul_assoc F, mul_assoc F, ← mul_add]
    simp only [mul_sub, mul_one, add_mul, one_mul, ← mul_assoc]
    rw [add_comm, add_assoc, add_sub_cancel, split, mul_one]
  rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.mulVec_mulVec]
  rw [mul_eq_one_comm.mpr (by rw [← mul_assoc, inv, Matrix.mul_nonsing_inv _ hf]),
    Matrix.one_mulVec]

section

variable {f : Vec} {p : ST}

lemma dirDerivWithin_shift (hf : RegularAt f p) (v : ST) :
    dirDerivWithin univ v (fun q => q.2 + f q) p = v.2 + dirDerivWithin univ v f p := by
  have j : RegularAt (fun q => q) p := by fun_prop
  rw [j.snd.cdr.dirDerivWithin_add hf.cdr, j.cdr.dirDerivWithin_snd, dirDerivWithin_id_univ]

lemma dot_shift (hf : RegularAt f p) :
    MovingDomain.dot (fun q => q.2 + f q) p = MovingDomain.dot f p := by
  rw [MovingDomain.dot, dirDerivWithin_shift hf]
  exact zero_add _

lemma frame_project (hf : RegularAt f p) (A : AsymptoticMatrix3) :
    MovingDomain.frame (fun q => q.2 + A *ᵥ f q) p = 1 + A * MovingDomain.frame f p := by
  have i := (RegularAt.const A).mulVec hf
  rw [MovingDomain.frame_add (by fun_prop) i, MovingDomain.frame_snd]
  congr 1
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [MovingDomain.frame_mulVec i,
    dirDerivWithin_left hf, ← MovingDomain.frame_mulVec hf, Matrix.mulVec_mulVec]

end

private lemma row_split (r : ℝ) (A : AsymptoticMatrix3) :
    coat r (vert * A) = vert * coat r (A * horiz) + A 2 2 • vert := by
  have c : (scale r)⁻¹ * vert = vert * (scale r)⁻¹ := by
    rw [Geo.scale_inverse, vert, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    exact funext fun _ => mul_comm _ _
  have h : vert * (A * vert) = A 2 2 • vert := by
    rw [vert, asymptoticUnitVec, Matrix.diagonal_single, ← mul_assoc, Matrix.single_mul_mul_single,
      Matrix.smul_single, one_mul, smul_eq_mul]
  have e : vert * A = vert * (A * horiz) + A 2 2 • vert := by
    rw [← h, ← mul_add, ← mul_add, split, mul_one]
  rw [coat, e, mul_add, add_mul]
  congr 1
  · rw [← mul_assoc _ vert, c, coat]
    simp only [mul_assoc]
  · rw [Matrix.mul_smul, Matrix.smul_mul, c, mul_assoc,
      Matrix.nonsing_inv_mul _ (by simp), mul_one]

private lemma dirDerivWithin_coat (r : ℝ) (L R : AsymptoticMatrix3)
    {f : Vec} {p} (hf : RegularAt f p) (v : ST) :
    dirDerivWithin univ v (fun q => coat r (L * MovingDomain.frame f q * R)) p =
      coat r (L * MovingDomain.frame (dirDerivWithin univ v f) p * R) := by
  have k := hf.frame
  simp only [coat, ← mul_assoc]
  simp only [mul_assoc _ R _]
  rw [((RegularAt.const _).matMul k).cdr.dirDerivWithin_matMul (RegularAt.const _).cdr,
    (RegularAt.const _).cdr.dirDerivWithin_matMul k.cdr, dirDerivWithin_const,
      dirDerivWithin_const, MovingDomain.dirDerivWithin_frame hf]
  simp only [zero_mul, mul_zero, zero_add, add_zero]

/-! ## Determinant and reciprocal -/

lemma det_delta {L : MovingDomain.Sheet ST} {F : ST → AsymptoticMatrix3} {a}
    (h : MovingDomain.LineExtensionBound L (fun p => F p - 1) a) (ha : a ≤ 1) :
    MovingDomain.LineExtensionBound L (fun p => (F p).det - 1) a :=
  (((h.trace.add h.adjugate.trace).add h.det).mono (by
    simp only [Fintype.card_fin]
    trop [h.nonneg, ha])).congr fun p _ => by
      have e := det_add_three (F p - 1)
      rw [add_sub_cancel] at e
      exact e

lemma close_one_pos {x : 𝓡} (h : ‖x - 1‖ < 1) : 0 < x := by
  have : 1 - x < 1 := col_lt zero_le_one (by rwa [norm_one, norm_sub_rev])
  simpa using this

wvariable Booking
variable [HarmonicTransfer.FarApart]
variable {l : Stock}

/-- Determinant near one, through each day's prices. -/
def NearUnit (l : Stock) (Y : Film) : Prop :=
  ∀ (σ : Pitch) (h : Hour), MovingDomain.LineExtensionBound (l.day h)
    (fun p => jacdet Y σ p - 1) (waxX * sparse)

namespace NearUnit
variable (σ : Pitch) (h : Hour)
variable {Y : Film} (u : NearUnit l Y)
include u

lemma close {p} (hp : p ∈ lodge.S) : ‖jacdet Y σ p - 1‖ < 1 :=
  ((u σ ⟨p.1, hp.1⟩).bound (l.ok.day_mem hp)).trans_lt (by tfast)

lemma pos {p} (hp : p ∈ lodge.S) : 0 < jacdet Y σ p := close_one_pos (u.close σ hp)

lemma norm {p} (hp : p ∈ lodge.S) : ‖jacdet Y σ p‖ = 1 := by trop [u.close σ hp]

omit [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] in
lemma day : MovingDomain.LineExtensionBound (l.day h) (jacdet Y σ) 1 := by
  have c : MovingDomain.LineExtensionBound (l.day h).sheet (fun _ => (1 : 𝓡)) 1 :=
    (LineExtensionBound.const _ _).mono (by simp)
  simpa using ((u σ h).mono (by tfast)).add_same c

lemma reciprocal : MovingDomain.LineExtensionBound (l.day h) (fun p => (jacdet Y σ p)⁻¹) 1 := by
  refine LineExtensionBound.mk' zero_le_one
    ((u.day σ h).ni.inv fun _ hp => (u.pos σ hp.1).ne') ?_
  intro x v r
  simpa using ((u σ h).fare r).fare_inv_const (by rw [norm_one]; tfast)

end NearUnit

/-! ## Slope estimates

Even with a scaled height derivative (or time derivative), the
two anisotropic displacement charges still fit — `pocket_extra`
(uses d³ below rough rate). Thus *horizontal* columns of Q
are affordable by day differentiation, with the height entry of
these columns still getting the 1/d³.
The bottom row estimate only needs in addition Q₂₂: use the
particularly strong last charge in `Allowance`.
-/

variable {h : Hour} {f : Vec} {A : ℝ}

lemma pocket_extra (hf : Allowance l h f A) (hd : Allowance l h (MovingDomain.dot f) A) (v : Dir) :
    Pocket (l.day h).sheet (depthProfile h.t) (dirDerivWithin univ v.step f) A := by
  cases v
  · exact hd.toPocket
  · refine ⟨rough_dir.mpr hf.shift, ?_⟩
    dsimp only [Dir.step]
    simp only [dirDerivWithin_smul_dir, Pi.smul_apply]
    apply (lineExtensionBound_smul_iff _ _ (inv_ne_zero (Geo.rod_ne _))).mpr
    exact hf.vertical.mono (by
      rw [norm_inv, Geo.norm_rod (show 0 < rough from Real.exp_pos _)]
      trop [hf.full.nonneg])

omit [HarmonicTransfer.FarApart] in
lemma scaled_displacement (hf : Allowance l h f A) :
    MovingDomain.LineExtensionBound (l.day h)
      (fun p => (scale (depthProfile h.t))⁻¹ *ᵥ f p) (A / depthProfile h.t) :=
  Pocket.scaled hf.toPocket (depth_pos _)

omit [HarmonicTransfer.FarApart] in
/-- Horizontal columns after allowance for one more derivative (the
allowance comes entirely through Pocket). -/
private lemma columns (hf : Pocket (l.day h).sheet (depthProfile h.t) f A) :
    MovingDomain.LineExtensionBound (l.day h)
      (fun p => coat (depthProfile h.t) (MovingDomain.frame f p * horiz)) (waxX * A) := by
  let T := (scale (depthProfile h.t))⁻¹
  have col (p) (i) : (T * (MovingDomain.frame f p * horiz)).col i =
      T *ᵥ (MovingDomain.frame f p *ᵥ (horiz *ᵥ asymptoticUnitVec i)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      mul_assoc, asymptoticUnitVec, Matrix.mulVec_single_one]
  refine (bar_fee (F := fun p => T * (MovingDomain.frame f p * horiz)) (depth_pos h.t)).mpr
    (fun i => ?_)
  by_cases hi : i ≠ 2
  · rw [ite_eq_right hi, ← div_eq_mul_inv]
    refine ((l.folio.cdH (hf.scaled (depth_pos _)) hi).mono
      (by rw [mul_comm, mul_div_assoc])).congr ?_
    intro p hp
    have k := dayAt hf.full hp
    have e : horiz *ᵥ asymptoticUnitVec i = asymptoticUnitVec i := by
      rw [horiz_mulVec]; simp [asymptoticUnitVec, hi.symm]
    change (T * (MovingDomain.frame f p * horiz)).col i = dirDerivWithin univ _ (fun p => T *ᵥ f p) p
    rw [col, e, MovingDomain.frame_mulVec k, dirDerivWithin_left k]
  · have : i = 2 := not_not.mp hi
    subst i
    rw [ite_eq_left rfl]
    refine ((LineExtensionBound.zero _).mono
      (by trop [hf.full.nonneg])).congr fun p _ => ?_
    dsimp only
    rw [col, horiz_mulVec]
    simp [asymptoticUnitVec]

private lemma row (hf : Allowance l h f A) :
    MovingDomain.LineExtensionBound (l.day h)
      (fun p => coat (depthProfile h.t) (vert * MovingDomain.frame f p)) (waxX * A) := by
  have c : MovingDomain.LineExtensionBound (l.day h).sheet (fun _ => vert) 1 :=
    (LineExtensionBound.const _ _).mono vert_norm.le
  have j := (c.matMul (columns hf.toPocket)).add (hf.vertical.smul c)
  refine (j.mono (by trop [hf.full.nonneg])).congr ?_
  intro p hp
  exact (row_split _ _).trans (by rw [MovingDomain.frame_apply (dayAt hf.full hp)]; rfl)

/-- Horizontal columns even with extra derivative. -/
lemma tilt (hf : Allowance l h f A) (hd : Allowance l h (MovingDomain.dot f) A) (v : Dir) :
    Paid l h v (fun p => coat (depthProfile h.t) (MovingDomain.frame f p * horiz)) (waxX * A) :=
  Paid.of (columns hf.toPocket) <|
    (columns (pocket_extra hf hd v)).congr fun _ hp => by
      simpa only [one_mul] using dirDerivWithin_coat
        (depthProfile h.t) 1 horiz (dayAt hf.full hp) v.step

lemma bottom (hf : Allowance l h f A) (hd : Allowance l h (MovingDomain.dot f) A) :
    Paid l h .time (fun p => coat (depthProfile h.t) (vert * MovingDomain.frame f p)) (waxX * A) :=
  Paid.of_dot (row hf) <| (row hd).congr fun _ hp => by
    simpa only [mul_one, MovingDomain.dot] using dirDerivWithin_coat
      (depthProfile h.t) vert 1 (dayAt hf.full hp) (1, 0)

end Graph

open Graph

variable [SeparatedParameters.Params] [Scale] [HarmonicTransfer.BufferedCylinder.Day]
    [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.Material.Farm] [RP.BannerID]
    [Playbill.FinalID] [CoupledStages.StageGeometry]

/-! ## Matrices; pointwise identities -/

namespace Pose
variable (x : Pose)

/-- Spatial part of B. -/
abbrev seed (σ : Pitch) : Vec := fun p => p.2 + x.b σ p
/-- Use instead of Jacobian of M. -/
def U (σ p) := 1 - jac x.r σ p * horiz
/-- Jacobian of B. -/
def DB (σ p) := 1 + vert * jac x.r σ p
/-- Incumbent frame at B. -/
def F (σ p) := F₀ σ (x.B σ p)

/-- Response: velocity to displacement rate. -/
def R (σ p) := x.U σ p * (x.F σ p)⁻¹

def drift (f : Film) : Film := fun σ p => x.R σ p *ᵥ f σ p

/-- F normalized with depth D. -/
def K (D : ℝ) (σ p) := bar D (x.F σ p)
/-- Normalized response. -/
def T (D : ℝ) (σ p) := (scale D)⁻¹ * x.R σ p

omit [HarmonicTransfer.Material.Farm] [RP.BannerID] [Playbill.FinalID]
    [CoupledStages.StageGeometry] in
lemma m_eq (σ) : x.m σ = fun p => -horiz *ᵥ x.r σ p := by
  ext
  simp [m, b, vert_mulVec, Matrix.neg_mulVec, horiz_mulVec]

omit [HarmonicTransfer.Material.Farm] [RP.BannerID] in
lemma T_eq (D σ p) : x.T D σ p = coat D (x.U σ p) * (x.K D σ p)⁻¹ := by
  rw [coat, K, mul_assoc _ (scale _), Geo.scale_inv_bar, T, R, mul_assoc]

omit [HarmonicTransfer.Material.Farm] [RP.BannerID] in
lemma det_T (D σ p) : (x.T D σ p).det = (x.R σ p).det := by simp [T]

end Pose

open VorticityClearance renaming rate → ρ

variable [Booking] [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
    [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base] [Accepted]
    [HarmonicTransfer.FarApart]

namespace Playing

variable {l : Stock} {x : Pose} (k : Playing l x) (σ : Pitch)
include k

lemma freshG : l.folio.Fresh x.G := k.up.pull album_quotes.fresh

lemma regM : RegularOn (x.material σ) lodge.S :=
  RegularOn.id.snd.add ((l.folio.rules k.fee.m.fresh).reg σ)

lemma regG : RegularOn (x.G σ) lodge.S := (l.folio.rules k.freshG).reg σ

section Point
variable {p : ST} (hp : p ∈ lodge.S)
include hp

lemma atDisp : RegularAt (x.r σ) p :=
  ((l.folio.rules k.fee.r.fresh).reg σ).regAt (space_open.mem_nhds hp)

lemma atG : RegularAt (x.G σ) p := (k.regG σ).regAt (space_open.mem_nhds hp)

lemma atM : RegularAt (x.material σ) p := (k.regM σ).regAt (space_open.mem_nhds hp)

lemma atF : RegularAt (old σ) (x.B σ p) :=
  (l.studio.travel σ).reg.regAt (space_open.mem_nhds (k.up.maps σ hp))

lemma atShift : RegularAt (x.b σ) p :=
  ((l.folio.rules k.fee.b.fresh).reg σ).regAt (space_open.mem_nhds hp)

lemma at_seed : RegularAt (x.seed σ) p := RegularAt.id.snd.add (k.atShift σ hp)

lemma jacM : jac x.material σ p = 1 - horiz * jac x.r σ p := by
  change MovingDomain.frame (fun p => p.2 + x.m σ p) p = 1 - horiz * MovingDomain.frame (x.r σ) p
  rw [x.m_eq, frame_project (k.atDisp σ hp), neg_mul, sub_eq_add_neg]

lemma jacB : MovingDomain.frame (x.seed σ) p = x.DB σ p := by
  unfold Pose.seed
  exact frame_project (k.atDisp σ hp) vert

lemma through_B {f : Vec} (hf : RegularAt f (x.B σ p)) :
    MovingDomain.frame (f ∘ x.B σ) p = MovingDomain.frame f (x.B σ p) * x.DB σ p := by
  rw [← k.jacB σ hp]
  exact MovingDomain.frame_comp (Y := x.seed σ) hf (k.at_seed σ hp)

lemma jacG : jac x.G σ p = x.F σ p * x.DB σ p :=
  k.through_B σ hp (k.atF σ hp)

lemma detF : (x.F σ p).det = 1 :=
  ((Hotel.ready l.tall).move σ).vol _ (k.up.maps σ hp)

lemma detK (D) : (x.K D σ p).det = 1 := by rw [Pose.K, Geo.det_bar, k.detF σ hp]

lemma detM : jacdet x.material σ p = (x.U σ p).det := by
  rw [jacdet, k.jacM σ hp, Pose.U, Matrix.det_one_sub_mul_comm]

lemma detG : jacdet x.G σ p = (x.DB σ p).det := by
  rw [jacdet, k.jacG σ hp, Matrix.det_mul, k.detF σ hp, one_mul]

lemma detR : (x.R σ p).det = jacdet x.material σ p := by
  rw [Pose.R, Matrix.det_mul, Matrix.det_nonsing_inv, k.detF σ hp, Ring.inverse_one, mul_one,
    k.detM σ hp]

lemma fb_B {f : Vec} (hf : RegularAt f (x.B σ p)) (D) :
    fb (f ∘ x.B σ) D p = fb f D (x.B σ p) * coat D (x.DB σ p) := by
  rw [coat, ← mul_assoc, ← mul_assoc, fb, fb, Geo.bar_unscale, ← k.through_B σ hp hf]
  rfl

lemma fbG (D) : fb (x.G σ) D p = x.K D σ p * coat D (x.DB σ p) :=
  k.fb_B σ hp (k.atF σ hp) _

lemma dotG : velocity x.G σ p = x.oval σ p + x.F σ p *ᵥ velocity x.b σ p := by
  refine (MovingDomain.dot_comp (Y := x.seed σ) (k.atF σ hp) (k.at_seed σ hp)).trans ?_
  unfold Pose.seed
  rw [dot_shift (k.atShift σ hp)]; rfl

lemma dotMaterial_eq : velocity x.material σ p = velocity x.m σ p :=
  dot_shift (((l.folio.rules k.fee.m.fresh).reg σ).regAt (space_open.mem_nhds hp))

lemma dotMaterial : velocity x.material σ p = -(horiz *ᵥ x.w σ p) := by
  rw [k.dotMaterial_eq σ hp, velocity, x.m_eq, MovingDomain.dot, dirDerivWithin_left (k.atDisp σ hp),
    Matrix.neg_mulVec, ← (k.draw σ).rate hp]

private lemma dirDerivWithin_B {f : ST → AsymptoticMatrix3} (hf : RegularAt f (x.B σ p)) (v) :
    dirDerivWithin univ v (f ∘ x.B σ) p =
      dirDerivWithin univ v f (x.B σ p) +
      dirDerivWithin univ v (x.r σ) p 2 • dirDerivWithin univ
        (0, asymptoticUnitVec 2) f (x.B σ p) := by
  change dirDerivWithin univ v (fun q => f (x.B σ q)) p = _
  have i : RegularAt (x.B σ) p := (k.at_seed σ hp).along
  rw [hf.cdr.dirDerivWithin_after i.cdr, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir]
  have j : dirDerivWithin univ v (x.B σ) p = _ := MovingDomain.dirDerivWithin_along (k.at_seed σ hp) v
  unfold Pose.seed at j
  rw [dirDerivWithin_shift (k.atShift σ hp)] at j
  unfold Pose.b at j
  rw [dirDerivWithin_left (k.atDisp σ hp), vert_mulVec] at j
  rw [j]
  congr 1
  exact Prod.ext (by simp) rfl

end Point

lemma dot_disp : Wage l (velocity x.r) sparse := k.fee.w.congr (fun σ => (k.draw σ).rate)

/-! ## Day estimates -/

variable (h : Hour)

lemma U_error (v) : Paid l h v (fun p => coat (depthProfile h.t) (x.U σ p) - 1) (waxX * sparse) :=
  (tilt (k.fee.r.day h σ) (k.dot_disp.day h σ) v).neg.congr fun _ _ => by
    dsimp only [Pose.U, jac]
    rw [coat_sub, coat_one, sub_right_comm, sub_self, zero_sub]

lemma DB_error : Paid l h .time (fun p => coat (depthProfile h.t) (x.DB σ p) - 1) (waxX * sparse) :=
  (bottom (k.fee.r.day h σ) (k.dot_disp.day h σ)).congr fun _ _ => by
    dsimp only [Pose.DB, jac]
    rw [coat_add, coat_one, add_sub_cancel_left]

lemma uprightM : NearUnit l x.material := fun σ h =>
  (det_delta (k.U_error σ h .time).loan (by tfast)).congr fun _ hp => by
    dsimp only
    rw [k.detM σ hp.1, coat_det]

lemma uprightG : NearUnit l x.G := fun σ h =>
  (det_delta (k.DB_error σ h).loan (by tfast)).congr fun _ hp => by
    dsimp only
    rw [k.detG σ hp.1, coat_det]

/-- Through B we need to pay for differentiating the offset.
For the extra derivative applied to the vertical displacement
we still have a 1/d³, which pays for the d³ from a vertical
derivative of the old normalized frame. -/
lemma K_paid (v : Dir) : Paid l h v (x.K (depthProfile h.t) σ) (ρ 364) := by
  have c := k.up.carries h σ
  let L := fb (old σ) (depthProfile h.t)
  have s : MovingDomain.LineExtensionBound (albumLeaf.day h) L (ρ 364) := album_quotes.bar h σ
  have z : MovingDomain.LineExtensionBound (albumLeaf.day h)
    (dirDerivWithin univ (0, asymptoticUnitVec 2) L) (ρ 364 * (waxX * (depthProfile h.t) ^ 3)) :=
    albumLeaf.cdZ s
  have u : MovingDomain.LineExtensionBound (albumLeaf.day h)
    (dirDerivWithin univ v.step L) (ρ 364) := by
    cases v
    · exact (album_quotes.rate h σ).congr fun _ hp =>
        Geo.dirDerivWithin_fb ((l.studio.travel σ).reg.regAt (space_open.mem_nhds hp.1))
          (depthProfile h.t) _
    · exact rough_dir.mpr (z.mono (by trop))
  have j : MovingDomain.LineExtensionBound (l.day h) (fun p => dirDerivWithin univ v.step (x.r σ) p 2)
      (sparse / (depthProfile h.t) ^ 3) :=
        (pocket_extra (k.fee.r.day h σ) (k.dot_disp.day h σ) v).height
  refine Paid.of (c.pull s) (((c.pull u).add_same ((j.smul (c.pull z)).mono ?_)).congr ?_)
  · trop
  · let o := albumLeaf.dayOK h
    exact fun _ hp => k.dirDerivWithin_B σ hp.1
      ((s.reg o.sheet).regAt (o.open_dom.mem_nhds (c.maps hp))) _

lemma T_paid (v) : Paid l h v (x.T (depthProfile h.t) σ) (ρ 365) := by
  have c := (k.U_error σ h v).close (by tfast)
  refine ((c.matMul (k.K_paid σ h v).adjugate).mono (by tfast)).congr fun _ hp => ?_
  rw [x.T_eq, inv_of_det_one (k.detK σ hp.1 _)]

lemma fb_paid : Paid l h .time (fb (x.G σ) (depthProfile h.t)) (ρ 364) :=
  (((k.K_paid σ h .time).matMul ((k.DB_error σ h).close (by tfast))).mono
    (by rw [mul_one])).congr fun _ hp => k.fbG σ hp.1 _

lemma fb_close : MovingDomain.LineExtensionBound (l.day h)
    (fb (x.G σ) (depthProfile h.t) - fb (old σ) (depthProfile h.t)) (ρ 490)⁻¹ := by
  have j : MovingDomain.LineExtensionBound (l.day h).sheet
    (x.K (depthProfile h.t) σ - fb (old σ) (depthProfile h.t)) (ρ 364 * toll) :=
    (k.up.offset h σ).diff (album_quotes.bar h σ)
  refine ((((k.K_paid σ h .time).loan.matMul (k.DB_error σ h).loan).add j).mono
    (by trop)).congr fun _ hp => ?_
  simp only [Pi.sub_apply, k.fbG σ hp.1, mul_sub, mul_one, sub_add_sub_cancel]

lemma oval_bar : MovingDomain.LineExtensionBound (l.day h)
    (fb (x.oval σ) (depthProfile h.t)) (ρ 364) :=
  have j := (k.up.carries h σ).pull (album_quotes.rate h σ)
  ((j.matMul ((k.DB_error σ h).close (by tfast)).loan).mono (by rw [mul_one])).congr
    fun _ hp => k.fb_B σ hp.1 ((k.atF σ hp.1).cd (1, 0)) _

lemma oval_day : MovingDomain.LineExtensionBound (l.day h) (x.oval σ) (ρ 351) :=
  (k.up.carries h σ).pull (album_quotes.speed h σ)

lemma posG : MovingDomain.LineExtensionBound (l.day h) (x.G σ) (ρ 351) :=
  (k.up.carries h σ).pull (album_quotes.pos h σ)

lemma speedG : MovingDomain.LineExtensionBound (l.day h) (velocity x.G σ) (ρ 351) :=
  have z : MovingDomain.LineExtensionBound (l.day h) (fun p => x.F σ p *ᵥ velocity x.b σ p) (ρ 351) :=
    ((k.fee.dotB.day h σ).toPocket.mulVec (depth_pos _) (k.K_paid σ h .time).loan).mono
      (by trop)
  ((k.oval_day σ h).add_same z).congr fun _ hp => k.dotG σ hp.1

lemma safeG {p} (hp : p ∈ lodge.S) : Repinning.Safe p.1 (x.G σ p) :=
  (Hotel.ready l.tall).safe σ _ (k.up.maps σ hp)

/-! ## Determinant and response -/

lemma freshU : Fresh RP.banner l.ledger x.U := by
  unfold Pose.U jac
  spool [k.fee.r.fresh.motion_frame l.record]

lemma freshR : Fresh RP.banner l.ledger x.R := by
  have f : Fresh RP.banner l.ledger x.F :=
    k.up.pull (Fresh.motion_frame album_quotes.fresh albumLeaf.recd)
  change Fresh RP.banner l.ledger (fun τ p => x.U τ p * (x.F τ p)⁻¹)
  spool [k.freshU, f.mat_inv (fun τ _ hp => k.detF τ hp)]

lemma drift_fresh {f} (hf : Fresh RP.banner l.ledger f) :
    Fresh RP.banner l.ledger (x.drift f) := by
  unfold Pose.drift
  spool [k.freshR, hf]

lemma detM_fresh : Fresh RP.banner l.ledger (jacdet x.material) :=
  have v : Fresh RP.banner l.ledger (fun τ p => (x.U τ p).det) := by spool [k.freshU]
  v.congr fun τ _ hp => k.detM τ hp

lemma nonsingular {p} (hp : p ∈ lodge.S) : (x.R σ p).det ≠ 0 := by
  rw [k.detR σ hp]
  exact (k.uprightM.pos σ hp).ne'

lemma T_unit {p} (hp : p ∈ lodge.S) (D' : ℝ) : (x.T D' σ p).det ≠ 0 := by
  rw [x.det_T]; exact k.nonsingular σ hp

lemma Ti_paid : Paid l h .time (fun p => (x.T (depthProfile h.t) σ p)⁻¹) (ρ 366) :=
  let t := k.T_paid σ h .time
  let a := t.adjugate
  have det : Paid l h .time (jacdet x.material σ) (ρ 365 * (ρ 365) ^ 2) :=
    (((t.matMul a).row 0).apply 0).congr fun _ hp => by
      simp [Matrix.mul_adjugate, x.det_T, k.detR σ hp.1]
  have i := Duty.inv det (fun _ hp => (k.uprightM.pos σ hp.1).ne')
    (k.uprightM.reciprocal σ h)
  ((i.smul a).mono (by trop)).congr fun _ hp => by
    simp only [Matrix.inv_def, x.det_T, k.detR σ hp.1, Ring.inverse_eq_inv]

lemma recover {p} (hp : p ∈ lodge.S) {y z} (eq : x.R σ p *ᵥ y = z) :
    y = (x.T (depthProfile h.t) σ p)⁻¹ *ᵥ ((scale (depthProfile h.t))⁻¹ *ᵥ z) := by
  rw [← eq, Matrix.mulVec_mulVec y, ← Pose.T, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (k.T_unit σ hp _)), Matrix.one_mulVec]

end Playing

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
