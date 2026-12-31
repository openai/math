module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedLayerRegistration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.EstimateThroughOneTiltedStroke
import OAI.Analysis.AsymptoticField.Length
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Rooms

/-!
# Spin carving and triads

We extract polar spin-resolution signals (P clearance)
and check the chart triads (P and Q) for the leading
tilt script.

## Horizontal vectors

Some elementary norm arithmetic, including the fact that
pushing a horizontal vector through the frame only costs
the fee of the horizontal columns.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Bound

variable {a b : ℝ} {E : Type*} [SeminormedAddCommGroup E]

lemma prod {F : Type*} [SeminormedAddCommGroup F] {x : E} {y : F} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ * ‖y‖ ≤ a * b :=
  mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

variable [Scale]

lemma horizontal {F : AsymptoticMatrix3} {x : AsymptoticVector3}
    (h : ∀ i, i ≠ 2 → ‖F *ᵥ asymptoticUnitVec i‖ ≤ a)
    (hv : x 2 = 0) (hx : ‖x‖ ≤ b) :
    ‖F *ᵥ x‖ ≤ b * a := by
  rw [mul_comm]
  exact (Geo.Tang.upper' h hv).trans (mul_le_mul_of_nonneg_left hx
    ((norm_nonneg _).trans (h 0 (by decide))))

lemma length {F : AsymptoticMatrix3} {x : AsymptoticVector3}
    (h : ∀ i, i ≠ 2 → ‖F *ᵥ asymptoticUnitVec i‖ ≤ a)
    (hv : x 2 = 0) (hx : ‖x‖ ≤ b) :
    ‖clen (F *ᵥ x)‖ ≤ b * a := (norm_clen _).trans_le (horizontal h hv hx)

end Bound

/-!
## Extracting the two spin coefficients

Ghost → P, §§RP.c,d.

To set the strong shots:
* Take the label-space spin at one time; it is
  static at every time by the Cauchy invariant.
* The residual (second shot) component is very small. In particular
  when doing the first shot, it leaves just a tiny skew to the aperture
  solver.
* We need definite precision for variation of the coefficients across
  caps. For RP (yawed), estimate it through the zero-offset **section**
  of Ghost; we cannot do it by simply substituting the angle change
  into a coarse bound on variation.

-/

section

open NonlinearStack PolarPhase.Polar
open PolarPhase (Kit)

variable [Scale]

/-! ### Algebra -/

lemma R_vert (x : AsymptoticVector3) : R x 2 = 0 := by simp [R, dr]

namespace Carve

variable {I : Type} [Fintype I] {J : ℕ} {b : Banner I J}

/-- Dividing out dx from a Banner cap bound. -/
lemma uncap {d : ℝ} (hd : 0 < d) (h : ∀ i, d ≤ ‖b.dx i‖) (v : Banner.Z I) :
    ‖v.1‖ ≤ ‖b.cap v‖ / d :=
  (Banner.dx_lower hd h _).trans (div_le_div_of_nonneg_right (norm_fst_le (b.cap v)) hd.le)

lemma uncap_lt {d : ℝ} (hd : 0 < d) (h : ∀ i, d ≤ ‖b.dx i‖)
    {v} (hv : ‖b.cap v‖ < 1) : ‖v.1‖ < d⁻¹ := by
  rw [← one_div]
  exact (uncap hd h v).trans_lt ((div_lt_div_iff_of_pos_right hd).mpr hv)

/-! ### Algebra of ratchets -/

variable [DecidableEq I] {k : Slot J}

/-- Three ratcheted components. -/
def Rat (b : Banner I J) (k : Slot J) (w : Banner.Z I → AsymptoticVector3) :=
  ∀ i, b.Ratchet k (fun z => w z i)

lemma delay {f} {l} (h : b.Ratchet k f) (hle : k ≤ l) : b.Ratchet l f :=
  ⟨h.toNice, h.gated, fun x hx θ θ' ha =>
    h.early x hx θ θ' (fun i hi => ha i (lt_of_lt_of_le hi hle))⟩

lemma neg {f} (h : b.Ratchet k f) : b.Ratchet k (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

lemma dot {v w} (hv : Rat b k v) (hw : Rat b k w) :
    b.Ratchet k (fun z => v z ⬝ᵥ w z) := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2))

lemma skew_ratchet {v} (hv : Rat b k v) (i j) :
    b.Ratchet k (fun z => crossHat (v z) i j) := by
  simp only [crossHat, Matrix.of_apply]
  split
  · exact .const _
  split
  · exact neg (hv _)
  · exact hv _

variable [p : Params]

/-! ### Polar costs and shifts -/

/-- Polar availability around x. -/
def Lot (x : AsymptoticVector3) : Prop := Metric.ball x (price 300)⁻¹ ⊆ zone

lemma Lot.mem {x} (h : Lot x) : x ∈ zone := h (Metric.mem_ball_self (inv_pos.mpr (Real.exp_pos _)))

lemma Lot.bound {x} (hx : Lot x) {a} (ha : PolarPhase.Priced a) :
    ‖a x‖ ≤ price 291 := (ha.jet x hx.mem).norm

variable [FarApart]

lemma dot_price {x} (hx : Lot x) {a} (ha : PolarPhase.Priced a) {v : AsymptoticVector3}
    (hv : ‖v‖ ≤ price 330) : ‖a x ⬝ᵥ v‖ ≤ price 330.2 :=
  (norm_dotProduct_le ..).trans ((Bound.prod (hx.bound ha) hv).trans
    (by tfast))

section
variable [Kit]

lemma Lot.shift {x y} (hx : Lot x) {a} (ha : PolarPhase.Priced a)
    (hy : ‖y - x‖ ≤ (price 407)⁻¹) : ‖a y - a x‖ ≤ (price 406)⁻¹ := by
  refine (ha.reg.lip_of_cjet Kit.axes.zone_open ?_ (by tfast) ha.jet).trans
    ((mul_le_mul_of_nonneg_right hy (by tfast)).trans (by tfast))
  intro t ht
  exact hx (seg_ball (by rw [Metric.mem_ball, dist_eq_norm]; exact hy.trans_lt (by tfast)) ht)

lemma dot_shift {x y} (hx : Lot x) {a} (ha : PolarPhase.Priced a)
    (hy : ‖y - x‖ ≤ (price 407)⁻¹) {v w : AsymptoticVector3}
    (hw : ‖w‖ ≤ price 330) (hv : ‖w - v‖ ≤ (price 364)⁻¹) :
    ‖a y ⬝ᵥ w - a x ⬝ᵥ v‖ ≤ (price 363)⁻¹ := by
  rw [← sub_add_sub_cancel _ (a x ⬝ᵥ w), ← sub_dotProduct, ← dotProduct_sub]
  refine um_add ?_ ?_
  · exact (norm_dotProduct_le ..).trans
      ((Bound.prod (hx.shift ha hy) hw).trans (by tfast))
  · exact (norm_dotProduct_le ..).trans
      ((Bound.prod (hx.bound ha) hv).trans (by tfast))

/-! ### Carving clearance signals -/

structure Carvable (x w : AsymptoticVector3) : Prop where
  size : ‖w‖ ≤ price 330
  tilt : ‖clinker x w‖ ≤ Real.exp (-0.9 * p.B 365)

/-- After resolving in the polar frame. -/
lemma Carvable.residual {x w} (h : Carvable x w) (hx : Lot x) :
    ‖clinker x w • R x‖ ≤ (price 364.9)⁻¹ :=
  (norm_smul_le_of_le h.tilt (hx.bound Kit.axes.R_price)).trans (by tfast)

end

structure Room (b : Banner I J) : Prop where
  polar : ∀ x ∈ b.W, Lot x
  label : ∀ i, price 407 ≤ ‖b.dx i‖

omit [Fintype I] [DecidableEq I] [FarApart] in
lemma room {s} (h : PolarPhase.Surface s b)
    (hd : ∀ i, price 407 ≤ ‖b.dx i‖) : Room b :=
  ⟨fun x hx _ hy => h.annulus.zone (h.annulus.thick x hx hy), hd⟩

omit [DecidableEq I] in
lemma Room.narrow (h : Room b) {v} (hv : ‖b.cap v‖ < 1) :
    ‖v.1‖ < (price 407)⁻¹ :=
  uncap_lt (by tfast) h.label hv

lemma Room.ratchet (h : Room b) {a} (ha : PolarPhase.Priced a) : Rat b k (fun z => a z.1) := by
  intro i
  refine ⟨⟨?_, ?_, price 291, ?_⟩, (fun _ _ _ _ _ => rfl), fun _ _ _ _ _ => rfl⟩
  · exact (ha.reg.apply i).comp RegularOn.id.fst (fun z hz => (h.polar _ hz.1).mem)
  · intro j z _
    change a (z.1 + 0) i = _
    rw [add_zero]
  · intro z hz
    refine (JetBound.comp_linear (ContinuousLinearMap.fst 𝓡 AsymptoticVector3 (I → 𝓡))
      (ha.jet _ (h.polar _ hz.1).mem) ?_).apply i
    intro v hv
    apply mem_closedBall_zero_iff.mpr
    exact (uncap (by tfast) h.label v).trans
      (((div_le_div_iff_of_pos_right (by tfast)).mpr hv).trans (by tfast))

section
variable [Kit]

/-- Carve the two signals; the tiny skew residue can be handled
as is through the first aperture. -/
lemma tune (r : Room b) {w v} (hw : Rat b k w)
    (h : ∀ z ∈ b.S, Carvable z.1 (w z))
    (move : ∀ z ∈ b.S, ∀ z' ∈ b.S, ‖b.cap (z' - z)‖ < 1 → ‖z'.1 2 - z.1 2‖ < v →
      ‖w z' - w z‖ ≤ (price 364)⁻¹) : Tuning b k w v := by
  have ch : b.Ratchet k (chisel w) := dot (r.ratchet Kit.axes.dr_price) hw
  refine ⟨(fun _ hi => delay (neg (dot (r.ratchet Kit.axes.phi_price) hw)) hi),
    (fun _ hi => delay ch hi), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi m n
    have hr : Rat b k (fun z => chisel w z • R z.1) :=
      fun j => ch.mul (r.ratchet Kit.axes.R_price j)
    exact delay (skew_ratchet hr m n) hi
  · intro z hz
    rw [hammer, clapper, norm_neg]
    have hx := r.polar _ hz.1
    exact ⟨dot_price hx Kit.axes.phi_price (h z hz).size,
      dot_price hx Kit.axes.dr_price (h z hz).size⟩
  · intro z hz
    exact (norm_crossHat _).trans_le ((h z hz).residual (r.polar _ hz.1))
  · intro z _ i j hi hj
    exact crossHat_block (by rw [Pi.smul_apply, R_vert, smul_zero]) hi hj
  · intro z' hz' z hz hc hv
    have hx := r.polar _ hz.1
    have hy := (r.narrow hc).le
    have hww := move z hz z' hz' hc hv
    have hwy := (h z' hz').size
    simp only [hammer, clapper, ← neg_sub', norm_neg]
    exact ⟨dot_shift hx Kit.axes.phi_price hy hwy hww, dot_shift hx Kit.axes.dr_price hy hwy hww⟩

end

/-! ### Ghost → EP and RP -/

variable [Material.Farm]

omit [FarApart] in
theorem epRoom [CoupledStages.StageGeometry]
    [CoupledStages.HasStageBounds] : Room CoupledStages.banner :=
  room CoupledStages.HasStageBounds.surface (fun i => (CoupledStages.HasStageBounds.facts.dx i).1)

theorem rpRoom [RP.BannerID] [RP.Ink] : Room RP.banner :=
  room RP.Ink.surface (fun i => le_trans (by tfast) (RP.Ink.facts.dx i).1)

lemma within [CoupledStages.StageGeometry] [CoupledStages.HasStageBounds]
    {z z'} (hc : ‖CoupledStages.banner.cap (z' - z)‖ < 1)
    (hv : ‖z'.1 2 - z.1 2‖ < (price 423)⁻¹) :
    Geo.Ghost.Within z.1 z'.1 z.2 z'.2 := by
  refine ⟨epRoom.narrow (v := z' - z) hc, hv, ?_⟩
  rw [← CoupledStages.HasStageBounds.surface.uses.da]
  exact (norm_snd_le (CoupledStages.banner.cap (z' - z))).trans_lt hc

lemma rp_narrow [RP.BannerID] [RP.Ink] {v} (hv : ‖RP.banner.cap v‖ < 1) :
    ‖v.1‖ < (price 435)⁻¹ :=
  uncap_lt (by tfast) (fun i => (RP.Ink.facts.dx i).1) hv

end Carve

namespace Carve

open Playbill Playbill.GhostID Cadence
open Geo.Ghost (pose path)

variable [p : Params] [Material.Farm] [BufferedCylinder.Day] [BufferedCylinder.Hall]
variable [CoupledStages.StageGeometry] [RP.BannerID]
wvariable GhostID

/-- Through the zero-offset yaw section. -/
lemma axis_spin (q : Quill g) {i t} (hi : i ≤ nodeN) (ht : t ∈ (LaunchDepth.Track.screen t1) i)
    {x} (hx : x ∈ house) :
    Geo.spin (path i 0 x t) = g.spin (x,PolarPhase.EP.plan.theta x) := by
  rw [← q.cauchy hi t ht x hx]
  change _ = Geo.spin (path i (pose x - pose x) x t)
  rw [sub_self]

/-- RP uses this same spin regardless of angle. -/
lemma rp_yaw (q : Quill g) {x} (hx : x ∈ RP.banner.W) (θ) :
    g.spinP (x,θ) = g.spin (x,PolarPhase.EP.plan.theta x) := by
  rw [← PolarPhase.projectAngles_theta]
  funext j
  exact (q.rp j).early x hx θ (PolarPhase.P.plan.theta x) (fun _ h => absurd h (Nat.not_lt_zero _))

/-- Tilt and planarity of the static Ghost spin. -/
lemma ghost_spin (q : Quill g) (pays : Geo.Ghost.Price g.Y)
    (ht : (1 : 𝓡) ∈ (LaunchDepth.Track.screen t1) nodeN)
    {x} (hx : x ∈ house) (θ) :
    Carvable x (g.spin (x,θ)) ∧ g.spin (x,θ) 2 = 0 := by
  let ξ := θ - pose x
  rw [← q.cauchy le_rfl 1 ht _ hx]
  have sl := pays.slice le_rfl ξ 1 ht
  exact ⟨⟨sl.spin_size x hx, sl.tilt x hx⟩, (pays.level le_rfl ξ 1 ht x hx).1⟩

variable [FarApart] [Kit] [CoupledStages.HasStageBounds] [RP.Ink]

/-- Prepare clearance exhibitors in EP and RP. -/
lemma tuning (q : Quill g) (pays : Geo.Ghost.Price g.Y)
    (ht : (1 : 𝓡) ∈ (LaunchDepth.Track.screen t1) nodeN)
    (near : ∀ x ∈ house, ∀ y ∈ house, ‖x - y‖ ≤ (price 435)⁻¹ →
      ‖Geo.spin (path nodeN 0 x 1) - Geo.spin (path nodeN 0 y 1)‖ ≤ (price 364)⁻¹) :
    Forks where
  ep := by
    have at_z : ∀ z ∈ CoupledStages.banner.S, z.1 ∈ house :=
      fun z hz => CoupledStages.HasStageBounds.W.subset hz.1
    refine tune epRoom q.ep (fun z hz => (ghost_spin q pays ht (at_z z hz) z.2).1) ?_
    rintro ⟨x,θ⟩ hx ⟨y,φ⟩ hy hc hv
    have ax := at_z _ hx
    have ay := at_z _ hy
    rw [← q.cauchy le_rfl 1 ht _ ay, ← q.cauchy le_rfl 1 ht _ ax, norm_sub_rev]
    exact (pays.variation 1 ht x ax y ay θ φ (within (z := (x,θ)) (z' := (y,φ)) hc hv)).2
  rp := by
    have at_z : ∀ z ∈ RP.banner.S, z.1 ∈ house := fun z hz => RP.Ink.W.subset hz.1
    refine tune rpRoom q.rp (fun z hz =>
      (ghost_spin q pays ht (at_z z hz) (PolarPhase.projectZ z).2).1) ?_
    rintro ⟨x,θ⟩ hx ⟨y,φ⟩ hy hc _
    have ax := at_z _ hx
    have ay := at_z _ hy
    rw [rp_yaw q hy.1, rp_yaw q hx.1, ← axis_spin q le_rfl ht ay, ← axis_spin q le_rfl ht ax]
    exact near y ay x ax (rp_narrow (v := (y,φ) - (x,θ)) hc).le

end Carve

open ReferenceMotion Cadence

wvariable GridOK Plate.Static Days

lemma one_screen : (1 : 𝓡) ∈ (LaunchDepth.Track.screen t1) nodeN :=
  (Days.card GridOK.n.lt.le).common_subset
    (Plate.Static.exposed GridOK.n.lt.le Ports.ExposureLaw.one)

end

/-!
## Triad costumes

Tilt facts for both P and Q.
There is a simple linkage between the normalization of the
frequency (for strong shots, a multiple of the y-dual vector), the vertical
small tilt of x and the scalar strength that appears in the
single-step estimates.
-/

section

section
variable [Scale] [p : Params] [FarApart]

theorem Kindle.norm_alpha : ‖PolarPhase.P.α‖ = piScale (-3) := by
  rw [PolarPhase.P.α, norm_inv, norm_pow, PolarPhase.P.norm_B]; tfast

end

/-! ### Costumes -/

variable [Scale]

structure Guise (b c : ℝ) (α : 𝓡) (f : GramTriple) : Prop extends Tilt f b c where
  angle : f.Ω = -1
  tilt : f.x 2 = α

lemma Tilt.more {f b c} (h : Tilt f b c) {c'} (hc : c ≤ c') : Tilt f b c' :=
  { h with size := h.size.trans hc }

lemma Guise.more {f b c α} (h : Guise b c α f) {c'} (hc : c ≤ c') : Guise b c' α f :=
  ⟨h.toTilt.more hc, h.angle, h.tilt⟩

lemma guise {f : GramTriple} {b c : ℝ} {α}
    (h : f.Ω = -1) (y : f.y = asymptoticUnitVec 2) (d : f.d 2 = 0) (x : f.x 2 = α)
    (tilt : ‖α‖ = (b^3)⁻¹)
    (hx : ‖f.x‖ ≤ c) (hd : ‖f.d‖ ≤ c) (hc : 1 ≤ c) :
    Guise b c α f :=
  ⟨⟨sq_eq_one_iff.mpr (Or.inr h), y, d, x.symm ▸ tilt, max_le
    (max_le hx (show ‖f.y‖ ≤ c from y.symm ▸ (norm_asymptoticUnitVec _).trans_le hc)) hd⟩, h, x⟩

namespace Carve

open ApertureScript PolarPhase.Polar
open PolarPhase (Kit)
open PolarPhase.P (α)
variable [p : Params]

lemma axis_I (x) : (frameI x).d = D x := by
  change D x + (0:𝓡) • _ = _
  rw [zero_smul, add_zero]

lemma axis_one (x) : (frameO 0 x).d = D x := by
  simp only [frameO, Fin.val_zero, Nat.cast_zero, neg_zero]
  exact axis_I x

lemma axis_two (x) : (frameO 1 x).d = -R x := by
  change D x + ((-↑(1:Fin 3).val):𝓡) • (R x + D x) = _
  simp

variable [FarApart] [Kit]

abbrev garb := Guise (price 360) (price 300) α

lemma Lot.frame {x} (h : Lot x) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    garb (PolarPhase.P.frame c x) := by
  have rv := R_vert x
  have dv : D x 2 = 0 := rfl
  have hd := h.bound Kit.axes.D_price
  have ha : ‖PolarPhase.P.A x‖ ≤ price 291 := um_add (h.bound Kit.axes.R_price) hd
  refine guise (Kit.axes.frameP x h.mem c).1 rfl ?_ ?_
    (Kindle.norm_alpha.trans (by tfast)) ?_ ?_ (by tfast)
  · simp [GramTriple.d, PolarPhase.P.frame, PolarPhase.P.A, rv, dv]
  · simp [GramTriple.x, PolarPhase.P.frame, PolarPhase.P.A, rv, dv, Z, asymptoticUnitVec]
  · have tilt : ‖α‖ ≤ 1 := Kindle.norm_alpha.trans_le (by tfast)
    exact (um_add ha (um_smul_left tilt
      ((norm_asymptoticUnitVec _).trans_le (by tfast)))).trans (by tfast)
  · exact (um_add hd (um_smul_left hc ha)).trans (by tfast)

lemma Lot.focus {x} (h : Lot x) : garb (frameI x) := h.frame (by simp)

lemma Lot.regular {x} (h : Lot x) (i) : garb (frameO i x) := h.frame (norm_index i)

lemma Lot.shift_garb {x y} (h : Lot x) {c : 𝓡} (hc : ‖c‖ ≤ 1)
    (hy : ‖y - x‖ ≤ (price 407)⁻¹) :
    ‖PolarPhase.P.frame c y - PolarPhase.P.frame c x‖ ≤ ((price 360)^100)⁻¹ := by
  have hd := h.shift Kit.axes.D_price hy
  have ha : ‖PolarPhase.P.A y - PolarPhase.P.A x‖ ≤ (price 406)⁻¹ := by
    rw [PolarPhase.P.A, PolarPhase.P.A, add_sub_add_comm]
    exact um_add (h.shift Kit.axes.R_price hy) hd
  suffices ‖PolarPhase.P.frame c y - PolarPhase.P.frame c x‖ ≤
    (price 406)⁻¹ from this.trans (by tfast)
  refine max_le (max_le ?_ ?_) ?_
  · change ‖PolarPhase.P.A y + α • Z - (PolarPhase.P.A x + α • Z)‖ ≤ _
    rwa [add_sub_add_right_eq_sub]
  · change ‖Z - Z‖ ≤ _
    rw [sub_self, norm_zero]; tfast
  · change ‖D y + c • _ - (D x + c • _)‖ ≤ _
    rw [add_sub_add_comm, ← smul_sub]
    exact um_add hd (um_smul_left hc ha)

/-- Two-axis decomposition for clearance. -/
lemma Lot.carve {x w} (h : Lot x) (hw : w 2 = (0 : 𝓡)) :
    w + clapper x w • (frameO 0 x).d = clinker x w • R x := by
  rw [axis_one, clapper, clinker]
  obtain ⟨orient, kx, ky, kd⟩ := Kit.axes.frameE x h.mem
  have valid : (PolarPhase.E.frame x).Valid := sq_eq_one_iff.mpr (Or.inr orient)
  have vz : Z ⬝ᵥ w = 0 := by simp [Z, asymptoticUnitVec, hw]
  have e := valid.expansion w
  rw [kx, vz, zero_smul, zero_add, ky, kd, neg_dotProduct] at e
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  simpa only [PolarPhase.E.frame, GramTriple.y,
    GramTriple.d, neg_smul, smul_neg, neg_neg] using e.symm

end Carve

open ApertureScript

/-! ### Q -/

section

wvariable FarApart FinalInsertion.StationLaw

lemma q_garb (i) : Guise (ki 0.41) (small 208) ShearAmplifier.α (frameQ i) := by
  refine guise (frameQ_orientation i) rfl rfl ?_ (by tfast) ?_
    ((Kindle.norm_axis _).trans_le (by tfast)) (by tfast)
  · simp [frameQ, GramTriple.x, asymptoticUnitVec, ray_two]
  · have t : ‖ShearAmplifier.α‖ ≤ 1 := by tfast
    exact (um_add (ray_norm i).le (um_smul_left t (norm_asymptoticUnitVec _).le)).trans (by tfast)

end

/-! ### Rig certificates -/

open NonlinearStack

variable [p : Params]
variable {I : Type} [Fintype I] {J n : ℕ}

/-- Prices for the triads of a rig; includes spin carving in the only case
with clearance. -/
structure RegistrationParameters.Costumes (r : RegistrationParameters n) (B : Banner I J) (b c : ℝ) : Prop where
  factor : r.factor ≠ 0
  strength : r.score.α * r.factor = r.gain
  guises (x) : x ∈ B.W → ∀ t : Tag n, r.Uses t.cue →
    Guise b c r.score.α (r.chart t x)
  slope : ∀ j ∈ r.score.mesh.keys, ‖r.score.mesh.slope j‖ ≤ b^3
  near {z z'} : z.1 ∈ B.W → ‖B.cap (z'-z)‖ < 1 →
    ∀ t : Tag n, r.Uses t.cue → ‖r.chart t z'.1 - r.chart t z.1‖ ≤ (b^100)⁻¹
  carve : r.score.rinse → ∀ x ∈ B.W, ∀ w : AsymptoticVector3, w 2 = 0 →
    w + clapper x w • (frameO 0 x).d = clinker x w • PolarPhase.Polar.R x

variable {B : Banner I J}

open Carve

variable [Material.Farm] [FarApart] [Badge] [Lamp]

lemma meshP_slope :
    ∀ j ∈ meshP.keys, ‖meshP.slope j‖ ≤ (price 360)^3 :=
  fun j hj => (Lamp.gridP.max j hj).trans (by tfast)

section

variable [PolarPhase.Kit] {c : ℝ} (r : Carve.Room B) (hc : price 300 ≤ c)

include r hc

lemma costumesI : rigI.Costumes B (price 360) c where
  factor := one_ne_zero
  strength := mul_one _
  guises x hx t ht := by
    cases t
    · cases ht
    · cases ht
    all_goals exact (r.polar x hx).focus.more hc
  slope := meshP_slope
  near {z z'} hz hv t ht := by
    have u := (r.polar _ hz).shift_garb (c := 0) (by simp) (r.narrow hv).le
    cases t
    · cases ht
    · cases ht
    all_goals exact u
  carve h := by cases h

lemma costumesO : rigO.Costumes B (price 360) c where
  factor := one_ne_zero
  strength := mul_one _
  guises x hx t _ := by cases t <;> exact ((r.polar _ hx).regular _).more hc
  slope := meshP_slope
  near hz hv t _ := by
    cases t <;> exact (r.polar _ hz).shift_garb (norm_index _) (r.narrow hv).le
  carve _ _ hx _ := (r.polar _ hx).carve

end

wvariable FinalInsertion.StationLaw FinalInsertion.Collars

lemma costumesQ (peak) {c} (hc : small 208 ≤ c) :
    (rigQ peak).Costumes B (ki 0.41) c where
  factor := neg_ne_zero.mpr (inv_ne_zero (by tfast))
  strength := (mul_neg ShearAmplifier.α ShearAmplifier.α⁻¹).trans
    (congrArg Neg.neg (mul_inv_cancel₀ (by tfast)))
  guises _ _ t ht := by
    cases t
    · cases ht
    · cases ht
    all_goals exact (q_garb _).more hc
  slope j hj := (Lamp.gridQ.max j hj).trans (by tfast)
  near _ _ t ht := by
    cases t
    · cases ht
    · cases ht
    all_goals
      simp only [RegistrationParameters.chart, rigQ, sub_self, norm_zero]
      tfast
  carve h := by cases h

end
end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
