module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.PhaseRuleAndSignalFeed
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Exposure
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
import OAI.Analysis.AsymptoticField.Pushforward
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped NormEstimates VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion.Gallery

open AsymptoticField Set Cadence
open Real (exp)
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 20000

open VR (bill scope)

/-!
## Posed views

Velocity costs may be through the exposure (offset) or the seat
(hold offsets fixed), or even taken in phase. Furnish blue exposure
views by pricing normalized frames on seats.
-/

@[expose] public section

open NonlinearStack
open MovingDomain Geo
open VV (seat)
open VR.Footage (Change)
open Filter Topology
open Tracery

variable [Scale]

section
variable {y : VR.Footage} {t : 𝓡} {x : AsymptoticVector3} {β : Ang}

lemma seat_dot (h : RegularAt y.Y (t, x, β)) :
    y.dot (t, x, β) = MovingDomain.dot (seat y β) (t, x) := by
  have r : RegularAt (seat y β) (t, x) :=
    h.comp (f := fun q : 𝓡 × AsymptoticVector3 => (q.1, q.2, β)) (by fun_prop)
  exact (h.dirDerivWithin_left 1).symm.trans (r.dirDerivWithin_left 1)

lemma seat_frame_dot (h : RegularAt y.Y (t, x, β)) :
    VR.labJac y.dot (t, x, β) = MovingDomain.frame (MovingDomain.dot (seat y β)) (t, x) := by
  refine jacobianWithin_congr ?_
  have c : Continuous (fun a : AsymptoticVector3 => (t, a, β)) := by fun_prop
  filter_upwards [(c.tendsto x).eventually h.eventually] with a ha
  exact seat_dot ha
end

/-! ### Normalized frame sizes -/

/-- One frame's receipt: only need to bill at depth-normalized rate. -/
structure Tag (F : AsymptoticMatrix3) (r P : ℝ) : Prop where
  depth : 1 ≤ r
  det : F.det = 1
  bound : ‖bar r F‖ ≤ P

namespace Tag

variable {F : AsymptoticMatrix3} {r P : ℝ} (h : Tag F r P)
include h

lemma pos : 0 < r := zero_lt_one.trans_le h.depth

lemma frame : ‖F‖ ≤ P * r ^ 2 := by
  rw [mul_comm]
  exact (Atlas.norm_unbar h.depth F).trans
    (mul_le_mul_of_nonneg_left h.bound (sq_nonneg _))

lemma horizontal (i : Fin 3) (hi : i ≠ 2) : ‖F *ᵥ asymptoticUnitVec i‖ ≤ P / r := by
  simpa [div_eq_mul_inv] using bar_mulVec_box h.pos h.bound (box_horizontal h.pos hi)

lemma vert : ‖F *ᵥ asymptoticUnitVec 2‖ ≤ P * r ^ 2 :=
  norm_matrix_le_iff_asymptoticUnitVec.mp h.frame 2

lemma inv_bar : ‖(bar r F)⁻¹‖ ≤ P ^ 2 :=
  inv_sq_le ((det_bar ..).trans h.det) h.bound

lemma inv : ‖F⁻¹‖ ≤ P ^ 2 * r :=
  (norm_inv_of_bar h.depth h.inv_bar).trans_eq (mul_comm ..)

open Matrix in
lemma row : ‖VR.axialRow F⁻¹‖ ≤ P ^ 2 / r ^ 2 := by
  have b := h.inv_bar
  rw [Atlas.norm_inv_bar h.pos, ← norm_transpose (Atlas.V * _), transpose_mul,
    Atlas.diag_T, Atlas.norm_column_V, mulVec_asymptoticUnitVec, transpose_transpose] at b
  exact (le_div_iff₀' (pow_pos h.pos 2)).mpr (max_le_iff.mp b).2

omit h in
open Matrix in
lemma of_cols (d : 1 ≤ r) (det : F.det = 1) (size : ‖F‖ ≤ P * r ^ 2)
    (col : ∀ j, j ≠ 2 → ‖F *ᵥ asymptoticUnitVec j‖ ≤ P / r) : Tag F r P := by
  refine ⟨d, det, ?_⟩
  have rp := zero_lt_one.trans_le d
  rw [Atlas.norm_bar rp]
  rw [Atlas.norm_split] at size
  apply max_le
  · rw [mul_comm]
    exact (le_div_iff₀ rp).mp (Atlas.norm_columns_H.mpr col)
  · rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (max_le_iff.mp size).2

end Tag

/-! ### Drift costs -/

variable [Params]

def Shear (F : AsymptoticMatrix3) : Prop := ∀ j, j ≠ 2 →
  ‖F *ᵥ asymptoticUnitVec j‖ * ‖VR.axialRow F⁻¹‖ ≤ bill 799

/-- Costs on all labels, read at a single pose. Nominal-depth receipt. -/
structure Rate (y : VR.Footage) (x : Pt) (r : ℝ) : Prop where
  Y : ‖y.Y x‖ ≤ VR.price
  dot : ‖MovingDomain.dot (seat y x.2.2) (x.1, x.2.1)‖ ≤ VR.price
  angle (β) : ‖y.Y (x.1, x.2.1, β) - y.Y x‖ ≤ (bill 823.1 * r)⁻¹
  speed : ‖MovingDomain.strainY (seat y x.2.2) (x.1, x.2.1)‖ ≤ bill 701
  tag : Tag (y.F x) r (bill 813)

structure Drift (y : VR.Footage) (x : Pt) (d : ℝ) : Prop where
  relative {v} : VR.FlashMove d v → ‖(y.F (x + v) - y.F x) * (y.F x)⁻¹‖ ≤ (bill 799.8)⁻¹
  step {v} : VR.FlashMove d v → ‖y.Y (x + v) - y.Y x‖ ≤ (bill 705.1)⁻¹
  cost {v} : VR.FlashMove d v → ‖y.Y (x + v) - y.Y x‖ * ‖(y.F x)⁻¹‖ ≤ (bill 799.8)⁻¹

/-- Cheap enough for the aggressive tests on passive labels. Drift in a *launch* box. -/
structure Discount (y : VR.Footage) (x : Pt) (r d : ℝ) : Prop where
  tag : Tag (y.F x) r (bill 810)
  shear : Shear (y.F x)
  drift : Drift y x d

omit [Scale] [Params] in
lemma not_vert (j : Fin 2) : j.castSucc ≠ 2 := by fin_cases j <;> decide

wvariable HarmonicTransfer.FarApart

section
variable {y : VR.Footage} {x : Pt} {r d : ℝ} (h : Rate y x r) (u : RegularAt y.Y x)
  (hi : r ≤ bill 871)
include h u hi

private lemma velocity_fee : ‖VR.labJac y.dot x‖ ≤ bill 874 := by
  have e : MovingDomain.strainY (seat y x.2.2) (x.1, x.2.1) * y.F x = VR.labJac y.dot x := by
    change (_ * (y.F x)⁻¹) * _ = _
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (by simp [h.tag.det])]
    exact (seat_frame_dot u).symm
  rw [← e]
  exact (norm_matMul_le ..).trans (by trop [hi, h.tag.depth, h.speed, h.tag.frame])

private lemma pay : y.Cost x r where
  jac := h.tag.det
  Y := h.Y
  dot := (congrArg norm (seat_dot u)).trans_le h.dot
  F := h.tag.frame.trans (by trop [hi, h.tag.depth])
  dF := (velocity_fee h u hi).trans (by tfast)
  inverse := h.tag.inv.trans (by trop [h.tag.depth])
  horizontal j := (h.tag.horizontal _ (not_vert j)).trans (by trop [h.tag.depth])
  angle := h.angle

private lemma discounted (s) (p : Discount y x r d) : VR.Flash y s x r d where
  inverse := p.tag.inv.trans (by trop [p.tag.depth])
  horizontal j := (p.tag.horizontal _ (not_vert j)).trans (by trop [p.tag.depth])
  vertical := p.tag.vert.trans (by trop [p.tag.depth])
  row := p.tag.row.trans (by trop [p.tag.depth])
  shear j := p.shear _ (not_vert j)
  dF := velocity_fee h u hi
  relative := p.drift.relative
  small := p.drift.step
  outer v _ := p.drift.cost v

end

section
variable {s : VR.Screen} {y : VR.Footage} {x : Pt} {d : ℝ}

omit [HarmonicTransfer.FarApart] in
lemma as_flash {v : Pt} {a} (hd : 1 ≤ d) (hv : Change s a v) : VR.FlashMove d v :=
  ⟨hv.time, hv.horiz, by rw [hv.vert, norm_zero]; trop [hd]⟩

/-- If no static shift even through the change, can use drift. -/
lemma Drift.movement (h : Drift y x d) (hd : 1 ≤ d)
    (core : y.u x = 0) (probe : ∀ z, y.u (VR.cycle x z) = 0)
    (base : y.H x = 1)
    (blank : ∀ v, Change s x.2.1 v → y.u (x + v) = 0 ∧ y.H (x + v) = 1) :
    y.Movement s x where
  live n := (n core).elim
  horiz := by rw [core]; rfl
  no_probe z := (probe z).trans core.symm
  u := by rw [core, norm_zero]; tfast
  H := by rw [base, norm_one]; tfast
  determinant := by rw [base, Matrix.det_one, sub_self, norm_zero]; tfast
  pay hv _ i := by
    rw [(blank _ hv).1, core, sub_self, VR.phase_eq, map_zero, Pi.zero_apply, norm_zero]
    unfold VR.sticker
    split
    · tfast
    split <;> tfast
  relative hv := by
    simp only [VR.Footage.G, (blank _ hv).2, base, inv_one, mul_one]
    exact (h.relative (as_flash hd hv)).trans (by tfast)
  small hv := h.step (as_flash hd hv)
  outer hv _ := (h.cost (as_flash hd hv)).trans (by tfast)

omit [HarmonicTransfer.FarApart] [Params] in
lemma h_zero (e : (fun p => y.u (x.1, p, x.2.2)) =ᶠ[𝓝 x.2.1] fun _ => 0) :
    y.H x = 1 := by
  rw [VR.Footage.H, VR.labJac, jacobianWithin_congr e, add_eq_left]
  ext i j
  rw [jacobianWithin_apply, dirDerivWithin_const]; rfl

end

/-! ### Exposure -/

abbrev take [Stage] (f g : Pt → AsymptoticVector3) : VR.Footage :=
  ⟨watch f, watch g⟩

omit [HarmonicTransfer.FarApart] in
lemma take_dot [Stage] {f g : Pt → AsymptoticVector3} {x}
    (p : RegularAt f (photo x)) (q : RegularAt (watch f) x) :
    (take f g).dot x = MovingDomain.dot f (photo x) :=
  (q.dirDerivWithin_left 1).symm.trans (p.dirDerivWithin_left 1)

wvariable GridOK Depth₂ Issued LongitudeLaw Drawn Zoned Master.Law WindingPlacement.ArcOK

/-- It suffices to price on seats and check the two kinds of movement (flash and static). -/
lemma view {i : ℕ} (hl : nodeF ≤ i) (hi : i ≤ nodeV) {I} {f g : Pt → AsymptoticVector3}
    (y : Feed I arena (VR.flashRate (R₂ i)) f) (u : Feed I arena (bill 875) g)
    (inj : ∀ t ∈ I, ∀ β, InjOn (fun p => watch f (t, p, β)) arena)
    (a : Audible (scope I arena) f)
    (r : ∀ x ∈ scope I arena, Rate (take f g) x (d₂ true i x.1))
    (dr : ∀ x ∈ scope I arena, x.2.1 ∉ WindingPlacement.active →
      Discount (take f g) x (d₂ true i x.1) (R₂ i))
    (move : ∀ x ∈ scope I arena, (take f g).Movement screen x) :
    VR.LookBlue screen I arena (d₂ true i) (take f g) WindingPlacement.active (R₂ i) := by
  have reg (x) (hx : x ∈ scope I arena) : RegularAt (watch f) x :=
    y.signal.reg.regAt (y.op.mem_nhds hx)
  refine {
    Y := y.signal
    tight := y.tight
    u := u.signal
    u_tight := u.tight
    depth := fun _ _ => depth_fare hl hi _
    inj := inj _
    decay := ?_
    decay_dot := ?_
    cost := fun x hx => pay (r x hx) (reg x hx) (depth_fare hl hi _).2
    movement := move
    passive := y.passive
    flash := ?_
  }
  · intro x hx j
    change VR.Decay (fun z => f (photo (VR.cycle x z)) j)
    simp_rw [photo_cycle]; exact a.1 _ (photo_mem hx) j
  · intro x hx j
    have h (z) : VR.cycle x z ∈ scope I arena := ⟨hx.1, hx.2.1, trivial⟩
    simp_rw [fun z => take_dot (g := g) (y.reg.regAt (y.op.mem_nhds (photo_mem (h z))))
      (reg _ (h z)), photo_cycle]
    exact a.2 _ (photo_mem hx) j
  · intro x hx
    have m : x ∈ scope I arena := ⟨hx.1, hx.2.1.1, trivial⟩
    exact discounted (r x m) (reg x m) (depth_fare hl hi _).2 _ (dr x m hx.2.1.2)

end

namespace Light

open MovingDomain LayerMatching Geo
open VR (FlashMove)

variable [Scale] [p : Params]
variable {i : ℕ}
local notation "D" => (R₂ i)
local notation "Z" => (Estate.S (extra i))

/-! ## Common helpers -/

@[expose] public section

omit p in
theorem axial_diff (F G : AsymptoticMatrix3) :
    ‖AsymptoticField.axial F - AsymptoticField.axial G‖ ≤ ‖F - G‖ := by
  rw [← axial_linear.map_sub]
  exact norm_axial_le _

omit p in
/-- Read speed error from frame and velocity-frame error. -/
theorem transfer (s t F G : AsymptoticMatrix3) (d : IsUnit F.det) :
    ‖s - t‖ ≤ max ‖s * F - t * G‖ (‖t‖ * ‖F - G‖) * ‖F⁻¹‖ := by
  conv_lhs => rw [← Matrix.mul_nonsing_inv_cancel_right F (s - t) d]
  apply norm_matMul_le_of_le _ le_rfl
  rw [sub_mul]
  apply um_trans' (le_max_left ..)
  rw [← mul_sub]
  exact le_max_of_le_right (norm_matMul_le ..)

wvariable GridOK Depth₂ HarmonicTransfer.FarApart

variable (hi : i ≤ nodeV)
include hi

lemma flash_size {v} (m : FlashMove D v) :
    ‖v.2.1‖ ≤ (VR.κ 0.982)⁻¹ := by
  rw [norm_asymptoticVector3]
  exact max_le m.2.1 (m.2.2.trans (by trop [launch_lo hi]))

section
wvariable Drawn

lemma flash_mem {x : AsymptoticVector3} (h : x ∈ arena) {v} (m : FlashMove D v)
    {s : 𝓡} (hs : s ∈ Icc 0 1) : x + s • v.2.1 ∈ arena := by
  apply Drawn.patch.margin h
  rw [add_sub_cancel_left]
  exact (um_smul_left (col_unit_le hs) (flash_size hi m)).trans_lt (by tfast)

lemma flash_in {x : AsymptoticVector3} (h : x ∈ arena) {v} (m : FlashMove D v) :
    x + v.2.1 ∈ arena := by simpa using flash_mem hi h m (right_mem_Icc.mpr zero_le_one)
end

end

/-!
## Paying the short piece

Through Extra. Between the depth-normalized frames, actual and
pure, `Earned` affords precision also on one time derivative by
interpolation (the rates through phases suffice on time lines).
Thus pricing even for strain and curl, besides positional costs.
-/

section

wvariable Ready

variable (hi : i ≤ nodeV)
include hi

open LayerMatching NonlinearStack

/-- Even if working through phases for spatial jets, the full time rate applies directly. -/
theorem rate_thru {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] {f : 𝓡 × AsymptoticVector3 → X}
      {q} (hq : q ∈ (extra i).dom) (r : RegularAt f q)
    {Y} (β) (e : EqOn (sample (flag false).theta β Y) f (extra i).dom) {A}
    (j : ∀ p ∈ (troupe i).S, JetBound (troupe i).dirs Y p A) :
    ‖MovingDomain.dot f q‖ ≤ A / exp (-p.S 209.5) := by
  have a := (Ready.blue hi).ok.sample_time β e hq j
  rw [MovingDomain.dot, ← r.dirDerivWithin_left, ← norm_cpowN]
  exact (a.dirDerivWithin_of_smul_mem (cpowN_pos _).ne' (by
    rw [smul_eq_mul, mul_one, mem_ofPred, norm_cpowN, (Ready.blue hi).bt])).norm

section
variable {w : Warm} (r : w.Runs) (β : Ang)
include r

omit [Ready] in
lemma move : MovingDomain.Move (extra i).dom (w.leg i β) :=
  ((r.earned hi).pose β).euler.move

omit [Ready] in
lemma close : (extra i).Close (w.leg i β) :=
  ((r.earned hi).pose β).close

lemma velocity {q} (hq : q ∈ (extra i).dom) :
    ‖MovingDomain.dot (w.leg i β) q‖ ≤ 1 / exp (-p.S 209.5) :=
  rate_thru hi hq ((move hi r β).regAt hq) β (fun _ _ => rfl)
    (fun _ => (r.earned hi).y_jet (Ready.blue hi).ok (Ready.pass hi))

end

wvariable HarmonicTransfer.FarApart GridOK Depth₂

omit [HarmonicTransfer.FarApart] [GridOK] in
lemma pure_tag {q} (hq : q ∈ (extra i).dom) :
    Tag (MovingDomain.frame (extra i).S q) (R₂ i) (bill 299) :=
  let k := (Ready.blue hi).ok
  ⟨Depth₂.gear.one_le _, k.move.vol _ hq, k.bar _ hq⟩

variable {w : Warm} (r : w.Runs) (β : Ang) {q : 𝓡 × AsymptoticVector3}
include r

local notation "Y" => (w.leg i β)

omit [Ready] in
lemma frame_cost (hq : q ∈ (extra i).dom) :
    ‖fb Y D q - fb Z D q‖ ≤ bill 808 / D :=
  ((close hi r β).frame _ hq).trans (show exp (10 ^ 70 * p.B 807) / D ≤ _ by trop [launch_lo hi])

omit [HarmonicTransfer.FarApart] [GridOK] in
lemma tag (hq : q ∈ (extra i).dom) :
    Tag (MovingDomain.frame Y q) D (bill 299) := by
  refine ⟨Depth₂.gear.one_le _, (move hi r β).vol _ hq, ?_⟩
  have e := r.earned hi
  refine (congrArg norm (e.frame β hq).symm).trans_le ?_
  exact e.f_size (Ready.blue hi).ok ⟨hq.1, hq.2, mem_univ _⟩

omit [GridOK] in
lemma speed (hq : q ∈ (extra i).dom) :
    ‖MovingDomain.strainY Y q‖ ≤ bill 305 := by
  have u := move hi r β
  have e := r.earned hi
  have a : ‖MovingDomain.dot (fb Y D) q‖ ≤ bill 299 / exp (-p.S 209.5) :=
    rate_thru hi hq ((reg_fb u.reg u.isOpen D).regAt (u.nhds hq)) β (e.frame β)
      (fun _ => e.f_jet (Ready.blue hi).ok (Ready.pass hi))
  rw [MovingDomain.dot, dirDerivWithin_fb (u.regAt hq)] at a
  rw [show MovingDomain.strainY Y = strain Y from rfl, strain_eq _ D]
  exact (norm_matMul_le_of_le a (tag hi r β hq).inv_bar).trans (by tfast)

lemma shutter (hq : q ∈ (extra i).dom) :
    ‖fb (MovingDomain.dot Y) D q - fb (MovingDomain.dot Z) D q‖ ≤ bill 809 / D := by
  have b := Ready.blue hi
  have e := r.earned hi
  have u := move hi r β
  have v := b.ok.move
  have s := reg_fb v.reg v.isOpen D
  have ru := (reg_fb u.reg u.isOpen D).regAt (u.nhds hq)
  have rv := s.regAt (v.nhds hq)
  rw [← dirDerivWithin_fb (u.regAt hq), ← dirDerivWithin_fb
    (v.regAt hq), ← ru.cdr.dirDerivWithin_sub rv.cdr]
  -- Through angles the *defect* also carries a full time jet; interpolated
  -- directly at fee/depth, using closeness in depth-normalized frames.
  have n := e.playedF.toNice.sub (b.frame.nice_aside s)
  have a : ‖MovingDomain.dot (fun q => fb Y D q - fb Z D q) q‖ ≤
      exp (10 ^ 70 * p.B 807) / D / exp (-p.S 209.5) :=
    rate_thru hi hq (ru.sub rv) β
      (fun _ h => congrArg (· - _) (e.frame β h))
      (fun _ => n.rebind (b.ok.stage (Ready.pass hi)) e.f_close)
  exact a.trans (by trop [launch_lo hi])

lemma curl (hq : q ∈ (extra i).dom) :
    ‖MovingDomain.curlY Y (MovingDomain.dot Y) q‖ ≤ bill 810 / D := by
  have z := (Ready.blue hi).ok
  rw [← sub_zero (MovingDomain.curlY _ _ _), ← z.nocurl _ hq]
  refine (axial_diff (strain Y q) (strain Z q)).trans ?_
  rw [norm_sub_rev]
  refine (transfer _ _ (fb Z D q) (fb Y D q)
    (by rw [fb, det_bar, z.move.vol _ hq]; exact isUnit_one)).trans ?_
  rw [strain_fb ((move hi r β).det _ hq), strain_fb (z.move.det _ hq),
    norm_sub_rev, norm_sub_rev (fb Z D q)]
  have a : ‖strain Y q‖ ≤ _ := speed hi r β hq
  have b : ‖(fb Z D q)⁻¹‖ ≤ _ := (pure_tag hi hq).inv_bar
  trop [a, b, launch_lo hi, frame_cost hi r β hq, shutter hi r β hq]

end

/-!
## Drift across a short buckle

Even where active. Both frame and position can be compared by the
pure movements here since we have room from depth. Along any shift
required by flash, i.e. horizontal width about −0.982, vertical
depth to −3.6 and arbitrary phases:
* movement of normalized pure frame through its width jet;
* position through the kinematic gauge box.
-/

wvariable GridOK Depth₂ HarmonicTransfer.FarApart

variable (hi : i ≤ nodeV)
include hi

lemma box {v} (m : FlashMove D v) :
    v.2.1 ∈ Geo.box D (VR.κ 0.982)⁻¹ :=
  ⟨flash_size hi m, m.2.2.trans (by trop [launch_lo hi])⟩

/-! ### Depth tick -/

omit [HarmonicTransfer.FarApart] in
lemma ceiling (t) : d₂ true i t ∈ Icc 1 D :=
  let n := hi.trans GridOK.v.lt.le
  ⟨(Depth₂.line true).one_le n t, (Depth₂.line true).ceiling n t⟩

section
wvariable Routes

lemma tick {t} (ht : t ∈ stint i) :
    D ≤ d₂ true i t * bill 299 := by
  have n := hi.trans_lt GridOK.v.lt
  have p := (ceiling hi t).1
  unfold stint at ht
  split at ht
  · rw [Depth₂.gear.step n]
    trop [p, Depth₂.gear.one_le (i + 1),
      ((Depth₂.line true).pair Routes.routes₂ n ht).1,
      GridOK.timed₂.mesh_min, GridOK.timed₂.mesh]
  · rw [Routes.routes₂.short n.le] at ht
    exact ((Depth₂.line true).toGate le_rfl n.le ht.2).trans (by trop [p])

lemma tick_tag {t} (ht : t ∈ stint i) {F} (p : Tag F D (bill 299)) :
    Tag F (d₂ true i t) (bill 810) :=
  let d := ceiling hi t
  .of_cols d.1 p.det (p.frame.trans (by trop [p.depth, d.1, tick hi ht]))
    (fun j n => (p.horizontal j n).trans (by trop [d.1, d.2]))

end

/-! ### Kinematic drift -/

wvariable Ready

abbrev gain := cpowN (0.002 * p.B 800)
abbrev fee := (VR.κ 0.001)⁻¹

lemma shift {v} (m : FlashMove D v) : gain • (0, v.2.1) ∈ (extra i).dirs := by
  rw [(Ready.blue hi).dirs, Prod.smul_mk, smul_zero]
  refine ⟨norm_zero.trans_le (Real.exp_pos _).le, ?_, ?_⟩
  · rw [map_smul, norm_smul, gain, norm_cpowN, width]
    trop [m.2.1]
  · change ‖gain • v.2.1 2‖ ≤ (Studio.ordinary D)⁻¹
    rw [norm_smul, gain, norm_cpowN]
    trop [launch_lo hi, m.2.2]

wvariable Drawn ReferenceMotion.Plate.OnScreen

omit [Room] [Stage] [Gates] [Ready] in
lemma path {t} (ht : t ∈ stint i) {x} (hx : x ∈ arena) {v} (m : FlashMove D v)
    (s : 𝓡) (hs : s ∈ Icc 0 1) :
    (t, x) + s • (0, v.2.1) ∈ (extra i).dom :=
  ⟨by simpa using! ht, arena_disk (flash_mem hi hx m hs)⟩

variable {t : 𝓡} (ht : t ∈ stint i) {x : AsymptoticVector3} (hx : x ∈ arena)
include ht hx

lemma pure_frame {v} (m : FlashMove D v) :
    ‖fb Z D (t, x + v.2.1) - fb Z D (t, x)‖ ≤ fee := by
  have b := Ready.blue hi
  have o := b.ok.move.op.isOpen
  rw [show (t, x + v.2.1) = (t, x) + (0, v.2.1) by simp]
  refine (reg_fb b.ok.move.reg o D).step o (path hi ht hx m) ?_
  intro s hs
  exact ((b.frame _ (path hi ht hx m s hs)).dirDerivWithin_of_smul_mem
    (cpowN_pos _).ne' (shift hi m)).norm.trans (by rw [norm_cpowN]; tfast)

lemma pure_position {v} (m : FlashMove D v) :
    ‖Z (t, x + v.2.1) - Z (t, x)‖ ≤ fee / D := by
  have k := (Ready.blue hi).ok.move
  rw [show (t, x + v.2.1) = (t, x) + (0, v.2.1) by simp]
  refine k.reg.step k.isOpen (path hi ht hx m) ?_
  intro s hs
  have a := path hi ht hx m s hs
  have p := pure_tag hi a
  rw [← MovingDomain.frame_mulVec (k.regAt a)]
  exact (bar_mulVec_box p.pos p.bound (box hi m)).trans (by trop [p.pos])

variable {w : Warm} (r : w.Runs) (β : Ang)
include r

lemma relative {v} (m : FlashMove D v) :
    ‖((w.footage i).F ((t, x, β) + v) - (w.footage i).F (t, x, β)) *
        ((w.footage i).F (t, x, β))⁻¹‖ ≤ (bill 799.8)⁻¹ := by
  have via (a) {y} (hy : y ∈ arena) : ‖fb (w.leg i a) D (t, y) - fb Z D (t, y)‖ ≤ fee :=
    (frame_cost hi r a (q := (t, y)) ⟨ht, arena_disk hy⟩).trans (by trop [launch_lo hi])
  have p := tag hi r β (q := (t, x)) ⟨ht, arena_disk hx⟩
  have u := um_trans' (um_trans (via (β + v.2.2) (flash_in hi hx m))
    (pure_frame hi ht hx m)) (via β hx)
  rw [show (t, x, β) + v = (t, x + v.2.1, β + v.2.2) from Prod.ext (by simp [m.1]) rfl,
    ← bar_ratio D, bar, sub_mul]
  exact (norm_matMul_le_of_le u p.inv_bar).trans (by tfast)

lemma step {v} (m : FlashMove D v) :
    ‖(w.footage i).Y ((t, x, β) + v) - (w.footage i).Y (t, x, β)‖ ≤ fee / D := by
  have via (a) {y} (hy : y ∈ arena) : ‖w.leg i a (t, y) - Z (t, y)‖ ≤ fee / D :=
    ((close hi r a).y (t, y) ⟨ht, arena_disk hy⟩).trans
      (show exp (10 ^ 70 * p.B 807) / D ^ 2 ≤ _ by trop [launch_lo hi])
  rw [show (t, x, β) + v = (t, x + v.2.1, β + v.2.2) from Prod.ext (by simp [m.1]) rfl]
  exact um_trans' (um_trans (via (β + v.2.2) (flash_in hi hx m))
    (pure_position hi ht hx m)) (via β hx)

wvariable Routes

lemma discount : Discount (w.footage i) (t, x, β) (d₂ true i t) D := by
  have p := tag hi r β (q := (t, x)) ⟨ht, arena_disk hx⟩
  refine ⟨tick_tag hi ht p, ?_, relative hi ht hx r β, ?_, ?_⟩
  · exact fun j n => (mul_le_mul (p.horizontal j n) p.row (norm_nonneg _)
      (by trop [p.depth])).trans (by trop [p.depth])
  · exact fun m => (step hi ht hx r β m).trans (by trop [p.depth])
  · exact fun m => (mul_le_mul (step hi ht hx r β m) p.inv (norm_nonneg _)
      (by trop [p.depth])).trans (by trop [p.depth])

end Light

/-! ## Extra readout -/

open NonlinearStack Tracery Nominal

namespace Light

wvariable HarmonicTransfer.FarApart GridOK Depth₂ Routes
  ReferenceMotion.Plate.OnScreen Ready Footage Recorded
variable {i : ℕ}

lemma rate (hi : i ≤ nodeV) (x) (hx : x ∈ scope (stint i) arena) :
    Rate (picture.footage i) x (d₂ true i x.1) := by
  have r := Footage.shows.spool.toRuns
  have m : (x.1, x.2.1) ∈ (extra i).dom := ⟨hx.1, arena_disk hx.2.1⟩
  have k := tick_tag hi hx.1 (tag hi r x.2.2 m)
  refine {
    Y := ((close hi r x.2.2).size _ m).trans (by tfast)
    dot := (velocity hi r x.2.2 m).trans (by tfast)
    speed := (speed hi r x.2.2 m).trans (by tfast)
    tag := ⟨k.depth, k.det, k.bound.trans (by tfast)⟩
    angle := fun β => ?_ }
  rw [norm_sub_rev]
  have d := ceiling hi x.1
  exact (Recorded.spread hi (photo x) (arena_troupe (photo_mem hx)) _).trans
    (by trop [d.1, d.2])

wvariable WindingPlacement.ArcOK Master.Law Location
  Zoned Drawn Issued LongitudeLaw QMandate PortMandate

theorem bright : Bright where
  look {i} hl hi := by
    rw [← show stint i = _ from ite_eq_left hi]
    have r := Footage.shows.spool.toRuns
    have y := extraFeed hl hi.le (r.earned hi.le).playedY.toNice (QuietWarm.leg r i hi.le)
    have d (x : Pt) (h : x ∈ scope (stint i) arena) :=
      discount hi.le h.1 h.2.1 r x.2.2
    refine view hl hi.le y (g := fun _ => 0) ?_ ?_ ?_ (rate hi.le)
      (fun x h _ => d x h) ?_
    · exact ⟨⟨Real.exp_pos _, le_rfl⟩, y.op,
        .const _, fun _ _ _ => rfl, ⟨0, _, fun _ _ => .const 0⟩, fun _ _ _ _ _ _ => rfl⟩
    · exact fun t ht β _ h _ k => (move hi.le r β).inj t ⟨ht, arena_disk h⟩ ⟨ht, arena_disk k⟩
    · have a := Recorded.warm hi.le
      exact ⟨fun _ h => a.1 _ (arena_troupe h), fun _ h => a.2 _ (arena_troupe h)⟩
    · have u (x) : (picture.footage i).H x = 1 := h_zero (.refl _ _)
      exact fun x h => (d x h).drift.movement (Depth₂.gear.one_le _) rfl
        (fun _ => rfl) (u _) (fun _ _ => ⟨rfl, u _⟩)
  price hi β q h := by
    have r := Footage.shows.spool.toRuns
    have m : q ∈ (extra _).dom := ⟨h.1, arena_disk h.2⟩
    have d := ceiling hi q.1
    exact ⟨(tick_tag hi h.1 (tag hi r β m)).bound, speed hi r β m,
      (curl hi r β m).trans (by trop [d.1, d.2])⟩

end Light

public theorem expose : WStep
    (HarmonicTransfer.FarApart GridOK Depth₂ Routes ReferenceMotion.Plate.OnScreen
    WindingPlacement.ArcOK Master.Law Location Zoned Drawn Issued LongitudeLaw
    Ready Footage Recorded QMandate PortMandate)
    (: Bright) := by
  filter_upwards
  intros
  exact Light.bright

end PressureFeedback.FinalInsertion.Gallery

end

end OAI.MathematicalPhysics.NavierStokes
