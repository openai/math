module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Canon


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField MovingDomain PressureFeedback PortEnvironment Set Ports
open VorticityClearance SupplementaryPaths
open Matrix Geo Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

set_option autoImplicit false
variable [Scale]

/-!
## At the entry and exit stages
-/

lemma vert_det (B : AsymptoticMatrix3) (h : ∀ i, i ≠ 2 → ∀ v, (B *ᵥ v) i = v i) :
    B *ᵥ asymptoticUnitVec 2 = B.det • asymptoticUnitVec 2 := by
  rw [mulVec_asymptoticUnitVec]
  have row i (hi : i ≠ 2) j : B i j = asymptoticUnitVec j i := by
    simpa only [mulVec_asymptoticUnitVec, transpose_apply] using h i hi (asymptoticUnitVec j)
  ext i
  change B i 2 = _
  fin_cases i <;> simp [det_fin_three, row, asymptoticUnitVec]

lemma horiz_det (F : AsymptoticMatrix3) (h : ∀ v, (F *ᵥ v) 2 = v 2) : F.det = Geo.wedge F 2 := by
  have row j : F 2 j = asymptoticUnitVec j 2 := by
    simpa only [mulVec_asymptoticUnitVec, transpose_apply] using h (asymptoticUnitVec j)
  simp [Geo.wedge, det_fin_three, asymptoticUnitVec, row, cross_apply, mul_comm]

lemma horizontal_apply (F : AsymptoticMatrix3) {v : AsymptoticVector3} (h : v 2 = 0) :
    ‖F *ᵥ v‖ ≤ ‖F * H‖ * ‖v‖ := by
  apply (norm_vec_split F v).trans
  rw [h]; trop []

lemma sub_one_smul (b : 𝓡) (v : AsymptoticVector3) : (b - 1) • v = b • v - v := by
  rw [sub_smul, one_smul]

variable [p : Params]
variable {x : AsymptoticVector3}

section

wvariable HarmonicTransfer.Material.Farm

/-- A horizontal stage shift. -/
structure Slide (M : Chart) : Prop extends Wake.Shift M Wake.fee where
  flat : ∀ x ∈ room, M x 2 = x 2

namespace Slide

variable {M : Chart} (h : Slide M)
include h

lemma step (hx : x ∈ room) : ‖M x - x‖ ≤ Wake.fee := (h.jet _ hx).norm

wvariable YardLaws in
lemma z (hx : x ∈ room) (v) : (jac M x *ᵥ v) 2 = v 2 :=
  (h.reg.regAt (room_open.isOpen.mem_nhds hx)).jacobianWithin_fixed
    (mem_of_superset (room_open.isOpen.mem_nhds hx) h.flat) v

wvariable HarmonicTransfer.FarApart

/-- The fine horizontal aperture at any vertical aperture down from
the large canonical one. -/
lemma write (hx : x ∈ room) {z} (hz : z ≤ smoke) :
    JetBound (WindingPlacement.window fineX z) (M - id) x (boost (-0.008)) := by
  refine ((h.jet _ hx).mono_set ?_).mono (by tfast)
  intro v hv
  have e := hv.2.trans hz
  exact ⟨by rw [norm_asymptoticVector3]; trop [hv.1, e], e⟩

wvariable YardLaws

lemma bias (hx : x ∈ room) {j} (hj : j ≠ 2) :
    ‖jac M x *ᵥ asymptoticUnitVec j - asymptoticUnitVec j‖ ≤ canon_fee := by
  have r := norm_rod (show 0 < (rate 485)⁻¹ by tfast)
  have m : rod (rate 485)⁻¹ • asymptoticUnitVec j ∈ lineDirs slim :=
    ⟨by rw [norm_smul, norm_asymptoticUnitVec, r, mul_one],
      by simp [asymptoticUnitVec, hj.symm]; tfast⟩
  have a := ((h.jet x hx).dirDerivWithin_of_smul_mem (rod_ne _) m).norm
  rw [r, show M - id = (fun x => M x - x) from rfl,
    (h.reg.regAt (room_open.isOpen.mem_nhds hx)).cdr.dirDerivWithin_sub RegularAt.id.cdr,
      dirDerivWithin_id_univ] at a
  rw [jac, jacobianWithin_mulVec]
  exact a.trans (by tfast)

lemma heads (hx : x ∈ room) (F : AsymptoticMatrix3) :
    ‖(F * jac M x - F) * H‖ ≤ canon_fee * ‖F * H‖ := by
  rw [← mul_sub_one]
  refine norm_columns_H.mpr fun j hj => ?_
  rw [← mulVec_mulVec, sub_mulVec, one_mulVec]
  apply (horizontal_apply F (by rw [Pi.sub_apply, h.z hx, sub_self])).trans
  trop [h.bias hx hj]

lemma flat_price (hx : x ∈ room) (F : AsymptoticMatrix3) :
    ‖F * jac M x * H‖ ≤ ‖F * H‖ := by
  have e := h.heads hx F
  rw [sub_mul] at e
  trop [e]

lemma bill (hx : x ∈ room) : ‖jac M x * H‖ ≤ 1 := by
  have e := h.flat_price hx 1
  rw [one_mul, one_mul] at e
  exact e.trans (by trop [])

lemma density (hx : x ∈ room) : ‖(jac M x).det - 1‖ ≤ canon_fee := by
  nth_rw 1 [← det_one (n := Fin 3)]
  rw [horiz_det _ (h.z hx), horiz_det 1 (by simp), ← Pi.sub_apply]
  apply (norm_le_pi_norm _ _).trans ((cross_change ..).trans _)
  have e := h.heads hx 1
  rw [one_mul, one_mul] at e
  trop [h.bill hx, e]

lemma unit (hx : x ∈ room) : ‖(jac M x).det‖ = 1 := by trop [h.density hx]

lemma near (k : ∀ x ∈ room, ‖edge (jac M x)‖ ≤ boost 0.74) :
    Near M where
  reg := h.reg
  jet _ hx := h.write hx (by tfast)
  axial := h.flat
  shoulder _ hx _ hj := (h.bias hx hj).trans (by tfast)
  density _ hx := (h.density hx).trans (by tfast)
  shear x hx := by
    rw [norm_split, norm_column_V]
    exact max_le ((h.bill hx).trans (by tfast)) (k _ hx)

end Slide

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall
  CoupledStages.StageGeometry Playbill.FinalID Cleared

/-- Choices of the warp stage at a particular time.
M goes stage-to-material. N goes material-to-stage.
B goes stage-to-old-material; it preserves vertical lines. -/
structure Stage (σ : Angle) (t : 𝓡) where
  M : Chart
  N : Chart
  B : Chart
  day : t ∈ J
  fly : Wake.Fly (prev σ) (canon σ) t M N B

wvariable Warped in
lemma stage (σ) {t} (ht : t ∈ J) : Nonempty (Stage σ t) := by
  obtain ⟨M, N, B, h⟩ := (Warped.bill σ).stage t ht
  exact ⟨M, N, B, ht, h⟩

namespace Stage

variable {σ : Angle} {t : 𝓡} (f : Stage σ t)

lemma here : Slide f.M := ⟨f.fly.material, f.fly.horizontal⟩

lemma there : Slide f.N := ⟨f.fly.undo, fun x hx =>
  (f.here.flat _ (f.fly.undo.maps hx)).symm.trans (by rw [f.fly.inv.2 hx])⟩

lemma surj : SurjOn f.M room room := f.fly.inv.2.surjOn f.there.maps

abbrev b (x) := (jac f.M x).det

wvariable YardLaws

lemma shear (hx : x ∈ room) : (asymptoticUnitVec 2 - edge (jac f.M x) : AsymptoticVector3) 2 = 0 := by
  rw [edge, Pi.sub_apply, f.here.z hx, sub_self]

wvariable Accepted Bonded

/-- Vertical derivative of the stage warp equation. Both motions volume preserving,
so the vertical derivative of B is given by `b`. -/
lemma fiber (hx : x ∈ room) :
    MovingDomain.frame (canon σ) (t, f.M x) *ᵥ edge (jac f.M x) =
      f.b x • edge (MovingDomain.frame (prev σ) (t, f.B x)) := by
  have nx := room_open.isOpen.mem_nhds hx
  have y : (t, f.M x) ∈ rearLot := ⟨f.day, f.here.maps hx⟩
  have z : (t, f.B x) ∈ rearLot := ⟨f.day, f.fly.before.maps hx⟩
  have e : MovingDomain.freeze (canon σ) t ∘ f.M =ᶠ[𝓝 x] MovingDomain.freeze (prev σ) t ∘ f.B :=
    mem_of_superset nx (fun x => f.fly.position x)
  have g : MovingDomain.frame (canon σ) (t, f.M x) * jac f.M x =
      MovingDomain.frame (prev σ) (t, f.B x) * jac f.B x := by
    have d := jacobianWithin_congr e
    rw [jacobianWithin_comp ((canon_move σ).regAt y).freeze.diff
        (f.here.reg.regAt nx).diff,
      jacobianWithin_comp ((prev_move σ).regAt z).freeze.diff
        (f.fly.before.reg.regAt nx).diff] at d
    exact d
  have eDet := congrArg det g
  rw [det_mul, det_mul, (canon_move σ).vol _ y, (prev_move σ).vol _ z,
    one_mul, one_mul] at eDet
  have v := vert_det (jac f.B x) fun i hi =>
    (f.fly.before.reg.regAt nx).jacobianWithin_fixed
      (mem_of_superset nx fun _ hx => f.fly.vertical _ hx _ hi)
  rw [edge, mulVec_mulVec, g, ← mulVec_mulVec, v, ← eDet, mulVec_smul]

wvariable HarmonicTransfer.FarApart Depth₁ Final.Premium in
lemma warp (hx : x ∈ room) {y} (hy : y ∈ room) {c} (h : Hop t y (f.B x) c) :
    ‖MovingDomain.frame (canon σ) (t, f.M x) *ᵥ edge (jac f.M x)
      - f.b x • edge (MovingDomain.frame (prev σ) (t, y))‖ ≤ big 491 * c * depthProfile t ^ 2 := by
  rw [f.fiber hx, ← smul_sub, norm_smul, f.here.unit hx, one_mul]
  exact (h.read σ f.day hy).2

end Stage

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ YardLaws Final.Premium
wvariable Accepted Bonded Warped Manifest

/-- Entry stage: `warp` and a special shear price give material comparison,
with multiplicative discrepancy from the stage warp. -/
lemma edge_launch (σ) (hx : x ∈ room) :
    ∃ b : 𝓡, ‖b‖ = 1 ∧ ‖b - 1‖ ≤ canon_fee ∧
      ‖edge (MovingDomain.frame (canon σ) (t1.launch, x)) -
        b • edge (MovingDomain.frame (prev σ) (t1.launch, x))‖ ≤
        boost 0.738 / depthProfile t1.launch := by
  obtain ⟨f⟩ := stage σ launch_J
  obtain ⟨x, hx', rfl⟩ := f.surj hx
  refine ⟨_, f.here.unit hx', f.here.density hx', ?_⟩
  let t := t1.launch
  have dmax : depthProfile t = boost 0.29 := launch_depth
  obtain ⟨a, b, c⟩ := f.fly.entry rfl _ hx'
  rw [← jacobianWithin_mulVec] at c
  have edgeCost : ‖edge (jac f.M x)‖ ≤ boost 0.737 := c
  have hop : Hop t (f.M x) (f.B x) (rate 494 / depthProfile t) := by
    refine ⟨by trop [dmax], by trop [dmax], ?_, ?_⟩
    · rw [← sub_sub_sub_cancel_right _ _ x]; trop [a, b, dmax]
    · rw [Pi.sub_apply, f.here.flat _ hx']
      exact (norm_le_pi_norm (f.B x - x) 2).trans (b.trans (by trop [dmax]))
  have w := f.warp hx' (f.here.maps hx') hop
  let F := MovingDomain.frame (canon σ) (t, f.M x)
  have u : ‖F * H‖ ≤ _ := (canon_leaf σ f.day (f.here.maps hx')).head
  rw [edge, ← sub_add_sub_cancel _ (F *ᵥ edge (jac f.M x)), ← mulVec_sub]
  trop [horizontal_apply F (f.shear hx'), w, u, edgeCost, dmax]

end

section

/-!
## Sweeping the vertical edge through the day

Crucially we transport at **fixed material labels**, not following
the warp coordinate choice (a graph coordinate) through time.
The initial defect then keeps a static multiplicative factor from
the entry warp; propagation need not price the derivative of this
factor. Meanwhile the column forcing pays cheaply by the incident
wind comparison, even at large depth.

This is a variation-of-constants calculation. We use the sharp
mean value theorem on the pulled-back defect; no integration
needed.
-/

variable {s t : 𝓡}

/-- Transfer from s to t at fixed material label. -/
def shuttle (Y : Pose) (x : AsymptoticVector3) (s t : 𝓡) := roll Y x t * (roll Y x s)⁻¹

wvariable Depth₁ in
lemma depthProfile_between (h : depthProfile t ≤ depthProfile s) {u} (hu : u ∈ uIcc s t) :
    depthProfile u ≤ depthProfile s ∧ depthProfile t ≤ depthProfile u := by
  rcases mem_uIcc.mp hu with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨Depth₁.anti _ a, Depth₁.anti _ b⟩
  · exact ⟨(Depth₁.anti _ a).trans h, h.trans (Depth₁.anti _ b)⟩

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall

/-- One trail through J. -/
structure Trail (Y : Pose) (x b : AsymptoticVector3) : Prop where
  leaf : ∀ t ∈ J, Leaf Y b (t, x)
  reg : RegularOn (roll Y x) J

wvariable HarmonicTransfer.Material.Farm in
lemma rear_roll_reg {Y : Pose} (m : MovingDomain.Move rearLot Y) (hx : x ∈ room) :
    RegularOn (roll Y x) J :=
  m.reg_frame.comp (RegularOn.id.prod (.const x)) fun _ ht => ⟨ht, hx⟩

namespace Trail

variable {Y : Pose} {b : AsymptoticVector3} (h : Trail Y x b)
local notation "F" => roll Y x

include h

lemma unit (ht : t ∈ J) : IsUnit (F t).det := (h.leaf _ ht).unit

lemma frame_rate (ht : t ∈ J) : HasRegularDerivAlongAt t 1 F (strain Y (t, x) * F t) := by
  have k := h.leaf _ ht
  refine ((k.reg.frame.cdat (1, 0)).comp (f := fun u => (u, x))
    (HasRegularDerivAlongAt.id.prod (.const x))).of_eq ?_
  exact (MovingDomain.dot_frame k.reg).trans k.mate.symm

lemma edge_reg : RegularOn (fun u => edge (F u)) J := h.reg.mulVec (.const _)

lemma edge_rate (ht : t ∈ J) :
    HasRegularDerivAlongAt t 1 (fun u => edge (F u)) (strain Y (t, x) *ᵥ edge (F t)) :=
  ((h.frame_rate ht).mulVec (.const _)).of_eq (by rw [mulVec_zero, add_zero, edge, mulVec_mulVec])

lemma shuttle_frame (hs : s ∈ J) : shuttle Y x s t * F s = F t := by
  rw [shuttle, mul_assoc, nonsing_inv_mul _ (h.unit hs), mul_one]

lemma back (hs : s ∈ J) :
    HasRegularDerivAlongAt s 1 (fun u => shuttle Y x u t) (-(shuttle Y x s t * strain Y (s, x))) := by
  have v := (h.leaf _ hs).dot_inv.comp (f := fun u => (u, x))
    (HasRegularDerivAlongAt.id.prod (.const x))
  refine ((HasRegularDerivAlongAt.const (F t)).matMul v).of_eq ?_
  rw [zero_mul, zero_add, mul_neg, ← mul_assoc]; rfl

wvariable HarmonicTransfer.FarApart

/-- If v follows the Euler frame ODE with forcing, v at target is bounded by
initial data and forcing, each shuttled to target. -/
lemma transfer (hs : s ∈ J) (ht : t ∈ J) {v : 𝓡 → AsymptoticVector3} (r : RegularOn v J) {A : ℝ}
    (start : ‖shuttle Y x s t *ᵥ v s‖ ≤ A)
    (source : ∀ u ∈ uIcc s t,
      ‖shuttle Y x u t *ᵥ (dirDerivWithin univ 1 v u - strain Y (u, x) *ᵥ v u)‖ ≤ A) :
    ‖v t‖ ≤ A := by
  let e u := shuttle Y x u t *ᵥ v u
  have i : RegularOn (fun u => (F u)⁻¹) J :=
    h.reg.matInv (fun _ hu => (h.unit hu).ne_zero)
  have l : RegularOn e J := ((RegularOn.const (F t)).matMul i).mulVec r
  have sub := ord_J.uIcc_subset hs ht
  have diff : ‖e t - e s‖ ≤ ‖t - s‖ * A := by
    refine (l.mono sub).ni.norm_sub_le' (fun u hu => ?_) source
    have n := open_J.isOpen.mem_nhds (sub hu)
    apply HasDerivAt.hasDerivWithinAt
    apply HasRegularDerivAlongAt.hasDerivAt
    refine ((h.back (sub hu)).mulVec ((r.regAt n).cdat 1)).of_eq ?_
    rw [neg_mulVec, ← mulVec_mulVec, neg_add_eq_sub, ← mulVec_sub]
  rw [← show e t = v t by unfold e; rw [shuttle, mul_nonsing_inv _ (h.unit ht), one_mulVec]]
  change ‖e s‖ ≤ A at start
  trop [diff, start, dist_hours ht.1 hs.1]

wvariable Depth₁

lemma span (hs : s ∈ J) (ht : t ∈ J) (desc : depthProfile t ≤ depthProfile s) :
    Span F depthProfile (big 356) J s t := by
  have sub := ord_J.uIcc_subset hs ht
  refine ⟨by tfast, open_J.isOpen, h.reg, sub, dist_hours ht.1 hs.1,
    fun u hu => by trop [depthProfile_between desc hu, depthProfile_pos s],
    fun _ hu => (h.leaf _ (sub hu)).vol, fun u hu => ?_, fun u hu => ?_⟩
  · exact ((h.leaf _ (sub hu)).loom.weaken (depthProfile_pos u)
      (by tfast)).tangent (depthProfile_pos u) (by tfast)
  · rw [(h.frame_rate (sub hu)).eqn, mul_assoc, mul_nonsing_inv _ (h.unit (sub hu)), mul_one]
    exact (h.leaf _ (sub hu)).strain_size.trans (by tfast)

variable [SpanTheory]

lemma forward (hs : s ∈ J) (ht : t ∈ J) (desc : depthProfile t ≤ depthProfile s) :
    ‖shuttle Y x s t‖ ≤ big 357 * (depthProfile s / depthProfile t) :=
  (SpanTheory.forward (h.span hs ht desc)).trans (by trop [depthProfile_pos s, depthProfile_pos t])

lemma backward (hs : s ∈ J) (ht : t ∈ J) (desc : depthProfile t ≤ depthProfile s) :
    ‖shuttle Y x t s‖ ≤ big 357 * (depthProfile s / depthProfile t) ^ 2 :=
  (SpanTheory.backward (h.span hs ht desc)).trans (by trop [depthProfile_pos s, depthProfile_pos t])

end Trail

wvariable Depth₁ CoupledStages.StageGeometry Final.Premium

lemma prev_edge (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ‖edge (MovingDomain.frame (prev σ) (t, x))‖ ≤ big 361 * depthProfile t ^ 2 := by
  rw [edge, ← norm_column_V]
  have c := prev_frame σ ht hx
  rw [norm_bar (depthProfile_pos t)] at c
  trop [depthProfile_pos t, c]

wvariable HarmonicTransfer.FarApart GridOK Calendar
  Routes HarmonicTransfer.BufferedCylinder.Dates Accepted

lemma prev_face (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Face (depthProfile t) (big 350) (Geo.reel (prev σ) (t, x)) := by
  rcases le_total (big 490) (depthProfile t) with h | h
  · exact (prev_low σ ht hx h).weaken (depthProfile_pos t) (by tfast)
  refine (prev_leaf σ ht hx).loom.face ?_
  change ‖MovingDomain.frame _ _ * V‖ ≤ _
  rw [norm_column_V]
  exact (prev_edge σ ht hx).trans (by trop [depthProfile_pos t, h])

lemma prev_trail (σ) (hx : x ∈ room) :
    Trail (prev σ) x (imprint σ x) :=
  ⟨fun _ ht => prev_leaf σ ht hx, rear_roll_reg (prev_move σ) hx⟩

wvariable YardLaws Bonded Warped Manifest

lemma canon_trail (σ) (hx : x ∈ room) :
    Trail (canon σ) x (brand σ x) :=
  ⟨fun _ ht => canon_leaf σ ht hx, rear_roll_reg (canon_move σ) hx⟩

wvariable Depth₂ Clearances Repinning.Weather NearlyInternal.ColKernelTheory SpanTheory

/-- Carry vertical comparison from entry, using `strain_close`.
On the RHS of the forced defect ODE, strain gain × vertical price leaves depth;
the forward shuttle costs another depth (over target depth). -/
lemma sweep (σ) (ht : t ∈ J) (hx : x ∈ room) :
    ∃ b : 𝓡, ‖b‖ = 1 ∧ ‖b - 1‖ ≤ canon_fee ∧
      ‖edge (MovingDomain.frame (canon σ) (t, x)) - b • edge
        (MovingDomain.frame (prev σ) (t, x))‖ ≤ boost 0.739 / depthProfile t := by
  obtain ⟨b, hb, k, entry⟩ := edge_launch σ hx
  have f := canon_trail σ hx
  have g := prev_trail σ hx
  let v u := edge (roll (canon σ) x u) - b • edge (roll (prev σ) x u)
  have r := (RegularOn.const b).smul g.edge_reg
  have dm : depthProfile t ≤ depthProfile t1.launch := (d₁_max _).trans_eq launch_depth.symm
  refine ⟨b, hb, k, f.transfer (v := v) launch_J ht (f.edge_reg.sub r) ?_ ?_⟩
  · change ‖v t1.launch‖ ≤ _ at entry
    trop [entry, f.forward launch_J ht dm, depthProfile_pos t, depthProfile_pos t1.launch]
  intro u hu
  have hz := ord_J.uIcc_subset launch_J ht hu
  unfold v
  rw [((f.edge_rate hz).sub ((g.edge_rate hz).const_smul b)).eqn, mulVec_sub (strain _ _),
    mulVec_smul, sub_sub_sub_cancel_left, ← smul_sub, ← sub_mulVec]
  have sz : ‖edge (roll (prev σ) x u)‖ ≤ _ := prev_edge σ hz hx
  trop [hb, f.forward hz ht (depthProfile_between dm hu).2, sz, strain_close σ hz hx,
    depthProfile_pos u, depthProfile_pos t, d₁_max u]

abbrev slip := boost (-0.0088)

lemma canon_slip (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Blade (depthProfile t) slip (Geo.reel (canon σ) (t, x) - Geo.reel (prev σ) (t, x)) := by
  have h := canon_hem σ ht hx
  refine ⟨h.weaken (depthProfile_pos t) (by tfast), ?_⟩
  change ‖(MovingDomain.frame (canon σ) (t, x) - MovingDomain.frame (prev σ) (t, x)) * V‖ ≤ _
  obtain ⟨b, _, k, c⟩ := sweep σ ht hx
  rw [norm_column_V, sub_mulVec]
  change ‖edge _ - edge _‖ ≤ _
  rw [← sub_add_sub_cancel _ (b • edge (MovingDomain.frame (prev σ) (t, x))), ← sub_one_smul]
  trop [k, c, prev_edge σ ht hx, depthProfile_pos t]

lemma canon_face (σ) (ht : t ∈ J) (hx : x ∈ room) :
    Face (depthProfile t) bladePrice (Geo.reel (canon σ) (t, x)) :=
  ((prev_face σ ht hx).sew (depthProfile_pos t) (by tfast) (canon_slip σ ht hx) (by tfast)).weaken
    (depthProfile_pos t) (by tfast)

lemma canon_low (σ) (ht : t ∈ J) (hx : x ∈ room) (h : big 490 ≤ depthProfile t) :
    Face (depthProfile t) deepPrice (Geo.reel (canon σ) (t, x)) :=
  ((prev_low σ ht hx h).sew (depthProfile_pos t) (by tfast) (canon_slip σ ht hx) (by tfast)).weaken
    (depthProfile_pos t) (by tfast)

wvariable Playbill.Premiered Playbill.Semiplay in
lemma canon_step {y σ τ}
    (ht : t ∈ J) (hx : x ∈ room) (hy : y ∈ room)
    (move : y - x ∈ step (vega ^ 4))
    (turn : turned ((RP.banner.theta y + τ) - (RP.banner.theta x + σ))) :
    Blade (depthProfile t) turnFee (Geo.reel (canon τ) (t, y) - Geo.reel (canon σ) (t, x)) := by
  have h := ((canon_slip τ ht hy).sub (canon_slip σ ht hx)).weaken
    (depthProfile_pos t) (show slip ≤ turnFee by tfast)
  rw [sub_sub_sub_comm] at h
  simpa only [sub_add_cancel] using h.add (prev_step ht hx hy move turn)

end

/-!
## The late anchor

A single horizontal reanchoring tames the motion throughout the rear.
We use the warp at dusk; the vertical shear of this reanchoring is
paid for by the sweep, but no regularity of the warp in *time* is
required for this step.
-/

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall
  YardLaws CoupledStages.StageGeometry Playbill.FinalID Cleared

/-- Dusk stage, normalizing the inverse by choice. -/
structure Dock (σ : Angle) extends Stage σ dusk where
  inverse : undo N = M

wvariable GridOK Calendar Warped in
lemma dock_exists (σ) : Nonempty (Dock σ) := by
  obtain ⟨f⟩ := stage σ dusk_J
  have onto : BijOn f.N room room :=
    f.fly.inv.symm.bijOn f.there.maps f.here.maps
  have inv := onto.invOn_invFunOn
  have u : EqOn (undo f.N) f.M room :=
    (inv.1.eqOn.trans f.fly.inv.2.eqOn.symm).cancel_right onto.surjOn
  have e {x} (hx : x ∈ room) := u.eventuallyEq_of_mem (room_open.isOpen.mem_nhds hx)
  refine ⟨⟨undo f.N, f.N, f.B, dusk_J,
    ⟨⟨f.here.reg.congr u, f.here.maps.congr u.symm,
      fun _ hx => (f.here.jet _ hx).congr ((e hx).sub .rfl)⟩,
      inv.symm, f.fly.undo, f.fly.before,
      fun x hx => by rw [u hx]; exact f.here.flat _ hx, f.fly.vertical,
      fun x hx => by rw [u hx]; exact f.fly.position _ hx, ?_⟩⟩, rfl⟩
  intro he x hx
  rw [u hx, MovingDomain.dirDerivWithin_congr (e hx)]
  exact f.fly.entry he x hx

namespace Dock
variable {σ : Angle} (f : Dock σ)

lemma chain (hx : x ∈ room) : jac f.N (f.M x) * jac f.M x = 1 := by
  have n := room_open.isOpen.mem_nhds hx
  have m := room_open.isOpen.mem_nhds (f.here.maps hx)
  have e := f.fly.inv.1.eqOn.eventuallyEq_of_mem n
  rw [jac, jac, ← jacobianWithin_comp (f.there.reg.regAt m).diff (f.here.reg.regAt n).diff,
    jacobianWithin_congr e, jacobianWithin_id]

lemma anchor_eq (hx : x ∈ room) (Y : Pose) (t) :
    anchored Y f.N (t, f.M x) = MovingDomain.frame Y (t, f.M x) * jac f.M x := by
  rw [anchored, inv_eq_right_inv (f.chain hx)]

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes Depth₁ Depth₂ Final.Premium Accepted Bonded

lemma edge_day (hx : x ∈ room) :
    ‖MovingDomain.frame (canon σ) (dusk, f.M x) *ᵥ edge (jac f.M x)‖ ≤ big 361 := by
  rw [f.fiber hx, norm_smul, f.here.unit hx, one_mul]
  exact (prev_edge σ dusk_J (f.fly.before.maps hx)).trans (by rw [dusk_depth, one_pow, mul_one])

wvariable HarmonicTransfer.BufferedCylinder.Dates Warped Manifest SpanTheory

/-- Late labels: depth prices, by backward shuttle. -/
lemma land (hx : x ∈ room) {t} (ht : t ∈ J) :
    ‖bar (depthProfile t) (MovingDomain.frame (canon σ) (t, f.M x) * jac f.M x)‖ ≤ big 362 := by
  have hy := f.here.maps hx
  rw [norm_bar (depthProfile_pos t)]
  apply max_le
  · have e : ‖MovingDomain.frame (canon σ) (t, f.M x) * jac f.M x * H‖ ≤ _ :=
      (f.here.flat_price hx _).trans (canon_leaf σ ht hy).head
    trop [e, depthProfile_pos t]
  have g := canon_trail σ hy
  have bridge : shuttle (canon σ) (f.M x) dusk t * MovingDomain.frame (canon σ) (dusk, f.M x) =
      MovingDomain.frame (canon σ) (t, f.M x) :=
    g.shuttle_frame dusk_J
  rw [norm_column_V, ← mulVec_mulVec, ← bridge, ← mulVec_mulVec]
  have e := f.edge_day hx
  unfold edge at e
  trop [e, depthProfile_pos t, dusk_depth, g.backward ht dusk_J
    (by rw [dusk_depth]; exact depthProfile_floor t)]

wvariable Clearances Repinning.Weather NearlyInternal.ColKernelTheory

/-- Shear price of the late label change (`M`). At dusk `sweep` bounds
the vertical column before the change, `edge_day` after it.
Invert on horizontal vectors via `tangent`. -/
lemma column (hx : x ∈ room) : ‖edge (jac f.M x)‖ ≤ boost 0.74 := by
  have hy := f.here.maps hx
  let F := MovingDomain.frame (canon σ) (dusk, f.M x)
  have w := (canon_leaf σ dusk_J hy).loom
  have bound := (w.tangent (depthProfile_pos dusk) (by tfast)).lower (by tfast) (f.shear hx)
  change _ ≤ _ * ‖F *ᵥ _‖ at bound
  rw [mulVec_sub] at bound
  obtain ⟨b, hb, _, e⟩ := sweep σ dusk_J hy
  change ‖F *ᵥ asymptoticUnitVec 2 - _‖ ≤ _ at e
  rw [norm_sub_rev] at bound
  trop [hb, e, prev_edge σ dusk_J hy, f.edge_day hx, bound, dusk_depth]

lemma canvas : Canvas f.N where
  toNear := f.there.near (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := f.surj hy
    have e := horizontal_apply (jac f.N (f.M x)) (f.shear hx)
    rw [mulVec_sub, edge, mulVec_mulVec, f.chain hx, one_mulVec] at e
    unfold edge
    trop [f.there.bill hy, e, show ‖jac f.M x *ᵥ asymptoticUnitVec 2‖ ≤ _ from f.column hx])
  onto := f.fly.inv.symm.bijOn f.there.maps f.here.maps
  nearUndo := f.inverse.symm ▸ f.here.near (fun _ => f.column)

end Dock

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
