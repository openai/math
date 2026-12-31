module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels.Programme
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Session.Assembly
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout

import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.PlanarIsometry.Symmetry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.ReadingSnapshotsInPlayCoordinates
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField Asymptotic.Wind HarmonicTransfer BufferedCylinder Thread Set Filter
open Metric
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

/-!
## Choosing sharp addresses

The labels rescale the coordinates on the straightened material cylinder;
use the fold geometry to estimate this change of variables. In particular,
absorb the longitude-dependent horizontal scaling there, up to a constant
which we choose to get determinant one.
-/

@[expose] public section

section
variable [Scale] [Hall]

namespace Hat

/-- Tube used only for geometry, with full hall buffer. -/
def tube : Tube := ⟨Hall.R, 0, 0, 0⟩

/-- Domain of the change of variables on the straight cylinder. -/
abbrev old := tube.space

/-- Conversion constant. -/
def k := csqrt (Hall.r ^ 3)

/-- Change from old cylinder to sharp labels. -/
def shape : Fold := ⟨fun s => k * F.h s, 0, fun s => F.f s - F.f 0⟩

/-- New longitude. -/
abbrev lng := shape.f

/-- Inverse longitude. -/
def sec := Function.invFunOn lng axial

/-- The root address yielding the old placement. -/
abbrev addr : Address := ⟨shape '' old, k⁻¹, F.c ∘ sec, F.f 0⟩

end Hat

/-- The actual choice records more than just `AddressOK`. This interface
suffices to pass between old and new labels later (`Dawn`). -/
class HatLaw [Address] : Prop where
  disk : Address.disk = Hat.shape '' Hat.old
  factor {x} : x ∈ Hat.old → Address.q (Hat.shape x) = F x

namespace Hat

lemma spot {x} (hx : x ∈ old) : Spot x := ⟨hx.1, Tube.hor_le_one hx⟩

lemma h (s) : shape.h s = k * F.h s := rfl

lemma hor_eq (x) : hor (shape x) = shape.h (x 2) • hor x := by simp [shape]

lemma z_eq (x) : shape x 2 = lng (x 2) := rfl

lemma speed : shape.g = F.g := by
  funext; exact dirDerivWithin_sub_const ..

lemma lng_zero : lng 0 = 0 := sub_self _

omit [Hall] in
private lemma zero_axial : (0 : 𝓡) ∈ axial :=
  mem_axial_of_abs (by norm_num)

omit [Hall] in
lemma box {s : 𝓡} (hs : s ∈ axial) : s ∈ Fold.box Root.Z :=
  Fold.subset_box _ (axial_subset hs)

variable [p : Params] [HallOK]

lemma r3 : 0 < Hall.r ^ 3 := pow_pos HallOK.castle.size_pos _

lemma k_pos : 0 < k := csqrt_pos.mpr r3

lemma k_sq : k ^ 2 = Hall.r ^ 3 := sq_csqrt r3.le

lemma norm_k : ‖k‖ = 1 := by
  rw [k, norm_csqrt r3.le, norm_pow, Hall.r, HallOK.castle.size_norm, one_pow, Real.sqrt_one]

lemma norm_h (s) : ‖shape.h s‖ = ‖F.h s‖ := by rw [h, norm_mul, norm_k, one_mul]

lemma sub : old ⊆ domain := tube.space_sub HallOK.castle.large le_rfl

private lemma nhd {x} (hx : x ∈ old) : domain ∈ 𝓝 x :=
  mem_of_superset (tube.isOpen_space.mem_nhds hx) sub

lemma shaped : shape.Good Root.Z where
  regular_h := (RegularOn.const k).mul good.regular_h
  regular_c := RegularOn.const 0
  regular_f := good.regular_f.sub (.const _)
  h_pos z hz := mul_pos k_pos (good.h_pos z hz)
  g_pos z hz := speed.symm ▸ good.g_pos z hz
  fast z hz := speed.symm ▸ good.fast z hz
  match_norm z hz := by rw [speed, norm_h, good.match_norm z hz]
  h_jet z hz := by
    rw [norm_h]
    exact (JetBound.const_of norm_k.le).smul_one_left (good.h_jet z hz)
  g_jet z hz := by
    rw [speed]
    exact good.g_jet z hz
  c_jet z hz := JetBound.const_of (by simp)

lemma det {x} (hx : x ∈ old) : (jacobianWithin univ shape x).det = 1 := by
  rw [shaped.det, speed, h, mul_pow, k_sq, mul_assoc, ← good.det]
  rw [← Thread.J, det_jac (nhd hx), mul_inv_cancel₀ r3.ne']

lemma margin [FarApart] {x y} (hx : x ∈ old) (hy : ‖y - shape x‖ ≤ Real.exp (-p.B 270)) :
    y ∈ shape '' old := by
  have s := spot hx
  obtain ⟨z, hz, _, rfl⟩ := shaped.fill s.box s.narrow
    (hy.trans_lt ((by tfast : _ < dn (-1)).trans_le (s.h_lo.trans_eq (norm_h _).symm)))
  exact ⟨_, Tube.space_near hx hz, rfl⟩

lemma region : OpenRep (shape '' old) :=
  OpenRep.image_of_reg tube.openRep_space (shaped.reg.mono (subset_univ _)) fun _ hx =>
    bijective_fderiv_of_det (by rw [det hx]; exact one_ne_zero)

/-!
### Reparametrization in longitude

On the axis, the new label is just forward longitude minus its initial
value. It's strictly increasing here by the MVT. Its image has margin:
small perturbations of longitude can be made by small perturbations in
the axial variable (`lift`). The inverse jets use this local lift.
-/

variable {s t : 𝓡}

lemma der (s) : HasDerivAt lng (F.g s) s := by
  rw [← speed]
  exact hasDerivAt_dirDerivWithin (shaped.regular_f.regAt univ_mem).diff

lemma nonsing (hs : s ∈ axial) : Function.Bijective (fderiv 𝓡 lng s) := by
  exact bijective_fderiv_of_deriv_ne ((der s).deriv.trans_ne (good.g_pos _ (box hs)).ne')

def lift (s t) := s + shape.delta s (t - lng s)

lemma lift_spec (hs : s ∈ axial) (ht : ‖t - lng s‖ < 1) :
    lift s t ∈ axial ∧ lng (lift s t) = t := by
  constructor
  · refine mem_axial_of_near hs ?_
    rw [lift, add_sub_cancel_left]
    exact (shaped.delta_near (box hs) ht).trans_le (shaped.radius_small (box hs))
  · exact (shaped.f_delta (box hs) ht).trans (add_sub_cancel _ _)

variable [FarApart]

private lemma mvt (hs : s ∈ axial) (ht : t ∈ axial) (l : s < t) :
    lng s < lng t ∧ ‖lng t - lng s‖ ≤ dn 2 := by
  obtain ⟨u, hu, e⟩ := (shaped.regular_f.ni.mono (subset_univ _)).exists_deriv_eq
    (f' := F.g) l (fun _ _ => der _)
  have ha := axial_ordConnected.out hs ht (Ioo_subset_Icc_self hu)
  rw [← sub_pos, ← (eq_div_iff (sub_pos.mpr l).ne').mp e, norm_mul]
  have d : ‖t-s‖ ≤ 1 := by trop [norm_of_axial hs, norm_of_axial ht]
  exact ⟨mul_pos (good.g_pos _ (box ha)) (sub_pos.mpr l),
    (mul_le_of_le_one_right (norm_nonneg _) d).trans (spot (tube.space_axis ha)).speed_hi⟩

lemma sec_lng : LeftInvOn sec lng axial :=
  (show StrictMonoOn lng axial from fun _ hs _ ht l => (mvt hs ht l).1).injOn.leftInvOn_invFunOn

lemma sec_reg : RegularOn sec (lng '' axial) :=
  (shaped.regular_f.mono (subset_univ _)).leftInv axial_openRep (fun _ => nonsing) sec_lng

lemma bound (hs : s ∈ axial) : ‖lng s‖ ≤ dn 2 := by
  rcases lt_trichotomy s 0 with l | rfl | l
  · simpa [lng_zero] using (mvt hs zero_axial l).2
  · rw [lng_zero, norm_zero]; tfast
  · simpa [lng_zero] using (mvt zero_axial hs l).2

private lemma sec_jet (hs : s ∈ axial) :
    CJetOffset {v | ‖v‖ ≤ 1} sec (lng s) ‖F.g s‖⁻¹ := by
  have j := (CJetOffset.const_unit s).prod_same
    ((varJet (lng s)).sub_same (.const_unit (lng s)))
  have d := j.feed (shaped.delta_jet (box hs) (by simp))
  rw [speed] at d
  have h : CJetOffset {v | ‖v‖ ≤ 1} (lift s) (lng s) ‖F.g s‖⁻¹ :=
    ((CJetOffset.const s).mono (by positivity)).add_same d.toOffset
  apply h.congr
  filter_upwards [ball_mem_nhds (lng s) zero_lt_one] with t ht
  rw [mem_ball, dist_eq_norm] at ht
  obtain ⟨ha, e⟩ := lift_spec hs ht
  exact (congrArg sec e.symm).trans (sec_lng ha)

/-! ### Address laws -/

attribute [local instance] addr

lemma factor {x} (hx : x ∈ old) : Address.q (shape x) = F x := by
  rw [Address.q, z_eq, hor_eq, h]
  change mk3 (k⁻¹ • ((k * F.h _) • hor x) + F.c (sec _)) (_ - _ + F.f 0) = _
  rw [sec_lng hx.1, mul_smul, inv_smul_smul₀ k_pos.ne', sub_add_cancel]
  rfl

section
omit p [HallOK] [FarApart]

lemma shape_axis (s) : shape (mk3 0 s) = mk3 0 (lng s) :=
  ext_hor (by rw [hor_eq, hor_mk3, hor_mk3, smul_zero]) rfl

lemma axis : Address.axial = lng '' axial := by
  apply Subset.antisymm
  · rintro t ⟨x, hx, e⟩
    exact ⟨_, hx.1, congrArg (fun y => y 2) e⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, tube.space_axis hs, shape_axis s⟩

lemma axis_mem {x} (hx : x ∈ Address.disk) : x 2 ∈ Address.axial := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [axis]
  exact ⟨_, hy.1, rfl⟩

end

omit [FarApart] in
lemma narrow {x} (hx : x ∈ Address.disk) : ‖hor x‖ ≤ 1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hor_eq, norm_smul]
  exact ProductBound.le_one (shaped.h_small (spot hy).box) (norm_nonneg _) (spot hy).narrow

omit [FarApart] in
lemma a_norm : ‖Address.a‖ = 1 := by change ‖k⁻¹‖ = 1; rw [norm_inv, norm_k, inv_one]

lemma b_reg : RegularOn Address.b Address.axial := axis.symm ▸ good.regular_c.after sec_reg

lemma b_jet (ht : t ∈ Address.axial) : JetBound {v | ‖v‖ ≤ 1} Address.b t 1 := by
  rw [axis] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact (sec_jet hs).feed (w := F.c) (by rw [sec_lng hs]; exact good.c_jet _ (box hs))

lemma q_reg : RegularOn Address.q Address.disk := by
  have z : RegularOn (fun x : AsymptoticVector3 => x 2) Address.disk := RegularOn.id.apply 2
  exact RegOn.mk3 (((RegularOn.const _).smul (RegularOn.id.clm hor)).add
    (b_reg.comp z (fun _ => axis_mem))) (z.add (.const _))

omit [FarApart] in
/-- Univalence needed also modulo one; inherited from the actual ambient map. -/
lemma straight {x y} (hx : x ∈ old) (hy : y ∈ old) (e : Same (F x) (F y)) : x = y :=
  Thread.ambient.injective ((placed_same (sub hx) e).trans (placed (sub hy)).symm)

lemma ok : AddressOK where
  zero := ⟨_, tube.space_axis zero_axial, by rw [shape_axis, lng_zero]; simp⟩
  radial := by
    rintro _ ⟨x, hx, rfl⟩ s hs
    exact ⟨_, Tube.space_radial hx hs, ext_hor (by
      rw [hor_eq, mk3_two, hor_mk3, hor_mk3, hor_eq, smul_comm]) rfl⟩
  axis := axis_mem
  region := region
  margin := by rintro _ y ⟨x, hx, rfl⟩; exact margin hx
  bound hx := by
    rw [norm_asymptoticVector3]
    refine max_le ((narrow hx).trans (by tfast)) ?_
    obtain ⟨x, hy, rfl⟩ := hx
    exact (bound hy.1).trans (by tfast)
  narrow := narrow
  axial_margin := by
    rw [axis]
    rintro _ t ⟨s, hs, rfl⟩ ht
    exact ⟨_, lift_spec hs ht⟩
  a_pos := inv_pos.mpr k_pos
  a_norm := a_norm
  jac := by change _ * k⁻¹ ^ 2 = 1; rw [inv_pow, k_sq, mul_inv_cancel₀ r3.ne']
  b_reg := b_reg
  b_jet hs := (b_jet hs).mono_set fun _ hv => mem_closedBall_zero_iff.mp hv
  q_reg := q_reg
  image := by
    rintro _ ⟨x, hx, rfl⟩
    rw [factor hx]
    exact HallOK.castle.law.image (sub hx)
  inj := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [factor hx, factor hy]
    exact fun e => congrArg _ (straight hx hy e)

end Hat

end

/-- Sharp root label selection (early, before the nest). -/
theorem address :
    WStep (FarApart HallOK) (Address AddressOK : HatLaw) := by
  filter_upwards
  intros
  let := Hat.addr
  exact ⟨Hat.addr, Hat.ok, rfl, Hat.factor⟩

end

/-!
## Collecting the actual day of playbacks

At the head of the root playback we use the agreement with cylinder
recordings, before the loop. This allows verifying angular markers here,
in the precise normalization (for later extraction of cores).
The successful day has been selected upstream. Match also with
the actual page through the first track.
-/

section

open WindingPlacement Cadence Address Hat Session Appointment Deep JoinedLayer
open HarmonicTransfer.Material (Signed pull)

section
variable [Scale] [Hall]

/-! ### Rotation of the hat change -/

private lemma rot_shape (g : O2) (x) : shape (g.act x) = g.act (shape x) := by
  apply ext_hor
  · rw [Hat.hor_eq, O2.hor_act, O2.act_two, O2.hor_act, Hat.hor_eq, map_smul]
  · rw [O2.act_two, Hat.z_eq, O2.act_two, Hat.z_eq]

private abbrev packet := Wire.box Hat.tube

/-- Flat compact within the disk. -/
private def parcel := shape '' packet

private lemma packet_sub : packet ⊆ old := Wire.box_space Hat.tube

private lemma rot_diff (g : O2) (x v) :
    jacobianWithin univ shape (g.act x) *ᵥ g.act v = g.act (jacobianWithin univ shape x *ᵥ v) := by
  rw [jacobianWithin_mulVec, jacobianWithin_mulVec]
  exact g.dirDerivWithin_cov (Eventually.of_forall (rot_shape g)) _

variable [Params] [HallOK]

private lemma spin (x) : jacobianWithin univ shape x *ᵥ O2.spin x = O2.spin (shape x) := by
  rw [jacobianWithin_mulVec]
  exact O2.dirDerivWithin_spin_eq (shaped.reg.regAt univ_mem) (fun _ => rot_shape _ _)

private lemma parcel_compact : KSet parcel :=
  (kSet_cylinder _ _).image (shaped.reg.ni.mono (subset_univ _))

variable [Address] [HatLaw]

omit [Params] [HallOK] in
private lemma hat {x} (hx : x ∈ old) : shape x ∈ disk :=
  HatLaw.disk.symm ▸ (show _ ∈ shape '' old from ⟨_, hx, rfl⟩)

omit [Params] [HallOK] in
private lemma hat_signed {w W : AsymptoticVector3 → AsymptoticVector3} (s : Material.Signed old w)
    (e : ∀ x ∈ old, W (shape x) = jacobianWithin univ shape x *ᵥ w x) :
    Material.Signed disk W := by
  rw [HatLaw.disk]
  rintro g _ ⟨x, hx, rfl⟩
  rw [← rot_shape, e _ ((space_act g).mpr hx), e _ hx, s g x hx, Matrix.mulVec_smul, rot_diff]

/-! ### Reading through cylinder -/

/-- At the opening instant, layer and placement recorded on cylinder. -/
private structure Dawn (Y N : AsymptoticVector3 → AsymptoticVector3) (r : Raw) (w : Wire) : Prop where
  reg : RegularOn Y disk
  inj : InjOn Y disk
  pos : ∀ x ∈ old, Y (shape x) = Thread.ambient x
  read : ∀ x, r (Thread.ambient x) =
    (jacobianWithin univ Thread.ambient x *ᵥ w.raw.ω x,
     jacobianWithin univ Thread.ambient x *ᵥ w.raw.W x,
     w.raw.a x)
  small : ∀ x, x ∉ packet → w.raw x = 0 ∧ w.momentum x = 0
  n : ∀ x ∈ old, w.momentum x = 0 → N (shape x) = 0

/-- Symmetric cylinder packet. -/
private structure Marked (w : Wire) : Prop where
  tangent : Material.Signed old w.raw.W
  vort : Material.Signed old w.raw.ω
  mark : ∀ x ∈ old, w.raw.a x ≠ 0 → w.raw.W x = O2.spin x

namespace Dawn

variable {Y N : AsymptoticVector3 → AsymptoticVector3} {r : Raw} {w : Wire} (h : Dawn Y N r w)
include h

omit [Params] [HallOK] [HatLaw] in
private lemma zero (x) (nx : x ∉ packet) : r (Thread.ambient x) = 0 := by
  rw [h.read x, Raw.ω, Raw.W, Raw.a, (h.small x nx).1]
  simp

omit [Params] [HallOK] in
private lemma support : ∀ x ∈ disk, x ∉ parcel → N x = 0 ∧ r (Y x) = 0 := by
  rw [HatLaw.disk]
  rintro _ ⟨x, hx, rfl⟩ e
  have nx : x ∉ packet := fun p => e ⟨_, p, rfl⟩
  rw [h.pos _ hx]
  exact ⟨h.n _ hx (h.small x nx).2, h.zero _ nx⟩

omit [Params] [HallOK] in
private lemma cover : Function.support r ⊆ Y '' disk := by
  intro y hy
  obtain ⟨x, rfl⟩ := Thread.ambient.surjective y
  have xo : x ∈ old := packet_sub (by_contra fun nx => hy (h.zero x nx))
  exact ⟨_, hat xo, h.pos _ xo⟩

variable [AddressOK]

private lemma jac {x} (hx : x ∈ old) :
    jacobianWithin univ Thread.ambient x = jacobianWithin univ Y
      (shape x) * jacobianWithin univ shape x :=
  (jacobianWithin_congr (g := Y ∘ shape) (eventually_of_mem (Hat.tube.isOpen_space.mem_nhds hx)
    (fun _ hx => (h.pos _ hx).symm))).trans (jacobianWithin_comp
    (h.reg.regAt (View.disk_nhd (hat hx))).diff (shaped.reg.regAt univ_mem).diff)

private lemma det : ∀ x ∈ disk, (jacobianWithin univ Y x).det = 1 := by
  rw [HatLaw.disk]
  rintro _ ⟨x, hx, rfl⟩
  have d := ambient_det x
  rwa [h.jac hx, Matrix.det_mul, Hat.det hx, mul_one] at d

private lemma pull {f g : AsymptoticVector3 → AsymptoticVector3} (e : ∀ x,
    f (Thread.ambient x) = jacobianWithin univ Thread.ambient x *ᵥ g x) (x) (hx : x ∈ old) :
    Material.pull Y f (shape x) = jacobianWithin univ shape x *ᵥ g x := by
  rw [Material.pull, h.pos _ hx, e x, h.jac hx,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, inv_mul_of_det_one (h.det _ (hat hx)), Matrix.one_mul]

private lemma wpull (x) (hx : x ∈ old) :
    Material.pull Y r.W (shape x) = jacobianWithin univ shape x *ᵥ w.raw.W x :=
  h.pull (fun x => congrArg (fun p => p.2.1) (h.read x)) _ hx

private lemma straight (s : Marked w) (p : ∀ x ∈ disk,
    JetBound (closedBall 0 baseCost⁻¹) Y x baseCost) :
    Material.Straight baseCost disk Y r where
  region := AddressOK.region
  maps g := by
    rw [HatLaw.disk]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (space_act g).mpr hx, rot_shape g x⟩
  regular := h.reg
  inj := h.inj
  det := h.det
  cover := fun _ hn => h.cover (fun e => hn (congrArg (fun p => p.2.1) e))
  tangent := hat_signed s.tangent h.wpull
  vort := hat_signed s.vort (h.pull fun x => congrArg Prod.fst (h.read x))
  orient := by
    rw [HatLaw.disk]
    rintro _ ⟨x, hx, rfl⟩ a
    rw [h.pos _ hx, Raw.a, h.read _] at a
    rw [h.wpull _ hx, s.mark _ hx a, spin]
  price := fun _ hx _ => ⟨AddressOK.bound hx, p _ hx⟩

end Dawn

variable [FarApart]

variable [PhysicalTheory] [DriveTheory] [DynamicTheory] [HarmCol] [NearlyInternal.ColKernelTheory]

omit [Address] [HatLaw] [HallOK] in
private lemma marked {T : Tube} (e : old = T.space)
    {B : Booking} {K} (b : B.Good K T)
    {d : Dial} (hd : d.OK) {s : Straight} (hs : s.Good T) :
    Marked (B.launchWire K d T s) := by
  let w := B.launchWire K d T s
  have sign (g : O2) (x) : w.raw (g.act x) = Seam.act g (w.raw x) :=
    (Seam.start_sym b hd hs).view_act (Seam.start_good b hd hs) zero_phase g x
  refine ⟨fun g x _ => congrArg (fun p => p.2.1) (sign g x),
    fun g x _ => congrArg Prod.fst (sign g x), ?_⟩
  intro x hx
  have p : w.raw x = _ := (Seam.start_center b hd hs zero_phase).inside (e ▸ hx)
  change w.raw.a x ≠ 0 → w.raw.W x = _
  rw [Raw.a, Raw.W, p]
  exact b.spin hd hs x (e ▸ hx)

end

/-! ### Actual cylinder -/

section

wvariable FlightOK

private lemma rad : RTtube.R = Hat.tube.R :=
  FlightOK.radius

private lemma old_space : old = RTtube.space := by
  rw [old, Tube.space, Tube.space, rad]

wvariable FarApart Program.Percent Tip.Rigging

variable {s : Tip.Season} (hs : s.Valid)
include hs

wvariable Tip.Tuned Tip.Marked AppointmentOK

private lemma season_marked [PhysicalTheory] [DriveTheory] [DynamicTheory] [HarmCol]
    [NearlyInternal.ColKernelTheory] : Marked (seed s 0) :=
  have h := Tip.Season.tiny_bound zero_tiny
  marked old_space booked (dial_ok h) (note_good hs h)

wvariable HatLaw GridOK Routes HallOK
variable [PhysicalTheory] [DynamicTheory] [DriveTheory] [Deep.API]

private lemma morning {v : View} (g : v.Works (filmHours t1.m)) (p : Opener (film s) v)
    {σ} (tiny : ‖σ‖ < Slot.tiny) :
    Dawn (fun x => v.Y ((rootTime, σ), x)) (fun x => v.N ((rootTime, σ), x))
      (v.L (rootTime, σ)) (seed s σ) := by
  have z := scope (start_hours (i := t1.m) le_rfl) tiny
  have h := Tip.Season.tiny_bound tiny
  have w := seed_good hs h
  refine ⟨g.placement z, (g.now z).inj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [p.y tiny _ (hat hx), HatLaw.factor hx, placed (Hat.sub hx)]
    change hub false (F x + (0 : AsymptoticVector3)) = _
    rw [add_zero]
  · rw [p.layer tiny]
    exact seed_reads hs h
  · intro x nx
    have k : (seed s σ).pack x = 0 := by
      by_contra ne
      have m := w.support ne
      rw [Wire.box, rad] at m
      exact nx m
    exact ⟨congrArg Prod.fst k, congrArg (fun v => v.2.1) k⟩
  · intro x hx m
    rw [p.n tiny _ (hat hx), HatLaw.factor hx]
    change _ *ᵥ (packed (seed s σ) false (F x)).1 = 0
    rw [packed_same (Hat.sub hx) (Same.refl _)]
    simp [payload, m]

end

section

wvariable Dates

private lemma launch_le : Day.launch ≤ Day.park :=
  (Dates.launch_lt le_rfl).le

wvariable AppointmentOK

private lemma inside : HyperfiniteJoining.stage Day.launch Day.park ⊆ rtStage := by
  unfold rtStage
  rw [AppointmentOK.launch]
  exact thicken_set_mono (Icc_subset_Icc le_rfl Dates.park_lt.le)

wvariable Tock

private lemma actual {t} (ht : t ∈ ReferenceMotion.stage 0 ∩ Page.day) :
    t ∈ HyperfiniteJoining.stage Day.launch Day.park := by
  refine (mem_thicken_Icc (Real.exp_pos _) launch_le).mpr ⟨?_, ht.1.2⟩
  rw [← AppointmentOK.launch, ← Tock.launch]
  exact Fringe.rev.mpr ht.2.2

end

section
wvariable FarApart Day

private lemma front {t} (ht : t ∈ ReferenceMotion.front) :
    t ≤ Day.park ∨ ‖t - Day.park‖ < schedWidth :=
  Fringe.weaken ht (by tfast)

end

public theorem collect [PhysicalTheory] [DriveTheory] [DynamicTheory] [HarmCol]
    [NearlyInternal.ColKernelTheory] [Deep.Theory] :
    WStep (FarApart HallOK FlightOK Dates GridOK Routes Depth₁ AddressOK HatLaw
           AppointmentOK Tip.Tuned Tip.Marked DayOK Session.Archive Broadcast
           SeasonSet FromRT Program.Excursions Tock Recorded)
      (Album : Collection) := by
  filter_upwards
  intros
  have v := SeasonSet.valid
  obtain ⟨u, p, o, e⟩ := Broadcast.screen (film_runs v)
  let a : Album := ⟨parcel, u⟩
  have h {σ} (tiny : ‖σ‖ < Slot.tiny) := morning v (p.works le_rfl) o tiny
  refine ⟨a, {
    programme := p
    ambient := ?_
    layer := ?_
    one := ?_
    park := Tock.rt (inside (HyperfiniteJoining.right_mem_stage launch_le))
    compact := parcel_compact
    sub := by rw [HatLaw.disk]; exact image_mono packet_sub
    support tiny := (h tiny).support
    det tiny := (h tiny).det
    straight := ?_
  }⟩
  · intro t ht
    rw [FromRT.shows.ambient (inside (actual ht)), cmd_front (front ht.1.2)]
    have m := p.ambient (Nat.zero_le _) (stage_hours ht.1)
    rw [rt.play_zero] at m
    exact m
  · intro z hz
    have t := actual hz.1
    rw [FromRT.shows.layer ⟨inside t, hz.2⟩, Archive.early v ⟨t, hz.2⟩]
    exact e ⟨t, hz.2⟩
  · intro t ht
    rw [Recorded.gamma, Program.Excursions.gamma]
    exact gamma_front (front ht)
  · apply (h zero_tiny).straight (season_marked v)
    intro x hx
    have r := p.rates le_rfl _ (start_hours le_rfl) x hx
    rw [root_depth] at r
    exact r.simple_price

end

end PressureFeedback.LaunchLabels

end

end OAI.MathematicalPhysics.NavierStokes
