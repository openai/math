module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.OscSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.Paths
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
open Set Filter Triple Geographic Symp NC
open scoped Topology Real FastNormed FastBox FastCoord FastExterior

-- Here and below, avoid unfolding large formulas during elaboration.
attribute [local irreducible] Osc.rays Raw.decode Raw.clock

/-! ## The σ sheet -/

-- At the reference argument we sometimes know it's a root without even
-- assuming sheet validity; then we control the choice directly.
lemma root_self (f : ℝ → ℝ) {r : ℝ} (hr : f r = 0) : rootNear f r = r := by
  unfold rootNear
  split
  · rename_i h
    have he := h.choose_spec.2 r hr
    rw [dist_self, mul_zero] at he
    exact dist_le_zero.mp he
  · rfl

namespace Sheet

/-- Inverse radius solve. -/
def root (s : Split) (a : Pose) :=
  rootNear (fun σ => Core.K s (σ, a)) 0

def point (s : Split) (a : Pose) : Core := (root s a, a)

/-- Extension of D/σ on the sheet. -/
def denCore (s : Split) (u : Core) := u.κ s - u.σ * u.F s

def den (s : Split) (a : Pose) := denCore s (point s a)

/-- Radius minus the pole (extended from positive root). -/
def correction (s : Split) (a : Pose) :=
  -(point s a).F s / den s a

/-- Local validity of the sheet (both signs of σ). -/
structure Valid (s : Split) (a : Pose) : Prop where
  solves : Solves (Core.K s) (root s) a (root s a)
  nice : (point s a).Nice s
  pos : 0 < den s a

variable {s : Split} {a : Pose}

lemma edge_root {w : Shape} (hw : w.Limit s) (v) : root s (w, v) = 0 :=
  root_self _ (hw.K v)

lemma edge_point {w : Shape} (hw : w.Limit s) (v) :
    point s (w, v) = w.edge v :=
  Prod.ext (edge_root hw v) rfl

lemma valid_edge {w : Shape} (hw : w.Limit s) (v) : Valid s (w, v) := by
  have hn := hw.toValid.nice s v
  refine ⟨?_, (edge_point hw v).symm ▸ hn, ?_⟩
  · rw [edge_root hw]
    exact solves_near hn.toValid.nc_K tendsto_const_nhds (hw.K v) hn.ds_neg.ne
  · rw [den, edge_point hw, denCore, show (w.edge v).σ = 0 from rfl, zero_mul, sub_zero]
    exact hn.toValid.κ_pos

attribute [local irreducible] root

namespace Valid
variable (ha : Valid s a)
include ha

lemma core : (point s a).Valid s := ha.nice.toValid

lemma constraint : (point s a).K s = 0 := ha.solves.eqn.self_of_nhds

lemma nc_point : NCAt (point s) a :=
  ha.solves.nc.oscPair NCAt.id

lemma nc_den : NCAt (den s) a :=
  ha.nc_point.oscPost (ha.core.nc_κ.sub (Core.nc_σ.mul ha.core.nc_F))

lemma nc_correction : NCAt (correction s) a :=
  (ha.nc_point.oscPost ha.core.nc_F).neg.div ha.nc_den ha.pos.ne'

lemma eventually : ∀ᶠ b in 𝓝 a, Valid s b := by
  filter_upwards [ha.solves.eventually, ha.nc_point.continuousAt.eventually ha.nice.eventually,
    ha.nc_den.continuousAt.eventually (lt_mem_nhds ha.pos)]
  exact fun _ => Valid.mk

lemma D_eq : (point s a).D s = root s a * den s a := by
  change (point s a).D s = (point s a).σ * denCore s (point s a)
  unfold denCore
  have h := ha.constraint
  rw [Core.K] at h
  est [h]

lemma radius (hp : 0 < root s a) :
    (root s a)⁻¹ = (point s a).κ s / (point s a).D s + correction s a := by
  have he : (point s a).κ s = den s a + root s a * (point s a).F s :=
    (sub_add_cancel ..).symm
  rw [ha.D_eq, he, correction]
  est [hp, ha.pos]

end Valid

/-! ## Symmetries of the solve -/

private structure Similar (s : Split) (a b : Pose) : Prop where
  mass : a.1.m = b.1.m
  K (σ) : Core.K s (σ, a) = Core.K s (σ, b)
  F (σ) : Core.F s (σ, a) = Core.F s (σ, b)

lemma similar_root {b} (h : Similar s a b) : root s a = root s b := by
  rw [root, root, funext h.K]

lemma similar_correction {b} (h : Similar s a b) :
    correction s a = correction s b := by
  change -Core.F s (root s a, a) / (s.kappa a.1.m - root s a * Core.F s (root s a, a)) = _
  rw [h.F, h.mass, similar_root h]
  rfl

/-- The regular remainder for peeling. -/
def R (s : Split) (x : X) := correction s (pose x)

def reverse (x : X) : X := ((x.m, -x.p), ((-x.θ, x.L), rev x.z), -x.t, x.h)

variable {x : X}

lemma similar_map {g : Z → Z} {L} (s : Split) (h : Acts L g x.z) :
    Similar s (pose (x.mapZ g)) (pose x) where
  mass := rfl
  K σ := Core.K_map s (σ, pose x) h
  F σ := Core.F_map s (σ, pose x) h

lemma similar_reverse (s : Split) (x : X) :
    Similar s (pose (reverse x)) (pose x) := by
  have he (σ) : (σ, pose (reverse x)) = Core.reverse (σ, pose x) :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (Real.cos_neg _) (Real.sin_neg _)))
  exact ⟨rfl, fun σ => by rw [he]; exact Core.K_rev s _,
    fun σ => by rw [he]; exact Core.F_rev s _⟩

lemma root_map {g : Z → Z} {L} (s : Split) (h : Acts L g x.z) :
    root s (pose (x.mapZ g)) = root s (pose x) :=
  similar_root (similar_map s h)

lemma root_reverse (s : Split) (x : X) :
    root s (pose (reverse x)) = root s (pose x) :=
  similar_root (similar_reverse s x)

lemma R_map {g : Z → Z} {L} (s : Split) (h : Acts L g x.z) :
    R s (x.mapZ g) = R s x :=
  similar_correction (similar_map s h)

lemma R_reverse (s : Split) (x : X) :
    R s (reverse x) = R s x :=
  similar_correction (similar_reverse s x)

lemma pose_add (x : X) (n : ℤ) (t : ℝ) :
    pose (x.add (2 * π * n) t) = pose x :=
  Prod.ext rfl (trig_add x.θ n)

lemma edge_formula (hx : (pole s).D x = 0) :
    R s x = - (‖(rays x.z).1.2‖ ^ 2 / 2) / s.kappa x.m := by
  have hr : root s (pose x) = 0 := by
    rw [root]; apply root_self
    rw [Core.K_zero rfl]; exact hx
  have hσ : (point s (pose x)).σ = 0 := hr
  rw [R, correction, den, denCore, hσ, zero_mul, sub_zero, Core.F_zero hσ]
  rfl

lemma constant_phase (hx : (pole s).D x = 0) (u) :
    R s (x.add u 0) = R s x :=
  (edge_formula (x := x.add u 0) hx).trans (edge_formula hx).symm

lemma Valid.nc_R (ha : Valid s (pose x)) : NCAt (R s) x :=
  nc_pose.oscPost ha.nc_correction

/-! ## Angular conservation via symmetry -/

-- As Peel.Problem.field and .full, specialized to our form and pole and
-- not mentioning an individual basepoint.
def field (H : X → ℝ) (x : X) :=
  ham (fun _ => Peel.extForm form) (fun y => H (x.1, y)) x.2

lemma field_eq (H : X → ℝ) (x : X) :
    Peel.extForm form (field H x) = fderiv ℝ (fun y => H (x.1, y)) x.2 :=
  Raw.ext_symp.apply_ham_const ..

lemma Valid.conserved (ha : Valid s (pose x)) {F} (hF : F ∈ integrals) :
    fderiv ℝ F x.z (field (R s) x).1.2 = 0 := by
  have hz : LatitudeOK x.z := ha.core.lat
  obtain ⟨c, h0, hc, he⟩ := hz.rotate_integral hF
  let v := ham (fun _ => form) F x.z
  let b : ℝ → Peel.Ext Z := fun t => ((x.2.1.1, c t), x.2.2)
  have hb : HasDerivAt b ((0, v), 0) 0 :=
    HasDerivAt.oscPair (HasDerivAt.oscPair (hasDerivAt_const _ _) hc) (hasDerivAt_const _ _)
  have hd : DifferentiableAt ℝ (fun y => R s (x.1, y)) x.2 :=
    diff_uncurry (f := fun p y => R s (p, y)) ha.nc_R.oscDiff
  have heq : (fun y => R s (x.1, y)) ∘ b =ᶠ[𝓝 0] fun _ => R s x := by
    filter_upwards [he]
    rintro t ⟨L, hn, hL⟩
    exact R_map (g := fun _ => c t) (L := L) s ⟨hn, hL⟩
  have h := (deriv_post hb hd (by unfold b; rw [h0])).unique
    ((hasDerivAt_const ..).congr_of_eventuallyEq heq)
  rw [← field_eq (R s) x, Peel.extForm, prodForm_apply_inl,
    Peel.stateForm, prodForm_apply_inr] at h
  have hv : form v = fderiv ℝ F x.z := isSymp_form.apply_ham_const ..
  rw [← hv, isSymp_form.skew, h, neg_zero]

/-! ## Local peeling setup -/

/-- Choice of center masses and energy (and designated binary). -/
structure Base where
  s : Split
  m : M
  b : ℝ
  mass : m.Pos
  pos : 0 < b

namespace Base
variable (B : Base)

lemma setup : Setup B.s B.m B.b where
  k_pos := B.s.k_pos B.mass
  κ_pos := B.s.kappa_pos B.mass
  k_analytic := (B.s.ncAt_k B.mass).analyticAt
  κ_analytic := (B.s.ncAt_kappa B.mass).analyticAt
  h_pos := B.pos
  symplectic := isSymp_form
  revZ_involutive := rev_involutive
  revZ_omega := form_rev
  sym_omega := by
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact form_equator
    · rw [Set.mem_singleton_iff.mp hg]
      exact form_meridian
  conserved_analytic := by
    filter_upwards [isOpen_lat.mem_nhds lat_zero] with _ hz
    exact fun _ h => LatitudeOK.analytic_integral hz h

abbrev problem := B.setup.problem

def axial := Shape.axial B.s B.m 0 B.b

lemma bound : 0 < (0 : ℝ) ^ 2 + 2 * B.b := by est [B.pos]

lemma limit : B.axial.Limit B.s := Shape.axial_limit B.s B.mass B.bound

lemma near_shape : Tendsto shape B.problem.near (𝓝 B.axial) := tendsto_comap

lemma box_valid : ∀ᶠ w in 𝓝 B.axial, ∀ v ∈ phaseBox, Valid B.s (w, v) :=
  compact_phaseBox.eventually_forall_of_forall_eventually fun v _ =>
    (valid_edge B.limit v).eventually

lemma near_valid : ∀ᶠ x in B.problem.near, Valid B.s (pose x) :=
  (B.near_shape.eventually B.box_valid).mono fun x hx => hx _ (phaseBox_trig x.θ)

lemma regular : Peel.Regular B.problem (R B.s) where
  analytic := B.near_valid.mono fun _ hx => hx.nc_R.analyticAt
  periodic := Eventually.of_forall fun x n t => by rw [R, pose_add]; rfl
  constant_phase := Eventually.of_forall fun _ hx => constant_phase hx
  rev := Eventually.of_forall fun x => R_reverse B.s x
  sym := by
    apply Eventually.of_forall
    intro x g hg
    change g ∈ ({equator, meridian} : Set _) at hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact R_map B.s (acts_equator x.z)
    · rw [Set.mem_singleton_iff.mp hg]
      exact R_map B.s (acts_meridian x.z)
  conserved := B.near_valid.mono fun _ hx _ h => hx.conserved h

/-- Compact restriction in shape, convenient e.g. for taking limits. -/
structure Zone where
  K : Set Shape
  nhds : K ∈ 𝓝 B.axial
  compact : IsCompact K
  shape ⦃w⦄ : w ∈ K → w.Valid
  pos ⦃w⦄ : w ∈ K → 0 < w.b
  valid ⦃w v⦄ : w ∈ K → v ∈ phaseBox → Valid B.s (w, v)

lemma zone : Nonempty B.Zone := by
  have hc : ContinuousAt Shape.b B.axial := continuous_snd.snd.snd.snd.continuousAt
  have he := B.limit.toValid.eventually.and
    ((hc.eventually (lt_mem_nhds (show 0 < B.axial.b from B.pos))).and B.box_valid)
  obtain ⟨_, hsub, ho, ha⟩ := mem_nhds_iff.mp he
  obtain ⟨K, hK, hint, hs⟩ := exists_compact_subset ho ha
  exact ⟨⟨K, mem_interior_iff_mem_nhds.mp hint, hK,
    fun _ hw => (hsub (hs hw)).1,
    fun _ hw => (hsub (hs hw)).2.1,
    fun _ _ hw => (hsub (hs hw)).2.2 _⟩⟩

end Base

/-! ## p as time -/

/-- The graph `r` itself becomes the Hamiltonian with p as time. -/
lemma graph_gauge {E : Type} [FastBox E] {K : Pair × E → ℝ}
    {r : ℝ × E → ℝ} {x : ℝ × E} {v : E} {Ω : Bil E} {H : E → ℝ}
    (hr : DifferentiableAt ℝ r x) (hs : ∀ᶠ y in 𝓝 x, K ((r y, y.1), y.2) = 0)
    (hv : Ω v = fderiv ℝ H x.2)
    (he : H =ᶠ[𝓝 x.2] fun z => r (x.1, z)) :
    Gauge Ω (prodForm (canon ℝ) Ω) K (fun z => z.1.2)
      (fun y => ((r y, y.1), y.2)) x v := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hd := (hr.hasFDerivAt.prodMk hi.fst).prodMk hi.snd
  dsimp only [id] at hd
  refine ⟨hd.differentiableAt, hs, fun u => ?_, fun u w => ?_⟩
  · rw [hd.fderiv]; rfl
  · rw [hd.fderiv, prodForm_apply, canon_real_apply, hv, he.fderiv_eq,
      fderiv_slice_right (show DifferentiableAt ℝ r (x.1, x.2) from hr)]
    change fderiv ℝ r x u * 0 - fderiv ℝ r x (0, w) * u.1 + Ω u.2 w =
      Ω u.2 w - u.1 * fderiv ℝ r x (0, w)
    est

def full (s : Split) : X → ℝ := (pole s).pole + R s

def radius (s : Split) (x : X) := (root s (pose x))⁻¹

def lift (s : Split) (x : X) := raw (radius s x) x

def decode (s : Split) (x : X) := (lift s x).decode s x.m

def clock (s : Split) (x : X) := (lift s x).clock s x.m

structure Good (s : Split) (x : X) : Prop where
  valid : Valid s (pose x)
  pos : 0 < root s (pose x)

lemma core_lift : (lift s x).toCore x.m = point s (pose x) :=
  Prod.ext (inv_inv _) rfl

namespace Good
variable (hx : Good s x)
include hx

lemma positive : 0 < radius s x := inv_pos.mpr hx.pos

lemma radius_eq : radius s x = full s x :=
  hx.valid.radius hx.pos

lemma eventually : ∀ᶠ y in 𝓝 x, Good s y := by
  have he := hx.valid.solves.nc.continuousAt.eventually (lt_mem_nhds hx.pos)
  filter_upwards [nc_pose.continuousAt.eventually (hx.valid.eventually.and he)]
  exact fun _ h => ⟨h.1, h.2⟩

lemma shell : Raw.Shell s x.m (-x.h) (lift s x) :=
  ⟨⟨hx.positive, by rw [core_lift]; exact hx.valid.nice⟩,
    by rw [Raw.K, core_lift]; exact hx.valid.constraint, rfl⟩

lemma nc_radius : NCAt (radius s) x :=
  (nc_pose.oscPost hx.valid.solves.nc).inv hx.pos.ne'

lemma nc_lift : NCAt (lift s) x :=
  (hx.nc_radius.oscPair NCAt.id).oscPost nc_raw

lemma nc_pair : NCAt (fun y => (y.m, lift s y)) x :=
  NCAt.id.oscFst.oscFst.oscPair hx.nc_lift

lemma analytic_decode : AnalyticAt ℝ (decode s) x := by
  have hp := hx.nc_pair.analyticAt
  exact hx.shell.good.analytic_decode.comp (f := fun y => (y.m, lift s y)) hp

lemma analytic_clock : AnalyticAt ℝ (clock s) x :=
  (hx.nc_pair.oscPost hx.shell.good.nc_clock).analyticAt

lemma gauge :
    Gauge (Peel.extForm form) Raw.form (Raw.K s x.m) Raw.p
      (fun y => lift s ((x.m, y.1), y.2)) (x.p, x.2) (field (full s) x) := by
  let f : ℝ × Peel.Ext Z → X := fun y => ((x.m, y.1), y.2)
  have hf : DifferentiableAt ℝ f (x.p, x.2) :=
    ((differentiableAt_const x.m).prodMk differentiableAt_id.fst).prodMk differentiableAt_id.snd
  refine graph_gauge (r := radius s ∘ f) ?_ ?_ (field_eq (full s) x) ?_
  · exact hx.nc_radius.oscDiff.comp (x.p, x.2) (f := f) hf
  · exact (hf.continuousAt.eventually hx.eventually).mono fun _ hy => hy.shell.constraint
  · have hc : ContinuousAt (fun z => (x.1, z)) x.2 :=
      continuousAt_const.prodMk continuousAt_id
    exact (hc.eventually hx.eventually).mono fun _ hy => hy.radius_eq.symm

attribute [local irreducible] lift

lemma canon :
    Canon (Peel.stateForm form) (regForm 3 (decode s x))
      (fun z => decode s (x.1, z, x.2.2)) x.2.1 := by
  have hi : Canon (Peel.stateForm form) (Peel.extForm form)
      (fun z => (z, x.2.2)) x.2.1 :=
    Canon.append_const ..
  have hg : Canon (Peel.extForm form) Raw.form (fun z => lift s (x.1, z)) x.2 :=
    hx.gauge.canon
  have hp := hg.post hx.shell.good.decode_canon
  refine (hi.post hp).discard (b := x.h) (Eventually.of_forall fun z => ?_)
  change (lift s _).b = _
  rw [lift]
  rfl

end Good

lemma lift_shift (s : Split) (x : X) (n : ℤ) (t : ℝ) :
    lift s (x.add (2 * π * n) t) = (lift s x).shift n t := by
  rw [lift, radius, pose_add]
  rfl

lemma lift_map {g : Z → Z} {L} (s : Split) (h : Acts L g x.z) :
    lift s (x.mapZ g) = (lift s x).mapZ g := by
  rw [lift, radius, root_map s h]
  rfl

lemma lift_reverse (s : Split) (x : X) :
    lift s (reverse x) = (lift s x).reverse := by
  rw [lift, radius, root_reverse s x]
  rfl

namespace Good
variable (hx : Good s x)
include hx

lemma mass : x.m.Pos := hx.shell.good.mass

lemma decode_map {g : Z → Z} {L} (h : Acts L g x.z) :
    decode s (x.mapZ g) = mapR L (decode s x) := by
  rw [decode, lift_map s h]
  exact (lift s x).decode_map s x.m h hx.mass

lemma decode_reverse : decode s (reverse x) = revR 3 (decode s x) := by
  rw [decode, lift_reverse s x]
  exact (lift s x).decode_rev s x.m hx.mass

omit hx in
lemma clock_reverse : clock s (reverse x) = -clock s x := by
  rw [clock, lift_reverse s x]
  exact (lift s x).clock_rev s x.m

lemma laws {m₀ b₀} (h : Setup s m₀ b₀) :
    Laws h (decode s) (clock s) x where
  mass := hx.mass
  good := hx.shell.physical
  remote := hx.shell.good.remote
  angular := hx.shell.good.angular hx.shell.constraint
  analytic := hx.analytic_decode
  analytic_clock := hx.analytic_clock
  preserves := hx.canon.preserves
  periodic n t := by
    rw [decode, lift_shift]
    exact (lift s x).decode_shift s x.m n t
  clock_add n t := by
    rw [clock, lift_shift]
    exact (lift s x).clock_shift s x.m n t
  equator := hx.decode_map (acts_equator x.z)
  meridian := hx.decode_map (acts_meridian x.z)
  rev := hx.decode_reverse
  clock_rev := clock_reverse

lemma yaw (a : ℝ) :
    decode s (x.mapZ (Osc.yaw a)) = mapR (azimuth 3 a) (decode s x) :=
  hx.decode_map (acts_yaw x.z a)

end Good

/-! ## On a compact restriction; lifting tracks -/

namespace Base.Zone
variable {B : Base} (C : B.Zone)

/-- Safe zone for decoding. Includes either sign of p (when D>0);
includes a member of the filter on the nonnegative side. -/
def safe : Set X := {x | Osc.shape x ∈ C.K ∧ 0 < (pole B.s).D x}

lemma safe_mem : C.safe ∈ B.problem.good := by
  change ∀ᶠ x in B.problem.good, x ∈ C.safe
  rw [Peel.Problem.good, eventually_inf_principal]
  exact (B.near_shape.eventually_mem C.nhds).mono fun _ hw h => ⟨hw, h.2⟩

lemma good (hx : x ∈ C.safe) : Good B.s x := by
  have hv : Valid B.s (pose x) := C.valid hx.1 (phaseBox_trig x.θ)
  have hd : 0 < (point B.s (pose x)).D B.s := hx.2
  rw [hv.D_eq] at hd
  exact ⟨hv, pos_of_mul_pos_left hd hv.pos.le⟩

variable {C} {m : M} {b : ℝ} {u : ℝ → X} {I : Set ℝ}
variable (hu : Tracks B.problem (R B.s) C.safe m b I u)
include hu

lemma track_m (q : ℝ) : (u q).m = m := congrArg Prod.fst (hu.params q)
lemma track_p (q : ℝ) : (u q).p = q := congrArg Prod.snd (hu.params q)

lemma track_decode (q : ℝ) :
    decode B.s (u q) = (lift B.s (u q)).decode B.s m := by rw [decode, track_m hu]

lemma track_clock :
    (fun q => clock B.s (u q)) = Raw.clock B.s m ∘ (lift B.s ∘ u) :=
  funext fun q => by rw [clock, track_m hu]; rfl

attribute [local irreducible] lift

lemma path (hI : I.OrdConnected) : Raw.Path B.s m (-b) (-1) I (lift B.s ∘ u) where
  interval := hI
  shell := by
    intro q hq
    have hs := (C.good (hu.mem hq)).shell
    rw [track_m hu, hu.energy hq] at hs
    exact hs
  tangent := by
    intro q hq
    have hx := C.good (hu.mem hq)
    rw [← track_m hu q]
    let v := field (full B.s) (u q)
    have hd : HasDerivAt (fun t => (t, (u t).2)) (1, v) q :=
      HasDerivAt.oscPair (hasDerivAt_id' q) (hu.deriv hq)
    have he : ((fun t => (t, (u t).2)) q) = ((u q).p, (u q).2) :=
      Prod.ext (track_p hu q).symm rfl
    have hf := deriv_post hd hx.gauge.diff he
    have hy := hx.shell.good
    rw [hx.gauge.raw_lift hy hy.p_neg.ne] at hf
    refine ⟨_, mul_pos_of_neg_of_neg (by norm_num) (inv_neg''.mpr hy.p_neg),
      hf.congr_of_eventuallyEq ?_⟩
    exact Eventually.of_forall fun t => congrArg (lift B.s)
      (Prod.ext ((hu.params t).trans (Prod.ext (track_m hu q).symm rfl)) rfl)

omit hu in
lemma pass {a c} (hle : a ≤ c)
    (hu : Tracks B.problem (R B.s) C.safe m b (Icc a c) u) :
    Pass m (-b) (decode B.s (u c)) (decode B.s (u a))
      (clock B.s (u a) - clock B.s (u c)) ∧
    ContinuousOn (fun p => clock B.s (u p)) (Icc a c) ∧
    StrictAntiOn (fun p => clock B.s (u p)) (Icc a c) := by
  have hp := path hu ordConnected_Icc
  rw [track_decode hu, track_decode hu, track_clock hu]
  have he (p) := congrFun (track_clock hu) p
  rw [he a, he c]
  exact ⟨hp.pass (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle), hp.continuous_clock, hp.backward⟩

end Base.Zone
end Sheet

namespace Sheet

attribute [local irreducible] root

/-! ## Uniform bounds -/

namespace Base.Zone

variable {B : Base} (C : B.Zone)

lemma bounded {f : Pose → ℝ} (hf : ∀ a, Valid B.s a → ContinuousAt f a) :
    ∃ c : ℝ, ∀ x ∈ C.safe, |f (pose x)| ≤ c := by
  have h : ContinuousOn f (C.K ×ˢ phaseBox) :=
    fun a ha => (hf a (C.valid ha.1 ha.2)).continuousWithinAt
  obtain ⟨c, hc⟩ := (C.compact.prod compact_phaseBox).exists_bound_of_continuousOn h
  exact ⟨c, fun x hx => hc _ ⟨hx.1, phaseBox_trig x.θ⟩⟩

lemma R_bound : ∃ c : ℝ, ∀ x ∈ C.safe, |R B.s x| ≤ c :=
  C.bounded fun _ ha => ha.nc_correction.continuousAt

lemma clock_bound :
    ∃ c : ℝ, ∀ x ∈ C.safe, x.t - c ≤ clock B.s x := by
  let f := Core.tau B.s ∘ point B.s
  obtain ⟨c, hc⟩ := C.bounded (f := f) fun _ ha =>
    ha.core.nc_tau.continuousAt.comp ha.nc_point.continuousAt
  refine ⟨c, fun x hx => ?_⟩
  rw [clock, Raw.clock, core_lift]
  exact add_le_add le_rfl (abs_le.mp (hc x hx)).1

lemma radius_bound :
    ∃ c : ℝ, ∀ x ∈ C.safe,
      |‖(position B.s x.m (decode B.s x)).1‖ - (pole B.s).pole x| ≤ c := by
  let f := fun a => ‖((point B.s a).corr B.s).1‖
  obtain ⟨c, hc⟩ := C.bounded (f := f) fun _ ha =>
    (ha.core.nc_corr.oscFst.continuousAt.comp ha.nc_point.continuousAt).norm
  obtain ⟨d, hd⟩ := C.R_bound
  refine ⟨c + d, fun x hx => ?_⟩
  have hg := C.good hx
  have h := hg.shell.good.outer_close
  rw [core_lift] at h
  rw [decode, hg.shell.good.position]
  refine le_trans (abs_sub_le _ (radius B.s x) _) (add_le_add
    (h.trans ((le_abs_self _).trans (hc x hx))) ?_)
  rw [hg.radius_eq, full, Pi.add_apply, add_sub_cancel_left]
  exact hd x hx

end Base.Zone

/-! ## Escape -/

lemma Good.action {s : Split} {x} (hx : Good s x) :
    x.L = s.k x.m / √(x.p ^ 2 + 2 * x.h - 2 * (pole s).D x) := by
  have hk := s.k_pos hx.mass
  have hl : 0 < x.L := hx.valid.core.L_pos
  have he : x.p ^ 2 + 2 * x.h - 2 * (pole s).D x = (s.k x.m / x.L) ^ 2 := by
    change x.p ^ 2 + 2 * x.h - 2 * (x.p ^ 2 / 2 + (-(s.k x.m) ^ 2 / (2 * x.L ^ 2) + x.h)) = _
    est [hl]
  rw [he, Real.sqrt_sq (div_pos hk hl).le]
  est [hl, hk]

namespace Base.Zone
variable {B : Base} {C : B.Zone} {m : M} {b w c : ℝ} {u : ℝ → X} {z : Z}

variable (hle : w < c) (hu : Tracks B.problem (R B.s) C.safe m b (Ioc w c) u)
include hle hu

lemma mass : m.Pos := by
  rw [← track_m hu c]
  exact (C.good (hu.mem (right_mem_Ioc.mpr hle))).mass

lemma bound : 0 < w ^ 2 + 2 * b := by
  have hc := right_mem_Ioc.mpr hle
  have hb : 0 < b := hu.energy hc ▸ C.pos (hu.mem hc).1
  est [hb]

lemma shape_limit
    (hz : Tendsto (fun p => (u p).z) (𝓝[>] w) (𝓝 z))
    (hD : Tendsto (fun p => (pole B.s).D (u p)) (𝓝[>] w) (𝓝 0)) :
    let v : Shape := (m, w, (pole B.s).action m b w, z, b)
    v.Limit B.s ∧ Tendsto (fun p => (lift B.s (u p)).shape m) (𝓝[>] w) (𝓝 v) := by
  intro v
  have hm := mass hle hu
  have hb := bound hle hu
  let l p := B.s.k m / √(p ^ 2 + 2 * b - 2 * (pole B.s).D (u p))
  have hp : Tendsto id (𝓝[>] w) (𝓝 w) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto l (𝓝[>] w) (𝓝 ((pole B.s).action m b w)) := by
    have hr := (((hp.pow 2).add_const (2 * b)).sub (hD.const_mul 2)).sqrt
    rw [mul_zero, sub_zero] at hr
    exact tendsto_const_nhds.div hr (Real.sqrt_pos.mpr hb).ne'
  have ht : Tendsto (Osc.shape ∘ u) (𝓝[>] w) (𝓝 v) := by
    refine (tendsto_const_nhds.prodMk_nhds (hp.prodMk_nhds
      (hl.prodMk_nhds (hz.prodMk_nhds tendsto_const_nhds)))).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hle] with p h
    rw [Function.comp_apply, Osc.shape, (C.good (hu.mem h)).action,
      track_m hu p, track_p hu p, hu.energy h]
    rfl
  have hv : v ∈ C.K := C.compact.isClosed.mem_of_tendsto ht (by
    filter_upwards [Ioc_mem_nhdsGT hle] with p h using (hu.mem h).1)
  refine ⟨⟨C.shape hv, (Shape.axial_limit B.s hm hb).energy⟩, ht.congr (fun p => ?_)⟩
  exact Prod.ext (track_m hu p) rfl

lemma radius_late
    (hD : Tendsto (fun p => (pole B.s).D (u p)) (𝓝[>] w) (𝓝 0)) :
    Tendsto (fun p => radius B.s (u p)) (𝓝[>] w) atTop := by
  have hd : Tendsto (fun p => (pole B.s).D (u p)) (𝓝[>] w) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hD, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hle] with p hp using (hu.mem hp).2
  have hk := B.s.kappa_pos (mass hle hu)
  obtain ⟨d, hR⟩ := C.R_bound
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-d)
    ((tendsto_inv_nhdsGT_zero.comp hd).const_mul_atTop hk))
  filter_upwards [Ioc_mem_nhdsGT hle] with p hp
  rw [(C.good (hu.mem hp)).radius_eq, full, Pi.add_apply, Peel.Pole.pole, div_eq_mul_inv,
    track_m hu p]
  exact add_le_add le_rfl (abs_le.mp (hR _ (hu.mem hp))).1

lemma escape (hw : 0 ≤ w)
    (hθ : Tendsto (fun p => (u p).θ) (𝓝[>] w) atTop)
    (ht : Tendsto (fun p => (u p).t) (𝓝[>] w) atTop)
    (hz : Tendsto (fun p => (u p).z) (𝓝[>] w) (𝓝 z))
    (hD : Tendsto (fun p => (pole B.s).D (u p)) (𝓝[>] w) (𝓝 0)) :
    Escape B.s m (-b) (decode B.s (u c)) .future w (rays z) ∧
      Tendsto (fun p => clock B.s (u p)) (𝓝[>] w) atTop := by
  have hc : Tendsto (fun p => clock B.s (u p)) (𝓝[>] w) atTop := by
    obtain ⟨d, h⟩ := C.clock_bound
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-d) ht)
    filter_upwards [Ioc_mem_nhdsGT hle] with p hp using h _ (hu.mem hp)
  refine ⟨?_, hc⟩
  obtain ⟨hv, hshape⟩ := shape_limit hle hu hz hD
  rw [track_decode hu]
  rw [track_clock hu] at hc
  exact Raw.Path.escape (path hu ordConnected_Ioc) hle hv hw hc hθ hshape
    (radius_late hle hu hD).inv_tendsto_atTop

end Base.Zone

/-! ## Parabolic estimate -/

/-- The estimate in 'outer radial momentum times square root of radius'
when D is close to p²/2. Write D as p² × (1/2 + p × error) with bounded
error, and control p² times radius by compactness. -/
lemma parabolic {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (r C : ℝ) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ D E : ℝ,
      |D - p ^ 2 / 2| ≤ p ^ 3 → |E| ≤ C →
      r ≤ κ / D + E ∧ |p * √(κ / D + E) - √(2 * κ)| ≤ ε := by
  let S := Icc (-1 : ℝ) 1 ×ˢ Icc (-C) C
  let f := fun z : ℝ × Pair => κ / (1 / 2 + z.1 * z.2.1) + z.1 ^ 2 * z.2.2
  have h : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ y ∈ S,
      p ^ 2 * r < f (p, y) ∧ |√(f (p, y)) - √(2 * κ)| < ε := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y _ => ?_
    have hf : ContinuousAt f (0, y) :=
      (continuousAt_const.div (continuousAt_const.add
        (continuousAt_fst.mul (continuous_snd.fst.continuousAt))) (by norm_num)).add
        ((continuousAt_fst.pow 2).mul continuous_snd.snd.continuousAt)
    have hf0 : f (0, y) = 2 * κ := by dsimp only [f]; est
    refine Eventually.and
      (((continuousAt_fst.pow 2).mul continuousAt_const).eventually_lt hf ?_)
      ((hf.sqrt.sub continuousAt_const).abs.eventually (gt_mem_nhds ?_))
    · change 0 ^ 2 * r < f (0, y)
      rw [hf0]; est [hκ]
    · change |√(f (0, y)) - √(2 * κ)| < ε
      rwa [hf0, sub_self, abs_zero]
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p h hp D E hd he
  change 0 < p at hp
  let e := (D - p ^ 2 / 2) / p ^ 3
  have he' : |e| ≤ 1 := by unfold e; est [hp, hd]
  have hf : f (p, e, E) = p ^ 2 * (κ / D + E) := by
    have ht : 1 / 2 + p * e = D / p ^ 2 := by unfold e; est [hp]
    change κ / (1 / 2 + p * e) + p ^ 2 * E = _
    rw [ht, div_div_eq_mul_div]
    est
  have ha := h (e, E) ⟨abs_le.mp he', abs_le.mp he⟩
  rw [hf, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le] at ha
  exact ⟨((mul_lt_mul_iff_right₀ (pow_pos hp _)).mp ha.1).le, ha.2.le⟩

lemma Base.Zone.para_estimate {B : Base} (C : B.Zone)
    {m : M} (hm : m.Pos) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ x ∈ C.safe, x.m = m → x.p = p →
      |(pole B.s).D x - p ^ 2 / 2| ≤ p ^ 3 →
      ∀ q, B.s.IsApo m q → B.s.ord m q = decode B.s x →
        r ≤ (outerRad q).1 ∧
        |(outerRad q).2 * √(outerRad q).1 - √(2 * B.s.kappa m)| ≤ ε := by
  obtain ⟨d, hd⟩ := C.R_bound
  filter_upwards [parabolic (B.s.kappa_pos hm) hε r d]
  rintro p hp x hx rfl rfl he q hq ho
  have hg := C.good hx
  have hs := hg.shell
  rw [show outerRad q = (radius B.s x, x.p) from hs.good.outer_of_apo hs.constraint hq ho,
    hg.radius_eq]
  exact hp _ _ he (hd x hx)

/-! ## Probe coverage -/

/-- Reproduce probes approaching the collinear parabolic data.
The σ-root in the sheet agrees with inverse probe radius by local
uniqueness, so probe states are also on our lift from Peel to Raw. -/
lemma Base.coverage (B : Base) : ∃ f : Probe → X,
    Tendsto f (Probe.filter 3 B.s B.m (-B.b) 0) B.problem.good ∧
    ∀ᶠ v in Probe.filter 3 B.s B.m (-B.b) 0,
      (f v).m = B.m ∧ (f v).h = B.b ∧ (f v).z = 0 ∧
      decode B.s (f v) = B.s.ord B.m (Probe.pt 3 v) := by
  let P := Probe.filter 3 B.s B.m (-B.b) 0
  let f := fun v => (probe B.s B.m B.b v 0 0).toPoint B.m
  have hs : Tendsto (shape ∘ f) P (𝓝 B.axial) := Probing.tendsto_shape B.bound
  have hn : Tendsto f P B.problem.near := tendsto_comap_iff.mpr hs
  have hc : Tendsto (fun v => (v.1⁻¹, pose (f v))) P (𝓝 (0, B.axial, trig 0)) :=
    Probing.tendsto_σ.prodMk_nhds (hs.prodMk_nhds tendsto_const_nhds)
  suffices h : ∀ᶠ v in P, (0 ≤ (f v).p ∧ 0 < (pole B.s).D (f v)) ∧
      decode B.s (f v) = B.s.ord B.m (Probe.pt 3 v) from
    ⟨f, tendsto_inf.mpr ⟨hn, tendsto_principal.mpr (h.mono fun _ hv => hv.1)⟩,
      h.mono fun _ hv => ⟨rfl, rfl, rfl, hv.2⟩⟩
  have hu := (valid_edge B.limit (trig 0)).solves.unique
  rw [edge_root B.limit] at hu
  filter_upwards [hc.eventually hu, hn.eventually B.near_valid,
    Probing.hits B.mass B.bound] with v hu hv hh
  obtain ⟨hg, hk, hd⟩ := hh.2 0 0 Real.cos_zero
  have he : root B.s (pose (f v)) = v.1⁻¹ := hu hk
  refine ⟨⟨hh.1, ?_⟩, ?_⟩
  · change 0 < (point B.s (pose (f v))).D B.s
    rw [hv.D_eq, he]
    exact mul_pos hg.σ_pos hv.pos
  · rw [decode, lift, radius, he, inv_inv]
    exact hd

def Base.Zone.decoder {B : Base} (C : B.Zone) : Decoder B.setup where
  R := R B.s
  regular := B.regular
  safe := C.safe
  safe_mem := C.safe_mem
  decode := decode B.s
  clock := clock B.s
  laws _ hx := (C.good hx).laws _
  yaw := Eventually.of_forall fun a _ hx => (C.good hx).yaw a
  radius := C.radius_bound
  pass h hu := pass h hu
  escape hw h hu := escape h hu hw
  para_estimate _ r _ hm hε := C.para_estimate hm hε r
  coverage := B.coverage

end Sheet

/-- Oscillator lemma for peeling. -/
public theorem spec : Spec := by
  intro s m b hm hb
  let B : Sheet.Base := ⟨s, m, b, hm, hb⟩
  obtain ⟨C⟩ := B.zone
  exact ⟨B.setup, ⟨C.decoder⟩⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
