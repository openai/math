module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Outer

/-!
# The inner flat solution: specification and vector estimates

In this series of files we treat focusing in the *inner* region,
using a certain exact flat wave. We formulate the input and output
here so this part of the construction will be usable independently
of our specific transport and joining argument.

The axial datum may itself be oscillatory at lower frequencies; we
assume only a couple angular derivatives and one time derivative are
controlled in the relevant L² norms (plus much cruder control of the
smoothness scale). The correction term to the leading asymptotic is
essentially in angular divergence form. Despite having lower energy,
its full two angular derivatives could be expensive to small
coefficient interactions; hence the importance of this form.

This file also develops vector versions of the scalar estimates
needed for the construction, from the earlier plane analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open WJ Ultra
open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Real
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Ultra.Grow

variable {W : Scale} {s L : Hy ℝ}
variable {I : Type} [Fintype I]
local notation "V₀" => I → ℝ
variable {x : Hy X} {y : Hy Y} {z : Hy Z}

structure ScaleOK (W : Scale) (s L : Hy ℝ) : Prop where
  gain : Ev (0 < s) ∧ s ≺[W.sub] 1 ∧ W.a ≺[W.sub] s^100
  width : Ev (0 < L) ∧ (W.a^3 ≲[W.sub] L) ∧ L ≲[W.sub] 1

/-- Cylinder field, supported at unit times on the zero slice,
and with polynomial-cost smooth jets there. -/
structure Book (W : Scale) (g : Hy (Z → E)) : Prop where
  field : Ev (Field g)
  tail : Ev (∀ y : Y, roundY y → 1 < |y.1| → g =ᶠ[𝓝 (0,y)] 0)
  crude : ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ y : Hy Y, Ev (roundY y) → Grain W (0,y) A g

abbrev Quiet (W : Scale) (g : Hy (Z → E)) (A : Hy ℝ) :=
  Slice (fun y C => ‖g (0,y)‖ ≲[W.sub] A*C)

structure Volume (W : Scale) (s L : Hy ℝ) (g : Hy (Z → E)) : Prop where
  field : Ev (Field g)
  value : Quiet W g (L*s^8)
  first (i : Idx) : Quiet W (O i g) (L*s^4)
  second (i : Idx) : Quiet W (O i (O i g)) L

/-- Input. We will take `E` a pair (carrier amplitude). -/
structure Input (W : Scale) (s L : Hy ℝ) (g : Hy (Z → E)) : Prop
    extends ScaleOK W s L, Book W g, Volume W s L g where
  speed : Quiet W (Dt g) 1

/-- Reading the axial datum in one direction. -/
def entry (g : Z → E) (j : Bool) (x : X) : E :=
  g (0,cone j x,sign j • dir (sp x))

/-- Leading asymptotic. -/
def pair (K : ℝ) (g : Z → E × E) (x : X) : Jet2 E :=
  ∑ j : Bool, sign j • ideal K j x (entry g j x)

structure Plate (I : Type) where
  base : X → (I → ℝ) × (I → ℝ)
  wave : X → (I → ℝ)
  ink : Idx → X → Jet2 (I → ℝ)

abbrev spin (i : Idx) := rot (E := E) (nxt i) (prv i)
def scratch (D : Idx → X → E) (x : X) := ∑ i, spin i (D i) x

abbrev Band (x : Hy X) := Ev (‖x‖ ≤ 1)
abbrev Opened (W : Scale) (x : Hy X) := Ev (2 ≤ W.K * radius x)

structure Spread (W : Scale) (s L : Hy ℝ) (g : Hy (Z → (V₀) × (V₀)))
    (p : Hy (Plate I)) (x : Hy X) (M : Hy ℝ) : Prop where
  jet : ‖paint W.K p.wave x‖ ≲[W.sub] L*s^8*M
  wave
    (small : rr W.K x ≲[W.sub] W.a^2 / s)
    (G : Hy Mat4) (c : Hy ℝ)
    (cost : ‖G - c • eta 4‖ ≲[W.sub] rr W.K x + W.a^2)
    (opt : ∀ j, symb G (grad (cone j) x) ≲[W.sub] W.a^2 * pitch W x) :
    W.a^2 * rr W.K x^2 * ‖boxJet G (hess p.wave x)‖ ≲[W.sub] s^3*M
  ink : Opened W x → ∀ i, ‖p.ink i x‖ ≲[W.sub] L*s^4*M
  scratch : Opened W x → ‖scratch p.ink x‖ ≲[W.sub] L*M
  error : Opened W x →
    ‖paint W.K p.wave x - pair W.K g x - pitch W x • Flat.scratch p.ink x‖
      ≲[W.sub] W.K⁻¹*M

/-- Output (still to be multiplied by `W.a`). On `Band` (unit
distance), ring norms for the normalized jet; in the smaller
radius, estimates on the wave operator for any admissible metric,
which need not be part of the input; on `Opened` points, also the
asymptotic, with a correction of the form angular divergence over
`K * radius`. -/
structure Result (W : Scale) (s L : Hy ℝ) (g : Hy (Z → (V₀) × (V₀)))
    (p : Hy (Plate I)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ p.base ∧ ContDiff ℝ ∞ p.wave)
  tone : Ev (∀ x, p.wave x = wavelet (p.base x) (W.K*x 0))
  support : Ev (∀ x b, radius x < b →
    (∀ (t : ℝ), |t-x 0| < b → ∀ n, circle n → g (0,t,n) = 0) → p.base x = 0)
  crude : ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, Loupe W x A p.base
  ink : Ev (∀ i x, 0 < radius x → ContDiffAt ℝ ∞ (p.ink i) x)
  bounds : RingMajor W fun x M => Band x → Spread W s L g p x M

/-! ### Transferring diagnostics and axial estimates -/

def unitBand : Set X := {x | ‖x‖ ≤ 1}
def unitOpen (K : ℝ) : Set X := unitBand ∩ {x | 2 ≤ K * radius x}

lemma compact_Band : IsCompact unitBand := by
  simpa [unitBand,Metric.closedBall] using isCompact_closedBall (0:X) 1

lemma compact_Open (K : ℝ) : IsCompact (unitOpen K) :=
  compact_Band.inter_right (isClosed_le continuous_const (continuous_const.mul continuous_radius))

lemma radius_open {K : ℝ} (h : 0 < K) {x : X} (u : x ∈ unitOpen K) :
    0 < radius x := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) u.2) h.le

variable {A : Hy ℝ}

lemma band_out {f : Hy (X → ℝ)} (c : Ev (Continuous f))
    (h : Disk W fun z M => Band (ray z) → f (ray z) ≲[W.sub] A*ringside W z M) :
    RingMajor W fun x M => Band x → f x ≲[W.sub] A*M := by
  refine ring_mono (cart_out (b := W.sub) (A := A)
    (c.mono fun c => ⟨compact_Band,c.continuousOn⟩) ?_)
    (fun x M t u => by ugrow [t u])
  drum [h] with z M p u
  unfold ringside at p
  ugrow [p (u.mono And.right)]

lemma opened_out {f : Hy (X → ℝ)}
    (c : Ev (∀ x, 0 < radius x → ContinuousAt f x))
    (h : Disk W fun z M => Band (ray z) → Opened W (ray z) → f (ray z) ≲[W.sub] A*M) :
    RingMajor W fun x M => Band x → Opened W x → f x ≲[W.sub] A*M := by
  have ct := (c.and W.K_pos).mono fun h =>
    (show IsCompact (unitOpen W.K) ∧ ContinuousOn f (unitOpen W.K) from
      ⟨compact_Open _, fun x hx => (h.1 x (radius_open h.2 hx)).continuousWithinAt⟩)
  refine ring_mono (cart_out (b := W.sub) (A := A) ct ?_)
    (fun x M t u o => by ugrow [t (u.and o)])
  drum [h] with z M p u
  ugrow [p (u.mono fun a => a.2.1) (u.mono fun a => a.2.2),Rprops W z.1,W.K_pos]

lemma zone {z : Z} (hz : round z) (v : ‖ray z‖ ≤ 1) :
    |z.1| ≤ 2 ∧ |z.2.1| ≤ 2 ∧ |tau z| ≤ 4 := by
  obtain ⟨r,t⟩ := max_le_iff.mp ((sizeZ_ray hz).trans (show _ ≤ 2 by linarith))
  exact ⟨r,t,(abs_add_le ..).trans (by linarith)⟩

lemma zone_far (hz : Ev (round z)) (u : Band (ray z)) :
    Ev (|z.1| ≤ far W) := by
  have k : Ev (|z.1| ≤ 2) := (hz.and u).mono fun h => (zone h.1 h.2).1
  ugrow [k,far_huge W]

lemma disk_room (W : Scale) :
    Disk W fun z M => Band (ray z) → 1 ≲[W.sub] M := by
  unfold Disk
  rings [radii_far W] with r B a
  majorize [slice_room 2,slice_round] with y C p hy u
  ugrow [p ((hy.and u).mono fun h => (zone h.1 h.2).2.1),a (zone_far hy u)]

lemma disk_axis {f : Hy (Z → ℝ)} (h : Sound W f A) :
    Disk W fun z M => Band (ray z) → returnWave f z ≲[W.sub] A*M := by
  unfold Disk
  rings [radii_far W] with r B a
  majorize [slice_shift h r,slice_round] with y C p hy u
  simp only [returnWave,tau]
  ugrow [p,a (zone_far hy u)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma entry_ray {z : Z} {j : Bool} (s : Side j z) (g : Z → E) :
    entry g j (ray z) = g (0,tau z,z.2.2) := by
  have e := s.eye
  calc
    _ = g (0,tau (eye j (ray z)),(eye j (ray z)).2.2) := rfl
    _ = _ := by rw [e]

lemma entry_sm {g : Z → E} (h : Sm g) (j : Bool) {x : X}
    (r : 0 < radius x) : ContDiffAt ℝ ∞ (entry g j) x := by
  change ContDiffAt ℝ ∞ ((fun z => g (0,tau z,z.2.2)) ∘ eye j) x
  refine ContDiffAt.comp _ ?_ (eye_cd r j)
  exact ContDiffAt.comp (f := fun z => (0,tau z,z.2.2)) _ (h (eye_round r j))
    (contDiffAt_const.prodMk (tau_sm.prodMk contDiffAt_id.snd.snd))

omit [NormedSpace ℝ E] in
lemma entry_disk {g : Hy (Z → E)} (h : Quiet W g A) (j : Bool) :
    Disk W fun z M => Band (ray z) → ‖entry g j (ray z)‖ ≲[W.sub] A*M := by
  refine disk_side (σ := j) (P := fun x M => Band x → ‖entry g j x‖ ≲[W.sub] A*M) ?_
  drum [disk_axis (f := fun z => ‖g z‖) h] with z M p s u
  have e : Ev (entry g j (ray z) = g (0,tau z,z.2.2)) := s.mono fun h => entry_ray h g
  unfold returnWave at p
  vgrow [e,p u]

lemma entry_ring {g : Hy (Z → E)} (sm : Ev (Sm g)) (h : Quiet W g A) (j : Bool) :
    RingMajor W fun x M => Band x → Opened W x → ‖entry g j x‖ ≲[W.sub] A*M := by
  refine opened_out (f := fun x => ‖entry g j x‖)
    (sm.mono fun h x r => (entry_sm h _ r).continuousAt.norm) ?_
  drum [entry_disk h j] with z M p u _
  exact p u

/-! ### Passing to scalar components -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {g : Z → E} (L : E →L[ℝ] F)

lemma field_comp (h : Field g) : Field (L ∘ g) :=
  h.derive (fun _ hz => L.contDiff.contDiffAt.comp _ (h.sm hz))
    (fun _ a => by rw [Function.comp_apply,a.self_of_nhds,Pi.zero_apply,map_zero])

lemma dz_comp (h : Field g) (v : Z → Z) {z : Z} (hz : round z) :
    dz v (L ∘ g) z = L (dz v g z) := by
  rw [dz,(L.hasFDerivAt.comp z (h.sm hz).df.hasFDerivAt).fderiv]; rfl

lemma map_dz (h : Field g) {u : Z → F} (hu : Field u)
    (e : ∀ ⦃z⦄, round z → u z = L (g z))
    {z : Z} (hz : round z) {v : Z → Z} (hv : Tangent v z) :
    dz v u z = L (dz v g z) := by
  rw [← dz_comp L h v hz]
  exact dz_on hz (hu.sm hz) ((field_comp L h).sm hz) hv (.of_forall fun _ hz => e hz)

lemma map_spin {f : X → E} {x : X} (h : ContDiffAt ℝ ∞ f x) (i : Idx) :
    L (spin i f x) = spin i (L ∘ f) x := by
  have p := L.hasFDerivAt.comp x (h.differentiableAt (by decide)).hasFDerivAt
  simp only [spin,rot,pd,p.fderiv,map_sub,map_smul]
  rfl

end

lemma Quiet.sound {g : Hy (Z → E)} (h : Quiet W g A) (L : E →L[ℝ] ℝ)
    {f : Hy (Z → ℝ)} (e : Ev (∀ z, round z → f z = L (g z))) : Sound W f A := by
  majorize [h,slice_round] with y C p hy
  have r : Ev (f (0,y) = L (g (0,y))) := (e.and hy).mono fun h => h.1 _ h.2
  ugrow [p,r,cost_cl _ L (g (0,y))]

variable [FiniteDimensional ℝ E]

abbrev Numbers (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Fin (Module.finrank ℝ E)
def read (i : Numbers E) : E →L[ℝ] ℝ := ((Module.finBasis ℝ E).coord i).toContinuousLinearMap

def collect : (Numbers E → ℝ) →L[ℝ] E :=
  (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma read_collect (u : Numbers E → ℝ) (i : Numbers E) :
    read i (collect u) = u i :=
  congrFun ((Module.finBasis ℝ E).equivFun.apply_symm_apply u) i

lemma read_eq {v w : E} (h : ∀ i, read i v = read i w) : v = w :=
  (Module.finBasis ℝ E).ext_elem h

lemma read_pay {b : Budget} {v : Hy E} (h : ∀ i, read i v ≲[b] A) : ‖v‖ ≲[b] A := by
  let u : Hy (Numbers E → ℝ) := fun i => read i v
  have k : ‖u‖ ≲[b] A := pay_pi (fun i => by unfold u; ugrow [h i])
  have e : Ev (collect u = v) := .of_forall (read_eq (read_collect u))
  vgrow [k,e,cost_cl _ collect u]

/-! ### Plane integral of a derivative -/

def emit (g : Z → E) (x : X) := ∫ n, Dt g (listen x n) ∂sphere

section
variable {g : Z → E}

omit [FiniteDimensional ℝ E] in
lemma page (h : Field g) (x : X) (n : N) (hn : circle n) :
    ContDiffAt ℝ ∞ (fun p : X × N => Dt g (listen p.1 p.2)) (x,n) :=
  (h.dt.sm (z := listen x n) hn).comp (f := Function.uncurry listen) (x,n) listen_cd.contDiffAt

omit [FiniteDimensional ℝ E] in
lemma readable (h : Field g) (x : X) :
    Integrable (fun n => Dt g (listen x n)) sphere :=
  int_sphere fun n hn => ((page h x n hn).comp (f := fun n => (x,n)) _
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt

omit [FiniteDimensional ℝ E] in
lemma emit_cd (h : Field g) : ContDiff ℝ ∞ (emit g) := by
  unfold emit
  rw [← sphere_rest]
  exact contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_setIntegral_compact compact_unit (page h x) (by decide)

lemma emit_map [CompleteSpace F] (h : Field g) {v : Z → F} (k : Field v)
    (L : E →L[ℝ] F) (e : ∀ ⦃z⦄, round z → v z = L (g z)) :
    emit v = L ∘ emit g := by
  funext x
  rw [Function.comp_apply,emit,emit,← L.integral_comp_comm (readable h x)]
  exact integral_congr_ae (sphere_ae.mono fun n hn => map_dz L h k e (z := listen x n) hn tt)

lemma emit_pull (h : Field g) (L : E →L[ℝ] ℝ) :
    L ∘ emit g = plane (Dt (L ∘ g)) :=
  (emit_map h (field_comp L h) L (fun _ _ => rfl)).symm

lemma through (h : Field g) (L : E →L[ℝ] ℝ) (z : Z) :
    z.1 * L (emit g (ray z)) = pulse (L ∘ g) z := by
  change _ * (L ∘ emit g) _ = _
  rw [emit_pull h]; rfl

lemma through_spin (h : Field g) (L : E →L[ℝ] ℝ) (z : Z) (i : Idx) :
    z.1 * L (spin i (emit g) (ray z)) = pulse (O i (L ∘ g)) z := by
  rw [map_spin L (emit_cd h).contDiffAt,emit_pull h,← o_pulse (field_comp L h)]
  have k := (field_comp L h).dt
  unfold spin
  rw [← o_pull k.plane_cd.contDiffAt]
  have p := dz_mul (z := z) (v := vo i) contDiffAt_fst k.swell_cd.contDiffAt
  rw [dz_fst,show (vo i z).1 = 0 from rfl,zero_mul,zero_add] at p
  exact p.symm

end

/-- Energy estimate via any scalar pulse setup. -/
lemma record {f : Hy (X → E)} (c : Ev (Continuous f))
    (h : ∀ L : E →L[ℝ] ℝ, ∃ g : Hy (Z → ℝ),
      Sound W g A ∧ Ev (Field g ∧ ∀ z, z.1 * L (f (ray z)) = pulse g z)) :
    RingMajor W fun x M => Band x → rr W.K x * ‖f x‖ ≲[W.sub] A*M := by
  have k : Disk W fun z M => ∀ i, Band (ray z) →
      read i (z.1 • f (ray z)) ≲[W.sub] A*M := by
    apply Disk.all; intro i
    obtain ⟨g,q,t⟩ := h (read i)
    drum [pulse_disk (t.mono And.left) q,disk_round] with z M a hz u
    have e : Ev (z.1 * read i (f (ray z)) = pulse g z) := t.mono fun h => h.2 z
    simp only [map_smul,smul_eq_mul]
    ugrow [e,a (zone_far hz u)]
  refine band_out (f := fun x => rr W.K x * ‖f x‖)
    (c.mono fun c => (rr_info _).1.continuous.mul c.norm) ?_
  drum [k,disk_round,disk_ne] with z M a hz n u
  unfold ringside
  vgrow [n,read_pay (fun i => a i u),RRprops W hz]

lemma emit_cost {g : Hy (Z → E)} (h : Ev (Field g)) (k : Quiet W g A) :
    RingMajor W fun x M => Band x → rr W.K x * ‖emit g x‖ ≲[W.sub] A*M :=
  record (h.mono fun h => (emit_cd h).continuous) fun L =>
    ⟨L ∘ g,k.sound L (.of_forall fun _ _ => rfl),
      h.mono fun h => ⟨field_comp L h,through h L⟩⟩

lemma spin_cost {g : Hy (Z → E)} (h : Ev (Field g)) (i : Idx) (k : Quiet W (O i g) A) :
    RingMajor W fun x M => Band x → rr W.K x * ‖spin i (emit g) x‖ ≲[W.sub] A*M :=
  record (h.mono fun h => continuous_iff_continuousAt.mpr fun _ =>
    (cd_rot _ _ (m := ∞) (emit_cd h).contDiffAt (by decide)).continuousAt)
    fun L => ⟨O i (L ∘ g),k.sound L (h.mono fun h _ hz => dz_comp L h _ hz),
      h.mono fun h => ⟨(field_comp L h).o _, fun z => through_spin h L z i⟩⟩

/-! ### Vector first asymptotic -/

def high (K : ℝ) (g : Z → E) (z : Z) := K⁻¹ • Dt g z

omit [FiniteDimensional ℝ E] in
lemma field_high {g : Z → E} (h : Field g) (K : ℝ) : Field (high K g) :=
  h.dt.smul (fun _ _ => contDiffAt_const)

section
variable {x : X} {K : ℝ} {g : Z → E}

abbrev Curl (K : ℝ) (g : Z → ℝ) (j : Bool) :=
  Ripple K⁻¹ 4 (sign j) 1 g

lemma strut (k : 0 < K) (o : x ∈ unitOpen K) (j : Bool) :
    rr K x = radius x ∧
    K⁻¹ < sign j * (eye j x).1 ∧ |(eye j x).1| ≤ 4 ∧ |tau (eye j x)| ≤ 4 := by
  have l : 2 * K⁻¹ ≤ radius x := (mul_inv_le_iff₀ k).mpr (by rw [mul_comm]; exact o.2)
  have p := radius_open k o
  have r := zone (eye_round p j) (by rw [ray_eye p]; exact o.1)
  refine ⟨rr_large k l,?_,r.1.trans (by norm_num),r.2.2⟩
  cases j <;> simp [eye,sign] <;> linarith [inv_pos.mpr k]

lemma radius_emit (p : 0 < radius x) (h : Field g) (L : E →L[ℝ] ℝ) :
    2 * radius x * L (emit (high K g) x) =
    K⁻¹ * (peak (Dt (L ∘ g)) (eye true x) - peak (Dt (L ∘ g)) (eye false x)) := by
  let A := K⁻¹ • ContinuousLinearMap.id ℝ E
  have e := congrFun (emit_map h.dt (field_high h K) A (fun _ _ => rfl)) x
  have e' := congrFun (emit_map h.dt (field_comp L h).dt L (fun _ hz => dz_comp L h _ hz)) x
  have d := peak_pair (field_comp L h).dt (eye true x)
  simp only [eye_mirror,Bool.not_true] at d
  rw [e,← d,swell,Function.comp_apply,Function.comp_apply,ray_eye p]
  change _ * L (K⁻¹ • emit (Dt g) x) = K⁻¹ * (_ * emit (Dt (L ∘ g)) x)
  rw [map_smul,e',Function.comp_apply,smul_eq_mul]
  rw [show (eye true x).1 = radius x by simp [eye,sign]]
  ring

def flick (f : Bool → Idx → Z → ℝ) (i : Idx) (x : X) :=
  (-1/2 : ℝ) • (limb true (f true i) x + limb false (f false i) x)

def twists (f : Bool → Idx → Z → ℝ) (j : Bool) (x : X) :=
  ∑ i, O i (f j i) (eye j x)

variable {f : Bool → Idx → Z → ℝ} {v : Z → ℝ}

lemma flick_sm (q : ∀ j, Curl K v j (f j)) (p : 0 < radius x) (i : Idx) :
    ContDiffAt ℝ ∞ (flick f i) x :=
  (contDiffAt_const (c := (-1/2 : ℝ))).smul
    ((Side.limb_cd ((q true).field i).sm p true).add (Side.limb_cd ((q false).field i).sm p false))

lemma flick_spin (q : ∀ j, Curl K v j (f j)) (p : 0 < radius x) (i : Idx) :
    spin i (flick f i) x =
      (-1/2) * (O i (f true i) (eye true x) + O i (f false i) (eye false x)) := by
  have d j := (Side.limb_cd ((q j).field i).sm p j).differentiableAt (by decide)
  have e j := (side_eye p j).rot ((q j).field i).sm i
  simp only [ray_eye p] at e
  unfold spin flick
  rw [rot_smul _ _ (differentiableAt_const _) ((d true).fun_add (d false)), rot_add _ _ (d true) (d false),
    e,e]
  simp [rot,pd]

lemma pen_error (k : 0 < K) (o : x ∈ unitOpen K) (h : Field g)
    (L : E →L[ℝ] ℝ) (q : ∀ j, Curl K (L ∘ g) j (f j)) :
    |rr K x * L (emit (high K g) x) -
      L (entry (high K g) true x - entry (high K g) false x) -
      (K * rr K x)⁻¹ * scratch (flick f) x| ≤ K⁻¹ := by
  have p := radius_open k o
  have s : scratch (flick f) x = (-1/2) * (twists f true x + twists f false x) := by
    simp only [scratch,flick_spin q p,twists,← Finset.mul_sum,Finset.sum_add_distrib]
  let a j := peak (Dt (L ∘ g)) (eye j x)
  let b j := returnWave (Dt (L ∘ g)) (eye j x)
  have e (j) : L (entry (high K g) j x) = K⁻¹ * b j := by
    let z : Z := (0,tau (eye j x),(eye j x).2.2)
    have hz : round z := eye_round p j
    change L (K⁻¹ • Dt g z) = _ * dz vt (L ∘ g) z
    rw [dz_comp L h _ hz,map_smul]; rfl
  let d j := a j - 2*b j + twists f j x / (eye j x).1
  have small (j) : |d j| ≤ 1 := by
    obtain ⟨-,l,u,v⟩ := strut k o j
    exact (q j).view _ (eye_round p j) l u v
  have v : radius x * L (emit (high K g) x) = K⁻¹ * (a true - a false)/2 := by
    unfold a
    linear_combination (radius_emit (K := K) p h L) / 2
  rw [s,map_sub,e,e,(strut k o true).1,v]
  calc
    _ = |K⁻¹| * |(d true - d false)/2| := by
      rw [← abs_mul]
      congr 1
      simp only [d,eye,sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_mul,
        mul_inv,div_neg]
      ring
    _ ≤ _ := by
      rw [abs_of_pos (inv_pos.mpr k)]
      apply mul_le_of_le_one_right (by positivity)
      rw [abs_div]
      linarith [small true,small false,abs_sub (d true) (d false)]

abbrev Stack (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Numbers E → Bool → Idx → Z → ℝ

abbrev Chosen (K : ℝ) (g : Z → E) (f : Stack E) :=
  ∀ l j, Curl K (read l ∘ g) j (f l j)

def pen (f : Stack E) (i : Idx) (x : X) :=
  collect (fun l => flick (f l) i x)

lemma read_pen (f : Stack E) (l) (i : Idx) :
    read l ∘ pen f i = flick (f l) i :=
  funext fun _ => read_collect _ _

variable {F : Stack E}

lemma pen_cd (h : Chosen K g F) (p : 0 < radius x) (i : Idx) :
    ContDiffAt ℝ ∞ (pen F i) x :=
  collect.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun l => flick_sm (h l) p i)

lemma pen_spin (h : Chosen K g F) (p : 0 < radius x) (l) (i : Idx) :
    read l (spin i (pen F i) x) = spin i (flick (F l) i) x := by
  rw [map_spin _ (pen_cd h p i),read_pen]

lemma exists_stack (h : Field g) (k : 0 < K) : ∃ f, Chosen K g f :=
  let t l j := ripple (field_comp (read l) h) (inv_pos.mpr k) 4 (sign_abs j) zero_lt_one
  ⟨_,fun l j => (t l j).choose_spec⟩

end

variable {g : Hy (Z → E)} {F : Hy (Stack E)}

lemma opened_pos (o : Opened W x) : Ev (0 < radius x) :=
  (W.K_pos.and o).mono fun h => pos_of_mul_pos_right ((by norm_num : (0:ℝ)<2).trans_le h.2) h.1.le

lemma accuracy (h : Volume W s L g) (q : Ev (Chosen W.K g F))
    (u : Band x) (o : Opened W x) :
    ‖rr W.K x • emit (high W.K g) x -
      (entry (high W.K g) true x - entry (high W.K g) false x) -
      pitch W x • scratch (pen F) x‖ ≲[W.sub] W.K⁻¹ := by
  let v : Hy E := rr W.K x • emit (high W.K g) x -
    (entry (high W.K g) true x - entry (high W.K g) false x) -
    pitch W x • scratch (pen F) x
  refine read_pay (v := v) fun l => ?_
  have e : Ev (|read l v| ≤ W.K⁻¹) := by
    filter_upwards [W.K_pos,q,u,o,h.field,opened_pos o] with t k h u o g p
    unfold v scratch
    rw [map_sub,map_sub,map_smul,map_smul,map_sum]
    simp only [pen_spin h p]
    exact pen_error k ⟨u,o⟩ g (read l) (h l)
  ugrow [e]

lemma strokes (h : Volume W s L g) (q : Ev (Chosen W.K g F))
    (l) (j : Bool) (i : Idx) :
    Disk W fun z M => Band (ray z) → Opened W (ray z) →
      (F l j i (eye j (ray z)) ≲[W.sub] L*s^4*M) ∧
      O i (F l j i) (eye j (ray z)) ≲[W.sub] L*M := by
  have f := h.field.mono fun h => field_comp (read l) h
  have k := ripple_disk f (q.mono fun h => h l j) i
    ((h.first i).sound _ (h.field.mono fun h _ hz => dz_comp (read l) h _ hz))
    ((h.second i).sound (read l) (h.field.mono fun h _ hz =>
      map_dz (read l) (h.o i) ((field_comp (read l) h).o i)
        (fun _ hz => dz_comp _ h _ hz) hz (to_ i)))
  refine disk_side (σ := j) (P := fun x M => Band x → Opened W x →
    (F l j i (eye j x) ≲[W.sub] L*s^4*M) ∧ O i (F l j i) (eye j x) ≲[W.sub] L*M) ?_
  drum [k,disk_round] with z M a hz r u o
  specialize a (by
    filter_upwards [r,u,o,zone_far (W := W) hz u,W.K_pos] with t r u o z k
    have p := strut k ⟨u,o⟩ j
    rw [r.eye] at p
    exact ⟨p.2.1,p.2.2.1,z⟩)
  have e : Ev (F l j i (eye j (ray z)) = F l j i z ∧
      O i (F l j i) (eye j (ray z)) = O i (F l j i) z) :=
    r.mono fun r => by simp [r.eye]
  constructor <;> ugrow [e,a]

lemma nib (h : Volume W s L g) (q : Ev (Chosen W.K g F)) (i : Idx) :
    Disk W fun z M => Band (ray z) → Opened W (ray z) →
      (‖pen F i (ray z)‖ ≲[W.sub] L*s^4*M) ∧
      ‖spin i (pen F i) (ray z)‖ ≲[W.sub] L*M := by
  have v : Disk W fun z M => ∀ l, Band (ray z) → Opened W (ray z) →
      (read l (pen F i (ray z)) ≲[W.sub] L*s^4*M) ∧
      read l (spin i (pen F i) (ray z)) ≲[W.sub] L*M := by
    apply Disk.all; intro l
    drum [strokes h q l true i,strokes h q l false i] with z M a b u o
    constructor
    · simp only [pen,read_collect,flick,limb,Function.comp_apply,smul_eq_mul]
      ugrow [a u o,b u o]
    · have e : Ev (read l (spin i (pen F i) (ray z)) =
          (-1/2) * (O i (F l true i) (eye true (ray z)) + O i (F l false i) (eye false (ray z)))) :=
        (q.and (opened_pos o)).mono fun h => (pen_spin h.1 h.2 l i).trans (flick_spin (h.1 l) h.2 i)
      ugrow [e,a u o,b u o]
  drum [v] with z M a u o
  exact ⟨read_pay (fun l => (a l u o).1), read_pay (fun l => (a l u o).2)⟩

lemma opened_room (W : Scale) :
    RingMajor W fun x M => Band x → Opened W x → 1 ≲[W.sub] M := by
  refine ring_mono (opened_out (A := 1) (f := fun _ => 1)
    (.of_forall fun _ _ => continuousAt_const) ?_) (fun _ _ h u o => by ugrow [h u o])
  drum [disk_room W] with _ _ h u _
  ugrow [h u]

lemma pen_price (h : Volume W s L g) (q : Ev (Chosen W.K g F)) :
    RingMajor W fun x M => ∀ i, Band x → Opened W x → ‖pen F i x‖ ≲[W.sub] L*s^4*M := by
  apply ring_all; intro i
  refine opened_out (f := fun x => ‖pen F i x‖)
    (q.mono fun h _ p => (pen_cd h p i).continuousAt.norm) ?_
  drum [nib h q i] with _ _ k u o
  exact (k u o).1

lemma disk_many {ι : Sort*} [Countable ι] {P : ι → Hy Z → Hy ℝ → Prop}
    (h : ∀ i, Disk W (P i)) : Disk W (fun z M => ∀ i, P i @z @M) := by
  apply Disk.all; exact h

lemma scratch_price (h : Volume W s L g) (q : Ev (Chosen W.K g F)) :
    RingMajor W fun x M => Band x → Opened W x → ‖scratch (pen F) x‖ ≲[W.sub] L*M := by
  refine opened_out (f := fun x => ‖scratch (pen F) x‖)
    (q.mono fun h _ p => (ContDiffAt.sum fun i _ =>
      cd_rot (nxt i) (prv i) (m := ∞) (pen_cd h p i) (by decide)).continuousAt.norm) ?_
  drum [disk_many (nib h q)] with z M a u o
  have e : Ev (‖scratch (pen F) (ray z)‖ ≤ ∑ i, ‖spin i (pen F i) (ray z)‖) :=
    .of_forall (norm_sum_le ..)
  pick_terms in e with i b
  ugrow [e,b,a i u o]

/-! ### Allowable metric errors -/

lemma angular_box {b : Budget} {H G : Hy Mat4} {P C : Hy ℝ}
    (hz : Ev (round z))
    (h : Ev (H.IsSymm ∧ boxJet (eta 4) H = 0))
    (tang : ∀ (i : Idx) (u : Hy X), pairH (U i z) u H ≲[b] C*‖u‖)
    (q : symb G (Qv z) ≲[b] P)
    (p : symb G (Pv z) ≲[b] P) :
    boxJet G H ≲[b] |P| * ‖H‖ + ‖G‖ * |C| := by
  have mix : Ev (pairH (Pv z) (Qv z) H = -(∑ i, pairH (U i z) (U i z) H) ∧
      pairH (Qv z) (Pv z) H = pairH (Pv z) (Qv z) H) := by
    filter_upwards [hz,h] with i hz h
    exact ⟨eq_neg_of_add_eq_zero_left ((eta_frame hz h.1).symm.trans h.2),pair_swap H h.1 ..⟩
  have a : (pairH (Pv z) (Qv z) H ≲[b] C) ∧ pairH (Qv z) (Pv z) H ≲[b] C := by
    pick_terms in mix with i r
    constructor <;> ugrow [mix,r,tang i (U i z),U_cost hz i]
  have u (i) : pairH (G *ᵥ U i z) (U i z) H ≲[b] ‖G‖ * C := by
    have e : Ev (pairH (G *ᵥ U i z) (U i z) H = pairH (U i z) (G *ᵥ U i z) H) :=
      h.mono fun h => pair_swap H h.1 ..
    ugrow [e,tang i (G *ᵥ U i z),U_cost hz i,cost_mv G (U i z)]
  have v (w : Hy X) (nw : ‖w‖ ≲ 1)
      (qw : @w = (Qv z : Hy X) ∨ @w = (Pv z : Hy X)) :
      pairH (G *ᵥ w) w H ≲[b] |P| * ‖H‖ + ‖G‖ * |C| := by
    have e : Ev (pairH (G *ᵥ w) w H =
        (Qv z ⬝ᵥ G *ᵥ w) / 2 * pairH (Qv z) w H +
        (Pv z ⬝ᵥ G *ᵥ w) / 2 * pairH (Pv z) w H +
        ∑ i, (U i z ⬝ᵥ G *ᵥ w) * pairH (U i z) w H) := by
      filter_upwards [hz] with i r
      conv => lhs; rw [restore_q r (G *ᵥ w)]
      simp only [pair_add,pair_smul,pair_sum]
    have b : pairH w w H ≲ ‖H‖ := by
      simp only [Frame.pm]
      ugrow [cost_dot w (H *ᵥ w),cost_mv H w,nw]
    pick_terms in e with i r
    have d (x : Hy X) (nx : ‖x‖ ≲ 1) : x ⬝ᵥ G *ᵥ w ≲ ‖G‖ := by
      ugrow [nx,cost_dot x (G *ᵥ w),cost_mv G w,nw]
    have dw := d (U i z) (U_cost hz i)
    have t := tang i w
    simp only [symb_eq] at q p
    rcases qw with rfl | rfl
    · ugrow [b,e,a,r,nw,t,q,dw,d _ (P_cost hz)]
    · ugrow [b,e,a,r,nw,t,p,dw,d _ (Q_cost hz)]
  have e : Ev (boxJet G H =
      (pairH (G *ᵥ Qv z) (Qv z) H + pairH (G *ᵥ Pv z) (Pv z) H)/2 +
      ∑ i, pairH (G *ᵥ U i z) (U i z) H) := hz.mono fun h => pair_frame H h
  pick_terms in e with i r
  ugrow [e,v _ (Q_cost hz) (.inl rfl),v _ (P_cost hz) (.inr rfl),u i,r]

lemma angular_pair {x : X} (r : 0 < radius x) (f : X → ℝ)
    (i : Idx) (u : X) :
    radius x * pairH (U i (eye true x)) u (hess f x) =
      ∑ j, u j * spin i (pd j f) x := by
  have e : radius x • U i (eye true x) =
      x (nxt i).succ • (Pi.single (prv i).succ 1 : X) -
      x (prv i).succ • (Pi.single (nxt i).succ 1 : X) := by
    have l := congrArg sp (ray_eye r true)
    have a : radius x • (eye true x).2.2 = sp x := by simpa [ray,eye,sign] using l
    ext j
    rw [U_eq]
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Pi.smul_apply,tx_succ,← Pi.smul_apply,← map_smul,a,turn_eq]
      simp [Pi.single_apply,sp]
  erw [← pair_smul,e,Frame.pm,sub_dotProduct]
  simp only [smul_dotProduct,single_dotProduct,one_mul]
  simp only [Matrix.mulVec,smul_eq_mul,dotProduct,
    Finset.mul_sum,← Finset.sum_sub_distrib,spin,rot,hess]
  exact Finset.sum_congr rfl fun _ _ => by ring

local notation "r" => rr W.K x

lemma box_shift (G : Mat4) (c : ℝ) (H : Hess ℝ) :
    boxJet (G - c • eta 4) H = boxJet G H - c * boxJet (eta 4) H := by
  simp [boxJet,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

lemma optical_pair {x : X} (p : 0 < radius x) (G : Mat4) (c : ℝ) :
    symb (G - c • eta 4) (Qv (eye true x)) = symb G (grad (cone true) x) ∧
    symb (G - c • eta 4) (Pv (eye true x)) = symb G (grad (cone false) x) := by
  have z : Qv (eye false x) = -Pv (eye true x) := by
    ext i
    cases i using Fin.cases <;> simp [qv_eq,q,pv_eq,eye,sign]
  rw [eye_grad p,eye_grad p,z]
  have m := eye_round p true
  simp [symb_eq,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    Matrix.mulVec_neg,eta_q,eta_p,qp m,dotProduct_comm (Pv _) (Qv _)]

lemma narrow_scalar {M : Hy ℝ} {G : Hy Mat4} {c : Hy ℝ} {f : Hy (X → ℝ)}
    (t : ScaleOK W s L)
    (flat : Ev (Matrix.IsSymm (hess f x) ∧ boxJet (eta 4) (hess f x) = 0))
    (jet : r * ‖hess f x‖ ≲[W.sub] W.K^2*L*s^8*M)
    (ang : ∀ i j, r * spin i (pd j f) x ≲[W.sub] W.K*L*s^4*M)
    (small : r ≲[W.sub] W.a^2 / s)
    (cost : ‖G - c • eta 4‖ ≲[W.sub] r + W.a^2)
    (opt : ∀ j, symb G (grad (cone j) x) ≲[W.sub] W.a^2 * pitch W x) :
    W.a^2 * r^2 * boxJet G (hess f x) ≲[W.sub] s^3*M := by
  let g : Hy Mat4 := G - c • eta 4
  change ‖g‖ ≲[W.sub] _ at cost
  have e : Ev (boxJet g (hess f x) = boxJet G (hess f x)) :=
    flat.mono fun h => by rw [box_shift,h.2,mul_zero,sub_zero]
  by_cases o : Opened W x
  · have n := opened_pos o
    have q := n.mono fun p => optical_pair p G c
    have tang (i) (u : Hy X) :
        pairH (U i (eye true x)) u (hess f x) ≲[W.sub] W.K*L*s^4*M/r^2 * ‖u‖ := by
      have l := n.mono fun p => angular_pair p f i u
      pick_terms in l with j a
      unfold Opened at o
      ugrow [l,a,rat u j,n,o,ang i j,rr_size W x,axes W]
    have a := angular_box (P := W.a^2*pitch W x) (G := g) (n.mono fun h => eye_round h true)
      flat tang (by unfold g; ugrow [q,opt true]) (by unfold g; ugrow [q,opt false])
    unfold pitch at a
    ugrow [a,e,t.width,t.gain,axes W,rr_size W x,cost,small,jet]
  · have q : boxJet g (hess f x) ≲ ‖g‖ * ‖hess f x‖ := by
      simp only [boxJet,smul_eq_mul]
      pick_terms with i a j b
      ugrow [a,b,coord g i,rat (g i) j,coord (hess f x) i,rat (hess f x i) j]
    unfold Opened at o
    ugrow [o,q,e,t.width,t.gain,axes W,rr_size W x,cost,jet]

def low : Jet2 E →L[ℝ] E :=
  (ContinuousLinearMap.fst ..).comp (.fst ..)
def middle (i : Fin 4) : Jet2 E →L[ℝ] E :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp ((ContinuousLinearMap.snd ..).comp (.fst ..))
def top (i j : Fin 4) : Jet2 E →L[ℝ] E :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Fin 4 → E) i).comp (.snd ..))

section
variable {f : X → E} (cf : ContDiff ℝ ∞ f)
include cf
omit [FiniteDimensional ℝ E]

lemma box_map (L : E →L[ℝ] ℝ) (x : X) (G : Mat4) :
    L (boxJet G (hess f x)) = boxJet G (hess (L ∘ f) x) := by
  rw [hess_clm L (cf.contDiffAt.of_le (by decide))]
  simp only [boxJet,map_sum,map_smul]

variable {K : ℝ} (k : K ≠ 0) {J : X → Jet2 E} (h : ∀ y, J y = scaleJ K⁻¹ (j2 f y))
include k h

lemma scale_map (L : E →L[ℝ] ℝ) (x : X) (i j : Fin 4) :
    pd i (L ∘ f) = ((K • L).comp (middle i)) ∘ J ∧
    hess (L ∘ f) x i j = K^2 * (L.comp (top i j)) (J x) := by
  constructor
  · funext y
    rw [Function.comp_apply,h]
    refine (pd_clm_comp L (cf.differentiable (by decide) y)).trans ?_
    change _ = K * L (K⁻¹ • pd i f y)
    rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ k]
  · rw [hess_clm L (cf.contDiffAt.of_le (by decide)),h]
    change _ = K^2 * L ((K⁻¹)^2 • hess f x i j)
    rw [map_smul,smul_eq_mul,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ k)]

lemma spin_map (c : ContDiff ℝ ∞ J) (L : E →L[ℝ] ℝ) (x : X) (i : Idx) (j : Fin 4) :
    spin i (pd j (L ∘ f)) x = K * (L.comp (middle j)) (spin i J x) := by
  rw [(scale_map cf k h L x j j).1,← map_spin _ c.contDiffAt]
  rfl

end

lemma narrow {g : Hy (Z → E)} {M : Hy ℝ} {J : Hy (X → Jet2 E)} {G : Hy Mat4} {c : Hy ℝ}
    (t : ScaleOK W s L) (f : Ev (Field g))
    (e : Ev (ContDiff ℝ ∞ J ∧ ∀ y, J y = scaleJ W.K⁻¹ (j2 (emit g) y)))
    (jet : r * ‖J x‖ ≲[W.sub] L*s^8*M)
    (ang : ∀ i, r * ‖spin i J x‖ ≲[W.sub] L*s^4*M)
    (small : r ≲[W.sub] W.a^2 / s)
    (cost : ‖G - c • eta 4‖ ≲[W.sub] r + W.a^2)
    (opt : ∀ j, symb G (grad (cone j) x) ≲[W.sub] W.a^2 * pitch W x) :
    W.a^2 * r^2 * ‖boxJet G (hess (emit g) x)‖ ≲[W.sub] s^3*M := by
  suffices ‖(W.a^2 * r^2) • boxJet G (hess (emit g) x)‖ ≲[W.sub] s^3*M by
    vgrow [this]
  refine read_pay fun l => ?_
  let d := read l
  have h : Ev (read l ((W.a^2 * r^2) • boxJet G (hess (emit g) x)) =
      W.a^2 * r^2 * boxJet G (hess (d ∘ emit g) x)) :=
    f.mono fun h => by rw [map_smul,box_map (emit_cd h)]; rfl
  suffices W.a^2 * r^2 * boxJet G (hess (d ∘ emit g) x) ≲[W.sub] s^3*M by ugrow [this,h]
  refine narrow_scalar t ?_ ?_ ?_ small cost opt
  · filter_upwards [f] with _ f
    rw [emit_pull f]
    exact ⟨hsym (field_comp d f).dt.plane_cd.contDiffAt, plane_wave (field_comp d f).dt x⟩
  · refine cost_pi fun i => cost_pi fun j => ?_
    have p := (f.and (e.and W.K_pos)).mono fun h =>
      (scale_map (emit_cd h.1) h.2.2.ne' h.2.1.2 d x i j).2
    ugrow [p,cost_cl _ (d.comp (top i j)) (J x),jet]
  · intro i j
    have p := (f.and (e.and W.K_pos)).mono fun h =>
      spin_map (emit_cd h.1) h.2.2.ne' h.2.1.2 h.2.1.1 d x i j
    ugrow [p,cost_cl _ (d.comp (middle j)) (spin i J x),ang i]

/-! ### Forming the whole plane jet and reducing to axis hypotheses -/

section
variable {K : ℝ} {g : Z → E}
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
variable {i : Fin 4} {l m : E →L[ℝ] D}

def Rung (K : ℝ) (g : Z → E) (l : E →L[ℝ] D) (i : Fin 4) (m : E →L[ℝ] D) :=
  ∀ z, round z → m (g z) = qi i z • l (high K g z)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
lemma Rung.high (a : Rung K g l i m) (h : Field g) : Rung K (high K g) l i m := by
  intro z hz
  have v := field_comp l (field_high h K)
  have e := dz_on hz ((field_comp m h).sm hz) ((v.smul (qi_sm i)).sm hz) tt (.of_forall a)
  rw [dz_comp m h _ hz,dz_smul (qi_sm i hz) (v.sm hz),dz_comp _ (field_high h K) _ hz,
    ← Dt,← Dt,dt_qi,zero_smul,zero_add] at e
  change m (K⁻¹ • Dt g z) = _ • l (K⁻¹ • _)
  rw [map_smul,e,map_smul,smul_comm]

lemma Rung.emit_step (a : Rung K g l i m) (h : Field g) (k : K ≠ 0) :
    pd i (l ∘ emit g) = (K • m) ∘ emit g := by
  funext x; refine read_eq fun j => ?_
  let L := (read j).comp l
  let M := (read j).comp (K • m)
  have e := pd_clm_comp (read j)
    ((l.contDiff.comp (emit_cd h)).differentiable (by decide) x) (i := i)
  rw [← e]
  change pd i (L ∘ emit g) x = (M ∘ emit g) x
  rw [emit_pull h,emit_pull h,pd_plane (field_comp L h).dt]
  unfold plane
  refine integral_congr_ae (sphere_ae.mono fun n hn => ?_)
  let z := listen x n
  have hz : round z := hn
  have s : Dt (Dt (L ∘ g)) z = L (Dt (Dt g) z) :=
    map_dz L h.dt (field_comp L h).dt (fun _ hz => dz_comp L h _ hz) hz tt
  change _ * Dt (Dt (L ∘ g)) z = dz vt (M ∘ g) z
  rw [dz_comp M h _ hz,s]
  have t := a.high h z hz
  have t2 : Dt (Flat.high K g) z = K⁻¹ • Dt (Dt g) z := by
    unfold Flat.high
    rw [Dt,dz_smul contDiffAt_const (h.dt.sm hz),dz_const,zero_smul,zero_add]
  change m (K⁻¹ • Dt g z) = _ • l (K⁻¹ • _) at t
  rw [t2] at t
  have v := congrArg (read j) t
  simp only [map_smul,smul_eq_mul] at v
  field_simp at v
  change qi i z * read j (l (Dt (Dt g) z)) = read j (K • m (Dt g z))
  rw [map_smul,smul_eq_mul]
  exact v.symm

structure Ladder (K : ℝ) (J : Z → Jet2 E) : Prop where
  first (i : Fin 4) : Rung K J low i (middle i)
  next (i j : Fin 4) : Rung K J (middle j) i (top i j)

omit [FiniteDimensional ℝ E] in
lemma Ladder.high {J : Z → Jet2 E} (a : Ladder K J) (h : Field J) :
    Ladder K (high K J) :=
  ⟨fun i => (a.first i).high h, fun i j => (a.next i j).high h⟩

lemma Ladder.jet {J : Z → Jet2 E} (a : Ladder K J) (h : Field J) (k : K ≠ 0) (x : X) :
    emit J x = scaleJ K⁻¹ (j2 (emit (low ∘ J)) x) := by
  rw [emit_map h (field_comp low h) low (fun _ _ => rfl)]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_)
  · change middle i (emit J x) = K⁻¹ • pd i (low ∘ emit J) x
    rw [(a.first i).emit_step h k]
    exact (inv_smul_smul₀ k _).symm
  change top i j (emit J x) = K⁻¹^2 • pd i (pd j (low ∘ emit J)) x
  rw [(a.first j).emit_step h k]
  have c := (middle j).contDiff.comp (emit_cd h)
  let m := K • ContinuousLinearMap.id ℝ E
  change _ = _ • pd i (fun y => m ((middle j ∘ emit J) y)) x
  rw [pd_clm_comp m (c.differentiable (by decide) x),(a.next i j).emit_step h k]
  change _ = K⁻¹^2 • K • K • top i j (emit J x)
  rw [sq,mul_smul,inv_smul_smul₀ k,inv_smul_smul₀ k]

end

def center (K : ℝ) (g : Z → E × E) (z : Z) : Jet2 E :=
  let a := wavelet (g z) (K*z.2.1)
  let b := wavelet (g z) (K*z.2.1 + π/2)
  ((b,modGrad (q z.2.2) (-a)), topHess (q z.2.2) (-b))

omit [FiniteDimensional ℝ E] in
lemma pair_center (K : ℝ) (g : Z → E × E) {x : X} (hx : 0 < radius x) :
    pair K g x = entry (center K g) true x - entry (center K g) false x := by
  simp only [pair,Fintype.sum_bool,ideal,eye_grad hx,qv_eq]
  simp only [sign,Bool.false_eq_true,↓reduceIte,neg_smul,one_smul,sub_eq_add_neg]
  simp [eye,center,entry,sign]

def shoot (K : ℝ) (J : Z → Jet2 E) := emit (low ∘ high K J)

structure Roll (W : Scale) (s L : Hy ℝ) (g : Hy (Z → (V₀) × (V₀)))
    (J : Hy (Z → Jet2 (V₀))) (v : Hy (X → (V₀) × (V₀))) : Prop extends ScaleOK W s L where
  start : Volume W s L J
  step : Volume W s L (high W.K J)
  ladder : Ev (Ladder W.K J)
  approx : Quiet W (high W.K J - center W.K g) W.K⁻¹
  center : Ev (Sm (center W.K g))
  tone : Ev (∀ x, shoot W.K J x = wavelet (v x) (W.K*x 0))
  support : Ev (∀ x b, radius x < b →
    (∀ (t : ℝ), |t-x 0| < b → ∀ n, circle n → g (0,t,n) = 0) → v x = 0)
  smooth : Ev (ContDiff ℝ ∞ v)
  crude : ∃ A : Hy ℝ, (A ≲[W.poly] 1) ∧ ∀ x : Hy X, Loupe W x A v

lemma plugs {P Q : Hy X → Hy ℝ → Prop} (h : RingMajor W P)
    (k : RingMajor W fun x M => P @x @M → Q @x @M) : RingMajor W Q :=
  Major.mp h k

lemma pins {P : Hy X → Hy ℝ → Prop} (h : ∀ x M, P x M) : RingMajor W P :=
  Major.of_forall (fun _ _ => h _ _)

lemma Roll.result {g J v} (p : Roll (I := I) W s L g J v) :
    ∃ a, Result W s L g a := by
  obtain ⟨F,q⟩ := ev_exists.mp ((p.start.field.and W.K_pos).mono fun h => exists_stack h.1 h.2)
  let a : Hy (Plate I) := ⟨v,shoot W.K J,pen F⟩
  let u : Hy (Z → Jet2 (V₀)) := high W.K J
  have f := p.step.field.mono fun h => field_comp low h
  refine ⟨a, p.smooth.and (f.mono fun h => emit_cd h), p.tone,p.support,p.crude,
    q.mono (fun h _ _ n => pen_cd h n _),?_⟩
  have exactJ : Ev (ContDiff ℝ ∞ (emit u) ∧ ∀ x, emit u x = scaleJ W.K⁻¹ (j2 a.wave x)) := by
    filter_upwards [p.ladder,p.start.field,p.step.field,W.K_pos] with _ h t b k
    exact ⟨emit_cd b,(h.high t).jet b k.ne'⟩
  have mid := entry_ring ((p.step.field.and p.center).mono fun h _ hz =>
    (h.1.sm hz).sub (h.2 hz)) p.approx
  have ang : RingMajor W fun x M => ∀ i, Band x →
      rr W.K x * ‖spin i (emit u) x‖ ≲[W.sub] L*s^4*M := by
    apply ring_all; intro i
    exact spin_cost p.step.field i (p.step.first i)
  refine plugs ang (plugs (opened_room W) (plugs (scratch_price p.start q)
    (plugs (pen_price p.start q) (plugs (mid false) (plugs (mid true)
      (plugs (emit_cost p.step.field p.step.value) (pins ?_)))))))
  intro x M j t n i d room rot band
  have paintEq : Ev (rr W.K x • emit u x = paint W.K a.wave x) :=
    exactJ.mono fun h => by rw [h.2]; rfl
  refine ⟨?_, fun sm _ _ co op => narrow p.toScaleOK f exactJ (j band)
    (fun i => rot i band) sm co op,fun o k => i k band o,d band,?_⟩
  · vgrow [j band,paintEq]
  intro o
  let r1 : Hy (Jet2 (V₀)) := rr W.K x • emit u x -
      (entry u true x - entry u false x) - pitch W x • scratch (pen F) x
  let r2 : Hy (Bool → Jet2 (V₀)) := fun b => entry (u - Flat.center W.K g) b x
  have e1 : ‖r1‖ ≲[W.sub] W.K⁻¹ := accuracy p.start q band o
  have et : ‖r2 true‖ ≲[W.sub] W.K⁻¹*M := t band o
  have en : ‖r2 false‖ ≲[W.sub] W.K⁻¹*M := n band o
  have e : Ev (paint W.K a.wave x - pair W.K g x - pitch W x • scratch a.ink x =
      r1 + r2 true - r2 false) := by
    filter_upwards [paintEq,opened_pos o] with _ h z
    rw [← h,pair_center _ _ z]
    simp only [r1,r2,entry,Pi.sub_apply,a]
    abel
  vgrow [e,e1,et,en,room band o]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat
