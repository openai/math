module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Euler

/-!
# Slots in charge variables

Scale invariances. Normalized prices on first- and second-order jets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator TensorRing.Gen
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

def Straight (f : E → F) : Prop := ∀ x v, Track f x v (f x) (f v)

section
variable {A : E → F} {B : G → H} {f : E → G} {g : F → H}

theorem Straight.smooth (h : Straight A) (x : E) : SmoothNear A x := (h x 0).smooth

theorem Straight.smul (h : Straight A) (r : ℝ) (x) : A (r • x) = r • A x := by
  rw [← (h 0 _).slope, map_smul, (h 0 x).slope]

theorem straight_smul (r : ℝ) : Straight (fun x : E => r • x) := by
  intro x v; bill_track; simp

theorem commute_d (hA : Straight A) (hB : Straight B) {x}
    (hf : SmoothNear f x) (hg : SmoothNear g (A x))
    (e : ∀ᶠ y in 𝓝 x, g (A y) = B (f y)) (v) :
    fderiv ℝ g (A x) (A v) = B (fderiv ℝ f x v) :=
  ((hA x v).thenApply (hg.track _)).slope.symm.trans
    ((step_congr e).trans ((hf.track v).thenApply (hB ..)).slope)

theorem commute_dd (hA : Straight A) (hB : Straight B) {x}
    (hf : SmoothNear f x) (hg : SmoothNear g (A x))
    (e : ∀ᶠ y in 𝓝 x, g (A y) = B (f y)) (u v) :
    fderiv ℝ (fderiv ℝ g) (A x) (A u) (A v) = B (fderiv ℝ (fderiv ℝ f) x u v) := by
  have r : ∀ᶠ y in 𝓝 x, fderiv ℝ g (A y) (A v) = B (fderiv ℝ f y v) := by
    filter_upwards [hf.eventually, (hA.smooth x).continuousAt hg.eventually,
      eventually_eventually_nhds.mpr e] with y fy gy ey
    exact commute_d hA hB fy gy ey v
  have a := step_congr (v := u) r
  unfold Straight at hA hB
  refine Eq.trans ?_ (a.trans ?_) <;> bill_diff <;> simp

/-- Linear transformation together with derivative rescaling. -/
def withZoom (β : ℝ) (A : E → F) (j : Jet E) : Jet F :=
  (A j.1, fun i => β • A (j.2 i))

theorem Straight.withZoom (hA : Straight A) (β) : Straight (withZoom β A) := by
  intro x v
  unfold Straight at hA
  unfold Bill.withZoom
  bill_track
  simp

theorem commute_jet (β) (hA : Straight A) (hB : Straight B) {j}
    (hf : SmoothNear f j.1) (hg : SmoothNear g (A j.1))
    (e : ∀ᶠ y in 𝓝 j.1, g (A y) = B (f y)) :
    prolong g (withZoom β A j) = withZoom β B (prolong f j) := by
  simp only [prolong, withZoom, map_smul, commute_d hA hB hf hg e, e.self_of_nhds]
end

theorem smatInv {I : Type} [Fintype I] [DecidableEq I]
    {r : ℝ} (h : r ≠ 0) (m : Matrix I I ℝ) :
    (r • m)⁻¹ = r⁻¹ • m⁻¹ := by
  have e : (r • (1 : Matrix I I ℝ))⁻¹ = r⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ h, one_smul])
  rw [show r • m = (r • (1 : Matrix I I ℝ)) * m by rw [smul_mul_assoc, one_mul],
    Matrix.mul_inv_rev, e, mul_smul_comm, mul_one]

variable {α : ℝ}

def scaleSmear (α : ℝ) (ξ : Smear) : Smear := (α*ξ.1, ξ.2)

def scaleState (α : ℝ) (b : State) : State := (α^2 • b.1, scaleSmear α b.2)

theorem scaleState_straight (α) : Straight (scaleState α) := by
  intro x v
  unfold scaleState scaleSmear
  bill_track
  simp

theorem metric_scale (α b) : metric (scaleState α b) = α^2 • metric b := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    bill_entries [metric, scaleState, scaleSmear] <;> tensor_ring!

theorem shift_scale (h : α ≠ 0) (g) : shift (α • g) = shift g := by
  funext i
  bill_entries [shift, show space (α • g) = α • space g from rfl, smatInv h]
  tensor_ring! [mul_inv_cancel₀ h]

theorem lapseSq_scale (h : α ≠ 0) (g) : lapseSq (α • g) = α * lapseSq g := by
  bill_entries [lapseSq, shift_scale h]
  tensor_ring

theorem det_smul_ne {γ : M3} (h : α ≠ 0) (h' : γ.det ≠ 0) : (α • γ).det ≠ 0 := by
  rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ h) h'

theorem Chart.smul {g} (hg : Chart g) (h : 0 < α) : Chart (α • g) :=
  ⟨det_smul_ne h.ne' hg.ne, by rw [lapseSq_scale h.ne']; exact mul_pos h hg.pos⟩

theorem readADM_scale (h : 0 < α) (g) : readADM (α^2 • g) = scaleState α (readADM g) := by
  rw [readADM, shift_scale (pow_ne_zero _ h.ne'), lapseSq_scale (pow_ne_zero _ h.ne'),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
  rfl

def scaleNet (α β : ℝ) (w : Net) : Net :=
  ((α^2 • w.1.1, (fun i => β • α^2 • w.1.2.1 i), β • w.1.2.2),
   scaleSmear α w.2.1, fun i => β • scaleSmear α (w.2.2 i))

theorem scaleNet_straight (α β) : Straight (scaleNet α β) := by
  intro x v
  unfold scaleNet scaleSmear
  bill_track
  simp

theorem lie_scale (α β w) : lie (scaleNet α β w) = (α^2*β) • lie w := by
  ext
  bill_entries [lie, scaleNet, scaleSmear]
  tensor_ring!

theorem vol_scale (h : 0 < α) (γ : M3) : vol (α^2 • γ) = α^3 * vol γ := by
  rw [vol, Matrix.det_smul, show Fintype.card I3 = 3 from rfl, pow_right_comm,
    abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg h.le _), vol]

private theorem kinetic_scale (h : 0 < α) (β w) :
    kinetic (scaleNet α β w) = (α*β)^2 * kinetic w := by
  bill_entries [kinetic, lower, mom, EE.pair, scaleNet, scaleSmear, vol_scale h,
    div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ h.ne']

private theorem potential_scale (h : 0 < α) (β Λ w) :
    potential ((β/α)^2*Λ) (scaleNet α β w) = (α*β)^2 * potential Λ w := by
  have e : EE.christ (scaleNet α β w).1.1⁻¹ (scaleNet α β w).1.2.1 =
      β • EE.christ w.1.1⁻¹ w.1.2.1 := by
    ext
    bill_entries [EE.christ, scaleNet, smatInv (pow_ne_zero 2 h.ne'), ← inv_pow]
    tensor_ring! [mul_inv_cancel₀ h.ne']
  simp only [potential, e]
  bill_entries [quad, surface, scaleNet, scaleSmear, vol_scale h,
    smatInv (pow_ne_zero 2 h.ne'), div_eq_mul_inv, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ h.ne']

theorem ham_scale (h : 0 < α) (β Λ w) :
    ham ((β/α)^2*Λ) (scaleNet α β w) = (α*β)^2 * ham Λ w := by
  rw [ham, ham, potential_scale h, kinetic_scale h, lie_scale]
  bill_entries [EE.pair, mom, scaleNet]
  tensor_ring!

theorem setup_scale (α β j p) :
    setup (withZoom β (scaleState α) j) (β • p) = scaleNet α β (setup j p) :=
  rfl

theorem extrinsic_scale (h : 0 < α) (β j) :
    extrinsic (withZoom β (scaleState α) j) = (α*β) • extrinsic j := by
  rw [extrinsic, show (0:M3) = β • 0 from (smul_zero β).symm, setup_scale, lie_scale]
  ext
  bill_entries [extrinsic, withZoom, scaleState, scaleSmear, mul_inv_rev]
  tensor_ring! [mul_inv_cancel₀ h.ne']

theorem momentum_scale (h : 0 < α) (β j) :
    momentum (withZoom β (scaleState α) j) = β • momentum j := by
  rw [momentum, momentum, extrinsic_scale h]
  ext
  bill_entries [withZoom, scaleState, vol_scale h, raise, EE.pair,
    smatInv (pow_ne_zero 2 h.ne'), ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ h.ne']

theorem canon_scale (h : 0 < α) (β j) :
    canon (withZoom β (scaleState α) j) = scaleNet α β (canon j) := by
  rw [canon, momentum_scale h, setup_scale, canon]

/-- Base net from a spacetime metric jet. Its derivative gives
the packet of variations with associated canonical momentum. -/
def socket (j : Jet M4) : Net := canon (prolong readADM j)

@[bill_rule]
theorem smooth_socket {j} (h : Chart j.1) : SmoothNear socket j :=
  (smooth_canon h.proper).comp (smooth_prolong (smooth_readADM h))

theorem socket_scale (h : 0 < α) (β) {j} (hg : Chart j.1) :
    socket (withZoom β (α^2 • ·) j) = scaleNet α β (socket j) := by
  rw [socket, socket,
    commute_jet β (straight_smul _) (scaleState_straight α)
      (smooth_readADM hg) (smooth_readADM (hg.smul (pow_pos h 2)))
      (.of_forall (readADM_scale h)), canon_scale h]

def normalize (α β : ℝ) (u : Net) := (α*β)⁻¹ • scaleNet α β u

variable {β : ℝ}

theorem form_normalize (h : 0 < α) (k : 0 < β) {w : Net} (hw : w.1.1.det ≠ 0)
    (Λ u v) :
    form ((β/α)^2*Λ) (scaleNet α β w) (normalize α β u) (normalize α β v) =
    form Λ w u v := by
  have s : (scaleNet α β w).1.1.det ≠ 0 := det_smul_ne (pow_ne_zero 2 h.ne') hw
  rw [normalize, normalize, map_smul, map_smul, smul_apply, form,
    commute_dd (scaleNet_straight α β) (straight_smul ((α*β)^2)) (smooth_ham Λ hw)
      (smooth_ham _ s) (.of_forall (ham_scale h β Λ))]
  rw [smul_smul, smul_smul, show _ * (α*β)^2 = (1 : ℝ) by field_simp, one_smul, form]

theorem seat_normalize (α β u) :
    seat (normalize α β u) = (α*β)⁻¹ • scaleState α (seat u) := rfl

theorem metric_normalize (h : 0 < α) (k : 0 < β) (b u) :
    fderiv ℝ metric b (seat u) = (β/α) •
      fderiv ℝ metric (scaleState α b) (seat (normalize α β u)) := by
  rw [seat_normalize, map_smul,
    commute_d (scaleState_straight α) (straight_smul (α^2)) (smooth_metric b)
      (smooth_metric _) (.of_forall (metric_scale α)),
    smul_smul, smul_smul, show _ * α^2 = (1 : ℝ) by field_simp, one_smul]

theorem second_normalize (h : 0 < α) (k : 0 < β) (b u v) :
    second b (seat u) (seat v) = β^2 •
      second (scaleState α b) (seat (normalize α β u)) (seat (normalize α β v)) := by
  unfold second
  rw [seat_normalize, seat_normalize, map_smul, map_smul, smul_apply,
    commute_dd (scaleState_straight α) (straight_smul (α^2)) (smooth_metric b)
      (smooth_metric _) (.of_forall (metric_scale α)),
    smul_smul, smul_smul, smul_smul, show _ * α^2 = (1 : ℝ) by field_simp, one_smul]

theorem packet_normalize (h : 0 < α) (β) {j} (hg : Chart j.1) (v) :
    fderiv ℝ socket (withZoom β (α^2 • ·) j) (withZoom β ((α/β) • ·) v) =
    normalize α β (fderiv ℝ socket j v) := by
  have e : withZoom β ((α/β) • ·) v = (α*β)⁻¹ • withZoom β (α^2 • ·) v := by
    ext <;> bill_entries [withZoom, div_eq_mul_inv, mul_inv_rev] <;>
      tensor_ring [mul_inv_cancel₀ h.ne']
  rw [e, map_smul]
  exact congrArg _ (commute_d ((straight_smul (α^2)).withZoom β) (scaleNet_straight _ _)
    (smooth_socket hg) (smooth_socket (hg.smul (pow_pos h 2)))
    ((continuousAt_fst.eventually hg.near).mono fun _ g => socket_scale h β g) v)

/-! ## Smooth coefficients -/

section
theorem smooth_partial {f : E → F → G} {g : E → F} {x}
    (hf : SmoothNear (fun p : E × F => f p.1 p.2) (x,g x)) (hg : SmoothNear g x) :
    SmoothNear (fun y => fderiv ℝ (f y) (g y)) x := by
  have e := ((continuousAt_id.prodMk hg.continuousAt).eventually hf)
  exact (e.and hg).mono fun _ h => ContDiffAt.fderiv h.1 h.2 (by simp)

/-- Bundle smooth linear operations via the derivative at zero. -/
def op (f : F → G) : F →L[ℝ] G := fderiv ℝ f 0

theorem Straight.op {f : F → G} (hf : Straight f) (x) : op f x = f x := (hf 0 x).slope

@[bill_rule]
theorem smooth_op {f : E → F → G} {x}
    (hf : SmoothNear (fun p : E × F => f p.1 p.2) (x,0)) :
    SmoothNear (fun y => op (f y)) x :=
  smooth_partial hf (by bill_track)

@[bill_rule]
theorem smooth_clm_comp {f : E → G →L[ℝ] H} {g : E → F →L[ℝ] G} {x}
    (hf : SmoothNear f x) (hg : SmoothNear g x) :
    SmoothNear (fun y => (f y).comp (g y)) x :=
  (Eventually.and hf hg).mono fun _ h => h.1.clm_comp h.2

def pull (Q : F →L[ℝ] F →L[ℝ] G) (A : E →L[ℝ] F) :=
  ((ContinuousLinearMap.compL ℝ E F G).flip A).comp (Q.comp A)

theorem pull_apply (Q : F →L[ℝ] F →L[ℝ] G) A (u v : E) :
    pull Q A u v = Q (A u) (A v) := rfl

@[bill_rule]
theorem smooth_pull {Q : H → F →L[ℝ] F →L[ℝ] G} {A : H → E →L[ℝ] F} {x}
    (h : SmoothNear Q x) (k : SmoothNear A x) :
    SmoothNear (fun y => pull (Q y) (A y)) x := by
  unfold pull
  bill_track

/-- Apply a family of operators to jets. -/
def liftOp (A : E → F →L[ℝ] G) (j : Jet E) : Jet F →L[ℝ] Jet G :=
  op (fun v => (A j.1 v.1, fun i => fderiv ℝ A j.1 (j.2 i) v.1 + A j.1 (v.2 i)))

theorem liftOp_apply (A : E → F →L[ℝ] G) j v :
    liftOp A j v = (A j.1 v.1, fun i => fderiv ℝ A j.1 (j.2 i) v.1 + A j.1 (v.2 i)) := by
  apply Straight.op
  intro x u
  bill_track

@[bill_rule]
theorem smooth_liftOp {A : E → F →L[ℝ] G} {j} (h : SmoothNear A j.1) :
    SmoothNear (liftOp A) j := by
  unfold liftOp
  bill_track

theorem jet_apply {A : E → F →L[ℝ] G} {f : X4 → E} {v : X4 → F} {x}
    (h : SmoothNear A (f x)) (hf : SmoothNear f x) (hv : SmoothNear v x) :
    jet (fun y => A (f y) (v y)) x = liftOp A (jet f x) (jet v x) := by
  rw [liftOp_apply]
  exact Prod.ext rfl (funext fun i => (((hf.track _).thenApply (h.track _)).app (hv.track _)).slope)
end

/-- Normalized wall defining function, lapse weight, compact metric. -/
abbrev Ink := ℝ × ℝ × M4
abbrev Plate := Jet Ink

structure Nice (i : Ink) : Prop where
  z : i.1 ≠ 0
  w : i.2.1 ≠ 0
  bar : Chart i.2.2

theorem Nice.near {i} (h : Nice i) : ∀ᶠ j in 𝓝 i, Nice j := by
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds h.z),
    continuousAt_snd.fst.eventually (eventually_ne_nhds h.w),
    continuousAt_snd.snd.eventually h.bar.near] with j a b c
  exact ⟨a,b,c⟩

def full (i : Ink) : M4 := (i.1^2)⁻¹ • i.2.2

theorem Nice.full {i} (h : Nice i) : Chart (full i) :=
  h.bar.smul (inv_pos.mpr (sq_pos_of_ne_zero h.z))

@[bill_rule]
theorem smooth_full {i} (h : Nice i) : SmoothNear full i := by
  unfold full
  bill_track
  exact pow_ne_zero _ h.z

def dress (p : Plate) (u : Net) : Net :=
  ((u.1.1, (fun i => u.1.2.1 i - (p.2 i.succ).1 • u.1.1), u.1.2.2),
   (p.1.2.1*u.2.1.1, u.2.1.2),
   fun i => ((p.2 i.succ).2.1*u.2.1.1 + p.1.2.1*(u.2.2 i).1,
     (u.2.2 i).2 + (p.2 i.succ).1 • u.2.1.2))

/-- From raw samples (zeroth order state variables divided by ℓ,
derivative and momentum variables as is), to the normalized variation slot. -/
def wire (p : Plate) := op (dress p)

theorem wire_apply (p u) : wire p u = dress p u := by
  apply Straight.op
  intro x v
  unfold dress
  bill_track
  simp

@[bill_rule]
theorem smooth_wire (p) : SmoothNear wire p := by
  unfold wire dress; bill_track

def undress (p : Plate) (u : Net) : Net :=
  let s := p.1.2.1⁻¹
  let n := s*u.2.1.1
  ((u.1.1, (fun i => u.1.2.1 i + (p.2 i.succ).1 • u.1.1), u.1.2.2),
   (n, u.2.1.2),
   fun i => (s*((u.2.2 i).1 - (p.2 i.succ).2.1*n),
     (u.2.2 i).2 - (p.2 i.succ).1 • u.2.1.2))

def unwire (p : Plate) := op (undress p)

theorem unwire_apply (p u) : unwire p u = undress p u := by
  apply Straight.op
  intro x v
  unfold undress
  bill_track
  simp

theorem unwire_wire {p} (h : Nice p.1) (u) : unwire p (wire p u) = u := by
  ext <;> bill_entries [unwire_apply, wire_apply, undress, dress] <;>
    tensor_ring [mul_inv_cancel₀ h.w]

@[bill_rule]
theorem smooth_unwire {p} (h : Nice p.1) : SmoothNear unwire p := by
  unfold unwire undress
  bill_track
  exact h.w

def rate (q : ℝ × Plate) :=
  pull (form q.1 (socket (prolong full q.2))) (wire q.2)

theorem smooth_partial2 {f : E → F → G} {g : E → F} {x}
    (hf : SmoothNear (fun p : E × F => f p.1 p.2) (x,g x)) (hg : SmoothNear g x) :
    SmoothNear (fun y => fderiv ℝ (fderiv ℝ (f y)) (g y)) x := by
  refine smooth_partial (f := fun y => fderiv ℝ (f y)) ?_ hg
  refine smooth_partial (f := fun p : E × F => f p.1) (g := fun p => p.2) ?_ (by bill_track)
  have e : SmoothNear (fun p : (E × F) × F => (p.1.1,p.2)) ((x,g x),g x) := by bill_track
  exact Cal.SmoothNear.comp (x := _) (g := fun p : (E × F) × F => (p.1.1,p.2)) hf e

theorem smooth_form_joint {a : E → ℝ} {f : E → Net} {x}
    (ha : SmoothNear a x) (hf : SmoothNear f x) (h : (f x).1.1.det ≠ 0) :
    SmoothNear (fun y => form (a y) (f y)) x := by
  refine smooth_partial2 (f := fun y => ham (a y)) ?_ hf
  bill_track [smooth_ham_joint]
  exact h

@[bill_rule]
theorem smooth_rate {q} (h : Nice q.2.1) : SmoothNear rate q := by
  unfold rate
  bill_track [smooth_form_joint] <;> first | exact h | exact h.full | exact h.full.ne

theorem rate_symm {q} (h : Nice q.2.1) (u v) : rate q u v = rate q v u := by
  rw [rate, pull_apply, pull_apply]
  exact form_symm (w := socket (prolong full q.2)) _ h.full.ne _ _

def stamp (p : Plate) :=
  (fderiv ℝ metric (readADM (full p.1))).comp ((op seat).comp (wire p))

def stamp2 (p : Plate) :=
  pull (second (readADM (full p.1))) ((op seat).comp (wire p))

def decode (p : Plate) :=
  (unwire p).comp (fderiv ℝ socket (prolong full p))

@[bill_rule]
theorem smooth_stamp {p} (h : Nice p.1) : SmoothNear stamp p := by
  unfold stamp; bill_track <;> first | exact h | exact h.full

@[bill_rule]
theorem smooth_stamp2 {p} (h : Nice p.1) : SmoothNear stamp2 p := by
  unfold stamp2 second; bill_track <;> first | exact h | exact h.full

@[bill_rule]
theorem smooth_decode {p} (h : Nice p.1) : SmoothNear decode p := by
  unfold decode; bill_track <;> first | exact h | exact h.full

theorem stamp_eq (p u) : stamp p u =
    fderiv ℝ metric (readADM (full p.1)) (seat (wire p u)) := by
  rw [stamp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Straight.op track_seat]

theorem stamp2_eq (p u v) : stamp2 p u v =
    second (readADM (full p.1)) (seat (wire p u)) (seat (wire p v)) := by
  simp only [stamp2, pull_apply, ContinuousLinearMap.comp_apply, Straight.op track_seat]

/-! ## Gauge decoding -/

def act (p : Plate) := op (fun X => drag X (prolong full p))

theorem act_apply (p X) : act p X = drag X (prolong full p) := by
  apply Straight.op
  intro x v
  bill_track
  ext
  bill_entries [drag, EE.lieCov]
  tensor_ring!

@[bill_rule]
theorem smooth_act {p} (h : Nice p.1) : SmoothNear act p := by
  unfold act; bill_track; exact h

def wrap (i : Ink) (ξ : Smear) : Smear := (i.2.1 * ξ.1, i.1 • ξ.2)

def speaker (i : Ink) := op (fun ξ => vector (readADM (full i)) (wrap i ξ))

@[bill_rule]
theorem smooth_speaker {i} (h : Nice i) : SmoothNear speaker i := by
  unfold speaker vector wrap
  bill_track <;> first | exact h | exact h.full | exact h.full.proper.pos.ne'

theorem speaker_apply (i ξ) :
    speaker i ξ = vector (readADM (full i)) (wrap i ξ) := by
  apply Straight.op
  intro x v
  unfold vector wrap
  bill_track
  simp

def decoder (p : Jet Plate) :=
  (decode p.1).comp ((liftOp act p).comp (liftOp (liftOp speaker) p))

@[bill_rule]
theorem smooth_decoder {p} (h : Nice p.1.1) : SmoothNear decoder p := by
  unfold decoder
  bill_track <;> exact h

/-! ## Sampling spacetime fields -/

@[bill_rule]
theorem track_sp (x v : X4) : Track (@sp 3) x v (sp x) (sp v) := by unfold sp; bill_track

theorem sqR_pos (x : X3) : 0 < 1 + x ⬝ᵥ x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem r_pos (x : X3) : 0 < R x := Real.sqrt_pos.mpr (sqR_pos _)

@[bill_rule]
theorem smooth_R (x) : SmoothNear R x := by
  unfold R dotProduct
  bill_track
  exact (sqR_pos _).ne'

@[bill_rule]
theorem smooth_z (m x) : SmoothNear (z m) x := by unfold z dotProduct; bill_track

@[bill_rule]
theorem smooth_ℓ (m x) : SmoothNear (ℓ m) x := by unfold ℓ; bill_track

theorem jet_congr {x : X4} {f g : X4 → E} (e : f =ᶠ[𝓝 x] g) : jet f x = jet g x :=
  Prod.ext e.self_of_nhds (funext fun _ => step_congr e)

def focus (β : ℝ) (x y : X4) : X4 := x + β • y

@[simp] theorem focus_zero (β x) : focus β x 0 = x := by simp [focus]

@[bill_rule]
theorem track_focus (β x y v) :
    Track (focus β x) y v (focus β x y) (β • v) := by
  unfold focus; bill_track; simp

theorem jet_focus {x y} {f : X4 → E} (h : SmoothNear f (focus β x y)) (c : ℝ) :
    jet (fun a => c • f (focus β x a)) y =
    withZoom β (c • ·) (jet f (focus β x y)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change step _ _ _ = β • c • fderiv ℝ f _ _
  bill_diff
  rw [map_smul, zero_smul, zero_add, smul_comm]

theorem jet_focus_zero {x} {f : X4 → E} (h : SmoothNear f x) (β c : ℝ) :
    jet (fun a => c • f (focus β x a)) 0 = withZoom β (c • ·) (jet f x) := by
  rw [jet_focus, focus_zero]
  simpa

/-- Wall ratio. Polynomial extension to the wall itself. -/
def wall (m : ℝ) (x y : X3) : ℝ :=
  1 - m^2/4 * R x * (2 * (x ⬝ᵥ y) + ℓ m x * (y ⬝ᵥ y))

theorem wall_zero (m x) : wall m x 0 = 1 := by simp [wall]

theorem wall_eq (m) (x y : X4) :
    z m (sp (focus (ℓ m (sp x)) x y)) = z m (sp x) * wall m (sp x) (sp y) := by
  bill_entries [z, wall, ℓ, dotProduct, sp, focus]
  tensor_ring!

@[bill_rule]
theorem smooth_wall (m) {x : E} {f g : E → X3}
    (h : SmoothNear f x) (k : SmoothNear g x) :
    SmoothNear (fun y => wall m (f y) (g y)) x := by
  unfold wall dotProduct; bill_track

structure Scene where
  m : ℝ
  Λ : ℝ
  w : X3 → ℝ
  bar : X4 → M4

abbrev Duo := Phase × Smear
abbrev Script := X4 → Duo

namespace Scene
variable (s : Scene)

def ink (x : X4) : Ink := (z s.m (sp x), s.w (sp x), s.bar x)

def g (x : X4) := full (s.ink x)
def b (x : X4) := readADM (s.g x)

abbrev Z (x : X4) := z s.m (sp x)
abbrev L (x : X4) := ℓ s.m (sp x)

def profile (x y : X4) : Ink :=
  (wall s.m (sp x) (sp y), (s.ink (focus (s.L x) x y)).2)

def plate (x : X4) := jet (s.profile x) 0

def double (x : X4) := jet (jet (s.profile x)) 0

def tab (x : X4) := ((R (sp x))^2 * s.Λ, s.plate x)

theorem profile_zero (x : X4) :
    s.profile x 0 = (1, s.w (sp x), s.bar x) := by
  rw [profile, focus_zero, show sp (0:X4) = 0 from rfl, wall_zero]
  rfl

def vary (u : Script) (x : X4) : State :=
  ((s.Z x)⁻¹ • (u x).1.1, wrap (s.ink x) (u x).2)

def slot (u : Script) (x : X4) : Net :=
  setup (jet (s.vary u) x) (s.Z x • (u x).1.2)

def change (u : Script) := changeG s.b (s.vary u)

def pack (u : Script) (x : X4) : Net :=
  let j := jet u x
  (((s.L x)⁻¹ • j.1.1.1, (fun i => (j.2 i.succ).1.1), j.1.1.2),
   (s.L x)⁻¹ • j.1.2, fun i => (j.2 i.succ).2)

structure OpenAt (x : X4) : Prop where
  pos : 0 < s.Z x
  smooth : SmoothNear s.ink x
  nice : Nice (s.ink x)
  sym : ∀ᶠ y in 𝓝 x, (s.bar y).IsSymm

namespace OpenAt
variable {s} {x : X4} (h : s.OpenAt x)
include h

theorem length : 0 < s.L x := mul_pos (r_pos _) h.pos

theorem ratio : s.L x / s.Z x = R (sp x) := mul_div_cancel_right₀ _ h.pos.ne'

theorem profileNice : Nice (s.profile x 0) := by
  rw [s.profile_zero]
  exact ⟨one_ne_zero,h.nice.w,h.nice.bar⟩

theorem prof : SmoothNear (s.profile x) 0 := by
  unfold profile
  bill_track
  rw [focus_zero]
  exact h.smooth

theorem near : ∀ᶠ y in 𝓝 x, s.OpenAt y := by
  filter_upwards [h.smooth.continuousAt.fst.eventually (lt_mem_nhds h.pos), h.smooth.eventually,
    h.smooth.continuousAt.eventually h.nice.near, eventually_eventually_nhds.mpr h.sym]
    with y a b c d
  exact ⟨a,b,c,d⟩

theorem chart : Chart (s.g x) := h.nice.full

theorem smoothG : SmoothNear s.g x := (smooth_full h.nice).comp h.smooth

theorem symG : (s.g x).IsSymm := h.sym.self_of_nhds.smul _

theorem recover : metric (s.b x) = s.g x := h.chart.recover h.symG

theorem regular : RegularB s.b x :=
  ⟨(smooth_readADM h.chart).comp h.smoothG, h.near.mono fun _ k => k.chart.good k.symG⟩

theorem prolongRead : prolong readADM (jet s.g x) = jet s.b x :=
  (jet_comp (smooth_readADM h.chart) h.smoothG).symm

/-- The normalized metric profile is (also) the zoomed physical metric. -/
theorem full_scale (y) :
    full (s.profile x y) = (s.Z x)^2 • s.g (focus (s.L x) x y) := by
  rw [profile, full, g, full, smul_smul]
  simp only [ink, Z, L, wall_eq]
  rw [mul_pow, _root_.mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ h.pos.ne')]

theorem plate_scale :
    prolong full (s.plate x) = withZoom (s.L x) ((s.Z x)^2 • ·) (jet s.g x) := by
  rw [plate, ← jet_comp (smooth_full h.profileNice) h.prof, funext h.full_scale]
  exact jet_focus_zero h.smoothG _ _

theorem read_scale :
    readADM (full (s.plate x).1) = scaleState (s.Z x) (s.b x) := by
  change readADM (full (s.profile x 0)) = _
  rw [h.full_scale, focus_zero, readADM_scale h.pos, b]

theorem smoothV {u} (hu : SmoothNear u x) : SmoothNear (s.vary u) x := by
  have t := h.smooth
  unfold vary wrap Z
  bill_track
  exact h.pos.ne'

theorem smoothSlot {u} (hu : SmoothNear u x) : SmoothNear (s.slot u) x := by
  have t := h.smoothV hu
  unfold slot Z
  bill_track

private theorem profile_eq :
    s.profile x = fun y =>
      ((s.Z x)⁻¹ * (s.ink (focus (s.L x) x y)).1, (s.ink (focus (s.L x) x y)).2) := by
  funext y
  simp only [profile, ink, Z, L, wall_eq, inv_mul_cancel_left₀ h.pos.ne']

private theorem profile_slope (v) :
    fderiv ℝ (s.profile x) 0 v =
      ((s.Z x)⁻¹ * (s.L x * (fderiv ℝ s.ink x v).1), s.L x • (fderiv ℝ s.ink x v).2) := by
  change step (s.profile x) 0 v = _
  rw [h.profile_eq]
  have t : Track (focus (s.L x) x) 0 v x (s.L x • v) :=
    (track_focus ..).change (focus_zero ..) rfl
  have a := h.smooth
  bill_diff
  rw [map_smul, zero_mul, zero_add]
  rfl

theorem wire_pack {u} (hu : SmoothNear u x) :
    wire (s.plate x) (s.pack u x) = normalize (s.Z x) (s.L x) (s.slot u x) := by
  have e : s.vary u = fun y =>
    ((s.ink y).1⁻¹ • (u y).1.1, wrap (s.ink y) (u y).2) := rfl
  rw [wire_apply, slot]
  show _ = normalize _ _ (setup (_, fun i => step (s.vary u) x (axis i)) _)
  rw [e]
  have a := h.smooth
  unfold wrap
  bill_diff
  · have pp : s.profile x 0 = (1,(s.ink x).2) := s.profile_zero x
    bill_entries [pack, dress, plate, jet, normalize, scaleNet, setup, scaleSmear,
      pp, h.profile_slope, show (s.ink x).1 = s.Z x from rfl, mul_inv_rev]
    ext <;> bill_entries <;>
      tensor_ring! [mul_inv_cancel₀ h.pos.ne', mul_inv_cancel₀ h.length.ne']
  · exact h.pos.ne'

variable {u v : Script}

theorem rate_pack (hu : SmoothNear u x) (hv : SmoothNear v x) :
    rate (s.tab x) (s.pack u x) (s.pack v x) =
    form s.Λ (canonB s.b x) (s.slot u x) (s.slot v x) := by
  simp only [tab, rate, pull_apply, h.wire_pack hu, h.wire_pack hv]
  rw [h.plate_scale, socket_scale h.pos _ h.chart, ← h.ratio,
    form_normalize h.pos h.length, socket, h.prolongRead]
  · rfl
  · exact h.chart.ne

theorem change_eq (hu : SmoothNear u x) :
    s.change u x = R (sp x) • stamp (s.plate x) (s.pack u x) := by
  rw [stamp_eq, h.read_scale, h.wire_pack hu, ← h.ratio]
  exact metric_normalize h.pos h.length _ (s.slot u x)

theorem second_eq (hu : SmoothNear u x) (hv : SmoothNear v x) :
    second (s.b x) (s.vary u x) (s.vary v x) =
      (s.L x)^2 • stamp2 (s.plate x) (s.pack u x) (s.pack v x) := by
  rw [stamp2_eq, h.read_scale, h.wire_pack hu, h.wire_pack hv]
  exact second_normalize h.pos h.length _ (s.slot u x) (s.slot v x)
end OpenAt

structure Actor (u : Script) (x : X4) : Prop where
  smooth : SmoothNear u x
  sym : ∀ᶠ y in 𝓝 x, (u y).1.1.IsSymm ∧ (u y).1.2.IsSymm

theorem Actor.near {u x} (h : Actor u x) : ∀ᶠ y in 𝓝 x, Actor u y :=
  (h.smooth.eventually.and (eventually_eventually_nhds.mpr h.sym)).mono fun _ e => ⟨e.1,e.2⟩

structure TestG (k : X4 → M4) (x : X4) : Prop where
  smooth : SmoothNear k x
  sym : ∀ᶠ y in 𝓝 x, (k y).IsSymm

theorem TestG.near {k x} (h : TestG k x) : ∀ᶠ y in 𝓝 x, TestG k y :=
  (h.smooth.eventually.and (eventually_eventually_nhds.mpr h.sym)).mono fun _ e => ⟨e.1,e.2⟩

def packet (k : X4 → M4) (x : X4) :=
  fderiv ℝ socket (jet s.g x) (jet k x)

def readB (k : X4 → M4) (x : X4) := fderiv ℝ readADM (s.g x) (k x)

def encode (k : X4 → M4) (x : X4) : Duo :=
  let r := s.readB k x
  ((s.Z x • r.1, (s.Z x)⁻¹ • mom (s.packet k x)),
    (s.ink x).2.1⁻¹ * r.2.1, (s.Z x)⁻¹ • r.2.2)

namespace OpenAt
variable {s} {x : X4} (h : s.OpenAt x) {k : X4 → M4}
include h

theorem probe {u} (hu : Actor u x) : Probe (s.vary u) x :=
  ⟨h.smoothV hu.smooth, hu.sym.mono fun _ e => e.1.smul _⟩

theorem test_change {u} (hu : Actor u x) : TestG (s.change u) x :=
  ⟨smooth_changeG h.regular.smooth (h.probe hu).smooth,
    (h.regular.good.and (h.probe hu).sym).mono fun _ e => metric_symm_d e.1.sym e.2⟩

theorem encode_vary (k) : s.vary (s.encode k) x = s.readB k x := by
  ext <;> bill_entries [vary, encode, wrap, show (s.ink x).1 = s.Z x from rfl] <;>
    tensor_ring! [mul_inv_cancel₀ h.pos.ne', mul_inv_cancel₀ h.nice.w]

theorem encode_change (hk : TestG k x) : s.change (s.encode k) x = k x := by
  rw [Scene.change, changeG, h.encode_vary]
  exact h.chart.recover_d h.symG hk.sym.self_of_nhds

theorem encode_smooth (hk : SmoothNear k x) : SmoothNear (s.encode k) x := by
  have a := h.smooth
  have b := h.smoothG
  unfold encode packet readB Z
  bill_track <;> first | exact h.chart | exact h.nice.z | exact h.nice.w

theorem encode_tangent (hk : SmoothNear k x) :
    tangent s.b (s.vary (s.encode k)) x = s.packet k x := by
  have e := smooth_prolong (j := jet s.g x) (smooth_readADM h.chart)
  unfold packet socket
  have g : Proper (prolong readADM (jet s.g x)).1 := h.chart.proper
  rw [
    ((e.track (jet k x)).thenApply ((smooth_canon g).track _)).slope,
    prolong_jet (smooth_readADM h.chart) h.smoothG hk, h.prolongRead,
    tangent, jet_congr (h.near.mono fun _ e => e.encode_vary k)]
  rfl

theorem encode_slot (hk : SmoothNear k x) : s.slot (s.encode k) x = s.packet k x := by
  have e := (tangent_eq h.regular (s.vary (s.encode k))).symm.trans (h.encode_tangent hk)
  refine Eq.trans ?_ e
  rw [slot]
  congr 1
  change s.Z x • (s.Z x)⁻¹ • mom (s.packet k x) = _
  rw [smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul]
  exact congrArg mom e.symm

omit h in
private theorem momentum_symm {j v} (a : Sound j) (b : Sym v) :
    (fderiv ℝ momentum j v).IsSymm := by
  have t := (track_path j v).thenApply ((smooth_momentum a.toProper).track v)
  rw [← t.slope]
  exact step_symm t.smooth ((a.along b).mono fun _ g => g.symP) _

theorem encode_actor (hk : TestG k x) : Actor (s.encode k) x := by
  have a : ∀ᶠ y in 𝓝 x, (s.encode k y).1.1.IsSymm := by
    filter_upwards [h.near, hk.sym] with y hy g
    apply Matrix.IsSymm.smul
    rw [readB, space_read_d hy.chart]
    exact Matrix.IsSymm.ext fun _ _ => g.apply _ _
  refine ⟨h.encode_smooth hk.smooth, ?_⟩
  filter_upwards [h.near, hk.smooth.eventually, eventually_eventually_nhds.mpr a] with y hy g b
  refine ⟨b.self_of_nhds, Matrix.IsSymm.smul ?_ _⟩
  rw [← hy.encode_tangent g, tangent_eq hy.regular]
  have p : Probe (s.vary (s.encode k)) y :=
    ⟨hy.smoothV (hy.encode_smooth g), b.mono fun _ e => e.smul _⟩
  exact momentum_symm hy.regular.jet p.jet

theorem pack_encode (hk : SmoothNear k x) :
    s.pack (s.encode k) x = decode (s.plate x)
      (withZoom (s.L x) ((s.Z x / s.L x) • ·) (jet k x)) := by
  refine (unwire_wire (p := s.plate x) h.profileNice _).symm.trans ?_
  rw [h.wire_pack (h.encode_smooth hk),
    h.encode_slot hk, decode, h.plate_scale, ContinuousLinearMap.comp_apply,
    packet_normalize h.pos _ h.chart, packet]
end OpenAt

/-! ## Gauge scripts -/

def slide (X : X4 → X4) (x : X4) := drag (jet X x) (jet s.g x)

def generate (ξ : X4 → Smear) (x : X4) := speaker (s.ink x) (ξ x)

def role (ξ : X4 → Smear) := s.encode (s.slide (s.generate ξ))

namespace OpenAt
variable {s} {x : X4} (h : s.OpenAt x) {ξ : X4 → Smear} {X : X4 → X4}
include h

theorem goodG : RegularG s.g x :=
  ⟨h.smoothG,h.near.mono fun _ e => e.symG,
    h.recover ▸ h.regular.metric.ne⟩

theorem slide_test (hX : SmoothNear X x) : TestG (s.slide X) x := by
  refine ⟨?_, h.near.mono fun _ e => drag_symm e.goodG.jet _⟩
  have a := h.smoothG
  unfold slide; bill_track

theorem generate_smooth (hξ : SmoothNear ξ x) : SmoothNear (s.generate ξ) x := by
  have a := h.smooth
  unfold generate; bill_track; exact h.nice

theorem generate_zoom (ξ) (y) :
    speaker (s.profile x y) (((s.L x)^2)⁻¹ • ξ (focus (s.L x) x y)) =
    (s.Z x * (s.L x)^2)⁻¹ • s.generate ξ (focus (s.L x) x y) := by
  rw [generate, speaker_apply, speaker_apply, h.full_scale, readADM_scale h.pos, h.profile_eq]
  unfold g
  ext i
  cases i using Fin.cases <;>
    bill_entries [vector, wrap, scaleState, scaleSmear, div_eq_mul_inv, mul_inv_rev] <;> ring

end OpenAt

def frameIn (x : X4) (X : X4 → X4) (y : X4) :=
  (s.Z x * (s.L x)^2)⁻¹ • X (focus (s.L x) x y)

def signal (x : X4) (ξ : X4 → Smear) (y : X4) :=
  ((s.L x)^2)⁻¹ • ξ (focus (s.L x) x y)

namespace OpenAt

private theorem drag_scale (a : α ≠ 0) (b : β ≠ 0) (X j) :
    drag (withZoom β ((α*β^2)⁻¹ • ·) X) (withZoom β (α^2 • ·) j) =
    (α/β) • drag X j := by
  ext
  bill_entries [drag, EE.lieCov, withZoom, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ a, mul_inv_cancel₀ b]

variable {s} {x : X4} (h : s.OpenAt x) {ξ : X4 → Smear} {X : X4 → X4}
include h

theorem act_frame (hX : SmoothNear X x) :
    liftOp act (s.double x) (jet (jet (s.frameIn x X)) 0) =
    withZoom (s.L x) ((s.Z x / s.L x) • ·) (jet (s.slide X) x) := by
  have a : SmoothNear (s.frameIn x X) 0 := by
    unfold frameIn; bill_track; simpa
  rw [double, ← jet_apply (A := act) (smooth_act (p := jet (s.profile x) 0) h.profileNice)
    (smooth_jet h.prof) (smooth_jet a), ← jet_focus_zero (h.slide_test hX).smooth]
  apply jet_congr
  have t : Tendsto (focus (s.L x) x) (𝓝 0) (𝓝 x) := by
    simpa using (track_focus (s.L x) x 0 0).smooth.continuousAt.tendsto
  filter_upwards [t.eventually hX.eventually, t.eventually h.smoothG.eventually,
    h.prof.continuousAt.eventually h.profileNice.near, h.prof.eventually] with y k g n e
  unfold frameIn slide
  rw [act_apply, ← jet_comp (smooth_full n) e, funext h.full_scale,
    jet_focus k, jet_focus g, drag_scale h.pos.ne' h.length.ne']

omit h in
theorem jet_jet_apply {A : E → F →L[ℝ] G} {f : X4 → E} {v : X4 → F}
    (ha : SmoothNear A (f x)) (hf : SmoothNear f x) (hv : SmoothNear v x) :
    jet (jet (fun y => A (f y) (v y))) x =
    liftOp (liftOp A) (jet (jet f) x) (jet (jet v) x) := by
  rw [← jet_apply (A := liftOp A) (smooth_liftOp (j := jet f x) ha) (smooth_jet hf) (smooth_jet hv)]
  apply jet_congr
  filter_upwards [hf.eventually, hv.eventually, hf.continuousAt.eventually ha.eventually]
    with y a b c
  exact jet_apply c a b

theorem frame_generate (hξ : SmoothNear ξ x) :
    jet (jet (s.frameIn x (s.generate ξ))) 0 =
    liftOp (liftOp speaker) (s.double x) (jet (jet (s.signal x ξ)) 0) := by
  have a : SmoothNear (s.signal x ξ) 0 := by
    unfold signal; bill_track; simpa
  have e : s.frameIn x (s.generate ξ) =
      fun y => speaker (s.profile x y) (s.signal x ξ y) :=
    (funext (h.generate_zoom ξ)).symm
  rw [e]
  exact jet_jet_apply (smooth_speaker h.profileNice) h.prof a

theorem pack_role (hξ : SmoothNear ξ x) :
    s.pack (s.role ξ) x = decoder (s.double x) (jet (jet (s.signal x ξ)) 0) := by
  have a := h.generate_smooth hξ
  rw [role, h.pack_encode (h.slide_test a).smooth, ← h.act_frame a, h.frame_generate hξ]
  rfl

theorem slide_gauge (hX : SmoothNear X x) :
    Gauge s.b X (s.vary (s.encode (s.slide X))) x := by
  refine ⟨h.probe (h.encode_actor (h.slide_test hX)), hX, ?_⟩
  filter_upwards [h.near, hX.eventually] with y k g
  change s.change _ _ = _
  rw [k.encode_change (k.slide_test g), slide, ← jet_comp (smooth_metric _) k.regular.smooth,
    jet_congr (k.near.mono fun _ e => e.recover)]

theorem smears (ξ) : smears (s.b x) (s.generate ξ x) = wrap (s.ink x) (ξ x) := by
  rw [generate, speaker_apply]
  exact smears_vector h.regular.jet.toProper _

end OpenAt
end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
