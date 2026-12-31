module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Isotropic

/-!
# The model backgrounds

We treat the Schwarzschild and hyperbolic models, including:

* explicit evaluation of the forms
* spatial gauge of a pure-gauge variation
* constraints of the phase lift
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

/-! ## Working on slices -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flat (u : X3 → E) (y : X4) : E := u (sp y)

@[bill_rule]
theorem smooth_flat {u : X3 → E} {y} (h : SmoothNear u (sp y)) : SmoothNear (flat u) y := by
  unfold flat; bill_track

def phaseAt (t : ℝ) (u : Script) (x : X3) : Phase := (u (tx t x)).1

def smearAt (t : ℝ) (u : Script) (x : X3) : Smear := (u (tx t x)).2

namespace Scene

/-- Script with spatial smearing only. -/
def announce (ξ : Smearing) : Script := fun y => (0, ξ (sp y))

/-- Pure gauge script. -/
def send (s : Scene) (ξ : Smearing) := s.role (flat ξ)

def spawn (s : Scene) (t : ℝ) (ξ : Smearing) := phaseAt t (s.send ξ)

def priceAt (s : Scene) (t : ℝ) (x : X3) := rate (s.tab (tx t x))

/-- Phase energy density. -/
def charge (s : Scene) (t : ℝ) (u : FieldPair) (x : X3) :=
  priceAt s t x (yval s.m u x,0) (yval s.m u x,0)

/-- Constraint density. -/
def credit (s : Scene) (t : ℝ) (u : FieldPair) (ξ : Smearing) (x : X3) :=
  priceAt s t x (yval s.m u x,0) (0,hval s.m ξ x)

variable {s : Scene} {ξ : Smearing} {y : X4}

theorem pack_at (s : Scene) {t x} {u : Script} (h : SmoothNear u (tx t x)) :
    s.pack u (tx t x) = (yval s.m (phaseAt t u) x,hval s.m (smearAt t u) x) := by
  have e (i : I3) : tx 0 (ax i) = axis i.succ := by
    funext k; cases k using Fin.cases <;> simp [axis,ax,Pi.single_apply]
  simp only [pack,L,sp_tx,yval,hval,jet]
  -- product ext
  refine Prod.ext (Prod.ext rfl (Prod.ext (funext (fun i => ?_)) rfl))
    (Prod.ext rfl (funext (fun i => ?_)))
  · change (fderiv ℝ u _ _).1.1 = D (fun y => (u (tx t y)).1.1) _ _
    rw [partial_step]; bill_diff; rw [e]
  · change (fderiv ℝ u _ _).2 = D (fun y => (u (tx t y)).2) _ _
    rw [partial_step]; bill_diff; rw [e]

@[bill_rule] theorem smooth_announce (h : SmoothNear ξ (sp y)) :
    SmoothNear (announce ξ) y := by unfold announce; bill_track

def play (u : FieldPair) : Script := fun y => (u (sp y),0)

@[bill_rule] theorem smooth_play {u} (h : SmoothNear u (sp y)) : SmoothNear (play u) y := by
  unfold play; bill_track

theorem pack_play (s : Scene) (t) {u x} (h : SmoothNear u x) :
    s.pack (play u) (tx t x) = (yval s.m u x,0) := by
  rw [pack_at s (smooth_play (by simpa))]
  unfold phaseAt smearAt play hval D; simp; rfl

theorem pack_announce (s : Scene) (t) {x} (h : SmoothNear ξ x) :
    s.pack (announce ξ) (tx t x) = (0,hval s.m ξ x) := by
  rw [pack_at s (smooth_announce (by simpa))]
  unfold phaseAt smearAt announce yval D; simp; rfl

namespace OpenAt
variable (h : s.OpenAt y)
include h

theorem send_actor (k : SmoothNear ξ (sp y)) : Actor (s.send ξ) y :=
  h.encode_actor (h.slide_test (h.generate_smooth (smooth_flat k)))

theorem send_gauge (k : SmoothNear ξ (sp y)) :
    Gauge s.b (s.generate (flat ξ)) (s.vary (s.send ξ)) y :=
  h.slide_gauge (h.generate_smooth (smooth_flat k))

theorem send_tangent (k : SmoothNear ξ (sp y)) :
    tangent s.b (s.vary (s.send ξ)) y = s.slot (s.send ξ) y := by
  have g := (h.slide_test (h.generate_smooth (smooth_flat k))).smooth
  exact (h.encode_tangent g).trans (h.encode_slot g).symm

theorem send_boost (ξ : Smearing) :
    boost s.b (s.generate (flat ξ)) y = s.vary (announce ξ) y := by
  rw [boost,h.smears]
  simp [vary,flat,announce]

theorem send_boostSlot (ξ : Smearing) :
    boostSlot s.b (s.generate (flat ξ)) y = s.slot (announce ξ) y := by
  rw [boostSlot,jet_congr (h.near.mono fun _ h => h.send_boost ξ), slot]
  rw [show (announce ξ y).1.2 = 0 from rfl, smul_zero]

end OpenAt
end Scene

open Iso

def lifted (m : ℝ) (f : X3 → ℝ) (φ : Smearing) : FieldPair := fun x =>
  ((-(f x)^3 * (φ x).1 / 2) • (1 : M3), (((f x)^4)⁻¹ / 2) • strain m 2 φ x)

def checkP (m : ℝ) (f : X3 → ℝ) (u : FieldPair) : Smearing := fun x =>
  (-(f x)^3 * (u x).2.trace / 2,
    (2:ℝ)⁻¹ • divW m (fun y => ((f y)^4)⁻¹ • tf (u y).1) x)

/-! ## The isotropic formulas in a scene -/

structure Model where
  scene : Scene
  w : X3 → ℝ
  n : X3 → ℝ
  f : X3 → ℝ
  l : X3 → ℝ
  /-- Conversion from phase metric h to isotropic v. -/
  b : X3 → ℝ

namespace Model
variable (k : Model)

abbrev m := k.scene.m

def v (u : FieldPair) (x : X3) := k.b x • (u x).1
def nu (ξ : Smearing) (x : X3) := k.l x * (ξ x).1

def Y (ξ : Smearing) (x : X3) := z k.m x • (ξ x).2

structure Precise (y : X4) : Prop where
  openAt : k.scene.OpenAt y
  still : Still k.scene.Λ k.w k.n (sp y)
  posW : 0 < k.w (sp y)
  posN : 0 < k.n (sp y)
  wears : k.scene.b y = suit k.w k.n y
  smoothB : SmoothNear k.b (sp y)
  smoothL : SmoothNear k.l (sp y)
  dress : (z k.m (sp y))⁻¹ = k.w (sp y)^4 * k.b (sp y)
  lapse : k.scene.w (sp y) = k.l (sp y)/k.w (sp y)
  norm : k.f (sp y)^4 = k.w (sp y)^4 * (z k.m (sp y))^2

def Exact (y : X4) : Prop := ∀ᶠ t in 𝓝 y, k.Precise t

variable {k} {y : X4} {x : X3} {ξ : Smearing} {u : FieldPair}

@[bill_rule] theorem smooth_v (a : SmoothNear k.b x) (h : SmoothNear u x) :
    SmoothNear (k.v u) x := by unfold v; bill_track

@[bill_rule] theorem smooth_nu (a : SmoothNear k.l x) (h : SmoothNear ξ x) :
    SmoothNear (k.nu ξ) x := by unfold nu; bill_track

@[bill_rule] theorem smooth_Y (k : Model) (h : SmoothNear ξ x) :
    SmoothNear (k.Y ξ) x := by unfold Y; bill_track

namespace Exact
variable (h : k.Exact y)
include h

theorem here : k.Precise y := Eventually.self_of_nhds h

theorem near : ∀ᶠ t in 𝓝 y, k.Exact t := eventually_eventually_nhds.mpr h

theorem wears : Wears k.w k.n k.scene.b y :=
  ⟨h.here.still.smoothW,h.here.still.smoothN,h.here.posW,h.here.posN,
   Eventually.mono h fun _ e => e.wears⟩

theorem playSlot (hu : SmoothNear u (sp y)) :
    k.scene.slot (Scene.play u) y =
    castNet (j1 k.w (sp y)) (j1 (k.v u) (sp y)) (z k.m (sp y) • (u (sp y)).2) 0 0 := by
  have e : k.scene.vary (Scene.play u) =ᶠ[𝓝 y] costume k.w (k.v u) (fun _ => 0) (fun _ => 0) :=
    Eventually.mono h fun _ a => by
      simp [Scene.vary,Scene.Z,Scene.play,costume,v,wrap,a.dress,smul_smul]
  rw [Scene.slot,jet_congr e,costume_setup h.wears.smoothW h.wears.posW
    (smooth_v h.here.smoothB hu) (by bill_track) (by bill_track), j_const,j_const]
  rfl

theorem announceSlot (hu : SmoothNear ξ (sp y)) :
    k.scene.slot (Scene.announce ξ) y =
    castNet (j1 k.w (sp y)) 0 0 (j1 (k.nu ξ) (sp y)) (j1 (k.Y ξ) (sp y)) := by
  have e : k.scene.vary (Scene.announce ξ) =ᶠ[𝓝 y]
      costume k.w (fun _ => 0) (k.nu ξ) (k.Y ξ) :=
    Eventually.mono h fun _ a => by
      simp [Scene.vary,Scene.announce,costume,nu,Y,wrap,Scene.ink,a.lapse]
      tensor_ring
  rw [Scene.slot,jet_congr e,costume_setup h.wears.smoothW h.wears.posW
    (by bill_track) (smooth_nu h.here.smoothL hu) (smooth_Y k hu), j_const]
  rw [show (Scene.announce ξ y).1.2 = 0 from rfl, smul_zero]; rfl

theorem boosted (g : SmoothNear ξ (sp y)) :
    boostSlot k.scene.b (k.scene.generate (flat ξ)) y =
    castNet (j1 k.w (sp y)) 0 0 (j1 (k.nu ξ) (sp y)) (j1 (k.Y ξ) (sp y)) :=
  (h.here.openAt.send_boostSlot ξ).trans (h.announceSlot g)

theorem trace [EE.Theory] (g : SmoothNear ξ (sp y)) :
    k.w (sp y)^4 * z k.m (sp y) * (k.scene.send ξ y).1.2.trace =
      -2 * k.w (sp y) * div3 (D (k.nu ξ)) (sp y) -
      5/2 * k.scene.Λ * k.w (sp y)^5 * k.nu ξ (sp y) := by
  have z := gauge_trace h.here.still h.wears (h.here.openAt.send_gauge g)
    (smooth_nu h.here.smoothL g) (Y := k.Y ξ)
    ((h.near.and ((sp_cont _).eventually g.eventually)).mono fun _ a => a.1.boosted a.2)
  rw [h.here.openAt.send_tangent g] at z
  refine Eq.trans ?_ z
  simp [Scene.slot,mom,setup,Scene.Z,mul_assoc,m]

end Exact

end Model

theorem tf_smul (a : ℝ) (b : M3) : tf (a • b) = a • tf b := by
  ext
  bill_entries [tf]
  tensor_ring

theorem tf_adjoint (a b : M3) : mdot (tf a) b = mdot (tf a) (tf b) := by
  bill_entries [mdot,tf]
  tensor_ring!

theorem ax_entry (i k : I3) : ax i k = if k=i then 1 else 0 := Pi.single_apply ..

theorem track_z (m) (x : X3) (i) :
    Track (z m) x (ax i) (z m x) (-m^2/2*x i) := by
  unfold z dotProduct; bill_track
  simp only [ax_entry]
  tensor_ring!

theorem track_z_lead {m x} (h : x ∈ ball m) (i) :
    Track (z m) x (ax i) (z m x) (z m x * lead m x i) := by
  refine (track_z ..).change rfl ?_
  bill_entries [lead]
  tensor_ring [mul_inv_cancel₀ (show 0 < z m x from h).ne']

namespace Model
variable {k : Model} {ξ : Smearing} {x : X3}

private theorem Y_grad (h : x ∈ ball k.m) (g : SmoothNear ξ x) (i j) :
    D (k.Y ξ) x i j =
    z k.m x * ((D ξ x i).2 j + lead k.m x i * (ξ x).2 j) := by
  have p := track_z_lead h i
  rw [partial_step]
  unfold Y
  bill_diff
  bill_entries [partial_D]
  tensor_ring!

theorem stretch_tf (h : x ∈ ball k.m) (g : SmoothNear ξ x) (a : Scalar) :
    tf (stretch a (j1 (k.Y ξ) x)) =
    (2 * a.1^4 * z k.m x) • strain k.m 1 ξ x := by
  ext
  bill_entries [stretch,tf,strain,lie,castNet,j1,idJet,scale,Y_grad h g, ite_true]
  tensor_ring!

variable {t : ℝ}
namespace Exact
variable (h : k.Exact (tx t x))
include h

theorem ball : x ∈ ball k.m :=
  (sp_tx t x) ▸ h.here.openAt.pos

theorem near_slice : ∀ᶠ v in 𝓝 x, k.Exact (tx t v) :=
  (show SmoothNear (tx t) x from by bill_track).continuousAt.eventually h.near

theorem pos : 0 < k.w x := by simpa using h.here.posW

theorem zpos : 0 < z k.m x := h.ball

theorem norm : k.f x^4 = k.w x^4 * z k.m x ^ 2 := by simpa using h.here.norm

theorem spawn_tf (g : SmoothNear ξ x) :
    (k.f x^4)⁻¹ • tf (k.scene.spawn t ξ x).1 = (2:ℝ) • strain k.m 1 ξ x := by
  have p : SmoothNear ξ (sp (tx t x)) := by simpa
  have e := gauge_space h.wears (h.here.openAt.send_gauge p) (h.boosted p)
  rw [Scene.vary] at e
  simp only [Scene.Z,sp_tx] at e
  have hz := h.zpos
  have w := h.pos
  change (z k.m x)⁻¹ • (k.scene.spawn t ξ x).1 = _ at e
  rw [inv_smul_eq_iff₀ hz.ne'] at e
  rw [e,tf_smul,stretch_tf h.ball g, h.norm,smul_smul,smul_smul]
  change (_ * (2*k.w x^4*z k.m x)) • _ = _
  congr 1
  field_simp

end Exact
end Model

variable {x : X3}

@[bill_rule]
theorem smooth_tf (v : M3) : SmoothNear tf v := by unfold tf; bill_track

@[bill_rule]
theorem smooth_lead {m} (h : x ∈ ball m) : SmoothNear (lead m) x := by
  unfold lead; bill_track; exact (show 0 < z m x from h).ne'

@[bill_rule]
theorem smooth_strain {m} (h : x ∈ ball m) {ξ} (g : SmoothNear ξ x) (p) :
    SmoothNear (strain m p ξ) x := by
  unfold strain; bill_track; exact h

namespace Model.Exact

variable {k : Model} {ξ : Smearing} {u : FieldPair} {t : ℝ} (h : k.Exact (tx t x))
include h

theorem check_vec (g : SmoothNear ξ x) :
    (checkP k.m k.f (k.scene.spawn t ξ) x).2 = -(elliptic k.m ξ x).2 := by
  let F := fun v => (k.f v^4)⁻¹ • tf (k.scene.spawn t ξ v).1
  have e : F =ᶠ[𝓝 x] fun v => (2:ℝ) • strain k.m 1 ξ v :=
    (h.near_slice.and g.eventually).mono fun _ p => p.1.spawn_tf p.2
  have d (i) : D F x i = (2:ℝ) • D (strain k.m 1 ξ) x i := by
    rw [partial_step,step_congr e]
    bill_diff
    · rw [zero_smul,zero_add,partial_D]
    · exact h.ball
  change (2:ℝ)⁻¹ • divW k.m F x = - -divW k.m (strain k.m 1 ξ) x
  funext j
  bill_entries [divW,d,e.self_of_nhds]
  tensor_ring!

theorem symV (g : SmoothNear u x) (sym : ∀ᶠ z in 𝓝 x, (u z).1.IsSymm) :
    SymField (k.v u) x :=
  ⟨smooth_v (by simpa using h.here.smoothB) g,sym.mono fun _ e => e.smul _⟩

theorem charge (g : SmoothNear u x) (sym : ∀ᶠ z in 𝓝 x, (u z).1.IsSymm) :
    k.scene.charge t u x =
    Iso.Q k.scene.Λ (j1 k.w x) (j1 k.n x) (j1 (k.v u) x) +
      2 * k.w x * k.n x * z k.m x ^ 2 *
        (mdot (u x).2 (u x).2 - (u x).2.trace^2/2) := by
  have a : SmoothNear u (sp (tx t x)) := by simpa
  have p := Scene.smooth_play a
  rw [Scene.charge, Scene.priceAt, ← k.scene.pack_play t g,
    h.here.openAt.rate_pack p p,h.wears.canon_eq,h.playSlot a,sp_tx,
    Iso.energy _ h.pos (h.symV g sym).symJet]
  bill_entries [A,j1,mdot]
  tensor_ring!

theorem credit (g : SmoothNear u x) (sym : ∀ᶠ z in 𝓝 x, (u z).1.IsSymm) (r : SmoothNear ξ x) :
    k.scene.credit t u ξ x =
    Iso.J k.scene.Λ (j1 k.w x) (j1 (k.nu ξ) x) (j1 (k.v u) x) +
      mdot (z k.m x • (u x).2) (stretch (j1 k.w x) (j1 (k.Y ξ) x)) := by
  have a : SmoothNear u (sp (tx t x)) := by simpa
  have b : SmoothNear ξ (sp (tx t x)) := by simpa
  rw [Scene.credit, Scene.priceAt, ← k.scene.pack_play t g, ← k.scene.pack_announce t r,
    h.here.openAt.rate_pack (Scene.smooth_play a) (Scene.smooth_announce b),
    h.wears.canon_eq,h.playSlot a,h.announceSlot b,sp_tx,
    form_symm _ (Iso.det_cast h.pos _), Iso.mixed _ h.pos (h.symV g sym).symJet]

private theorem term_shift (φ : Smearing) (r : SmoothNear ξ x) :
    mdot (z k.m x • (lifted k.m k.f φ x).2) (stretch (j1 k.w x) (j1 (k.Y ξ) x)) =
    mdot (strain k.m 2 φ x) (strain k.m 1 ξ x) := by
  have s (v) : mdot (strain k.m 2 φ x) v = mdot (strain k.m 2 φ x) (tf v) :=
    tf_adjoint _ v
  have l (a : ℝ) (v w : M3) : mdot (a • v) w = a * mdot v w := by
    bill_entries [mdot]; tensor_ring
  have r' (a : ℝ) (v w : M3) : mdot v (a • w) = a * mdot v w := by
    bill_entries [mdot]; tensor_ring
  simp only [lifted]
  rw [l,l,s,stretch_tf h.ball r,r',h.norm]
  have hz := h.zpos
  have hw := h.pos
  simp only [j1]
  field_simp

end Model.Exact

@[bill_rule]
theorem smooth_lifted {m : ℝ} {f} (s : SmoothNear f x) (ne : f x ≠ 0)
    (g : x ∈ ball m) {φ : Smearing} (p : SmoothNear φ x) :
    SmoothNear (lifted m f φ) x := by
  unfold lifted; bill_track
  · exact pow_ne_zero _ ne
  · exact g

theorem scalar_J (Λ : ℝ) (w n : Scalar) {a : X3 → ℝ} (s : SmoothNear a x) :
    Iso.J Λ w n (j1 (fun y => (-a y / 2) • (1:M3)) x) =
    Iso.B w n ⬝ᵥ D a x + 2 * a x * (w.2 ⬝ᵥ n.2) -
      3/2 * Λ * w.1^5 * n.1 * a x := by
  have d (i) : D (fun y => (-a y / 2) • (1:M3)) x i =
      (-D a x i / 2) • (1:M3) := by
    rw [partial_step]; bill_diff; rw [smul_zero,add_zero,partial_D]
  bill_entries [Iso.J,dotProduct,divJet,gradTrace,T,C,j1,d,mdot,ite_true]
  tensor_ring!

theorem j_congr {f g : X3 → E} (h : f =ᶠ[𝓝 x] g) : j1 f x = j1 g x :=
  Prod.ext h.self_of_nhds (funext fun _ => step_congr h)

theorem Model.Exact.credit_lift {t} {k : Model} (h : k.Exact (tx t x))
    (sf : SmoothNear k.f x)
    {φ ξ : Smearing} (s : SmoothNear φ x) (r : SmoothNear ξ x)
    {a : X3 → ℝ} (sa : SmoothNear a x)
    (e : ∀ᶠ y in 𝓝 x, k.b y * k.f y^3 * (φ y).1 = a y) :
    k.scene.credit t (lifted k.m k.f φ) ξ x =
    grad k.w (k.nu ξ) x ⬝ᵥ D a x + 2 * a x * (D k.w x ⬝ᵥ D (k.nu ξ) x) -
      3/2 * k.scene.Λ * k.w x^5 * k.nu ξ x * a x +
      mdot (strain k.m 2 φ x) (strain k.m 1 ξ x) := by
  have ne : k.f x ≠ 0 := by
    have z := h.norm
    intro ez
    rw [ez,zero_pow (by decide)] at z
    exact (mul_pos (pow_pos h.pos 4) (pow_pos h.zpos 2)).ne z
  have ev : k.v (lifted k.m k.f φ) =ᶠ[𝓝 x] fun y => (-a y / 2) • (1:M3) :=
    e.mono fun y p => by
      dsimp only
      simp only [Model.v,lifted,smul_smul,← p]
      congr 1
      tensor_ring
  rw [h.credit (smooth_lifted sf ne h.ball s)
    (Eventually.of_forall fun _ => Matrix.isSymm_one.smul _) r, h.term_shift _ r,
    j_congr ev,scalar_J _ _ _ sa]
  rfl

/-! ## The isotropic Schwarzschild background -/

def schwarzModel : Model := ⟨af, ψ, fun x => 2-ψ x, ψ, fun _ => 1, fun x => ((ψ x)^4)⁻¹⟩

def q (x : X3) := 1/(2 * rad x)

theorem rad_seen {r : ℝ} (h : r < rad x) : ∀ᶠ y in 𝓝 x, r < rad y :=
  rad_cont.continuousAt.eventually (eventually_gt_nhds h)

theorem q_pos (h : 0 < rad x) : 0 < q x := by unfold q; positivity

theorem track_rad (h : 0 < rad x) (i) :
    Track rad x (ax i) (rad x) (x i / rad x) := by
  unfold rad dotProduct; bill_track
  · change x ⬝ᵥ x ≠ 0; rw [← rad_sq]; positivity
  · simp only [ax_entry,div_eq_mul_inv,mul_inv_rev]
    tensor_ring!

@[bill_rule]
theorem smooth_q (h : 0 < rad x) : SmoothNear q x := by
  have s := smooth_rad h
  unfold q; bill_track; positivity

theorem D_q (h : 0 < rad x) (i) :
    D q x i = - (rad x)⁻¹ ^ 3 * x i/2 := by
  rw [partial_step]
  have p := track_rad h i
  unfold q; bill_diff
  · simp only [div_eq_mul_inv,mul_inv_rev]; tensor_ring
  · positivity

private theorem DD_q (h : 0 < rad x) (i j) :
    D (D q) x i j = 3/2 * (rad x)⁻¹ ^ 5 * x i * x j -
      (rad x)⁻¹ ^ 3 / 2 * ax i j := by
  rw [partial_step,step_congr ((rad_seen h).mono fun y h => funext (D_q h))]
  have p := track_rad h i
  bill_diff
  · simp only [Nat.cast_ofNat,Nat.reduceSub]; tensor_ring
  · exact h.ne'

theorem grad_d {w n : X3 → ℝ} (h : SmoothNear w x) (k : SmoothNear n x) (i j) :
    D (grad w n) x i j =
    (D (D w) x i j * n x + D w x j * D n x i) +
    (D w x i * D n x j + w x * D (D n) x i j) := by
  rw [partial_step]; unfold grad Iso.B j1; bill_diff; rfl

theorem still_q (h : 0 < rad x) : Still 0 q q x := by
  have s := smooth_q h
  have a : ∑ i, x i * x i = (rad x)^2 := (rad_sq x).symm
  refine ⟨s,s,?_,?_⟩
  · bill_entries [div3, DD_q h, ax_entry,ite_true]
    tensor_ring! [a, mul_inv_cancel₀ h.ne']
  · intro i j
    rw [grad_d s s]
    bill_entries [d,T,C,j1, DD_q h,D_q h,ax_entry]
    simp only [q,div_eq_mul_inv,mul_inv_rev]
    tensor_ring! [a,mul_inv_cancel₀ h.ne']

theorem D_const (a : E) (x : X3) : D (fun _ => a) x = 0 :=
  funext fun _ => Track.const.slope

theorem DD_const (a : E) (x : X3) : D (D (fun _ => a)) x = 0 := by
  rw [show D (fun _ => a) = fun _ => 0 from funext (D_const a), D_const]

theorem still_one (x) : Still 0 (fun _ => 1) (fun _ => 1) x := by
  have s : SmoothNear (fun _ => (1:ℝ)) x := by bill_track
  refine ⟨s,s,?_,?_⟩
  · simp [div3,DD_const]
  · intro i j
    rw [grad_d s s]; simp [d,T,C,j1,DD_const,D_const, Matrix.trace]

theorem ψ_eq (h : 1.5 < rad x) : ψ x = 1 + q x := ψ_factor h.le

theorem ψ_range (h : 1.5 < rad x) : 1 < ψ x ∧ ψ x < 2 := by
  have hp : 0 < rad x := by linarith only [h]
  have l : q x < 1 := (div_lt_one (by positivity)).mpr (by linarith only [h])
  rw [ψ_eq h]
  constructor <;> linarith only [q_pos hp,l]

theorem pos_ψ (h : 1.5 < rad x) : 0 < ψ x := zero_lt_one.trans (ψ_range h).1

theorem track_ψ (h : 1.5 < rad x) (v) :
    Track ψ x v (1+q x) (fderiv ℝ q x v) :=
  ((Track.const.add
    ((smooth_q (x := x) (by linarith only [h])).track v)).change rfl (zero_add _)).congr
    ((rad_seen h).mono fun _ e => (ψ_eq e).symm)

theorem smooth_ψ (h : 1.5 < rad x) : SmoothNear ψ x := (track_ψ h 0).smooth

theorem D_ψ (h : 1.5 < rad x) : D ψ x = D q x := funext fun _ => (track_ψ h _).slope

theorem D_partner (h : 1.5 < rad x) : D (fun x => 2 - ψ x) x = -D q x := by
  funext i
  rw [partial_step]
  have t := track_ψ h (ax i)
  bill_diff
  rw [zero_sub]; rfl

theorem still_schwarz (h : 1.5 < rad x) :
    Still 0 ψ (fun x => 2 - ψ x) x := by
  have s := smooth_ψ h
  have g : SmoothNear (grad q q) x :=
    smooth_grad (smooth_q (by linarith only [h])) (smooth_q (by linarith only [h]))
  have k := still_q (x := x) (by linarith only [h])
  refine ⟨s,by bill_track,?_,?_⟩
  · have e : D (D ψ) x = D (D q) x :=
      funext fun _ => step_congr ((rad_seen h).mono fun _ => D_ψ)
    unfold div3; rw [e]; simpa only [div3,zero_mul] using k.lapse
  · intro i j
    have e : grad ψ (fun x => 2 - ψ x) =ᶠ[𝓝 x] fun y => -grad q q y := by
      filter_upwards [rad_seen h] with y hy
      funext l
      bill_entries [grad,Iso.B,j1,D_ψ hy,D_partner hy,ψ_eq hy]
      tensor_ring
    rw [partial_step,step_congr e]
    bill_diff
    bill_entries [partial_D,k.gradD,d,T,C,j1,D_ψ h,D_partner h]
    tensor_ring

variable {y : X4}

private theorem round_read {n b} (hn : 0 < n) (hb : b ≠ 0) :
    readADM (roundG n b) = (b • (1:M3), n, 0) := by
  rw [round_state]
  exact Proper.recover ⟨det_smul_ne hb (by simp), hn⟩

@[simp] theorem z_flat (x : X3) : z 0 x = 1 := by simp [z]

@[simp] theorem lead_flat (x : X3) : lead 0 x = 0 := by simp [lead]

private theorem precise_af (h : 1.5 < rad (sp y)) : schwarzModel.Precise y := by
  have hp := pos_ψ h
  have hn := sub_pos.mpr (ψ_range h).2
  have hb := pow_ne_zero 4 hp.ne'
  have l : 0 < lapseS (sp y) := div_pos hn hp
  have sw := smooth_ψ h
  have eq : factor 1 = fun x => 1 + q x := rfl
  have sf : SmoothNear (factor 1) (sp y) := by
    rw [eq]; bill_track; linarith only [h]
  have f := ψ_factor h.le
  have ne : factor 1 (sp y) ≠ 0 := by rw [← f]; exact hp.ne'
  have ss := smooth_schwarz h
  unfold schwarzModel
  constructor
  · change af.OpenAt y
    constructor
    · simp [Scene.Z,af,site]
    · unfold Scene.ink af site
      dsimp only
      bill_track; exact ne
    · exact ⟨by simp [Scene.ink, af, site],inv_ne_zero ne,round_chart l hb⟩
    · exact Eventually.of_forall fun _ => Matrix.isSymm_diagonal _
  all_goals dsimp only [Model.m,af,site]
  · simpa using still_schwarz h
  · exact hp
  · exact hn
  · simp [Scene.b, Scene.g, full, Scene.ink]
    exact round_read l hb
  · bill_track; exact hb
  · bill_track
  · rw [mul_inv_cancel₀ hb,z_flat,inv_one]
  · rw [f,one_div]
  · simp

theorem exact_af (h : 1.5 < rad x) (t) : schwarzModel.Exact (tx t x) :=
  ((sp_cont _).eventually (rad_seen (by simpa))).mono fun _ => precise_af

def timepart (ξ : Smearing) (x : X3) := (ξ x).1

variable {ξ : Smearing}

@[bill_rule]
theorem smooth_timepart (s : SmoothNear ξ x) : SmoothNear (timepart ξ) x := by
  unfold timepart; bill_track

theorem D_timepart (s : SmoothNear ξ x) : D (timepart ξ) x = (fun i => (D ξ x i).1) :=
  funext fun _ => (s.track _).fst.slope

theorem lap_timepart (s : SmoothNear ξ x) :
    div3 (D (timepart ξ)) x = ∑ i, (D (D ξ) x i i).1 := by
  rw [div_step]; apply Finset.sum_congr rfl
  intro i _
  rw [step_congr (s.eventually.mono fun _ => D_timepart)]
  bill_diff
  rfl

theorem nu_af : schwarzModel.nu ξ = timepart ξ := by
  funext; simp [schwarzModel,Model.nu,timepart]

theorem strong_af [EE.Theory] (h : 1.5 < rad x) (t) (g : SmoothNear ξ x) :
    gauge 0 (af.spawn t ξ) x = -(elliptic 0 ξ x) := by
  have a := exact_af h t
  have e := a.trace (ξ := ξ) (by simpa)
  rw [sp_tx, nu_af, lap_timepart g] at e
  change ψ x ^ 4 * z 0 x * (af.spawn t ξ x).2.trace =
    -2 * ψ x * _ - 5/2 * (-3*0^2) * _ * _ at e
  refine Prod.ext ?_ (a.check_vec g)
  simp [gauge,elliptic,Finset.sum_neg_distrib]
  rw [z_flat] at e
  apply mul_left_cancel₀ (pos_ψ h).ne'
  linarith only [e]

def lapsing (φ ξ : Smearing) (x : X3) : X3 :=
  ((φ x).1 / ψ x * (ξ x).1) • D ψ x

theorem smooth_lapsing (h : 1.5 < rad x) {φ}
    (s : SmoothNear φ x) (r : SmoothNear ξ x) :
    SmoothNear (lapsing φ ξ) x := by
  have p := smooth_ψ h
  unfold lapsing
  bill_track
  exact (pos_ψ h).ne'

theorem weak_af (h : 1.5 < rad x) {φ} (s : SmoothNear φ x) (r : SmoothNear ξ x) (t) :
    af.credit t (bRaw 0 φ) ξ x = lDensity 0 φ ξ x + div3 (lapsing φ ξ) x := by
  have sw := smooth_ψ h
  have pos := (pos_ψ h).ne'
  let a := fun y => (φ y).1 / ψ y
  have e : ∀ᶠ y in 𝓝 x, ((ψ y)^4)⁻¹ * (ψ y)^3 * (φ y).1 = a y := by
    filter_upwards [rad_seen h] with y hy
    have p := pos_ψ hy
    dsimp [a]; field_simp
  have l := (exact_af h t).credit_lift sw s r (a := a)
    (by unfold a; bill_track; exact pos) e
  rw [nu_af] at l
  refine l.trans ?_
  have d (i) : D a x i =
      (D φ x i).1 / ψ x - a x * (D ψ x i / ψ x) := by
    rw [partial_step]
    unfold a; bill_diff
    · rfl
    · exact pos
  have lap : ∑ i, D (D ψ) x i i = 0 := by
    simpa [div3] using (still_schwarz h).lapse
  rw [div_step]
  unfold lapsing
  bill_diff
  · bill_entries [grad,Iso.B,j1,dotProduct,d,D_timepart r,lDensity,lead_flat,
      partial_D,Model.m,schwarzModel,af,site]
    unfold a timepart
    tensor_ring! [mul_inv_cancel₀ pos,lap]
  · exact pos

/-! ## Hyperbolic model -/

namespace Hyper

def w (m : ℝ) (x : X3) := (Real.sqrt (z m x))⁻¹
def n (m : ℝ) (x : X3) := 2*w m x^3 - w m x
def a (m : ℝ) (x : X3) : X3 := (m^2/4 * w m x^2) • x

def model (m : ℝ) : Model := ⟨hyp m,w m,n m,fun _ => 1,w m,z m⟩

variable {m : ℝ}

/-- Site in the spatial ball. -/
def At (m : ℝ) (x : X3) := 0 < z m x

namespace At
variable (h : At m x)
include h

theorem pos : 0 < z m x := h

theorem near : ∀ᶠ y in 𝓝 x, At m y :=
  (smooth_z m x).continuousAt.eventually (eventually_gt_nhds h)

theorem sqrt_pos : 0 < Real.sqrt (z m x) := Real.sqrt_pos.mpr h

theorem pw : 0 < w m x := inv_pos.mpr h.sqrt_pos

theorem iw : (z m x)⁻¹ = w m x ^ 2 := by rw [w,inv_pow,Real.sq_sqrt h.pos.le]

theorem cancel : z m x * (w m x * w m x) = 1 := by
  rw [← sq,← h.iw,mul_inv_cancel₀ h.pos.ne']

@[bill_rule] theorem sw : SmoothNear (w m) x := by
  unfold w; bill_track
  · exact h.pos.ne'
  · exact h.sqrt_pos.ne'

@[bill_rule] theorem sa : SmoothNear (a m) x := by unfold a; bill_track; exact h

@[bill_rule] theorem sn : SmoothNear (n m) x := by unfold n; bill_track; exact h

theorem dw (i) : D (w m) x i = w m x * a m x i := by
  have e := track_z m x i
  rw [partial_step]
  unfold w
  bill_diff
  · bill_entries [a,w,div_eq_mul_inv,mul_inv_rev]
    tensor_ring!
  · exact h.pos.ne'
  · exact h.sqrt_pos.ne'

theorem lead_eq (i) : lead m x i = -2 * a m x i := by
  bill_entries [lead,a,div_eq_mul_inv,h.iw]
  tensor_ring!

theorem dz (i) : D (z m) x i = -2 * z m x * a m x i := by
  rw [partial_step, (track_z_lead h i).step_eq,h.lead_eq]; tensor_ring

theorem da (i j) : D (a m) x i j =
    2 * a m x i * a m x j + (m^2/4 * w m x^2) * ax i j := by
  rw [partial_step]
  unfold a
  have s := h.sw
  bill_diff
  bill_entries [partial_D,h.dw,a,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  tensor_ring!

theorem aa : ∑ i, a m x i * a m x i = m^2/4 * (w m x^4 - w m x^2) := by
  have e : m * m * (x ⬝ᵥ x) = 4 * (1 - z m x) := by unfold z; tensor_ring
  have d :
      ∑ i, a m x i * a m x i =
      m^2/16 * w m x^4 * (m * m * (x ⬝ᵥ x)) := by
    bill_entries [a,dotProduct]; tensor_ring!
  rw [d,e]; tensor_ring [h.cancel]

theorem dn (i) : D (n m) x i = w m x * (6*w m x^2-1) * a m x i := by
  have s := h.sw
  rw [partial_step]; unfold n; bill_diff
  simp only [partial_D,h.dw,Nat.cast_ofNat,Nat.reduceSub]; tensor_ring

theorem ddw (i j) :
    D (D (w m)) x i j =
    3 * w m x * a m x i * a m x j + (m^2/4 * w m x^3) * ax i j := by
  rw [partial_step, step_congr (h.near.mono fun y hy => funext hy.dw)]
  have s := h.sw
  have t := h.sa
  bill_diff
  simp only [partial_D,h.dw,h.da]; tensor_ring

theorem grad_eq (i) :
    grad (w m) (n m) x i = (8*w m x^4 - 2*w m x^2) * a m x i := by
  simp only [grad,Iso.B,j1,h.dw,h.dn]
  unfold n; tensor_ring

theorem still : Still (-3*m^2) (w m) (n m) x := by
  have s := h.sw
  have t := h.sa
  refine ⟨s,h.sn,?_,?_⟩
  · bill_entries [div3,h.ddw,ax_entry,ite_true]
    tensor_ring! [h.aa]
  · intro i j
    rw [partial_step,step_congr (h.near.mono fun _ hy => funext hy.grad_eq)]
    bill_diff
    bill_entries [partial_D,d,T,C,j1,h.dw,h.dn,h.da,ax_entry,Nat.cast_ofNat,Nat.reduceSub]
    unfold n; tensor_ring! [h.aa]

theorem lapse : n m x / w m x = (2 - z m x) / z m x := by
  simp only [div_eq_mul_inv,n,h.iw]; tensor_ring [h.cancel,mul_inv_cancel₀ h.pw.ne']

omit h in
theorem gap (m x) : 0 < 2 - z m x := by linarith only [z_le_one m x]

theorem pn : 0 < n m x :=
  (div_pos_iff_of_pos_right h.pw).mp (h.lapse.symm ▸ div_pos (gap _ _) h.pos)

end At

@[simp] theorem hyp_w (m x) : (hyp m).w x = 1 := by simp [hyp,site,factor]

private theorem precise_hyp (h : At m (sp y)) : (model m).Precise y := by
  unfold model; constructor
  · change (hyp m).OpenAt y
    constructor
    · exact h
    · unfold Scene.ink
      simp only [hyp_w]
      bill_track
      exact smooth_hyper m y
    · exact ⟨h.pos.ne', by simp [Scene.ink], round_chart (At.gap _ _) one_ne_zero⟩
    · exact Eventually.of_forall fun _ => Matrix.isSymm_diagonal _
  · exact h.still
  · exact h.pw
  · exact h.pn
  · dsimp only [hyp,site,Scene.b,Scene.g,full,Scene.ink,suit,costume]
    rw [← inv_pow,readADM_scale (inv_pos.mpr h.pos)]
    rw [show readADM (hyper m y) = ((1:ℝ) • 1, 2-z m (sp y),0) from
      round_read (At.gap _ _) one_ne_zero]
    rw [scaleState,scaleSmear, h.lapse]
    simp only [one_smul, div_eq_mul_inv]
    rw [mul_comm _ (2-z m (sp y)),h.iw, ← pow_mul]
  · exact smooth_z _ _
  · exact h.sw
  · dsimp only [Model.m,hyp,site]
    rw [h.iw]; tensor_ring [h.cancel]
  · dsimp only
    rw [hyp_w,div_self h.pw.ne']
  · dsimp only [Model.m,hyp,site]
    tensor_ring [h.cancel]

theorem exact_hyp (h : At m x) (t) : (model m).Exact (tx t x) :=
  ((sp_cont _).eventually (At.near (by simpa))).mono fun _ => precise_hyp

theorem dnu (h : At m x) (s : SmoothNear ξ x) (i) :
    D ((model m).nu ξ) x i = w m x * (a m x i * (ξ x).1 + (D ξ x i).1) := by
  rw [partial_step]; unfold Model.nu; dsimp only [model]
  have g := h.sw
  bill_diff
  simp only [partial_D,h.dw]; tensor_ring!

private theorem trace_amount (h : At m x) (s : SmoothNear ξ x) :
    -2 * w m x * div3 (D ((model m).nu ξ)) x -
      5/2 * (-3*m^2) * w m x^5 * (model m).nu ξ x =
    w m x^4 * z m x * (2 * (elliptic m ξ x).1) := by
  let f := fun y i => w m y * (a m y i * (ξ y).1 + (D ξ y i).1)
  rw [div3, show D (D ((model m).nu ξ)) x = D f x from
    funext fun _ => step_congr
      ((h.near.and s.eventually).mono fun _ p => funext (dnu p.1 p.2))]
  have g := h.sw
  have b := h.sa
  rw [show (∑ i, D f x i i) = _ from div_step f x]
  unfold f; bill_diff
  bill_entries [partial_D,h.dw,h.da,ax_entry,ite_true,Model.nu,model,elliptic,h.lead_eq,
    div_eq_mul_inv,h.iw]
  tensor_ring! [h.cancel,h.aa]

theorem strong_hyp [EE.Theory] (h : At m x) (t) (s : SmoothNear ξ x) :
    checkP m (fun _ => 1) ((hyp m).spawn t ξ) x = -elliptic m ξ x := by
  have p := exact_hyp h t
  have e := p.trace (ξ := ξ) (by simpa)
  rw [sp_tx] at e
  have t : ((hyp m).spawn t ξ x).2.trace = 2 * (elliptic m ξ x).1 :=
    mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 h.pw.ne') h.pos.ne')
      (e.trans (trace_amount h s))
  refine Prod.ext ?_ (p.check_vec s)
  simp only [checkP,t,Prod.fst_neg]
  tensor_ring!

def lapsing (m : ℝ) (φ ξ : Smearing) (x : X3) :=
  (2 * (φ x).1 * (ξ x).1) • a m x

theorem smooth_lapsing (h : At m x) {φ}
    (s : SmoothNear φ x) (r : SmoothNear ξ x) :
    SmoothNear (lapsing m φ ξ) x := by unfold lapsing; bill_track; exact h

theorem weak_hyp (h : At m x) {φ} (s : SmoothNear φ x) (r : SmoothNear ξ x) (t) :
    (hyp m).credit t (lifted m (fun _ => 1) φ) ξ x =
    lDensity m φ ξ x + div3 (lapsing m φ ξ) x := by
  let f := fun y => z m y * (φ y).1
  have k := (exact_hyp h t).credit_lift
    (show SmoothNear (fun _ => (1:ℝ)) x by bill_track) s r
    (a := f) (by unfold f; bill_track)
    (Eventually.of_forall fun _ => by simp [f,model])
  refine k.trans ?_
  have d (i) : D f x i =
      (-2 * z m x * a m x i) * (φ x).1 + z m x * (D φ x i).1 := by
    rw [partial_step]; unfold f; bill_diff
    rw [partial_D,partial_D,h.dz]
  have b := h.sa
  rw [div_step]
  unfold lapsing
  bill_diff
  bill_entries [dotProduct,partial_D,h.da,ax_entry,ite_true,grad,Iso.B,j1,d,dnu h r]
  bill_entries [Model.nu,model,Model.m,hyp,site,h.dw,lDensity,h.lead_eq,div_eq_mul_inv,h.iw]
  unfold f
  tensor_ring! [h.cancel,h.aa]

end Hyper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
