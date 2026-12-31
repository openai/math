module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Settlement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Price of off-shell errors

Pointwise estimates `Rated` for `Scene.settle`, `stationary` and
`Venue.receipt`, and gauge decoder bounds. We use the hypotheses
`Rated` (scene geometric control) and `Soil` (background density errors).
All prices are in terms of the normalized slots (`Scene.pack`), except
that input smearings for gauge are priced by the second order slot
(`antenna`). We keep track of R-factors for stationary estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator Ultra.Grow
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ultra

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Magnitude shorthand. -/
def Owes (b : Budget) (r : Hy ℝ) (x : Hy E) : Prop := ‖x‖ ≲[b] r

namespace Owes

variable {b : Budget} {r s : Hy ℝ} {x y : Hy E}
section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem bound (h : Owes b r x) : ‖x‖ ≲[b] r := h

theorem big (h : Owes Budget.base r x) : ‖x‖ ≲ r := by ugrow [h.bound]

theorem real {a : Hy ℝ} (h : Owes b r a) : a ≲[b] r := by ugrow [h.bound]

theorem of {a : Hy ℝ} (h : a ≲[b] r) : Owes b r a := by unfold Owes; ugrow [h]

theorem via (h : Owes b r x) (e : Ev (x = y)) : Owes b r y := by
  unfold Owes; vgrow [e,h.bound]

theorem «to» (h : Owes b r x) (k : r ≲[b] s) : Owes b s x := h.bound.trans k

theorem base (h : Owes Budget.base r x) (c : Budget) : Owes c r x := c.of_bound h.big

theorem neg (h : Owes b r x) : Owes b r (-x) := by unfold Owes; vgrow [h.bound]

theorem add (h : Owes b r x) (k : Owes b r y) : Owes b r (x+y) := by
  unfold Owes; vgrow [h.bound,k.bound]

theorem sub (h : Owes b r x) (k : Owes b r y) : Owes b r (x-y) := by
  unfold Owes; vgrow [h.bound,k.bound]

theorem zero : Owes b r (fun [UIdx] => (0:E)) := by unfold Owes; vgrow []

theorem prod (h : Owes b r x) {z : Hy F} (k : Owes b r z) : Owes b r (x,z) := by
  unfold Owes; vgrow [h.bound,k.bound]

theorem fst {z : Hy (E × F)} (h : Owes b r z) : Owes b r z.1 := by
  unfold Owes; vgrow [h.bound]

theorem snd {z : Hy (E × F)} (h : Owes b r z) : Owes b r z.2 := by
  unfold Owes; vgrow [h.bound]
end

theorem smul {a : Hy ℝ} (h : Owes b r a) (k : Owes b s x) : Owes b (r*s) (a • x) := by
  unfold Owes; vgrow [h.bound,k.bound]

theorem mul {a z : Hy ℝ} (h : Owes b r a) (k : Owes b s z) : Owes b (r*s) (a*z) := h.smul k

theorem app {a : Hy (E →L[ℝ] F)} (h : Owes b r a) (k : Owes b s x) :
    Owes b (r*s) (a x) := by unfold Owes; vgrow [h.bound,k.bound]

theorem apply {a : Hy (E →L[ℝ] F)} (h : Owes b 1 a) (k : Owes b s x) :
    Owes b s (a x) := (h.app k).to (by ugrow [])

omit [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem size (h : Owes b r x) : Owes b r ‖x‖ := of h.bound

theorem near {z : E} (h : Near (𝓝 z) x) : Owes b 1 x := b.of_bound (bound_near h)

theorem const (z : E) : Owes b 1 z := b.of_bound (Bound.const _)

theorem self (r : Hy ℝ) : Owes b r r := of (by ugrow [])

variable {I J : Type}

theorem sum {f : Hy (I → E)} (h : ∀ i, Owes b r (f i)) (t : Finset I) :
    Owes b r (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i t g ih => simp only [Finset.sum_insert g]; exact (h i).add ih

variable [Fintype I] [Fintype J]

theorem pi {f : Hy (I → E)} (h : ∀ i, Owes b r (f i)) : Owes b r f := by
  have e : Ev (‖f‖ ≤ ∑ i, ‖f i‖) :=
    .of_forall (by
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        Finset.single_le_sum (f := fun _ => _) (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  unfold Owes; ugrow [e,(sum (fun i => (h i).size) Finset.univ).real]

theorem get {f : Hy (I → E)} (h : Owes b r f) (i) : Owes b r (f i) :=
  (b.of_bound (Bound.of_abs_le (.of_forall (show ∀ [UIdx], |‖f i‖| ≤ |‖f‖| by
    intro; simpa using norm_le_pi_norm f i)))).trans h.bound

theorem matrix {f : Hy (Matrix I J E)} (h : ∀ i j, Owes b r (f i j)) :
    Owes b r f := pi (fun i => pi (h i))

theorem at2 {f : Hy (Matrix I J E)} (h : Owes b r f) (i j) :
    Owes b r (f i j) :=
  ((get (f := fun u => f u) h i).get j)

theorem pair {f g : Hy M4} (h : Owes b r f) (k : Owes b s g) :
    Owes b (r*s) (EE.pair f g) :=
  sum (fun i => sum (fun j => (h.at2 i j).mul (k.at2 i j)) _) _

end Owes

/-! ## Antenna -/

/-- Smearing signal in second-order units. -/
abbrev Fork := HVal × (I3 → I3 → Smear)

def antenna (m : ℝ) (ξ : Smearing) (x : X3) : Fork :=
  ((ℓ m x)⁻¹ • hval m ξ x,D (D ξ) x)

theorem antenna_le (m : ℝ) (ξ) {x} (h : 0 ≤ ℓ m x) :
    ‖antenna m ξ x‖ ≤ size2 m ξ x := by
  rw [antenna,size2,Prod.norm_def,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr h)]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

def dawn (p : Fork) : Jet (Jet Smear) :=
  ((p.1.1, Fin.cases 0 p.1.2), Fin.cases 0 fun i => (p.1.2 i, Fin.cases 0 (p.2 i)))

theorem straight_dawn : Straight dawn := by
  have t {A} [NormedAddCommGroup A] [NormedSpace ℝ A] :
      Straight (fun p : I3 → A => Fin.cases (motive := fun _ => A) 0 p) := by
    intro x v; refine Track.pi (fun i => ?_)
    cases i using Fin.cases <;> simp <;> bill_track
  intro x v
  unfold dawn
  -- needs unary chain matching
  unfold Straight at t
  bill_track

private theorem flat_d0 {f : X3 → E} {y} (h : SmoothNear f (sp y)) :
    (jet (flat f) y).2 0 = 0 := by
  have z0 : sp (axis 0) = 0 := by funext; simp [sp,axis]
  change step _ _ _ = _
  unfold flat; bill_diff; rw [z0,map_zero]

private theorem flat_di {f : X3 → E} {y} (h : SmoothNear f (sp y)) (i) :
    (jet (flat f) y).2 i.succ = D f (sp y) i := by
  have z0 : sp (axis i.succ) = ax i := by funext; simp [sp,axis,ax,Pi.single_apply]
  change step _ _ _ = _
  unfold flat; bill_diff; rw [z0]; rfl

private theorem jj_flat {ξ : Smearing} {y} (h : SmoothNear ξ (sp y)) :
    jet (jet (flat ξ)) y =
    dawn ((ξ (sp y),D ξ (sp y)),D (D ξ) (sp y)) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => ?_)
  · cases i using Fin.cases
    · exact flat_d0 h
    · exact flat_di h _
  · have a := (track_sp y 0).smooth.continuousAt.eventually h.eventually
    have b := smooth_jet (smooth_flat h)
    have c := smooth_flat (smooth_D h)
    refine Prod.ext ?_ (funext fun j => ?_)
    · refine (b.track (axis i)).fst.slope.symm.trans ?_
      cases i using Fin.cases
      · exact flat_d0 h
      · exact flat_di h _
    · refine ((b.track (axis i)).snd.eval j).slope.symm.trans ?_
      cases j using Fin.cases with
      | zero =>
        refine (step_congr (a.mono fun _ e => flat_d0 e)).trans ?_
        cases i using Fin.cases <;> simp [step,dawn]
      | succ j =>
        refine (step_congr (a.mono fun _ e => flat_di e j)).trans
          (((c.track _).eval j).slope.trans ?_)
        change ((jet (flat (D ξ)) y).2 i) j = _
        cases i using Fin.cases
        · rw [flat_d0 (smooth_D h)]; rfl
        · rw [flat_di (smooth_D h)]; rfl

theorem Straight.jet_change {f : X4 → E} {x} {A : E → F} (h : Straight A)
    (g : SmoothNear f x) (β) :
    jet (fun y => A (f (focus β x y))) 0 = Bill.withZoom β A (jet f x) := by
  refine Prod.ext (congrArg (fun z => A (f z)) (focus_zero ..)) (funext fun i => ?_)
  have j := ((track_focus β x 0 (axis i)).change (focus_zero ..) rfl).thenApply (g.track _)
  refine (j.thenApply (h ..)).slope.trans ?_
  rw [map_smul,h.smul]; rfl

theorem jj_focus {f : X4 → E} {x} (h : SmoothNear f x) (β c : ℝ) :
    jet (jet (fun y => c • f (focus β x y))) 0 =
    withZoom β (withZoom β (c • ·)) (jet (jet f) x) := by
  rw [← ((straight_smul c).withZoom β).jet_change (smooth_jet h) β]
  have j := (track_focus β x 0 0).smooth.continuousAt.tendsto
  rw [focus_zero] at j
  exact jet_congr ((j.eventually h.eventually).mono fun _ k => jet_focus k c)

def recordTag (t : Tag) : Fork →L[ℝ] Net :=
  (decoder t.2.1).comp (op dawn)

@[bill_rule] theorem smooth_recordTag {t} (h : Quite t) :
    SmoothNear recordTag t := by
  unfold recordTag; bill_track; exact h

namespace Scene.OpenAt
variable {s : Scene} {ξ : Smearing} {y : X4} (h : s.OpenAt y)
include h

theorem signal_eq (a : SmoothNear ξ (sp y)) :
    jet (jet (s.signal y (flat ξ))) 0 = dawn (antenna s.m ξ (sp y)) := by
  have p : s.L y * ((s.L y)^2)⁻¹ = (s.L y)⁻¹ := by field_simp [h.length.ne']
  unfold signal; rw [jj_focus (smooth_flat a),jj_flat a]
  change _ = dawn (((s.L y)⁻¹ • ((s.L y)⁻¹ • _,_)),_)
  refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => ?_)
  · simp [withZoom,dawn,smul_smul,sq,mul_inv_rev]
  · cases i using Fin.cases <;> simp [withZoom,dawn,smul_smul,p]
  · cases i using Fin.cases
    · apply Prod.ext
      · simp [withZoom,dawn]
      · funext; simp [withZoom,dawn]
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [withZoom,dawn,smul_smul,p]
    · cases j using Fin.cases <;> simp [withZoom,dawn,smul_smul,p,h.length.ne']

theorem record (a : SmoothNear ξ (sp y)) (m) :
    s.pack (s.send ξ) y = recordTag (s.tag m y) (antenna s.m ξ (sp y)) := by
  rw [send,h.pack_role (smooth_flat a),h.signal_eq a,
    recordTag,ContinuousLinearMap.comp_apply,straight_dawn.op]
  rfl

theorem voice_eq (a : SmoothNear ξ (sp y)) :
    withZoom (s.L y) ((s.Z y * (s.L y)^2)⁻¹ • ·) (jet (s.voice ξ) y) =
      (liftOp (liftOp speaker) (s.double y) (dawn (antenna s.m ξ (sp y)))).1 := by
  rw [← h.signal_eq a, ← h.frame_generate (smooth_flat a)]
  exact (jet_focus_zero (h.send_gauge a).vector _ _).symm

end Scene.OpenAt

/-! ## Time derivatives of escapement terms -/

namespace Scene

@[bill_rule] theorem smooth_tick {f : X4 → E} {y} (h : SmoothNear f y) :
    SmoothNear (tick f) y := by unfold tick; bill_track

theorem tick_jet {f : X4 → E} {y} (h : SmoothNear f y) :
    tick (jet f) y = jet (tick f) y := by
  change step _ _ _ = _
  unfold jet tick
  change step _ _ _ = (_,fun i => step _ _ (axis i))
  bill_diff
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [map_zero,add_zero]
  exact (Eventually.self_of_nhds h).isSymmSndFDerivAt (by simp) _ _

variable {s : Scene} {u v : Script} {y : X4}

theorem sp_axis0 : sp (axis 0) = 0 := by funext; simp [sp,axis]

namespace OpenAt
variable (h : s.OpenAt y)
include h

theorem trackPack (a : SmoothNear u y) :
    Track (s.pack u) y (axis 0) (s.pack u y) (s.pack (tick u) y) := by
  have k := ((smooth_jet a).track _).change rfl (tick_jet a)
  unfold pack L
  bill_track
  · exact h.length.ne'
  · simp [sp_axis0]

theorem smooth_plate : SmoothNear s.plate y := by
  have g := h.smooth
  have a : SmoothNear (fun p : X4 × X4 => s.profile p.1 p.2) (y,0) := by
    unfold profile focus L; bill_track; simpa
  exact (Prism.smooth_family_jet a).comp
    (g := fun z => (z,0)) (by bill_track)

theorem tickPlate {m : ℝ} (g : m ≠ 0) :
    tick s.plate y = m • (s.tag m y).2.2 := by
  have r : Track (Slide m y) 0 1 y (m⁻¹ • axis 0) := by
    unfold Slide; bill_track
    · simp
    · funext i; cases i using Fin.cases <;> simp [axis]
  change _ = m • fderiv ℝ _ _ _
  rw [(r.thenApply (h.smooth_plate.track _)).slope,map_smul,smul_smul,mul_inv_cancel₀ g,one_smul]
  rfl

end OpenAt
end Scene

structure Upkeep (b : Budget) (y : Hy X4) (z r : Hy ℝ) (f : Hy (X4 → E)) : Prop where
  smooth : Ev (SmoothNear f y)
  here : Owes b r (f y)
  tick : Owes b r (z • tick f y)

variable {b : Budget} {y : Hy X4}

namespace Upkeep

variable {z r t : Hy ℝ} {f g : Hy (X4 → E)}

theorem «to» (h : Upkeep b y z r f) (a : r ≲[b] t) :
    Upkeep b y z t f := ⟨h.smooth,h.here.to a,h.tick.to a⟩

theorem via (h : Upkeep b y z r f) (e : Ev (f =ᶠ[𝓝 y] g)) :
    Upkeep b y z r g := by
  refine ⟨?_,h.here.via (e.mono fun j => j.self_of_nhds),h.tick.via ?_⟩
  · filter_upwards [e,h.smooth] with i ei hi; exact hi.congr ei
  · filter_upwards [e] with i ei; rw [Bill.tick,ei.fderiv_eq]; rfl

theorem add (h : Upkeep b y z r f) (k : Upkeep b y z r g) :
    Upkeep b y z r (fun u => f u + g u) := by
  refine ⟨?_,h.here.add k.here,(h.tick.add k.tick).via ?_⟩ <;>
    filter_upwards [h.smooth,k.smooth] with i h k
  · bill_track
  · rw [← smul_add]
    exact congrArg _ (((h.track _).add (k.track _)).slope.symm)

theorem app {m : Hy (X4 → (E →L[ℝ] F))}
    (k : Upkeep b y z t m) (h : Upkeep b y z r f) :
    Upkeep b y z (t*r) (fun u => m u (f u)) := by
  refine ⟨?_,k.here.app h.here,((k.tick.app h.here).add (k.here.app h.tick)).via ?_⟩ <;>
    filter_upwards [h.smooth,k.smooth] with i h k
  · bill_track
  · unfold Bill.tick
    rw [((k.track _).app (h.track _)).slope,map_smul,smul_add]; rfl

theorem const (x : E) : Upkeep b y z 1 (fun _ => x) :=
  ⟨.of_forall (by intro; bill_track),.const _,Owes.zero.via (.of_forall (by simp [Bill.tick]))⟩

theorem apply {m : Hy (X4 → (E →L[ℝ] F))}
    (k : Upkeep b y z 1 m) (h : Upkeep b y z r f) :
    Upkeep b y z r (fun u => m u (f u)) := (k.app h).to (by ugrow [])

theorem smul {m : Hy (X4 → ℝ)}
    (k : Upkeep b y z t m) (h : Upkeep b y z r f) :
    Upkeep b y z (t*r) (fun u => m u • f u) :=
  ((const (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)).apply k).app h

end Upkeep

def Twice (f : E → F → G) : Prop := ∃ Q : E →L[ℝ] F →L[ℝ] G, ∀ x z, Q x z = f x z

theorem twice [FiniteDimensional ℝ E] {f : E → F → G}
    (a : ∀ x, Straight (f x)) (b : ∀ z, Straight (fun x => f x z)) : Twice f := by
  let q : E →ₗ[ℝ] F →L[ℝ] G :=
    { toFun := fun x => op (f x)
      map_add' := fun x y => ContinuousLinearMap.ext fun z => by
        rw [add_apply,(a _).op,(a _).op,(a _).op]
        simpa only [(b z).op] using map_add (op fun x => f x z) x y
      map_smul' := fun r x => ContinuousLinearMap.ext fun z => by
        rw [smul_apply,(a _).op,(a _).op]
        exact (b z).smul r x }
  exact ⟨q.toContinuousLinearMap,fun _ => (a _).op⟩

theorem Owes.twice {r t : Hy ℝ} {a : E → F → G} {x : Hy E} {v : Hy F}
    (h : Owes b r x) (k : Owes b t v) (q : Twice a) : Owes b (r*t) (a x v) := by
  obtain ⟨Q,e⟩ := q
  exact (((Owes.const Q).apply h).app k).via (.of_forall (e ..))

theorem Upkeep.twice {z r t : Hy ℝ} {a : E → F → G}
    {x : Hy (X4 → E)} {v : Hy (X4 → F)}
    (h : Upkeep b y z r x) (k : Upkeep b y z t v) (q : Twice a) :
    Upkeep b y z (r*t) (fun u => a (x u) (v u)) := by
  obtain ⟨Q,e⟩ := q
  exact (((Upkeep.const Q).apply h).app k).via
    (.of_forall (Eventually.of_forall fun _ => e ..))

theorem twice_pair : Twice (fun a b : M4 => EE.pair a b) := by
  apply twice <;> intro _ _ _ <;> unfold EE.pair <;> bill_track <;> simp

theorem twice_push0 : Twice push0 := by
  apply twice <;> intro _ _ _ <;> unfold push0 advect EE.lieDen <;> bill_track <;> simp

/-! ## Uniformly priced scene -/

/-- A scene with bounded coefficients at the point, including velocity.
No density assumption. -/
structure Rated (s : Hy Scene) (a : Hy ℝ) (y : Hy X4) : Prop where
  scale : Ev (0 < a)
  small : a ≲ 1
  here : Ev (s.OpenAt y)
  anchor : ∃ q : Tag, Quite q ∧ Near (𝓝 q) (s.tag a y)

/-- Density assumption in normalized units. -/
structure Soil (b : Budget) (s : Hy Scene) (y : Hy X4) (τ : Hy ℝ) : Prop where
  value : Owes b (τ / (s.Z y)^2) (ein s.Λ s.g y)
  slope : Owes b (τ / (s.Z y)^3) (jet (ein s.Λ s.g) y).2

namespace Rated
open scoped Ultra.VPrice.Fall

variable {s : Hy Scene} {a : Hy ℝ} (h : Rated s a y)
include h

theorem tag {c : Tag → E} (k : ∀ t, Quite t → SmoothNear c t) :
    Owes b 1 (c (s.tag a y)) := by
  obtain ⟨_,q,g⟩ := h.anchor
  exact Owes.near (g.map (k _ q).continuousAt)

theorem plate {c : Plate → E} (k : ∀ p, Nice p.1 → SmoothNear c p) :
    Owes b 1 (c (s.plate y)) :=
  h.tag (c := fun t => c t.2.1.1) (fun _ q =>
    (k _ q).comp (g := fun t : Tag => t.2.1.1) (by bill_track))

theorem length : Ev (0 < s.L y) := h.here.mono Scene.OpenAt.length
theorem pos : Ev (0 < s.Z y) := h.here.mono Scene.OpenAt.pos
theorem z : s.Z y ≲ 1 := by ugrow [h.pos,show Ev (s.Z y ≤ 1) from .of_forall (z_le_one ..)]

theorem lengths : (s.Z y ≲ 1) ∧ (1 ≲ R (sp y)) ∧
    (s.L y ≐ R (sp y)*s.Z y) ∧ Ev (s.L y ≠ 0) :=
  ⟨h.z, by ugrow [show Ev (1 ≤ R (sp y)) from .of_forall (one_le_R _)],
    show s.L y ≐ s.L y by ugrow [], h.length.mono ne_of_gt⟩

theorem tick_plate : Owes b 1 (tick s.plate y) := by
  have v := h.tag (b := b) (c := fun t => t.2.2) (by intros; bill_track)
  exact (((Owes.of (b.of_bound h.small)).smul v).to (by ugrow [])).via (by
    filter_upwards [h.here,h.scale] with i g j; exact (g.tickPlate j.ne').symm)

theorem keep_plate {c : Plate → E} (k : ∀ p, Nice p.1 → SmoothNear c p) :
    Upkeep b y (s.Z y) 1 (fun u => c (s.plate u)) := by
  have m := (h.plate (b := b) (c := fderiv ℝ c)
      (fun _ g => (k _ g).fderiv_right)).apply h.tick_plate
  refine ⟨?_,h.plate k,(((Owes.self (s.Z y)).smul m).to (by ugrow [h.z])).via ?_⟩
  · exact h.here.mono fun g => (k _ g.profileNice).comp g.smooth_plate
  · exact h.here.mono fun g => congrArg _ (((g.smooth_plate.track _).thenApply
      ((k _ g.profileNice).track _)).slope.symm)

variable {ξ : Hy Smearing} {W r t τ : Hy ℝ} {u v : Hy Script}

theorem gauge (aξ : Ev (SmoothNear ξ (sp y)))
    (k : Owes b W (antenna s.m ξ (sp y))) :
    Owes b W (s.pack (s.send ξ) y) := by
  apply ((h.tag (fun _ => smooth_recordTag)).apply k).via
  filter_upwards [h.here,aξ] with i g c
  exact (g.record c a).symm

theorem change (c : Ev (SmoothNear u y)) (p : Owes b r (s.pack u y)) :
    Owes b (R (sp y)*r) (s.change u y) := by
  apply ((Owes.self (R (sp y))).smul ((h.plate (fun _ => smooth_stamp)).apply p)).via
  filter_upwards [h.here,c] with i g e; exact (g.change_eq e).symm

theorem curve (j : Soil b s y τ) (c : Ev (SmoothNear u y)) (d : Ev (SmoothNear v y))
    (p : Owes b r (s.pack u y)) (q : Owes b t (s.pack v y)) :
    Owes b (R (sp y)^2 * τ * r * t) (s.curve u v y) := by
  have m := (Owes.self ((s.L y)^2)).smul (((h.plate (fun _ => smooth_stamp2)).apply p).app q)
  apply ((j.value.pair m).to (by ugrow [h.lengths])).via
  filter_upwards [h.here,c,d] with i g hu hv
  rw [Scene.curve,g.second_eq hu hv]

omit h in
private theorem unsqueeze {C : Hy ℝ} {X : Hy E} (c : Ev (C ≠ 0))
    (p : Owes b W (C • X)) : Owes b (C⁻¹*W) X :=
  ((Owes.self C⁻¹).smul p).via (c.mono fun e => inv_smul_smul₀ e _)

theorem voice (aξ : Ev (SmoothNear ξ (sp y)))
    (k : Owes b W (antenna s.m ξ (sp y))) :
    Owes b (s.Z y * (s.L y)^2 * W) (s.voice ξ y) ∧
    Owes b (s.Z y * s.L y * W) (jet (s.voice ξ) y).2 := by
  have d : Owes b W (dawn (antenna s.m ξ (sp y))) :=
    ((Owes.const (op dawn)).apply k).via (.of_forall (straight_dawn.op _))
  have p : Owes b W (withZoom (s.L y) ((s.Z y * (s.L y)^2)⁻¹ • ·) (jet (s.voice ξ) y)) := by
    have c := h.tag (b := b) (c := fun t => liftOp (liftOp speaker) t.2.1)
      (fun _ g => by bill_track; exact g)
    apply ((c.apply d).fst).via
    filter_upwards [h.here,aξ] with i g e; exact (g.voice_eq e).symm
  have e : Ev ((s.Z y * (s.L y)^2)⁻¹ ≠ 0) := by ugrow [h.pos,h.length]
  refine ⟨(unsqueeze e p.fst).to (by ugrow []),
    Owes.pi (fun i => (unsqueeze e (unsqueeze h.lengths.2.2.2 (p.snd.get i))).to (by ugrow []))⟩

omit h in
private theorem adv {X : Hy (Jet X4)} {A : Hy (Jet M4)} {r₁ r₂ t₁ t₂ : Hy ℝ}
    (x : Owes b r₁ X.1) (xd : Owes b r₂ X.2)
    (p : Owes b t₁ A.1) (d : Owes b t₂ A.2)
    (c : r₁*t₂ ≲[b] r) (g : r₂*t₁ ≲[b] r) :
    Owes b r (advect X A) := by
  apply Owes.matrix; intro i j
  unfold advect EE.lieDen
  have e k l m n := (((xd.get k).get l).mul (p.at2 m n)).to g
  simp only [Matrix.of_apply]
  apply Owes.sum
  intro k
  exact (((((x.get k).mul ((d.get k).at2 i j)).to c).add (e k k i j)).sub
    (e k i k j)).sub (e k j i k)

theorem toll (j : Soil b s y τ) (c : Ev (SmoothNear u y))
    (aξ : Ev (SmoothNear ξ (sp y)))
    (p : Owes b r (s.pack u y)) (k : Owes b W (antenna s.m ξ (sp y))) :
    Owes b (R (sp y)^3 * τ * W * r) (s.toll u ξ y) := by
  obtain ⟨x,xd⟩ := h.voice aξ k
  have m := adv (r := R (sp y)^2 * τ * W) (X := jet (s.voice ξ) y) x xd
    (A := jet (ein s.Λ s.g) y) j.value j.slope (by ugrow [h.lengths]) (by ugrow [h.lengths])
  exact ((m.pair (h.change c p)).to (by ugrow [])).add
    ((h.curve j (by
      filter_upwards [h.here,aξ] with i g e; exact (g.send_actor e).smooth)
      c (h.gauge aξ k) p).to (by ugrow [h.lengths]))

theorem metric : Owes b ((s.Z y)^2)⁻¹ (s.g y) := by
  have c := h.plate (b := b) (c := fun p => full p.1)
    (fun _ g => by bill_track; exact g)
  apply (unsqueeze (show Ev ((s.Z y)^2 ≠ 0) by ugrow [h.pos])
    (W := 1) (X := s.g y) ?_).to (by ugrow [])
  exact c.via (h.here.mono fun g => by simpa [Scene.plate,jet] using g.full_scale 0)

theorem fine {f : Hy (X4 → M4)} (aξ : Ev (SmoothNear ξ (sp y)))
    (k : Owes b W (antenna s.m ξ (sp y)))
    (d : Owes b r (EE.Spot.divDen s.g f y)) :
    Owes b (R (sp y)^2 * r * W) (s.fine f ξ y) := by
  unfold Owes Scene.fine; mvbound [d.bound,(h.metric (b := b)).bound,(h.voice aξ k).1.bound]
  ugrow [h.lengths]

private theorem keep_pack (c : Ev (SmoothNear u y))
    (p : Owes b r (s.pack u y)) (q : Owes b r (s.pack (tick u) y)) :
    Upkeep b y (s.Z y) r (s.pack u) := by
  refine ⟨?_,p,?_⟩
  · filter_upwards [h.here,c] with i g e; exact (g.trackPack e).smooth
  · apply (((Owes.self (s.Z y)).smul q).to (by ugrow [h.z])).via
    filter_upwards [h.here,c] with i g e
    rw [tick,(g.trackPack e).slope]

omit h in
theorem keep_flat {g : Hy (X3 → E)} {z : Hy ℝ}
    (c : Ev (SmoothNear g (sp y))) (k : Owes b r (g (sp y))) :
    Upkeep b y z r (flat g) :=
  ⟨c.mono smooth_flat,k,Owes.zero.via (c.mono fun e => by
    change 0 = z • (jet (flat g) y).2 0; rw [flat_d0 e,smul_zero])⟩

open Scene (announce)

omit h in
theorem pack_announce {s : Scene} {y : X4} {ξ : Smearing} (a : SmoothNear ξ (sp y)) :
    s.pack (announce ξ) y = (0,hval s.m ξ (sp y)) := by
  simpa using s.pack_announce (y 0) a

private theorem keep_announce (aξ : Ev (SmoothNear ξ (sp y)))
    (k : Owes b W (antenna s.m ξ (sp y))) :
    Upkeep b y (s.Z y) (s.L y * W) (s.pack (announce ξ)) := by
  have j : Owes b (s.L y * W) (hval s.m ξ (sp y)) :=
    (unsqueeze (show Ev ((s.L y)⁻¹ ≠ 0) by ugrow [h.length]) k.fst).to (by ugrow [])
  apply (keep_flat (g := fun z => ((0:YVal),hval s.m ξ z)) ?_ (Owes.zero.prod j)).via
  · refine aξ.mono fun c =>
      ((track_sp y 0).smooth.continuousAt.eventually c.eventually).mono
        fun _ e => (pack_announce e).symm
  · filter_upwards [aξ,h.length] with i c d
    unfold hval; bill_track
    exact d.ne'

private theorem keep_X (aξ : Ev (SmoothNear ξ (sp y)))
    (k : Owes b W (antenna s.m ξ (sp y))) :
    Upkeep b y (s.Z y) (s.Z y * (s.L y)^2 * W) (s.voice ξ) := by
  obtain ⟨x,d⟩ := h.voice aξ k
  refine ⟨?_,x,((Owes.self (s.Z y)).smul (d.get 0)).to (by ugrow [h.lengths])⟩
  filter_upwards [h.here,aξ] with i g c; exact (g.send_gauge c).vector

private theorem keep_ein (j : Soil b s y τ) :
    Upkeep b y (s.Z y) (τ / (s.Z y)^2) (ein s.Λ s.g) :=
  ⟨h.here.mono fun k => smooth_ein _ k.goodG,j.value,
    ((Owes.self (s.Z y)).smul (j.slope.get 0)).to (by ugrow [])⟩

private theorem keep_J (c : Ev (SmoothNear u y))
    (p : Upkeep b y (s.Z y) r (s.pack u)) :
    Upkeep b y (s.Z y) (R (sp y)*r) (s.change u) := by
  have g : Upkeep b y (s.Z y) (R (sp y)) (flat R) :=
    keep_flat (.of_forall (smooth_R _)) (Owes.self _)
  apply (g.smul ((h.keep_plate (fun _ => smooth_stamp)).apply p)).via
  filter_upwards [h.here,c] with i k w
  filter_upwards [k.near,w.eventually] with _ z e; exact (z.change_eq e).symm

private theorem keep_curve (j : Soil b s y τ)
    (c : Ev (SmoothNear u y)) (d : Ev (SmoothNear v y))
    (p : Upkeep b y (s.Z y) r (s.pack u))
    (q : Upkeep b y (s.Z y) t (s.pack v)) :
    Upkeep b y (s.Z y) (R (sp y)^2 * τ * r * t) (s.curve u v) := by
  have g : Upkeep b y (s.Z y) ((s.L y)^2) (flat fun x => ℓ s.m x ^ 2) :=
    keep_flat (.of_forall (by intro; bill_track)) (Owes.self _)
  have m := g.smul (((h.keep_plate (fun _ => smooth_stamp2)).apply p).app q)
  apply (((h.keep_ein j).twice m twice_pair).to (by ugrow [h.lengths])).via
  filter_upwards [h.here,c,d] with i k hu hv
  filter_upwards [k.near,hu.eventually,hv.eventually] with _ z a g
  rw [Scene.curve,z.second_eq a g]; rfl

theorem escrow (j : Soil b s y τ) (c : Ev (SmoothNear u y))
    (aξ : Ev (SmoothNear ξ (sp y)))
    (p : Owes b r (s.pack u y)) (q : Owes b r (s.pack (tick u) y))
    (k : Owes b W (antenna s.m ξ (sp y))) :
    Owes b (R (sp y)^3 * τ * W * r) (tick (s.escrow u ξ) y) := by
  have g := h.keep_pack c p q
  have m := ((h.keep_X aξ k).twice (h.keep_ein j) twice_push0).twice (h.keep_J c g) twice_pair
  have n := h.keep_curve j (aξ.mono Scene.smooth_announce) c (h.keep_announce aξ k) g
  exact (unsqueeze (h.pos.mono ne_of_gt)
    ((m.to (by ugrow [h.lengths])).add n).tick).to (by ugrow [h.lengths])

omit h in
private theorem halve_map : ∃ Q : M4 →L[ℝ] M4, ∀ k y, halve k y = Q (k y) := by
  have a : Straight (fun z : M4 => Matrix.of fun i j => (z i j + z j i)/2) := by
    intro _ _; bill_track
  exact ⟨_,fun _ _ => (a.op _).symm⟩

theorem encode {k : Hy (X4 → M4)} (c : Ev (SmoothNear k y))
    (p : ‖k y‖ + s.Z y * ‖fderiv ℝ k y‖ ≲[b] r) :
    Owes b r (s.pack (s.encode (halve k)) y) := by
  obtain ⟨Q,e⟩ := halve_map
  have k0 : Owes b r (halve k y) :=
    ((Owes.const Q).apply (show Owes b r (k y) by unfold Owes; ugrow [h.pos,p])).via
      (.of_forall (e ..).symm)
  have k1 (i) : Owes b (r / s.Z y) ((jet (halve k) y).2 i) := by
    have w : Owes b (r / s.Z y) (fderiv ℝ k y (axis i)) := by
      unfold Owes; vgrow [p,h.pos]
    apply ((Owes.const Q).apply w).via
    filter_upwards [c] with j g
    rw [funext (e _)]
    change _ = step _ _ _
    bill_diff; simp
  have o := Owes.self (b := b) (s.Z y / s.L y)
  have g : Owes b r (withZoom (s.L y) ((s.Z y / s.L y) • ·) (jet (halve k) y)) :=
    ((o.smul k0).to (by ugrow [h.lengths])).prod (Owes.pi fun i =>
      ((Owes.self (s.L y)).smul (o.smul (k1 i))).to (by ugrow []))
  apply ((h.plate (fun _ => smooth_decode)).apply g).via
  filter_upwards [h.here,c] with i a j
  exact (a.pack_encode (by unfold halve; bill_track)).symm

end Rated

/-! ## The stationary scene -/

theorem station_g (v) : (station v).g = v := by
  funext x
  simp [station,site,Scene.g,Scene.ink,full]

private def route (g : M4) : M4 →L[ℝ] M4 :=
  op (fun h => (2 : ℝ)⁻¹ • (2 * vol g) •
    EE.raise g⁻¹ (h + (0 - EE.half * EE.pair g⁻¹ h) • g))

private theorem route_apply (g y) : ein 0 g y = route (g y) (EE.Spot.ricci g y) := by
  symm
  apply Straight.op
  intro _ _
  unfold EE.raise EE.pair
  bill_track
  simp only [zero_mul,zero_add,smul_zero,add_zero,mul_zero,zero_smul]

private theorem smooth_route {g : M4} (h : g.det ≠ 0) : SmoothNear route g := by
  unfold route EE.raise; bill_track <;> exact h

private theorem route_jet {g y} (h : RegularG g y) (R) :
    let A := withZoom R (fun x => x)
    A (jet (ein 0 g) y) = liftOp route (A (jet g y)) (A (jet (EE.Spot.ricci g) y)) := by
  dsimp only
  rw [funext (route_apply g),jet_apply (smooth_route h.ne) h.smooth
    (Cal.niceM_real.mp h.spot.nice_ricci),liftOp_apply,liftOp_apply]
  simp [withZoom,smul_add]

theorem rated_of_rack {s : Hy Scene} {a : Hy ℝ} (ha : Ev (0 < a)) (k : a ≲ 1)
    (h : Ev (s.OpenAt y)) (r : Ev (s.tag a y ∈ rack)) : Rated s a y := by
  obtain ⟨_,g,m⟩ := near_of_isCompact rack_compact r
  exact ⟨ha,k,h,_,rack_quite g,m⟩

variable {d : Hy Data} {p : Hy Params} {x : Hy X3}

namespace Look
variable {q : Prism} {v : Hy (X4 → M4)} {μ : Hy ℝ} (h : Look d p x q v μ)
include h

theorem rated : Rated (station v) d.m (d.pt p x) := by
  refine rated_of_rack h.shape.mass h.shape.tiny.bound ?_ h.stationRack
  filter_upwards [h.regular,h.stationRack,h.eye] with i r k j
  apply Scene.open_of_quite (rack_quite k) _ r
  · exact weight_smooth _ zero_le_one _ (by rw [Data.sp_pt]; exact j.1)
  · exact show 0 < z 0 _ by simp

theorem metric : Ev (RegularG v (d.pt p x)) :=
  h.rated.here.mono fun k => by simpa only [station_g] using k.goodG

omit h in
private theorem scanJet {f y m} (a : SmoothNear f y) (p : 0 < m) :
    let j := jet (readoutG m y f) 0
    withZoom (R (sp y)) (fun x => x) (jet f y) =
      (j.1, Fin.cases ((R (sp y)*m) • j.2 0) (fun i => j.2 i.succ)) := by
  have tr (u : X4) : Track (scan m y) 0 u y (tx (u 0 / m) (R (sp y) • sp u)) := by
    unfold scan; bill_track
    · exact scan_zero _ _
    · simp
  have e (i) := ((tr (axis i)).thenApply (a.track _)).slope
  refine Prod.ext (congrArg f (scan_zero m y).symm) (funext fun i => ?_)
  cases i using Fin.cases <;>
    unfold readoutG <;>
    simp only [jet,withZoom,e,Fin.cases_zero,Fin.cases_succ,← map_smul] <;>
    apply congrArg <;> funext j <;>
    cases j using Fin.cases <;> simp [axis,sp,Pi.single_apply]
  field_simp

private theorem ric :
    Owes Budget.base (d.m ^ 50) (withZoom (R x) (fun x => x)
      (jet (EE.Spot.ricci v) (d.pt p x))) := by
  have s : Ev (SmoothNear (EE.Spot.ricci v) (d.pt p x)) :=
    h.metric.mono fun k => Cal.niceM_real.mp k.spot.nice_ricci
  have j : JetAt Budget.base 1 (d.m ^ 50) (readoutG d.m (d.pt p x) (EE.Spot.ricci v)) 0 :=
    ⟨s.mono fun g => (smooth_readoutG _ g).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top),Budget.of_bound _ (h.ref.ricci x h.eye)⟩
  have k : Owes _ _ _ := (JA_jet (n := 0) j).val
  have t := (h.shape.mass.and s).mono fun g => scanJet g.2 g.1
  simp only [Data.sp_pt] at t
  refine Owes.via ?_ (t.mono Eq.symm)
  apply k.fst.prod
  apply Owes.pi; intro i
  cases i using Fin.cases
  · have m : Ev (0 ≤ d.m * R x ∧ d.m * R x ≤ 3) := by
      filter_upwards [h.shape.mass,h.shape.small,h.shell] with _ a b c using dil_range a.le b c.2
    exact ((Owes.self (R x*d.m)).smul (k.snd.get 0)).to
      (by ugrow [m.mono And.left,m.mono And.right])
  · exact k.snd.get _

private theorem metric_anchor : ∃ j : Jet M4, j.1.det ≠ 0 ∧
    Near (𝓝 j) (withZoom (R x) (fun x => x) (jet v (d.pt p x))) := by
  obtain ⟨t,k,e⟩ := h.rated.anchor
  let c := fun t : Tag => prolong full t.2.1.1
  have s : SmoothNear c t := by unfold c; bill_track; exact k
  have g : Ev (c ((station v).tag d.m (d.pt p x)) =
      withZoom (R x) (fun x => x) (jet v (d.pt p x))) := by
    filter_upwards [h.rated.here] with i a
    refine a.plate_scale.trans ?_
    rw [station_g]
    simp [Scene.Z,Scene.L,station,site,ℓ]
  have n := (e.map s.continuousAt).congr g
  have a : Chart (c t).1 := Nice.full k
  have sy : Near (𝓝 (c t).1) (v (d.pt p x)) := n.map continuousAt_fst
  have t0 : IsClosed {v : M4 | v.IsSymm} :=
    isClosed_eq (by fun_prop) continuous_id
  have z := sy.closed t0 (h.regular.mono fun a => a.sym.self_of_nhds)
  refine ⟨_,?_,n⟩
  rw [← a.recover z]; exact (a.good z).metric_ne

theorem soil : Soil Budget.base (station v) (d.pt p x) (d.m ^ 50) := by
  obtain ⟨_,e,n⟩ := h.metric_anchor
  have a := n.map (smooth_liftOp (smooth_route e)).continuousAt
  have j : Owes Budget.base (d.m ^ 50)
      (withZoom (R x) (fun x => x) (jet (ein 0 v) (d.pt p x))) :=
    ((Owes.near a).apply h.ric).via (h.metric.mono fun k => (route_jet k _).symm)
  constructor <;>
    simp only [station_g] <;> simp [station,site,Scene.Z]
  · exact j.fst
  apply Owes.pi
  intro i
  unfold Owes
  have u : ‖R x • (jet (ein 0 v) (d.pt p x)).2 i‖ ≲ d.m ^ 50 := (j.snd.get i).big
  vgrow [u,show Ev (1 ≤ R x) from .of_forall (one_le_R _)]

end Look

theorem rated (g : Ev (d.Ready p)) (hx : Ev (x ∈ exterior d.m)) :
    Rated (d.scene p.2) d.m (d.pt p x) := by
  have m := g.mono Data.Ready.mass
  refine rated_of_rack m (by ugrow [m,g.mono Data.Ready.small]) ?_ ?_
  · filter_upwards [g,hx] with _ h k; exact h.at_point k
  · filter_upwards [g,hx] with _ h k; exact h.compact _ (exterior_shell k)

theorem soil (g : Ev (d.Ready p)) (hx : Ev (x ∈ exterior d.m)) {τ : Hy ℝ}
    (h : (z d.m x)^2 * ‖d.density p.2 (d.pt p x)‖ ≲[b] τ)
    (k : (z d.m x)^3 * ‖fderiv ℝ (d.density p.2) (d.pt p x)‖ ≲[b] τ) :
    Soil b (d.scene p.2) (d.pt p x) τ := by
  have j : Owes b (τ / (z d.m x)^3) (jet (d.density p.2) (d.pt p x)).2 := by
    apply Owes.pi; intro i
    have a : Ev (0 < z d.m x) := hx.mono fun e => e.1
    change ‖fderiv ℝ _ _ (axis i)‖ ≲[b] _
    vgrow [a,k]
  constructor
  · change Owes b (τ / z d.m (sp (d.pt p x)) ^ 2)
      ((2:ℝ)⁻¹ • d.density p.2 (d.pt p x))
    have a : Ev (0 < z d.m x) := hx.mono fun e => e.1
    simp only [Data.sp_pt]
    unfold Owes; vgrow [a,h]
  · simp only [Scene.Z,Data.sp_pt]
    apply (((Owes.const (2:ℝ)⁻¹).smul j).to ?_).via
    · filter_upwards [g,hx] with i r e
      have m := (r.at_point e).goodG.spot
      have a : SmoothNear (d.density p.2) (d.pt p x) :=
        Cal.niceM_real.mp (m.nice_density _ m.nice_vol)
      exact congrArg Prod.snd (jet_const_smul _ a).symm
    · simp only [Data.scene,site,one_mul]; exact .refl _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
