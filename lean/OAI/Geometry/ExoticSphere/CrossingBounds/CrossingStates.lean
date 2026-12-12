import OAI.Geometry.ExoticSphere.CrossingBounds.SlotChart

/-!
Matching positions and tangent vectors place the crossing legs in successive charts and give the
left and right states of the motion.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

open Skein.PhasedTangle Skein.TangleCategory
open Skein.WeightedTangle.Crossing (displacementProfile)

/-! The legs in raw coordinates. -/

def arc (e : Offset) (b : Bool) (u : ℝ) : PortCoordinates :=
  (Crossing.pos e.val b u, u)

def sign (b : Bool) : ℝ := cond b 1 (-1)

def pin (b : Bool) := (1-sign b)/2

lemma sign_sq (b) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

lemma axes_pair (p : ℝ × ℝ) : axes (pair p) = p := rfl

lemma axes_pos (e b u) : axes (Crossing.pos e b u) =
    (sign b * displacementProfile u / 4, pin b * e * bump u) := by
  cases b <;> simp [Crossing.pos, axes_pair, pin, sign]
  ring

lemma axialCoord_arc (e b u) : axialCoord (arc e b u) = u := rfl

lemma widthCoord_arc (e b u) : widthCoord (arc e b u) = sign b * displacementProfile u / 4 :=
  congrArg Prod.fst (axes_pos ..)

lemma heightCoord_arc (e b u) : heightCoord (arc e b u) = pin b * e.val * bump u :=
  congrArg Prod.snd (axes_pos ..)

lemma arc_small (e b u) : ‖(arc e b u).1‖ < 1/2 := by
  have v : |widthCoord (arc e b u)| ≤ 1/8 := by
    rw [widthCoord_arc, abs_div, abs_mul,
      show |sign b| = 1 by cases b <;> norm_num [sign],
      abs_of_pos (show (0:ℝ)<4 by norm_num)]
    linarith [Crossing.displacementProfile_abs u]
  have z : |heightCoord (arc e b u)| ≤ 1/4 := by
    rw [heightCoord_arc, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (Crossing.bump_nonneg u)]
    exact ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (Crossing.bump_nonneg u))
      (by cases b <;> norm_num [pin,sign] : |pin b| ≤ 1)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Crossing.bump_le_one u))).trans e.prop
  nlinarith [norm_transverse (arc e b u), abs_le.mp v, abs_le.mp z]

lemma inBox_arc (e b) {u} (h : |u| < 2) : InBox (arc e b u) :=
  have d := (arc_small e b u).trans (show (1 : ℝ)/2 < 2 by norm_num)
  ⟨h, (widthCoord_le _).trans_lt d, (heightCoord_le _).trans_lt d⟩

lemma inChartImage_arc (e b) {u} (h : |u| < 1) : InChartImage (arc e b u) :=
  inChartImage_iff.mpr ⟨h, (arc_small ..).trans (by norm_num)⟩

abbrev wire (e : Offset) (b) := Crossing.branch Crossing.standardFraming e b

lemma l_smooth (u) : SmoothAt R R displacementProfile u :=
  (smoothAt_self_iff ..).mpr (.of_forall fun _ => Crossing.displacementProfile_smooth.contDiffAt)

lemma tangentMap_pos (e b) (u t : ℝ) :
    TangentMap R Sheet (Crossing.pos e b) u t
      (axes.symm (sign b * (t * deriv displacementProfile u)/4, pin b * e * (t * deriv bump u))) :=
  let v := TangentMap.self (A := R) u t
  ((((v.comp_real (l_smooth _)).scale (sign b)).div 4).axesPair
    ((v.comp_real (CrossingBounds.bump_smooth _)).scale (pin b * e))).germ
      (.of_forall fun _ => axes.symm_apply_eq.mpr (axes_pos ..).symm)

def alongV (b : Bool) (u : ℝ) (w : PortCoordinates) :=
  widthCoord w - sign b * (axialCoord w * deriv displacementProfile u)/4

def alongZ (e : Offset) (b : Bool) (u : ℝ) (w : PortCoordinates) :=
  heightCoord w - pin b * e.val * (axialCoord w * deriv bump u)

lemma tilt_axes (v : Plane) : axes (Crossing.standardFrame v) = ((axes v).2, -(axes v).1) := rfl

lemma wire_jet (e b u w) :
    axes ((wire e b).jet u w) = (alongZ e b u w, - alongV b u w) := by
  change axes (Crossing.standardFrame (w.1 - fderiv ℝ (Crossing.pos e.val b) u (axialCoord w))) = _
  have d := (tangentMap_pos e.val b u (axialCoord w)).speed
  erw [d_self] at d
  erw [tilt_axes, map_sub, d, ContinuousLinearEquiv.apply_symm_apply]
  rfl

lemma perturb_velocity (e b u w) :
    TangentMap PortSpace R (fun q => perturb (axialCoord q) (widthCoord q)) (arc e b u) w
      (alongV b u w + sign b * axialCoord w / 4) := by
  have h := axialCoord_tangentMap (arc e b u) w
  have v := widthCoord_tangentMap (arc e b u) w
  refine ((v.add (((h.sub (h.comp_real (l_smooth _))).scale (sign b)).div 4)).eq ?_).germ ?_
  · rw [axialCoord_arc, alongV]; change Eq (α := ℝ) _ _; ring
  · have c : ContinuousAt (fun q => (axialCoord q, widthCoord q)) (arc e b u) :=
      (h.pair v).smooth.continuous
    unfold ContinuousAt at c
    dsimp only at c
    rw [axialCoord_arc, widthCoord_arc] at c
    exact (c.eventually (perturb_germ (sign_sq b) u)).mono fun _ h => h.symm

variable (M : AnnularWords.Models)
variable {m : ℕ} (i : Fin m)

lemma slotChart_arc_velocity [EvenSize m] (e : Offset) (b) {u} (h : |u| < 2) (w y x s)
    (hs : s = (alternatingSign i - sign b) * axialCoord w / 2 - 2 * alongV b u w)
    (hy : y = axialCoord w - alternatingSign i * s)
    (hx : x = (signIndicator i - pin b) * e.val * (axialCoord w * deriv bump u) - alongZ e b u w) :
    TangentMap PortSpace ThickenedPage (slotChart i e) (arc e b u) w
      (tangent m (slotChart i e (arc e b u)) y x s) := by
  have a := axialCoord_tangentMap (arc e b u) w
  have ds : TangentMap PortSpace R (slotChartS i) (arc e b u) w s :=
    (((a.scale (alternatingSign i)).div 2).sub ((perturb_velocity e b u w).scale 2)).eq (by rw [hs]; change Eq (α := ℝ) _ _; ring)
  have dy : TangentMap PortSpace R (fun q => axialPosition i + slotChartY i q) (arc e b u) w y :=
    ((TangentMap.rc _).add (a.sub (ds.scale _))).eq (by rw [zero_add, hy])
  have dx : TangentMap PortSpace R (slotChartX i e) (arc e b u) w x :=
    (((TangentMap.rc _).add ((a.comp_real (CrossingBounds.bump_smooth _)).scale (signIndicator i * e.val))).sub
      (heightCoord_tangentMap _ _)).eq (by rw [axialCoord_arc,hx,alongZ]; change Eq (α := ℝ) _ _; ring)
  exact tangentMap_torusPoint m dy dx ds (slotChartS_safe i (inBox_arc _ _ h))

lemma slotChartS_arc (e b u) :
    slotChartS i (arc e b u) = (alternatingSign i - sign b) * u / 2 := by
  rw [slotChartS, liftS, axialCoord_arc, widthCoord_arc, perturb_leg (sign_sq b)]
  ring

lemma slotChartX_arc (e b u) :
    slotChartX i e (arc e b u) = transversePosition i + (signIndicator i - pin b) * e.val *
      bump u := by
  rw [slotChartX_eq, axialCoord_arc, heightCoord_arc]; ring

/-! Black (vertical) leg. -/

abbrev negativeCrossing (i : Fin m) : Bool := !oddIndex i

lemma negativeCrossing_wt : weight i (negativeCrossing i) = 0 := wt_through i

lemma negativeCrossing_sign : sign (negativeCrossing i) = -alternatingSign i := by
  unfold sign negativeCrossing alternatingSign; cases oddIndex i <;> simp

lemma negativeCrossing_pin : pin (negativeCrossing i) = signIndicator i := by
  rw [pin, negativeCrossing_sign, signIndicator]; ring

lemma negativeCrossing_S (e u) :
    slotChartS i (arc e (negativeCrossing i) u) = alternatingSign i * u := by
  rw [slotChartS_arc, negativeCrossing_sign]; ring

lemma negativeCrossing_fst (e u) : (slotChart i e (arc e (negativeCrossing i) u)).1 = foot i := by
  have y : slotChartY i (arc e (negativeCrossing i) u) = 0 := by
    rw [slotChartY, negativeCrossing_S, axialCoord_arc]
    linear_combination - u * sq_n i
  rw [slotChart_fst, y, add_zero, slotChartX_arc, negativeCrossing_pin, sub_self, zero_mul,
      zero_mul, add_zero]
  rfl

variable [EvenSize m]

lemma negativeCrossing_support (e) {q} (h : InBox q) :
    (∃ j : Fin m, foot j = (slotChart i e q).1) ↔ q = arc e (negativeCrossing i)
      (axialCoord q) := by
  refine ⟨?_, fun eq => ⟨i, by rw [eq, negativeCrossing_fst]⟩⟩
  rintro ⟨j, hj⟩
  have y := congrArg Prod.fst hj.symm
  rw [slotChart_fst, foot] at y
  obtain ⟨rfl, g⟩ := near_Y i y (by
    rw [add_sub_cancel_left]
    exact (slotChartY_bound i h).trans (by norm_num))
  apply slotChart_inj i e h (inBox_arc _ _ h.u)
  apply Prod.ext (hj.symm.trans (negativeCrossing_fst ..).symm)
  change toBand _ = toBand _
  rw [negativeCrossing_S]; congr 1
  rw [slotChartY] at g
  linear_combination - alternatingSign i * g - slotChartS i q * sq_n i

lemma through_tangent {z : ThickenedPage.X} (h : z.1 = foot i) (y x s) :
    axes (frame (through M m) z (tangent m z y x s)) =
      (-x, -alternatingSign i * y / 2) := by
  rw [through_frame M h.symm, tangent]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

lemma TangentMap.back_apply {n k} {A : OpenManifold n} {B : OpenManifold k}
    {f : A.X → B.X} {x} {v : ModelSpace A} {w : ModelSpace B}
    (h : TangentMap A B f x v w) (t : Frame B) :
    pullFrame A f t x v = t (f x) w :=
  congrArg (t (f x)) h.speed

lemma negativeCrossing_jet (e) {u} (h : |u| < 2) :
    pullFrame PortSpace (B := ThickenedPage) (slotChart i e) (frame (through M m))
      (arc e (negativeCrossing i) u) =
      (wire e (negativeCrossing i)).jet u := by
  refine ContinuousLinearMap.ext fun w => axes.injective ?_
  let v := alongV (negativeCrossing i) u w
  let z := alongZ e (negativeCrossing i) u w
  have speed := slotChart_arc_velocity i e (negativeCrossing i) h w
    (2 * alternatingSign i * v) (-z) (alternatingSign i * axialCoord w - 2 * v)
    (by rw [negativeCrossing_sign]; unfold v; ring)
    (by linear_combination axialCoord w * sq_n i)
    (by rw [negativeCrossing_pin]; unfold z; ring)
  refine Eq.trans ?_ (wire_jet e (negativeCrossing i) u w).symm
  erw [speed.back_apply, through_tangent M i (negativeCrossing_fst ..), neg_neg]
  exact Prod.ext rfl (show -alternatingSign i * (2 * alternatingSign i * v) / 2 = -v by
    linear_combination - v * sq_n i)

section
omit [EvenSize m]

lemma sign_oddIndex : sign (oddIndex i) = alternatingSign i := by
  unfold sign alternatingSign; cases oddIndex i <;> rfl

lemma signIndicator_sub_pin : signIndicator i - pin (oddIndex i) = alternatingSign i := by
  rw [signIndicator, pin, sign_oddIndex]; ring

lemma slotChartS_loopArc (e u) : slotChartS i (arc e (oddIndex i) u) = 0 := by
  rw [slotChartS_arc, sign_oddIndex]; ring

lemma slotChartY_loopArc (e u) : slotChartY i (arc e (oddIndex i) u) = u := by
  rw [slotChartY, slotChartS_loopArc, axialCoord_arc, mul_zero, sub_zero]

end

variable {p : CrossingBounds.Profile} {a : HeightAdjustment}

omit [EvenSize m] in
lemma on_ext {z z' : ThickenedPage.X} (h : MovingLoop.On m p a z)
    (k : MovingLoop.On m p a z') (e : z.1.1 = z'.1.1) : z = z' :=
  thickenedPage_ext e (h.1.trans (by rw [e, k.1])) (h.2.trans (by rw [e, ht, k.2]))

lemma movingLoop_tangent {z : ThickenedPage.X} (h : MovingLoop.On m p a z) (y x s) :
    let v := (scaledTangent m z.1.1).symm y
    axes (MovingLoop.frame m p a z (tangent m z y x s)) =
      (p.position.differential z.1.1 v - p.tilt z.1.1 * (s - a.differential z.1.1 v) - x,
       (s - a.differential z.1.1 v)/2) := by
  rw [MovingLoop.frame_apply h, tangent]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply]
  congr 1 <;> ring

variable {i} {e : Offset}

lemma LocalProfile.mem_loop (h : LocalProfile p a i e) {u} (hu : |u| < 2) :
    MovingLoop.On m p a (slotChart i e (arc e (oddIndex i) u)) := by
  have k : |u| < 10 := by linarith
  constructor
  · rw [slotChart_fst, slotChartY_loopArc, slotChartX_arc, signIndicator_sub_pin]
    exact (h.angle_graph k).symm
  · change ht _ = a _
    rw [ht_slotChart i e (inBox_arc _ _ hu), slotChartS_loopArc, slotChart_fst, slotChartY_loopArc]
    exact (h.low u k).symm

lemma LocalProfile.support (h : LocalProfile p a i e) {q} (k : InBox q) :
    MovingLoop.On m p a (slotChart i e q) ↔ q = arc e (oddIndex i) (axialCoord q) := by
  constructor
  · intro l
    have s : slotChartS i q = 0 := by
      rw [← ht_slotChart i e k]
      exact l.2.trans (h.low _ (slotChartY_bound i k))
    apply slotChart_inj i e k (inBox_arc _ _ k.u)
    apply on_ext l (h.mem_loop k.u)
    rw [slotChart_fst, slotChart_fst, slotChartY_loopArc, slotChartY, s, mul_zero, sub_zero]
  · intro g
    rw [g]; exact h.mem_loop k.u

lemma LocalProfile.jet (h : LocalProfile p a i e) {u} (hu : |u| < 2) :
    pullFrame PortSpace (B := ThickenedPage) (slotChart i e) (MovingLoop.frame m p a)
      (arc e (oddIndex i) u) =
      (wire e (oddIndex i)).jet u := by
  refine ContinuousLinearMap.ext fun w => axes.injective ?_
  let v := alongV (oddIndex i) u w
  let z := alongZ e (oddIndex i) u w
  have speed := slotChart_arc_velocity i e (oddIndex i) hu w
    (axialCoord w + alternatingSign i * (2*v)) (alternatingSign i * e.val * (axialCoord w * deriv bump u) - z) (-2*v)
    (by rw [sign_oddIndex]; unfold v; ring) (by ring) (by rw [signIndicator_sub_pin])
  refine Eq.trans ?_ (wire_jet e (oddIndex i) u w).symm
  erw [speed.back_apply, movingLoop_tangent (h.mem_loop hu)]
  have y : (slotChart i e (arc e (oddIndex i) u)).1.1 = angle m (axialPosition i + u) := by
    rw [slotChart_fst, slotChartY_loopArc]
  have d : |u| < 10 := by linarith
  rw [y, h.differential d, ContinuousLinearEquiv.apply_symm_apply, h.low.differential d, h.tilt d]
  change (_, _) = (z, -v)
  refine Prod.ext ?_ ?_
  · dsimp only
    linear_combination 2 * e.val * v * (deriv bump u) * sq_n i
  · dsimp only; ring

end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

open Skein.TangleCategory Skein.PhasedTangle

structure FrameAlongArcs (e : Offset) (L : Set Bool) (q : PortCoordinates)
    (w : PortCoordinates →L[ℝ] Plane) : Prop where
  support_iff : w ≠ 0 ↔ ∃ b ∈ L, arc e b (axialCoord q) = q
  value {b} : b ∈ L → arc e b (axialCoord q) = q → w = (wire e b).jet (axialCoord q)

def FramesArcs (e : Offset) (L : Set Bool) (w : Frame PortSpace) :=
  ∀ q, InBox q → FrameAlongArcs e L q (w q)

abbrev Wall (t : Bool) (u : ℝ) := Crossing.far (3/4) t u

lemma arc_iff {e b q} :
    arc e b (axialCoord q) = q ↔ Crossing.pos e.val b (axialCoord q) = q.1 :=
  ⟨congrArg Prod.fst, fun h => Prod.ext h rfl⟩

lemma wall_arc {e b q t} (h : Wall t (axialCoord q)) :
    arc e b (axialCoord q) = q ↔ Crossing.footprint t b = q.1 := by
  rw [arc_iff, Crossing.pos_far _ _ _ _ h]

lemma wall_jet (e b) {u t} (h : Wall t u) :
    (wire e b).jet u =
      Crossing.standardFrame.comp (ContinuousLinearMap.fst ℝ Plane ℝ) := by
  have g : Crossing.pos e.val b =ᶠ[𝓝 u] (fun _ => Crossing.footprint t b) :=
    h.nhds.mono (Crossing.pos_far _ _ _)
  have z : (wire e b).slope u = 0 := g.fderiv_eq.trans (fderiv_const_apply ..)
  rw [Crossing.Strand.jet, z, ContinuousLinearMap.zero_comp, sub_zero]
  rfl

open Classical in
def restrictedFrame (L : Set Bool) (t : Bool) : Frame Sheet :=
  fun v => if ∃ b ∈ L, Crossing.footprint t b = v then Crossing.standardFrame else 0

variable {e : Offset} {L : Set Bool} {q : PortCoordinates} {w : PortCoordinates →L[ℝ] Plane}

lemma FrameAlongArcs.frame_eq_zero (h : FrameAlongArcs e L q w) (k : 1/2 ≤ ‖q.1‖) : w = 0 := by
  by_contra ne
  obtain ⟨b, _, g⟩ := h.support_iff.mp ne
  exact k.not_gt (by rw [← g]; exact arc_small ..)

lemma FrameAlongArcs.wall (h : FrameAlongArcs e L q w) {t} (k : Wall t (axialCoord q)) :
    w = pullFrame PortSpace (B := Sheet) Prod.fst (restrictedFrame L t) q := by
  rw [pullFrame_fst, restrictedFrame]
  split
  · rename_i a
    obtain ⟨b, l, g⟩ := a
    exact (h.value l ((wall_arc k).mpr g)).trans (wall_jet _ _ k)
  · rename_i a
    exact not_not.mp (fun ne => by
      obtain ⟨b, l, g⟩ := h.support_iff.mp ne
      exact a ⟨b, l, (wall_arc k).mp g⟩)

lemma wall_of_size {u : ℝ} (h : 1 ≤ |u|) : ∃ t, Wall t u := by
  rcases abs_cases u with p|p
  · exact ⟨true, show 3/4 < u by linarith [p.1]⟩
  · exact ⟨false, show u < -(3/4) by linarith [p.1]⟩

lemma FrameAlongArcs.unique (h : FrameAlongArcs e L q w) {w'} (k : FrameAlongArcs e L q w') :
    w = w' := by
  by_cases p : w ≠ 0
  · obtain ⟨b, l, g⟩ := h.support_iff.mp p
    rw [h.value l g, k.value l g]
  exact (not_not.mp p).trans
    (not_not.mp (mt (k.support_iff.trans h.support_iff.symm).mp p)).symm

lemma framesArcs_shallow {X : Type} {s : Set X}
    {f : X → Offset} {W : X → Frame PortSpace}
    (h : ∀ x ∈ s, FramesArcs (f x) L (W x)) : VanishesNearSide s W where
  side z a := by
    have k : z ∈ K := ⟨mem_closedBall_zero_iff.mpr a.1.le, a.2⟩
    have r : 1/2 < ‖z.1‖ := by rw [a.1]; norm_num
    filter_upwards [(inBox k).near,
      (continuous_fst.norm.continuousAt (x := z)).eventually (lt_mem_nhds r)]
      with q b l x hx using (h x hx q b).frame_eq_zero l.le
  ends z a b := by
    have d : |axialCoord z| = 1 := by
      rcases b with b|b <;> norm_num [axialCoord,b]
    have k : z ∈ K := ⟨mem_closedBall_zero_iff.mpr a.le, abs_le.mp d.le⟩
    obtain ⟨t, l⟩ := wall_of_size d.ge
    refine ⟨restrictedFrame L t, ?_⟩
    filter_upwards [(inBox k).near, (continuous_snd.continuousAt (x := z)).eventually l.nhds]
      with q r g x hx using (h x hx q r).wall g

variable {m : ℕ}

def mask (i : Fin m) (c : ℝ) : Set Bool := {b | weight i b = c}

lemma arc_raw {e b} {z : Box.X} :
    arc e b z.2.val = interiorCoords z ↔ Crossing.pos e.val b z.2.val = z.1.val :=
  ⟨congrArg Prod.fst, fun g => Prod.ext g rfl⟩

lemma stop_frameAlongArcs (i : Fin m) (e : Offset) (c) (z : Box.X) :
    FrameAlongArcs e (mask i c) (interiorCoords z) ((stop i e).profile c z) := by
  unfold stop
  constructor <;> rewrite [show axialCoord (interiorCoords z) = z.2.val from rfl]
  · exact (Crossing.coloredCrossing_support (m := Crossing.standardFraming) (e := e)
        (.inl (wt_ne i)) c z).trans
      (exists_congr fun b => and_congr_right fun _ =>
        (arc_raw (z := z) (e := e) (b := b)).symm)
  · intro b hb g
    change weight i b = c at hb
    subst c
    exact Crossing.coloredCrossing_eval (m := Crossing.standardFraming) (.inl (wt_ne i)) b z
      (arc_raw.mp g)

lemma core_val (W : Frame PortSpace) (z : Box.X) :
    core W z = W (interiorCoords z) :=
  ContinuousLinearMap.ext fun w => (tangentMap_raw z w).back_apply W

lemma FramesArcs.core_eq {W : Frame PortSpace} {i : Fin m} {c} (h : FramesArcs e (mask i c) W) :
    core W = (stop i e).profile c :=
  funext fun z => (core_val W z).trans
    ((h _ (inBox (interiorCoords_mem z))).unique (stop_frameAlongArcs i e c z))

lemma framesArcs_dresses {X : Type} {s : Set X} {i : Fin m} {c}
    {f : X → Offset} {W : X → Frame PortSpace}
    (ns : s.Nonempty) (h : ∀ x ∈ s, FramesArcs (f x) (mask i c) (W x)) :
    AgreesAtBoundary s W ((CrossingBounds.site i).fiber c) :=
  let ⟨x, hx⟩ := ns
  (framesArcs_shallow h).agreesAtBoundary_sample hx ((stop i (f x)).fiber c)
    (.of_forall fun z => congrFun (h x hx).core_eq z)

lemma mask_of (i : Fin m) (b) : mask i (weight i b) = {b} := by
  have l : Injective (weight i) := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (wt_ne i h).elim
    · exact (wt_ne i h.symm).elim
    · rfl
  exact Set.ext fun _ => l.eq_iff

lemma frameAlongArcs_single (b) (h : w ≠ 0 ↔ q = arc e b (axialCoord q))
    (k : q = arc e b (axialCoord q) → w = (wire e b).jet (axialCoord q)) :
    FrameAlongArcs e {b} q w where
  support_iff := h.trans (by simp only [mem_singleton_iff, exists_eq_left]; exact eq_comm)
  value := by rintro _ rfl g; exact k g.symm

variable (M : AnnularWords.Models)
variable [EvenSize m] {i : Fin m} {p : CrossingBounds.Profile} {a : HeightAdjustment}

abbrev readSlotChart (i : Fin m) (e : Offset) (W : Frame ThickenedPage) :=
  pullFrame PortSpace (B := ThickenedPage) (slotChart i e) W

lemma throughFramesArcs :
    FramesArcs e (mask i 0) (readSlotChart i e (frame (through M m))) := by
  rw [← negativeCrossing_wt i, mask_of]
  intro q h
  refine frameAlongArcs_single _ ?_ ?_
  · exact ((here_slotChart i e h).supp_iff.trans (through_support M m (slotChart i e q))).trans
      (negativeCrossing_support i e h)
  · intro g
    exact (congrArg _ g).trans (negativeCrossing_jet M i e h.u)

lemma LocalProfile.frame_on_loopArc (h : LocalProfile p a i e) :
    FramesArcs e (mask i 1) (readSlotChart i e (MovingLoop.frame m p a)) := by
  rw [← weight_loop i, mask_of]
  intro q k
  refine frameAlongArcs_single _ ?_ ?_
  · exact ((here_slotChart i e k).supp_iff.trans MovingLoop.support).trans (h.support k)
  · intro g
    exact (congrArg _ g).trans (h.jet k.u)

lemma LocalProfile.framesArcs (h : LocalProfile p a i e) (c) :
    FramesArcs e (mask i c) (readSlotChart i e ((raisedLink M m p a).profile c)) := by
  rcases eq_or_ne c 0 with rfl|c0
  · rw [raisedLink_weight_zero]; exact throughFramesArcs M
  rcases eq_or_ne c 1 with rfl|c1
  · rw [raisedLink_weight_one]; exact h.frame_on_loopArc
  have k : mask i c = ∅ := Set.eq_empty_of_forall_notMem fun b => by
    intro g
    change weight i b = c at g
    unfold weight at g
    split at g
    · exact c1 g.symm
    · exact c0 g.symm
  rw [raisedLink_otherWeight _ _ _ _ c0 c1, k]
  exact fun _ _ => ⟨iff_of_false (fun ne => ne rfl) (fun ⟨_, l, _⟩ => l),
    fun l => l.elim⟩

end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

open Skein.PhasedTangle Skein.TangleCategory

variable (M : AnnularWords.Models)
variable {m : ℕ}

/-- Rolling state at the specified slot index set. -/
structure State {I : Type} (i : I → Fin m) where
  inj : Injective i
  profile : CrossingBounds.Profile
  height : HeightAdjustment
  resolutions : I → Offset
  matchSlot : ∀ j, LocalProfile profile height (i j) (resolutions j)
  catchSlot : ∀ k : Fin m, HitsFoot profile k → k ∈ range i

variable [EvenSize m]

lemma LocalProfile.read_slot {p : CrossingBounds.Profile} {a : HeightAdjustment} {i : Fin m}
    {e : Offset}
    (h : LocalProfile p a i e) (c) :
    pullFrame Box (torusSlot M i e).f ((raisedLink M m p a).profile c) = (stop i e).profile c :=
  funext fun z =>
    ((interiorCoords_localDiffeoAt z).smoothAt.pullFrame_comp
      (here_slotChart i e (inBox (interiorCoords_mem z))).smoothAt
      ((raisedLink M m p a).profile c)).symm.trans
      (congrFun (h.framesArcs M c).core_eq z)

lemma LocalProfile.mem_slot {p : CrossingBounds.Profile} {a : HeightAdjustment} {i : Fin m}
    {e : Offset}
    (h : LocalProfile p a i e) {z : ThickenedPage.X} (hz : MovingLoop.On m p a z)
    (y : z.1.1 = angle m (axialPosition i)) :
    z ∈ range (torusSlot M i e).f := by
  let q := arc e (oddIndex i) 0
  have g : MovingLoop.On m p a (slotChart i e q) := h.mem_loop (by norm_num)
  obtain ⟨x, k⟩ : InChartImage q := inChartImage_arc _ _ (by norm_num)
  refine ⟨x, (congrArg (slotChart i e) k).trans (on_ext g hz ?_)⟩
  unfold q
  rw [y, slotChart_fst, slotChartY_loopArc, add_zero]

lemma slotChart_apart {i j : Fin m} (ne : i ≠ j) (e f) :
    Disjoint (range (torusSlot M i e).f) (range (torusSlot M j f).f) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, eq⟩
  exact ne (slotChart_separate i (inBox (interiorCoords_mem x)) (inBox (interiorCoords_mem y))
      eq.symm)

namespace State

variable {I : Type} {i : I → Fin m} (S : State i)

def slotFamily :
    WeightedTangle.Sample (fun j => CrossingBounds.site (i j)) (ambientBoundary M m) where
  e j := torusSlot M (i j) (S.resolutions j)
  disjoint_ranges := fun _ _ n => slotChart_apart M (S.inj.ne n) _ _
  nondegenerateInputs _ := .inl DiskCylinders.nonempty
  x j := stop (i j) (S.resolutions j)
  z := raisedLink M m S.profile S.height
  read j := (S.matchSlot j).read_slot M

lemma disjointWeights [Finite I] : DisjointWeights (S.slotFamily M).coloredOp.profile := by
  intro c d z hc hd
  change (Exterior (S.slotFamily M).e).indicator ((raisedLink M m S.profile S.height).profile c) z ≠
    0 at hc
  change (Exterior (S.slotFamily M).e).indicator ((raisedLink M m S.profile S.height).profile d) z ≠
    0 at hd
  have k : z ∈ Exterior (S.slotFamily M).e :=
    by_contradiction fun n => hc (indicator_of_notMem n _)
  rw [indicator_of_mem k] at hc hd
  by_contra cd
  obtain ⟨g, j, hj⟩ := raisedLink_intersection hc hd cd
  have t : HitsFoot S.profile j := by rw [HitsFoot,hj]; exact g.1.symm
  obtain ⟨l, rfl⟩ := S.catchSlot j t
  exact k (mem_iUnion.mpr ⟨l, (S.matchSlot l).mem_slot M g (congrArg Prod.fst hj.symm)⟩)

/-! Smooth state paths. -/
section

variable {k : ℕ} {A : OpenManifold k} {s : Set A.X}

structure SmoothFamily (A : OpenManifold k) (s : Set A.X) (r : A.X → State i) : Prop where
  position : SmoothGraphWide A s (fun x => (r x).profile.position)
  tilt : SmoothGraphWide A s (fun x => (r x).profile.tilt)
  height : SmoothGraphWide A s (fun x => (r x).height.toSmoothGraph)
  resolutions (j : I) (x) : x ∈ s → SmoothGermWithin A R (fun y => ((r y).resolutions j).val) s x

variable {r : A.X → State i}

private lemma retint_smoothFamily {N : Manifold.Collars.CollaredPiece 2}
    {t b : WeightedTangle.Boundary N} {x : A.X → DecoratedTangle t}
    (h : DecoratedTangleFamilyOn A s x) (g : BoundaryFrame t = BoundaryFrame b) :
    DecoratedTangleFamilyOn A s (fun y => changeBoundary (x y) g) := by
  apply DecoratedTangleFamilyOn.of_unphased
  change ProperFamily A N s (fun _ => BoundaryFrame b) (fun y => frame (x y))
  rw [← g]
  exact h.undecorated

lemma SmoothFamily.act (h : SmoothFamily A s r) (c) :
    DecoratedTangleFamilyOn A s (fun x => ((r x).slotFamily M).z.fiber c) := by
  change DecoratedTangleFamilyOn A s (fun x => twoWeightLabel (through M m)
      (MovingLoop.loopAtHeight M m (r x).profile (r x).height) c)
  unfold twoWeightLabel
  split_ifs
  · apply retint_smoothFamily
    apply DecoratedTangleFamilyOn.of_unphased
    exact MovingLoop.proper M m (p := fun x => (r x).profile) (a := fun x => (r x).height)
      h.position h.tilt h.height
  · exact DecoratedTangleFamilyOn.const _

lemma SmoothFamily.guard [T2Space A.X] [Finite I] (h : SmoothFamily A s r)
    (cs : IsCompact s) (ns : s.Nonempty) :
    ExtendibleAtPorts A s (fun j => CrossingBounds.site (i j)) (ambientBoundary M m)
      (fun x => ((r x).slotFamily M).e) (fun x => ((r x).slotFamily M).z.profile) := by
  let f : I → CylinderMap A.X M.torus.cylinder := fun j x => slotChart (i j) ((r x).resolutions j)
  have mm : DisjointCylinders A s f := by
    refine ⟨fun j => mounted_slotChart M (i j) (e := fun x => (r x).resolutions j)
        (h.resolutions j),
      fun x _ j l ne => disjoint_left.mpr ?_⟩
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, g⟩
    exact ((r x).inj.ne ne) (slotChart_separate (i j) (inBox hp) (inBox hq) g.symm)
  refine mm.extendibleAtPorts (fun _ _ _ => rfl) cs ?_ ?_
    (fun c => AgreesAtInfinity.of_smoothFamily (h.act M c)) ?_
  · intro j c
    exact framesArcs_dresses (f := fun x => (r x).resolutions j) ns
      (fun x _ => ((r x).matchSlot j).framesArcs M c)
  · apply ((finite_singleton (1 : ℝ)).insert 0).subset
    rintro c ⟨x, _, ne⟩
    by_contra l
    exact ne (raisedLink_otherWeight M m (r x).profile (r x).height
      (fun e => l (.inl e)) (fun e => l (.inr e)))
  · intro c x hx z _
    exact (h.act M c).undecorated.inner (x, z) hx

end

variable [Finite I]

lemma SmoothFamily.smooth_slots {P : Topology.Prism} {r : P.E → State i}
    (h : SmoothFamily (vec P.E) P.s r) :
    ColoredOpPlot (fun x : P => ((r x.val).slotFamily M).coloredOp) := by
  obtain ⟨F, u, _, g⟩ := (h.guard M P.cell.compact ⟨_, P.point.prop⟩).open_fan
  have e : (fun x => (F x).toColoredOp) = fun x => ((r x.val).slotFamily M).coloredOp :=
    funext fun x => ColoredOp.ext
      (fun j => congrArg Manifold.Collars.OrientedEmbedding.f (congrFun (g x).1 j)) (funext (g x).2.1)
  exact e ▸ u

private lemma smoothGraph_const {k : ℕ} {A : OpenManifold k} {s : Set A.X} (l : SmoothGraph) :
    SmoothGraphWide A s (fun _ => l) :=
  fun _ _ => (smoothAt_comp smoothAt_snd (l.smooth _)).smoothGermWithin

omit [Finite I] [EvenSize m] in
lemma constant {k : ℕ} {A : OpenManifold k} {s : Set A.X} :
    SmoothFamily A s (fun _ => S) :=
  ⟨smoothGraph_const _, smoothGraph_const _, smoothGraph_const _,
      fun _ _ _ => (smooth_num _).smoothGermWithin⟩

def op : RegularOp (fun j => CrossingBounds.site (i j)) (ambientBoundary M m) where
  toColoredOp := (S.slotFamily M).coloredOp
  clear := (S.constant.smooth_slots (P := Topology.Prism.unit) M).pt Topology.Prism.unit.point
  disjointWeights := S.disjointWeights M

lemma op_slot (j) : (S.op M).placements j = torusSlot M (i j) (S.resolutions j) := rfl

lemma op_hit :
    (S.op M).regularOp (fun j => stop (i j) (S.resolutions j)) =
      raisedLink M m S.profile S.height :=
  (S.slotFamily M).hit

omit [EvenSize m] [Finite I] in
lemma ext {S T : State i} (p : S.profile = T.profile) (a : S.height = T.height)
    (e : S.resolutions = T.resolutions) :
    S = T := by cases S; cases T; congr

private abbrev sq := Topology.Prism.interval

private lemma blendSmoothFamily (f g : SmoothGraph) (v : sq.E → SmoothGraph)
    (eq : ∀ t : sq, v t.val = f.blend g t.val) :
    SmoothGraphWide (vec sq.E) sq.s v := by
  intro z _
  have k : SmoothAt ((vec sq.E).prod smoothCircle) R Prod.fst z :=
    smoothAt_fst.post id contDiff_id R.atlas.dim
  have a := smoothAt_comp (smoothAt_snd (A := vec sq.E) (B := smoothCircle) (z := z)) (f.smooth _)
  have b := smoothAt_comp (smoothAt_snd (A := vec sq.E) (B := smoothCircle) (z := z)) (g.smooth _)
  refine ((((smooth_num 1).sub k).mul a).add (k.mul b)).smoothGermWithin.congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact congrArg (fun l : SmoothGraph => l y.2) (eq ⟨y.1, hy⟩).symm

lemma op_smoothFamily (r : Topology.Prism.interval → State i)
    (p : ∃ f g, ∀ t, (r t).profile = Profile.segment f g t)
    (a : ∃ f g, ∀ t, (r t).height.toSmoothGraph = SmoothGraph.blend f g t.val)
    (e : ∀ j, ∃ b c, ∀ t, (r t).resolutions j = interpolate b c t) :
    RegularOpPlot (fun t => (r t).op M) := by
  obtain ⟨f, g, p⟩ := p
  obtain ⟨u, v, a⟩ := a
  obtain ⟨ρ, h⟩ := exists_retract (s := sq.s) ⟨_, sq.point.prop⟩
  let r' := r ∘ ρ
  have eq (t : sq) : r' t.val = r t := congrArg r (h t)
  have k : SmoothFamily (vec sq.E) sq.s r' := by
    refine ⟨blendSmoothFamily f.position g.position _ (fun t => by rw [eq, p]; rfl),
      blendSmoothFamily f.tilt g.tilt _ (fun t => by rw [eq, p]; rfl),
      blendSmoothFamily u v _ (fun t => by rw [eq,a]),?_⟩
    intro j x _
    obtain ⟨b, c, l⟩ := e j
    have m : SmoothAt (vec sq.E) R id x := smoothAt_id.post id contDiff_id R.atlas.dim
    refine ((((smooth_num 1).sub m).mul (smooth_num b.val)).add
      (m.mul (smooth_num c.val))).smoothGermWithin.congr ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact congrArg Subtype.val
      (((congrArg (fun z : State i => z.resolutions j) (eq ⟨y, hy⟩)).trans (l _)).symm)
  rw [← show (fun t : sq => r' t.val) = r from funext eq]
  exact k.smooth_slots M

end State
end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

open Skein.TangleCategory Skein.PhasedTangle

lemma blend_zero (t : ℝ) : ((0 : SmoothGraph).blend 0 t) = 0 := by
  apply SmoothGraph.ext
  intro
  change _ * 0 + _ * 0 = (0 : ℝ)
  simp

lemma interpolate_self (e : Offset) (t) : interpolate e e t = e :=
  Subtype.ext (by dsimp [interpolate]; ring)

variable (M : AnnularWords.Models) {m : ℕ} [EvenSize m] (i : Fin m)

abbrev single := fun _ : Unit => i

def unary (p : CrossingBounds.Profile) (e : Offset) (h : LocalProfile p 0 i e)
    (b : ∀ k : Fin m, HitsFoot p k → k = i) : State (single i) where
  inj := injective_of_subsingleton _
  profile := p
  height := 0
  resolutions _ := e
  matchSlot _ := h
  catchSlot k g := ⟨(), (b k g).symm⟩

def oneState (e : Offset) : State (single i) :=
  unary i (singleSlotProfile i e) e (singleSlotProfile_localProfile ..)
    (fun _ => singleSlotProfile_hitsFoot)

lemma one_smoothFamily (e f : Offset) :
    RegularOpPlot (fun t => (oneState i (interpolate e f t)).op M) :=
  State.op_smoothFamily M (fun t => oneState i (interpolate e f t))
    ⟨_, _, fun t => (singleSlotProfile_interpolate i e f t).symm⟩ ⟨_, _,
        fun t => (blend_zero t.val).symm⟩
    (fun _ => ⟨_, _, fun _ => rfl⟩)

def standardStation : Station M i where
  start := start i
  finish := finish i
  op t := (oneState i (resolutionPath i t)).op M
  smoothFamily := one_smoothFamily M i _ _
  clear t := by
    rw [start, finish, singleSlotProfile_interpolate]
    exact (oneState ..).op_hit M

lemma standardStation_slot (t) :
    ((standardStation M i).op t).placements () = torusSlot M i (resolutionPath i t) := rfl

lemma leg_inj : Injective (leg i) := by
  rintro (_|_) (_|_) h
  · rfl
  · exact (successorIndex_ne i h.symm).elim
  · exact (successorIndex_ne i h).elim
  · rfl

def twoState (pair : Bool → Offset) (a : HeightAdjustment) (h : ∀ b, FlatNearFoot a (leg i b)) :
    State (leg i) where
  inj := leg_inj i
  profile := twoSlotProfile i (pair false) (pair true)
  height := a
  resolutions := pair
  matchSlot b := twoSlotProfile_localProfile i pair a b (h b)
  catchSlot _ g := by
    rcases twoSlotProfile_hitsFoot g with rfl|rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

def tie (b : Bool) : Offset := cond b (incomingResolution (successor i)) (outgoingResolution i)

def tied : State (leg i) := twoState i (tie i) 0 (fun _ => flat_zero _)

lemma tied_hit :
    (((tied i).op M).filled (adjoiningLabels i)).toColoredTangle = linkWithLoop M m (center i) := by
  have g : (fun b => (adjoiningLabels i b).toColoredTangle) =
      fun b => stop (leg i b) ((tied i).resolutions b) :=
    funext fun b => by cases b <;> rfl
  change ((tied i).op M).regularOp _ = _
  rw [g]
  exact (tied i).op_hit M

def leftState (t : Topology.Prism.interval) : State (single i) :=
  unary i _ _ (step_left_localProfile i t)
    (fun k h => (step_left_regular i t k h).elim)

def rightState (t : Topology.Prism.interval) : State (single (successor i)) :=
  unary _ _ _ (step_right_localProfile i t)
    (fun k h => (step_right_regular i t k h).elim)

def standardTransition : Transition (standardStation M i) (standardStation M (successor i)) where
  center := center i
  centerOp := (tied i).op M
  leftOp t := (leftState i t).op M
  rightOp t := (rightState i t).op M
  left_smoothFamily := State.op_smoothFamily M (leftState i)
    ⟨_, _, fun _ => rfl⟩ ⟨_, _, fun t => (blend_zero t.val).symm⟩
    (fun _ => ⟨_, _, fun t => (interpolate_self (outgoingResolution i) t).symm⟩)
  right_smoothFamily := State.op_smoothFamily M (rightState i)
    ⟨_, _, fun _ => rfl⟩ ⟨_, _, fun t => (blend_zero t.val).symm⟩
    (fun _ => ⟨_, _, fun t => (interpolate_self (incomingResolution (successor i)) t).symm⟩)
  clear := tied_hit M i
  clear_left t := (leftState i t).op_hit M
  clear_right t := (rightState i t).op_hit M
  left_start := by rw [standardStation_slot,resolutionPath,interpolate_one]; rfl
  left_center := rfl
  right_center := rfl
  right_finish := by rw [standardStation_slot,resolutionPath,interpolate_zero]; rfl

variable (m)

def crossingCircuit : CrossingCircuit M m where
  station := standardStation M
  transition := standardTransition M
  anchor := singleSlotProfile_anchor m

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
