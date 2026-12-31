module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.MatchSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match.Shore
import OAI.MathematicalPhysics.NewtonianGravity.Two.OrbitProps
import OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match

open Geographic
open scoped FastNormed

variable {d : ℕ}

lemma turn_X (d) (t : ℝ) : turn (front d) t (axis d 0) = axis d 0 :=
  turn_apply_of_spin_eq_zero (spin_front_axis_zero d) _

lemma turn_Y (t : ℝ) :
    turn (front 3) t (axis 3 1) = Real.cos t • axis 3 1 + Real.sin t • axis 3 2 := by
  rw [turn_apply_of_spin_sq] <;> simp [front, spin_wedge]

lemma turn_Z (t : ℝ) :
    turn (front 3) t (axis 3 2) = Real.cos t • axis 3 2 - Real.sin t • axis 3 1 := by
  rw [turn_apply_of_spin_sq] <;> simp [front, spin_wedge, sub_eq_add_neg]

lemma turn_front_rot (hd : d = 2 ∨ d = 3) (t) : IsRot (turn (front d) t) := by
  rcases hd with rfl | rfl
  · simpa [front_two] using @IsRot.one 2
  · exact isRot_turn (.inr rfl) (by simp [front_three]) t

open Center in
/-- Twist in shape coordinates means physical rotation (in
geographic axes) about the first axis. -/
lemma stereo_swivel (hd : d = 2 ∨ d = 3) (t) (c : Center d) :
    stereo (swivel d t c) = mapRay (turn (front d) t) (stereo c) := by
  rcases hd with rfl | rfl
  · simp [swivel, front_two, mapRay_one]
  · apply stereo_map (turn_front_rot (.inr rfl) t).isOrth.inner_map_map (turn_X ..)
    all_goals
      rw [tailIncl_three, tailIncl_three]
      simp -index only [qq_3_0, qq_3_1, pp_3_0, pp_3_1]
      simp [swivel, pair1_three, pair2_three, pack, turn_Y, turn_Z]
      vector

open Triple
open scoped RealInnerProductSpace

/-- The end readings have this physical meaning on a trajectory
(from any chosen starting point). The normalized momentum
coordinates use the action `endAction`; even for parabolic ends we
use normalized coordinates here. We require nondegeneracy.
See `Scene.view` for more geometry. -/
structure Scene (s : Split) (p : Param) (x : RPt d) (dir : Side)
    (o : OrbitLabel d) (θ : ℝ) : Prop where
  param : p.Valid
  escape : Escape s p.mass (-1 / 2) x dir o.1 (o.rays s p θ)
  area : |Center.area d o.2| < o.ratio s p
  nonrect : 0 < ‖(stereo o.2).2‖

namespace Scene

variable {s : Split} {p : Param} {x : RPt d} {dir : Side} {o : OrbitLabel d} {θ : ℝ}

/-- Geometry of such a reading. In particular the longitude θ
is well-defined (mod 2π); the latitude is determined by normalized
spin and area; the axial angular momentum of the binary equals
action times area. -/
structure View (s : Split) (p : Param) (o : OrbitLabel d) (θ : ℝ)
    (r : Rays d) : Prop where
  lon : LongitudeOK θ r.1.1
  lat : latitude r.1.1 = Real.arcsin (Center.area d o.2 / o.ratio s p)
  normal :
    let L := endAction s p.mass o.1
    let R := frame d θ (latitude r.1.1)
    R (axis d 0) = r.1.1 ∧
      r.2 = scaleRay d L (mapRay R (stereo o.2)) ∧
      ⟪wedge r.2.1 r.2.2, wedgeMap R (front d)⟫ = L * Center.area d o.2 ∧
      0 < ‖r.2.2‖ ∧ ‖r.2.2‖ < L

theorem view (hd : d = 2 ∨ d = 3) (h : Scene s p x dir o θ) :
    View s p o θ (o.rays s p θ) := by
  let a := reducedAtt d θ (o.ratio s p) (Center.area d o.2)
  have ok : ReducedOK (o.ratio s p) o.2 := fun _ =>
    h.area.trans_le (le_abs_self _)
  have eq := o.rays_eq_scale hd s h.param.2 θ
  let R := attFrame a
  let L := endAction s p.mass o.1
  have ray : (o.rays s p θ).1.1 = R (axis d 0) := by
    rw [eq, scaleRays_apply, scaleRay_apply, reduced, full_fst]
  have bin : (o.rays s p θ).2 = scaleRay d L (mapRay R (stereo o.2)) := by
    rw [eq, scaleRays_apply, reduced, full_snd]
  have lat : latitude (o.rays s p θ).1.1 = (Center.pair2 d a).1 := by
    rw [ray]
    exact latitude_attFrame hd (fullOK_reducedAtt hd ok θ)
  refine ⟨?_, lat.trans ?_, ?_⟩
  · rw [eq]; exact longitudeOK_reduced hd ok θ
  · rcases hd with rfl | rfl
    · rw [Center.pair2_two, Center.area_two, zero_div, Real.arcsin_zero]
      rfl
    · rfl
  have f : frame d θ (latitude (o.rays s p θ).1.1) = attFrame a := by
    rw [lat, attFrame, pair1_reducedAtt hd]
  have small := h.escape.lt_binaryAction
  rw [← endAction_eq] at small
  rw [f]
  refine ⟨ray.symm, bin, ?_, ?_, small⟩
  · rw [bin, scaleRay_apply, mapRay_apply]
    change ⟪wedge (R (stereo o.2).1) (L • R (stereo o.2).2), _⟫ = _
    rw [map_smul, ← wedgeMap_wedge, real_inner_smul_left,
      (isRot_attFrame hd a).isOrth.isOrth_wedgeMap.inner_map_map, axial_stereo hd]
  · rw [bin, scaleRay_apply, mapRay_apply]
    change 0 < ‖L • R (stereo o.2).2‖
    rw [norm_smul, (isRot_attFrame hd a).isOrth.norm_map]
    exact mul_pos (norm_pos_iff.mpr (endAction_pos s h.param.2 o.1).ne') h.nonrect

theorem of_hop (hd : d = 2 ∨ d = 3) {y δ} (hp : Hop p.mass (-1 / 2) y x δ)
    (h : Scene s p x dir o θ) : Scene s p y dir o (δ.2 + θ) := by
  refine ⟨h.param, ?_, h.area, h.nonrect⟩
  rw [OrbitLabel.rays, reduced_shift hd]
  exact escape_of_hop hd hp h.escape

theorem chart {C : HyperChart d} {z} (hz : z ∈ C.source) :
    Scene C.cut.split z.1 (C.cut.station z) C.side (C.label z).1 (C.yaw z) :=
  ⟨(C.at_cut hz).param, C.escape hz, (C.fit hz).area, (C.fit hz).nonrect⟩

private lemma scale_equator (hd : d = 2 ∨ d = 3) (c : Center d) (L) :
    Center.scaleP d L (Center.equator d c) = Center.equator d (Center.scaleP d L c) := by
  rcases hd with rfl | rfl
  · rfl
  · exact Prod.ext rfl (Prod.ext rfl (mul_neg ..))

/-- Carry along by equatorial reflection. -/
theorem reflected (hd : d = 2 ∨ d = 3) (h : Scene s p x dir o θ) :
    Scene s p (mapR (flipAxis d 2) x) dir (o.1, Center.equator d o.2) θ := by
  have i := isOrth_flipAxis d 2
  refine ⟨h.param, ?_, ?_, ?_⟩
  · unfold OrbitLabel.rays OrbitLabel.unscale
    dsimp only
    rw [scale_equator hd, reduced_equator hd]
    exact h.escape.map _ i.norm_map
  · dsimp only
    rw [Center.area_equator, abs_neg]
    exact h.area
  · dsimp only
    rw [stereo_equator hd, mapRay_apply]
    exact (i.norm_map _).symm ▸ h.nonrect

end Scene

variable {s r : Split} {P Q : Plant d} {b c : Bool} {η : ℝ}

/-- Physical root state on a limiting plaque. -/
def actor (P : Plant d) (b : Bool) (X : Rn d) : RPt d :=
  P.cut.station (P.p, plaque P b X)

/-- Carry along the physical state if reflecting. -/
def carryState (i : Bool) (x : RPt d) : RPt d :=
  bif i then mapR (flipAxis d 2) x else x

/-! ## Hyperbolic -/

variable {w v : ℝ} {a a' : Access d} {z : Pair} {rule rule' : ℝ → ℝ}

private theorem access_orbit (pa : PassageAPI d) (ha : a.Valid P) {x}
    (hc : (bif a.recv then a.leave.eval x else x) ∈ a.atom.core) :
    ∃ t l, OnOrbit P.cut a.chart.cut x (a.leave.eval x) t l := by
  have h := (ha.legit.physical _ hc).self_of_nhds
  rw [ha.src, ha.dst] at h
  rcases a with ⟨_ | _, atom, chart, X⟩
  · exact ⟨_, _, h⟩
  · change OnOrbit _ _ _ (atom.map.eval (atom.map⁻¹.eval x)) _ _ at h
    rw [Arr.eval_eval_inv] at h
    exact ⟨_, _, pa.reverse h⟩

theorem Scene.carryState (hd : d = 2 ∨ d = 3) (i : Bool) {p x dir o θ}
    (h : Scene s p x dir o θ) :
    Scene s p (carryState i x) dir (o.1, reflect d i o.2) θ := by
  cases i
  · exact h
  · exact h.reflected hd

theorem HyperEnd.scene (hd : d = 2 ∨ d = 3) (pa : PassageAPI d)
    (h : HyperEnd P s b rule z η a) (i : Bool)
    {x} (hc : (bif a.recv then a.leave.eval x else x) ∈ a.atom.core)
    (hy : a.leave.eval x ∈ a.chart.source) :
    let o := (a.chart.label (a.leave.eval x)).1
    ∃ θ, Scene s x.1 (carryState i (P.cut.station x)) (side b) (o.1, reflect d i o.2) θ := by
  obtain ⟨_, _, q⟩ := access_orbit pa h.valid hc
  have hop := (pa.iff_hop q.start q.finish q.params).mp q
  have chart := Scene.chart hy
  have scene := Scene.of_hop (p := x.1) hd hop chart
  rw [h.split, h.valid.side] at scene
  rw [← h.recv]
  have c := scene.carryState hd i
  exact ⟨_, c⟩

private theorem dist_reflect (hd : d = 2 ∨ d = 3) (i) (c c') :
    dist (reflect d i c) (reflect d i c') = dist c c' := by
  cases i
  · rfl
  rcases hd with rfl | rfl
  · rfl
  · exact congrArg (max _) (dist_neg_neg c.2 c'.2)

theorem HyperEnd.at_root (hd : d = 2 ∨ d = 3) (pa : PassageAPI d)
    (h : HyperEnd P s b rule z η a) (i : Bool) :
    let o := a.orbit P a.X
    let g := reflect d i o.2
    dist g (aim d z) < η ∧ Center.area d g = 0 ∧
      ∃ θ, Scene s P.p (carryState i (actor P b a.X)) (side b) (o.1, g) θ := by
  have sc := h.scene hd pa i (x := root P a.recv (a.center P))
    (interior_subset h.valid.core) h.valid.mem
  refine ⟨?_, (area_reflect_eq_zero i _).mpr h.area, ?_⟩
  · rw [← reflect_aim hd i, dist_reflect hd]
    exact h.close
  · rw [← h.recv] at sc ⊢
    exact sc

/-- In these scenes, after carrying the reflections, the speeds
are as prescribed and the binary shape rays agree up to the twist
(in geographic axes and normalized units). -/
theorem HyperPair.agree (hd : d = 2 ∨ d = 3) {i j t}
    (h : HyperPair P Q s r b c rule rule' w v z η i j a a' t) :
    let o := a.orbit P a.X
    let o' := a'.orbit Q a'.X
    o.1 = w ∧ o'.1 = v ∧
    mapRay (turn (front d) t) (stereo (reflect d i o.2)) = stereo (reflect d j o'.2) := by
  obtain ⟨e, e'⟩ := Prod.mk.inj (Prod.mk.inj h.eqn).1
  refine ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2, ?_⟩
  rw [← stereo_swivel hd, sub_eq_zero.mp e']

/-! ## Parabolic -/

def paraLabel (s : Split) (p : Param) (z : Center d) : OrbitLabel d :=
  (0, Center.scaleP d (endAction s p.mass 0)⁻¹ z)

lemma para_lat {p : Param} (hp : p.Valid) (s : Split) (z : Center d) :
    Center.area d (paraLabel s p z).2 / (paraLabel s p z).ratio s p =
      Center.area d z / p.1 := by
  simp only [OrbitLabel.ratio, paraLabel, Center.area_scaleP, div_eq_inv_mul]
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ (endAction_pos s hp.2 0).ne']

variable {H : Harbor}

theorem Reaches.scene_para (hd : d = 2 ∨ d = 3)
    (para : H.IsPara) {C : EpochCut} {x : Loc d} {z : Center d} {β δ}
    (h : Reaches C b H x (z, 0, β) δ)
    (hz : 0 < ‖(stereo z).2‖) :
    Scene H.split x.1 (C.station x) (side b) (paraLabel H.split x.1 z) δ.2 := by
  have hp := h.src.param
  let L := endAction H.split x.1.mass 0
  have hL : 0 < L := endAction_pos _ hp.2 0
  rw [← add_zero δ.2]
  apply Scene.of_hop hd h.hop
  refine ⟨hp, ?_, ?_, ?_⟩
  · have eq : Center.scaleP d L (Center.scaleP d L⁻¹ z) = z := by
      change (Center.scaleP d L * Center.scaleP d L⁻¹) z = z
      rw [← Center.scaleP_mul, mul_inv_cancel₀ hL.ne', Center.scaleP_one]
      rfl
    rw [OrbitLabel.rays, OrbitLabel.unscale, paraLabel, eq]
    exact para.escape h.dst _
  · rw [OrbitLabel.ratio, paraLabel, Center.area_scaleP, abs_mul, abs_inv,
      abs_of_pos hL, div_eq_inv_mul]
    have area := Harbor.area_pos h.dst hp.1
    exact mul_lt_mul_of_pos_left area (inv_pos.mpr hL)
  · rw [paraLabel, stereo_scaleP, scaleRay_apply, norm_smul, norm_inv]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hL.ne')) hz

private theorem ParaEnd.scene (hd : d = 2 ∨ d = 3) (para : H.IsPara)
    {A X} (h : ParaEnd P b H A X)
    {z} (hz : (A.read P b X).1 = z) (he : (A.read P b X).2.1 = 0)
    (hn : 0 < ‖(stereo z).2‖) :
    ∃ θ, Scene H.split P.p (actor P b X) (side b) (paraLabel H.split P.p z) θ := by
  have hit := h.valid.2.reaches.self_of_nhds
  rw [show A.tip (P.p, plaque P b X) = (z, 0, (A.read P b X).2.2) from
    Prod.ext hz (Prod.ext he rfl)] at hit
  exact ⟨_, hit.scene_para hd para hn⟩

/-- Physical reading on either plaque. The normalized label
is identical for the two. -/
theorem ParaPair.at_root (hd : d = 2 ∨ d = 3) {A B X Y}
    (h : ParaPair P s η H A B X Y) :
    let o := paraLabel s P.p (A.read P false X).1
    ∃ θ φ,
      Scene s P.p (actor P false X) .future o θ ∧
      Scene s P.p (actor P true Y) .past o φ ∧
      |Real.arcsin (Center.area d o.2 / o.ratio s P.p)| < η := by
  obtain rfl := h.split
  obtain ⟨e, e'⟩ := Prod.mk.inj h.eqn
  have nz := h.admissible.1
  obtain ⟨θ, a⟩ := h.send.scene hd h.port rfl (Prod.mk.inj e).1 nz
  obtain ⟨φ, b⟩ := h.recv.scene hd h.port (sub_eq_zero.mp e') (Prod.mk.inj e).2 nz
  refine ⟨_, _, a, b, ?_⟩
  rw [para_lat a.param]
  exact h.admissible.2.2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Match
