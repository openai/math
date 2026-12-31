module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Coupling
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Angular readings in matching

Paper I, §§R, ZB. We construct the operations for `Gauge.Valid`.

* A pole in half axes is parametrized by axial and roll coordinates
  (in space). The construction goes inward, from the given far pole.
* We get the far geographic frame from that pole and the required far ray.
  The near frame is then given by composition: far frame times shortest
  rotation (to the near ray in that frame) times twist. The near pole is
  recovered from this frame and a latitude.
* Under the match equations each reference then has the right latitude,
  and the two physical ellipse rays agree. Longitude for each reference
  comes by reading in its meridian; add π in case of inversion.
* All operations only need to work near specified seeds with collinear
  rays, seed poles and nondegenerate planar ellipses. On collinear data
  with zero far axial coordinate, the shift of rolls is simply the twist.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match.Gauge

open Two.Final.Match Geographic NC Filter
open scoped RealInnerProductSpace Topology Real FastNormed FastBox FastCoord FastMatch
open scoped FastBoxCLM
set_option maxSynthPendingDepth 3

section

variable {d : ℕ} (hd : d = 2 ∨ d = 3)

local notation "X" => axis d 0
local notation "Y" => axis d 1
local notation "Z" => axis d 2
local notation "P" => poleSeed d

lemma three : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 := .inr rfl

/-! ## Poles and geographic frames -/

def proj (d : ℕ) : Biv d →L[ℝ] V d :=
  match d with
  | 3 => ContinuousLinearMap.id ℝ _
  | _ => 0

@[local nc]
lemma proj_nc : NCConst (proj d) := by
  unfold proj
  split <;> nc

def frameAt (p : Biv d) (n : V d) : Axes d :=
  mkFrame n (unitDir (spin p n))

structure Pole (p : Biv d) : Prop where
  norm : ‖p‖ = 1
  plane : d = 2 → p = north d

/-- Geographic frame with pole p: the ray is the first column and the
frame has its geographic orientation (east determined by p). -/
structure Frame (p : Biv d) (A : Axes d) : Prop extends Pole p where
  rot : IsRot A
  geo : frameAt p (A X) = A

variable {p : Biv d} {n : V d} {A U : Axes d} {φ s : ℝ}

lemma Pole.map (hp : Pole p) (hU : IsRot U) : Pole (wedgeMap U p) where
  norm := by rw [hU.isOrth.norm_wedgeMap, hp.norm]
  plane := by rintro rfl; rw [hU.wedgeMap_two, one_apply_eq_self, hp.plane rfl]

section
include hd

lemma nx : ‖X‖ = 1 := norm_axis (by omega)

lemma proj_map (hU : IsRot U) (p) :
    proj d (wedgeMap U p) = U (proj d p) := by
  rcases hd with rfl | rfl
  · simp [proj]
  · rw [hU.wedgeMap_three]
    rfl

lemma proj_north : proj d (north d) = Z := by
  rcases hd with rfl | rfl
  · simp [proj, axis_of_ge]
  · exact north_three

lemma frame_map (hU : IsRot U) (p n) :
    frameAt (wedgeMap U p) (U n) = U * frameAt p n := by
  simp only [frameAt, hU.isOrth.spin_wedgeMap, hU.isOrth.unitDir_map, hU.mkFrame_map hd]

lemma Frame.map (h : Frame p A) (hU : IsRot U) : Frame (wedgeMap U p) (U * A) where
  toPole := h.toPole.map hU
  rot := hU.mul h.rot
  geo := by rw [mul_apply_eq_comp, frame_map hd hU, h.geo]

lemma frame_X (p n) : frameAt p n X = n := mkFrame_axis_zero hd ..

lemma frame (hp : Pole p) (hn : ‖n‖ = 1) (hne : spin p n ≠ 0) :
    Frame p (frameAt p n) where
  toPole := hp
  rot := isRot_mkFrame hd hn fun _ =>
    ⟨norm_unitDir hne, by simp [unitDir, real_inner_smul_right]⟩
  geo := by rw [frame_X hd]

end

/-- Pole in geographic frame at sine of latitude s; dummy s ignored in plane. -/
def polar (d : ℕ) (s : ℝ) : Biv d :=
  if d = 3 then s • front d + √(1-s^2) • north d else north d

/-- Pole corresponding to frame and latitude. -/
def byLat (A : Axes d) (s : ℝ) := wedgeMap A (polar d s)

section
include hd

lemma polar_frame (hs : |s| < 1) : Frame (polar d s) 1 where
  norm := by
    unfold polar
    split
    · subst d
      suffices h : ‖s • front 3 + √(1-s^2) • north 3‖ ^ 2 = 1 by est [h]
      rw [front_three, north_three, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      simp
      est [hs]
    · exact norm_north hd
  plane := by rintro rfl; rfl
  rot := IsRot.one
  geo := by
    rw [one_apply_eq_self, frameAt, polar]
    have ny : unitDir Y = Y := unitDir_eq_self (norm_axis (by omega))
    have pos : 0 < √(1-s^2) := by est [hs]
    split
    · simp [spin_front_axis_zero, unitDir_smul pos, ny, mkFrame_axes hd]
    · rw [spin_north_axis_zero, ny, mkFrame_axes hd]

lemma lat_frame (hA : IsRot A) (hs : |s| < 1) : Frame (byLat A s) A := by
  simpa [byLat] using (polar_frame hd hs).map hd hA

lemma lat_axial (hA : IsRot A) (hs : d = 2 → s = 0) :
    ⟪proj d (byLat A s), A X⟫ = s := by
  rw [byLat, proj_map hd hA, hA.isOrth.inner_map_map]
  rcases hd with rfl | rfl
  · simp [proj, hs rfl]
  · simp [proj, polar, front_three, north_three, inner_add_left, real_inner_smul_left]

end

/-! ## Axial and roll coordinates -/

def twist (d : ℕ) (t : ℝ) := turn (front d) t

lemma twist_X (t : ℝ) : twist d t X = X :=
  turn_apply_of_spin_eq_zero (spin_front_axis_zero d) _

lemma twist_Y (t : ℝ) :
    twist 3 t (axis 3 1) = Real.cos t • axis 3 1 + Real.sin t • axis 3 2 := by
  rw [twist, turn_apply_of_spin_sq] <;> simp [front, spin_wedge]

lemma twist_Z (t : ℝ) :
    twist 3 t (axis 3 2) = Real.cos t • axis 3 2 - Real.sin t • axis 3 1 := by
  rw [twist, turn_apply_of_spin_sq] <;> simp [front, spin_wedge, sub_eq_add_neg]

/-- Frame for the axial ray. Third column in space is
`cos φ • Y + sin φ • Z`. -/
def post (d : ℕ) (φ : ℝ) := twist d (φ - π/2)

def poleAt (d : ℕ) (φ s : ℝ) := byLat (post d φ) s

def roll (p : Biv d) :=
  if d = 3 then Real.arctan (⟪Z, proj d p⟫ / ⟪Y, proj d p⟫) else 0

def pose (x : Axes d × ℝ × ℝ) :=
  if d = 2 then north d else wedgeMap (vadj x.1) (poleAt d x.2.1 x.2.2)

lemma post_X (φ) : post d φ X = X := twist_X _

section
include hd

lemma twist_rot (t) : IsRot (twist d t) := by
  rcases hd with rfl|rfl
  · simpa [twist, front_two] using @IsRot.one 2
  · exact isRot_turn three (by simp [front_three]) t

lemma post_mul (φ t) : post d φ * twist d t = post d (φ + t) := by
  rcases hd with rfl|rfl
  · simp [post, twist, front_two]
  · simp only [post, twist, ← turn_add three (by simp [front_three] : ‖front 3‖ = 1)]
    rw [sub_add_eq_add_sub]

lemma post_rot (φ) : IsRot (post d φ) := twist_rot hd _

lemma post_frame (hs : |s| < 1) : Frame (poleAt d φ s) (post d φ) :=
  lat_frame hd (post_rot hd _) hs

lemma post_axial (φ) (hs : d = 2 → s = 0) : ⟪proj d (poleAt d φ s), X⟫ = s := by
  simpa only [poleAt, post_X] using lat_axial hd (post_rot hd φ) hs

lemma pose_eq (hU : IsRot U) (φ s) :
    pose (U, φ, s) = wedgeMap (vadj U) (poleAt d φ s) := by
  unfold pose
  split
  · subst d
    rw [hU.vadj.wedgeMap_two, poleAt, byLat, (post_rot hd _).wedgeMap_two]
    rfl
  · rfl

lemma pose_one (φ s) : pose ((1 : Axes d), φ, s) = poleAt d φ s := by
  simp [pose_eq hd IsRot.one]

end

lemma poleAt_three (φ s) : poleAt 3 φ s =
    s • axis 3 0 + (√(1-s^2) * Real.cos φ) • axis 3 1 + (√(1-s^2) * Real.sin φ) • axis 3 2 := by
  rw [poleAt, byLat, (post_rot three _).wedgeMap_three]
  simp [polar, front_three, north_three, post, twist_X]
  rw [twist_Z, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  vector

include hd in
lemma poleAt_seed : poleAt d 0 0 = P := by
  rcases hd with rfl|rfl
  · simp [poleAt, byLat, polar, (post_rot (.inl rfl) _).wedgeMap_two, poleSeed]
  · simp [poleAt_three, poleSeed, east_three]

lemma roll_poleAt (hs : |s| < 1) (hφ : |φ| < π/2) : roll (poleAt 3 φ s) = φ := by
  have h : 0 < √(1-s^2) := by est [hs]
  simp [roll, proj, poleAt_three, inner_add_right, real_inner_smul_right]
  rw [mul_div_mul_left _ _ h.ne', ← Real.tan_eq_sin_div_cos]
  have hφ' := abs_lt.mp hφ
  exact Real.arctan_tan hφ'.1 hφ'.2

lemma undo_components {x y z : ℝ} (hy : 0 < y) (h : x^2 + y^2 + z^2 = 1) :
    √(1-x^2) * Real.cos (Real.arctan (z/y)) = y ∧
    √(1-x^2) * Real.sin (Real.arctan (z/y)) = z := by
  rw [Real.cos_arctan, Real.sin_arctan,
    show 1-x^2 = y^2 * (1 + (z/y)^2) by est [hy, h],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy.le]
  constructor <;> est [hy]

include hd in
lemma poleAt_roll (hp : Pole p) (hy : d = 3 → 0 < ⟪Y, proj d p⟫) :
    poleAt d (roll p) ⟪proj d p, X⟫ = p := by
  rcases hd with rfl|rfl
  · rw [poleAt, byLat, (post_rot (.inl rfl) _).wedgeMap_two]
    exact (hp.plane rfl).symm
  · have g := sq_xyz three p
    rw [hp.norm, one_pow] at g
    obtain ⟨a, b⟩ := undo_components (hy rfl) g
    rw [poleAt_three, real_inner_comm]
    erw [a, b]
    exact sum_xyz three p

lemma proj_seed : d = 3 → proj d P = Y := by rintro rfl; exact east_three

lemma upright : ∀ᶠ p in 𝓝 P, d = 3 → 0 < ⟪Y, proj d p⟫ := by
  by_cases h : d = 3
  · have v : Tendsto (fun p => ⟪Y, proj d p⟫) (𝓝 P) (𝓝 ⟪Y, proj d P⟫) :=
      tendsto_const_nhds.inner ((proj d).continuous.tendsto _)
    exact (v.eventually (lt_mem_nhds (by rw [proj_seed h]; simp [h] : 0 < ⟪Y, proj d P⟫))).mono
      fun _ g _ => g
  · simp [h]

lemma roll_nc : NCAt roll P := by
  unfold roll
  by_cases h : d = 3
  · simp only [ite_eq_left h]
    nc
    exact (upright.self_of_nhds h).ne'
  · simp only [ite_eq_right h]
    nc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {z : E}

lemma byLat_nc {A : E → Axes d} {s : E → ℝ}
    (hA : NCAt A z) (hs : NCAt s z) (hz : s z = 0) :
    NCAt (fun x => byLat (A x) (s x)) z := by
  unfold byLat polar
  by_cases h : d = 3
  · simp only [ite_eq_left h]
    nc
    simp [hz]
  · simp only [ite_eq_right h]
    nc

lemma poleAt_nc {φ s : E → ℝ}
    (hf : NCAt φ z) (hs : NCAt s z) (hz : s z = 0) :
    NCAt (fun x => poleAt d (φ x) (s x)) z := by
  apply byLat_nc _ hs hz
  unfold post twist
  nc

lemma pose_nc : NCAt pose ((1 : Axes d), 0, 0) := by
  unfold pose
  by_cases h : d = 2
  · simp only [ite_eq_left h]
    nc
  · simp only [ite_eq_right h]
    have : NCAt (fun x => poleAt d x.2.1 x.2.2) ((1 : Axes d), 0, 0) :=
      by apply poleAt_nc <;> first | rfl | nc
    nc

/-! ## Ellipse transport -/

def ellipse (A : Axes d) (c : Center d) := mapRay A (stereo c)
def momentum (e : Ray d) := proj d (wedge e.1 e.2)
def transfer (v : V d) (t : ℝ) := shortestRot X v * twist d t

section
include hd
open Center

lemma stereo_swivel (t) (c : Center d) :
    stereo (swivel d t c) = ellipse (twist d t) c := by
  rcases hd with rfl|rfl
  · simp [swivel, ellipse, twist, front_two, mapRay_one]
  · apply stereo_map (twist_rot three t).isOrth.inner_map_map (twist_X _)
    all_goals
      rw [tailIncl_three, tailIncl_three]
      simp -index only [qq_3_0, qq_3_1, pp_3_0, pp_3_1]
      simp [swivel, pair1_three, pair2_three, pack, twist_Y, twist_Z]
      vector

lemma transfer_rot {v : V d} (hv : ‖v‖ = 1) (t) : IsRot (transfer v t) :=
  (isRot_shortestRot hd (nx hd) hv).mul (twist_rot hd _)

lemma transfer_X {v} (hv : ‖v‖ = 1) (hne : 1 + ⟪X, v⟫ ≠ 0) (t) :
    transfer v t X = v := by
  rw [transfer, mul_apply_eq_comp, twist_X, shortestRot_apply_self (nx hd) hv hne]

/-- Change of frame when passing from the near end (`c`) to the far
one. Stereographic is only locally invertible, hence the guard. -/
lemma ellipse_transfer {v : V d} (hv : ‖v‖ = 1) {t} {c}
    (hne : 1 + ⟪X, (ellipse (transfer v t) c).1⟫ ≠ 0) (A : Axes d) :
    ellipse (A * transfer v t) c = ellipse A (Test.carry v t c) := by
  have key : Test.carry v t c = stereoInv (ellipse (transfer v t) c) := by
    simp only [Test.carry, transfer, stereo_swivel hd, ellipse, mapRay_mul]
    rfl
  have ray : IsRay (ellipse (transfer v t) c) :=
    (isRay_stereo hd _).map (transfer_rot hd hv _).isOrth
  rw [key, ellipse, mapRay_mul, ellipse, stereo_stereoInv hd ray hne]
  rfl

lemma ellipse_axial (hA : IsRot A) (c) :
    ⟪momentum (ellipse A c), A X⟫ = area d c := by
  change ⟪proj d (wedge (A _) (A _)), A X⟫ = _
  rw [← wedgeMap_wedge, proj_map hd hA, hA.isOrth.inner_map_map, ← axial_stereo hd]
  rcases hd with rfl|rfl
  · simp [proj, front_two]
  · rw [front_three]; rfl

end

section
open Center
include hd

lemma aim_area (q) : area d (aim d (0,q)) = 0 := by
  rcases hd with rfl|rfl
  · exact area_two _
  · exact area_incl (0,q)

lemma aim_reflect (q) (i) : reflect d i (aim d (0,q)) = aim d (0,q) := by
  cases i
  · rfl
  rcases hd with rfl|rfl
  · rfl
  · change ((0,q), -(0:Pair)) = ((0,q), (0:Pair))
    rw [neg_zero]

lemma aim_norm {q} (hq : 0 < q) : ‖aim d (0,q)‖ = q := by
  rcases hd with rfl|rfl
  · change ‖((0,q) : Pair)‖ = q
    simp [Prod.norm_def, abs_of_pos hq, hq.le]
  · change ‖(((0,q),0) : Pair × Pair)‖ = q
    simp [Prod.norm_def, abs_of_pos hq, hq.le]

lemma aim_stereo (q) : stereo (aim d (0,q)) = (X, q • Y) := by
  have qq' : qq d (aim d (0,q)) = 0 := by
    rcases hd with rfl|rfl <;> ext i <;> fin_cases i <;> rfl
  have pp' : tailIncl d (pp d (aim d (0,q))) = q • Y := by
    rcases hd with rfl|rfl
    · exact tailIncl_two _
    · rw [tailIncl_three, pp_3_0, pp_3_1]
      change q • _ + (0:ℝ) • _ = _
      rw [zero_smul, add_zero]
  simp [stereo, qq', stereoDen, stereoDir, pp', two_smul]

lemma seed_ellipse (q) :
    ellipse (post d 0) (aim d (0,q)) = (X, q • post d 0 Y) := by
  rw [ellipse, aim_stereo hd]
  exact Prod.ext (post_X _) (map_smul (post d 0) q Y)

end

lemma seed_momentum (q) :
    momentum (ellipse (post 3 0) (aim 3 (0,q))) = q • axis 3 1 := by
  rw [seed_ellipse three, post, twist_Y]
  simp [momentum, proj, wedge_swap (axis 3 0) (axis 3 2), cross_axis_20]

/-! ## Longitude readings -/

def mer (p : Biv d) := (Spinor.meridian p).frame

def equat (p : Biv d) (A : Axes d) := vadj (mer p) (A X)

def rawYaw (i : Bool) (p : Biv d) (A : Axes d) :=
  (bif i then π else 0) + longitude 0 (equat p A)

section
include hd

lemma mer_ne (h : 0 < 1 + ⟪north d, p⟫) :
    Spinor.meridian p ≠ 0 :=
  Spinor.ne_zero_of_re (Spinor.re_meridian_pos hd h).ne'

lemma mer_rot (h : 0 < 1 + ⟪north d, p⟫) :
    IsRot (mer p) :=
  Spinor.isRot_frame hd (mer_ne hd h)

/-- Latitude from ray and pole agrees with the latitude computed from area.
Hence reading longitude recovers the frame by the reduced-attitude formula. -/
lemma mer_frame {c : Center d} {r} (ha : Frame p A)
    (h : 0 < 1 + ⟪north d, p⟫) (hl : LongitudeOK 0 (equat p A))
    (harea : Center.area d c / r = ⟪proj d p, A X⟫) :
    mer p * attFrame (reducedAtt d (longitude 0 (equat p A)) r (Center.area d c)) = A := by
  have hm := mer_rot hd h
  have map : wedgeMap (mer p) (north d) = p := Spinor.pole_meridian hd ha.norm h
  let n := equat p A
  have nn : ‖n‖ = 1 :=
    (hm.vadj.norm_map _).trans ((ha.rot.norm_map _).trans (nx hd))
  have zn : ⟪Z, n⟫ = ⟪proj d p, A X⟫ := by
    unfold n equat
    rw [vadj_inner_right, ← proj_north hd, ← proj_map hd hm, map]
  let att := reducedAtt d (longitude 0 n) r (Center.area d c)
  have lat : (Center.pair2 d att).1 = latitude n := by
    rcases hd with rfl | rfl
    · rw [latitude_two]; rfl
    · rw [latitude, zn, ← harea]; rfl
  have af : attFrame att = attFrame (readAtt 0 n 0) := by
    rw [attFrame, attFrame, lat, pair1_readAtt hd, pair2_readAtt hd]
    unfold att
    rw [pair1_reducedAtt hd]
  change mer p * attFrame att = A
  rw [af, attFrame_readAtt hd nn hl]
  change mer p * frameAt (north d) n = A
  have back : mer p n = A X := hm.isOrth.map_vadj_apply _
  rw [← frame_map hd hm, map, back, ha.geo]

lemma undo_flip (i : Bool) (θ r) (c : Center d) :
    parity i • reduced ((bif i then π else 0) + θ) r c =
      reduced θ r (reflect d i c) := by
  cases i
  · simp [parity, reflect]
  simp only [parity, reflect, Bool.cond_true]
  rw [reduced_shift hd, reduced_equator hd, neg_smul, one_smul]
  have flip : azimuth d π = -flipAxis d 2 := by
    apply DFunLike.ext
    intro x
    rw [← sum_xyz hd x]
    simp [azimuth_axis_zero (by omega : 2 ≤ d), azimuth_axis_one (by omega : 2 ≤ d),
      azimuth_axis_two]
    vector
  have neg (A : Axes d) x : rotate (-A) x = -rotate A x := rfl
  rw [flip, neg, neg_neg]

lemma rays (i : Bool) (t : Tip d) (r)
    (hf : Frame t.pole A) (hy : t.yaw = rawYaw i t.pole A)
    (h : 0 < 1 + ⟪north d, t.pole⟫) (hl : LongitudeOK 0 (equat t.pole A))
    (ha : Center.area d (reflect d i t.orbit.2) / r = ⟪proj d t.pole, A X⟫) :
    (t.rays (parity i) r).1.1 = A X ∧
    (t.rays (parity i) r).2 = ellipse A (reflect d i t.orbit.2) := by
  have eq := mer_frame hd hf h hl ha
  unfold mer at eq
  rw [Tip.rays, hy, rawYaw, ← map_smul, undo_flip hd]
  simp only [reduced, full, ← rotate_mul, eq]
  exact ⟨rfl, rfl⟩

lemma seed_north : 0 < 1 + ⟪north d, P⟫ := by
  rcases hd with rfl|rfl
  · simp [poleSeed, norm_north (.inl rfl)]
  · simp [poleSeed, east_three, north_three]

lemma seed_equat : equat P (post d 0) = X := by
  rw [equat, post_X]
  apply (mer_rot hd (seed_north hd)).isOrth.injective
  rw [(mer_rot hd (seed_north hd)).isOrth.map_vadj_apply]
  symm
  rcases hd with rfl|rfl
  · simp [mer, Spinor.meridian, Spinor.frame_one (.inl rfl)]
  · have n := norm_north three
    have p : ‖poleSeed 3‖ = 1 := by simp [poleSeed, east_three]
    have h := seed_north three
    rw [mer, Spinor.meridian, Spinor.frame_shortest three n p h, shortestRot_apply' n p h.ne']
    simp [poleSeed, east_three, north_three]

lemma equat_nc : NCAt (fun v => equat v.1 v.2) (P, post d 0) := by
  unfold equat mer
  have h := seed_north hd
  have := mer_ne hd h
  nc

lemma rawYaw_nc (i : Bool) :
    NCAt (fun v => rawYaw i v.1 v.2) (P, post d 0) := by
  have h := equat_nc hd
  unfold rawYaw
  nc
  · cases i <;> simp <;> nc
  · simp [seed_equat hd, show 0 < d by omega]

omit hd in
@[local nc] lemma ellipse_nc {A : E → Axes d} {c : E → Center d}
    (hA : NCAt A z) (hc : NCAt c z) : NCAt (fun x => ellipse (A x) (c x)) z := by
  unfold ellipse
  nc

omit hd in
@[local nc] lemma reflect_nc (i) : NCConst (reflect d i) := by
  cases i <;> simp [reflect] <;> nc

/-- Required local readings on encountering these values in a tip. -/
def Reads (i : Bool) (c : Center d) (p : Biv d) (A : Axes d) (r δ : ℝ) : Prop :=
  ∀ (t : Tip d), t.orbit.2 = c → t.pole = p → t.yaw = rawYaw i p A →
    Hit δ t (parity i) r t.orbit.1 (A X) ∧
      (t.rays (parity i) r).2 = ellipse A (reflect d i c)

/-- The longitude gives exact readings whenever the frame and latitude
match. The strict bounds needed for this construction and for nondegeneracy
of the match all hold near seed data. -/
lemma reads_near (i : Bool) {b q : ℝ} (hb : 0 < b) (hq : 0 < q) (hsmall : q < 1/1000)
    {α : Type} {l : Filter α} {p : α → Biv d} {A : α → Axes d}
    {c : α → Center d} {r δ : α → ℝ}
    (hp : Tendsto p l (𝓝 P)) (hA : Tendsto A l (𝓝 (post d 0)))
    (hc : Tendsto c l (𝓝 (aim d (0,q)))) (hr : Tendsto r l (𝓝 b)) (hz : Tendsto δ l (𝓝 0)) :
    ∀ᶠ x in l, Frame (p x) (A x) →
      Center.area d (reflect d i (c x)) / r x = ⟪proj d (p x), A x X⟫ →
      Reads i (c x) (p x) (A x) (r x) (δ x) := by
  have hpole := (hp.sub_const P).norm
  rw [sub_self, norm_zero] at hpole
  have north := (tendsto_const_nhds (x := north d) |>.inner hp).const_add (1:ℝ)
  have shape := hc.norm
  rw [aim_norm hd hq] at shape
  have eq : Tendsto (fun x => equat (p x) (A x)) l (𝓝 X) := by
    rw [← seed_equat hd]
    have t := (equat_nc hd).continuousAt.tendsto.comp (hp.prodMk_nhds hA)
    exact t
  have lon : ∀ᶠ x in l, LongitudeOK 0 (equat (p x) (A x)) := by
    simp only [LongitudeOK, neg_zero, azimuth_zero, one_apply_eq_self]
    exact (tendsto_const_nhds.inner eq).eventually
      (lt_mem_nhds (by simp [show 0 < d by omega] : 0 < ⟪X,X⟫))
  have area_nc : NCAt (fun c => Center.area d c) (aim d (0,q)) := by nc
  have area := (area_nc.continuousAt.tendsto.comp hc).abs
  rw [aim_area hd, abs_zero] at area
  have e : Tendsto (fun x => ellipse (A x) (reflect d i (c x))) l
      (𝓝 (X, q • post d 0 Y)) := by
    rw [← seed_ellipse hd, ← aim_reflect hd q i]
    have ne : NCAt (fun v => ellipse v.1 (reflect d i v.2)) (post d 0, aim d (0,q)) := by nc
    have t := ne.continuousAt.tendsto.comp (hA.prodMk_nhds hc)
    exact t
  have dir := (e.fst_nhds.sub_const X).norm
  rw [sub_self, norm_zero] at dir
  have mom := e.snd_nhds.norm
  rw [norm_smul, (post_rot hd _).norm_map, norm_axis (by omega),
    mul_one, Real.norm_eq_abs, abs_of_pos hq] at mom
  have s : q < 0.1 := by est [hsmall]
  have tiny : (0:ℝ) < 0.01 := by norm_num
  filter_upwards [hpole.eventually (ge_mem_nhds tiny), north.eventually (lt_mem_nhds (seed_north hd)),
    shape.eventually (ge_mem_nhds s), lon,
    area.eventually_lt (hr.div_const 10) (by positivity),
    dir.eventually (ge_mem_nhds tiny), mom.eventually (ge_mem_nhds s),
    hz.eventually_lt mom hq] with x nearPole north' shape' lon' area' dir' max min
  intro frame' axial t ct pt yt
  rw [← pt] at frame' axial north' lon' yt
  rw [← ct] at axial
  obtain ⟨h₁,h₂⟩ := rays hd i t _ frame' yt north' lon' axial
  rw [ct] at h₂
  refine ⟨⟨frame'.norm, pt.symm ▸ nearPole, frame'.plane, ?_, ct.symm ▸ shape',
    ?_, rfl, h₁, ?_, ?_⟩, h₂⟩
  · rw [yt, rawYaw]
    cases i <;> simp only [Bool.cond_false, Bool.cond_true] <;>
      est [longitude_sub_lt 0 (equat t.pole (A x)), Real.pi_le_four]
  · rw [ct]; exact area'.le
  · rw [h₂]; exact dir'
  · rw [h₂]; exact ⟨min.le, max⟩

end

/-! ## Construction on a pair -/

def ray (j : Slot) (x : Kit d) := X + x.tilt j

-- Half axes. The required data depend only on the part of x
-- preceding the details (shapes and twist).
def farPole (x : Kit d) := poleAt d x.φ x.axial
def farFrame (x : Kit d) := frameAt (farPole x) (ray .far x)
def required (x : Kit d) := (
  vadj (farFrame x) (ray .near x),
  x.ratio .far * ⟪proj d (farPole x), ray .far x⟫)

def need (w : Thin d × Bulk d) := required (w.1, w.2, 0)

def link (x : Kit d) := transfer (required x).1 x.twist

def halfFrame : Slot → Kit d → Axes d
  | .far => farFrame
  | .near => fun x => farFrame x * link x

def shape (i : Flags) (j : Slot) (x : Kit d) :=
  reflect d (i j) (x.shape j)

def sine (i : Flags) (x : Kit d) := Center.area d (shape i .near x) / x.ratio .near

def halfPole (i : Flags) : Slot → Kit d → Biv d
  | .far => farPole
  | .near => fun x => byLat (halfFrame .near x) (sine i x)

def shift (i : Flags) (x : Kit d) :=
  if d = 3 then roll (halfPole i .near x) - x.φ else x.twist

-- Common axes
def basis (j : Slot) (x : Kit d) := vadj x.U * halfFrame j x

def pole (i : Flags) (j : Slot) (x : Kit d) := wedgeMap (vadj x.U) (halfPole i j x)

def ell (i : Flags) (j : Slot) (x : Kit d) := ellipse (basis j x) (shape i j x)

def decor (i : Flags) (x : Kit d) : Decor d :=
  ((shift i x, momentum (ell i .far x)),
   both (fun j => (pole i j x, rawYaw (i j) (pole i j x) (basis j x))))

def ops (d : ℕ) : Ops d := ⟨proj d, pose, roll, need, decor⟩

/-! ## Vertical identities -/

variable (i : Flags) (b : Both ℝ) (q : ℝ)

lemma ray_vertical {x : Kit d} (hx : x.1 = 0) (j) : ray j x = X := by
  cases j <;> simp [ray, Kit.tilt, hx]

section
include hd

lemma far_vertical {x : Kit d} (hx : x.1 = 0) : farFrame x = post d x.φ := by
  rw [farFrame, ray_vertical hx, farPole, Kit.axial, hx]
  simpa only [post_X, Prod.snd_zero] using (post_frame hd (φ := x.φ) (s := 0) (by norm_num)).geo

lemma required_vertical {x : Kit d} (hx : x.1 = 0) : required x = (X, 0) := by
  rw [required, ray_vertical hx, ray_vertical hx, far_vertical hd hx]
  refine Prod.ext ?_ ?_
  · simpa only [post_X] using (post_rot hd x.φ).isOrth.vadj_apply_map X
  · dsimp only [farPole, Kit.axial]
    rw [hx]
    change _ * ⟪proj d (poleAt d x.φ 0), X⟫ = 0
    rw [post_axial hd _ (fun _ => rfl), mul_zero]

lemma shift_vertical {x : Kit d} (hx : x.1 = 0)
    (hs : |sine i x| < 1) (ht : |x.φ + x.twist| < π/2) :
    shift i x = x.twist := by
  have f : halfFrame .near x = post d (x.φ + x.twist) := by
    simp only [halfFrame, far_vertical hd hx, link, transfer, required_vertical hd hx,
      shortestRot_self, one_mul, post_mul hd]
  unfold shift
  split
  · subst d
    simp only [halfPole, f]
    change roll (poleAt 3 _ _) - _ = _
    rw [roll_poleAt hs ht, add_sub_cancel_left]
  · rfl

end

/-! ## Local regularity and seed readings -/

section
variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [Coord H]

structure Gives (f : E → F) (x : E) (y : F) : Prop where
  nc : NCAt f x
  eq : f x = y

variable {f : E → F} {y : F}

lemma Gives.tends (h : Gives f z y) : Tendsto f (𝓝 z) (𝓝 y) :=
  h.eq ▸ h.nc.continuousAt

lemma Gives.map_nc (h : Gives f z y) {g : F → H} (hg : NCAt g y) :
    NCAt (fun x => g (f x)) z :=
  (show NCAt g (f z) from h.eq.symm ▸ hg).comp h.nc

lemma Gives.pair (h : Gives f z y) {g : E → H} {w} (hg : Gives g z w) :
    Gives (fun x => (f x, g x)) z (y, w) :=
  ⟨h.nc.pair hg.nc, Prod.ext h.eq hg.eq⟩

end

local notation "o" => seed d b q

lemma ray_ok (j) : Gives (ray j) o X := by
  refine ⟨?_, ray_vertical rfl _⟩
  unfold ray Kit.tilt
  cases j <;> simp <;> nc

lemma ratio_ok (j : Slot) : Gives (fun x => Kit.ratio x j) o (j.get b) := by
  refine ⟨?_, rfl⟩
  unfold Kit.ratio
  cases j <;> simp <;> nc

lemma raw_ok (j : Slot) : Gives (fun x => Kit.shape x j) o (aim d (0,q)) := by
  refine ⟨?_, j.get_both _⟩
  unfold Kit.shape
  cases j <;> simp <;> nc

lemma axial_ok : Gives Kit.axial o 0 := ⟨by unfold Kit.axial; nc, rfl⟩
lemma φ_ok : Gives Kit.φ o 0 := ⟨by unfold Kit.φ; nc, rfl⟩
lemma twist_ok : Gives Kit.twist o 0 := ⟨by unfold Kit.twist; nc, rfl⟩

section
include hd

lemma spin_ne : spin P X ≠ 0 := by
  rw [← norm_ne_zero_iff]
  rcases hd with rfl|rfl
  · simp [poleSeed]
  · simp [poleSeed, east, spin_wedge]

lemma farPole_ok : Gives farPole o P :=
  ⟨poleAt_nc (φ_ok b q).nc (axial_ok b q).nc (axial_ok b q).eq, poleAt_seed hd⟩

lemma farFrame_ok : Gives farFrame o (post d 0) := by
  refine ⟨?_, far_vertical hd rfl⟩
  have := (farPole_ok hd b q).nc
  have := (ray_ok (d := d) b q .far).nc
  unfold farFrame frameAt
  nc
  rw [(farPole_ok hd b q).eq, (ray_ok b q _).eq]
  exact spin_ne hd

lemma required_ok : Gives required o (X, 0) := by
  refine ⟨?_, required_vertical hd rfl⟩
  have := (farFrame_ok hd b q).nc
  have := (farPole_ok hd b q).nc
  have hr (j) := (ray_ok (d := d) b q j).nc
  have := (ratio_ok (d := d) b q .far).nc
  unfold required
  nc

lemma need_nc : NCAt (need (d := d)) (0, b, 0, 1) := by
  have z : seed d b 0 = (0, (b, 0, 1), 0) := by
    have h : aim d (0,0) = 0 := map_zero (Center.pack d)
    simp [seed, both, h]
  have embed : Gives (fun x : Thin d × Bulk d => (x.1, x.2, 0)) (0,b,0,1) (seed d b 0) :=
    ⟨by nc, z.symm⟩
  exact embed.map_nc (required_ok hd b 0).nc

lemma link_ok : Gives link o 1 := by
  have := (required_ok hd b q).nc
  have := (twist_ok (d := d) b q).nc
  constructor
  · unfold link transfer twist
    nc
    rw [(required_ok hd b q).eq]
    simp [show 0 < d by omega]
  · simp [link, (required_ok hd b q).eq, (twist_ok b q).eq, transfer, twist]

lemma halfFrame_ok (j) : Gives (halfFrame j) o (post d 0) := by
  have f := farFrame_ok hd b q
  have l := link_ok hd b q
  cases j
  · have := f.nc
    have := l.nc
    refine ⟨?_, ?_⟩
    · simp only [halfFrame]; nc
    · simp [halfFrame, f.eq, l.eq]
  · exact f

lemma basis_ok (j) : Gives (basis j) o (post d 0) := by
  constructor
  · have := (halfFrame_ok hd b q j).nc
    unfold basis Kit.U
    nc
  · rw [basis, (halfFrame_ok hd b q j).eq, show Kit.U o = 1 by rfl, vadj_one, one_mul]

lemma shape_ok (j) : Gives (shape i j) o (aim d (0,q)) := by
  have h := raw_ok (d := d) b q j
  constructor
  · have := h.nc
    have := reflect_nc (d := d) (i j)
    unfold shape
    nc
  · exact (congrArg (reflect d (i j)) h.eq).trans (aim_reflect hd q _)

lemma sine_ok (hb : 0 < b.1) : Gives (sine i) o 0 := by
  have h := shape_ok hd i b q .near
  refine ⟨(h.nc.Center_area).div (ratio_ok b q _).nc hb.ne', ?_⟩
  rw [sine, h.eq, aim_area hd, zero_div]

lemma halfPole_ok (hb : 0 < b.1) (j) : Gives (halfPole i j) o P := by
  cases j
  · have f := halfFrame_ok hd b q .near
    have s := sine_ok hd i b q hb
    refine ⟨byLat_nc f.nc s.nc s.eq, ?_⟩
    simp only [halfPole, f.eq, s.eq]
    exact poleAt_seed hd
  · exact farPole_ok hd b q

lemma pole_ok (hb : 0 < b.1) (j) : Gives (pole i j) o P := by
  constructor
  · have := (halfPole_ok hd i b q hb j).nc
    unfold pole Kit.U
    nc
  · simp [pole, (halfPole_ok hd i b q hb j).eq, show Kit.U o = 1 by rfl]

lemma shift_nc (hb : 0 < b.1) : NCAt (shift i) o := by
  unfold shift
  by_cases h : d = 3
  · simp only [ite_eq_left h]
    exact ((halfPole_ok hd i b q hb _).map_nc roll_nc).sub (φ_ok b q).nc
  · simp only [ite_eq_right h]
    exact (twist_ok b q).nc

lemma decor_nc (hb : 0 < b.1) : NCAt (decor i) o := by
  have slot (j) : NCAt (fun x => (pole i j x, rawYaw (i j) (pole i j x) (basis j x))) o := by
    have p := pole_ok hd i b q hb j
    exact p.nc.pair ((p.pair (basis_ok hd b q j)).map_nc (rawYaw_nc hd (i j)))
  refine NCAt.pair ((shift_nc hd i b q hb).pair ?_) ((slot .near).pair (slot .far))
  have : NCAt (ell i .far) o := ellipse_nc (basis_ok hd b q _).nc (shape_ok hd i b q _).nc
  unfold momentum
  nc

end

/-! ## Verification -/

/-- The conditions used to deduce correctness from the exact equations. -/
structure Local (i : Flags) (x : Kit d) (δ : ℝ) : Prop where
  ratio (j) : 0 < x.ratio j
  axial : |x.axial| < 1
  sine : |sine i x| < 1
  roll : d = 3 → 0 < ⟪Y, proj d (halfPole i .near x)⟫
  geo : spin (farPole x) (ray .far x) ≠ 0
  short : 1 + ⟪X, (required x).1⟫ ≠ 0
  stereo : 1 + ⟪X, (ellipse (link x) (shape i .near x)).1⟫ ≠ 0
  reads (j) : Frame (pole i j x) (basis j x) →
    Center.area d (shape i j x) / x.ratio j = ⟪proj d (pole i j x), basis j x X⟫ →
    Reads (i j) (x.shape j) (pole i j x) (basis j x) (x.ratio j) δ

include hd

/-- Exact readings from the two pairing equations, when both ends
have the required ray data. -/
lemma exactRead {x : Kit d} {δ} (h : Local i x δ) (pair : Pairing (ops d) i x)
    (hU : IsRot x.U) (R : Slot → V d)
    (hR : ∀ j, ‖R j‖ = 1) (rayEq : ∀ j, x.U (R j) = ray j x) :
    Read (ops d) i x δ (decor i x) R := by
  -- Half frames.
  have unit j : ‖ray j x‖ = 1 := by rw [← rayEq, hU.norm_map, hR]
  have far : Frame (farPole x) (farFrame x) :=
    frame hd (post_frame hd h.axial).toPole (unit _) h.geo
  have v : ‖(required x).1‖ = 1 :=
    (far.rot.vadj.norm_map _).trans (unit .near)
  have hf (j) : Frame (halfPole i j x) (halfFrame j x) := by
    cases j
    · exact lat_frame hd (far.rot.mul (transfer_rot hd v _)) h.sine
    · exact far
  have axis (j) : halfFrame j x X = ray j x := by
    cases j
    · change (farFrame x * transfer (required x).1 x.twist) X = _
      rw [mul_apply_eq_comp, transfer_X hd v h.short]
      exact far.rot.isOrth.map_vadj_apply _
    · exact frame_X hd _ _
  have lat (j) :
      Center.area d (shape i j x) / x.ratio j =
        ⟪proj d (halfPole i j x), halfFrame j x X⟫ := by
    by_cases plane : d = 2
    · subst d
      simp [proj, Center.area_two]
    cases j
    · exact (lat_axial hd (s := sine i x) (hf .near).rot (fun k => (plane k).elim)).symm
    · rw [axis, div_eq_iff (h.ratio _).ne', mul_comm]
      have area := pair.area
      rw [axial, ite_eq_right plane] at area
      exact area
  -- Common frames.
  have frames j : Frame (pole i j x) (basis j x) := (hf j).map hd hU.vadj
  have rays j : basis j x X = R j := by
    rw [basis, mul_apply_eq_comp, axis, ← rayEq, hU.isOrth.vadj_apply_map]
  have latitude (j) :
      Center.area d (shape i j x) / x.ratio j = ⟪proj d (pole i j x), basis j x X⟫ := by
    rw [pole, basis, proj_map hd hU.vadj, mul_apply_eq_comp, hU.vadj.isOrth.inner_map_map]
    exact lat _
  have ell_eq : ell i .near x = ell i .far x := by
    have matchEq : Test.carry (required x).1 x.twist (shape i .near x) = shape i .far x :=
      pair.carry
    change ellipse (vadj x.U * (farFrame x * transfer (required x).1 x.twist))
      (shape i .near x) = ellipse (vadj x.U * farFrame x) (shape i .far x)
    rw [← mul_assoc, ellipse_transfer hd v h.stereo, matchEq]
  have p j : (decor i x).pole j = pole i j x := by cases j <;> rfl
  have half j : x.U (proj d (pole i j x)) = proj d (halfPole i j x) := by
    rw [pole, proj_map hd hU.vadj, hU.isOrth.map_vadj_apply]
  constructor
  · exact (pose_eq hd hU _ _).symm
  · intro d3
    change ⟪x.U (proj d (pole i .far x)), X⟫ = _
    rw [half]
    exact post_axial hd _ (by omega)
  · change pole i .near x = pose (x.U, x.φ + shift i x, ⟪x.U (proj d (pole i .near x)), X⟫)
    rw [half, shift]
    rcases hd with rfl|rfl
    · exact (frames .near).plane rfl
    · rw [ite_eq_left rfl, add_sub_cancel, pose_eq three hU,
        poleAt_roll three (hf .near).toPole h.roll]
      rfl
  · intro j
    rw [p, ← rays]
    have eq : (decor i x).G = momentum (ellipse (basis j x) (shape i j x)) := by
      change momentum (ell i .far x) = momentum (ell i j x)
      cases j
      · rw [ell_eq]
      · rfl
    change ⟪_ - _ • proj d _, _⟫ = _
    rw [eq, inner_sub_left, ellipse_axial hd (frames j).rot, real_inner_smul_left,
      ← latitude, mul_div_cancel₀ _ (h.ratio _).ne', sub_self]
  · intro t c hp y
    have hit j := h.reads j (frames j) (latitude j) (t j) (c j) ((hp j).trans (p j)) (by
      rw [y]; cases j <;> rfl)
    exact ⟨fun j => rays j ▸ (hit j).1, (hit _).2.trans (ell_eq.trans (hit _).2.symm)⟩

omit hd in
lemma anti {α : Type} {l : Filter α} {f : α → V d} (h : Tendsto f l (𝓝 X)) :
    ∀ᶠ x in l, 1 + ⟪X, f x⟫ ≠ 0 :=
  ((tendsto_const_nhds.inner h).const_add (1:ℝ)).eventually_ne (by
    rw [real_inner_self_eq_norm_sq]
    positivity)

omit hd in
lemma tiny {α : Type} {l : Filter α} {f : α → ℝ} (h : Tendsto f l (𝓝 0)) {b : ℝ} (p : 0 < b) :
    ∀ᶠ x in l, |f x| < b := h.abs.eventually (gt_mem_nhds (by rwa [abs_zero]))

lemma eventually_local (hb : ∀ j : Slot, 0 < j.get b) (hq : 0 < q) (hsmall : q < 1/1000)
    {α : Type} {l : Filter α} {x : α → Kit d} {δ}
    (hx : Tendsto x l (𝓝 o)) (hz : Tendsto δ l (𝓝 0)) :
    ∀ᶠ a in l, Local i (x a) (δ a) := by
  have hr j := (ratio_ok b q j).tends.comp hx
  have sty := tiny ((sine_ok hd i b q (hb .near)).tends.comp hx) zero_lt_one
  have ax := tiny ((axial_ok b q).tends.comp hx) zero_lt_one
  have top := ((halfPole_ok hd i b q (hb .near) .near).tends.comp hx).eventually upright
  have cont : Continuous (fun z : Biv d × V d => spin z.1 z.2) := by fun_prop
  have geo := (cont.tendsto _).comp (((farPole_ok hd b q).pair (ray_ok b q .far)).tends.comp hx)
  have short := anti (((required_ok hd b q).tends.comp hx).fst_nhds)
  have moved : Gives (fun x => ellipse (link x) (shape i .near x)) o (X, q • Y) := by
    refine ⟨ellipse_nc (link_ok hd b q).nc (shape_ok hd i b q _).nc, ?_⟩
    rw [(link_ok hd b q).eq, (shape_ok hd i b q _).eq, ellipse, mapRay_one, aim_stereo hd]
  have stereo := anti ((moved.tends.comp hx).fst_nhds)
  have reads j := reads_near hd (i j) (hb j) hq hsmall
    ((pole_ok hd i b q (hb .near) j).tends.comp hx)
    ((basis_ok hd b q j).tends.comp hx)
    ((raw_ok b q j).tends.comp hx) (hr j) hz
  filter_upwards [eventually_all.mpr (fun j => (hr j).eventually (lt_mem_nhds (hb j))),
    ax, sty, top, geo.eventually_ne (spin_ne hd), short, stereo, eventually_all.mpr reads]
    with a ratio axial sine roll geo' short' stereo' reads'
  exact ⟨ratio, axial, sine, roll, geo', short', stereo', reads'⟩

lemma works (hb : ∀ j : Slot, 0 < j.get b) (hq : 0 < q) (hsmall : q < 1/1000) :
    WorksNear (ops d) i b q where
  need := need_nc hd b
  need_vertical := .of_forall fun w => required_vertical hd (x := (0,w,0)) rfl
  decor := decor_nc hd i b q (hb .near)
  shift_vertical := by
    have hx : Tendsto (fun z => (0,z)) (𝓝 (Prod.snd o)) (𝓝 o) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have s := (sine_ok hd i b q (hb .near)).tends.comp hx
    have t := ((φ_ok b q).tends.comp hx).add ((twist_ok b q).tends.comp hx)
    rw [add_zero] at t
    exact ((tiny s zero_lt_one).and (tiny t Real.pi_div_two_pos)).mono fun z h =>
      shift_vertical hd i (x := (0,z)) rfl h.1 h.2
  momentum := by
    rintro rfl
    change momentum (ellipse (basis .far _) (shape i .far _)) = _
    rw [(basis_ok three b q _).eq, (shape_ok three i b q _).eq, seed_momentum]
  reads := (eventually_local hd i b q hb hq hsmall tendsto_fst tendsto_snd).mono
    fun _ h => exactRead hd i h

lemma pose_ok : Gives pose ((1 : Axes d), 0, 0) P :=
  ⟨pose_nc, (pose_one hd ..).trans (poleAt_seed hd)⟩

lemma valid : Valid (ops d) where
  proj := proj_nc
  proj_seed := proj_seed
  pose := pose_nc
  pose_seed := (pose_ok hd).eq
  pose_plane := by rintro rfl; exact fun _ => rfl
  roll := roll_nc
  roll_eq := by
    rintro rfl
    have t : Tendsto id (𝓝 ((0,0) : ℝ × ℝ)) (𝓝 _) := tendsto_id
    filter_upwards [tiny t.snd_nhds zero_lt_one, tiny t.fst_nhds Real.pi_div_two_pos]
      with z s t
    change roll (pose ((1 : Axes 3), z.1, z.2)) = z.1
    rw [pose_one three]
    exact roll_poleAt s t
  recover := by
    have t : Tendsto id (𝓝 ((1 : Axes d), ((0,0) : ℝ × ℝ))) (𝓝 _) := tendsto_id
    filter_upwards [(pose_ok hd).tends.eventually upright, tiny t.snd_nhds.snd_nhds zero_lt_one]
      with x hy hs hU
    have hp : Pole (pose x) := by
      rw [show x = (x.1,x.2.1,x.2.2) from rfl, pose_eq hd hU]
      exact (post_frame hd hs).toPole.map hU.vadj
    exact (pose_one hd ..).trans (poleAt_roll hd hp hy)
  works i b q := works hd i b q

end

/-- Geographic part of matching. -/
public theorem construction {d : ℕ} (hd : d = 2 ∨ d = 3) : ∃ g : Ops d, Valid g :=
  ⟨ops d, valid hd⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Match.Gauge
