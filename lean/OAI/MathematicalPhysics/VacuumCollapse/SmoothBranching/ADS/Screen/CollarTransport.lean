module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tram.CollarFermi

/-!
# Covariance of Gaussian readout

Changes of bulk chart, including those changing the screen frame.
Transport the normal geodesics and compare in their radial gauge.

Since these arguments compare only short segments, we're able to work
on a time disc (not necessarily a whole period or even a whole tray).
The time width for the disc can be 0 while the cabin thickness is
priced at some w > 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Tram

open ZoomCalc Set Filter Matrix Tile StageFloor AxK Kin Kin.Rock Kiosk Ext Cal

variable [Zoom]

/-! ## Covariance of normal and gravity -/

section
variable {A G H : KMat 4 4} {e f : KV 4}

theorem test_all (hd : G.det ≠ 0) {a b} (h : ∀ v, gm G v a = gm G v b) :
    a = b := by
  have : G *ᵥ a = G *ᵥ b := by
    funext i
    simpa [gm] using h (Pi.single i 1)
  simpa only [mulVec_mulVec, nonsing_inv_mul _ hd.isUnit, one_mulVec]
    using congrArg G⁻¹.mulVec this

theorem mv_onto (hd : A.det ≠ 0) : Function.Surjective A.mulVec :=
  fun y => ⟨A⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ hd.isUnit, one_mulVec]⟩

theorem left_unit_of_pull (hg : G.det ≠ 0) (m : G = Aᵀ * H * A) : A.det ≠ 0 :=
  right_ne_zero_of_mul (by rwa [m, det_mul] at hg)

theorem push_unit (g : G.det ≠ 0) (m : G = Aᵀ * H * A)
    {t : K} (ht : 0 < t) (hf : Aᵀ *ᵥ f = t • e) :
    A *ᵥ unit G e = unit H f := by
  have d := left_unit_of_pull g m
  have inv : A * G⁻¹ * Aᵀ = H⁻¹ := by
    rw [m, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc _ A⁻¹,
      mul_nonsing_inv _ d.isUnit, Matrix.one_mul, Matrix.mul_assoc,
      nonsing_inv_mul _ (by rw [det_transpose]; exact d.isUnit), Matrix.mul_one]
  have p : power H f = t^2 * power G e := by
    rw [power, ← inv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hf, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    rfl
  rw [unit, unit, mulVec_smul, p, K.sqrt_mul (sq_nonneg _), K.sqrt_sq ht.le, ← inv,
    ← mulVec_mulVec, hf, mulVec_smul, ← mulVec_mulVec, smul_smul,
    mul_comm t _, ← div_div, div_mul_cancel₀ _ ht.ne']

end

theorem gm_add (G x y z) : gm G x (y+z) = gm G x y + gm G x z := by
  simp only [gm, mulVec_add, dotProduct_add]

theorem dif_gm_const {g : Inn} {x v' g'} (h : HasDifZ g x v' g') (a w) :
    HasDifZ (fun y => gm (g y) a w) x v' (gm g' a w) := by
  simpa only [gm, mulVec_zero, zero_dotProduct, dotProduct_zero, zero_add, add_zero]
    using (dif_gm h (.const a) (.const w))

theorem reg_jac [KCartDiff] {w} {S : Set (KV 4)} {φ : Patch}
    (h : RegularZ w φ S) : RegularZ w (Jac φ) S :=
  .matrix fun i _ => (h.apply i).difZ_self (.const _)

section
variable [ArcTheory] {φ : Patch} {x : KV 4}

theorem dif_basis (k : HolAt (Jac φ) x) (v w) :
    HasDifZ (fun y => Jac φ y *ᵥ w) x v (difZ (Jac φ) x v *ᵥ w) := by
  simpa only [mulVec_zero, add_zero] using (k.hasDifZ v).mulVecZ (.const w)

theorem d2_comm (h : HolAt φ x) (k : HolAt (Jac φ) x) (v w) :
    difZ (Jac φ) x v *ᵥ w = difZ (Jac φ) x w *ᵥ v := by
  have e (v w) := ((dif_basis k v w).congr
    (h.eventually.mono fun _ hy => (hy.difZ_eq_JacR w).symm)).difZ
  rw [← e, ← e, h.difZ_comm]

theorem gravity_push (h : HolAt φ x) (k : HolAt (Jac φ) x)
    {g g' : Inn} (hg : HolAt g x) (hd : (g x).det ≠ 0)
    (hg' : HolAt g' (φ x)) (hd' : (g' (φ x)).det ≠ 0) (hs : (g' (φ x)).IsSymm)
    (m : g =ᶠ[nhdsZ x] gpull φ g') (v) :
    difZ (Jac φ) x v *ᵥ v + Jac φ x *ᵥ gravity g x v = gravity g' (φ x) (Jac φ x *ᵥ v) := by
  have e := mem_of_mem_nhdsZ m
  apply test_all hd'
  intro z
  obtain ⟨w, rfl⟩ := mv_onto (left_unit_of_pull hd e) z
  have d a b c :=
    ((dif_gm_const (hg.hasDifZ a) b c).congr
      (m.mono fun y ey => (congrArg (gm · b c) ey).trans (gm_pull ..))).uniq
      (dif_gm ((h.hasDifZ_JacR a).comp hg') (dif_basis k a b) (dif_basis k a c))
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  unfold gpull at e
  rw [grav_gm hg' hd', gm_add, mul_add, ← gm_pull _ _ w _, ← e,
    grav_gm hg hd, d, d, d2_comm h k w v,
    gm_sym hs (difZ _ _ _ *ᵥ _) (_ *ᵥ v), gm_sym hs (difZ _ _ _ *ᵥ _) (_ *ᵥ w)]
  ring

theorem gpull_comp {ψ : Patch} (h : HolAt φ x) (k : HolAt ψ (φ x)) (g) :
    gpull (fun y => ψ (φ y)) g x = gpull φ (gpull ψ g) x := by
  have e : Jac (fun y => ψ (φ y)) x = Jac ψ (φ x) * Jac φ x :=
    (h.thenAtR k).Jac_eqR fun v => by
      rw [← mulVec_mulVec, ← k.difZ_eq_JacR]
      exact (h.hasDifZ_JacR v).comp k
  simp only [gpull, e, transpose_mul, Matrix.mul_assoc]

end

/-! ## The narrow deck and allowed screen motions -/

def aisle (w : ℝ) (T : K) := {x : KV 4 | x 0 ∈ disc 0 T ∧ srad x ∈ floors w}

/-- A time-disc motion carried by a screw whose rates are small. -/
structure Shift (T : K) (f α : K → K) : Prop where
  time : Hol f (disc 0 T)
  spin : Hol α (disc 0 T)
  rate {t} : t ∈ disc 0 T → High 0 (difZ f t 1 - 1)
  speed {t} : t ∈ disc 0 T → High 0 (difZ α t 1)

variable {w : ℝ} {T t : K} {x y : KV 4} {f α : K → K}

theorem aisle_deck (hx : x ∈ aisle w T) : x ∈ deck w T :=
  ⟨(mem_disc.mp hx.1).price, hx.2⟩

theorem aisle_face (ht : t ∈ disc 0 T) (n) : face t n ∈ aisle w T :=
  ⟨ht, by rw [srad_face]; exact floor_three⟩

theorem aisle_near [AxK.Theory] (hw : 0 < w) (hx : x ∈ aisle w T)
    (hy : y ∈ disc w x) : y ∈ aisle w T := by
  refine ⟨((mem_disc.mp hy).apply 0).mono hw.le |>.sub_trans hx.1,
    ?_⟩
  obtain ⟨q, hq, g⟩ := hy
  obtain ⟨r, hr, h⟩ := hx.2
  exact ⟨r, hr, ((price_srad_sub g).high hq).sub_trans h⟩

variable [ArcTheory]

private theorem high_time (h : Hol f (disc 0 T))
    (hd : ∀ t ∈ disc 0 T, Price 0 (difZ f t 1)) (ht : t ∈ disc 0 T) :
    High 0 (f t - f T) :=
  (h.high_sub_of_difZ (p := 0) (fun s hs v hv => by
    rw [(h.at_disc hs).difZ_eq_smul]; zprice [hd s hs, hv]) ht mem_disc_self ht).mono
      (by rw [zero_add])

namespace Shift

variable (h : Shift T f α)
include h

theorem high_time' (ht : t ∈ disc 0 T) : High 0 (f t - f T) :=
  high_time h.time (fun _ hs => by zprice [h.rate hs]) ht

theorem high_spin (ht : t ∈ disc 0 T) : High 0 (α t - α T) :=
  high_time h.spin (fun _ hs => (h.speed hs).price) ht

variable [AxK.Theory]

theorem swing_aisle (b) (hx : x ∈ aisle w T) : swing b f α x ∈ aisle w (f T) :=
  ⟨h.high_time' hx.1, by rw [srad_swing]; exact hx.2⟩

theorem jac (b) (ht : x 0 ∈ disc 0 T) :
    Jac (swing b f α) x = (frameAt b f α (x 0)).jac x :=
  jac_swing b (h.time.at_disc ht) (h.spin.at_disc ht)

theorem high_rot (b) (ht : t ∈ disc 0 T) : High 0 (moveM b (α t) - moveM b (α T)) :=
  ((hol_moveM b (α T)).high_sub_disc (fun _ _ => price_moveM _ _)
    (h.high_spin ht) mem_disc_self (h.high_spin ht)).mono (by norm_num)

omit h [ArcTheory] [AxK.Theory] in
private theorem row_high {A : KMat 4 4} {x y : KV 4}
    (a : Price 0 A) (b : High 0 x) (c : Price 0 y) :
    High 0 (A * vecMulVec x y) :=
  let ⟨_, hp, g⟩ := b
  (a.matMul (fun i j => (g i).mul (c j))).high (by simpa)

theorem jac_high [KGeom] (b) (hw : 0 < w) (hx : x ∈ aisle w T) :
    High 0 (Jac (swing b f α) x - moveM b (α T)) := by
  rw [h.jac b hx.1, Screw.jac_eq _ rfl, kick, Matrix.mul_add, Matrix.mul_one, add_sub_right_comm]
  dsimp only [frameAt]
  refine (h.high_rot b hx.1).add ?_
  have a := (kiosk T hw).axial.price (kiosk_at hw (aisle_deck hx))
  change Price 0 (axis x) at a
  unfold Kin.rate
  refine row_high (price_moveM _ _) ?_ price_dt
  zprice [price_dt, h.rate hx.1, h.speed hx.1, a]

theorem reg (b) (hw : 0 < w) :
    RegularZ w (swing b f α) (aisle w T) := by
  rw [swing_add]
  constructor
  · have m : MapsTo (fun x => x 0) (kThick w (aisle w T)) (disc 0 T) :=
      fun _ ⟨_, hx, hy⟩ => (aisle_near hw hx hy).1
    have u := h.spin.lifts_disc.comp (LiftsOn.id.apply 0) m
    have v := h.time.lifts_disc.comp (LiftsOn.id.apply 0) m
    exact ((u.post (lifts_moveM _)).mulVec .id).add
      ((v.sub (LiftsOn.id.apply 0)).smul (.const dt))
  · intro x hx
    have m : MapsTo (fun y => y 0) (kBall w x) (disc 0 T) :=
      fun _ hy => (aisle_near hw hx hy).1
    have u := (hol_moveM b (α T)).comp (h.spin.comp (Hol.id.apply 0) m)
      (fun _ hy => h.high_spin (m hy))
    exact (u.mulVecZ .id).add
      (((h.time.comp (Hol.id.apply 0) m).sub (Hol.id.apply 0)).smul (.const dt))

end Shift

/-! ## Transporting a ray -/

variable [AxK.Theory]

/-- A pullback situation. In applications we usually know pullback only
on the (relatively) closed cabin; we'll see that suffices. -/
structure Link (w : ℝ) (T : K) (g g' : Inn) (φ : Patch) (b : Bool) (f α : K → K)
    : Prop extends Shift T f α where
  hw : 0 < w
  src : Booth w g T
  tgt : Booth w g' (f T)
  chart : RegularZ w φ (aisle w T)
  posture {x : KV 4} : x ∈ aisle w T → High 0 (Jac φ x - moveM b (α T))
  map : MapsTo φ (aisle w T) (aisle w (f T))
  edge {t : K} : t ∈ disc 0 T → ∀ n, φ (face t n) = face (f t) (move b (α t) n)
  pull {x : KV 4} : x ∈ aisle w T → x ∈ cabin → g x = gpull φ g' x

variable {g g' : Inn} {φ : Patch} {b : Bool}

-- Keep a uniform set of API assumptions while applying the collar estimates.

set_option linter.unusedSectionVars false

variable [KGeom] [SS.ToolsTheory] [GenericTheory] [KSeeGeometry] [KShellTheory]
  [IntegrationTheory] [ElemTheory] [KCartDiff]

theorem kiosk_in (hw : 0 < w) (hx : x ∈ aisle w T) :
    (0, x) ∈ (kiosk T hw).room.dom :=
  kiosk_at hw (aisle_deck hx)

namespace Link

variable (l : Link w T g g' φ b f α)
include l

theorem hol (hx : x ∈ aisle w T) : HolAt φ x :=
  ⟨_, l.chart.hol _ hx⟩

theorem tight (hx : x ∈ aisle w T) : MapsTo φ (disc w x) (disc w (φ x)) := by
  intro y hy
  refine ((l.chart.hol _ hx).high_sub_of_difZ (p := 0) ?_ hy mem_disc_self hy).mono
    (by rw [zero_add])
  intro z hz v hv
  have a := aisle_near l.hw hx hz
  rw [(l.hol a).difZ_eq_JacR]
  zprice [price_moveM b (α T), l.posture a, hv]

theorem germ (hx : x ∈ aisle w T) : g =ᶠ[nhdsZ x] gpull φ g' := by
  obtain ⟨_, a⟩ := booth_line l.hw l.src
  obtain ⟨_, c⟩ := booth_line l.hw l.tgt
  have j := (reg_jac l.chart).hol _ hx
  have k : Hol (gpull φ g') (disc w x) :=
    (j.transposeZ.matMulZ (((kiosk _ _).hol c.cell.toVal (kiosk_in l.hw (l.map hx))).comp
      (l.chart.hol _ hx) (l.tight hx))).matMulZ j
  exact ⟨_, (through l.hw.le hx.2).unique
    ((kiosk _ _).hol a.cell.toVal (kiosk_in l.hw hx)) k
    (fun _ h => l.pull (aisle_near l.hw hx h.1) h.2)⟩

theorem accel (hx : x ∈ aisle w T) (v) :
    difZ (Jac φ) x v *ᵥ v + Jac φ x *ᵥ gravity g x v =
      gravity g' (φ x) (Jac φ x *ᵥ v) := by
  obtain ⟨_, a⟩ := booth_line l.hw l.src
  obtain ⟨_, c⟩ := booth_line l.hw l.tgt
  have u := kiosk_in l.hw hx
  have s := kiosk_in l.hw (l.map hx)
  exact gravity_push (l.hol hx) ⟨_, (reg_jac l.chart).hol _ hx⟩
    (a.hol u) (a.metric u).det_ne (c.hol s) (c.metric s).det_ne (c.sym s) (l.germ hx) v

theorem posture_at (hx : x ∈ aisle w T) (ht : t ∈ disc 0 T) :
    High 0 (Jac φ x - moveM b (α t)) :=
  (l.posture hx).sub_trans (l.high_rot b ht).sub_symm

omit l in
theorem normal_price (n) : Price 0 (normal n) := by
  rw [← dr_face 0]
  exact price_dr _

theorem speed_normal (hx : x ∈ aisle w T) (ht : t ∈ disc 0 T)
    {n v} (hv : High 0 (v - normal n)) :
    High 0 (Jac φ x *ᵥ v - normal (move b (α t) n)) := by
  rw [← moveM_normal]
  refine High.sub_trans (b := Jac φ x *ᵥ normal n) ?_ ?_
  · rw [← mulVec_sub]; zprice [price_moveM b (α T), l.posture hx, hv]
  · rw [← sub_mulVec]; zprice [l.posture_at hx ht, normal_price n]

theorem launch (ht : t ∈ disc 0 T) (n) :
    Jac φ (face t n) *ᵥ bore g (face t n) = bore g' (φ (face t n)) := by
  have hx := aisle_face (w := w) ht n
  have k := jac_tang_congr (l.hol hx)
    (show HolAt (swing b f α) _ from ⟨_, (l.reg b l.hw).hol _ hx⟩)
    (onto_germ_congr ⟨0, fun _ hu m =>
      (l.edge (disc_subset ht hu) m).trans (swing_face ..).symm⟩)
  rw [l.jac b hx.1, face_zero] at k
  let s := frameAt b f α t
  have u := (normal_factor k (s.jac_normal n) (s.jac_normal' n)).2
  let c := normal (move b (α t) n) ⬝ᵥ Jac φ (face t n) *ᵥ normal n
  have high : High 0 (c - 1) := by
    unfold c
    rw [← normal_sq (move b (α t) n), ← dotProduct_sub]
    zprice [l.speed_normal hx ht (n := n) (v := normal n) mem_disc_self,
      normal_price (move b (α t) n)]
  obtain ⟨_, a⟩ := booth_line l.hw l.src
  have e := mem_of_mem_nhdsZ (l.germ hx)
  refine push_unit (a.metric (kiosk_in l.hw hx)).det_ne e
    (show 0 < c from by
      have d := (abs_lt.mp high.abs_lt_mon).1
      rw [mon_zero] at d
      linarith only [d]) ?_
  rw [l.edge ht, dr_face, dr_face]
  exact u

theorem bore_push {n d z v}
    (h : Boring g (face t n) d z v) (ht : t ∈ disc 0 T)
    (m : MapsTo z unitSeg (aisle w T)) :
    Boring g' (φ (face t n)) d (fun s => φ (z s)) (fun s => Jac φ (z s) *ᵥ v s) := by
  refine ⟨?_, congrArg _ h.start, ?_, ?_, ?_, ?_⟩
  · have c : CompactZ unitSeg := KModel.compactZ_Icc ..
    refine (l.chart.smoothZ.comp h.smooth.fst c m).pair ?_
    apply ((reg_jac l.chart).smoothZ.comp h.smooth.fst c m).map₂ h.smooth.snd
    exact fun _ a b => ⟨a.lifts.mulVec b.lifts, fun _ h => (a.hol _ h).mulVecZ (b.hol _ h)⟩
  · rw [h.start, h.launch, l.launch ht]
  · intro s hs
    rw [(((path_run h).step _ hs).comp (l.hol (m hs))).difZ,
      (l.hol (m hs)).difZ_eq_JacR, mulVec_smul]
  · intro s hs
    have j : HolAt (Jac φ) (z s) := ⟨_, (reg_jac l.chart).hol _ (m hs)⟩
    rw [((((path_run h).step _ hs).comp j).mulVecZ ((vel_run h).step _ hs)).difZ,
      j.difZ_dir_smul, smul_mulVec, mulVec_smul, ← smul_add, l.accel (m hs)]
  · intro s hs
    rw [l.edge ht, dr_face]
    apply l.speed_normal (m hs) ht
    rw [← dr_face t]
    exact h.vel s hs

theorem target_push (hx : x ∈ aisle w T) (he : srad x - 3 ≤ 12*mon w) :
    φ (target g x) = target g' (swing b f α x) := by
  obtain ⟨_, a⟩ := booth_line l.hw l.src
  obtain ⟨_, c⟩ := booth_line l.hw l.tgt
  obtain ⟨_, _, a⟩ := a.field
  obtain ⟨_, _, c⟩ := c.field
  have u := kiosk_in l.hw hx
  have r := floor_pos l.hw.le hx.2
  have ey : srad (swing b f α x) - 3 ≤ 12*mon w := by rwa [srad_swing]
  have v := kiosk_in l.hw (l.swing_aisle b hx)
  rw [a.target_eq u he, c.target_eq v ey]
  obtain ⟨z, V, h, k, d⟩ := a.ray u he
  rw [foot_ride r, ride_face] at h
  have m : MapsTo z unitSeg (aisle w T) := by
    intro s hs
    refine ⟨?_, (kiosk_mem.mp (d s hs)).2.2⟩
    have g := floor_price_sub hx.2 (by zprice []) he
    have p := (path_run h).price (w := 0) (v := w)
      (ordConnected_Icc.uIcc_subset zero_in hs) (by rw [sub_zero]; exact unit_price hs)
      (fun t ht => by zprice [g, h.vel t ht, price_dr (face (x 0) (pointer x))])
    rw [add_zero, h.start] at p
    exact ((p.high l.hw).apply 0).sub_trans hx.1
  have p := l.bore_push h hx.1 m
  rw [← k]
  refine c.endpoint v ey (z := fun s => φ (z s)) (v := fun s => Jac φ (z s) *ᵥ V s) ?_
  have n : pointer (swing b f α x) = move b (α (x 0)) (pointer x) := by
    apply normal_inj
    rw [← moveM_normal, ← dr_eq_normal r.ne', ← dr_eq_normal (by rw [srad_swing]; exact r.ne'),
      dr_swing]
  rwa [foot_ride (by rwa [srad_swing]), ride_face, srad_swing, swing_time, n, ← l.edge hx.1]

omit l in
theorem chute_base {x} (h : srad x - 3 ≤ 11*mon w) :
    chute w g x = target g x := by
  change x + fade w 12 (srad x) • _ = _
  rw [fade_one (by linarith only [h]), one_smul, add_sub_cancel]

theorem chute_push (hx : x ∈ aisle w T) (he : srad x - 3 ≤ 11*mon w) :
    φ (chute w g x) = chute w g' (swing b f α x) := by
  rw [chute_base he, chute_base (by rwa [srad_swing]),
    l.target_push hx (by linarith only [he, mon_pos w])]

theorem gauze_pull (hx : x ∈ aisle w T) (he : srad x - 3 ≤ 8*mon w) :
    gauze w g x = gpull (swing b f α) (gauze w g') x := by
  have e : (fun y => φ (chute w g y)) =ᶠ[nhdsZ x]
      (fun y => chute w g' (swing b f α y)) := by
    filter_upwards [disc_mem_nhdsZ w] with y hy
    refine l.chute_push (aisle_near l.hw hx hy) ?_
    obtain ⟨_, hp, h⟩ := hy
    linarith only [he, (abs_lt.mp ((price_srad_sub h).high hp).abs_lt_mon).2, mon_pos w]
  obtain ⟨_, a⟩ := booth_line l.hw l.src
  obtain ⟨_, c⟩ := booth_line l.hw l.tgt
  have i := kiosk_in l.hw hx
  have u : HolAt (chute w g) x := a.chute_slip.hol i
  have k : chute w g x ∈ aisle w T := aisle_near l.hw hx (a.chute_slip.high i)
  have v : HolAt (swing b f α) x := ⟨_, (l.reg b l.hw).hol _ hx⟩
  have c : HolAt (chute w g') (swing b f α x) :=
    c.chute_slip.hol (kiosk_in l.hw (l.swing_aisle b hx))
  calc
    _ = gpull (chute w g) (gpull φ g') x := by
      have m := mem_of_mem_nhdsZ (l.germ k)
      rw [gauze, gpull, m]; rfl
    _ = _ := by
      have z := mem_of_mem_nhdsZ e
      change φ (chute w g x) = _ at z
      rw [gauze, ← gpull_comp u (l.hol k), ← gpull_comp v c, gpull, gpull, germ_jac e, z]

end Link

/-! ## Transforming readout -/

theorem span_face (r T n) :
    spanM r *ᵥ face T n = ktx T (r • n.val) := by
  rw [face, span_tx, smul_smul, div_mul_cancel₀ _ (by norm_num)]

theorem span_eq (r x) : spanM r *ᵥ x = ktx (x 0) ((r/3) • ksp x) := by
  rw [← span_tx, ktx_ksp]

theorem span_move (r b ψ) : moveM b ψ * spanM r = spanM r * moveM b ψ := by
  refine ext_of_mulVec_single fun i => ?_
  generalize (Pi.single i 1 : KV 4) = v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  conv =>
    lhs; arg 2
    rw [← ride_self v, ride, span_tx, smul_smul]
  rw [moveM_ray]
  conv =>
    rhs
    rw [← ride_self v, ride, moveM_ray, span_tx, smul_smul]

theorem span_dt (r) : spanM r *ᵥ dt = dt := by
  ext i
  rw [spanM, mulVec_diagonal]
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero, one_mul]
  | succ j => fin_cases j <;> exact mul_zero _

theorem span_axis (r x) : spanM r *ᵥ axis x = axis (spanM r *ᵥ x) := by
  rw [span_eq, span_eq]
  ext i
  fin_cases i
  · rfl
  · exact mul_neg _ _
  · rfl
  · exact mul_zero _

theorem span_rate (r l v x) : rate l v (spanM r *ᵥ x) * spanM r = spanM r * rate l v x := by
  rw [rate, rate, vecMulVec_mul, mul_vecMulVec, ← mulVec_transpose, transpose_span, span_dt,
    mulVec_add, mulVec_smul, mulVec_smul, span_dt, span_axis]

theorem span_kick (r l v x) : kick l v (spanM r *ᵥ x) * spanM r = spanM r * kick l v x := by
  rw [kick, kick, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, span_rate]

theorem span_screw (r) (s : Screw) (n) :
    s.jac (ktx s.T (r • n.val)) * spanM r = spanM r * s.jac (face s.T n) := by
  rw [s.jac_eq rfl, s.jac_face, ← span_face, Matrix.mul_assoc, span_kick, ← Matrix.mul_assoc,
    span_move, Matrix.mul_assoc]

def drag (J G : KMat 4 4) := Jᵀ * G * J

theorem drag_mul (J B G) : drag J (drag B G) = drag (B*J) G := by
  simp only [drag, transpose_mul, Matrix.mul_assoc]

theorem cut_drag (n G) : cut n G = drag (tang n) G := by rw [drag, transpose_tang]; rfl

theorem lining_drag (g T r n) :
    lining g T r n = drag (tang n) (drag (spanM r) (g (ktx T (r • n.val)))) :=
  cut_drag ..

theorem drag_smul (J) (c : K) (G) : drag J (c • G) = c • drag J G := by
  rw [drag, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem drag_integral {X : Type} (J) (μ : MeasureZ X) (F) :
    drag J (integralZ μ F) = ∫ᶻ x, drag J (F x) ∂μ :=
  map_integralZ μ F
    { toFun := drag J, map_smul' := drag_smul J
      map_add' := fun _ _ => by simp only [drag, Matrix.mul_add, Matrix.add_mul] }

/-- The readout already projects to tangential components. -/
theorem tang_readout (w g T i n) :
    drag (tang n) (readout w g T i n) = readout w g T i n := by
  rw [readout, drag_integral]
  simp only [drag_smul, lining_drag]
  apply integralZ_congr'
  intro _ _
  rw [drag_mul _ (tang n), tang_sq]

theorem readout_pull (s : Screw) (n)
    (h : ∀ r ∈ band w, g (ktx s.T (r • n.val)) =
      drag (s.jac (ktx s.T (r • n.val))) (g' (ktx s.t (r • (s.turn n).val)))) (i) :
    readout w g s.T i n = drag (s.jac (face s.T n)) (readout w g' s.t i (s.turn n)) := by
  rw [readout, readout, drag_integral]
  apply integralZ_congr'
  rw [boxZ_set_k, uIcc_of_le (by norm_num : (3:K) ≤ 4)]
  intro r hr
  rw [drag_smul]
  rcases le_total (3+mon w) r with a|a
  · rw [bead_stop a, zero_smul, zero_smul]
  have k : r ∈ band w := band_eq.symm ▸ ⟨hr.1, a⟩
  rw [lining_drag, lining_drag, h r k, drag_mul (spanM r), span_screw, ← drag_mul,
    drag_mul (tang n), s.jac_tang, ← drag_mul]

theorem Link.os_pull (l : Link w T g g' φ b f α) (ht : t ∈ disc 0 T) (i n) :
    os w g t i n =
      drag ((frameAt b f α t).jac (face t n)) (os w g' (f t) i (move b (α t) n)) := by
  apply readout_pull (frameAt b f α t) n (g := gauze w g) (g' := gauze w g')
  intro r hr
  let x := ktx t (r • n.val)
  have a := band_lane l.hw hr
  have e : srad x = r := by dsimp only [x]; rw [srad_tx, krad_ray (floor_pos l.hw.le a.1).le]
  have z := l.gauze_pull (x := x) ⟨ht, e.symm ▸ a.1⟩ (e.symm ▸ a.2)
  have u : Jac (swing b f α) x = (frameAt b f α t).jac x := l.jac b ht
  rw [gpull, u, swing_ray] at z
  exact z

/-! ## Applications -/

theorem Shift.link (h : Shift T f α) (hw : 0 < w) (hg : Booth w g T)
    (hg' : Booth w g' (f T)) (m : ∀ x ∈ tray T, x 0 ∈ disc 0 T →
      g x = gpull (swing b f α) g' x) :
    Link w T g g' (swing b f α) b f α :=
  ⟨h, hw, hg, hg', h.reg b hw, h.jac_high b hw, fun _ => h.swing_aisle b,
    fun _ _ => swing_face .., fun hx hc => m _ ⟨hc, (aisle_deck hx).1⟩ hx.1⟩

theorem dif_add (s t : K) : difZ (fun u => u+s) t 1 = 1 := by
  rw [(HasDifZ.id.add (.const s)).difZ, add_zero]

theorem shift_add (T s) : Shift T (fun u => u+s) (fun _ => 0) :=
  ⟨.add .id (.const s), .const _, fun _ => by rw [dif_add]; exact mem_disc_self,
    fun _ => by rw [(HasDifZ.const _).difZ]; exact High.zero⟩

theorem shift_id (T) : Shift T (fun u => u) (fun _ => 0) := by
  simpa only [add_zero] using shift_add T 0

theorem frameJac_const (b) (h : difZ f (x 0) 1 = 1) :
    (frameAt b f (fun _ => 0) (x 0)).jac x = moveM b 0 := by
  rw [Screw.jac_eq _ rfl, frameAt, h, (HasDifZ.const _).difZ, kick_one, Matrix.mul_one]

theorem Link.os_const (l : Link w T g g' φ false f (fun _ => 0))
    (h : difZ f T 1 = 1) :
    os w g T = os w g' (f T) := by
  funext i n
  have e := frameJac_const (x := face T n) false (f := f) h
  rw [face_zero] at e
  rw [l.os_pull mem_disc_self, e, moveM_zero, move_zero, drag, transpose_one, Matrix.one_mul,
    Matrix.mul_one]

theorem booth_shift (hw : 0 < w) {s} (hg : Booth w g' (T+s)) (hc : Booth w g T)
    (e : ∀ x ∈ tray T, g x = g' (shiftT s x)) :
    os w g T = os w g' (T+s) := by
  refine ((shift_add T s).link hw hc hg (b := false) ?_).os_const (dif_add ..)
  intro x hx ht
  rw [gpull, (shift_add T s).jac _ ht, frameJac_const _ (dif_add ..),
    swing, moveM_zero, one_mulVec, transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact e x hx

theorem booth_eq (hw : 0 < w) (hg : Booth w g T) (hg' : Booth w g' T)
    (e : EqOn g g' (tray T)) : os w g T = os w g' T := by
  simpa only [add_zero] using booth_shift hw (s := 0) (by rwa [add_zero]) hg
    (fun x hx => by rw [shiftT, add_zero, ktx_ksp]; exact e hx)

theorem booth_chart (hw : 0 < w) (hg' : Booth w g' T) (hg : Booth w g T)
    (hφ : RegularZ w φ (tray T))
    (near : ∃ p > w, ∀ x ∈ tray T, Price p (φ x - x))
    (edge : ∀ t ∈ spanTime T, ∀ n, φ (face t n) = face t n)
    (e : EqOn g (gpull φ g') (tray T)) :
    os w g T = os w g' T := by
  obtain ⟨p, hp, gp⟩ := near
  have k : Slip (kiosk T hw) (p-w) (fun _ => φ) := by
    refine ⟨sub_pos.mpr hp, kiosk_cell hw (fun _ _ => hφ.sub ⟨.id, fun _ _ => .id⟩) ?_
      (fun _ _ => .const _)⟩
    intro _ _ x hx
    change Price (w+_) _
    rw [add_sub_cancel]
    exact gp x hx
  refine Link.os_const (φ := φ) (f := fun t => t)
    ⟨shift_id T, hw, hg, hg', (k.reg 0).mono (fun _ => kiosk_in hw), ?_, ?_, ?_, ?_⟩ HasDifZ.id.difZ
  · intro x hx
    rw [moveM_zero]
    exact (k.jac_sub.price (kiosk_in hw hx)).high k.pos
  · exact fun _ hx => aisle_near hw hx (k.high (kiosk_in hw hx))
  · intro t ht n
    rw [move_zero, edge t (mem_disc.mp ht).price]
  · exact fun hx hc => e ⟨hc, (aisle_deck hx).1⟩

/-! ### Reflection -/

theorem swing_parity (x) : swing true (fun t => t) (fun _ => 0) x = parity x := by
  rw [swing, moveM_parity, parityM_mulVec, show x 0 = parity x 0 from rfl, ktx_ksp]

theorem chute_even (hw : 0 < w) (hg : Booth w g T) (e : EvenF g) (hx : x ∈ aisle w T) :
    chute w g (parity x) = parity (chute w g x) := by
  have l := (shift_id T).link hw hg hg (b := true) (by
    intro y hy ht
    have p := e y hy.1
    unfold EvenAt at p
    rw [gpull, (shift_id T).jac true ht, frameJac_const _ HasDifZ.id.difZ, moveM_parity,
      transpose_parityM, swing_parity, p, Matrix.mul_assoc,
      Matrix.mul_assoc _ parityM, parityM_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc, parityM_mul_self, Matrix.one_mul])
  change parity x + fade w 12 (srad (parity x)) • _ =
    parity (x + fade w 12 (srad x) • _)
  rw [srad_parity]
  rcases le_total (12*mon w) (srad x - 3) with a|a
  · simp only [fade_zero a, zero_smul, add_zero]
  · have n := l.target_push hx a
    rw [swing_parity, swing_parity] at n
    rw [← n]
    simp only [← parityM_mulVec, mulVec_add, mulVec_smul, mulVec_sub]

end Tram
end

/-! ## Angular tests, and passage to clock jets

Build the angle-dependent dual decal over the sphere. Any changes
of angular variables can be done on this test side, away from the
rough fields.
-/

section
namespace Tram

open ZoomCalc Set Filter Matrix Tile StageFloor AxK Kin Kin.Rock Kiosk Ext Cal
variable [Zoom]

abbrev TestFn := KS2 → KMat 4 4

def loomM (p q ψ : K) (n : KS2) := frame (0, p, q) n * rotM ψ

def decal (p q ψ : K) (τ : TestFn) (n : KS2) : KMat 4 4 :=
  loomM p q ψ n * τ (turn (-ψ) n) * (loomM p q ψ n)ᵀ

def sense (p q ψ : K) (τ : TestFn) (M : KS2 → KMat 4 4) : K :=
  ∫ᶻ n, EE.pair (decal p q ψ τ n) (M n) ∂kArea2

theorem tap_sense (w c τ i t ψ) :
    tap w c τ i t ψ = sense (c.2 t).2.1⁻¹ (-(c.2 t).2.2 / (c.2 t).2.1) ψ τ
      (os w c.1 t i) := by
  apply integralZ_congr'
  intro n _
  have e : KSph.toSph (ksp (rot (-ψ) (ktx 0 n.val))) = turn (-ψ) n :=
    KSph.toSph_val_self (turn (-ψ) n)
  dsimp only
  rw [e]; rfl

-- Uniform background assumptions on decal calculus.

set_option linter.unusedSectionVars false
variable [ArcTheory] [AxK.Theory] [KGeom]

section
variable {X X' : Type} [Reps X X'] {S : Tile X}
variable {τ : TestFn} {n : X → KS2} {p q ψ : X → K}

theorem cell_ksph (hn : S.Val n) : S.Cell 0 (fun x => (n x).val) where
  lifts := hn.lifts.ksph_val
  eq h := congrArg _ (hn.eq h)
  arc h := (hn.arc h).ksph_val
  price _ := (exactPrice_ksph_val _).price

theorem val_ksph (hn : S.Cell 0 (fun x => (n x).val)) : S.Val n where
  lifts := (liftsOn_toSph.comp hn.lifts (fun _ _ => (exactPrice_ksph_val _).ne_zero)).congr
    (fun _ _ => KSph.toSph_val_self _)
  eq h := Subtype.ext (hn.eq h)
  arc h := KSph.arc_iff.mpr (hn.arc h)

theorem val_turn (hr : S.Cell 0 (fun x => rotM (ψ x))) (hn : S.Val n) :
    S.Val (fun x => turn (ψ x) (n x)) :=
  val_ksph <| (((hr.mulVec (.ktx .zero (cell_ksph hn))).mono (by norm_num)).ksp).congr
    fun _ _ => by dsimp only; rw [rotM_mulVec]; rfl

theorem cell_test (h : GoodTest τ) (hn : S.Val n) : S.Cell 0 (fun x => τ (n x)) where
  lifts := hn.lifts.post (h.reg.lifts.mono subset_kThick)
  eq g := congrArg τ (hn.eq g)
  price _ := h.price _
  arc {p} g := h.reg.hol (n (p 0)) trivial (hn.arc g) (fun _ hz =>
    KSph.mem_kBall_iff.mpr (((cell_ksph hn).arc g).high_sub
      (fun _ _ => (exactPrice_ksph_val _).price) hz zero_mem_delta))

theorem cell_axis_face (hn : S.Val n) : S.Cell 0 (fun x => axis (face 0 (n x))) := by
  have c : S.Cell 0 (fun x => (3 : K) • (n x).val) :=
    ((Cell.const (v := 0) (by zprice [])).smul (cell_ksph hn)).mono (by rw [zero_add])
  apply Cell.pi
  intro i
  fin_cases i
  · exact .zero
  · exact (c.apply 1).neg
  · exact c.apply 0
  · exact .zero

theorem cell_frame (hn : S.Val n) (hp : S.Cell 0 p) (hq : S.Cell 0 q) :
    S.Cell 0 (fun x => frame (0, p x, q x) (n x)) := by
  have d : S.Cell 0 (fun _ => dt) := .const price_dt
  have k : S.Cell 0 (fun x => kick (p x) (q x) (face 0 (n x))) :=
    .add (.const Price.one) (((((hp.sub .one).smul d).add
      (hq.smul (cell_axis_face hn))).vecMulVec d).mono (by norm_num))
  simp only [frame_eq_kick _ _ 0]
  exact (k.matMul (cell_tang (cell_ksph hn))).mono (by norm_num)

theorem cell_decal (h : GoodTest τ) (hn : S.Val n) (hp : S.Cell 0 p) (hq : S.Cell 0 q)
    (hr : S.Cell 0 (fun x => rotM (ψ x))) :
    S.Cell 0 (fun x => decal (p x) (q x) (ψ x) τ (n x)) := by
  have u := cell_test h (val_turn (ψ := fun x => -ψ x)
    (hr.transpose.congr (fun _ _ => transpose_rotM _)) hn)
  have m := (cell_frame hn hp hq).matMul hr
  exact ((m.matMul u).matMul m.transpose).mono (by norm_num)

theorem cell_pair {M N : X → KMat 4 4} {u v} (a : S.Cell u M) (b : S.Cell v N) :
    S.Cell (u+v) (fun x => EE.pair (M x) (N x)) :=
  .sum_all fun i => .sum_all fun j => (a.entry i j).mul (b.entry i j)

abbrev sky := frozen kArea2.set

theorem cell_sense [KAreaRender] [GenericTheory] [IntegrationTheory]
    {M : X → TestFn} {v} (h : GoodTest τ) (hp : S.Cell 0 p) (hq : S.Cell 0 q)
    (hr : S.Cell 0 (fun x => rotM (ψ x)))
    (hm : (S.prod sky).Cell v (fun x => M x.1 x.2)) :
    S.Cell v (fun x => sense (p x) (q x) (ψ x) τ (M x)) :=
  let d : sky.Val (fun n => n) := .frozen .id
  let c := cell_decal h (d.comp .snd) (hp.comp .fst) (hq.comp .fst) (hr.comp .fst)
  ((cell_pair c hm).integral₀ (exactPrice_mass_kArea 2).price).mono (by rw [zero_add])

end

variable [KAreaRender] [KAreaSym] [KCartDiff] [GenericTheory] [IntegrationTheory]
  [SS.ToolsTheory] [ElemTheory] [KShellTheory] [KSeeGeometry]
variable {w : ℝ} {T t ψ : K} {c : Pair} {τ : TestFn} {i : Fin 2}

theorem os_cost (hw : 0 < w) {g} (hg : Booth w g T) (ht : t ∈ spanTime T) (i n) :
    Price (-2*w) (os w g t i n) :=
  let ⟨_, a⟩ := booth_line hw hg
  by
    have p := (a.cell_os i).price (kiosk_at hw (tray_subset (tray_face ht n)))
    rwa [ptr_face] at p

private theorem os_local (hw : 0 < w) {F : K → TestFn}
    (d : RegularZ w (fun p : K × KS2 => F p.1 p.2) (spanTime T ×ˢ univ))
    (cost : ∀ u ∈ spanTime T, ∀ n, Price (-2*w) (F u n)) (ht : t ∈ spanTime T)
    {r} (hr : w ≤ r) (ψ : K) :
    ((analytic (disc r (t, ψ))).prod sky).Cell (-2*w) (fun x => F x.1.1 x.2) := by
  have m {x : K × K} (hx : x ∈ disc r (t, ψ)) : x.1 ∈ disc w t :=
    (mem_disc.mp hx).fst.mono hr
  have s {x : K × K} (hx : x ∈ disc r (t, ψ)) : x.1 ∈ spanTime T :=
    (((mem_disc.mp hx).fst.mono (hw.le.trans hr)).price).sub_trans ht
  exact {
    lifts := d.lifts.comp (U := ((analytic (disc r (t, ψ))).prod sky).dom)
      (f := fun x => (x.1.1, x.2)) (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ h => subset_kThick ⟨s h.1, trivial⟩)
    eq := fun h => by rw [h.1.2.2, h.2.2.2]
    price := fun h => cost _ (s h.1) _
    arc := by
      rintro p ⟨⟨hp, b⟩, n, _, e⟩
      refine (d.hol (t, n) ⟨ht, trivial⟩ (hp.fst.pair (.const n))
        (fun _ hz => by rw [kBall_prod]; exact ⟨m (b hz), mem_kBall⟩)).congr fun z _ => ?_
      exact congrArg (F (p z).1.1) (congrFun e z).symm
  }

private theorem hol_tap (hw : 0 < w) (hg : Booth w c.1 T) (ht : t ∈ spanTime T)
    (hτ : GoodTest τ) (ha : HolAt (fun x => (c.2 x).2) t)
    (ne : (c.2 t).2.1 ≠ 0)
    (pv : Price 0 ((c.2 t).2.1⁻¹, -(c.2 t).2.2 / (c.2 t).2.1)) :
    HolAt (Function.uncurry (tap w c τ i)) (t, ψ) := by
  let p (x : K × K) := (c.2 x.1).2.1⁻¹
  let q (x : K × K) := -(c.2 x.1).2.2 / (c.2 x.1).2.1
  let M (x : K × K) := (p x, q x, rotM x.2)
  have a := (HolAt.id (x := (t, ψ))).fst.thenAtR ha
  have h : HolAt M (t, ψ) :=
    (a.fst.inv ne).pair ((a.snd.neg.div a.fst ne).pair
      (HolAt.id.snd.thenAtR ⟨_, hol_rotM _⟩))
  have b : Price 0 (M (t, ψ)) :=
    pv.fst.pair (pv.snd.pair (price_rotM ψ))
  have c0 := h.contAtZ.tendsto (disc_mem_nhdsZ 0)
  obtain ⟨r, hr⟩ := mem_nhdsZ.mp c0
  obtain ⟨s, hs⟩ := h
  let d := max w (max r s)
  have m : Hol M (disc d (t, ψ)) := hs.mono (disc_anti (le_max_of_le_right (le_max_right ..)))
  have mc : (analytic (disc d (t, ψ))).Cell 0 M := {
    lifts := m.lifts_disc
    eq := fun k => congrArg M k.2.2
    arc := fun k => m k.1 k.2
    price := by
      intro x hx
      have g : M x ∈ disc 0 (M (t, ψ)) :=
        hr (disc_anti (le_max_of_le_right (le_max_left ..)) hx)
      simpa using (mem_disc.mp g).price.add b
  }
  have k := cell_sense hτ (p := p) (q := q) (ψ := Prod.snd) mc.fst mc.snd.fst mc.snd.snd
    (M := fun x => os w c.1 x.1 i)
    (os_local hw (F := fun u => os w c.1 u i) (booth_regular_os hw hg i)
      (fun _ h => os_cost hw hg h i) ht (le_max_left ..) ψ)
  unfold Function.uncurry
  simp only [tap_sense]
  exact ⟨_, k.toVal.hol⟩

/-! ## Clock derivative -/

def tempo (a : Dials) (t : K) := ((a t).2.1⁻¹, -(a t).2.2 / (a t).2.1)

theorem sift_eq {u : K → K → K} (a : Dials) (h : HolAt (Function.uncurry u) (t, ψ)) :
    sift a u t ψ = difZ (Function.uncurry u) (t, ψ) (tempo a t) := by
  have s : difZ (fun r => u r ψ) t 1 = difZ (Function.uncurry u) (t, ψ) (1, 0) :=
    (((HasDifZ.id (x := t) (v := 1)).pair (.const ψ)).comp h).difZ
  have v : difZ (u t) ψ 1 = difZ (Function.uncurry u) (t, ψ) (0, 1) :=
    (((HasDifZ.const t).pair (HasDifZ.id (x := ψ) (v := 1))).comp h).difZ
  have d : tempo a t =
      (a t).2.1⁻¹ • ((1, 0) - (a t).2.2 • ((0, 1) : K × K)) := by
    simp [tempo, Prod.smul_mk, div_eq_mul_inv, mul_comm]
  rw [sift, s, v, d, h.difZ_dir_smul, h.difZ_dir_sub, h.difZ_dir_smul,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_comm _ _⁻¹]

theorem hol_sift {a} (ha : HolAt (tempo a) t) {u} (hu : HolAt (Function.uncurry u) (t, ψ)) :
    HolAt (Function.uncurry (sift a u)) (t, ψ) :=
  let j := HolAt.id (x := (t, ψ))
  ((j.pair (j.fst.thenAtR ha)).thenAtR (hu.holAt_difZ _)).congr
    (hu.eventually.mono fun _ h => (sift_eq a h).symm)

theorem hol_sifts {a} (ha : HolAt (tempo a) t) {u} (hu : HolAt (Function.uncurry u) (t, ψ))
    (n : ℕ) :
    HolAt (Function.uncurry ((sift a)^[n] u)) (t, ψ) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact hol_sift ha ih

theorem chain_sift {f α : K → K} {a : Dials} {z : K → K} {u : K → K → K}
    (d : ∀ t ∈ disc 0 T, HasDifZ (fun r => (f r, α r)) t 1 (tempo a (f t)))
    (h : ∀ t ∈ disc 0 T, HolAt (tempo a) (f t))
    (hu : ∀ t ∈ disc 0 T, HolAt (Function.uncurry u) (f t, α t))
    (e : ∀ t ∈ disc 0 T, z t = u (f t) (α t)) (n : ℕ) (ht : t ∈ disc 0 T) :
    iterZ n z t (fun _ => 1) = (sift a)^[n] u (f t) (α t) := by
  induction n generalizing t with
  | zero => exact e t ht
  | succ n ih =>
    have k := hol_sifts (h t ht) (hu t ht) n
    rw [iterZ_succ, Function.iterate_succ_apply', sift_eq a k]
    exact (((d t ht).comp k).congr
      ⟨0, fun _ hg => (ih (disc_subset ht hg)).symm⟩).difZ

theorem pair_drag (a g J) : EE.pair a (drag J g) = EE.pair (J*a*Jᵀ) g := by
  rw [EE.pair_eq_trace, EE.pair_eq_trace, drag, transpose_mul, transpose_mul,
    transpose_transpose, Matrix.mul_assoc J, trace_mul_comm J, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

theorem loom_screw (s : Screw) (hs : s.b = false) (n) :
    loomM s.lapse s.spin s.φ (s.turn n) = tang (s.turn n) * s.jac (face s.T n) := by
  rw [loomM, frame_eq_kick _ _ s.T, kick_tang, Matrix.mul_assoc, s.jac_face,
    moveM_kick, moveM_face]
  simp only [Screw.turn, hs]
  rfl

/-- Whitening the angular integral at one time. -/
theorem sense_norm (s : Screw) (hs : s.b = false) {M N : TestFn}
    (tau : Lifts τ) (m : Lifts M)
    (tan : ∀ n, drag (tang n) (N n) = N n)
    (h : ∀ n, M n = drag (s.jac (face s.T n)) (N (s.turn n))) :
    (∫ᶻ n, EE.pair (τ n) (M n) ∂kArea2) = sense s.lapse s.spin s.φ τ N := by
  have l : Lifts (fun n => EE.pair (τ n) (M n)) :=
    .sum fun i _ => .sum fun j _ => (tau.entry i j).mul (m.entry i j)
  have k n : EE.pair (τ n) (M n) =
      EE.pair (decal s.lapse s.spin s.φ τ (s.turn n)) (N (s.turn n)) := by
    rw [decal, ← pair_drag, loom_screw s hs, ← drag_mul, tan, ← h]
    have e := move_neg_move s.b s.φ n
    rw [Screw.turn, hs]
    rw [hs] at e
    exact congrArg (fun n' => EE.pair (τ n') (M n)) e.symm
  rw [← kArea_move s.b (-s.φ) l]
  apply integralZ_congr'
  intro n _
  rw [k, Screw.turn, move_move_neg]

theorem booth_trace (hw : 0 < w) {r : Reader} {f α : K → K} {g : Inn}
    (rt : ∀ k, GoodTest (r.test k))
    (white : Whitening c.2 T f α)
    (rates : Hol (fun t => (c.2 t).2) (disc 0 (f T)))
    (hc : Booth w c.1 (f T)) (hg : Booth w g T)
    (e : ∀ x ∈ tray T, x 0 ∈ disc 0 T → g x = gpull (spinTime f α) c.1 x) :
    traceJets w r g T = rawJets w r c (f T) (α T) := by
  have s : Shift T f α :=
    ⟨white.hol.fst, white.hol.snd, fun h => (white.rates _ h).fst, fun h => (white.rates _ h).snd⟩
  have sw : swing false f α = spinTime f α := by
    funext x
    rw [swing, moveM_act]; rfl
  have l := s.link (b := false) hw hg hc (by rwa [sw])
  have ne t (ht : t ∈ disc 0 T) : (c.2 (f t)).2.1 ≠ 0 := by
    have h := s.rate ht
    rw [white.lapse t ht] at h
    intro z
    rw [z, _root_.inv_zero] at h
    zprice [h]
  funext j i k
  apply chain_sift (f := f) (α := α) (T := T) _ _ _ _ _ mem_disc_self
  · intro t ht
    rw [tempo, ← white.lapse t ht, ← white.spin t ht]
    exact ((s.time.at_disc ht).hasDifZ 1).pair ((s.spin.at_disc ht).hasDifZ 1)
  · intro t ht
    have h := rates.at_disc (s.high_time' ht)
    exact (h.fst.inv (ne t ht)).pair (h.snd.neg.div h.fst (ne t ht))
  · intro t ht
    have p := s.high_time' ht
    apply hol_tap hw hc p.price (rt k) (rates.at_disc p) (ne t ht)
    rw [← white.lapse t ht, ← white.spin t ht]
    exact (show Price 0 (difZ f t 1) by zprice [s.rate ht]).pair (s.speed ht).price
  · intro t ht
    rw [tap_sense, ← white.lapse t ht, ← white.spin t ht]
    apply sense_norm (frameAt false f α t) rfl ((rt k).reg.lifts.mono subset_kThick) _
      (fun n => tang_readout w (gauze w c.1) (f t) i n)
      (l.os_pull ht i)
    have j := (booth_regular_os hw hg i).lifts.comp (U := univ) ((LiftsOn.const t).pair .id)
      (fun _ _ => subset_kThick ⟨(mem_disc.mp ht).price, trivial⟩)
    exact j

end Tram
end

section

open Tram ZoomCalc

theorem makeGaussTheory [KmanTheory] [AxK.Theory] [SS.ToolsTheory] [GenericTheory]
    [IntegrationTheory] [ArcTheory] [ElemTheory] [KBridgeTheory] [KShellTheory] :
    GaussTheory where
  gaussLocal hw := {
    regular_os := booth_regular_os hw
    price_os := booth_price_os hw
    eq_os := booth_eq hw
    arc_os := booth_arc_os hw
    shift_os := booth_shift hw
    boundary_os := booth_boundary hw
    chart_os := booth_chart hw
    arc_wallObs := booth_arc_wall hw
    trace_eq := booth_trace hw
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.makeGaussTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
