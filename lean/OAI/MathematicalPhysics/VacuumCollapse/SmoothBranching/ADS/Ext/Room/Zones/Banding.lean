module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Mantel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Spoke
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Opening band motion

Geometry of the last short sweep for the opening shoulder correction.
Rotation invariance and access to the crown height by unit directions;
polar fee and zone stability; transition masks; chords and the
sweep layout. Also masks for the stationary solve, covering chambers.
See `bandTheory` (and the statement and terminology in
`Band`), `Mantel` and `mantelTheory`.

Key to the sweep proof:

* The two controls `lo` and `hi` measure score relative to a fixed
  and a varying thickness respectively. While their magnitudes may
  be unbounded, in the relevant layers *both* controls have stable
  motion at the frame pace. One can use a single criterion for this:
  `Drift`, with depth displacement small even on dividing by σ.
  In particular, for the crown height divided by σ one only pays
  the cheaper angular width (`Drift.z_fine`); this lets us take the
  polar rate much cheaper than the spin price.
* Thus the hot layers are stable (`Drift.layer`); and the masks
  are regular on the needed probes (`arc_take`).
* `chord`: run outward to the inlet at score `hi = 4`, or stay
  if already there or beyond. Use this for strip paths (in the
  upward cones); for reachability, *translate by the same radial
  amount* when moving the endpoint on a probe (`probe_slide`,
  `reach_probe`). This works because both controls are stable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped D.Geo.Shore

section
namespace Band

open Ultra ZoomCalc

open Radial hiding Loc radius ray
open AxK
open scoped Matrix

/-! ## Axial action -/

section
variable [Zoom] [AxK.Theory]

private theorem rotate_zero (x : Point) : ∃ z, rot z x 1 = 0 := by
  rcases (cylrad_nonneg x).eq_or_lt with h | h
  · refine ⟨0, ?_⟩
    have e := cylrad_sq x
    rw [← h, zero_pow two_ne_zero] at e
    rw [rot_zero]
    exact sq_eq_zero_iff.mp
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e.symm).1
  obtain ⟨q, _, rfl⟩ := exists_polar h
  refine ⟨K.pi/2 - q 1, ?_⟩
  rw [← polar_shiftZ, polar_eq, vec4_1]
  simp [AxK.shiftZ]

omit [AxK.Theory] in
theorem sdir_dom {x : Point} (h : 0 < srad x) : sdir x ∈ heightDom := by
  change High 0 _
  rw [dir_dot h, sub_self]; exact High.zero

end

variable [Request] [Design] [Block]
variable {b : Band}

structure Spin (b : Band) (x y : Point) (O : KMat 4 4) : Prop where
  rad : srad y = srad x
  dir : ray y = O *ᵥ ray x
  pole : sdir y 2 ^ 2 = sdir x 2 ^ 2
  ht : b.height (sdir y) = b.height (sdir x)

namespace Spin

variable {x y : Point} {O : KMat 4 4}

theorem z (h : b.Spin x y O) : b.z y = b.z x := by
  unfold Band.z; rw [h.rad, h.ht]

theorem cut (h : b.Spin x y O) : b.cut y = b.cut x := by
  unfold Band.cut; rw [h.rad, h.z]

theorem turns {h : Turn} {x : Pin} (t t') (w : b.Spin x.2 (h.act x).2 h.O) :
    b.Turns t t' h x := by
  have e : b.rho (h.act x).2 = b.rho x.2 := by unfold rho u; rw [w.pole]
  have r : radius (h.act x).2 = radius x.2 := w.rad
  refine ⟨?_, ?_, w.dir, w.z, e, w.cut⟩ <;> simp only [pattern, shutter, r, w.z, e]

theorem refl (b : Band) (x : Point) : b.Spin x x 1 :=
  ⟨rfl, (Matrix.one_mulVec _).symm, rfl, rfl⟩

variable [AxK.Theory]

theorem time (h : b.Spin x y O) (t : K) : b.Spin x (shiftT t y) O := by
  have e : sdir (shiftT t y) = sdir y := by simp only [sdir, srad_shiftT, ksp_shiftT]
  exact ⟨(srad_shiftT _ _).trans h.rad,
    Eq.trans (by rw [ray_eq, dr_shiftT]) h.dir, by rw [e, h.pole], by rw [e, h.ht]⟩

omit [AxK.Theory] in
private theorem dir_zero (h : srad x = 0) : sdir x = 0 := by simp [sdir, h]

theorem rotate (hb : b.OK) (t : K) (x : Point) : b.Spin x (rot t x) (rotM t) := by
  refine ⟨srad_rot _ _, by rw [ray_eq, dr_rot, rotM_mulVec], ?_, ?_⟩
  · simp only [sdir, srad_rot, Pi.smul_apply]; rfl
  rcases (srad_nonneg x).eq_or_lt with h | h
  · rw [dir_zero ((srad_rot _ _).trans h.symm), dir_zero h.symm]
  obtain ⟨_, c⟩ := hb.crown
  rw [← ray_ksp, ray_eq, dr_rot]
  exact c.spin _ (sdir_dom h) _

private theorem reverse_height (hb : b.OK) (h1 : x 1 = 0) :
    b.height (sdir (AxK.rev x)) = b.height (sdir x) := by
  rcases (srad_nonneg x).eq_or_lt with h | h
  · rw [dir_zero ((srad_rev _).trans h.symm), dir_zero h.symm]
  have e : ksp (AxK.rev x) = -ksp x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change x 1 = -x 1; rw [h1, neg_zero]
    · fin_cases j <;> rfl
  have es : sdir (AxK.rev x) = -sdir x := by
    unfold sdir; rw [e, srad_rev, smul_neg]
  obtain ⟨_, c⟩ := hb.crown
  rw [es]; exact c.even _ (sdir_dom h)

theorem reverse (hb : b.OK) (x : Point) : b.Spin x (AxK.rev x) revM := by
  refine ⟨srad_rev _, by rw [ray_eq, dr_rev, revM_mulVec], ?_, ?_⟩
  · simp only [sdir, srad_rev, Pi.smul_apply, smul_eq_mul]
    change ((srad x)⁻¹ * - x 3)^2 = ((srad x)⁻¹ * x 3)^2
    rw [mul_neg, neg_sq]
  obtain ⟨z, h⟩ := rotate_zero x
  simpa only [rev_rot, (rotate hb (-z) _).ht, (rotate hb z _).ht] using reverse_height hb h

theorem ax (hb : b.OK) {h : Turn} (w : axial h.O) (x : Pin) :
    b.Spin x.2 (h.act x).2 h.O := by
  have r : b.Spin x.2 (h.O *ᵥ x.2) h.O := by
    rcases w with e|e|⟨z, e⟩ <;> rw [e]
    · rw [Matrix.one_mulVec]; exact refl ..
    · rw [revM_mulVec]; exact reverse hb _
    · rw [rotM_mulVec]; exact rotate hb _ _
  have i := r.time (h.time x.1)
  have e (t : K) : t • (Pi.single 0 1 : Point) = Pi.single 0 t := by
    funext j
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split; exact mul_one _; exact mul_zero _
  rw [shiftT_eq_add_smul, dt_eq, e] at i
  exact i

end Spin

/-! ## Band arithmetic -/

theorem sigPos : 0 < σ := mon_pos _
theorem bPos : 0 < B := mon_pos _
theorem bSmall : High 0 B := by zprice []

theorem rate_bounds (b : Band) (x : Point) :
    s 295 ≤ b.rate x ∧ b.rate x + 100000 * fee ≤ b.len x ∧
      b.rate x + T.sVal ≤ cost := by
  unfold rate len
  split <;> price []

variable {x y : Point}

theorem rate_nonneg (b : Band) (x : Point) : 0 ≤ b.rate x :=
  le_trans (by price []) (rate_bounds b x).1

theorem rho_mem (b : Band) (x : Point) : b.rho x ∈ Set.Icc B 0.6 := by
  let a := (0.605^2 - b.u x)*500
  change B ≤ B + K.smoothTransition a / 2 ∧ B + K.smoothTransition a / 2 ≤ 0.6
  have hb : B ≤ 0.1 := by zprice +sign []
  kshore [hb, K.smoothTransition.nonneg a, K.smoothTransition.le_one a]

theorem rho_off (h : ¬ b.polar x) : b.rho x = B := by
  rw [rho, K.smoothTransition.zero_of_nonpos, zero_div, add_zero]
  unfold polar at h
  rw [capped.lap_iff] at h
  kshore [h]

theorem rho_pos (b : Band) (x : Point) : 0 < b.rho x :=
  bPos.trans_le (b.rho_mem x).1

theorem rho_price (b : Band) (x : Point) : Price 0 (b.rho x) := by
  zprice +sign [b.rho_pos x, (b.rho_mem x).2]

theorem rho_low (b : Band) (x : Point) : Low (s 268) (b.rho x) := by
  zprice +sign [(b.rho_mem x).1, bPos]

variable {X Y : Pin} {t t' width : ℝ}

theorem shell.belt (h : shell x) : 2.6 ≤ srad x ∧ srad x ≤ 3.4 := by
  unfold shell at h; kshore [h]

theorem shell.round (h : shell x) : ExactPrice 0 (srad x) :=
  round_bounds (by kshore [h.belt]) (by kshore [h.belt])

theorem shell.shutter (h : shell x) : shutter x = 1 :=
  shutter_one (by unfold shell at h; kshore [h])

def lo (b : Band) (x : Point) := b.z x / B
def hi (b : Band) (x : Point) := b.z x / b.rho x

theorem layer_iff : x ∈ b.layer t ↔ shell x ∧
    capped (- b.lo x) (5-t) ∧ capped (b.hi x) 5 := Iff.rfl
theorem cold_iff : X ∈ b.cold t ↔ ¬ shell X.2 ∨
    capped (b.lo X.2) (-6) ∨ capped (- b.hi X.2) (-1-t) := Iff.rfl

theorem hi_mul (b : Band) (x : Point) : b.hi x * b.rho x = b.z x :=
  div_mul_cancel₀ _ (b.rho_pos _).ne'

/-- Bounded region between the `lo` and `hi` faces. -/
def tight (b : Band) (x : Point) : Prop := -8 ≤ b.lo x ∧ b.hi x ≤ 8

theorem tight.hi_price (h : b.tight x) : Price 0 (b.hi x) := by
  have l : -8 * B ≤ b.z x := (le_div_iff₀ bPos).mp h.1
  have l' : -8 ≤ b.hi x :=
    (le_div_iff₀ (b.rho_pos x)).mpr (by kshore [l, (b.rho_mem x).1])
  zprice +sign [l', h.2]

theorem tight.price (h : b.tight x) : Price 0 (b.z x) := by
  rw [← b.hi_mul x]
  exact price_mul h.hi_price (b.rho_price x)

theorem tight_layer (ht : 0 ≤ t) (hx : x ∈ b.layer t) : b.tight x := by
  obtain ⟨_, l, r⟩ := layer_iff.mp hx
  unfold tight; kshore [l.lap, r.lap, ht]

theorem tight_warm (ht : t ≤ 1) (hx : X ∉ b.cold t) : b.tight X.2 := by
  rw [cold_iff, capped.lap_iff, capped.lap_iff] at hx
  push Not at hx
  unfold tight; kshore [ht, hx.2]

theorem shell_of_price (hb : b.OK) (hx : 0 < srad x) (hp : Price 0 (b.z x)) :
    shell x := by
  obtain ⟨_, c⟩ := hb.crown
  rw [shell, show srad x - 3 = b.z x * σ + b.height (sdir x) by
    rw [z, div_mul_cancel₀ _ sigPos.ne', sub_add_cancel]]
  zprice +sign [hp, c.price _ (sdir_dom hx)]

theorem fine_pace [AxK.Theory] (b : Band) (x : Point) (h : High cost (Y-X)) :
    (b.frame x).pace X Y :=
  Frame.pace.fine (p := T.sVal) (by price []) (show Low _ σ by zprice [])
    (b.rate_bounds x).2.2 h

/-! ## Stability under the frame pace -/

section
variable [AxK.Theory]

theorem price_sdir (x : Point) : Price 0 (sdir x) := by
  rw [← ray_ksp]; exact (price_ray x).ksp

variable [ArcTheory]

/-- Even coarser angular velocity is enough for stability of the masks.
The important point is that the height has been paid for at the cheaper
width in the angular variable. -/
structure Drift (x y : Point) : Prop where
  start : ExactPrice 0 (srad x)
  round : ExactPrice 0 (srad y)
  angle : High (s 295) (ray y - ray x)
  depth : High (s 295) ((srad y - srad x)/σ)

theorem drift (hr : ExactPrice 0 (srad X.2)) (h : (b.frame x).pace X Y) :
    Drift X.2 Y.2 := by
  have le : (s 295 : ℝ) ≤ (b.frame x).T := (b.rate_bounds x).1
  have d : High (s 295) (Y.2-X.2) := (h.1.mono le).snd
  exact ⟨hr, round_disc hr (d.mono (by price [])),
    ray_high hr.low (by price []) d, h.2.mono le⟩

theorem drift_fine (b : Band) (hr : ExactPrice 0 (srad x)) (h : High cost (y-x)) :
    Drift x y :=
  drift (X := (0, x)) hr (fine_pace b x (high_pin h 0))

end

abbrev slack : ℝ := s 272

theorem dir_high {q} (h : High q (ray y - ray x)) :
    High q (sdir y - sdir x) := by
  rw [← ray_ksp, ← ray_ksp, ← ksp_sub]
  exact h.ksp

section
variable [AxK.Theory] (hb : b.OK)
include hb

omit hb in
theorem u_fine {p q r : ℝ} (hp : Low p b.p) (h : High q (ray y - ray x))
    (le : r ≤ q - 2*p) : High r (b.u y - b.u x) := by
  have d : High q (sdir y 2 - sdir x 2) := (dir_high h).apply 2
  rw [u, u, ← sub_div,
    show 1 - sdir y 2 ^ 2 - (1 - sdir x 2 ^ 2) =
      -(sdir y 2 + sdir x 2) * (sdir y 2 - sdir x 2) by ring]
  zprice [d, price_sdir x, price_sdir y, hp, le]

theorem u_high (h : High (s 295) (ray y - ray x)) :
    High slack (b.u y - b.u x) :=
  u_fine hb.low h (by price [])

theorem angular (h : High (s 295) (ray y - ray x)) :
    b.frame y = b.frame x ∧ b.len y = b.len x := by
  have e : b.polar x ↔ b.polar y :=
    capped_high_iff ((u_high hb h).mono (by price []))
  by_cases k : b.polar x
  · simp [frame, rate, len, k, e.mp k]
  · simp [frame, rate, len, k, e.not.mp k]

namespace Drift
variable [ArcTheory]

theorem z_fine (hr : ExactPrice 0 (srad x))
    (angle : High (s 295) (ray y - ray x)) {r : ℝ}
    (depth : High r ((srad y-srad x)/σ)) (le : r ≤ slack) : High r (b.z y - b.z x) := by
  obtain ⟨_, c⟩ := hb.crown
  have hx := round_pos hr.low
  have hol := c.reg.hol _ (sdir_dom hx)
  have pay n (hn : High (s 271) (n - sdir x)) : Price T.sVal (b.height n) := by
    apply c.price; change High 0 (n ⬝ᵥ n - 1)
    rw [← dir_dot hx, show n ⬝ᵥ n - sdir x ⬝ᵥ sdir x =
      (n - sdir x) ⬝ᵥ n + sdir x ⬝ᵥ (n - sdir x) by
        rw [sub_dotProduct, dotProduct_sub, sub_add_sub_cancel]]
    zprice [price_sdir x, hn]
  have a := dir_high angle
  have step := hol.high_sub_disc pay (a.mono (by price [])) mem_disc_self a
  rw [z, z, ← sub_div, sub_sub_sub_comm, sub_sub_sub_cancel_right, sub_div]
  zprice [depth, step, le]

theorem z_high (d : Drift x y) : High slack (b.z y - b.z x) :=
  z_fine hb d.start d.angle (d.depth.mono (by price [])) le_rfl

theorem lo_high (d : Drift x y) : High 0 (b.lo y - b.lo x) := by
  rw [lo, lo, ← sub_div]
  zprice [d.z_high hb]

theorem shell (d : Drift x y) (h : b.tight x) : shell y :=
  shell_of_price hb (round_pos d.round.low) (by zprice [h.price, d.z_high hb])

variable [ElemTheory]

theorem rho_high (d : Drift x y) : High slack (b.rho y - b.rho x) := by
  let a w := (0.605^2 - b.u w)*500
  have ha : High slack (a y - a x) := by
    rw [show a y - a x = -((b.u y - b.u x)*500) by dsimp [a]; ring]
    zprice [u_high hb d.angle]
  have h := (hol_smoothTransition (a x)).high_sub_disc
    (fun _ _ => Price.smoothTransition _) (ha.mono (by price [])) mem_disc_self ha
  change High slack (B + K.smoothTransition (a y)/2 - (B + K.smoothTransition (a x)/2))
  rw [add_sub_add_left_eq_sub, ← sub_div]
  zprice [h]

theorem hi_high (d : Drift x y) (h : b.tight x) : High 0 (b.hi y - b.hi x) := by
  have e : b.hi y - b.hi x =
      ((b.z y-b.z x) - b.hi x * (b.rho y-b.rho x)) / b.rho y := by
    rw [eq_div_iff (b.rho_pos _).ne', sub_mul, b.hi_mul, mul_sub, b.hi_mul]
    abel
  rw [e]
  zprice [d.z_high hb, d.rho_high hb, b.rho_low y, h.hi_price]

theorem layer (d : Drift x y) (ht : 0 ≤ t) (h : x ∈ b.layer t) : y ∈ b.layer t := by
  have k := tight_layer ht h
  obtain ⟨_, l, r⟩ := layer_iff.mp h
  exact layer_iff.mpr ⟨d.shell hb k, l.high (by rw [neg_sub_neg]; exact high_rev (d.lo_high hb)),
    r.high (d.hi_high hb k)⟩

end Drift
end

section
variable [AxK.Theory] [ArcTheory] [ElemTheory]

theorem pack (hb : b.OK) (ht : 0 ≤ t) :
    Pack (b.zone t) (fun X => (b.frame X.2).pace X) cost where
  stay hx h := (drift hx.1.round h).layer hb ht hx
  symm hx h := by
    rw [(angular hb (drift hx.1.round h).angle).1]; exact h.symm
  trans hx h g := by
    rw [(angular hb (drift hx.1.round h).angle).1] at g
    exact h.trans g
  fine _ h := fine_pace _ _ h

theorem cold_stable (hb : b.OK) (ht : t ≤ 1) (hx : X ∈ b.cold t) :
    disc cost X ⊆ b.cold t := by
  intro Y hy; by_contra c
  have k := tight_warm ht c
  rw [cold_iff] at hx c
  push Not at c
  have d := drift_fine b c.1.round (high_rev ((mem_disc.mp hy).snd))
  rcases hx with h|h|h
  · exact h (d.shell hb k)
  · exact c.2.1 (h.high (high_rev (d.lo_high hb)))
  · exact c.2.2 (h.high (by rw [neg_sub_neg]; exact d.hi_high hb k))

end

/-! ## Chords -/

theorem slid_rho {d} (h : StepTo x d) (b : Band) : b.rho (slid x d) = b.rho x := by
  simp only [rho, u, h.dir]

theorem slid_z {d} (h : StepTo x d) (b : Band) : b.z (slid x d) = b.z x + d/σ := by
  rw [z, z, h.rad, h.dir]; ring

theorem slid_hi_ge {d} (h : StepTo x d) (b : Band) (hd : 0 ≤ d) :
    b.hi x ≤ b.hi (slid x d) := by
  rw [hi, hi, slid_rho h, slid_z h]
  gcongr
  · exact (b.rho_pos _).le
  · exact le_add_of_nonneg_right (div_nonneg hd sigPos.le)

structure Chord (b : Band) (t : ℝ) (x : Point) (r : K) : Prop where
  nonneg : 0 ≤ r
  price : Price (b.len x) r
  inlet : capped (- b.hi (slid x r)) (-4)
  path : ∀ u ∈ spanZ, slid x (u*r) ∈ b.layer t

theorem len_pos (b : Band) (x : Point) : 0 < b.len x := by
  unfold len; split <;> price []

theorem Chord.small {r} (h : b.Chord t x r) : High 0 r :=
  h.price.high (b.len_pos _)

theorem Chord.end_mem {r} (h : b.Chord t x r) : slid x r ∈ b.layer t := by
  simpa only [one_mul] using h.path 1 span_one

theorem chord [AxK.Theory] (hb : b.OK) (ht : 0 ≤ t) (hx : x ∈ b.layer t) :
    ∃ r, b.Chord t x r := by
  rcases le_total 4 (b.hi x) with w|w
  · refine ⟨0, le_rfl, Price.zero, ?_, ?_⟩
    · rw [slid_zero, capped.lap_iff]; kshore [w]
    · intro u hu; rwa [mul_zero, slid_zero]
  have k := tight_layer ht hx
  let g := 4 - b.hi x
  let r := σ * b.rho x * g
  have gp : Price 0 g := by unfold g; zprice [k.hi_price]
  have ge : 0 ≤ g := sub_nonneg.mpr w
  have re : 0 ≤ r := mul_nonneg (mul_nonneg sigPos.le (b.rho_pos _).le) ge
  have len : Price (b.len x) r := by
    unfold len r; split
    · zprice [b.rho_price x, gp]
    · rename_i n; rw [rho_off n]; zprice [gp]
  have src := round_pos hx.1.round.low
  have mv u (hu : u ∈ spanZ) : StepTo x (u*r) :=
    ⟨src, add_pos_of_pos_of_nonneg src (mul_nonneg hu.1 re)⟩
  have eq u (hu : u ∈ spanZ) : b.hi (slid x (u*r)) = b.hi x + u*g := by
    rw [hi, slid_rho (mv u hu), div_eq_iff (b.rho_pos _).ne', slid_z (mv u hu),
        add_mul, b.hi_mul, add_right_inj, div_eq_iff sigPos.ne']
    dsimp only [r]; ring
  refine ⟨r, re, len, ?_, ?_⟩
  · have e : b.hi (slid x r) = 4 := by
      simpa only [one_mul, g, add_sub_cancel] using eq 1 span_one
    rw [e, capped.lap_iff]; kshore []
  intro u hu
  rw [layer_iff]
  refine ⟨shell_of_price hb ?_ ?_, ?_, ?_⟩
  · rw [(mv u hu).rad]; exact (mv u hu).out
  · rw [← b.hi_mul, eq u hu]
    refine price_mul ?_ (b.rho_price _)
    zprice [k.hi_price, span_price hu, gp]
  · refine (layer_iff.mp hx).2.1.of_smaller (neg_le_neg ?_)
    rw [lo, lo, slid_z (mv u hu)]
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hu.1 re) sigPos.le)) bPos.le
  · have l := mul_le_of_le_one_left ge hu.2
    have q : g = 4 - b.hi x := rfl
    rw [eq u hu, capped.lap_iff]; kshore [l, q]

/-! ## Cones and short strips -/

private theorem cone_rad {a c d : K} {p : ℝ}
    (h : a ≤ c ∨ High p ((c-a)/σ))
    (g : c ≤ d ∨ High p ((d-c)/σ)) :
    a ≤ d ∨ High p ((d-a)/σ) := by
  refine or_iff_not_imp_left.mpr fun n => ?_
  have dn : (d-a)/σ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp n).le) sigPos.le
  rcases h with h|h <;> rcases g with g|g
  · exact (n (h.trans g)).elim
  · have l : (d-c)/σ ≤ (d-a)/σ :=
      div_le_div_of_nonneg_right (sub_le_sub_left h d) sigPos.le
    zprice +sign [g, l, dn]
  · have l : (c-a)/σ ≤ (d-a)/σ :=
      div_le_div_of_nonneg_right (sub_le_sub g le_rfl) sigPos.le
    zprice +sign [h, l, dn]
  · simpa only [← add_div, sub_add_sub_cancel] using g.add h

theorem cone_slid {d} (h : b.cone x y) (s : StepTo y d) (hd : 0 ≤ d) :
    b.cone x (slid y d) := by
  rw [cone, s.points, slid_time, s.rad]
  exact ⟨h.1, h.2.1, cone_rad h.2.2 (.inl (le_add_of_nonneg_right hd))⟩

section
variable [AxK.Theory]

theorem above_fees (hb : b.OK) (h : y ∈ b.above t x) :
    b.frame y = b.frame x ∧ b.len y = b.len x :=
  angular hb (h.2.1.mono (b.rate_bounds x).1)

theorem above_chord (hb : b.OK) (ht : 0 ≤ t) (hy : y ∈ b.above t x) :
    ∃ r : K, Price (b.len x) r ∧ slid y r ∈ (b.strip t width x).inlet ∧
      ∀ u ∈ spanZ, slid y (u*r) ∈ b.above t x := by
  obtain ⟨r, c⟩ := chord hb ht hy.1
  have path u (hu : u ∈ spanZ) : slid y (u*r) ∈ b.above t x :=
    ⟨c.path u hu, cone_slid hy.2
      (step_small hy.1.1.round.low (by zprice [span_price hu, c.small]))
      (mul_nonneg hu.1 c.nonneg)⟩
  rw [← (above_fees hb hy).2]
  exact ⟨r, c.price, ⟨by simpa only [one_mul] using path 1 span_one, c.inlet⟩, path⟩

variable [ArcTheory] [ElemTheory]

theorem above_stay (hb : b.OK) (ht : 0 ≤ t) (h : X.2 ∈ b.above t x)
    (g : (b.frame x).pace X Y) : Y.2 ∈ b.above t x :=
  ⟨(drift h.1.1.round g).layer hb ht h.1,
    high_follow h.2.1 (ray_high h.1.1.round.low (b.rate_nonneg x) g.1.snd),
    high_follow h.2.2.1 (g.1.snd.apply 0), cone_rad h.2.2.2 (.inr g.2)⟩

theorem for_strip (hb : b.OK) (ht : 0 ≤ t) (hw : cost ≤ width) (x : Point) (v : K) :
    ForStrip (b.probes t) v (b.strip t width x) where
  short := by
    have r : Rib (b.strip t width x)
        (fun y => {z | (b.frame x).pace (0, y) (0, z)}) := {
      n := rfl
      rate _ := rfl
      base := b.rate_nonneg x
      fee := show 0 < fee by price []
      len := (b.rate_bounds x).2.1
      inlet := Set.inter_subset_left
      round := fun _ hy => hy.1.1.round
      chord := fun _ hy => above_chord hb ht hy
      boxes := rfl
      stay := fun y hy z h => above_stay (X := (0, y)) (Y := (0, z)) hb ht hy h
      stable := fun _ _ _ h _ hz => Frame.pace.trans h
        (fine_pace _ _ (high_pin ((mem_disc.mp hz).mono hw) _))
    }
    exact r.simple rfl (fun _ _ _ h e => Frame.pace.pin _ h
      (by rw [e, sub_self, zero_div]; exact High.zero))
  paths := by
    rintro _ ⟨y, hy, rfl⟩ a ha hm
    refine (pack hb ht).cell (x := (v, y)) hy.1 (arc_prod_iff.mpr ⟨.const _, ha⟩) ?_
    intro u hu
    change (b.frame y).pace (v, y) (v, a u)
    rw [(above_fees hb hy).1]
    exact Frame.pace.repin (hm hu) _

end

theorem inlet_cold (ht : t ≤ 1) (h : capped (- b.hi X.2) (-4)) : X ∈ b.cold t :=
  cold_iff.mpr (.inr (.inr (h.mono (by linarith))))

theorem valid [AxK.Theory] [ArcTheory] [ElemTheory]
    (hb : b.OK) (ht : t ∈ Set.Icc 0 1) : b.Valid t where
  zone := fun _ => (pack hb ht.1).stable
  cold := fun _ => cold_stable hb ht.2
  test := (pack hb ht.1).test
  stays := fun _ => (pack hb ht.1).stays
  outer := by
    rintro X ⟨⟨e, l, _⟩, h|h|h⟩
    · exact (h e).elim
    · exfalso; kshore [l.lap, h.lap, ht.1]
    · exact h
  split X e l := by
    by_cases h : capped (b.hi X.2) 5
    · exact .inl ⟨e, l.mono (by linarith [ht.2]), h⟩
    · refine .inr (cold_iff.mpr (.inr (.inr ?_)))
      rw [capped.lap_iff] at h ⊢
      kshore [h, ht.2]
  strip := fun hw x _ => for_strip hb ht.1 hw x
  inlet := fun _ _ _ _ hy _ => inlet_cold ht.2 hy.2

/-! ## Mask inequalities -/

theorem up_zero (h : t < t') {z : K} (hz : capped z t) : up t t' z = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  have d := sub_pos.mpr (K.real_strictMono h)
  have l : (z - K.real t) / (K.real t' - K.real t) ≤ 0.25 :=
    (div_le_iff₀ d).mpr (by kshore [hz.lap, h])
  kshore [l]

theorem up_one (h : t < t') {z : K} (hz : capped (-z) (-t')) : up t t' z = 1 := by
  apply K.smoothTransition.one_of_one_le
  have d := sub_pos.mpr (K.real_strictMono h)
  have l : 0.75 ≤ (z - K.real t) / (K.real t' - K.real t) :=
    (le_div_iff₀ d).mpr (by kshore [hz.lap, h])
  kshore [l]

def take (b : Band) (t t' : ℝ) (x : Point) : K :=
  shutter x * up t t' (b.lo x + 5) * (1 - up t t' (b.hi x - 1))

def put (b : Band) (x : Point) : K :=
  shutter x * K.smoothTransition (2 * (b.lo x + 6) - 1/2)

theorem put_one (ht : 0 ≤ t) (hx : x ∈ b.layer t) : b.put x = 1 := by
  obtain ⟨e, l, _⟩ := layer_iff.mp hx
  rw [put, e.shutter, one_mul]
  apply K.smoothTransition.one_of_one_le
  kshore [ht, l.lap]

theorem take_or (h : t < t') (hx : X ∈ b.zone t') :
    b.take t t' X.2 = 1 ∨ X ∈ b.cold t := by
  obtain ⟨e, l, _⟩ := layer_iff.mp hx
  by_cases c : capped (- b.hi X.2) (-1-t)
  · exact .inr (.inr (.inr c))
  left
  rw [take, e.shutter, up_one h, up_zero h]
  · rw [sub_zero, one_mul, one_mul]
  · rw [capped.lap_iff] at c ⊢; kshore [c]
  · rw [capped.lap_iff]; kshore [l.lap]

theorem put_supp (h : b.put x ≠ 0) :
    shutter x ≠ 0 ∧ ¬ capped (b.lo x) (-6) := by
  unfold put at h
  obtain ⟨e, l⟩ := mul_ne_zero_iff.mp h
  exact ⟨e, fun c => by kshore [c.lap, st_pos l]⟩

theorem take_zero (h : t < t') (r : capped (- b.hi x) (-1-t')) :
    b.take t t' x = 0 := by
  have e : up t t' (b.hi x - 1) = 1 :=
    up_one h (by rw [capped.lap_iff]; kshore [r.lap])
  rw [take, e, sub_self, mul_zero]

private theorem sh_pos (e : shutter x ≠ 0) : 0 < srad x := by kshore [shutter_supp e]

theorem clear_above (h : t < t') (hx : 0 < srad X.2)
    (r : capped (- b.hi X.2) (-1-t')) :
    cleared true (b.pattern t t') X := by
  intro d hd
  change b.take t t' (slid X.2 (1*d)) = 0
  rw [one_mul]
  exact take_zero h (r.of_smaller (neg_le_neg
    (slid_hi_ge ⟨hx, add_pos_of_pos_of_nonneg hx hd.1⟩ b hd.1)))

theorem dormant_of_cold (hb : b.OK) (h : t < t') (ht : t' ≤ 1) (hx : X ∈ b.cold t') :
    X ∈ dormant true (b.pattern t t') := by
  by_cases hp : b.put X.2 = 0
  · exact .inl hp
  obtain ⟨e, l⟩ := put_supp hp
  refine .inr (clear_above h (sh_pos e) ?_)
  rcases cold_iff.mp hx with n|n|n
  · by_contra r
    rw [capped.lap_iff] at l r
    have k : b.tight X.2 := by unfold tight; kshore [l, r, ht]
    exact n (shell_of_price hb (sh_pos e) k.price)
  · exact (l n).elim
  · exact n

theorem take_supp (hb : b.OK) (ht : 0 ≤ t) (h : t < t') (ht' : t' ≤ 1)
    (hx : b.take t t' x ≠ 0) : x ∈ b.layer t := by
  have r : ¬ capped (- b.hi x) (-1-t') := fun c => hx (take_zero h c)
  obtain ⟨e, l⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1
  have q : ¬ capped (b.lo x + 5) t := fun c => l (up_zero h c)
  rw [capped.lap_iff] at r q
  have k : b.tight x := by unfold tight; kshore [r, q, ht, ht']
  rw [layer_iff, capped.lap_iff, capped.lap_iff]
  exact ⟨shell_of_price hb (sh_pos e) k.price, by kshore [q], by kshore [r, ht']⟩

theorem cut_supp (h : b.cut x ≠ 0) :
    2.63 ≤ srad x ∧ srad x ≤ 3.35 ∧ -2 * B ≤ b.z x := by
  obtain ⟨g, k⟩ := mul_ne_zero_iff.mp h
  obtain ⟨l, r⟩ := mul_ne_zero_iff.mp g
  rw [← le_div_iff₀ bPos]
  kshore [st_pos l, st_pos r, st_pos k]

/-! ## Lifting the masks -/

def posRad : Set Point := {x | 0 < srad x}

section
variable [AxK.Theory]

private theorem guarded {f : Point → K} (l : LiftsOn f posRad)
    (z : ∀ x, f x ≠ 0 → 2 ≤ srad x) : Lifts f := by
  obtain ⟨g, h⟩ := l
  refine ⟨fun y => if 1 < Ax.srad y then g y else 0, ?_⟩
  intro x _ y hy
  have r := model_srad (Set.mem_univ _) hy
  have split : Ev (1 < Ax.srad y) ∨ Ev (Ax.srad y ≤ 1) :=
    ev_or.mp (.of_forall (lt_or_ge ..))
  rcases split with a|a
  · have hx := lt_of_lt_of_le zero_lt_one (Reads.one.le r (a.mono fun h' => h'.le))
    exact (h hx hy).congr (a.mono fun i => (ite_eq_left i).symm)
  · have e : f x = 0 := by
      by_contra n
      kshore [r.le .one a, z x n]
    rw [e]
    exact Reads.zero.congr (a.mono fun i => (ite_eq_right (not_lt.mpr i)).symm)

private theorem lifts_rad : LiftsOn srad posRad :=
  (show Lifts srad from ⟨_, model_srad⟩).mono (Set.subset_univ _)

private theorem lifts_sh : LiftsOn shutter posRad :=
  (show Lifts shutter from ⟨_, model_shutter⟩).mono (Set.subset_univ _)

private theorem lifts_dir : LiftsOn sdir posRad := by
  rw [show sdir = fun x => ksp (ray x) from funext fun x => (ray_ksp x).symm]
  exact LiftsOn.pi (fun i => lift_ray.apply i.succ)

omit [AxK.Theory] in
private theorem liftDiv {f : Point → K} (h : LiftsOn f posRad) (c : K) :
    LiftsOn (fun x => f x / c) posRad := by
  simp only [div_eq_mul_inv]; exact h.mul (.const _)

private theorem lifts_z (hb : b.OK) : LiftsOn b.z posRad := by
  obtain ⟨_, c⟩ := hb.crown
  exact liftDiv ((lifts_rad.sub (.const _)).sub
    (c.reg.lifts.comp lifts_dir (fun _ hx => sdir_dom hx))) _

private theorem lifts_lo (hb : b.OK) : LiftsOn b.lo posRad :=
  liftDiv (lifts_z hb) _

private theorem lifts_u : LiftsOn b.u posRad :=
  liftDiv ((LiftsOn.const _).sub ((lifts_dir.apply _).pow _)) _

private theorem lifts_hi (hb : b.OK) : LiftsOn b.hi posRad := by
  have r : LiftsOn b.rho posRad :=
    (LiftsOn.const _).add
      (liftDiv (((LiftsOn.const _).sub lifts_u).mul (.const _)).smoothTransition _)
  exact (lifts_z hb).div r (fun _ _ => (rho_pos _ _).ne')

omit [AxK.Theory] in
private theorem liftUp {f : Point → K} (h : LiftsOn f posRad) :
    LiftsOn (fun x => up t t' (f x)) posRad :=
  (((LiftsOn.const _).mul (liftDiv (h.sub (.const _)) _)).sub (.const _)).smoothTransition

private theorem lifts_take (hb : b.OK) : Lifts (b.take t t') := by
  apply guarded
  · exact (lifts_sh.mul (liftUp ((lifts_lo hb).add (.const _)))).mul
      ((LiftsOn.const _).sub (liftUp ((lifts_hi hb).sub (.const _))))
  · intro x h
    kshore [shutter_supp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).1]

private theorem lifts_put (hb : b.OK) : Lifts b.put :=
  guarded (lifts_sh.mul
      (((LiftsOn.const _).mul ((lifts_lo hb).add (.const _))).sub (.const _)).smoothTransition)
    (fun _ h => by kshore [shutter_supp (put_supp h).1])

private theorem lifts_cut (hb : b.OK) : Lifts b.cut :=
  guarded
    ((((lifts_rad.sub (.const _)).mul (.const _)).smoothTransition.mul
      (((LiftsOn.const _).sub lifts_rad).mul (.const _)).smoothTransition).mul
        ((LiftsOn.const _).mul ((lifts_lo hb).add (.const _))).smoothTransition)
    (fun _ h => by kshore [(cut_supp h).1])

end

/-! ## Mask arcs -/

private theorem arcDiv {f : K → K} (h : Arc f) (c : K) :
    Arc (fun x => f x / c) := by
  simp only [div_eq_mul_inv]; exact h.mul (.const _)

/-- Arc with width-one fluctuation (even for large values). -/
structure Ripple (f : K → K) : Prop where
  arc : Arc f
  diff : ∀ u ∈ delta, Price 0 (f u - f 0)

namespace Ripple
variable {f : K → K}

theorem sub (h : Ripple f) (c : K) : Ripple (fun u => f u - c) :=
  ⟨h.arc.sub (.const c), fun u hu => by simpa using h.diff u hu⟩

theorem add (h : Ripple f) (c : K) : Ripple (fun u => f u + c) := by
  simpa only [sub_neg_eq_add] using h.sub (-c)

theorem flip (h : Ripple f) (c : K) : Ripple (fun u => c - f u) :=
  ⟨(Arc.const c).sub h.arc, fun u hu => by simpa using (h.diff u hu).neg⟩

theorem mul (h : Ripple f) {c} (hc : Price 0 c) : Ripple (fun u => f u * c) :=
  ⟨h.arc.mul (.const c), fun u hu => by rw [← sub_mul]; exact price_mul (h.diff u hu) hc⟩

theorem left (h : Ripple f) {c} (hc : Price 0 c) : Ripple (fun u => c * f u) := by
  simp only [mul_comm c]; exact h.mul hc

theorem div (h : Ripple f) {c} (hc : Price 0 c⁻¹) : Ripple (fun u => f u / c) := by
  simp only [div_eq_mul_inv]; exact h.mul hc

variable [ElemTheory]

theorem st (h : Ripple f) : Arc (fun u => K.smoothTransition (f u)) :=
  h.arc.smoothTransition h.diff

theorem up (h : Ripple f) : Arc (fun u => Band.up t t' (f u)) :=
  ((((h.sub _).div (by rw [← map_sub]; zprice [])).left (by zprice [])).sub _).st

end Ripple

structure Rail (a : K → Point) : Prop where
  arc : Arc a
  d : ∀ u ∈ delta, Drift (a 0) (a u)

namespace Rail

variable {a : K → Point} (h : Rail a)
include h

theorem round (u) (hu : u ∈ delta) : ExactPrice 0 (srad (a u)) := (h.d u hu).round

variable [ArcTheory] [AxK.Theory]

theorem rad : Ripple (fun u => srad (a u)) :=
  ⟨(arc_round h.arc h.round).1,
    fun u hu => (h.round u hu).price.sub (h.round 0 High.zero).price⟩

theorem dir : Arc (fun u => sdir (a u)) := by
  simp only [← ray_ksp]; exact (arc_round h.arc h.round).2.ksp

variable (hb : b.OK)
include hb

theorem z : Arc (fun u => b.z (a u)) := by
  obtain ⟨_, c⟩ := hb.crown
  have hx := round_pos (h.round 0 High.zero).low
  have height := c.reg.hol _ (sdir_dom hx) h.dir
    (fun _ hu => (dir_high (h.d _ hu).angle).mono (by price []))
  exact arcDiv ((h.rad.arc.sub (.const _)).sub height) _

theorem lo : Ripple (fun u => b.lo (a u)) :=
  ⟨arcDiv (h.z hb) _, fun u hu => ((h.d u hu).lo_high hb).price⟩

theorem u : Ripple (fun t => b.u (a t)) :=
  ⟨arcDiv ((Arc.const _).sub ((h.dir.apply _).pow _)) _,
    fun t ht => (u_high hb (h.d t ht).angle).price.mono (by price [])⟩

variable [ElemTheory]

theorem hi (k : b.tight (a 0)) : Ripple (fun u => b.hi (a u)) := by
  have r : Arc (fun u => b.rho (a u)) :=
    (Arc.const _).add (arcDiv (((h.u hb).flip _).mul (by zprice [])).st _)
  obtain ⟨p, hp⟩ : ∃ p, ExactPrice p (b.rho (a 0)) :=
    exists_exact (b.rho_pos _).ne'
  refine ⟨(h.z hb).div r ?_ hp.low, fun u hu => ((h.d u hu).hi_high hb k).price⟩
  intro u hu
  zprice [hp, b.rho_low (a 0), (h.d u hu).rho_high hb]

theorem take (k : b.tight (a 0)) : Arc (fun u => b.take t t' (a u)) :=
  ((arc_shutter h.arc h.round).mul ((h.lo hb).add _).up).mul
    ((Arc.const _).sub ((h.hi hb k).sub _).up)

theorem put : Arc (fun u => b.put (a u)) :=
  (arc_shutter h.arc h.round).mul ((((h.lo hb).add _).left (by zprice [])).sub _).st

theorem cut : Arc (fun u => b.cut (a u)) :=
  (((h.rad.sub _).mul (by zprice [])).st.mul
      ((h.rad.flip _).mul (by zprice [])).st).mul
    (((h.lo hb).add _).left (by zprice [])).st

end Rail

section
variable [ArcTheory] [AxK.Theory]

theorem rail_disc (b : Band) {a : K → Point} (hx : ExactPrice 0 (srad x)) (ha : Arc a)
    (hm : Set.MapsTo a delta (disc cost x)) : Rail a :=
  have d : High cost (a 0-x) := hm High.zero
  have d0 : High 0 (a 0-x) := d.mono (by price [])
  ⟨ha, fun _ hu => drift_fine b (round_disc hx d0) (high_follow (high_rev d) (hm hu))⟩

variable {a : K → Pin}

theorem rail_probe (ha : a ∈ b.probes t) : Rail (fun u => (a u).2) :=
  ⟨ha.1.snd, fun _ hu => drift ha.2.1.1.round (ha.2.2 _ hu)⟩

variable [ElemTheory]

private theorem arc_take (hb : b.OK) (ht : 0 ≤ t) (ha : a ∈ b.probes t) :
    Arc (fun u => (b.pattern t t').take (a u)) :=
  (rail_probe ha).take hb (tight_layer ht ha.2.1)

theorem cutting (hb : b.OK) : b.Cutting where
  broad := support_broad (lifts_cut hb) (fun x hx _ ha hm => by
    obtain ⟨l, r, _⟩ := cut_supp hx
    have hr : ExactPrice 0 (srad x) := round_bounds (by kshore [l]) (by kshore [r])
    exact (rail_disc b hr ha hm).cut hb)
  price x := price_mul
    (price_mul (.smoothTransition _) (.smoothTransition _)) (.smoothTransition _)
  support _ := cut_supp
  one x l r z := by
    have q := (le_div_iff₀ bPos).mpr z
    rw [cut, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le,
      K.smoothTransition.one_of_one_le, one_mul, one_mul]
    · kshore [q]
    · kshore [r]
    · kshore [l]
  rev x := (Spin.reverse hb x).cut
  rot z x := (Spin.rotate hb z x).cut
  stationary x t := ((Spin.refl b x).time t).cut

private theorem put_broad (hb : b.OK) (hw : cost ≤ width) :
    UniformZ width (b.pattern t t').put :=
  support_broad ((lifts_put hb).comp LiftsOn.id.snd (fun _ _ => trivial))
    (fun X hx _ ha hm => by
      have l := shutter_supp (put_supp hx).1
      have r : ExactPrice 0 (srad X.2) := round_bounds (by kshore [l]) (by kshore [l])
      exact (rail_disc b r ha.snd
        (fun _ hu => ((mem_disc.mp (hm hu)).mono hw).snd)).put hb)

/-! ## Sweep -/

omit [ElemTheory] in
private theorem probe_slide (hb : b.OK) (ha : a ∈ b.probes t)
    {d : K} (hd : High 0 d) (hx : slid (a 0).2 d ∈ b.layer t) :
    (fun u => shifted (a u) d) ∈ b.probes t := by
  have r := (rail_probe ha).round
  refine ⟨arc_prod_iff.mpr ⟨ha.1.fst, ha.1.snd.add
      ((Arc.const _).smul (arc_round ha.1.snd r).2)⟩, hx, ?_⟩
  have step := step_small (r _ High.zero).low hd
  have e : b.frame (shifted (a 0) d).2 = b.frame (a 0).2 :=
    (angular hb (y := slid _ _) (by rw [step.points, sub_self]; exact High.zero)).1
  intro u hu
  rw [e]
  exact pace_slide (b.rate_nonneg _) (r _ High.zero).low (ha.2.2 u hu) hd.price step
    (step_small (r u hu).low hd) (by rw [sub_self]; exact High.zero)
    (by rw [sub_self, zero_div]; exact High.zero)

private theorem reach_probe (hb : b.OK) (ht : 0 ≤ t) (lt : t < t') (le : t' ≤ 1)
    (ha : a ∈ b.probes t) :
    reach true (b.pattern t t') (b.probes t) a := by
  obtain ⟨r, c⟩ := chord hb ht ha.2.1
  have p := pack hb ht
  refine reach_chord (fun _ => r)
    (fun _ h _ hu => (p.stays h hu).1.belt) ((rail_probe ha).put hb)
    (.const _) (fun _ _ => c.small) ?_ ?_
  · intro d hd
    have g := probe_slide hb ha (by zprice [span_price hd, c.small]) (c.path d hd)
    exact ⟨g, arc_take hb ht g⟩
  intro u hu
  have d := (rail_probe (probe_slide hb ha c.small c.end_mem)).d u hu
  have k := d.hi_high hb (tight_layer ht c.end_mem)
  exact clear_above lt (round_pos d.round.low) ((c.inlet.mono (by linarith)).high
    (by rw [neg_sub_neg]; exact high_rev k))

theorem layout (hb : b.OK) (ht : 0 ≤ t) (lt : t < t') (le : t' ≤ 1)
    {s : Scale} (hw : cost ≤ s.width) (hf : s.fee = fee) :
    Layout s (b.stage t) (b.stage t') (b.sleeve t t' s.width) true (b.pattern t t') := by
  have p := pack hb ht
  have shrink := b.probes_anti lt.le
  have reach {a} (h : a ∈ b.probes t') := reach_probe hb ht lt le (shrink h)
  have broad {X} (hx : X ∈ b.zone t) {a : K → Pin} (ha : Arc a)
      (hm : Set.MapsTo a delta (disc s.width X)) :=
    p.broad hx ha (hm.mono_right (disc_anti hw))
  have dormant (v x) (hx : (v, x) ∈ b.cold t') :
      NearZ x {y | (v, y) ∈ dormant true (b.pattern t t')} :=
    ⟨cost, fun _ h => dormant_of_cold hb lt le
      (cold_stable hb le hx (high_pin h v))⟩
  refine {
    hotZone := Set.Subset.rfl
    belt := fun _ hx => hx.1.belt
    stable := fun _ hx => Set.Subset.trans (disc_anti hw) (p.stable hx)
    old := Set.Subset.rfl
    inHot := fun _ => p.stays
    arc := p.test.arc
    fat := p.test.fat
    broad := broad
    take := support_broad
      ((lifts_take hb).comp LiftsOn.id.snd (fun _ _ => trivial))
      (fun _ hx _ ha hm => arc_take hb ht (broad (take_supp hb ht lt le hx) ha hm))
    put := put_broad hb hw
    takePrice := fun _ => price_mul
      (price_mul (price_shutter _) (.smoothTransition _))
      (Price.one.sub (.smoothTransition _))
    putPrice := fun _ => price_mul (price_shutter _) (.smoothTransition _)
    takeSupp := fun _ hx => take_supp hb ht lt le hx
    putSupp := fun _ hx => shutter_belt (put_supp hx).1
    conormalLift := lift_ray.comp LiftsOn.id.snd
      (fun _ hx => round_pos hx.1.round.low)
    conormalArc := fun _ ha => (arc_round ha.1.snd (rail_probe ha).round).2
    conormalPrice := fun _ _ => price_ray _
    shrinks := shrink
    moves := fun _ ha => .inl (reach ha)
    retreat := b.cold_anti lt.le
    dormantNext := dormant
    fits := ?_
    cover := fun _ x hx => .inr ⟨_, ⟨x, hx, rfl⟩, center b hx _⟩
  }
  rintro v _ ⟨x, _, rfl⟩
  have ht' := ht.trans lt.le
  have g := for_strip hb ht' hw x v
  exact {
    short := g.short
    fee := hf.symm
    hot := fun _ hx => b.zone_anti lt.le hx.1
    puts := fun _ hx => put_one ht' hx.1
    n := fun _ _ => rfl
    c := fun _ _ => rfl
    takes := fun _ hx => take_or lt hx.1
    cold := fun _ hx => b.cold_anti lt.le (inlet_cold le hx.2)
    quiet := fun _ hx => dormant _ _ (inlet_cold le hx.2)
    path := fun hU _ ha hm => shrink (g.paths _ hU _ ha hm)
    reachable := fun hU _ ha hm => reach (g.paths _ hU _ ha hm)
  }

end

/-! ## The masks covering opening chambers -/

private abbrev lip : K := mon (s 264)

private def ringMask (x : Point) : K :=
  K.smoothTransition ((srad x - 2.613)*1000) *
  K.smoothTransition ((3.387 - srad x)*1000)

private def cap (b : Band) (r : K) (x : Point) : K :=
  K.smoothTransition ((r - b.u x) * 1000)

private def screen (b : Band) (x : Point) : K :=
  K.smoothTransition ((b.z x / lip + 1) * 2)

/-- Cover the cap, and optionally the screen. -/
private def cover (b : Band) (r f : K) (x : Point) : K :=
  ringMask x * (1 - (1 - cap b r x) * (1 - f * screen b x))

variable {r f : K}

private theorem cover_supp (h : cover b r f x ≠ 0) : |srad x - 3| < 0.387 := by
  obtain ⟨l, r⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1
  kshore [st_pos l, st_pos r]

private theorem cover_one (h : |srad x - 3| ≤ 0.3851)
    (g : b.u x ≤ r - 0.001 ∨ (f = 1 ∧ -0.5 * lip ≤ b.z x)) :
    cover b r f x = 1 := by
  have one : ringMask x = 1 := by
    rw [ringMask, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le,
      one_mul]
    all_goals kshore [h]
  rw [cover, one, one_mul]
  rcases g with l | ⟨rfl, l⟩
  · rw [cap, K.smoothTransition.one_of_one_le, sub_self, zero_mul, sub_zero]
    kshore [l]
  · rw [screen, K.smoothTransition.one_of_one_le, one_mul, sub_self, mul_zero, sub_zero]
    kshore [(le_div_iff₀ (mon_pos _)).mpr l]

private theorem cover_or (h : cover b r f x ≠ 0) :
    b.u x ≤ r ∨ (f ≠ 0 ∧ -lip ≤ b.z x) := by
  apply or_iff_not_imp_left.mpr; intro no
  have c : cap b r x = 0 := K.smoothTransition.zero_of_nonpos (by kshore [no])
  rw [cover, c, sub_zero, one_mul, sub_sub_cancel] at h
  obtain ⟨n, g⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2
  refine ⟨n, ?_⟩
  have l : -1 ≤ b.z x / lip := by kshore [st_pos g]
  simpa only [neg_one_mul] using (le_div_iff₀ (show 0 < lip from mon_pos _)).mp l

private theorem cover_spin {O} (j : b.Spin x y O) :
    cover b r f y = cover b r f x := by
  simp only [cover, ringMask, cap, u, screen, j.pole, j.rad, j.z]

variable [ArcTheory] [AxK.Theory] [ElemTheory]

private theorem mask (hb : b.OK) (r) (hf : Price 0 f) :
    Station.Mask cost ∅ (cover b r f) where
  bound x := price_mul
    (price_mul (.smoothTransition _) (.smoothTransition _))
    (Price.one.sub (price_mul
      (Price.one.sub (.smoothTransition _))
      (Price.one.sub (price_mul hf (.smoothTransition _)))))
  time t x := cover_spin ((Spin.refl b x).time t)
  axial t x := cover_spin (Spin.rotate hb t x)
  rev x := cover_spin (Spin.reverse hb x)
  watches _ h := h.elim
  toUniformZ := by
    apply support_broad
    · have r0 : LiftsOn ringMask posRad :=
        (((lifts_rad.sub (.const _)).mul (.const _)).smoothTransition).mul
          (((LiftsOn.const _).sub lifts_rad).mul (.const _)).smoothTransition
      have c : LiftsOn (cap b r) posRad :=
        (((LiftsOn.const _).sub lifts_u).mul (.const _)).smoothTransition
      have sc : LiftsOn (screen b) posRad :=
        (((liftDiv (lifts_z hb) _).add (.const _)).mul (.const _)).smoothTransition
      exact guarded (r0.mul ((LiftsOn.const _).sub (((LiftsOn.const _).sub c).mul
        ((LiftsOn.const _).sub ((LiftsOn.const f).mul sc)))))
        (fun _ h => by kshore [cover_supp h])
    intro x hx a ha hm
    have i := cover_supp hx
    have h := rail_disc b (round_bounds (by kshore [i]) (by kshore [i])) ha hm
    have r0 : Arc (fun u => ringMask (a u)) :=
      ((h.rad.sub _).mul (by zprice [])).st.mul
        ((h.rad.flip _).mul (by zprice [])).st
    have c : Arc (fun u => cap b r (a u)) :=
      (((h.u hb).flip _).mul (by zprice [])).st
    have z : Ripple (fun u => b.z (a u) / lip) :=
      ⟨arcDiv (h.z hb) _, fun u hu => by rw [← sub_div]; zprice [(h.d u hu).z_high hb]⟩
    have sc : Arc (fun u => screen b (a u)) :=
      ((z.add _).mul (by zprice [])).st
    exact r0.mul ((Arc.const _).sub (((Arc.const _).sub c).mul
      ((Arc.const _).sub ((Arc.const _).mul sc))))

theorem mantel (hb : b.OK) : ∃ f, b.Mantel f := by
  refine ⟨_, mask hb (0.630^2) Price.one, ?_, ?_⟩
  · exact fun _ h => ⟨cover_supp h, (cover_or h).imp_right And.right⟩
  · exact fun _ hx g => cover_one hx (g.imp
      (fun l => l.trans (by kshore []))
      (fun l => ⟨rfl, l⟩))

theorem hood (hb : b.OK) : ∃ f, b.Hood f := by
  refine ⟨_, mask hb (0.620^2) Price.zero, ?_, ?_⟩
  · exact fun _ h => ⟨cover_supp h, (cover_or h).resolve_right (fun n => n.1 rfl)⟩
  · exact fun _ hx g => cover_one hx (.inl (g.trans (by kshore [])))

end Band
end

/-! ## Assembly -/

section
open ZoomCalc AxK
variable [ArcTheory] [ElemTheory] [AxK.Theory]

theorem bandTheory : BandTheory where
  rho := Band.rho_mem
  rho_off := fun _ _ => Band.rho_off
  cut := Band.cutting
  valid := fun hb _ => Band.valid hb
  turns := fun hb t t' _ h x => Band.Spin.turns t t' (Band.Spin.ax hb h x)
  layout := fun hb ht l h => Band.layout hb ht l h

theorem mantelTheory : MantelTheory where
  mantel := Band.mantel
  hood := Band.hood
  z := by
    intro _ _ _ b hb x y hx h
    have hr : ExactPrice 0 (srad x) := round_bounds (by kshore [hx]) (by kshore [hx])
    exact Band.Drift.z_fine hb hr
      ((ray_high hr.low (by price []) h).mono (by price []))
      (by zprice [rad_high h]) (by price [])
  u := by
    intro _ _ _ b hp x y hx h
    have hr : ExactPrice 0 (srad x) := round_bounds (by kshore [hx]) (by kshore [hx])
    exact Band.u_fine hp (ray_high hr.low le_rfl h) (by norm_num)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Zones.bandTheory
  SmoothBranching.ADS.Ext.Room.Zones.mantelTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
