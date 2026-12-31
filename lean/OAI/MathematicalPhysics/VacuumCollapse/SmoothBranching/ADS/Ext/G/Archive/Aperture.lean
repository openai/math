module

import Mathlib.Analysis.Real.Pi.Bounds

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Photon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Ladder

/-!
# G archive: apertures

Passage between real and zoom testing regions.

* Spatial arguments stay bounded by virtue of the testing regions.
  So do the photon coordinates other than time, longitude and
  position radius (the last is moderate). Time and longitude can
  require translation by a large number of periods; the renderer
  allowed this.
* To pass tests from candidate arguments to reading points in the
  regions, there's slight retreat income at each step. At the
  wall we don't spend retreat to clear the wall: we can use points
  exactly on the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Ultra AxK
open scoped FastInstances Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-- The real collar. -/
def collarR (F : ℝ) : Set (V 4) :=
  {x | |zR x| ≤ 2 * F ^ (-(σG/500))}

def rinkR (u : Seed ℝ) (d : ℝ) : Set (TS ℝ) :=
  {x | x ∈ u.BandR d ∧ u.seatR x ∈ u.LaneR d}

variable [Zoom] {s : Seed K} {u : Hy (Seed ℝ)} {e b : K} {d : Hy ℝ}
  {r : ℝ} {t φ : Hy ℝ}

theorem evLE {x y : K} {z w : Hy ℝ} (a : Reads x z) (b : Reads y w) (h : x < y) :
    Ev (z ≤ w) := (a.ev_lt b h).mono le_of_lt

theorem mod_of_abs {x y : Hy ℝ} (hy : Moderate y) (h : Ev (|x| ≤ y)) : Moderate x :=
  hy.of_bound (.of_abs_le (h.mono fun h => h.trans (le_abs_self _)))

omit [Zoom] in
theorem spatial_le (y : V 4) (i) : |sp y i| ≤ Ax.srad y := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, sq]
  exact Finset.single_le_sum (f:=fun i => sp y i * sp y i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem pi_two : 2 ≤ K.pi :=
  Reads.le (.ofNat 2) .pi_const (.of_forall Real.two_le_pi)

section

variable {x : KV 4} {y : Hy (V 4)}

theorem Printed.find (h : Printed s u) {M : Hy ℝ} (hm : Moderate M)
    (hb : Ev (Ax.srad y ≤ M)) :
    ∃ t : Hy ℝ, ∃ x : KV 4, Plate s u t ∧ Spot x t y := by
  obtain ⟨z,t,hz,ht⟩ := mod_slide_scalar h.dial.period_pos h.dial.period (y 0)
  have hm' i : Moderate (sp y i) :=
    mod_of_abs hm (hb.mono fun b => (spatial_le _ _).trans b)
  refine ⟨t, ktx z (fun i => K.of (sp y i)), ⟨h,ht⟩, .of_pair hz (fun i => ?_)⟩
  simp only [ksp,ktx,Fin.cons_succ]
  exact (hm' i).reads

theorem Printed.back_wall (h : Printed s u) (hb : Ev (zR y = 0)) :
    ∃ t : Hy ℝ, ∃ x : KV 4, Plate s u t ∧ Spot x t y ∧ z x = 0 :=
  let ⟨t,x,hp,hx⟩ := h.find (.const (Real.pi/2)) (hb.mono fun h => (sub_eq_zero.mp h).ge)
  ⟨t,x,hp,hx,hx.z.eq .zero hb⟩

omit [Zoom] in
private theorem srad_scale (a : ℝ) (y : V 4) : Ax.srad (a • y) = |a| * Ax.srad y :=
  rad_smul a (sp y)

theorem lift_wall (hx : z x = 0) :
    ∃ y : Hy (V 4), Reads x y ∧ Ev (zR y = 0) := by
  obtain ⟨y,hy⟩ := exists_reads x
  have hr := (Spot.zero hy).radius
  rw [← sub_eq_zero.mp hx] at hr
  have hp := half_pos K.pi_pos
  refine ⟨(Real.pi/2 / Ax.srad y) • y, ?_, ?_⟩
  · simpa only [div_self hp.ne', one_smul] using (pi2.div hr hp.ne').smul hy
  · filter_upwards [Reads.ev_lt .zero hr hp] with _ h
    rw [zR,srad_scale,abs_of_pos (by positivity),div_mul_cancel₀ _ h.ne',sub_self]

end

/-! ## Retreat of radii -/

structure Lens (s : Seed K) (u : Hy (Seed ℝ)) (e : K) (d : Hy ℝ) : Prop
    extends Printed s u where
  retreat : Reads e d

def domLo {R : Type} [Field R] (s : Seed R) (e : R) :=
  s.m * (3 + (8 + e/2)*s.gap)

def domHi (s : Seed K) (e : K) := K.pi/2 + (2-e)*s.halo

def laneLo {R : Type} [Field R] (s : Seed R) (e : R) :=
  s.m * (3 + (10 + e)*s.gap)

namespace Lens
variable (h : Lens s u b d)
include h

theorem dom_lo : Reads (domLo s b) (domLo u d) :=
  h.dial.m.mul ((Reads.ofNat 3).add (((Reads.ofNat 8).add
    (h.retreat.div (.ofNat 2) (by norm_num))).mul h.dial.gap))

theorem dom_hi : Reads (domHi s b) (Real.pi/2 + (2-d)*u.halo) :=
  pi2.add (((Reads.ofNat 2).sub h.retreat).mul h.dial.halo)

theorem lane_lo : Reads (laneLo s b) (laneLo u d) :=
  h.dial.m.mul ((Reads.ofNat 3).add (((Reads.ofNat 10).add h.retreat).mul h.dial.gap))

private theorem shrink {e₁ e₂ : K} (he : e₁ < e₂) :
    domLo s e₁ < domLo s e₂ ∧ domHi s e₂ < domHi s e₁ ∧
    laneLo s e₁ < laneLo s e₂ := by
  have hm := h.good.m_pos
  have hg := h.good.gap_pos
  have hh := h.good.halo_pos
  unfold domLo domHi laneLo
  refine ⟨?_, ?_, ?_⟩ <;> gcongr

variable {x : KV 4} {y : Hy (V 4)}

theorem back_dom (he : e < b) (hy : Ev (y ∈ u.DomR d)) :
    ∃ t : Hy ℝ, ∃ x : KV 4, Plate s u t ∧ Spot x t y ∧ x ∈ s.Dom e :=
  let hz := h.shrink he
  let ⟨t,x,hp,hx⟩ := h.find h.dom_hi.moderate (hy.mono (·.2))
  ⟨t,x,hp,hx,
    hz.1.le.trans (h.dom_lo.le hx.radius (hy.mono (·.1))),
    (hx.radius.le h.dom_hi (hy.mono (·.2))).trans hz.2.1.le⟩

theorem lane (he : e ≤ b) (hx : Spot x t y) (hy : Ev (y ∈ u.LaneR d)) :
    x ∈ s.Lane e :=
  have z : laneLo s e ≤ laneLo s b := he.eq_or_lt.elim
    (by rintro rfl; exact le_rfl) (fun g => (h.shrink g).2.2.le)
  ⟨z.trans (h.lane_lo.le hx.radius (hy.mono (·.1))),
    hx.radius.le pi2 (hy.mono (·.2))⟩

theorem back_lane (he : e < b) (hy : Ev (y ∈ u.LaneR d)) :
    ∃ t : Hy ℝ, ∃ x : KV 4, Plate s u t ∧ Spot x t y ∧ x ∈ s.Lane e :=
  let ⟨t,x,hp,hx⟩ := h.find pi2.moderate (hy.mono (·.2))
  ⟨t,x,hp,hx,h.lane he.le hx hy⟩

theorem lift_dom (he : b < e) (hx : x ∈ s.Dom e) :
    ∃ y : Hy (V 4), Reads x y ∧ Ev (y ∈ u.DomR d) :=
  let ⟨y,hy⟩ := exists_reads x
  let hz := h.shrink he
  let g := (Spot.zero hy).radius
  ⟨y,hy,(evLE h.dom_lo g (hz.1.trans_le hx.1)).and (evLE g h.dom_hi (hx.2.trans_lt hz.2.1))⟩

theorem lane_ev (he : b < e) (hx : x ∈ s.Lane e) (hy : Spot x t y)
    (ht : Ev (Ax.srad y ≤ Real.pi/2)) :
    Ev (y ∈ u.LaneR d) :=
  (evLE h.lane_lo hy.radius ((h.shrink he).2.2.trans_le hx.1)).and ht

theorem lift_lane (he : b < e) (hx : x ∈ s.Lane e) :
    ∃ y : Hy (V 4), Reads x y ∧ Ev (y ∈ u.LaneR d) := by
  rcases hx.2.eq_or_lt with ht|ht
  · obtain ⟨y,hy,hz⟩ := lift_wall (sub_eq_zero.mpr ht.symm)
    exact ⟨y,hy,h.lane_ev he hx (.zero hy) (hz.mono fun g => (sub_eq_zero.mp g).ge)⟩
  · obtain ⟨y,hy⟩ := exists_reads x
    exact ⟨y,hy,h.lane_ev he hx (.zero hy) (evLE (Spot.zero hy).radius pi2 ht)⟩

end Lens

/-! ## The collar -/

theorem width : Reads (Check.width r) ((freqR r)^(-(σG/500))) := by
  simp only [freq_pow]
  exact .mon _

theorem width_pos (r : ℝ) : 0 < Check.width r := mon_pos _

theorem twoWidth :
    Reads (2 * Check.width r) (2 * (freqR r)^(-(σG/500))) :=
  (Reads.ofNat 2).mul width

theorem Printed.back_collar (h : Printed s u)
    {y : Hy (V 4)} (hy : Ev (y ∈ collarR (freqR r))) :
    ∃ t : Hy ℝ, ∃ x : KV 4, Plate s u t ∧ Spot x t y ∧ x ∈ Check.Collar true r := by
  obtain ⟨t,x,hp,hx⟩ := h.find (y:=y) (pi2.add (twoWidth (r:=r))).moderate (by
    filter_upwards [hy] with _ hz
    change |zR y| ≤ 2 * (freqR r)^(-(σG/500)) at hz
    have h := (abs_le.mp hz).1
    unfold zR at h
    linarith only [h])
  exact ⟨t,x,hp,hx,(hx.z.abs.le twoWidth hy).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (width_pos _).le)⟩

theorem lift_collar {x : KV 4} (hx : x ∈ Check.Collar false r) :
    ∃ y : Hy (V 4), Reads x y ∧ Ev (y ∈ collarR (freqR r)) :=
  let ⟨y,hy⟩ := exists_reads x
  have hz : |z x| ≤ 1 * Check.width r := hx
  ⟨y,hy,evLE (Spot.zero hy).z.abs twoWidth (by linarith only [hz,width_pos r])⟩

structure FieldOfView (s : Seed K) (e : K) : Prop where
  ticks : s.Good
  retreat : e ∈ Set.Icc (-1) 1

namespace FieldOfView
open scoped RealArith
variable (h : FieldOfView s e) {x : KV 4}
include h

theorem dom_bounds : domLo s e ∈ Set.Ioo (0:K) 0.1 := by
  have hg : (8 + e/2)*s.gap ∈ Set.Icc (0:K) 1 :=
    ⟨mul_nonneg (by linarith only [h.retreat.1]) h.ticks.gap_pos.le,
      (mul_le_mul (show 8+e/2 ≤ 10 by linarith only [h.retreat.2])
        h.ticks.gap_le h.ticks.gap_pos.le (by norm_num)).trans (by norm_num)⟩
  have hp := add_pos_of_pos_of_nonneg (by norm_num : (0:K) < 3) hg.1
  exact ⟨mul_pos h.ticks.m_pos hp, (mul_le_mul h.ticks.m_le
    (add_le_add (le_refl _) hg.2) hp.le (by norm_num)).trans_lt (by norm_num)⟩

theorem rad_pos (hx : x ∈ s.Dom e) : 0 < srad x :=
  h.dom_bounds.1.trans_le hx.1

theorem hi : K.pi/2 + s.halo ≤ domHi s e := by
  unfold domHi
  gcongr
  exact le_mul_of_one_le_left h.ticks.halo_pos.le (by linarith only [h.retreat.2])

theorem lane (hx : x ∈ s.Lane e) : x ∈ s.Dom e :=
  have he : 8+e/2 ≤ 10+e := by linarith only [h.retreat.1]
  ⟨le_trans (by gcongr; exacts [h.ticks.m_pos.le,h.ticks.gap_pos.le]) hx.1,
   hx.2.trans ((le_add_of_nonneg_right h.ticks.halo_pos.le).trans h.hi)⟩

theorem collar {strong : Bool} (hr : 0 < r) (hw : Room s.toTicks r)
    (hx : x ∈ Check.Collar strong r) : x ∈ s.Dom e := by
  have p := Price.mul ((Price.ofNat 3).mul (ExactPrice.mon (r*(σG/500))).price) hw
  have hlt : 3 * Check.width r < s.halo := by
    have hl := (le_abs_self _).trans_lt (p.high (q:=0) (by rarith [hr])).abs_lt_mon
    rw [mon_zero,←div_eq_mul_inv,div_lt_one h.ticks.halo_pos] at hl
    exact hl
  have hx' : |z x| ≤ (bif strong then 3 else 1) * Check.width r := hx
  have hz := abs_le.mp (hx'.trans ((mul_le_mul_of_nonneg_right
    (show (bif strong then 3 else 1) ≤ (3:K) by cases strong <;> norm_num)
    (width_pos _).le).trans hlt.le))
  unfold z at hz
  exact ⟨h.dom_bounds.2.le.trans (by linarith only [hz.2,h.ticks.halo_le,pi_two]),
    le_trans (by linarith only [hz.1]) h.hi⟩

end FieldOfView

theorem wall_rad {x : KV 4} (hx : z x = 0) : 0 < srad x := by
  rw [← sub_eq_zero.mp hx]
  exact half_pos K.pi_pos

/-! ## Windows

`Near` and `Close` are both near-lattice conditions.
-/

def NearLat (p δ x : K) := ∃ i, IntK i ∧ |x - i*p| ≤ δ

def nearLat (p δ x : ℝ) := ∃ i : ℤ, |x - i*p| ≤ δ

section

variable {p δ δ' x : K} {q r y : Hy ℝ}

theorem lat_ev (hp : Reads p q) (hr : Reads δ r) (hx : Reads x (y - t))
    (ht : Ev (Slides q t)) (hd : δ' < δ) (hn : NearLat p δ' x) :
    Ev (nearLat q r y) := by
  obtain ⟨i,⟨n,hi⟩,h⟩ := hn
  have g := evLE (hx.sub (hi.mul hp)).abs hr (h.trans_lt hd)
  filter_upwards [g,ht] with _ g ht
  obtain ⟨m,e⟩ := ht
  exact ⟨m+n,by rw [Int.cast_add,add_mul,← e,sub_add_eq_sub_sub]; exact g⟩

theorem lat_back (pos : 0 < p) (hp : Reads p q) (hr : Reads δ r) (hx : Reads x (y - t))
    (ht : Ev (Slides q t)) (hd : δ ≤ δ') (hn : Ev (nearLat q r y)) :
    NearLat p δ' x := by
  have hz : Ev (nearLat q r (y-t)) := by
    filter_upwards [ht,hn] with _ ht hn
    obtain ⟨m,e⟩ := ht
    obtain ⟨i,hi⟩ := hn
    exact ⟨i-m,by rwa [Int.cast_sub,sub_mul,← e,sub_sub_sub_cancel_right]⟩
  obtain ⟨i,hi⟩ := ev_exists.mp hz
  obtain ⟨v,hv⟩ := (mod_of_abs hr.moderate hi).exists_value
  have hi' : Reads ((x-v)/p) (↑i) := by
    refine ((hx.sub hv).div hp pos.ne').congr ?_
    filter_upwards [hp.ev_pos pos] with _ g using by rw [sub_sub_cancel,mul_div_cancel_right₀ _ g.ne']
  exact ⟨_,⟨_,hi'⟩,by rw [div_mul_cancel₀ _ pos.ne',sub_sub_cancel]; exact (hv.abs.le hr hi).trans hd⟩

end

omit [Zoom] in
private theorem near_iff (s : Seed ℝ) (j d x : ℝ) :
    s.NearR j d x ↔ nearLat s.period (d*s.pitch) (x - s.center j) := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,hi⟩

omit [Zoom] in
private theorem closeR (s : Seed ℝ) (d x : ℝ) :
    s.CloseR d x ↔ nearLat s.step ((1.5-d/2)*s.pitch) (x - s.start) := by
  simp only [Ticks.CloseR,Ticks.center,sub_add_eq_sub_sub]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,hi⟩

private theorem closeK (s : Seed K) (e x : K) :
    s.Close e x ↔ NearLat s.step ((1.5-e/2)*s.pitch) (x - s.start) := by
  simp only [Ticks.Close,Ticks.center,sub_add_eq_sub_sub]
  rfl

def hereR (u : Seed ℝ) (l : Label ℝ) (i : Bool) (d : ℝ) (x : V 4) :=
  u.NearR l.slot.chord d (u.pen.qR i x)

namespace Plate

variable (h : Plate s u t) {x : KV 4} {y : Hy (V 4)} (hx : Spot x t y) {i : Bool}
include h hx

private theorem diff (i : Bool) {j : K} {z : Hy ℝ} (hj : Reads j z) :
    Reads (s.pen.q i x - j) (u.pen.qR i y - z - t) :=
  ((h.penTime i hx).sub hj).congr (.of_forall (sub_right_comm ..))

variable {l : Label K} {l' : Hy (Label ℝ)}

theorem here_back (hl : Reads l.slot.chord l'.slot.chord) (hb : Reads b d) (he : b ≤ e)
    (hn : Ev (hereR u l' i d y)) :
    s.Here l i e x :=
  lat_back h.dial.period_pos h.dial.period (hb.mul h.dial.pitch)
    (h.diff hx i (h.dial.center hl)) h.slide
    (mul_le_mul_of_nonneg_right he h.good.pitch_pos.le)
    (hn.mono fun g => (near_iff u ..).mp g)

theorem here_ev (hl : Reads l.slot.chord l'.slot.chord) (hb : Reads b d) (he : e < b)
    (hn : s.Here l i e x) :
    Ev (hereR u l' i d y) :=
  (lat_ev h.dial.period (hb.mul h.dial.pitch)
    (h.diff hx i (h.dial.center hl)) h.slide
    (mul_lt_mul_of_pos_right he h.good.pitch_pos) hn).mono fun g => (near_iff u ..).mpr g

omit hx in
private theorem close_width (hb : Reads b d) :
    Reads ((1.5-b/2)*s.pitch) ((1.5-d/2)*u.pitch) :=
  ((dec ..).sub (hb.div (.ofNat 2) (by norm_num))).mul h.dial.pitch

theorem close_back (hb : Reads b d) (he : e < b)
    (hn : Ev (u.CloseR d (u.pen.qR i y))) :
    s.Close e (s.pen.q i x) :=
  (closeK s ..).mpr (lat_back h.dial.step_pos h.dial.step (h.close_width hb)
    (h.diff hx i h.dial.start) (h.dial.slide h.slide)
    (mul_le_mul_of_nonneg_right (by linarith only [he]) h.good.pitch_pos.le)
    (hn.mono fun g => (closeR u ..).mp g))

theorem close_ev (hb : Reads b d) (he : b < e)
    (hn : s.Close e (s.pen.q i x)) :
    Ev (u.CloseR d (u.pen.qR i y)) :=
  (lat_ev h.dial.step (h.close_width hb) (h.diff hx i h.dial.start) (h.dial.slide h.slide)
    (mul_lt_mul_of_pos_right (by linarith only [he]) h.good.pitch_pos)
    ((closeK s ..).mp hn)).mono fun g => (closeR u ..).mpr g

end Plate

/-! ## Photon region -/

variable {x : TS K} {y : Hy (TS ℝ)}

omit [Zoom] in
theorem seat_radius (s : Seed ℝ) (x : TS ℝ) :
    Ax.srad (s.seatR x) = |s.m| * |x.2.1 1| := by
  rw [Ticks.seatR,srad_scale,Ax.srad,Ax.polar,sp_tx,rad_smul,Ax.rad_unit,mul_one]
  rfl

-- Elementary bounds on raw coordinates.

omit [Zoom] in
theorem rink_bounds {s : Seed ℝ} (h : s.GoodR) {x : TS ℝ}
    {e : ℝ} (he : -2 ≤ e) (hx : x ∈ rinkR s e) :
    |x.2.1 1| ≤ Real.pi/2 / s.m ∧ |x.2.1 2| ≤ 2 ∧ ∀ i, |x.2.2 i| ≤ 100 := by
  obtain ⟨⟨⟨hl,hr⟩,hy,hc,_,hp⟩,_,hg⟩ := hx
  rw [seat_radius, abs_of_pos h.m_pos] at hg
  refine ⟨(le_div_iff₀' h.m_pos).mpr hg, by linarith only [hy,he], ?_⟩
  have hn : 0 ≤ x.IR := Real.sqrt_nonneg _
  have hI : x.IR ≤ 100 := by
    rcases hn.eq_or_lt with h0|hi
    · linarith only [h0]
    · have hw : 0.05 ≤ x.cR := by linarith only [hc,he]
      have hw' := (le_div_iff₀ hi).mp hw
      linarith only [hw',hr,he]
  intro i; fin_cases i
  · change |x.2.2 0| ≤ 100
    exact abs_le.mpr ⟨by linarith only [he,hr],by linarith only [he,hl]⟩
  · have ha : (0.003 - 0.001*e)*s.scale ≤ 1 :=
      (mul_le_mul (show 0.003 - 0.001*e ≤ 1 by linarith only [he]) h.scale_le
        h.scale_pos.le zero_le_one).trans (by norm_num)
    exact hp.trans ((mul_le_of_le_one_left hn ha).trans hI)
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) hI
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem Lens.find_shot (h : Lens s u b d) (hb : -1 ≤ b)
    (hy : Ev (y ∈ rinkR u d)) :
    ∃ x : TS K, ∃ t φ : Hy ℝ, Shot s u t φ x y := by
  obtain ⟨z,τ,hz,hτ⟩ := h.dial.opt_time.mod_slide y.1
  let t : Hy ℝ := τ * u.m
  have ht : Ev (Slides u.period t ∧ t/u.m = τ) := by
    filter_upwards [hτ,h.dial.raw] with _ hτ g
    obtain ⟨n,hn⟩ := hτ
    exact ⟨⟨n,by dsimp [t]; rw [hn,mul_assoc,div_mul_cancel₀ _ g.m_pos.ne']⟩,
      mul_div_cancel_right₀ _ g.m_pos.ne'⟩
  obtain ⟨a,φ,ha,hφ⟩ := mod_slide_scalar (mul_pos zero_lt_two K.pi_pos)
    ((Reads.ofNat 2).mul .pi_const) (y.2.1 0)
  have hd := evLE (Reads.ofNat 2).neg h.retreat (by linarith only [hb])
  have hw := ((h.dial.raw.and hd).and hy).mono fun g => rink_bounds g.1.1 g.1.2 g.2
  obtain ⟨r,hr⟩ := (mod_of_abs (pi2.div h.dial.m h.good.m_pos.ne').moderate
    (hw.mono (·.1))).exists_value
  obtain ⟨l,hl⟩ := (mod_of_abs (.const _) (hw.mono (·.2.1))).exists_value
  refine ⟨(z,vec3 a r l,fun i => K.of (y.2.2 i)),t,φ,
    ⟨⟨h.toPrinted,ht.mono (·.1)⟩,hφ⟩,?_⟩
  change Reads _ (y.1 - t/u.m,y.2.1 - vec3 φ 0 0,y.2.2 - 0)
  simp only [sub_zero]
  refine (hz.congr (ht.mono fun g => by rw [g.2])).pair (.pair ?_
    (fun i => (mod_of_abs (.const _) (hw.mono fun g => g.2.2 i)).reads))
  intro i
  fin_cases i
  · exact ha
  · exact hr.congr (.of_forall (sub_zero _).symm)
  · exact hl.congr (.of_forall (sub_zero _).symm)

private theorem band_mom (he : -1 ≤ e) (hp : 0.5 + 0.1 * e ≤ -x.2.2 0) :
    x.2.2 0 ≠ 0 := by linarith only [he,hp]

theorem rink_mom (he : -1 ≤ e) (hx : x ∈ s.Rink e) : x.2.2 0 ≠ 0 :=
  band_mom he hx.1.1.1

private theorem band_cos (he : -1 ≤ e) (hl : |x.2.1 2| ≤ 1.54 - 0.001 * e) :
    K.cos (x.2.1 2) ≠ 0 := by
  obtain ⟨z,hz⟩ := exists_reads (x.2.1 2)
  have hm : Ev (|z| ≤ 1.55) :=
    evLE hz.abs (show Reads 1.55 1.55 from dec ..) (by linarith only [he,hl])
  have hp : 0 < K.real (Real.cos 1.55) := by
    have := K.real_strictMono
      (Real.cos_pos_of_mem_Ioo (x:=1.55) (by constructor <;> linarith only [Real.pi_gt_d2]))
    rwa [map_zero] at this
  refine (hp.trans_le ((Reads.real _).le hz.cos ?_)).ne'
  filter_upwards [hm] with _ hm
  rw [← Real.cos_abs z]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_gt_d2]) hm

namespace Lens

variable (h : Lens s u b d)
include h

private theorem lo :
    Reads (0.5 + 0.1 * b) (0.5 + 0.1 * d) :=
  (dec ..).add ((dec ..).mul h.retreat)

private theorem hi :
    Reads (2 - 0.1 * b) (2 - 0.1 * d) :=
  (Reads.ofNat 2).sub ((dec ..).mul h.retreat)

private theorem lat :
    Reads (1.54 - 0.001 * b) (1.54 - 0.001 * d) :=
  (dec ..).sub ((dec ..).mul h.retreat)

private theorem angle :
    Reads (0.062 + 0.001 * b) (0.062 + 0.001 * d) :=
  (dec ..).add ((dec ..).mul h.retreat)

private theorem rad :
    Reads ((0.003 - 0.001 * b) * s.scale) ((0.003 - 0.001 * d) * u.scale) :=
  ((dec ..).sub ((dec ..).mul h.retreat)).mul h.dial.scale

private theorem dist (hx : Shot s u t φ x y) (hc : Reads x.c y.cR) :
    Reads |x.2.1 1 + s.boost (x.2.1 2) - 3 - s.scale * x.c|
      |y.2.1 1 + u.boost (y.2.1 2) - 3 - u.scale * y.cR| :=
  (((hx.radius.add (h.boost.models trivial hx.lat)).sub (.ofNat 3)).sub
    (h.dial.scale.mul hc)).abs

theorem rink (hb : -1 ≤ b) (he : e ≤ b) (hx : Shot s u t φ x y)
    (hy : Ev (y ∈ rinkR u d)) :
    x ∈ s.Rink e := by
  have p := (hx.mom.apply 0).neg
  have hlo := h.lo.le p (hy.mono (·.1.1.1))
  have hhi := p.le h.hi (hy.mono (·.1.1.2))
  have hlat := hx.lat.abs.le h.lat (hy.mono (·.1.2.1))
  have hn := band_mom hb hlo
  have hc := band_cos hb hlat
  have hr := (hx.toStrip.focus_c hn hc).reads hx.reads
  have hI := (hx.toStrip.focus_I hn hc).reads hx.reads
  have ha := h.angle.le hr (hy.mono (·.1.2.2.1))
  have hd := (h.dist hx hr).le h.rad (hy.mono (·.1.2.2.2.1))
  have hp := (hx.mom.apply 1).abs.le (h.rad.mul hI) (hy.mono (·.1.2.2.2.2))
  have hs : (0.003 - 0.001*b)*s.scale ≤ (0.003 - 0.001*e)*s.scale :=
    mul_le_mul_of_nonneg_right (by gcongr) h.good.scale_pos.le
  exact ⟨⟨⟨le_trans (by gcongr) hlo, hhi.trans (by gcongr)⟩, hlat.trans (by gcongr),
    le_trans (by gcongr) ha, hd.trans hs,
    hp.trans (mul_le_mul_of_nonneg_right hs (Strip.Ipos hn hc).le)⟩,
    h.lane he hx.spot (hy.mono (·.2))⟩

theorem back_rink (hb : -1 ≤ b) (he : e < b) (hy : Ev (y ∈ rinkR u d)) :
    ∃ t φ : Hy ℝ, ∃ x : TS K, Shot s u t φ x y ∧ x ∈ s.Rink e :=
  let ⟨x,t,φ,hx⟩ := h.find_shot hb hy
  ⟨t,φ,x,hx,h.rink hb he.le hx hy⟩

theorem rink_ev (hb : -1 ≤ b) (he : b < e)
    (hx : x ∈ s.Rink e) (hy : Shot s u t φ x y)
    (ht : Ev (Ax.srad (u.seatR y) ≤ Real.pi/2)) :
    Ev (y ∈ rinkR u d) := by
  obtain ⟨⟨⟨lo,hi⟩,lat,angle,dist,pr⟩,lane⟩ := hx
  have hn := band_mom (hb.trans he.le) lo
  have hc := band_cos (hb.trans he.le) lat
  have hr := (hy.toStrip.focus_c hn hc).reads hy.reads
  have hI := (hy.toStrip.focus_I hn hc).reads hy.reads
  have hs : (0.003 - 0.001*e)*s.scale < (0.003 - 0.001*b)*s.scale :=
    mul_lt_mul_of_pos_right (by gcongr) h.good.scale_pos
  have p := (hy.mom.apply 0).neg
  refine Ev.and (Ev.and (Ev.and ?_ ?_) (Ev.and ?_ (Ev.and ?_ (Ev.and ?_ ?_))))
    (h.lane_ev he lane hy.spot ht)
  · exact evLE h.lo p (lt_of_lt_of_le (by gcongr) lo)
  · exact evLE p h.hi (hi.trans_lt (by gcongr))
  · exact evLE hy.lat.abs h.lat (lat.trans_lt (by gcongr))
  · exact evLE h.angle hr (lt_of_lt_of_le (by gcongr) angle)
  · exact evLE (h.dist hy hr) h.rad (dist.trans_lt hs)
  · exact evLE (hy.mom.apply 1).abs (h.rad.mul hI)
      (pr.trans_lt (mul_lt_mul_of_pos_right hs (Strip.Ipos hn hc)))

-- We can meet the upper wall exactly even at the seat.

private theorem wall_seat (ht : srad (s.seat x) = K.pi/2) :
    ∃ y : Hy (TS ℝ), Reads x y ∧ Ev (Ax.srad (u.seatR y) = Real.pi/2) := by
  obtain ⟨y,hy⟩ := exists_reads x
  have hr := (h.shot hy).spot.radius
  rw [ht] at hr
  have hp := half_pos K.pi_pos
  let c : Hy ℝ := Real.pi/2 / Ax.srad (u.seatR y)
  have hc : Reads (1:K) c := by simpa only [div_self hp.ne'] using pi2.div hr hp.ne'
  refine ⟨(y.1,c • y.2.1,y.2.2),hy.fst.pair (.pair ?_ hy.snd.snd),?_⟩
  · simpa only [one_smul] using hc.smul hy.snd.fst
  · filter_upwards [hr.ev_pos hp,hc.ev_pos one_pos] with _ h g
    simp only [seat_radius,Pi.smul_apply,smul_eq_mul]
    rw [abs_mul,abs_of_pos g,
      mul_left_comm,←seat_radius u y]
    exact div_mul_cancel₀ _ h.ne'

theorem lift_rink (hb : -1 ≤ b) (he : b < e) (hx : x ∈ s.Rink e) :
    ∃ y : Hy (TS ℝ), Reads x y ∧ Ev (y ∈ rinkR u d) := by
  rcases hx.2.2.eq_or_lt with ht|ht
  · obtain ⟨y,hy,hz⟩ := h.wall_seat ht
    exact ⟨y,hy,h.rink_ev hb he hx (h.shot hy) (hz.mono Eq.le)⟩
  · obtain ⟨y,hy⟩ := exists_reads x
    exact ⟨y,hy,h.rink_ev hb he hx (h.shot hy) (evLE (h.shot hy).spot.radius pi2 ht)⟩

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
