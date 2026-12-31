module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Screen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Private beams: apertures and decks

For ADS (`tprivate`). Having computed the geometry and calibration of
the beams, we next exploit their footprints and built-in translation.
We handle the apertures, deck and registration conditions; this includes
the ordering that will later allow erosion of the beams.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped KSolve KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]
open Set Function ZoomCalc.BigZ DSL Stave Relay.Lens Wing

variable {ρ : Type}
local notation "V" => (ρ → K)

variable {w : ℝ} {g : Grade} {c : Setup K} {L : (ρ → K) → Load K}
variable {m : Mount K} {a U : Space K}

/-! ## Shading -/

namespace Shade
variable {i j x y : K}

theorem mul (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : x*y ∈ Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

theorem left (h : 0 < x*y) (hx : x ∈ Icc 0 1) : 0 < x :=
  lt_of_le_of_ne hx.1 (left_ne_zero_of_mul h.ne').symm

theorem right (h : 0 < x*y) (hx : x ∈ Icc 0 1) : 0 < y :=
  pos_of_mul_pos_right h hx.1

theorem bright (h : Bright x) : 0 < x :=
  let ⟨_,pos,le⟩ := h
  ((map_zero K.real).symm.trans_lt (K.real_strictMono pos)).trans_le le

theorem ramp_range (i j x) : ramp ops i j x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _,K.smoothTransition.le_one _⟩

theorem ramp_left (h : i < j) (hx : x ≤ i) : ramp ops i j x = 0 :=
  K.smoothTransition.zero_of_nonpos (by ksolve [h,hx])

theorem ramp_right (h : i < j) (hx : j ≤ x) : ramp ops i j x = 1 :=
  K.smoothTransition.one_of_one_le (by ksolve [h,hx])

theorem ramp_down (h : i < j) (hx : x ≤ i) : ramp ops j i x = 1 :=
  K.smoothTransition.one_of_one_le (by ksolve [h,hx])

theorem ramp_start (h : i < j) (hx : 0 < ramp ops i j x) : i ≤ x :=
  le_of_not_gt fun l => hx.ne' (ramp_left h l.le)

theorem ramp_end (h : i < j) (hx : 0 < ramp ops j i x) : x ≤ j :=
  le_of_not_gt fun l => hx.ne' (K.smoothTransition.zero_of_nonpos (by ksolve [h,l]))

theorem ramp_mono (h : i < j) : Monotone (ramp ops i j) :=
  fun _ _ e => K.smoothTransition.monotone (by ksolve [h,e])

theorem ramp_anti (h : i < j) : Antitone (ramp ops j i) :=
  fun _ _ e => K.smoothTransition.monotone (by ksolve [h,e])

theorem cutoff_range (i j x) : cutoff ops i j x ∈ Icc 0 1 :=
  mul (ramp_range ..) (ramp_range ..)

theorem cutoff_wide (h : i < j) (hx : 0 < cutoff ops i j x) : |x| ≤ j := by
  have p := ramp_end h (left hx (ramp_range ..))
  have q := ramp_end h (right hx (ramp_range ..))
  ksolve [p,q]

theorem cutoff_full (h : i < j) (hx : |x| ≤ i) : cutoff ops i j x = 1 := by
  rw [cutoff,ramp_down h (abs_le.mp hx).2,ramp_down h (by ksolve [hx]),one_mul]

theorem radial (hp : 0 ≤ i) (h : i < j) (x) :
    cutoff ops i j x = ramp ops j i |x| := by
  rw [cutoff]
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e,ramp_down h (show -x ≤ i by karith [hp,e]),mul_one]
  · rw [abs_of_nonpos e,ramp_down h (e.trans hp),one_mul]

theorem cutoff_le (h : 0 ≤ i ∧ i < j) (e : |y| ≤ |x|) :
    cutoff ops i j x ≤ cutoff ops i j y := by
  rw [radial h.1 h.2,radial h.1 h.2]
  exact ramp_anti h.2 e

theorem band_range (m i j p q r s y) : Mount.band m ops i j p q r s y ∈ Icc 0 1 := by
  unfold Mount.band
  split
  · exact cutoff_range ..
  · exact mul (ramp_range ..) (ramp_range ..)

variable {p q r s : K}

theorem band_wide (hl : 0 < m.ℓ) (h : i < j ∧ q < p ∧ r < s)
    (hy : 0 < m.band ops i j p q r s y) : m.Band j q s y := by
  rw [Mount.Band]
  rw [Mount.band] at hy
  split at hy
  · rename_i ht
    rw [ite_eq_left ht]
    exact cutoff_wide (mul_lt_mul_of_pos_right h.1 hl) hy
  · rename_i ht
    rw [ite_eq_right ht]
    exact ⟨ramp_start (mul_lt_mul_of_pos_right h.2.1 hl) (left hy (ramp_range ..)),
      ramp_end h.2.2 (right hy (ramp_range ..))⟩

theorem band_full (hl : 0 < m.ℓ) (h : i < j ∧ q < p ∧ r < s)
    (hy : m.Band i p r y) : m.band ops i j p q r s y = 1 := by
  rw [Mount.Band] at hy
  rw [Mount.band]
  split at hy
  · rename_i ht
    rw [ite_eq_left ht]
    exact cutoff_full (mul_lt_mul_of_pos_right h.1 hl) hy
  · rename_i ht
    rw [ite_eq_right ht,ramp_right (mul_lt_mul_of_pos_right h.2.1 hl) hy.1,
      ramp_down h.2.2 hy.2,mul_one]

theorem lamp_range (m i j p q r s t u) (a : Space K) :
    Mount.band m ops i j p q r s (a 2) * cutoff ops t u (a 3) ∈ Icc 0 1 :=
  mul (band_range ..) (cutoff_range ..)

variable {t u : K}

theorem wide
    (ha : 0 < m.band ops i j p q r s (a 2) * cutoff ops t u (a 3))
    (hl : 0 < m.ℓ) (h : (i < j ∧ q < p ∧ r < s) ∧ t < u) :
    a ∈ m.stamp j q s u :=
  ⟨band_wide hl h.1 (left ha (band_range ..)), cutoff_wide h.2 (right ha (band_range ..))⟩

theorem full (hl : 0 < m.ℓ) (h : (i < j ∧ q < p ∧ r < s) ∧ t < u)
    (ha : a ∈ m.stamp i p r t) :
    m.band ops i j p q r s (a 2) * cutoff ops t u (a 3) = 1 := by
  rw [band_full hl h.1 ha.1, cutoff_full h.2 ha.2,mul_one]

theorem stretch (h : 0 ≤ t ∧ t < u) (hx : x ∈ uIcc 0 (a 3)) :
    m.band ops i j p q r s (a 2) * cutoff ops t u (a 3) ≤
      m.band ops i j p q r s (a 2) * cutoff ops t u x :=
  mul_le_mul_of_nonneg_left (cutoff_le h (abs_prefix hx)) (band_range ..).1

theorem canvas (m a) : Mount.canvas m ops a ∈ Icc 0 1 := lamp_range ..
theorem ink (m a) : Mount.ink m ops a ∈ Icc 0 1 := lamp_range ..
theorem light (m a) : Mount.light m ops a ∈ Icc 0 1 := lamp_range ..

theorem canvas_stretch (m) (hx : x ∈ uIcc 0 (a 3)) :
    Mount.canvas m ops a ≤ m.canvas ops (setTime a x) := by
  rw [Mount.canvas,Mount.canvas,set₂,set₃]
  exact stretch (by ksolve []) hx

theorem ink_stretch (m) (hx : x ∈ uIcc 0 (a 3)) :
    Mount.ink m ops a ≤ m.ink ops (setTime a x) := by
  rw [Mount.ink,Mount.ink,set₂,set₃]
  exact stretch (by ksolve []) hx

theorem awake (c : Setup K) : c.awakeVal ∈ Icc 0 1 := by
  unfold Setup.awakeVal
  split <;> exact mem_Icc.mpr (by ksolve [])

theorem awake_one (h : 0 < c.awakeVal) : c.awakeVal = 1 := by
  unfold Setup.awakeVal at *
  split at h
  · rename_i t
    rw [ite_eq_left t]
  · exact absurd h (lt_irrefl _)

end Shade

def Mount.canvasLot (m : Mount K) := m.stamp 0.49 1.8 0.72 1.35

namespace Tuned
variable (h : Tuned w g m)
include h

theorem ink_line (ha : 0 < m.ink ops a) : m.Line a := by
  rw [Mount.ink] at ha
  exact h.stamp_mono (Shade.wide ha h.length.1 (by ksolve [])) (by ksolve [])

theorem canvas_lot (ha : 0 < m.canvas ops a) : a ∈ m.canvasLot := by
  rw [Mount.canvas] at ha
  exact Shade.wide ha h.length.1 (by ksolve [])

theorem lot_abs (ha : a ∈ m.canvasLot) : |a 2| ≤ 0.72 :=
  h.band_abs ha.1 (by ksolve [])

theorem lot_line (ha : a ∈ m.canvasLot) : m.Line a :=
  h.stamp_mono ha (by ksolve [])

theorem canvas_light (ha : 0 < m.canvas ops a) : m.light ops a = 1 := by
  rw [Mount.light]
  exact Shade.full h.length.1 (by ksolve []) (h.stamp_mono (h.canvas_lot ha) (by ksolve []))

theorem light_ink (ha : 0 < m.light ops a) : m.ink ops a = 1 := by
  rw [Mount.light] at ha
  rw [Mount.ink]
  exact Shade.full h.length.1 (by ksolve [])
    (h.stamp_mono (Shade.wide ha h.length.1 (by ksolve [])) (by ksolve []))

theorem shine_canvas (ha : 0 < m.shine ops (a 2)) (hs : |a 3| ≤ 0.01) :
    m.canvas ops a = 1 := by
  rw [Mount.shine] at ha
  have p := Shade.band_wide h.length.1 (by ksolve []) ha
  rw [Mount.canvas]
  exact Shade.full h.length.1 (by ksolve [])
    ⟨h.band_mono p (by ksolve []), by ksolve [hs]⟩

variable {s : K}

theorem hinge_gap : -0.02 * m.ℓ < 0.02 * m.ℓ := by karith [h.length.1]
theorem gate_gap : 0.05 * m.ℓ < 0.1 * m.ℓ := by karith [h.length.1]

theorem hinge : Monotone (m.hinge ops) := Shade.ramp_mono h.hinge_gap

theorem gate : Antitone (m.gate ops) := Shade.ramp_anti h.gate_gap

theorem plus (hs : m.hinge ops s ≠ 1) : m.gate ops s = 1 := by
  have t : s < 0.02 * m.ℓ :=
    lt_of_not_ge fun p => hs (Shade.ramp_right h.hinge_gap p)
  exact Shade.ramp_down h.gate_gap (by karith [t,h.length.1])

theorem minus (hs : m.hinge ops s ≠ 0) : m.gate ops (-s) = 1 := by
  have t : -0.02 * m.ℓ < s :=
    lt_of_not_ge fun p => hs (Shade.ramp_left h.hinge_gap p)
  exact Shade.ramp_down h.gate_gap (by karith [t,h.length.1])

theorem zero_hinge : m.hinge ops (-0.01) = 0 :=
  Shade.ramp_left h.hinge_gap (by ksolve [h.length])

theorem one_hinge : m.hinge ops 0.01 = 1 :=
  Shade.ramp_right h.hinge_gap (by ksolve [h.length])

end Tuned

/-! ## Crossing order along lines -/

/-- Useful velocity cone. -/
structure ConeVel (v : Space K) : Prop where
  x : 0.99 ≤ v 2 ∧ v 2 ≤ 1.01
  y : |v 3| ≤ 0.002
  t : |v 0| ≤ 1.01
  z : |v 1| ≤ 1.01

/-- Cone secant. -/
def Separate (U U' : Space K) (s : K) : Prop :=
  ∃ v : Space K, ConeVel v ∧ ∀ i, U i - U' i = v i * s

namespace Separate
variable {s t : K} {U' : Space K}

theorem x (h : Separate U U' s) :
    0.99 * |s| ≤ |U 2 - U' 2| ∧ |U 2 - U' 2| ≤ 1.01 * |s| := by
  obtain ⟨_,p,e⟩ := h
  rw [e,abs_mul]
  ksolve [p.x]

theorem y (h : Separate U U' s) : |U 3 - U' 3| ≤ 0.002 * |s| := by
  obtain ⟨_,p,e⟩ := h
  rw [e,abs_mul]
  ksolve [p.y]

theorem order (h : Separate U U' s) :
    (0 ≤ s → U' 2 ≤ U 2) ∧ (s ≤ 0 → U 2 ≤ U' 2) := by
  obtain ⟨_,p,e⟩ := h
  constructor <;> intro i <;> ksolve [p.x,e 2,i]

theorem start (h : Separate U (launch a) s) (hs : |s| ≤ 1.35)
    (ha : |a 2| ≤ 0.72) : |U 2| ≤ 2 ∧ |U 3| ≤ 0.78 := by
  have x : |U 2 - 0| ≤ 1.01 * |s| := h.x.2
  have y : |U 3 - a 2| ≤ 0.002 * |s| := h.y
  ksolve [x,y,hs,ha]

theorem mer_start (h : Separate U (launch a) s) (hs : |s| ≤ 0.01)
    (ha : |a 2| ≤ 0.72) : mer U ≤ 0.85 := by
  have x : |U 2 - 0| ≤ 1.01 * |s| := h.x.2
  exact mer_le (show |U 2| ≤ 0.02 by ksolve [x,hs])
    (h.start (hs.trans (by karith)) ha).2 (by karith) (by karith)

theorem leads (h0 : Separate U (launch a) s) (h1 : Separate U' (launch a) t)
    (h : Separate U U' (s-t)) (hs : s ∈ uIcc 0 t) (ht : |t| ≤ 1.35) (ha : |a 2| ≤ 0.72) :
    Leads U U' := by
  have c := h0.start ((abs_prefix hs).trans ht) ha
  have d := h1.start ht ha
  refine ⟨mer_le c.1 c.2 (by karith) (by karith), mer_le d.1 d.2 (by karith) (by karith),
    c.2, d.1, ?_, by ksolve [h.x,h.y], ?_⟩
  · rcases mem_uIcc.mp hs with e|e
    · exact mem_uIcc.mpr (.inl ⟨h0.order.1 e.1,h.order.2 (sub_nonpos.mpr e.2)⟩)
    · exact mem_uIcc.mpr (.inr ⟨h.order.1 (sub_nonneg.mpr e.1),h0.order.2 e.2⟩)
  · have hx := h.x
    obtain ⟨_,p,e⟩ := h
    rw [e 0,e 1,abs_mul,abs_mul]
    ksolve [hx,p.t,p.z]

variable [IntegrationTheory]

private theorem slope {f d : K → K}
    (hf : Lifts f) (hd : ∀ x, HasDifZ f x 1 (d x)) (s t) :
    ∃ x ∈ uIcc s t, f s - f t = d x * (s-t) := by
  rcases lt_trichotomy s t with h|h|h
  · obtain ⟨x,p,e⟩ := mean_valueZ h (hf.mono (subset_univ _)) (fun x _ => hd x)
    exact ⟨x, mem_uIcc.mpr (.inl ⟨p.1.le,p.2.le⟩), by karith [e]⟩
  · subst t
    exact ⟨s, left_mem_uIcc, by karith⟩
  · obtain ⟨x,p,e⟩ := mean_valueZ h (hf.mono (subset_univ _)) (fun x _ => hd x)
    exact ⟨x, mem_uIcc.mpr (.inr ⟨p.1.le,p.2.le⟩), e⟩

theorem of_cone {f d : K → Space K} (hf : Lifts f) (hd : ∀ x, HasDifZ f x 1 (d x))
    (hc : ∀ x ∈ uIcc s t, ConeVel (d x)) : Separate (f s) (f t) (s-t) := by
  choose x p e using fun i => slope (hf.apply i) (fun z => (hd z).apply i) s t
  have c i := hc _ (p i)
  exact ⟨fun i => d (x i) i, ⟨(c _).x,(c _).y,(c _).t,(c _).z⟩,e⟩

end Separate

theorem has_time (a x) :
    HasDifZ (setTime a) x 1 (Pi.single 3 1) := by
  apply hasDifZ_pi_iff.mpr
  exact four (.const _) (.const _) (.const _) .id

namespace ReadyPath
variable (h : ReadyPath w g c L)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)

variable [GenericTheory]

theorem cone_vel (v) (ha : c.mount.Line a) :
    ConeVel (pd 3 (ℱ v).trail a) := by
  have y := h.tune.line_abs ha
  have hx := h.tune.vel_x (a := a) (y.trans (by karith))
  have e := (h.ray v ha).near_vel.trans ((g.nat _).symm.trans_le
    ((g.thin (by decide)).trans (show _ ≤ 0.0001 by karith)))
  have d := close_coord e
  have b (i) : |pd 3 (ℱ v).trail a i| ≤ 1.01 := by
    ksolve [d i, (abs_apply_le_size _ i).trans (h.tune.vel_size a)]
  exact ⟨by ksolve [hx,d 2,b 2], by ksolve [h.tune.vel_y y,d 3],b _,b _⟩

variable [Finite ρ] [ArcTheory] [IntegrationTheory] {s : K}

theorem secant (v) (ha : c.mount.Line a) (hs : s ∈ uIcc 0 (a 3)) :
    Separate ((ℱ v).trail (setTime a s)) ((ℱ v).trail a) (s-a 3) := by
  have hf : Lifts (fun x => (ℱ v).trail (setTime a x)) :=
    h.law.trail.lifts.comp (f := fun x => (v, setTime a x))
      (.pair (.const _) (lifts_vec (.const _) (.const _) (.const _) .id))
      (mapsTo_univ ..)
  have p := Separate.of_cone (s := s) (t := a 3) hf
    (fun x => (has_time a x).comp (h.trail_at v _))
    (fun x hx => h.cone_vel v (line_time ha ((uIcc_subset_uIcc hs right_mem_uIcc) hx)))
  rw [setTime_self] at p
  exact p

theorem depart (v) (ha : c.mount.Line a) :
    Separate ((ℱ v).trail a) (launch a) (a 3) := by
  have l : (ℱ v).trail (setTime a 0) = launch a := congrArg Prod.fst (h.ray v ha).launch_eq
  have p := h.secant v ha left_mem_uIcc
  rw [l] at p
  obtain ⟨d,c,e⟩ := p
  exact ⟨d,c,fun i => by karith [e i]⟩

theorem leads (v) (ha : a ∈ c.mount.canvasLot) (hs : s ∈ uIcc 0 (a 3)) :
    Leads ((ℱ v).trail (setTime a s)) ((ℱ v).trail a) := by
  have p := h.tune.lot_line ha
  have q := h.depart v (line_time p hs)
  rw [launch_setTime,set₃] at q
  exact q.leads (h.depart v p) (h.secant v p hs) hs ha.2 (h.tune.lot_abs ha)

end ReadyPath

/-! ## The commissioned inputs -/

structure Commission (w : ℝ) (g : Grade) (c : Setup K) (L : V → Load K)
    (D : Set K) (r : Gear) : Prop extends ReadyPath w g c L where
  kit : Fit w D c L r

namespace Commission
variable {D : Set K} {r : Gear}
variable (h : Commission w g c L D r)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)
local notation "𝕮" v:max => Shot.chart (c.shot (L v))

theorem wall (v) : Wall D (L v) := h.kit.wallSlice v

variable {v : ρ → K}

theorem canvas (v a) : c.canvas ops (L v) (ℱ v) a ∈ Icc 0 1 :=
  Shade.mul (Shade.mul (Shade.awake _) (Shade.canvas ..)) ((h.wall v).wall _)

theorem light (v a) : c.light ops (L v) (ℱ v) a ∈ Icc 0 1 :=
  Shade.mul (Shade.mul (Shade.awake _) (Shade.light ..)) ((h.wall v).wallLight _)

theorem canvas_pos (ha : 0 < c.canvas ops (L v) (ℱ v) a) :
    a ∈ c.mount.canvasLot ∧ c.light ops (L v) (ℱ v) a = 1 := by
  rw [Setup.canvas] at ha
  have awake := Shade.awake c
  have p := Shade.mul awake (Shade.canvas c.mount a)
  have q := Shade.left ha p
  have b := Shade.right q awake
  refine ⟨h.tune.canvas_lot b,?_⟩
  rw [Setup.light,Shade.awake_one (Shade.left q awake), h.tune.canvas_light b,
    (h.wall v).light (Shade.right ha p),one_mul,one_mul]

theorem light_pos (ha : 0 < c.light ops (L v) (ℱ v) a) :
    c.mount.ink ops a = 1 := by
  rw [Setup.light] at ha
  have p := Shade.left ha (Shade.mul (Shade.awake _) (Shade.light ..))
  exact h.tune.light_ink (Shade.right p (Shade.awake _))

variable {u : Coord K} {s : K}

theorem footprint (hu : 0 < (𝕊 v).ink u) : c.mount.Line (c.into u) :=
  h.tune.ink_line hu

theorem lit (hu : 0 < (𝕮 v).light u) : c.mount.Line (c.into u) :=
  h.tune.ink_line (by rw [h.light_pos hu]; exact zero_lt_one)

theorem filled (hu : (𝕊 v).Filled u) : c.mount.Line (c.into u) :=
  h.footprint (Shade.bright hu)

theorem scale_prefix (hs : s ∈ uIcc 0 u.2) : s/c.len ∈ uIcc 0 (c.into u 3) := by
  rw [into_s]
  rcases mem_uIcc.mp hs with ⟨x,y⟩ | ⟨x,y⟩
  · exact mem_uIcc.mpr (.inl ⟨div_nonneg x h.len_pos.le,
      div_le_div_of_nonneg_right y h.len_pos.le⟩)
  · exact mem_uIcc.mpr (.inr ⟨div_le_div_of_nonneg_right x h.len_pos.le,
      div_nonpos_of_nonpos_of_nonneg y h.len_pos.le⟩)

theorem stretch (v) (hs : s ∈ uIcc 0 u.2) :
    (𝕊 v).ink u ≤ (𝕊 v).ink (u.1,s) := by
  change c.mount.ink ops (c.into u) ≤ c.mount.ink ops (c.into (u.1,s))
  rw [into_set c u s]
  exact Shade.ink_stretch _ (h.scale_prefix hs)

theorem extent (hu : (𝕊 v).Filled u) : Price (-fee w) u.2 := by
  have p := (h.filled hu).2
  rw [into_s] at p
  exact (price_of_abs (by ksolve [p,h.len,h.len_pos])).mono (neg_nonpos.mpr h.fee_nn)

variable [Finite ρ] [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem prefix_canvas (v) (hs : s ∈ uIcc 0 (a 3)) :
    c.canvas ops (L v) (ℱ v) a ≤ c.canvas ops (L v) (ℱ v) (setTime a s) := by
  rcases le_or_gt (c.canvas ops (L v) (ℱ v) a) 0 with z|p
  · exact z.trans (h.canvas ..).1
  have wall := (h.wall v).decay (h.leads v (h.canvas_pos p).1 hs)
  have e := mul_le_mul_of_nonneg_left (Shade.canvas_stretch c.mount hs) (Shade.awake c).1
  exact mul_le_mul e wall ((h.wall v).wall _).1
    (Shade.mul (Shade.awake c) (Shade.canvas ..)).1

theorem stretch_canvas (v) (hs : s ∈ uIcc 0 u.2) :
    (𝕊 v).canvas u ≤ (𝕊 v).canvas (u.1,s) := by
  change c.canvas ops (L v) (ℱ v) (c.into u) ≤ c.canvas ops (L v) (ℱ v) (c.into (u.1,s))
  rw [into_set c u s]
  exact h.prefix_canvas v (h.scale_prefix hs)

theorem between (v l) {x y z} (hx : x ≤ y) (hz : y ≤ z) :
    min ((𝕊 v).canvas (l,x)) ((𝕊 v).canvas (l,z)) ≤ (𝕊 v).canvas (l,y) := by
  rcases le_total 0 y with p|p
  · exact (min_le_right ..).trans (h.stretch_canvas v (mem_uIcc.mpr (.inl ⟨p,hz⟩)))
  · exact (min_le_left ..).trans (h.stretch_canvas v (mem_uIcc.mpr (.inr ⟨hx,p⟩)))

theorem switch_canvas (hu : 0 < (𝕊 v).shine u.1) (s : |u.2/c.len| ≤ 0.01) :
    (𝕊 v).canvas u = 1 := by
  change 0 < c.awakeVal * c.mount.shine ops (u.1 2 / c.len) at hu
  rw [← into_y] at hu
  rw [← into_s] at s
  have e := Shade.awake c
  have p := h.tune.shine_canvas (Shade.right hu e) s
  have lot := h.tune.canvas_lot (zero_lt_one.trans_eq p.symm)
  have diam := (h.depart v (h.tune.lot_line lot)).mer_start s (h.tune.lot_abs lot)
  change c.canvas ops (L v) (ℱ v) (c.into u) = _
  rw [Setup.canvas,Shade.awake_one (Shade.left hu e),p,
    (h.wall v).plateau diam,one_mul,one_mul]

theorem aperture (v) : (𝕊 v).Aperture (fee w) where
  ink _ := Shade.ink ..
  stretch _ := h.stretch v
  extend := fun p => h.light_pos p
  extent := fun p => h.extent p
  shine _ := Shade.mul (Shade.awake _) (Shade.band_range ..)
  canvas _ := h.canvas ..
  hinge _ := Shade.ramp_range ..
  light := fun p => (h.canvas_pos p).2
  between l := h.between v l
  switch {l} p := by
    refine ⟨-0.01*c.len,0.01*c.len,h.switch_canvas p ?_,h.switch_canvas p ?_,?_,?_⟩
    · dsimp only
      rw [mul_div_cancel_right₀ _ h.nz]; ksolve []
    · dsimp only
      rw [mul_div_cancel_right₀ _ h.nz]; ksolve []
    · change c.mount.hinge ops (-0.01*c.len/c.len) = _
      rw [mul_div_cancel_right₀ _ h.nz,h.tune.zero_hinge]
    · change c.mount.hinge ops (0.01*c.len/c.len) = _
      rw [mul_div_cancel_right₀ _ h.nz,h.tune.one_hinge]
  mono _ := fun _ _ e => h.tune.hinge (div_le_div_of_nonneg_right e h.len_pos.le)
  plus _ := Shade.ramp_range ..
  minus _ := Shade.ramp_range ..
  antitone _ := fun _ _ e => h.tune.gate (div_le_div_of_nonneg_right e h.len_pos.le)
  monotone _ := fun _ _ e =>
    h.tune.gate (neg_le_neg (div_le_div_of_nonneg_right e h.len_pos.le))
  guard_plus _ _ := h.tune.plus
  guard_minus _ _ := h.tune.minus

end Commission

/-! ## Deck registration -/

/-- Shift in physical launch label. -/
def Setup.jog (c : Setup K) (z : K) : Launch K :=
  Pi.single 1 (c.len*z)

/-- Including ruling time. -/
def Setup.jump (c : Setup K) (z : K) : Coord K :=
  (c.jog z,0)

theorem Setup.out_shift (c : Setup K) (z) : c.out (Bow.shift 0 z) = c.jump z := by
  refine Prod.ext (funext ?_) (mul_zero _)
  intro i
  fin_cases i
  · exact mul_zero _
  · rfl
  · exact mul_zero _

theorem Setup.jump_sub (c : Setup K) (x y) : c.jump (x-y) = c.jump x - c.jump y := by
  have e : c.jog (x-y) = c.jog x - c.jog y := by
    funext i
    simp only [jog,Pi.sub_apply,Pi.single_apply]
    split
    · exact mul_sub ..
    · exact (sub_self _).symm
  exact Prod.ext e (sub_self _).symm

/-- Related by a deck shift. -/
def Twin (c : Setup K) (D : Set K) (u u' : Coord K) : Prop :=
  ∃ z ∈ D, u = u' + c.jump z

namespace Twin
variable {D : Set K} {u u' : Coord K}

theorem snd (ht : Twin c D u u') : u.2 = u'.2 := by
  obtain ⟨_,_,rfl⟩ := ht
  exact add_zero _

theorem impact (ht : Twin c D u u') : u.1 2 = u'.1 2 := by
  obtain ⟨_,_,rfl⟩ := ht
  exact add_zero _

theorem time (ht : Twin c D u u') (s) : Twin c D (u.1,s) (u'.1,s) := by
  obtain ⟨z,p,rfl⟩ := ht
  exact ⟨z,p,Prod.ext rfl (add_zero _).symm⟩

theorem add (ht : Twin c D u u') (d) : Twin c D (u+d) (u'+d) := by
  obtain ⟨z,p,rfl⟩ := ht
  exact ⟨z,p,add_right_comm ..⟩

theorem join {t} (hu : Twin c D t u) (hu' : Twin c D t u')
    (hp : Port w D c) : Twin c D u u' := by
  obtain ⟨x,a,e⟩ := hu
  obtain ⟨y,b,e'⟩ := hu'
  refine ⟨_,hp.sub b a,?_⟩
  rw [c.jump_sub, ← add_sub_assoc, ← e',e,add_sub_cancel_right]

end Twin

namespace Commission
variable {D : Set K} {r : Gear}
variable (h : Commission w g c L D r)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)
local notation "𝕮" v:max => Shot.chart (c.shot (L v))

variable {z : K}

theorem into_jump (z) : c.into (c.jump z) = shift 0 z := by
  rw [← c.out_shift,h.into_out]

theorem J_deck (hz : z ∈ D) (U) : c.J (U + shift 0 z) = c.J U := by
  have e : jac c.port (U + shift 0 z) = jac c.port U := by
    ext i j
    change pd j c.port _ i = _
    rw [pd_shift,funext (h.kit.port.deck hz)]
    rfl
  exact congrArg (c.len⁻¹ • ·) e

theorem metric_deck (hz : z ∈ D) (v U) : (𝕄 v) (U + shift 0 z) = (𝕄 v) U := by
  rw [Setup.metric,h.J_deck hz,h.kit.port.deck hz]
  rfl

variable {u u' : Coord K} {v : ρ → K}

theorem ink_deck (v) (ht : Twin c D u u') :
    (𝕊 v).ink u = (𝕊 v).ink u' := by
  obtain ⟨z,_,rfl⟩ := ht
  change c.mount.ink ops _ = c.mount.ink ops _
  rw [into_add,h.into_jump,Mount.ink,shift_y,shift_s]
  rfl

variable [Finite ρ]

theorem path_deck (hz : z ∈ D) (v) : Charting.Shift 0 z (ℱ v) (ℱ v) :=
  h.works.shift v h.warm h.cut v 0 z (fun U _ => h.metric_deck hz v U)

theorem canvas_deck (v) (ht : Twin c D u u') :
    (𝕊 v).canvas u = (𝕊 v).canvas u' := by
  obtain ⟨z,hz,rfl⟩ := ht
  change c.canvas ops (L v) (ℱ v) _ = c.canvas ops (L v) (ℱ v) _
  rw [into_add,h.into_jump, Setup.canvas,Mount.canvas,shift_y,shift_s,
    (h.path_deck hz v).trail,(h.wall v).wall_deck hz]
  rfl

theorem light_deck (v) (ht : Twin c D u u') :
    (𝕮 v).light u = (𝕮 v).light u' := by
  obtain ⟨z,hz,rfl⟩ := ht
  change c.light ops (L v) (ℱ v) _ = c.light ops (L v) (ℱ v) _
  rw [into_add,h.into_jump, Setup.light,Mount.light,shift_y,shift_s,
    (h.path_deck hz v).trail,(h.wall v).light_deck hz]
  rfl

theorem pos_deck (v) (ht : Twin c D u u') :
    (𝕮 v).pos u = (𝕮 v).pos u' := by
  obtain ⟨z,hz,rfl⟩ := ht
  change c.port ((ℱ v).trail (c.into (u' + c.jump z))) = _
  rw [into_add,h.into_jump,(h.path_deck hz v).trail,h.kit.port.deck hz]
  rfl

theorem dif_deck (v) (ht : Twin c D u u') :
    difZ (𝕮 v).pos u = difZ (𝕮 v).pos u' := by
  funext d
  rw [← difZ_line, ← difZ_line (x := u')]
  rw [funext (fun t : K => h.pos_deck v (ht.add (t • d)))]

variable {i : Branch}

theorem duplicate (hu : 0 < (𝕮 v).light u) (hi : 0 < (𝕮 v).share i ((𝕮 v).pos u)) :
    Twin c D ((𝕮 v).back i ((𝕮 v).pos u)) u := by
  obtain ⟨z,hz,e⟩ := h.kit.port.recover (h.diam v (h.lit hu)) hi
  refine ⟨z,hz,?_⟩
  change c.out ((ℱ v).back (c.scan i (c.port ((ℱ v).trail (c.into u))))) = _
  rw [e,(h.path_deck hz v).back,(h.slice v).left,out_add,h.out_into,c.out_shift]

section
omit [Finite ρ]

theorem light_range (v u) : (𝕮 v).light u ∈ Icc 0 1 := h.light ..

theorem share (v i x) : (𝕮 v).share i x ∈ Icc 0 1 :=
  h.kit.port.range i x

theorem total (hu : 0 < (𝕮 v).light u) : ∑ i, (𝕮 v).share i ((𝕮 v).pos u) = 1 :=
  h.kit.port.total (h.diam v (h.lit hu))

theorem pad_eq (v x) :
    (𝕮 v).pad x = ∑ i, (𝕮 v).share i x * (𝕮 v).light ((𝕮 v).back i x) := by
  change ∑ i, (𝕮 v).share i x * c.light ops (L v) (ℱ v) ((ℱ v).back (c.scan i x)) = _
  refine Finset.sum_congr rfl fun i _ => congrArg ((𝕮 v).share i x * ·) ?_
  exact congrArg (c.light ops (L v) (ℱ v)) (h.into_out _).symm

theorem pad_nn (v x) : 0 ≤ (𝕮 v).pad x := by
  rw [h.pad_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.share ..).1 (h.light_range ..).1

theorem into_back (v i x) :
    (ℱ v).trail (c.into ((𝕮 v).back i x)) = c.scan i x := by
  change (ℱ v).trail (c.into (c.out ((ℱ v).back (c.scan i x)))) = _
  rw [h.into_out,(h.slice v).right]

theorem scan_range {x} (hu : 0 < (𝕮 v).light ((𝕮 v).back i x)) :
    mer (c.scan i x) ≤ 2.8 := by
  rw [← h.into_back v]
  exact (h.ray v (h.lit hu)).bound

omit h in
private theorem some_pos {f : Branch → K} (p : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra! hn
  exact p.not_ge (Finset.sum_nonpos (fun i _ => hn i))

theorem representative {x} (hx : 0 < (𝕮 v).pad x) :
    ∃ u, 0 < (𝕮 v).light u ∧ (𝕮 v).pos u = x := by
  rw [h.pad_eq] at hx
  obtain ⟨i,p⟩ := some_pos hx
  have s := h.share v i x
  have lit := Shade.right p s
  refine ⟨_,lit,?_⟩
  change c.port ((ℱ v).trail (c.into ((𝕮 v).back i x))) = _
  rw [h.into_back]
  exact h.kit.port.port_scan ((h.scan_range lit).trans (by karith)) (Shade.left p s)

end

theorem twins (hu : (𝕮 v).Same u u') : Twin c D u u' := by
  have p := (h.total hu.left).symm ▸ (show (0:K) < 1 from zero_lt_one)
  obtain ⟨i,hi⟩ := some_pos p
  have a := h.duplicate hu.left hi
  rw [hu.pos] at hi a
  exact a.join (h.duplicate hu.right hi) h.kit.port

theorem pad_at (hu : 0 < (𝕮 v).light u) :
    (𝕮 v).pad ((𝕮 v).pos u) = (𝕮 v).light u := by
  rw [h.pad_eq]
  conv_rhs => rw [← one_mul ((𝕮 v).light u), ← h.total hu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (h.share v i ((𝕮 v).pos u)).1.eq_or_lt with z|p
  · rw [← z, zero_mul,zero_mul]
  · rw [h.light_deck v (h.duplicate hu p)]

theorem legal (v) : (𝕮 v).Legal where
  light := h.light_range v
  pad x := by
    refine ⟨h.pad_nn v x,?_⟩
    rcases le_or_gt ((𝕮 v).pad x) 0 with z|p
    · exact z.trans zero_le_one
    obtain ⟨_,hu,rfl⟩ := h.representative p
    rw [h.pad_at hu]
    exact (h.light_range ..).2
  share := h.share v
  sum_share p := by
    obtain ⟨_,hu,rfl⟩ := h.representative p
    exact h.total hu
  pad_at := fun p => h.pad_at p
  pos_back p hi := by
    obtain ⟨_,hu,rfl⟩ := h.representative p
    exact h.pos_deck v (h.duplicate hu hi)
  light_back p hi := by
    obtain ⟨_,hu,rfl⟩ := h.representative p
    rw [h.pad_at hu]
    exact h.light_deck v (h.duplicate hu hi)
  deck_snd t := (h.twins t).snd
  deck_light t s := h.light_deck v ((h.twins t).time s)
  deck_pos {_ _} t {_} _ := h.pos_deck v ((h.twins t).time _)
  deck_dif t := h.dif_deck v (h.twins t)

end Commission
/-! ## Mesh, deck and phase jumps -/

namespace Setup
variable (c)

/-- Knitting map in the shot recipe. -/
def knot (l : Launch K) : Launch K := fun i => c.diag i * l i

theorem knot_add (a b) : c.knot (a+b) = c.knot a + c.knot b :=
  funext fun _ => mul_add ..

theorem knot_inc (a b d) : c.knot (a+d) - c.knot a = c.knot (b+d) - c.knot b := by
  rw [knot_add,knot_add,add_sub_cancel_left,add_sub_cancel_left]

theorem fine_inc (a b d) :
    c.fine ⬝ᵥ (a+d) - c.fine ⬝ᵥ a = c.fine ⬝ᵥ (b+d) - c.fine ⬝ᵥ b := by
  rw [dotProduct_add,dotProduct_add,add_sub_cancel_left,add_sub_cancel_left]

theorem phase_jog (l z) :
    c.phase ops (l + c.jog z) = c.phase ops l - c.mount.b * (c.len*z) := by
  simp [phase,jog]
  karith

theorem fine_jog (l z) :
    c.fine ⬝ᵥ (l + c.jog z) = c.fine ⬝ᵥ l + c.fine 1 * (c.len*z) := by
  rw [dotProduct_add,jog,dotProduct_single]

theorem has_knot {X : Type} [Add X] [SMul K X] {f : X → Launch K} {x v b}
    (hf : HasDifZ f x v b) :
    HasDifZ (fun y => c.knot (f y)) x v (c.knot b) :=
  hasDifZ_pi_iff.mpr (fun i => has_mul_left (hf.apply i) _)

theorem knot_vec (l) : Matrix.diagonal c.diag *ᵥ l = c.knot l :=
  funext fun _ => Matrix.mulVec_diagonal ..

theorem mesh (load l) : (c.shot load).mesh l = Matrix.diagonal c.diag := by
  ext i j
  change difZ c.knot _ _ i = _
  rw [(c.has_knot (.id (x := l) (v := Pi.single j 1))).difZ,← knot_vec,
    Matrix.mulVec_single_one]
  rfl

end Setup

theorem Twin.phase {D u u'} (ht : Twin c D u u') (d) :
    c.phase ops (u.1 + d) - c.phase ops u.1 =
      c.phase ops (u'.1 + d) - c.phase ops u'.1 := by
  obtain ⟨z,_,rfl⟩ := ht
  change c.phase ops (u'.1 + c.jog z + d) - c.phase ops (u'.1 + c.jog z) = _
  rw [add_right_comm,c.phase_jog,c.phase_jog]
  karith

namespace Commission
variable {D : Set K} {r : Gear}
variable (h : Commission w g c L D r)
include h
local notation "ℱ" v:max => c.path (L v)
local notation "𝕊" v:max => c.shot (L v)
local notation "𝕄" v:max => c.metric (L v)
local notation "𝕮" v:max => Shot.chart (c.shot (L v))

theorem b_nn : 0 ≤ r.b := h.kit.valid.η_nonneg.trans h.kit.valid.η_le

theorem price_diag : Price (-r.stitch) (Matrix.diagonal c.diag) := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact (h.kit.diag i).price
  · exact .zero

theorem det_diag : Low (-3 * r.stitch) (Matrix.diagonal c.diag).det := by
  rw [Matrix.det_diagonal,Fin.prod_univ_three]
  exact (((h.kit.diag 0).low.mul (h.kit.diag 1).low).mul
    (h.kit.diag 2).low).mono (by karith)

theorem mesh (v l) : (𝕊 v).Mesh r l where
  price := by rw [c.mesh]; exact h.price_diag.mono (sub_le_self _ h.b_nn)
  det_low := by rw [c.mesh]; exact h.det_diag.mono (by karith [h.b_nn])
  inv := by
    rw [c.mesh]
    exact (h.price_diag.matrix_invZ h.det_diag).mono (by
      rw [Fintype.card_fin, Nat.cast_ofNat]; karith [h.b_nn])
  knit _ := by rw [c.mesh,c.knot_vec]; exact c.knot_add ..

variable {u u' : Coord K}

theorem mesh_jump (ht : Twin c D u u') (i) :
    IntK (c.knot u.1 i - c.knot u'.1 i) := by
  obtain ⟨z,hz,rfl⟩ := ht
  change IntK (c.knot (u'.1 + c.jog z) i - _)
  rw [c.knot_add,Pi.add_apply,add_sub_cancel_left,Setup.knot, Setup.jog,Pi.single_apply]
  split
  · subst i; exact h.kit.mesh_deck hz
  · rw [mul_zero]; exact IntK.zero

theorem mask_jump (ht : Twin c D u u') :
    IntK ((r.ratio * c.phase ops u.1 + c.fine ⬝ᵥ u.1) -
      (r.ratio * c.phase ops u'.1 + c.fine ⬝ᵥ u'.1)) := by
  obtain ⟨z,hz,rfl⟩ := ht
  rw [show (u' + c.jump z).1 = u'.1 + c.jog z from rfl,c.phase_jog,c.fine_jog]
  exact (congrArg IntK (by karith)).mpr (h.kit.mask_deck hz)

variable [Finite ρ] [ArcTheory] {v : ρ → K}

omit h in
theorem stay {chart : V → Chart K} (q : Chart.Quality w 0 chart)
    {d : Coord K} (hu : Bright ((chart v).light u)) (hd : High w d) :
    0 < (chart v).light (u + d) := by
  have hd' : High w ((v, u+d) - (v,u)) := by
    have p : (v, u+d) - (v,u) = (0,d) := Prod.ext (sub_self v) (add_sub_cancel_left u d)
    rw [p]
    exact High.zero.pair hd
  have g : High 0 ((chart v).light (u+d) - (chart v).light u) :=
    (q.light.hol (v,u)).mapsTo_disc
      (fun x _ => price_of_abs (by ksolve [mem_Icc.mp ((q.legal x.1).light x.2)]))
      (show (v,u+d) ∈ disc w (v,u) from hd')
  obtain ⟨a,pa,le⟩ := hu
  have e := g.abs_lt (ExactPrice.real pa.ne').low
  rw [abs_of_pos ((map_zero K.real).symm.trans_lt (K.real_strictMono pa))] at e
  ksolve [le,e]

theorem deck (q : Chart.Quality r.b 0 (fun v => 𝕮 v)) (ht : Twin c D u u') :
    (𝕊 v).Deck r u u' where
  shift {d} hu hd :=
    have p := stay q hu hd
    ⟨p,p.trans_eq (h.light_deck v (ht.add d)),h.pos_deck v (ht.add d)⟩
  ink s := h.ink_deck v (ht.time s)
  shine := congrArg (fun y => c.awakeVal * c.mount.shine ops (y/c.len)) ht.impact
  canvas := h.canvas_deck v ht
  hinge := congrArg (fun s => c.mount.hinge ops (s/c.len)) ht.snd
  plus _ := rfl
  minus _ := rfl
  q := rfl
  p := rfl
  theta := by
    change IntK (0 / c.tau - 0 / c.tau)
    rw [sub_self]
    exact IntK.zero
  knit := h.mesh_jump ht
  mask := h.mask_jump ht
  knit_shift _ := c.knot_inc ..
  fine_shift _ := c.fine_inc ..
  tile := Filter.Eventually.of_forall fun _ => rfl
  u := Filter.Eventually.of_forall fun _ => ht.phase _
  hit {s} _ := Filter.Eventually.of_forall fun d => h.pos_deck v ((ht.time s).add d.2)

variable [GenericTheory] [ElemTheory] [IntegrationTheory]

/-- We have the snapshot criteria (conditional on the chart
regularity, used when stepping from a lit point). -/
theorem meets (q : Chart.Quality r.b 0 (fun v => 𝕮 v)) (v) :
    (𝕊 v).Meets (fee w) r where
  tau_pos := h.kit.tau_pos
  tau := h.kit.tau
  port_pos := by show (0:K) < 1/10^9; karith
  port_small := by show (1:K)/10^9 ≤ _; karith
  port_low := (low_of_pos (c := 1/10^9) (by karith)).mono
    (le_min h.fee_nn (div_nonneg h.kit.valid.offset_nonneg (by karith)))
  port p := by rw [h.kit.tiled] at p; contradiction
  aperture := h.aperture v
  deck hu := h.deck q (h.twins hu)
  mesh _ := h.mesh ..
  center {u} hu := by
    rw [← h.out_into u]
    exact h.center h.kit.valid v (h.filled hu)
  patch {u} hu := by
    rw [← h.out_into u]
    exact h.patch v (h.filled hu)
  plain _ := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

end Commission

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
