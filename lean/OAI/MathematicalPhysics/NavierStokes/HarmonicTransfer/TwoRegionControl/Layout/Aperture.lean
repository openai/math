module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Layout.Geometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Workshop
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.JetTactic
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.TwoRegionControl.Layout

open Analysis.AsymptoticField Set Metric Function Workshop
open scoped FastCol

section

variable [Scale]

/-! ### Pulleys: timing and speed -/

section

/-- A scale factor, and its log-speed with sharp jet cost just 1. -/
structure Pulley (R : 𝓡) where
  k : 𝓡 → 𝓡
  speed : 𝓡 → 𝓡
  regular_k : Regular k
  regular_speed : Regular speed
  mem (t) : k t ∈ Icc 1 R
  deriv (t) : HasDerivAt k (speed t * k t) t
  jet (t) : JetBound (closedBall 0 1) speed t 1
  silent {t} : t ∉ Ioo 0 1 → speed t = 0

namespace Pulley

variable {R : 𝓡}

def Parked (p : Pulley R) (t : 𝓡) : Prop := p.k t = 1 ∧ p.speed t = 0

lemma pos (p : Pulley R) (t) : 0 < p.k t := zero_lt_one.trans_le (p.mem t).1

lemma deriv_contract (p : Pulley R) (x t) :
    HasDerivAt (fun u => (p.k u)⁻¹ * x) (-(p.speed t * ((p.k t)⁻¹ * x))) t :=
  (((p.deriv t).inv (p.pos t).ne').mul_const x).congr_deriv (by field_simp [(p.pos t).ne'])

lemma speed_nonneg {p : Pulley R} (hp : Monotone p.k) (t) : 0 ≤ p.speed t := by
  have u := hp.deriv_nonneg (x := t)
  rw [(p.deriv t).deriv] at u
  exact nonneg_of_mul_nonneg_left u (p.pos t)

def run (h : 1 ≤ R) (a b : 𝓡) (hb : ‖b‖ ≤ 1)
    (hs : ∀ t, t ∉ Ioo 0 1 → a + b * t ∉ Ioo 0 1) : Pulley R where
  k t := slider 1 R (a + b * t)
  speed t := pace 1 R (a + b * t) * b
  regular_k := (regular_slider _ _).after (by fun_prop)
  regular_speed := ((regular_pace _ _).after (by fun_prop)).mul (.const b)
  mem t := (uIcc_of_le h) ▸ slider_mem zero_lt_one (zero_lt_one.trans_le h) _
  deriv t := by
    rw [mul_right_comm]
    apply (hasDerivAt_slider ..).comp t (h := fun s => a + b * s)
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul b).const_add a
  jet t := by
    refine (((jet_pace ..).comp_affine_one a b ?_).mul (.const b)).mono (by trop)
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    trop [hx, hb]
  silent {t} ht := by rw [pace_silent _ _ (hs t ht), zero_mul]

end Pulley

section
variable {R : 𝓡} (h : 1 ≤ R)

/-- Pull from one to R, in the second half of the time. -/
def up (h : 1 ≤ R) : Pulley R := .run h (-1) 2 (by trop) (by
  rintro t ht ⟨a, b⟩
  exact ht ⟨by linarith, by linarith⟩)

/-- Pull from R to one, in the first half of the time. -/
def down (h : 1 ≤ R) : Pulley R := .run h 1 (-2) (by trop) (by
  rintro t ht ⟨a, b⟩
  exact ht ⟨by linarith, by linarith⟩)

lemma down_eq (t) : (down h).k t = (up h).k (1 - t) := by
  change slider _ _ _ = slider _ _ _
  congr 1
  ring

lemma up_mono : Monotone (up h).k := by
  intro s t hst
  apply slider_mono zero_lt_one h
  gcongr

lemma up_one : (up h).k 1 = R :=
  slider_right _ (zero_lt_one.trans_le h) (by norm_num)

lemma down_zero : (down h).k 0 = R := by rw [down_eq, sub_zero, up_one]

lemma up_parked {t} (ht : t ≤ 1 / 2) : (up h).Parked t := by
  have le : -1 + 2 * t ≤ 0 := by linarith
  exact ⟨slider_left zero_lt_one _ le,
    mul_eq_zero_of_left (pace_silent _ _ (fun hx => le.not_gt hx.1)) _⟩

lemma down_parked {t} (ht : 1 / 2 ≤ t) : (down h).Parked t := by
  have le : 1 + -2 * t ≤ 0 := by linarith
  exact ⟨slider_left zero_lt_one _ le,
    mul_eq_zero_of_left (pace_silent _ _ (fun hx => le.not_gt hx.1)) _⟩

lemma up_zero : (up h).k 0 = 1 := (up_parked h (by norm_num)).1

lemma down_one : (down h).k 1 = 1 := (down_parked h (by norm_num)).1

end

/-! ### Driving a field with the pulley -/

/-- Turn on a fixed vector field at the scalar speed. -/
def Pulley.drive {R} (p : Pulley R) (f : AsymptoticVector3 → AsymptoticVector3) : Wind :=
  fun t x => p.speed t • f x

variable {R : 𝓡} {f g : AsymptoticVector3 → AsymptoticVector3}

lemma Pulley.drive_supp {p : Pulley R} {t x} (h : p.drive f t x ≠ 0) :
    t ∈ Ioo 0 1 ∧ f x ≠ 0 := by
  rw [drive] at h
  constructor
  · exact by_contra fun ht => h (by rw [p.silent ht, zero_smul])
  · exact fun hx => h (by rw [hx, smul_zero])

lemma Pulley.Parked.rest {p : Pulley R} {t} (h : p.Parked t) (x) :
    p.drive f t x = 0 := by rw [drive, h.2, zero_smul]

variable [Params]

structure Dynamo (f : AsymptoticVector3 → AsymptoticVector3) (L : ℝ) : Prop where
  reg : Regular f
  jet (x) : JetBound (closedBall 0 L⁻¹) f x L
  div (x) : cdiv univ f x = 0
  supp {x} : f x ≠ 0 → ‖x‖ ≤ wi 0.92

variable {L : ℝ}

lemma Dynamo.add (hf : Dynamo f L) (hg : Dynamo g L) : Dynamo (f + g) L where
  reg := hf.reg.add hg.reg
  jet x := ((hf.jet x).add (hg.jet x)).mono (max_le le_rfl le_rfl)
  div x := by
    change cdiv univ (fun y => f y + g y) x = 0
    rw [(hf.reg.regAt Filter.univ_mem).cdiv_add (hg.reg.regAt Filter.univ_mem),
      hf.div, hg.div, zero_add]
  supp {x} h := by
    by_cases hx : f x = 0
    · exact hg.supp (by simpa [hx] using h)
    · exact hf.supp hx

lemma Dynamo.maneuver [FarApart] (hf : Dynamo f L) (hL : 1 ≤ L) (p : Pulley R) :
    Maneuver (p.drive f) L where
  supp h := hf.supp (Pulley.drive_supp h).2
  motor := {
    reg := (p.regular_speed.after (.fst .id)).smul (hf.reg.after (.snd .id))
    jet := by
      intro x
      refine (((p.jet _).comp_fst ?_).smul
        ((hf.jet _).comp_snd ?_)).mono (one_mul L).le
      · intro y hy
        exact mem_closedBall_zero_iff.mpr <| (norm_fst_le y).trans
          ((mem_closedBall_zero_iff.mp hy).trans (by trop))
      · intro y hy
        exact mem_closedBall_zero_iff.mpr <| (norm_snd_le y).trans
          (mem_closedBall_zero_iff.mp hy)
    div := fun t x => (cdiv_smul_post f (p.speed t) x).trans (by rw [hf.div, smul_zero])
    supp := fun h => ⟨(Pulley.drive_supp h).1, (hf.supp (Pulley.drive_supp h).2).trans (by trop)⟩
  }

lemma Maneuver.add {u v : Wind} (hu : Maneuver u L) (hv : Maneuver v L) :
    Maneuver (u + v) L where
  supp {t x} h := by
    by_cases hx : u t x = 0
    · exact hv.supp (by simpa [hx] using h)
    · exact hu.supp hx
  motor := hu.motor.add hv.motor

end

/-! ### Building the fields -/

/-- Generator for the saddle with center `c`. -/
def saddle (c x : AsymptoticVector3) : AsymptoticVector3 :=
  ![2 * (x 0 - c 0), -(x 1 - c 1), -(x 2 - c 2)]

lemma div_saddle (c x) : cdiv univ (saddle c) x = 0 := by
  have h (v) : dirDerivWithin univ v (saddle c) x = saddle 0 v := by
    unfold saddle
    chain_cd
    simp
  simp [cdiv, h, asymptoticUnitVec, saddle, Fin.sum_univ_succ]
  ring

lemma regular_saddle (c) : Regular (saddle c) := by
  unfold saddle
  apply RegularOn.pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma jet_saddle {r} (hr : r ≤ 1) {c} (hc : ‖c‖ ≤ 1)
    (x : 𝓡 × AsymptoticVector3) (hx : ‖x.2‖ ≤ 1) :
    JetBound (closedBall 0 r) (fun y => saddle c y.2) x 1 := by
  have h : JetBound (closedBall 0 r) (saddle c) x.2 1 := by
    have hid := JetBound.id hx (fun _ hv => (mem_closedBall_zero_iff.mp hv).trans hr)
    unfold saddle
    jets
    trop [hc, norm_le_pi_norm c 0, norm_le_pi_norm c 1, norm_le_pi_norm c 2]
  exact h.comp_snd fun v hv =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le v).trans (mem_closedBall_zero_iff.mp hv))

variable [p : Params]

abbrev widthJet := (e 183)⁻¹

def clipped (m : Mask widthJet) (c : AsymptoticVector3) : AsymptoticVector3 → AsymptoticVector3 :=
  m.cover (fun _ => saddle c) 0

variable [FarApart]

lemma clipped_dynamo (m : Mask widthJet)
    (hoff : ∀ x, wi 0.92 < ‖x‖ → m.off x) {c} (hc : ‖c‖ ≤ 1) :
    Dynamo (clipped m c) (e 183) := by
  let w : Wind := fun _ => saddle c
  have hw : Regular (uncurry w) := (regular_saddle c).after (.snd .id)
  change Dynamo (m.cover w 0) _
  -- Factor out slicing to keep the regularity proof cheap to elaborate.
  have slice {v : Wind} (h : Regular (uncurry v)) : Regular (v 0) :=
    h.after (.prod (.const 0) .id)
  refine ⟨slice (m.cover_regular hw), ?_, m.cover_div (t := 0) hw (div_saddle c), ?_⟩
  · intro x
    have h := m.cover_jet_all (R := 1) (by trop) (by trop) le_rfl
      (fun y hy => hoff y ((by trop : wi 0.92 ≤ 1).trans_lt hy))
      hw (jet_saddle (by trop) hc) (0, x)
    refine (h.right ?_).mono (by trop)
    intro v hv
    rw [mem_closedBall_zero_iff] at hv ⊢
    change ‖((0 : 𝓡), v)‖ ≤ _
    trop
  · intro x hx
    exact le_of_not_gt fun hb => hx ((hoff x hb).cover w 0)

lemma ball_mask : ∃ m : Mask widthJet,
    (∀ x, ‖x‖ ≤ wi 0.96 → m.on x) ∧ (∀ x, wi 0.92 < ‖x‖ → m.off x) := by
  obtain ⟨m, ha, hb⟩ := Mask.ball (show 0 < wi 0.92 by trop)
    (show widthJet ≤ _ by trop)
  exact ⟨m, fun x hx => ha x (hx.trans_lt (by trop)), hb⟩

lemma room_field (c : Fin 3 → AsymptoticVector3) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ f, Dynamo f (e 183) ∧
      ∀ i x, ‖x‖ ≤ wi 0.96 → x 2 ∈ lane i → f x = saddle (c i) x := by
  obtain ⟨ball, yes, no⟩ := ball_mask
  obtain ⟨hi, hi_on, hi_off⟩ := Mask.above 2 gateLo_lt_gateHi
    (show widthJet ≤ _ by trop)
  obtain ⟨lo, lo_on, lo_off⟩ := Mask.below 2 (neg_lt_neg gateLo_lt_gateHi)
    (show widthJet ≤ _ by trop)
  let mid := hi.complement * lo.complement
  let g (i) (m) := clipped (ball * m) (c i)
  have d (i m) : Dynamo (g i m) (e 183) :=
    clipped_dynamo _ (fun x hx => (no x hx).mul_right m) (hc i)
  refine ⟨_, ((d 0 hi).add (d 1 lo)).add (d 2 mid), ?_⟩
  intro i x hx hy
  rw [Pi.add_apply, Pi.add_apply]
  have runs (j) {m : Mask widthJet} (h : m.on x) :
      g j m x = saddle (c j) x := ((yes x hx).mul h).cover _ _
  have idle (j) {m : Mask widthJet} (h : m.off x) :
      g j m x = 0 := (h.mul_left ball).cover _ _
  have ho (hne : i ≠ 0) := hi_off x (lane_rest_hi hne hy)
  have lk (hne : i ≠ 1) := lo_off x (lane_rest_lo hne hy)
  fin_cases i
  · have h := hi_on x hy
    have hm : mid.off x := h.complement.mul_right _
    rw [runs _ h, idle _ (lk (by decide)), idle _ hm, add_zero, add_zero]
    rfl
  · have h := lo_on x hy
    have hm : mid.off x := h.complement.mul_left _
    rw [runs _ h, idle _ (ho (by decide)), idle _ hm, add_zero, zero_add]
    rfl
  · have h := ho (by decide)
    have k := lk (by decide)
    have hm : mid.on x := h.complement.mul k.complement
    rw [runs _ hm, idle _ h, idle _ k, add_zero, zero_add]
    rfl

lemma seat_field :
    ∃ f, Dynamo f (e 183) ∧
      (∀ x, ‖x‖ ≤ wi 0.96 → ‖x 2‖ ≤ ‖depth 0.1‖ → f x = saddle 0 x) ∧
      (∀ x, f x ≠ 0 → ‖x 2‖ ≤ (e 194.5)⁻¹) := by
  obtain ⟨ball, yes, no⟩ := ball_mask
  obtain ⟨strip, inside, thin⟩ :=
    Mask.strip 2 (show 0 < (e 194.5)⁻¹ by trop) (show widthJet ≤ _ by trop)
  let m := ball * strip
  refine ⟨clipped m 0, clipped_dynamo _ (fun x hx => (no x hx).mul_right _) (by simp), ?_, ?_⟩
  · intro x hx hy
    have h : m.on x := (yes x hx).mul (inside x (by trop))
    exact h.cover _ _
  · intro x hx
    exact thin x fun h => hx ((h.mul_left ball).cover _ _)

/-! ### Running paths -/

variable {q a R : 𝓡}

section

omit p [FarApart]

lemma regular_base (q a) : Regular (base q a) := by
  unfold base
  apply RegularOn.pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma orbit_regular (q a c) (g : Pulley R) :
    Regular (fun x : 𝓡 × AsymptoticVector3 => orbit q a c (g.k x.1) x.2) := by
  unfold orbit squeeze
  refine .add (.const c) (RegularOn.pi ?_)
  have hk := g.regular_k
  have hb := regular_base q a
  intro i
  fin_cases i <;> simp <;>
    fun_prop (disch := first | exact mapsTo_univ .. | exact fun _ _ => (g.pos _).ne')

lemma orbit_deriv (q a c) (g : Pulley R) (s t) :
    HasDerivAt (fun u => orbit q a c (g.k u) s)
      (g.speed t • saddle c (orbit q a c (g.k t) s)) t := by
  have hsq := (g.deriv t).pow 2
  unfold orbit saddle squeeze
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp
  · exact (hsq.mul_const _).congr_deriv (by ring)
  all_goals exact (g.deriv_contract _ t)

end

lemma orbit_moves (q a) (c : Fin 3 → AsymptoticVector3) (g : Pulley R) {f}
    (hl : ∀ i s, s ∈ slab i → ∀ t, ‖orbit q a (c i) (g.k t) s‖ ≤ wi 0.96 ∧
      f (orbit q a (c i) (g.k t) s) = saddle (c i) (orbit q a (c i) (g.k t) s)) :
    Moves (g.drive f) (fun i t => orbit q a (c i) (g.k t)) where
  ni i := (orbit_regular q a (c i) g).ni.mono (subset_univ _)
  reg i t _ := by
    have h := (orbit_regular q a (c i) g).after
      (show Regular (fun x : AsymptoticVector3 => (t, x)) from .prod (.const t) .id)
    exact h.mono (subset_univ _)
  traj i s hs := by
    have h := (orbit_regular q a (c i) g).after
      (show Regular (fun t : 𝓡 => (t, s)) from .prod .id (.const s))
    refine ⟨h.ni.mono (subset_univ _), ?_⟩
    intro t _
    rw [Pulley.drive, (hl i s hs t).2]
    exact (orbit_deriv ..).hasDerivWithinAt
  loc t _ i s hs := (hl i s hs t).1.trans (by trop)

lemma at_rooms (h : Mode q a) (g : Pulley (finalRatio a)) :
    ∃ f, Maneuver (g.drive f) (e 183) ∧
      Moves (g.drive f) (fun i t => orbit q a (pivot a i) (g.k t)) := by
  obtain ⟨f, hf, run⟩ := room_field (pivot a) fun i => (h.norm_pivot i).trans (by trop)
  refine ⟨f, hf.maneuver (by trop) g, orbit_moves _ _ _ g ?_⟩
  intro i s hs t
  have hx := h.room_loc (g.mem t) hs
  exact ⟨hx, run i _ hx (room_lane hs q a (g.mem t).1)⟩

lemma at_seats (h : Mode q a) (g : Pulley (q / a)) :
    ∃ f, Maneuver (g.drive f) (e 183) ∧
      Moves (g.drive f) (fun _ t => orbit q a 0 (g.k t)) ∧
      (∀ t x, g.drive f t x ≠ 0 → ‖x 2‖ ≤ (e 194.5)⁻¹) := by
  obtain ⟨f, hf, run, thin⟩ := seat_field
  refine ⟨f, hf.maneuver (by trop) g, orbit_moves _ _ (fun _ => 0) g ?_,
    fun _ x hx => thin x (Pulley.drive_supp hx).2⟩
  intro i s hs t
  have hx := h.seat_loc (g.mem t) hs
  exact ⟨hx, run _ hx (seat_y hs q a (g.mem t).1)⟩

lemma load (hq : Pull q) :
    ∃ v, Maneuver v (e 183) ∧ ∃ F, Loads q v F := by
  have h := mode_depart hq
  obtain ⟨f, hv, hm⟩ := at_rooms h (down h.le_room)
  refine ⟨_, hv, _, hm, ?_, ?_, fun t _ => h.room_res ((down _).mem t)⟩
  · intro i s _
    rw [down_zero, h.room_end, one_smul]
    rfl
  · intro i s _
    rw [down_one, orbit_one, base_one]

lemma pack (hq : Pull q) :
    ∃ v, Maneuver v (e 183) ∧
      (∀ t x, v t x ≠ 0 → ‖x 2‖ ≤ (e 194.5)⁻¹) ∧ ∃ F, Packs q v F := by
  have h := mode_depart hq
  obtain ⟨f, hv, hm, ht⟩ := at_seats h (up h.le_seat)
  refine ⟨_, hv, ht, _, hm, ?_, ?_, ?_⟩
  · intro i s _
    rw [up_zero, orbit_one, base_one]
  · intro i s _
    rw [up_one, h.seat_end, one_smul]
  · intro t _
    refine ⟨_, h.seat_res ((up h.le_seat).mem t), ?_, ?_⟩
    · rintro rfl
      rw [up_zero, norm_one, inv_one]
    · rintro rfl
      rw [up_one, div_one]

-- For unpacking, we run two motions consecutively. At every time one
-- motion is at rest at the reference position, so we can just combine
-- by addition and subtraction.
omit [FarApart] in
lemma Moves.combine {u v : Wind} {F G : Fin 3 → Wind}
    (hf : Moves u F) (hg : Moves v G) {b} (hb : Regular b)
    (h : ∀ t, u t = 0 ∧ (∀ i, F i t = b) ∨ v t = 0 ∧ (∀ i, G i t = b)) :
    Moves (u + v) (fun i t s => F i t s + G i t s - b s) where
  ni i := ((hf.ni i).add (hg.ni i)).sub (hb.after (.snd .id)).ni
  reg i t ht := ((hf.reg i t ht).add (hg.reg i t ht)).sub (hb.mono (subset_univ _))
  traj i s hs := by
    have f := hf.traj i s hs
    have g := hg.traj i s hs
    refine ⟨(f.ni.add g.ni).sub (.const _), ?_⟩
    intro t ht
    refine (((f.deriv t ht).add (g.deriv t ht)).sub_const _).congr_deriv ?_
    rcases h t with h | h <;> simp [h.1, h.2]
  loc t ht i s hs := by
    rcases h t with h | h
    · simpa [h.2] using hg.loc t ht i s hs
    · simpa [h.2] using hf.loc t ht i s hs

lemma unpack (hq : Pull q) :
    ∃ v, Maneuver v (e 183) ∧ ∃ F, Unpacks q v F := by
  have h := mode_arrive hq
  obtain ⟨f, fu, fm, -⟩ := at_seats h (down h.le_seat)
  obtain ⟨g, gv, gm⟩ := at_rooms h (up h.le_room)
  refine ⟨_, fu.add gv, _, fm.combine gm (regular_base q Nscl) ?_, ?_, ?_, ?_⟩
  · intro t
    rcases le_total t (1 / 2) with ht | ht
    · refine .inr ⟨funext ((up_parked _ ht).rest), fun i => ?_⟩
      rw [(up_parked _ ht).1]
      exact funext (orbit_one _ _ _)
    · refine .inl ⟨funext ((down_parked _ ht).rest), fun i => ?_⟩
      rw [(down_parked _ ht).1]
      exact funext (orbit_one _ _ _)
  · intro i s _
    rw [down_zero, up_zero, h.seat_end, orbit_one, add_sub_cancel_right]
  · intro i s _
    rw [down_one, up_one, orbit_one, add_sub_cancel_left, h.room_end]
    rfl
  · intro t _
    rcases le_total t (1 / 2) with ht | ht
    · simp only [(up_parked _ ht).1, orbit_one, add_sub_cancel_right]
      exact ⟨_, h.seat_res ((down _).mem t), by rintro rfl; norm_num at ht⟩
    · simp only [(down_parked _ ht).1, orbit_one, add_sub_cancel_left]
      exact ⟨_, h.room_res ((up _).mem t), fun _ => rfl⟩

end

/-!
## Approach, departure, and completion

The delicate feature of the stretch generator is its behavior off
the trajectories. In order to protect a supply strip in the
aperture, we use a compactly supported field that in the departing
direction hardly pulls Y back toward zero.
-/

open Filter
open scoped Topology

variable [Scale] [p : Params]

/-! ### Saturating the X coordinate -/

abbrev R := width 0.95

abbrev half := R / 2
def sat := cclip (-R) (-half) half R

lemma r_pos : 0 < R := cpowN_pos _
lemma small : half < R := half_lt_self r_pos

lemma sat_mono : Monotone sat :=
  cclip.monotone (neg_lt_neg small) small

lemma norm_sat (x) : ‖sat x‖ ≤ ‖R‖ := by
  have h := abs_le.mpr (cclip.mem (neg_lt_neg small) small
    (neg_le_self r_pos.le) x)
  have k := norm_mono (abs_nonneg _) h
  unfold sat
  trop

lemma sat_small {x} (hx : ‖x‖ < ‖R‖) : sat x = x :=
  cclip.fix (neg_lt_neg small) small (abs_le.mp
    (col_abs_lt (half_pos r_pos).le (by trop)).le)

lemma regular_sat : Regular sat := cclip.reg _ _ _ _

lemma dirDerivWithin_sat (x) : 0 ≤ dirDerivWithin univ 1 sat x := by
  rw [dirDerivWithin_univ]
  exact sat_mono.deriv_nonneg

section
variable [FarApart]

abbrev δ := (e 211)⁻¹

lemma jet_sat (x) :
    JetBound (closedBall 0 δ) sat x 1 := by
  have h : δ ≤ ‖R - half‖ := by rw [sub_half R]; trop
  exact ((cclip.jetNorm (neg_lt_neg small) small (neg_le_self r_pos.le)
      (by trop : 0 < δ) (by rwa [neg_sub_neg]) h (by trop)).mono_set
      (fun _ h => mem_closedBall_zero_iff.mp h)).mono (by trop)

end

/-! ### The Hamiltonian field -/

abbrev radius := wi 0.92

structure Cutoff extends Mask radius where
  inside (x) : ‖x‖ < radius → toMask.on x
  outside (x) : radius < ‖x‖ → toMask.off x

lemma exists_cutoff : Nonempty Cutoff := by
  obtain ⟨m, a, b⟩ := Mask.ball (show 0 < radius by trop) le_rfl
  exact ⟨m, a, b⟩

namespace Cutoff

variable (m : Cutoff)

def H (x : AsymptoticVector3) : 𝓡 := sat (x 0) * m.χ x ^ 2 * x 2

def field (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![-dirDerivWithin univ (asymptoticUnitVec 2) m.H x,
    0, dirDerivWithin univ (asymptoticUnitVec 0) m.H x]

lemma regH : Regular m.H :=
  ((regular_sat.after (.apply .id 0)).mul (m.reg.pow 2)).mul (.apply .id 2)

lemma regular_field : Regular m.field := by
  unfold field
  apply RegularOn.pi
  intro i
  fin_cases i
  · exact (m.regH.cd uniqueDiffOn_univ (asymptoticUnitVec 2)).neg
  · exact .const 0
  · exact m.regH.cd uniqueDiffOn_univ (asymptoticUnitVec 0)

lemma vanish {x} (hx : radius < ‖x‖) : m.H =ᶠ[𝓝 x] fun _ => 0 :=
  (m.outside x hx).mono fun _ hz => by simp [H, hz]

lemma supp_field {x} (hx : m.field x ≠ 0) : ‖x‖ ≤ radius := by
  refine le_of_not_gt fun h => hx ?_
  have a (v) : dirDerivWithin univ v m.H x = 0 := by
    rw [dirDerivWithin_univ, (m.vanish h).fderiv_eq, ← dirDerivWithin_univ, dirDerivWithin_const]
  ext i
  fin_cases i <;> simp [field, a]

lemma div_field (x) : cdiv univ m.field x = 0 := by
  have h := m.regH.regAt (x := x) univ_mem
  have D (v) : dirDerivWithin univ v m.field x =
      ![-dirDerivWithin univ v (dirDerivWithin univ (asymptoticUnitVec 2) m.H) x, 0,
        dirDerivWithin univ v (dirDerivWithin univ (asymptoticUnitVec 0) m.H) x] := by
    unfold field
    chain_cd [h.cd (asymptoticUnitVec 2), h.cd (asymptoticUnitVec 0)]
    rfl
  rw [cdiv, Fin.sum_univ_three, D, D, D]
  change -dirDerivWithin univ (asymptoticUnitVec 0)
    (dirDerivWithin univ (asymptoticUnitVec 2) m.H) x + 0 +
    dirDerivWithin univ (asymptoticUnitVec 2) (dirDerivWithin univ (asymptoticUnitVec 0) m.H) x = 0
  rw [h.dirDerivWithin_comm, add_zero, neg_add_cancel]

lemma y_field (x) :
    m.field x 2 =
      (dirDerivWithin univ 1 sat (x 0) * m.χ x ^ 2 +
        sat (x 0) * (2 * m.χ x * dirDerivWithin univ (asymptoticUnitVec 0) m.χ x)) * x 2 := by
  change dirDerivWithin univ (asymptoticUnitVec 0)
    (fun y => cdVia sat (y 0) * m.χ y ^ 2 * y 2) x = _
  chain_cd [m.reg.regAt (x := x) univ_mem]
  · exact regular_sat.regAt univ_mem
  · rw [show asymptoticUnitVec (0 : Fin 3) 2 = 0 from rfl,
      show asymptoticUnitVec (0 : Fin 3) 0 = 1 from rfl]
    simp [cdVia]

variable [FarApart]

lemma jetH (x) : JetBound (closedBall 0 δ) m.H x 1 := by
  rcases lt_or_ge radius ‖x‖ with hx | hx
  · exact ((JetBound.const 0).mono (by trop)).congr (m.vanish hx)
  have hx' := hx.trans (by trop : radius ≤ 1)
  have hd : JetBound (closedBall 0 δ) (fun y => y) x 1 :=
    JetBound.id hx' fun _ hv => (mem_closedBall_zero_iff.mp hv).trans (by trop)
  have hs : JetBound (closedBall 0 δ) (fun y => sat (y 0)) x 1 :=
    (jet_sat _).comp_linear
      (ContinuousLinearMap.proj 0 : AsymptoticVector3 →L[𝓡] 𝓡)
        (fun v hv => mem_closedBall_zero_iff.mpr
        ((norm_le_pi_norm v 0).trans (mem_closedBall_zero_iff.mp hv)))
  have hm : JetBound (closedBall 0 δ) m.χ x 1 :=
    (m.jet x).mono_set (closedBall_subset_closedBall (by trop))
  unfold H
  jets
  trop

lemma dynamo : Dynamo m.field (e 211) where
  reg := m.regular_field
  div := m.div_field
  supp := m.supp_field
  jet := by
    intro x
    have h₀ := (m.jetH x).dirDerivWithin_ball (by trop) (asymptoticUnitVec 0)
    have h₂ := (m.jetH x).dirDerivWithin_ball (by trop) (asymptoticUnitVec 2)
    unfold field
    jets
    trop [norm_asymptoticUnitVec (0 : Fin 3), norm_asymptoticUnitVec (2 : Fin 3)]

lemma depart {Q} (hQ : 1 ≤ Q) (t) (x : AsymptoticVector3) :
    -(x 2 ^ 2) / 8 ≤ x 2 * (up hQ).drive m.field t x 2 := by
  let b := (up hQ).speed t
  have hb : 0 ≤ b := Pulley.speed_nonneg (up_mono hQ) t
  let P := dirDerivWithin univ 1 sat (x 0) * m.χ x ^ 2
  let E := sat (x 0) * (2 * m.χ x * dirDerivWithin univ (asymptoticUnitVec 0) m.χ x)
  have hP : 0 ≤ b * P :=
    mul_nonneg hb (mul_nonneg (dirDerivWithin_sat _) (sq_nonneg _))
  have hE : -(1 / 8) ≤ b * E := by
    rw [neg_le]
    refine (col_lt (by norm_num) ?_).le
    have hb' : ‖b‖ ≤ 1 := ((up hQ).jet t).norm
    have dc := ((m.jet x).dirDerivWithin_ball (by trop) (asymptoticUnitVec 0)).norm
    dsimp only [E]
    trop [hb', dc, norm_sat (x 0), (m.jet x).norm, norm_asymptoticUnitVec (0 : Fin 3)]
  have add : -(1 / 8) ≤ b * (P + E) := by
    rw [mul_add]
    exact hE.trans (le_add_of_nonneg_left hP)
  change _ ≤ x 2 * (b * m.field x 2)
  rw [m.y_field]
  change _ ≤ x 2 * (b * ((P + E) * x 2))
  calc
    _ = x 2 ^ 2 * (-(1 / 8)) := by ring
    _ ≤ x 2 ^ 2 * (b * (P + E)) :=
      mul_le_mul_of_nonneg_left add (sq_nonneg _)
    _ = _ := by ring

/-- Near the relevant paths we agree exactly with
the unmodified Hamiltonian saddle. -/
lemma field_small {x} (hx : ‖x‖ ≤ wi 0.969) :
    m.field x = ![-x 0, 0, x 2] := by
  have hx' : ‖x‖ < ‖R‖ := hx.trans_lt (by trop)
  have h : m.H =ᶠ[𝓝 x] fun y => y 0 * y 2 := by
    filter_upwards [m.inside x (hx.trans_lt (by trop)),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with y hy hy'
    rw [H, hy, sat_small ((norm_le_pi_norm y 0).trans_lt hy'), one_pow, mul_one]
  have d (v) : dirDerivWithin univ v m.H x = v 0 * x 2 + x 0 * v 2 := by
    rw [dirDerivWithin_univ, h.fderiv_eq, ← dirDerivWithin_univ]
    chain_cd
    rfl
  rw [field, d, d]
  simp [asymptoticUnitVec]

lemma traj {q} (h : Pull q) (g : Pulley (q ^ 4))
    (x) (hx : x ∈ aperture (q ^ 4)) :
    CTraj (g.drive m.field) (fun t => stretch (g.k t) x) I := by
  have reg : Regular (fun t => stretch (g.k t) x) :=
    regularOn_stretch.comp (g.regular_k.prod (.const x)) fun t _ => (g.pos t).ne'
  refine ⟨reg.ni.mono (subset_univ _), ?_⟩
  intro t _
  rw [Pulley.drive, m.field_small (h.norm_stretch (g.mem t) hx)]
  apply HasDerivAt.hasDerivWithinAt
  unfold stretch
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i <;> simp
  · exact g.deriv_contract _ _
  · exact hasDerivAt_const _ _
  · exact ((g.deriv t).mul_const _).congr_deriv (mul_assoc ..)

end Cutoff

/-! ### Completion of the layout -/

/-- Aperture choreography as specified in `Geometry`. -/
public theorem plan [FarApart] {q} (h : Pull q) : ∃ p, Correct q p := by
  obtain ⟨u, hu, U⟩ := unpack h
  obtain ⟨l, hl, L⟩ := load h
  obtain ⟨v, hv, thin, V⟩ := pack h
  obtain ⟨m⟩ := exists_cutoff
  have hQ := h.Q_large.le
  refine ⟨⟨u, l, (down hQ).drive m.field, (up hQ).drive m.field, v, (up hQ).k⟩, ?_⟩
  have high : 1 ≤ e 211 := by trop
  refine
    { unpack := hu
      load := hl
      pack := hv
      approach := m.dynamo.maneuver high _
      depart := m.dynamo.maneuver high _
      depart_noncompression := fun _ _ => m.depart hQ _
      pack_thin := thin _ _
      step_ni := (up hQ).regular_k.ni.mono (subset_univ _)
      step_mono := (up_mono hQ).monotoneOn _
      step_zero := up_zero hQ
      step_one := up_one hQ
      approaches := ?_
      departs := m.traj h _
      loads := L
      packs := V
      unpacks := U }
  intro x hx
  simpa only [down_eq] using m.traj h (down hQ) x hx

end HarmonicTransfer.TwoRegionControl.Layout

end

end OAI.MathematicalPhysics.NavierStokes
