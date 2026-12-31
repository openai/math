module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Circuit

/-!
# Causality and geometry

Verification on real hardware. `OnAir` refers to a run (hardware
executes, timestamp by timestamp, the pose rule from `Schema` on
the snapshot from `Circuit`; auxiliary probe offsets are zero).

1. Causal guarantees for different runs (through rates, currents
   and finally the entire pose view).
2. Moving placements within one run.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration

open Set Mask

lemma cut_eq {S X : Type} [LinearOrder S] [Zero X] {a b t : S} {x y : X}
    (h : t ∈ Ico a b → x = y) : cut a b t x = cut a b t y := by
  unfold cut
  split_ifs
  · exact h ‹_›
  · rfl

end StableCascade.FrameRegistration

/-!
## Causal guarantees

Horizon `v`: information through strictly earlier times, current
slot from here to `v`. (For solver deployment see `Line`.)

* When child-rate messages are available that far, the rate and
  clock can be matched that far, provided the beacon is already
  available by the time it can affect the rate.
* Adding regular incoming, we can match our motion conformably.
  **Positions themselves at** the next time `v` are available too,
  including readings whose inclusion gates might switch at that knot.
  This uses the causal primitives in both frame translations
  and child displacement.
* With child singular message too we have a view match.

Scalar feed parameters (scale and viscosity) are special:
they are only available once the beacon shines in full.
-/

namespace StableCascade.FrameRegistration.Raw
open Analysis.AsymptoticField Set
open scoped FastVector

variable [Scale] [Params] [Score] [Registry]
variable {i : ℕ} {s : Radio i} {x y : Input} {t v : ℝ} {b c : Bundle}

/-- A posing of offset-free input as computed by the circuit. -/
structure OnAir (s : Radio i) (x : Input) (b : Bundle) : Prop where
  dry : x.2.2.2 = 0
  shows (t : ℝ) : look b t = transmit s x t

namespace OnAir

variable (h : OnAir s x b)
include h

lemma phase (t) : look b t = Mask.bundle t (lookGear b.1 t) := by
  change look b t = Mask.bundle t (look b t).1
  rw [h.shows]
  rfl

lemma notes (t) : lookNote (note b) t = (snap s x t).note :=
  congrArg (fun p => p.1.2.1) (h.shows t)

lemma charts (t) : lookTravel (travel b) t = (snap s x t).travel :=
  congrArg (fun p => p.1.2.2) (h.shows t)

lemma feeds (t) : lookFeed (feed b) t = (snap s x t).feed (cargo i x t) :=
  congrArg (fun p => p.1.1.2) (h.shows t)

lemma issue (t) : portJ b t = cargo i x t := by
  have e : portJ b t = Mask.cut 1 (Age.R.last i) t (cargo i x t) :=
    congrArg (fun p => p.2.2.2.1) (h.feeds t)
  rw [e]
  unfold cargo Mask.cut
  split <;> rfl

lemma m_eq : m b = length (s.σ x.1) := by
  have e : m b = length (s.σ x.1 + x.2.2.2.1) :=
    congrArg (fun p => p.2.2.2.2) (h.feeds 0)
  rw [e, h.dry, Prod.fst_zero, add_zero]

lemma slots (t) : lookSlotting b.1.1.1 t = (snap s x t).slotting :=
  congrArg (fun p => p.1.1.1) (h.shows t)

lemma slot_life (ht : t ∈ Age.R.life i) :
    regular b t = (snap s x t).regular ∧ α b t = 1 + (snap s x t).excess ∧
    warp b t = (snap s x t).warp := by
  have e : lookSlotting b.1.1.1 t = ((snap s x t).regular, (snap s x t).excess, (snap s x t).warp) :=
    (h.slots t).trans (ite_eq_left ht)
  exact ⟨congrArg Prod.fst e, congrArg (fun p => 1 + p.2.1) e, congrArg (fun p => p.2.2) e⟩

lemma slot_else (ht : t ∉ Age.R.life i) :
    regular b t = 0 ∧ α b t = 1 ∧ warp b t = 0 := by
  have e : lookSlotting b.1.1.1 t = 0 := (h.slots t).trans (ite_eq_right ht)
  exact ⟨congrArg Prod.fst e, (congrArg (fun p => 1 + p.2.1) e).trans (add_zero _),
    congrArg (fun p => p.2.2) e⟩

lemma regular_eq (ht : t ∈ Age.R.life i) :
    regular b t = Score.rawH i t + x.1 t + warp b t • Score.rawH' i t := by
  rw [(h.slot_life ht).1, (h.slot_life ht).2.2]
  rfl

/-! ### Rates -/

lemma dawn (ht : t ∈ Age.R.life i) (he : t ≤ 0.126) :
    α b t = 1 ∧ warp b t = 0 := by
  rw [(h.slot_life ht).2.1, (h.slot_life ht).2.2]
  have e : ¬1 ≤ t := not_le.mpr (he.trans_lt (by norm_num))
  obtain ⟨r, r'⟩ := rise_off (show (0 : ℝ) < 0.002 by norm_num) he
  simp [Sample.excess, Sample.warp, Sample.step, Sample.step', snap,
    delay, surge, Mask.cut, e, dial_eq ht, r, r']

variable (g : OnAir s y c)
include g

theorem rates
    (k : 0.126 < v → EqOn x.1 y.1 (Iio 0.12))
    (d : EqOn x.2.1 y.2.1 (before i v)) :
    RateMatch v b c := by
  suffices r : ∀ t < v, α b t = α c t ∧ warp b t = warp c t from
    ⟨fun _ e => (r _ e).1, fun _ e => (r _ e).2⟩
  intro t ht
  by_cases l : t ∈ Age.R.life i
  · rcases le_or_gt t 0.126 with early | late
    · simp only [(h.dawn l early).1, (h.dawn l early).2, (g.dawn l early).1, (g.dawn l early).2,
        and_self]
    rw [(h.slot_life l).2.1, (h.slot_life l).2.2, (g.slot_life l).2.1, (g.slot_life l).2.2]
    simp only [Sample.excess, Sample.warp, Sample.gain, Sample.l, Sample.q, Sample.beta,
      Sample.lam, Sample.step, Sample.step', snap, s.θ_congr (k (late.trans ht)),
      delay_congr d ht.le, surge_congr d ht, and_self]
  · simp only [(h.slot_else l).2.1, (h.slot_else l).2.2,
      (g.slot_else l).2.1, (g.slot_else l).2.2, and_self]

end OnAir

/-! ### Position data

Despite nested gates the key observation is simple: inputs for
**current velocities** can be erased in the snapshot, leaving
positions unchanged.
-/

section
omit [Scale] [Score] [Registry]

private def sites (n : NoteAt ℝ HighJet) (r : TravelAt ℝ) :=
  ((n.1.2.1, n.1.2.2.1, n.1.2.2.2.1), n.2.2, r.1.1, r.2.1.1, r.2.2)

private def whereAt (b : Bundle) (t : ℝ) :=
  sites (lookNote (note b) t) (lookTravel (travel b) t)

private def erase (z : Sample ℝ ℝ HighJet) :=
  { z with k := 0, rush := 0, TF' := 0 }

omit [Params] in
private lemma in_gate {X Y : Type} (p : X → Y) {a b t : ℝ} {u v w : X}
    (h : p u = p v) : p (patch a b t u w) = p (patch a b t v w) := by
  unfold patch
  split
  · exact h
  · rfl

private lemma sites_erase (z : Sample ℝ ℝ HighJet) :
    sites z.note z.travel = sites (erase z).note (erase z).travel := by
  unfold sites Sample.note Sample.travel
  refine congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk rfl
    (congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk ?_ rfl)))
  · exact in_gate (fun p : HighJet × FrameAt ℝ => (p.2.1, p.2.2.1, p.2.2.2.1)) rfl
  · exact in_gate Prod.fst rfl
  · exact in_gate Prod.fst rfl

end

section
omit [Score] [Registry]

lemma C_congr (h : (lookNote (note b) t).2.2 = (lookNote (note c) t).2.2) :
    C i b t = C i c t := by
  have h1 : (note b).2.2.1 t = (note c).2.2.1 t := congrArg Prod.fst h
  have h2 : (note b).2.2.2 t = (note c).2.2.2 t := congrArg Prod.snd h
  rw [C, C, h1, h2]

lemma arm_congr (h : lookNote (note b) t = lookNote (note c) t) :
    arm i b t = arm i c t := by
  have hF : lookFrame (note b).1.2 t = lookFrame (note c).1.2 t :=
    congrArg (fun p => p.1.2) h
  rw [arm, arm, F, F, hF, C_congr (congrArg (fun p => p.2.2) h)]

private lemma seats (i : ℕ) (h : whereAt b t = whereAt c t) :
    P b t = P c t ∧
    (toMain b t).toSeat = (toMain c t).toSeat ∧
    (side b t).toSeat = (side c t).toSeat ∧
    (arm i b t).still = (arm i c t).still := by
  have p : P b t = P c t := by
    have e := congrArg (fun z => frame z.2.2.2.2) h
    exact e
  have f : (F b t).still = (F c t).still := by
    have e := congrArg (fun z => frame z.1) h
    exact e
  refine ⟨p, ?_, ?_, ?_⟩
  · unfold toMain
    split
    · exact congrArg (fun z => (frame z.2.2.1).seat) h
    · exact congrArg Frame.seat p
  · unfold side
    split
    · exact congrArg (fun z => (frame z.2.2.2.1).seat) h
    · have g := congrArg Frame.seat f
      exact g
  · have g := congrArg₂ (fun x y : StableCascade.Frame => (x.comp y).still) f
      (C_congr (i := i) (congrArg (fun z => z.2.1) h))
    exact g

end

namespace OnAir

variable (h : OnAir s x b) (g : OnAir s y c)
include h g

set_option backward.isDefEq.respectTransparency false in
lemma early (ht : t < 0.12) :
    lookNote (note b) t = lookNote (note c) t ∧
    lookTravel (travel b) t = lookTravel (travel c) t := by
  rw [h.notes, g.notes, h.charts, g.charts]
  have a : ¬0.129 ≤ t := not_le.mpr (ht.trans (by norm_num))
  have e : ¬0.35 ≤ t := not_le.mpr (ht.trans (by norm_num))
  have d : ¬1 ≤ t := not_le.mpr (ht.trans (by norm_num))
  simp [Sample.note, Sample.travel, patch, Sample.home, Sample.one, Mask.cut, snap, a, e, d]

variable (k : EqOn x.1 y.1 (Iio v)) (d : EqOn x.2.1 y.2.1 (before i v))
include k d

private lemma sync (hv : 0.12 ≤ v) :
    (∀ t ≤ v, erase (snap s x t) = erase (snap s y t)) ∧
    ∀ t < v, snap s x t = snap s y t := by
  obtain ⟨rate, pos⟩ := s.through hv k
  have θ := s.θ_congr (k.mono (Iio_subset_Iio hv))
  have place t (ht : t ≤ v) := cut_eq fun mem => pos t mem ht
  constructor
  · intro t ht
    simp only [erase, snap, θ, h.dry, g.dry, place t ht, delay_congr d ht]
  · intro t ht
    have slide := cut_eq fun mem => rate t mem ht
    simp only [snap, θ, h.dry, g.dry, place t ht.le,
      delay_congr d ht.le, k ht, slide, surge_congr d ht]

private lemma synchronized (ht : t < v) :
    lookNote (note b) t = lookNote (note c) t ∧
    lookTravel (travel b) t = lookTravel (travel c) t := by
  rcases lt_or_ge v 0.12 with l | l
  · exact h.early g (ht.trans l)
  rw [h.notes, g.notes, h.charts, g.charts, (h.sync g k d l).2 t ht]
  constructor <;> rfl

private lemma positions (ht : t ≤ v) : whereAt b t = whereAt c t := by
  rcases lt_or_ge v 0.12 with l | l
  · have a := h.early g (ht.trans_lt l)
    exact congrArg₂ sites a.1 a.2
  rw [whereAt, whereAt, h.notes, g.notes, h.charts, g.charts, sites_erase (snap s x t),
    sites_erase (snap s y t), (h.sync g k d l).1 t ht]

theorem currents : RegularMatch i v b c := by
  have r := h.rates g (fun l => k.mono
    (Iio_subset_Iio ((show (0.12 : ℝ) ≤ 0.126 by norm_num).trans l.le))) d
  have a t (ht : t ≤ v) := seats i (h.positions g k d ht)
  refine {
    toRateMatch := r
    scale := fun hv => by rw [h.m_eq, g.m_eq, Radio.σ,
      Radio.σ, s.θ_congr (k.mono (Iio_subset_Iio hv))]
    regular := fun t ht => ?_
    note := fun _ ht => (h.synchronized g k d ht).1
    travel := fun _ ht => (h.synchronized g k d ht).2
    main := fun _ ht => (a _ ht).1
    landing := fun ht => (a _ ht).2.1
    issued := fun ht => (a _ ht).2.2.1
    still := fun ht => (a _ ht).2.2.2
    arm := fun _ ht => arm_congr (h.synchronized g k d ht).1 }
  by_cases l : t ∈ Age.R.life i
  · rw [h.regular_eq l, g.regular_eq l, k ht, r.warp ht]
  · rw [(h.slot_else l).1, (g.slot_else l).1]

theorem whole (j : EqOn x.2.2.1 y.2.2.1 (before i v)) : ViewMatch i v b c := by
  have port (t) (ht : t < v) : cargo i x t = cargo i y t := by
    rw [cargo, cargo, j (up_before ht)]
  have a := h.currents g k d
  refine ⟨a, fun t ht => ?_, fun hv t ht => ?_, fun t ht => ?_⟩
  · rw [h.issue, g.issue, port _ ht]
  · rw [h.feeds, g.feeds, (h.sync g k d hv).2 _ ht, port _ ht]
  · change (look b t).2.1.1 = (look c t).2.1.1
    rw [h.phase, g.phase]
    exact congrArg (Mask.cut _ _ t) (a.regular ht)

end OnAir
end StableCascade.FrameRegistration.Raw

/-!
## Moving placements

Kinematic part of raw pose. The placements for occupied chambers:

* Main to slot: P, a similarity of fixed shape from landing,
  the composition of current to slot F and intrinsic to current M.
* Issued (child slot) to slot: the arm, composition of F and cavity
  frame C.
* Trips: interpolations to P and F, respectively, with moving axes.

Velocities are right derivatives. In particular the interpolations are
checked with the **actual arrival position** at the transfer endpoint.
At issue we get exact placement compatibility since C has zero center
there.
-/

namespace StableCascade.FrameRegistration.Raw
open Analysis.AsymptoticField Set Ribbon
open scoped FastVector Matrix

/-! ### Trip kinematics -/

section

variable {a b : ℝ}

private lemma replace_moves {q r : ℝ → Ride} (h : Ride.Moves q (Icc a b))
    (e : EqOn r q (Ico a b)) (l : (r b).toSeat = (q b).toSeat) :
    Ride.Moves r (Icc a b) := by
  have z t (ht : t ∈ Icc a b) : (r t).toSeat = (q t).toSeat := by
    rcases ht.2.eq_or_lt with rfl | lt
    · exact l
    · exact congrArg _ (e ⟨ht.1, lt⟩)
  exact ⟨h.lin.congr_Ico (fun _ ht => congrArg _ (z _ ht)) (fun _ ht => congrArg _ (e ht)),
    h.c.congr_Ico (fun _ ht => congrArg _ (z _ ht)) (fun _ ht => congrArg _ (e ht))⟩

variable {p : ℝ → Sim ℝ} {v : ℝ → Triple ℝ}

private def leading (a w : ℝ) (p : ℝ → Sim ℝ) (v : ℝ → Triple ℝ) (t : ℝ) :=
  blend (cramp.raw a w t) (rise' a w t) (p t) (v t)

private lemma blend_motion {I} (h : HasDerivR p (fun t => (0, 0, v t)) I)
    (l : ∀ t ∈ I, 1 / 4 ≤ (p t).2.1) (a w) :
    Ride.Moves (fun t => ride (leading a w p v t).1 (leading a w p v t).2) I := by
  apply ride_moves
  · constructor
    · exact continuousOn_const.add
        ((cramp.raw_smooth ..).continuous.continuousOn.smul (h.cont.sub continuousOn_const))
    · intro t ht
      have g := ((rise_deriv a w t).hasDerivWithinAt.smul
        ((h.deriv t ht).sub_const origin)).const_add origin
      simp only [Prod.smul_mk, smul_zero] at g
      rwa [add_comm] at g
  · intro t ht
    obtain ⟨g, e⟩ := rise_bounds a w t
    change 1 / 4 ≤ 1 + cramp.raw a w t * ((p t).2.1 - 1)
    linarith [mul_le_mul_of_nonneg_left (l t ht) g]

/-- The trip protocol approaches a moving target, picking up from
rest and agreeing in position by the endpoint. -/
private lemma approach {w : ℝ} {r : ℝ → Ride}
    (ha : 0 ≤ a) (wp : 0 < w) (time : a + w ≤ b)
    (move : HasDerivR p (fun t => (0, 0, v t)) (Icc a b))
    (len : ∀ t ∈ Icc a b, 1 / 4 ≤ (p t).2.1)
    (play : ∀ t ∈ Ico 0 b, r t = Function.uncurry ride
      (patch a b t (leading a w p v t) (origin, 0)))
    (land : (r b).toSeat = (frame (p b)).seat) :
    Ride.Moves r (Icc 0 b) ∧ ∀ t ∈ Ico 0 a, r t = .refl := by
  have ab : a < b := (lt_add_of_pos_right a wp).trans_le time
  have rest t (ht : t ∈ Ico 0 a) : r t = .refl := by
    rw [play t ⟨ht.1, ht.2.trans ab⟩, patch, ite_eq_right (fun h => not_le.mpr ht.2 h.1)]
    exact ride_id
  have moving t (ht : t ∈ Ico a b) :
      r t = ride (leading a w p v t).1 (leading a w p v t).2 :=
    (play t ⟨ha.trans ht.1, ht.2⟩).trans (congrArg _ (ite_eq_left ht))
  have right : Ride.Moves r (Icc a b) := by
    refine replace_moves (blend_motion move len a w) (fun _ ht => moving _ ht) ?_
    rw [land]
    simp [ride, leading, blend, (rise_full wp time).1]
  have left : Ride.Moves r (Icc 0 a) := by
    refine (Ride.moves_refl _).congr fun t ht => ?_
    rcases ht.2.eq_or_lt with rfl | lt
    · rw [moving _ ⟨le_rfl, ab⟩]
      obtain ⟨l, m⟩ := rise_off wp (le_refl t)
      simp [leading, blend, l, m, origin]
      exact ride_id
    · exact rest _ ⟨ht.1, lt⟩
  exact ⟨⟨left.lin.join right.lin, left.c.join right.c⟩, rest⟩

end

variable [Scale] {i : ℕ}

abbrev active (i : ℕ) := Ico (0.129 : ℝ) (Age.R.last i)
lemma cavity_main : cavity i ⊆ main i := Ico_subset_Ico_left (by norm_num)
lemma main_active : main i ⊆ active i := Ico_subset_Ico_left (by norm_num)
lemma active_seal : active i ⊆ hearing i := Ico_subset_Ico_left (by norm_num)
lemma active_life : active i ⊆ Age.R.life i := active_seal.trans hearing_life
lemma main_life : main i ⊆ Age.R.life i := main_active.trans active_life
lemma cavity_one : (1 : ℝ) ∈ cavity i := ⟨le_rfl, (Age.R.good i).one_lt_last⟩
lemma main_left : (0.13 : ℝ) ∈ main i :=
  ⟨le_rfl, lt_trans (by norm_num) (Age.R.good i).one_lt_last⟩

variable [Params] [Score] [Registry]
variable {s : Radio i} {x : Input} {t : ℝ} {b : Bundle}

local notation "shot" => snap s x

namespace OnAir

/-! ### Charts and axes -/

lemma long : 1 / 4 ≤ (shot t).l := (show (1 : ℝ) / 4 ≤ 3 / 4 by norm_num).trans (length_ge _)
lemma both_long : 1 / 4 ≤ (shot t).P.2.1 :=
  calc 1 / 4 ≤ (3 / 4) * (3 / 4) := by norm_num
       _ ≤ (shot t).l * (shot t).m :=
         mul_le_mul (length_ge _) (length_ge _) (by norm_num)
           (le_trans (by norm_num) (length_ge _))

variable (h : OnAir s x b)
include h

lemma after (t) : (shot t).after = 0 := by simp [Sample.after, snap, h.dry]

lemma similarity (t) : (shot t).similarity = s.σ x.1 := by
  rw [Sample.similarity, h.after, add_zero]
  rfl

lemma size (t) : (shot t).m = m b := by rw [Sample.m, h.similarity, h.m_eq]

lemma first (ht : t ∈ active i) :
    (current b t, lookFrame (note b).1.2 t) = ((shot t).current, (shot t).F) := by
  change (lookNote (note b) t).1 = _
  rw [h.notes]
  exact ite_eq_left ht

lemma second (ht : t ∈ active i) :
    (lookNote (note b) t).2.1 = (shot t).M := by
  rw [h.notes]
  exact ite_eq_left ht

lemma z_eq (ht : t ∈ active i) : z b t = WithLp.toLp 2 (shot t).z :=
  congrArg (fun p => WithLp.toLp 2 p.2.1) (h.second ht)

lemma zBoost_eq (ht : t ∈ active i) : zBoost b t = WithLp.toLp 2 (shot t).zBoost :=
  congrArg (fun p => WithLp.toLp 2 p.2.2) (h.second ht)

lemma F_view (ht : t ∈ active i) :
    F b t = frame ((shot t).spin, (shot t).l, (shot t).TF) (WithLp.toLp 2 (shot t).boost) := by
  have e : lookFrame (note b).1.2 t = (shot t).F := congrArg Prod.snd (h.first ht)
  rw [F, e]
  rfl

lemma P_view (ht : t ∈ active i) :
    P b t = frame (shot t).P := by
  change frame (lookTravel (travel b) t).2.2 = _
  rw [h.charts]
  exact congrArg (frame ·) (ite_eq_left ht)

lemma F_l (ht : t ∈ active i) : (F b t).l = (shot t).l := by
  rw [h.F_view ht]
  exact frame_l long _

lemma F_R (ht : t ∈ active i) : (F b t).R = rot (shot t).spin := by rw [h.F_view ht]; rfl

lemma fixed (ht : t ∈ main i) : (F b t).l = (F b 1).l ∧ (F b t).R = (F b 1).R := by
  have a := main_active ht
  have e : (1 : ℝ) ∈ active i := main_active (cavity_main cavity_one)
  rw [h.F_l a, h.F_l e, h.F_R a, h.F_R e]
  exact ⟨rfl, rfl⟩

lemma axis (ht : t ∈ main i) :
    (note b).2.1.1 t = m b ∧
    (P b t).l = (F b t).l * m b ∧
    (P b t).R = (F b t).R ∧
    (P b t).c = (F b t).space (z b t) := by
  have a := main_active ht
  rw [← h.size t, h.P_view a]
  refine ⟨congrArg Prod.fst (h.second a), ?_, (h.F_R a).symm, ?_⟩
  · rw [h.F_l a]
    exact frame_l both_long _
  rw [Frame.space, h.F_l a, h.z_eq a, h.F_view a]
  rfl

/-! ### Trip endpoints -/

omit h in
lemma motionF :
    HasDerivR (fun t => (shot t).TF) (fun t => (shot t).TF') (active i) :=
  ((s.moves x.1).mono active_life).congr
    (fun _ ht => ite_eq_left (active_seal ht)) (fun _ ht => ite_eq_left (active_seal ht))

lemma motionP :
    HasDerivR (fun t => (shot t).P) (fun t => (0, 0, (shot t).Pvel)) (active i) := by
  have walk_ : HasDerivR (fun t => (shot t).Z) (fun t => (shot t).Z') (active i) :=
    ((walk_moves i).mono active_life).congr
      (fun _ ht => ite_eq_left (active_seal ht)) (fun _ ht => ite_eq_left (active_seal ht))
  have vel : HasDerivR (fun t => (shot t).z) (fun t => (shot t).z') (active i) := by
    simp only [Sample.z, Sample.z', h.similarity]
    exact walk_.map (ContinuousLinearMap.lsmul ℝ ℝ (s.σ x.1))
  let L := (shot 0).l • (cay (shot 0).spin).mulVecLin.toContinuousLinearMap
  simp only [Sample.P, h.size]
  exact (HasDerivR.const (shot 0).spin _).prodMk
    ((HasDerivR.const ((shot 0).l * m b) _).prodMk (motionF.add (vel.map L)))

omit h in
lemma home_eq (ht : t ∈ Age.R.life i) : (shot t).home = origin :=
  congrArg (fun r => (0, r, 0)) (ite_eq_left ht)

omit h in
lemma age_eq (ht : t ∈ Age.R.life i) : (shot t).age = t := dial_eq ht

lemma landing :
    Ride.Moves (toMain b) (Icc 0 0.13) ∧ ∀ t ∈ Ico 0 0.129, toMain b t = .refl := by
  have l := main_active (i := i) main_left
  refine approach (w := 0.001) (p := fun t => (shot t).P)
    (v := fun t => (shot t).Pvel) (by norm_num) (by norm_num) (by norm_num)
    (h.motionP.mono (fun _ ht => ⟨ht.1, ht.2.trans_lt l.2⟩))
    (fun _ _ => both_long) ?_ ?_
  · intro t ht
    have life : t ∈ Age.R.life i := ⟨ht.1, ht.2.trans l.2⟩
    rw [toMain, ite_eq_left ht.2]
    change Function.uncurry ride (lookTravel (travel b) t).1 = _
    rw [h.charts, Sample.travel, home_eq life, Sample.landing, age_eq life]
    rfl
  · rw [toMain_land]
    exact congrArg Frame.seat (h.P_view l)

lemma handing :
    Ride.Moves (side b) (Icc 0 1) ∧ ∀ t ∈ Ico 0 0.35, side b t = .refl := by
  have l : 1 ∈ active i := main_active (cavity_main cavity_one)
  have a : Icc 0.35 1 ⊆ active i :=
    fun _ ht => ⟨le_trans (by norm_num) ht.1, ht.2.trans_lt l.2⟩
  refine approach (w := 0.05) (p := fun t => ((shot t).spin, (shot t).l, (shot t).TF))
    (v := fun t => (shot t).TF') (by norm_num) (by norm_num) (by norm_num) ?_
    (fun _ _ => long) ?_ ?_
  · exact (HasDerivR.const (shot 0).spin _).prodMk
      ((HasDerivR.const (shot 0).l _).prodMk (motionF.mono a))
  · intro t ht
    have life : t ∈ Age.R.life i := ⟨ht.1, ht.2.trans l.2⟩
    rw [side, ite_eq_left ht.2]
    change Function.uncurry ride (lookTravel (travel b) t).2.1 = _
    rw [h.charts, Sample.travel, home_eq life, Sample.side, age_eq life]
    rfl
  · rw [side_issue, h.F_view l]
    rfl

/-! ### Speed and boosts -/

lemma pace (t) : a b t = 1 + (shot t).rush := by
  have e : (feed b).2.1.1 t = Mask.cut 1 (Age.R.last i) t (surge i x.2.1 t) :=
    congrArg (fun p => p.2.1.1) (h.feeds t)
  change 1 + (feed b).2.1.1 t = 1 + surge i x.2.1 t
  rw [e]
  unfold surge Mask.cut
  split <;> rfl

lemma rate (ht : t ∈ Age.R.life i) :
    a b t = if t < 1 then 1 else 1 + x.2.1 (Age.R.up i t) := by
  rw [h.pace]
  simp only [snap, surge, Mask.cut, ht.2, and_true, ← not_le, ite_not]
  split <;> simp

lemma speed (ht : t ∈ main i) :
    α b t = (F b t).l ^ 2 * a b t := by
  have life := main_life ht
  rw [(h.slot_life life).2.1, h.F_l (main_active ht), h.pace, Sample.excess]
  obtain ⟨g, g'⟩ := rise_full (show (0 : ℝ) < 0.002 by norm_num)
    (show 0.126 + _ ≤ t from le_trans (by norm_num) ht.1)
  have r : (shot t).step = 1 := by rw [Sample.step, age_eq life]; exact g
  have r' : (shot t).step' = 0 := by rw [Sample.step', age_eq life]; exact g'
  rw [r, r', Sample.gain]
  ring

lemma third (ht : t ∈ cavity i) :
    (lookNote (note b) t).2.2 = ((shot t).Cpos, (shot t).drift) := by
  rw [h.notes]; exact ite_eq_left ht

lemma child_pos (ht : t ∈ cavity i) : (C i b t).c = WithLp.toLp 2 (shot t).Cpos :=
  congrArg (fun p => WithLp.toLp 2 p.1) (h.third ht)

lemma issued (ht : t ∈ cavity i) : (C i b t).u = -(WithLp.toLp 2 (boost i)) :=
  congrArg (fun p => WithLp.toLp 2 p.2) (h.third ht)

lemma issue_center : (C i b 1).c = 0 := by
  have l := cavity_one (i := i)
  rw [h.child_pos l, Sample.Cpos, age_eq (cavity_life l)]
  simp [snap, delay_one]

lemma motionC :
    HasDerivR (fun t => (C i b t).c) (fun t => a b t • (C i b t).u) (cavity i) := by
  have id : HasDerivR (fun t => t - 1) (fun _ => 1) (cavity i) :=
    ⟨by fun_prop, fun t _ => (hasDerivWithinAt_id t _).sub_const 1⟩
  let L : ℝ →L[ℝ] R3 := .toSpanSingleton ℝ (-(WithLp.toLp 2 (boost i)))
  refine ((id.add (delay_rate (d := x.2.1))).map L).congr (fun t ht => ?_) (fun t ht => ?_)
  · rw [h.child_pos ht, Sample.Cpos, age_eq (cavity_life ht)]
    rfl
  · rw [h.pace, h.issued ht]
    rfl

variable (floor : ∀ t ∈ main i, 1 / 2 ≤ a b t)
include floor

lemma boosted (ht : t ∈ main i) :
    α b t • (F b t).u = WithLp.toLp 2 (shot t).TF' ∧
    a b t • zBoost b t = WithLp.toLp 2 (shot t).z' := by
  have ha : a b t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (floor t ht))
  have l : (shot t).l ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) long)
  have per : period (shot t).rush = (a b t)⁻¹ := by
    rw [period, ← h.pace, max_eq_left (floor t ht)]
  have ac := main_active ht
  rw [h.speed ht, h.F_l ac, h.F_view ac, h.zBoost_eq ac, Sample.zBoost, Sample.boost, per]
  simp only [frame, WithLp.toLp_smul, smul_smul]
  rw [mul_inv_cancel₀ ha,
    show (shot t).l ^ 2 * a b t * ((shot t).l⁻¹ ^ 2 * (a b t)⁻¹) = 1 by field_simp]
  simp

lemma moves : Ride.Moves (mainRide b) (main i) := by
  refine (ride_moves (h.motionP.mono main_active) (fun _ _ => both_long)).congr fun t ht => ?_
  obtain ⟨f, g⟩ := h.boosted floor ht
  have ac := main_active ht
  have z : dlin (shot t).P (0, 0, (shot t).Pvel) = 0 := dlin_zero _
  beta_reduce
  rw [mainRide, ride, h.P_view ac, z, f, mul_comm
    (a b t), mul_smul, ← map_smul, g, h.F_l ac, h.F_R ac]
  rfl

lemma arm_moves :
    HasDerivR (fun t => (arm i b t).c) (fun t => α b t • (arm i b t).u) (cavity i) := by
  let raw := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let L := (shot 0).l • rot (shot 0).spin
  have w := (motionF (s := s) (x := x)).mono (cavity_main.trans main_active)
  refine ((w.map raw).add (h.motionC.map L)).congr (fun t ht => ?_) (fun t ht => ?_)
  · have ac := main_active (cavity_main ht)
    change (F b t).space _ = _
    rw [Frame.space, h.F_l ac, h.F_R ac, h.F_view ac]
    rfl
  · have mn := cavity_main ht
    have ac := main_active mn
    change α b t • ((F b t).u + (F b t).l⁻¹ • (F b t).R (C i b t).u) = _
    have eq : α b t * (F b t).l⁻¹ = (F b t).l * a b t := by
      rw [h.speed mn]
      field_simp [(F b t).pos.ne']
    rw [smul_add, (h.boosted floor mn).1, smul_smul, eq, mul_smul, ← map_smul, h.F_l ac, h.F_R ac]
    rfl

end OnAir
end StableCascade.FrameRegistration.Raw

end

end OAI.MathematicalPhysics.NavierStokes
