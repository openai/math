module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Circuit

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.TipShear
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Iris.Calibrate


open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Two-component shear by a tip translation

Tune the winding so input pitch (in cells) is exactly one output period
(in tube coordinates). The meridian shift there is tiny by the transverse
degree gain, hence available in both transverse coordinates. Tip
translations become the desired shear upon unwinding.

Frames are in two halves; the tip translation itself has tame cost so
belongs on either side. No derivative estimates for the resulting change
of labels are required.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology FastVector

namespace VorticityPreparation.LayerGeneration.Purify.Iris
open LocalizedVorticity LocalizedVorticity.Lens VortexWinding Light Screen

variable {p : TierBudgets} {h P : ℝ}

abbrev pitchRange (p : TierBudgets) := Icc (p.tierBudget 225000)⁻¹ (p.V ^ (0.26 : ℝ))

structure Skew (p : TierBudgets) (b : Booth) (h P : ℝ) (d : Spindle) (r : Rig) : Prop extends
    Circuit p b (cartSeat p) d r where
  step : 0 < d.J
  round : d.w.d = d.w.e
  pitch : 0 < h ∧ 0 < P ∧ h * P * d.w.m ^ d.J = d.δ
  range : d.δ ∈ cartRange p
  gain : d.w.X d.J ≤ p.V ^ (-0.2 : ℝ)

lemma skew {b C} (H : House p b) (s : Films p C) (k : PitchOK p h) (hp : P ∈ pitchRange p) :
    ∃ d r, Skew p b h P d r := by
  let D := Real.sqrt (p.tierBudget 42000 / (h * P))
  have hh : 0 < h := by payfund [k.1]
  have p0 : 0 < P := by payfund [hp.1]
  have t : D ^ 2 = p.tierBudget 42000 / (h * P) := Real.sq_sqrt (by payfund [hh, p0])
  have ht : 0 ≤ D := Real.sqrt_nonneg _
  have lo : p.V ^ (0.2 : ℝ) ≤ D := by payfund [hh, p0, ht, t, k.2, hp.2]
  have hi : D ≤ p.V := by payfund [k.1, hp.1, ht, t]
  obtain ⟨m, g⟩ := s D D (by payfund [lo]) le_rfl (by payfund [lo]) hi
  let δ := h * P * m.w.m ^ m.J
  have hd : δ ∈ cartRange p := by
    unfold δ
    rw [Single.m, mul_pow]
    constructor
    · payfund [hh, p0, lo, t, g.d_pow.1, g.e_pow.1]
    · payfund [hh, p0, lo, t, g.d_pow.1, g.d_pow.2, g.e_pow.1, g.e_pow.2, g.cheap]
  obtain ⟨r, c⟩ := g.circuit H (girth_cart hd)
  refine ⟨_, r, c, g.J_pos, g.iso rfl, ⟨hh, p0, rfl⟩, hd, ?_⟩
  change m.w.X m.J ≤ _
  rw [Single.X, mul_pow]
  payfund [one_le_pow₀ (n := m.J) g.b_one, g.d_pow.1, lo]

/-! ### The tip pair -/

abbrev Tiny (p : TierBudgets) := Engraving (p.tierBudget 70000)⁻¹ (p.tierBudget 70001)⁻¹

private lemma Tiny.act {u} (h : Tiny p u) (hc : Tip.C ≤ p.tierBudget 0) :
    ∃ F : Motion, F.IsMove ∧ F.SupportedIn
      (closedBall 0 (p.tierBudget 0)) ∧ F.Bound (p.tierBudget 70001) ∧
      ∀ x ∈ core, F 1 (volumeCoordinates x) = volumeCoordinates (x + u (x 2) • unitVec 0) := by
  have c : Tip.Cut (p.tierBudget 70000)⁻¹ (p.tierBudget 70001)⁻¹ u :=
    ⟨h.2, h.1, by payfund [], by payfund [], by payfund [hc]⟩
  exact ⟨_, c.move, c.supp.mono (closedBall_subset_closedBall (by payfund [])),
    c.bound (by payfund [hc]), c.shift⟩

/-- Quarter turns in the meridians give the second component
from the first. -/
lemma Docks.pair (k : Docks p) (hc : Tip.C ≤ p.tierBudget 0) :
    ∀ u v, Tiny p u → Tiny p v →
      ∃ F : Motion, F.IsMove ∧ F.SupportedIn (closedBall 0 (p.tierBudget 0)) ∧
        F.Bound (p.tierBudget 71000) ∧
        ∀ x ∈ core, jog u v x ∈ core → F 1 (volumeCoordinates x) = volumeCoordinates (jog u v x) := by
  intro u v hu hv
  obtain ⟨_, c, r⟩ := k.roller
  obtain ⟨R, m, s, b, e⟩ := r 0
  obtain ⟨U, um, us, ub, ue⟩ := hu.act hc
  obtain ⟨V, vm, vs, vb, ve⟩ := hv.act hc
  have sr := s.mono (closedBall_subset_closedBall c.2)
  have br : R.Bound (p.tierBudget 70001) := b.mono (by payfund [c.2])
  refine ⟨_, (um.trans m).trans (vm.trans m.symm), (us.trans sr).trans (vs.trans sr.symm),
    ((ub.trans br).trans (vb.trans br.symm)).mono (by payfund []), ?_⟩
  have turn {x} (hx : x ∈ core) : R 1 (volumeCoordinates x) = volumeCoordinates (axisY.symm x) := by
    rw [e _ (ctube_mono (by norm_num) (by norm_num) hx), zero_smul, add_zero]
  intro x hx hz
  simp only [Motion.trans_apply, ue x hx]
  apply (R.bijective 1).1
  set y := x + u (x 2) • unitVec 0
  have hy : y ∈ core := ⟨by simpa [jog, y] using hz.1, by simpa [y] using hx.2⟩
  have hy' : axisY.symm y ∈ core := by simpa [core] using axisY_on hy 0
  have lon : axisY.symm y 2 = x 2 := by simp [axisY_symm, y]
  have rot : axisY.symm (unitVec 1) = unitVec 0 := by
    rw [← aim_y_zero]
    exact axisY.symm_apply_apply _
  rw [R.apply_symm_apply, turn hy, turn hz, ve _ hy', lon, jog, ← add_assoc, map_add _ y,
    map_smul, rot]

/-! ### Calibrating the tip -/

namespace Skew

variable {b : Booth} {d : Spindle} {r : Rig} (c : Skew p b h P d r)
variable {u v : ℝ → ℝ} (hu : Ink p h u) (hv : Ink p h v)
include c

private lemma tiny (k : Ink p h u) : Tiny p (d.scale • (h • u)) := by
  refine ⟨fun z => congrArg (fun s => d.scale • (h • s)) (k.per z), fun j z => ?_⟩
  exact (((k.jet j z).const_smul h).const_smul d.scale).weaken
    (by unfold Spool.scale; payfund [c.gain, c.X_pos d.J, c.pitch.1, c.range.1])

variable {O : Axes} {E : Motion} {X : R3}

include hu hv

private lemma buffer (hx : X ∈ (cart p h).dom) :
    ‖h • yaw O P u v X‖ ≤ d.δ / 4 := by
  rw [yaw, smul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul h (_ + _)]
  set z := O.symm X 2 / P
  have aux := norm_add_le (u z • aim O 0) (v z • aim O 1)
  simp only [norm_smul, aim, O.norm_map, norm_unitVec, mul_one] at aux
  unfold aim
  payfund [aux, c.pitch.1, c.range.1, cart_norm c.pitch.1 hx,
    (hu.jet 0 z).norm_le, (hv.jet 0 z).norm_le]

private lemma tip (k : Docks p) (hc : Tip.C ≤ p.tierBudget 0) (e : d.Placed O 0 E) (w : Win r d.Q E) :
    ∃ H F, d.Voyage r fare (3 / 5) E H F ∧ ∀ X ∈ (cart p h).dom,
      F 1 (h • X) = h • yaw O P u v X := by
  obtain ⟨_, hr⟩ := c.ready
  obtain ⟨H, m, s, f, j⟩ := k.pair hc _ _ (c.tiny hu) (c.tiny hv)
  have price : 1 ≤ d.roof ∧ d.roof ≤ p.tierBudget 44000 := by
    rw [show d.roof = d.δ * d.w.L ^ d.J from rfl]
    constructor
    · payfund [c.range.1, one_le_pow₀ (n := d.J) c.L_one]
    · payfund [c.range.1, c.range.2, c.pow_L_le, c.overhead_le]
  have trip := c.voyage hr w fare_good (K := input p) (c.rate_eq.symm ▸ c.does)
    m s f (by payfund [price]) (by rw [c.size]; payfund [price]) (by payfund [price])
  refine ⟨_, _, trip, fun Y hx => trip.shear e c.toReady c.step c.round c.pitch.2.2.symm
    (h • u) (h • v) j ((cart_norm c.pitch.1 hx).trans (by payfund [c.range.1]))
    (c.buffer hu hv hx) ?_⟩
  have lon : (h • O.symm Y : R3) 2 / (h * P) = O.symm Y 2 / P :=
    mul_div_mul_left _ _ c.pitch.1.ne'
  simp only [yaw, aim, lon, Pi.smul_apply, smul_eq_mul, map_add, map_smul, smul_add, smul_smul]

/-! ### Playing in two halves -/

variable {a z : ℝ}

omit hu hv in
private lemma limb {F G : Motion} (e : Entrance p (cart p h) h d r O 0 E)
    (g : Projects p F G) (snaps : ∀ t ∈ Icc a z, ∃ j ≤ d.J, d.Snapshot E j (F t)) :
    (cart p h).Limb p h O P G a z := by
  intro t ht
  obtain ⟨j, hj, s⟩ := snaps t ht
  refine ⟨_, (c.frame e hj s).view g, rfl, ?_, ?_⟩
  · change ((d.w.d : ℝ) ^ j)⁻¹ = ((d.w.e : ℝ) ^ j)⁻¹
    rw [c.round]
  · rw [d.depth_m]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c.m_one hj)
      (mul_pos c.pitch.1 c.pitch.2.1).le).trans
      (c.pitch.2.2.trans_le (c.range.2.trans (by payfund [])))

end Skew

/-- Shear stroke, using both frames even for periodic projection. -/
lemma Films.shear {b C a z} {s : Setting p} {S}
    (f : Films p C) (H : House p b) (k : Docks p) (t : Tip.C ≤ p.tierBudget 0)
    (cell : PitchOK p s.h) (plates : Plates s p.hard) (g : Shear)
    (dur : z - a ∈ slotLen p) :
    ∃ F, (Op.shear g).Written s S b F a z := by
  obtain ⟨d, r, c⟩ := skew H f cell (plates.pitch g)
  obtain ⟨_, e, place⟩ := c.placed k c.pitch.1 c.range g.det_axis 0
  obtain ⟨_, F, voyage, jog⟩ := c.tip (plates.ink g).1 (plates.ink g).2 k t place e.toWin
  let G := F.slot a z
  have ev : (b.budget (cartSeat p)).Event a z G :=
    c.slot voyage.sealed (by unfold fare; payfund [c.rate_eq]) (by payfund [dur.1])
  have proj := tiles H ev
  have gap : 0 < z - a := by payfund [dur.1]
  have endpt : G z = F 1 := by funext x; rw [Motion.slot_apply, div_self gap.ne']
  refine ⟨G, ev, fun n => (n g rfl).elim, ?_⟩
  rintro _ e'
  cases e'
  refine ⟨c.limb e proj ?_, ?_, ?_⟩
  · intro s hs
    exact voyage.outward (t := (s - a) / (z - a))
      ((div_le_iff₀ gap).mpr (sub_le_iff_le_add'.mpr hs.2))
  · have sup : G.SupportedIn (closedBall 0 b.W) := ev.supp
    have sup' := (sup.symm.freeze z).trans sup
    have rev := (sup.periodization (pos_L H) (room H)).rebase sup (room H) z
    refine c.limb e (projects H sup' rev) ?_
    intro s hs
    have eq : ((G.symm.freeze z).trans G) s = F ((s - a) / (z - a)) ∘ F.symm 1 := by
      funext x
      rw [Motion.trans_apply, Motion.freeze_apply, Motion.symm_eq_of_eq endpt]; rfl
    rw [eq]
    exact voyage.returning ((le_div_iff₀ gap).mpr (le_sub_iff_add_le'.mpr hs.1))
  · intro X hx
    rw [(proj z).eqOn (mem_closedBall_zero_iff.mpr
      ((cart_norm c.pitch.1 hx).trans (by payfund []))), endpt, ← Shear.yaw_eq]
    exact jog X hx

end VorticityPreparation.LayerGeneration.Purify.Iris
end

/-! ## Assemble the purification program

Putting together the written strokes from iris constructions.
Choose the communication calibration once for the entire list (the schedule has
fixed-length talk intervals).
Mass and pitch thereby determine the amplifier aperture; we can
already draw the amplifier motions (no pilot profiles needed).

Concatenate in two ways:

* for a stroke like a scrub or communication, concatenate the
  sub-strokes returning the labels exactly, so the screen sees the
  very same pose in concatenation;
* in general, concatenate with a guarantee on the *velocity*,
  forgetting estimates on pose through the seams. Calibration
  and analysis of an individual stroke use its witness pose, not
  the full pose.
-/

noncomputable section
open Set
open VorticityPreparation.LocalizedVorticity Lens

namespace VorticityPreparation.LayerGeneration.Purify
open Light
variable {p : TierBudgets} {b : Booth} {a z : ℝ}

namespace Iris.Paints

lemma seq {seat t P Q} (hf : Paints b seat a t P) (hg : Paints b seat t z Q) :
    Paints b seat a z (fun H => P H ∧ Q H) := by
  obtain ⟨F, e, u, l⟩ := hf
  obtain ⟨G, d, v, r⟩ := hg
  have right x (hx : t ≤ x) : F.trans G x = G x := by rw [e.right G hx, u]; rfl
  refine ⟨_, e.seq d, (right z d.order).trans v, fun g eq => ⟨l g ?_, r g ?_⟩⟩
  · exact fun _ hx => (eq ⟨hx.1, hx.2.trans d.order⟩).trans (d.left _ hx.2)
  · exact fun _ hx => (eq ⟨e.order.trans hx.1, hx.2⟩).trans (right _ hx.1)

lemma loop {s : Setting p} {d o} (ho : ∀ g, o ≠ Op.shear g)
    (paint : Paints b (o.seat p) a z (fun G => o.Shows s (o.screen s d) G a z)) :
    ∃ F, o.Written s d b F a z := by
  obtain ⟨F, e, u, h⟩ := paint
  exact ⟨_, e, fun _ => ⟨u, h e (eqOn_refl ..)⟩, fun g e => (ho g e).elim⟩

end Iris.Paints

namespace Assemble

/-- Chain events retaining only velocity agreement. -/
theorem chain {pay : ControlBudget} {T : ℕ → ℝ} (P : ℕ → Motion → Prop)
    (hp : pay.Good) (ht : Monotone T) {n}
    (parts : ∀ i < n, ∃ F, pay.Event (T i) (T (i + 1)) F ∧ P i F) :
    ∃ F, pay.Event (T 0) (T n) F ∧
      ∀ i < n, ∃ H, P i H ∧ EqOn F.velocity H.velocity (Icc (T i) (T (i + 1))) := by
  induction n with
  | zero =>
    exact ⟨_, ControlBudget.Event.refl hp le_rfl, fun i hi => (i.not_lt_zero hi).elim⟩
  | succ n ih =>
    obtain ⟨F, hf, post⟩ := ih (fun i hi => parts i (Nat.lt_succ_of_lt hi))
    obtain ⟨G, hg, p⟩ := parts n (Nat.lt_succ_self _)
    refine ⟨F.trans G, hf.seq hg, fun i hi => ?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
    · exact ⟨G, p, fun _ hx => hf.velocity_right G hx.1⟩
    obtain ⟨H, ph, eq⟩ := post i lt
    exact ⟨H, ph, fun _ hx => (hg.velocity_left F (hx.2.trans (ht lt))).trans (eq hx)⟩

variable {s : Setting p} {d : Screen}

/-- Chain within a stage, then chain stages. Read through the concatenation. -/
theorem draw (hb : b.Good)
    (parts : ∀ (g : Stage) (k : ℕ) (o : Op), g.ops[k]? = some o →
      ∃ G, o.Written s d b G (g.time p k) (g.time p (k + 1))) :
    ∃ F, Drawing s d b F := by
  have hp := EventAPI.valid (p.tierBudget 45000) hb
  have stage (g : Stage) :
      ∃ F, (b.budget (p.tierBudget 45000)).Event (g.lo p) (g.hi p) F ∧ g.Read s d b F := by
    obtain ⟨F, hf, post⟩ := chain
      (fun k G => ∀ o, g.ops[k]? = some o →
        o.Written s d b G (g.time p k) (g.time p (k + 1)))
      hp (g.time_mono p).monotone (n := g.ops.length) (by
        intro k hk
        have e := List.getElem?_eq_getElem hk
        obtain ⟨G, hg⟩ := parts g k _ e
        refine ⟨G, EventAPI.widen hg.event (by unfold Op.seat; split <;> payfund []), ?_⟩
        rw [e]
        rintro _ h
        exact (Option.some.inj h) ▸ hg)
    rw [Stage.time_zero, Stage.time_end] at hf
    refine ⟨F, hf, fun k o e => ?_⟩
    obtain ⟨H, h, eq⟩ := post k (List.getElem?_eq_some_iff.mp e).choose
    exact ⟨H, h o e, eq⟩
  obtain ⟨F, hf, post⟩ := chain
    (fun i H => ∀ g : Stage, g.Valid p → g.index p = i → g.Read s d b H)
    hp (tick_lt p).monotone (n := count p) (by
      intro i hi
      obtain ⟨g, hg, rfl⟩ := Stage.index_surj hi
      obtain ⟨H, h, r⟩ := stage g
      exact ⟨H, h, fun _ hg' e => (Stage.index_inj hg hg' e.symm) ▸ r⟩)
  rw [tick_zero, tick_count] at hf
  refine ⟨F, hf, ?_⟩
  intro g hg k o ho
  obtain ⟨H, r, eq⟩ := post _ hg.index_lt
  obtain ⟨G, w, e⟩ := r g hg rfl k o ho
  have hk := (List.getElem?_eq_some_iff.mp ho).choose
  have left : g.lo p ≤ g.time p k := by
    rw [← Stage.time_zero]
    exact (g.time_mono p).monotone (Nat.zero_le _)
  have right : g.time p (k + 1) ≤ g.hi p := by
    rw [← Stage.time_end]
    exact (g.time_mono p).monotone hk
  exact ⟨G, w, (eq.mono (Icc_subset_Icc left right)).trans e⟩

section Rates
variable (p : TierBudgets)

-- One talk half-slot. The talk op only occurs in six-op stages.
def half (p : TierBudgets) := duration p / 12

theorem roomy (x : ℝ) (lo : 1 ≤ x) (hi : x ≤ 32) :
    duration p / x ∈ slotLen p := by
  have c : 1 ≤ (count p : ℝ) := by exact_mod_cast count_pos p
  unfold duration
  exact ⟨by payfund [lo, hi, c, Tuned.tiny_count (p := p)], by pay [lo, c]⟩

theorem half_ok : half p ∈ slotLen p := roomy p _ (by norm_num) (by norm_num)

theorem time_ok (g : Stage) (k) :
    g.time p (k + 1) - g.time p k ∈ slotLen p ∧
    (g.time p (k + 1) - g.time p k) / 3 ∈ slotLen p := by
  have lo : 1 ≤ (g.ops.length : ℝ) := by exact_mod_cast g.length_pos
  have hi : (g.ops.length : ℝ) ≤ 6 := by exact_mod_cast g.length_le
  rw [Stage.time_succ, add_sub_cancel_left, Stage.width, div_div]
  exact ⟨roomy p _ lo (by pay [lo, hi]), roomy p _ (by pay [lo]) (by pay [lo, hi])⟩

end Rates

theorem talk_time (g : Stage) {k} (e : g.ops[k]? = some .talk) :
    (g.time p (k + 1) - g.time p k) / 2 = half p := by
  have h : Op.talk ∈ g.ops := List.mem_of_getElem? e
  have len : g.ops.length = 6 := by cases g <;> simp [Stage.ops] at h ⊢
  rw [Stage.time_succ, add_sub_cancel_left, Stage.width, len, half]
  push_cast
  ring

open Iris

/-- Availability of a lamp, with the right power/mass bound, lets
us calibrate communications and choose the setting *before*
picking a port bend (the cell is already given). Then all the
strokes in the schedule are available. -/
lemma optical {C D}
    (H : House p b) (f : Films p C) (k : Docks p) (tip : VortexWinding.Tip.C ≤ p.tierBudget 0)
    (l : Lamps p D) (hard : 32 * D ^ 2 ≤ p.hard) : Optical p b := by
  intro plates h cell
  have range : p.tierBudget 41500 ∈ cartRange p := left_mem_Icc.mpr (by payfund [])
  have pos : 0 < h := by payfund [cell.hmin]
  obtain ⟨s, rfl, legal, radio⟩ := l.broadcast (axes := {O | Proper O}) H cell (half_ok p)
    (girth_cart range) (fun _ => k.key_cart pos range) (show Proper axisY from det_axisY) hard
  refine ⟨s, rfl, legal, ?_⟩
  intro δ bend girth move bound supp
  apply draw H.toGood
  intro g j o e
  obtain ⟨slot, third⟩ := time_ok p g j
  let a := g.time p j
  let z := g.time p (j + 1)
  have B : p.scrubB ∈ Icc 1 (p.tierBudget 225000) := ⟨by payfund [], by payfund []⟩
  have heat {a z O K} (u : K ∈ Icc 1 (p.tierBudget 225000)) (v : z - a ∈ slotLen p) (w : Proper O) :
      Paints b (cartSeat p) a z (fun G => (cart p s.h).Heat p s.h O K G a z) :=
    l.heat H cell u v (girth_cart range) (k.key_cart pos range w)
  cases o with
  | scrub =>
    have K : p.scrubK ∈ Icc 1 (p.tierBudget 225000) := ⟨by payfund [], by payfund []⟩
    have u : oneThird a z - a = (z - a) / 3 := add_sub_cancel_left ..
    have w : z - twoThirds a z = (z - a) / 3 := sub_sub_cancel ..
    have v : twoThirds a z - oneThird a z = (z - a) / 3 := by lintrop [u, w]
    apply Paints.loop (by simp)
    exact (heat B (u.symm ▸ third) det_axisZ).seq
      ((heat K (v.symm ▸ third) det_axisX).seq (heat B (w.symm ▸ third) det_axisY))
  | heat => exact Paints.loop (by simp) (heat B slot det_axisY)
  | finish =>
    apply Paints.loop (by simp)
    exact l.heat H cell B slot (girth_port girth) (k.key_port pos girth move bound supp)
  | talk =>
    have v : (z - a) / 2 = half p := talk_time g e
    apply Paints.loop (by simp)
    exact (radio a ((a + z) / 2) (by lintrop [v]) _ (det_axisTalk false)).seq
      (radio ((a + z) / 2) z (by lintrop [v]) _ (det_axisTalk true))
  | shear t => exact f.shear H k tip cell (plates _ legal) t slot

end Assemble

open Iris Analysis.AsymptoticField

/-- Purifier optical funding theorem.

There is just one further condition on the bank scale: `hard` must
exceed a fixed absolute cost (for power/mass comparison). This can
be arranged when threading a sequence of pins (`Summit`). -/
public theorem lamps_lit : ∃ c : ℝ, ∀ [Scale] {p}, Sun p →
    Ev i, c ≤ (p i).hard → ∀ b, House (p i) b → Optical (p i) b := by
  obtain ⟨C, c, supply⟩ := films
  obtain ⟨B, b⟩ := rounded
  refine ⟨32 * (B ^ 2 * (8 * C)) ^ 2, ?_⟩
  intro _ p h
  filter_upwards [supply h, docks h, cushion h VortexWinding.Tip.C] with i f k tip
  exact fun hard _ H => Assemble.optical H f k tip (lamps b c f) hard

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
