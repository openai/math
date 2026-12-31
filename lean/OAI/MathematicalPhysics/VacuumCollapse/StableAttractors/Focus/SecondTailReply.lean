module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailCuspScene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.UnitThrough

/-!
# Reply: provision of one more tick

Suppose the alignment equation holds through all ticks strictly
below a new tick of a scorecard. Then the trimmed regular plot
realizes the trench readings through all those lower ticks. Use
as provisional new metric the coefficient of that plot (`hall`)
plus the coefficient of its cusp (`peak`). For this new data the
same plot now works through the new tick too: the metric test only
reads near the axis **below the strip** where the cusp is invisible.
Thus we have prescribed both the alignment equation and the cusp
self-consistently. See `record_reply`, `read_reply`.

The other work here is to check the bounds (`Score` section) and
the temporal and parity properties. For the latter use `glance`,
a local recording of everything changing in the provisional chord.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Tail Stem ER Cyl Set Filter Topology Veil
open scoped Accelerate

variable {c : Source.Config} {j : Job c}

namespace Logbook

variable (b : Logbook c) (j : Job c) (z : Tick)

def hall : TenF := fun x => plotCoeff z fun e => (b.high j e).metric x

def peak : TenF := fun x => plotCoeff z fun e => (b.high j e).cusp j x

/-- Provisional chord for a new tick (where profile is zero). -/
def reply : Chord c :=
  (b.hall j z + b.peak j z,
   fun t => plotCoeff z (fun e => (b.high j e).slots t),
   0)

end Logbook

/-! ### Rhythm -/

namespace Scorecard
variable [c.Ready] {b : Logbook c} (h : Scorecard j b)

def glance (b : Logbook c) (j : Job c) (x : Pt) (e : ℝ × ℝ) :=
  let q := b.high j e
  (q.metric x + q.cusp j x, q.slots (x 0))

include h

theorem glance_center (x) : CAt ⊤ (glance b j x) 0 :=
  ((h.high_metric x).left.add (h.cusp_center x)).prodMk (h.high_slots _).left

theorem glance_tc (z x) : plotCoeff z (glance b j x) =
    ((b.reply j z).metric x, (b.reply j z).slots (x 0)) := by
  have hg := (h.high_metric x).left
  have hc := h.cusp_center x
  refine (plotCoeff_prodMk z (hg.add hc) (h.high_slots _).left).trans ?_
  rw [plotCoeff_add z hg hc]
  rfl

theorem glance_rule (x) :
    ∀ᶠ e in 𝓝 0, glance b j x e =
      let q := b.high j e
      (q.metric x + (q.note j x).cusp (X.tail x), (q.pitch (x 0)).slots) := by
  filter_upwards [(h.high_records h.error_zero).hears x] with e he
  dsimp only
  rw [he]; rfl

theorem glance_period {pin} (hp : Tempo j pin b) (x : Pt) :
    ∀ᶠ e in 𝓝 0, pin = false ∨ e.2 = 0 →
      glance b j (x + X.cons j.root.L 0) e = glance b j x e := by
  filter_upwards [h.resolves (x 0 + 1), h.glance_rule x,
    h.glance_rule (x + X.cons j.root.L 0)] with e ho hi hj he
  have hr := hp.high_period h he ho
  have hx : x 0 ∈ Iio (x 0 + 1) := lt_add_one (x 0)
  rw [hi, hj]
  unfold Chord.note Chord.sound
  simp only [hr.metric hx, Pi.add_apply,
    X.cons_zero, X.tail_add, X.tail_cons, add_zero, hr.pitch hx, Source.message_period]

theorem glance_past (hp : Tempo j true b) {x : Pt} (hx : x 0 ≤ 0) :
    ∀ᶠ e in 𝓝 0, glance b j x e = glance b j x (e.1, 0) := by
  have hpast := past_close hx (h.score 1).high <|
    (along_primal.eventually (h.resolves 0)).mono fun _ hu => hp.high_past h hu
  filter_upwards [hpast, h.glance_rule x, along_primal.eventually (h.glance_rule x)]
    with e ⟨hg, hi⟩ ge ga
  rw [ge, ga]
  unfold Chord.note
  dsimp only
  rw [hg, hi, hp.high_profile_past h e]

variable {z : Tick}

theorem reply_beat {pin} (hp : Tempo j pin b) :
    Chord.Beat j (pin && z.δ) (b.reply j z) := by
  cases hd : pin && z.δ
  · have per (x : Pt) :
        plotCoeff z (glance b j (x + X.cons j.root.L 0)) = plotCoeff z (glance b j x) :=
      echo_tc (h.glance_center _) (h.glance_center _) hd (h.glance_period hp x)
    simp_rw [h.glance_tc, Pi.add_apply, X.cons_zero] at per
    exact ⟨fun x => congrArg Prod.fst (per x), fun t =>
      congrArg Prod.snd (per (fun _ => t))⟩
  · obtain ⟨rfl, hz⟩ : pin = true ∧ z.δ = true := by simpa using hd
    have past (x : Pt) (hx : x 0 ≤ 0) : plotCoeff z (glance b j x) = 0 :=
      past_tc (h.glance_center _) hz (h.glance_past hp hx)
    simp_rw [h.glance_tc] at past
    exact ⟨fun x hx => congrArg Prod.fst (past x hx), fun t ht =>
      congrArg Prod.snd (past (fun _ => t) ht), rfl⟩

theorem reply_odd (hz : Odd z.n) : b.reply j z = 0 := by
  have he (x) : plotCoeff z (glance b j x) = 0 := by
    have hv : (fun e : ℝ × ℝ => glance b j x (-e.1, e.2)) = glance b j x :=
      funext fun e => by simp [glance, h.high_flip]
    have hr := plotCoeff_flip z (h.glance_center x)
    rw [hv, hz.neg_one_pow, neg_one_smul] at hr
    exact neg_eq_self.mp hr.symm
  simp_rw [h.glance_tc] at he
  exact Prod.ext (funext fun x => congrArg Prod.fst (he x))
    (Prod.ext (funext fun t => congrArg Prod.snd (he (fun _ => t))) rfl)

/-! ### The notes -/

omit [c.Ready] in
theorem peak_below {x} (hx : x ∈ Stem.below j) : b.peak j z x = 0 := by
  simp [Logbook.peak, show ∀ e, (b.high j e).cusp j x = 0 from fun e => h.cusp_below e hx]

omit [c.Ready] in
theorem peak_axis (t) :
    (b.peak j z) =ᶠ[𝓝[j.D.core ∩ j.D.punct] (X.cons t focus)] 0 := by
  have hs := h.ground.deck.sound
  rw [← hs.center, ← Wedge.Drum.axis]
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((PBH.cove_near hs t hs.tail_pos).and (PBH.near_core hs t))]
    with y hy hc using h.peak_below ⟨⟨hc.1, hy.2⟩, hc.2.mp hy.1⟩

theorem record_reply {d : Logbook c} (hz : 0 < z) (hp : b.profile z = 0)
    (hs : ∀ i < z, b.error j i = 0)
    (he : ∀ i < z, d.chord i = b.chord i) (hd : d.chord z = b.reply j z) :
    Records j z d.chord (b.high j) := by
  refine h.record_high ((he _ hz).trans h.chord) fun i hi => ?_
  rcases hi.eq_or_lt with rfl|hi
  · rw [hd]
    refine ⟨fun t => ?_, fun _ => rfl, hp.symm⟩
    filter_upwards [h.peak_axis (z := i) t] with y hy
    exact (congrArg (b.hall j i y + ·) hy).trans (add_zero _)
  rw [he _ hi]
  exact h.hit (fun l hl => hs l (hl.trans_lt hi))

theorem read_reply {d : Logbook c} (hr : d.Readable j z)
    (he : Records j z d.chord (b.high j)) :
    d.error j z = 0 ∧ d.cusp j z = b.peak j z := by
  refine ⟨funext fun t => ((hr.error t).unique (he.error t)).trans ?_,
    funext fun x => (hr.cusp x).unique (he.cusp x)⟩
  exact (plotCoeff_congr z (h.high_error t)).trans (by simp)
end Scorecard

variable [c.Ready]

namespace Score
variable {G : Gauge} {I : Set ℝ} {b : ℋ (Logbook c)}
    (h : Score j G I b) (z : Tick)
include h

theorem hall {n : ℝ} : WSmooth G j.D I 1 n (b.hall j z) := by
  refine .of_regular fun x hx => ?_
  refine plot_est (f := fun z => (b.high j z.1).metric z.2) ?_ z
  rw [Sum.elim_one_one]
  exact h.high.metric .zero (hx.mono And.left)

theorem peak : WSmooth G j.D I 1 j.m (b.peak j z) := by
  refine of_pure (w := 1) h.ground (h.card.mono fun hc _ hx => hc.peak_below hx) fun _ hx p => ?_
  simp only [one_mul]
  exact plot_est (h.cusp .zero hx p) z

theorem reply : Chord.Tame j G I (b.reply j z) where
  support := Ev.all (by intro; change tsupport (0 : Source.Profile) ⊆ _; simp)
  profile _ := Gauge.Sym.zero
  slots _ ht := by
    refine plot_est (f := fun z => (b.high j z.1).slots z.2) ?_ z
    rw [Sum.elim_one_one]
    exact h.high.slots .zero ht
  metric := (h.hall z).add (h.peak z)
end Score

/-- Bounds, rhythm, carve duty. -/
theorem Score.suitable {K : Scale} {b : ℋ (Logbook c)} (h : Score j K.g univ b)
    {pin : Bool} (hp : Ev (Tempo j pin b)) (z : Tick) :
    Chord.Suitable j K pin z (b.reply j z) where
  toApt := Chord.apt h.ground ⟨h.reply z, h.card.mono fun hc _ => (hc.score _).reply z⟩
  odd := h.card.mono fun hc => hc.reply_odd
  beat := by evt [hp, h.card] with hp hc; exact hc.reply_beat hp
  carve _ := Ev.all fun _ => rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
