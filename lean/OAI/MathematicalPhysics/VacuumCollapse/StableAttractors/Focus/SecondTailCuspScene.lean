module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailTuneScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailRibbon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailBelowStage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal

/-!
# Cusp on the regular plot; closing the gap ([V] K)

Compare on a two-parameter plot:

* `ring` = actual slow metric minus (untrimmed) regular lane;
* suggested cusp = pulled cusp from the trimmed regular lane;
* `gap` = excess of `ring` over this cusp.

Both terms have leading tail *bounds* on the whole punctured wedge
(`j.ρ` is taken to be 1 outside the strip); vanish below. In Taylor
coefficients there's a stronger match: at solved ticks of a trench,
the gap coefficient gains the remainder order (`Score.tick_gap`).

Used in both driver estimates and evaluation. For the former, rather
than using the gap away from parameter zero, we'll use a **finite
jet in parameters** of the gap; this gives control at the better
order on plots computing a particular coefficient.
For evaluation we can afford an error costing any scale power but
at the leading cusp order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil Cyl Tail Stem Gauge Filter Topology Set
open scoped Accelerate

local notation "𝔓" => ℝ × ℝ

variable {G : Gauge} {I : Set ℝ} {c : Source.Config} {j : Job c}
  {x : ℋ Pt} {e : ℋ (𝔓)}

/-! ### Fields vanishing below -/

section
open scoped EvRW
variable {w : ℋ ℝ} {b : ℝ} {f : ℋ TenF}

/-- Global symbol estimates with tail weight imply wedge smoothness
for a field vanishing below. -/
theorem of_pure (hg : Ground j)
    (hf : Ev (EqOn f 0 (below j)))
    (h : ∀ x : ℋ Pt, Ev (x 0 ∈ I) → Point j x →
      G.Sym ⊤ f x (j.cost x) (w * j.ρ x ^ b)) :
    WSmooth G j.D I (fun _ => w) b f := by
  refine split_full hg (a := 0) (fun _ _ _ => .zero) ?_ ?_
  · exact fun _ hx => (hf.and hx).mono fun h => h.1 h.2
  · simpa only [sub_zero] using h

/-- Conversely, if a wedge-smooth field agrees below with a regular metric,
the difference enjoys global estimates with tail weight. -/
theorem Chord.Tame.peel {q : ℋ (Chord c)} (h : Tame j G I q)
    (hg : Ground j) (hi : Lid I)
    (hf : WSmooth G j.D I 1 b f)
    (he : Ev (EqOn f (q.under j).metric (below j)))
    (ht : Ev (x 0 ∈ I)) (p : Point j x) :
    G.Sym ⊤ (f - (q.under j).metric) x (j.cost x) (j.ρ x ^ b) := by
  by_cases hs : strip j x
  · have hr : Regular G j.D I 1 (q.under j).metric :=
      fun _ hx => h.sym_under hg hi _ (hx.mono And.left)
    have hc := hf.switch hg.tidy (lid_past hi) hr
      (he.mono fun he _ _ hx hp hv => (he ⟨⟨hx, hp⟩, hv⟩).symm)
    evrw [Point.rho hs, Point.cost hs]
    simpa only [Pi.one_apply, one_mul] using hc.pure.band x (ht.and (p.band hs))
  evrw [(Point.plain hs).mono And.left, (Point.plain hs).mono And.right]
  simp only [Real.one_rpow]
  exact (hf.outside x (ht.and ((p.here.mono And.left).and (Ev.not_iff.mpr hs)))).sub
    (h.sym_under hg hi x ht)

end

/-! ### Ring estimates -/

namespace Logbook

/-- Difference actual vs regular lane. -/
def ring (b : Logbook c) (j : Job c) (e : 𝔓) :=
  (b.plot e).metric - (b.low j e).metric

/-- Difference beyond cusp; specializes to `Scroll.gap`. -/
def gap (b : Logbook c) (j : Job c) (e : 𝔓) :=
  b.ring j e - (b.high j e).cusp j

end Logbook

theorem Scorecard.ring_eval {b : Logbook c} (h : Scorecard j b) :
    b.ring j = fun e => Book.eval e (fun t => b.metric t - b.basement j t) := by
  funext e
  change b.metric.eval e - (b.basement j).eval e = _
  rw [sub_eq_iff_eq_add, ← Book.eval_add (h.ok.metric.sub h.basement) h.basement]
  simp only [sub_add_cancel]

theorem Score.ring {b : ℋ (Logbook c)} (h : Score j G I b)
    (he : Shallow G e) (hx : Ev (x 0 ∈ I)) (p : Point j x) :
    G.Sym ⊤ (fun z => b.ring j z.1 z.2) (e, x)
      (Sum.elim 1 (j.cost x)) (j.ρ x ^ j.m) := by
  refine (h.eval he.unit (fun q => q.metric - (q.under j).metric)
    (by rw [h.ground.under_zero, sub_self]) ?_).congr ?_
  · intro t
    refine (h.tame t).peel h.ground h.lid (h.tame t).metric ?_ hx p
    evt []
    exact fun _ hy => (h.ground.core_agrees _ (below_core h.ground hy)).symm
  · evt [h.card] with hc
    rw [hc.ring_eval]
    exact .rfl

/-! ### The raw cusp -/

namespace Concert

private theorem input (q : Chord c) (t) :
    Pulse.input j q t = ((q.trace j t).2.1.value, (q.trace j t).1) := by
  unfold Pulse.input
  simp only [Chord.ray]
  rfl

variable [c.Ready] {q : ℋ (𝔓 → Chord c)} (h : Concert j G I q)
    (he : Shallow G e) {t : ℋ ℝ} (ht : Ev (t ∈ I))
include h he ht

theorem input_sym :
    G.Sym ⊤ (fun z => Pulse.input j (q z.1) z.2) (e, t) 1 1 := by
  have a := h.trace he ht
  simp only [input]
  exact (a.snd.fst.apply ⟨[], Nat.zero_le _⟩).prodMk a.fst

theorem input_safe (G' : Gauge) :
    G'.Safe {z | Temporal (unpack z.1) ∧ z.2.pose.Valid} (Pulse.input j (q e) t) := by
  simp only [input]
  refine (h.safe_trace he ht G').map (f := fun z => (z.2.1.value, z.1))
    (by unfold Tape.value; fun_prop) ?_
  exact fun _ ha => ⟨ha.2, ha.1⟩

theorem metric_safe (G' : Gauge) :
    G'.Safe {z | Temporal (unpack z)} (((q e).play j).G (X.cons t focus)) :=
  (h.input_safe he ht G').map (f := Prod.fst) (by fun_prop) (fun _ ha => ha.1)

end Concert

theorem Logbook.high_profile (b : Logbook c) (j : Job c) (e) :
    (b.high j e).profile = (b.low j e).profile :=
  Chord.trim_profile ..

theorem Scorecard.high_covered {b : Logbook c} (h : Scorecard j b) (e) :
    tsupport (b.high j e).profile ⊆ j.box :=
  b.high_profile j e ▸ h.covered e

namespace Score

variable [c.Ready] {b : ℋ (Logbook c)} (h : Score j G I b)
    (he : Shallow G e) (hx : Ev (x 0 ∈ I)) (p : Point j x)
include h he hx p

/-- The suggested cusp on the plot has leading-order bounds. -/
theorem cusp :
    G.Sym ⊤ (fun z => (b.high j z.1).cusp j z.2) (e, x)
      (Sum.elim 1 (j.cost x)) (j.ρ x ^ j.m) := by
  simp only [Chord.cusp, ← pullSym_apply]
  have hm : G.Sym ⊤ (fun z => jac (b.high j z.1).phi z.2) (e, x) (Sum.elim 1 (j.cost x)) 1 :=
    (h.high.jacobian he hx).cost fun
      | .inl _ => Dom.refl
      | .inr i => p.unit i
  refine Petal.carry ?_ hm
  refine p.cusp_lab (m := ⊤) (h.high.pose_safe he hx G) (h.high.metric_safe he hx G)
    (h.high.input_sym he hx).fst (h.high.slots he hx) (h.card.mono Scorecard.high_covered) ?_
  simp only [Logbook.high_profile]
  exact h.profile he.unit

theorem gap :
    G.Sym ⊤ (fun z => b.gap j z.1 z.2) (e, x)
      (Sum.elim 1 (j.cost x)) (j.ρ x ^ j.m) :=
  (h.ring he hx p).sub (h.cusp he hx p)

end Score

/-! ### Coefficients of gap -/

namespace Scorecard
variable {b : Logbook c} (h : Scorecard j b)
include h

local notation "q" => b.high j

theorem cusp_below (e) : EqOn ((q e).cusp j) 0 (Stem.below j) := fun _ hx =>
  let g := h.ground
  ((mute g (free_below g hx)).self_of_nhds _ (h.high_covered e)).2

theorem ring_below (e) : EqOn (b.ring j e) 0 (Stem.below j) := fun _ hx =>
  sub_eq_zero.mpr (h.below e (below_core h.ground hx))

theorem gap_tc_below (z) {x} (hx : x ∈ Stem.below j) :
    plotCoeff z (fun e => b.gap j e x) = 0 := by
  have hz (e) : b.gap j e x = 0 :=
    sub_eq_zero.mpr ((h.ring_below e hx).trans (h.cusp_below e hx).symm)
  simp [hz]

theorem ring_tc (z x) :
    plotCoeff z (fun e => b.ring j e x) = b.metric z x - b.basement j z x := by
  rw [h.ring_eval]
  exact Book.plotCoeff_eval_at (h.ok.metric.sub h.basement) _ _

variable [c.Ready]

theorem cusp_center (x : Pt) :
    CAt ⊤ (fun e => (q e).cusp j x) 0 := by
  have r := h.high_records h.error_zero
  exact ((r.note x).reg.thenPost (Note.reg_cusp (r.center (x 0)) (X.tail x))).congr
    ((r.hears x).mono fun _ e => e.symm)

theorem cusp_joint (x) (hx : x ∈ j.arena) :
    CAt ⊤ (fun z => (q z.1).cusp j z.2) (0, x) :=
  ((h.score _).cusp .zero (Ev.all (lt_add_one (x 0))) ⟨h.ground, Ev.all hx⟩).uc.cAt

theorem gap_joint {x} (hx : x ∈ j.arena) :
    CAt ⊤ (Function.uncurry (b.gap j)) (0, x) :=
  ((h.score _).gap .zero (Ev.all (lt_add_one (x 0))) ⟨h.ground, Ev.all hx⟩).uc.cAt

theorem gap_tc {z} (hs : ∀ i ≤ z, b.error j i = 0) (x) :
    plotCoeff z (fun e => b.gap j e x) =
      b.metric z x - b.cusp j z x - b.basement j z x := by
  have hr : CAt ⊤ (fun e => b.ring j e x) 0 := by
    rw [h.ring_eval]
    exact Book.eval_c_at (h.ok.metric.sub h.basement) _
  refine (plotCoeff_sub _ hr (h.cusp_center x)).trans ?_
  rw [h.ring_tc, h.high_cusp_tc hs, sub_right_comm]

theorem start_gap : b.gap j 0 = Scroll.baseGap j := by
  rw [Logbook.gap, Logbook.ring, h.start, h.origin, h.high_origin]; rfl

end Scorecard

variable [c.Ready]

/-- Gain at a selected tick. -/
theorem Score.tick_gap {b : ℋ (Logbook c)} (h : Score j G I b)
    {z} (hs : Ev (∀ i ≤ z, b.error j i = 0)) (hb : Trench j G I b z)
    (ht : Ev (x 0 ∈ I)) (p : Point j x) :
    G.Sym ⊤ (fun x => plotCoeff z (fun e => b.gap j e x)) x
      (j.cost x) (j.ρ x ^ order c) := by
  refine (hb.tame.peel h.ground h.lid hb.tail ?_ ht p).congr ?_
  · evt [h.card, hs] with hc hs
    exact fun _ hy => sub_eq_zero.mp ((hc.gap_tc hs _).symm.trans (hc.gap_tc_below _ hy))
  · evt [h.card, hs] with hc hs
    exact Eventually.of_forall (hc.gap_tc hs)

/-! ### Base gap, all times -/

namespace Ground
variable (h : Ground j)
include h

theorem cusp_under :
    (j.chord.under j).cusp j = j.chord.cusp j := by
  have hr : j.chord.Resounds j := fun _ => h.chord_tame
  have ha := hr.clear h
  funext x
  rw [← h.stamp_cusp, ← h.acoustic.stamp_under, h.acoustic.stamp_note (ha.tuned _) ha.valid]
  exact ((ha.tuned _).note_cusp (h.deck.play_charts.pose_valid _) j).symm

theorem base_gap (p : Point j x) :
    ordinary.Sym ⊤ (Scroll.baseGap j) x (j.cost x) (j.ρ x ^ order c) := by
  rw [Scroll.baseGap, h.cusp_under, sub_right_comm]
  refine h.chord_tame.peel h (.inl rfl) h.chord_tail (Ev.all fun hy => ?_) (Ev.all trivial) p
  rw [Pi.sub_apply, h.core_agrees _ (below_core h hy),
    ((mute h (free_below h hy)).self_of_nhds j.chord h.cover).2, sub_zero]
  rfl

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
