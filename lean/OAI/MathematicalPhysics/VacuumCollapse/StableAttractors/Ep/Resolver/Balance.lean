module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Surface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Whole -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Noon

-- internal

/-!
# Law response of clipped plots

The chart here is the high-cost Eulerian bench. Harmless gap errors
can be removed by the sensor estimate and a frozen-law difference.
Outside, the balance passes through by locality. Inside, compare to
the **regular** field, not to outer (which would require high derivatives
at tiny depths); Taylor-linearize the pulses `spark` and use their
operator balance to cancel `flare`.

More precisely: work on the splice `clip`, allowing an extra plot-
independent harmless gap (`g`); subtract `flare` from its acceleration.
On deep, this leaves the **rebased** regular acceleration (`core`).
Off deep, instead rebased outer bill (`skin`). Statements at bottom,
accurate through `err x (-800)`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

noncomputable section

open scoped Dominance Price
open ER Wedge Packet Filter Topology Function
open scoped Accelerate -- internal

variable [Epoch]

-- As elsewhere in the weave, keep standing context for helper lemmas;
-- not every lemma needs Ladder, Buffer, Basis.

set_option linter.unusedSectionVars false
variable [Ladder] [Buffer] [Basis]
variable {m : Mode} {s : ℋ Strokes} {Q : ℋ Bobbin} {γ : ℋ ℝ}
variable {x : ℋ Event}

-- begin internal

open Resolver.Frost Gauge

@[price_unfold] abbrev target (x : ℋ Event) : ℋ ℝ := err x (-800)

lemma target_floor (x : ℋ Event) : ∃ b : ℝ, K.g.Dom (pay b) (target x) := by
  obtain ⟨b, hb⟩ := negligible_unit x
  exact ⟨b + -800*theta, by dominance only [hb]⟩

lemma high_cost (x : ℋ Event) : K.g.Dom (1 : ℋ ℝ) (wheelCost x) :=
  Mode.low.cap_big.trans (Mode.low.cap_wheel _)

lemma fee (x : ℋ Event) {n : ℕ} (hn : (n : ℝ) ≤ Epoch.big 1000 + 2) :
    K.g.Dom ((wheelCost x ^ 2)^n) (pay 1) := by
  have h : K.Bd (4*p) (wheelCost x ^ 2) := by
    dominance only [wheel_lo x]
  have k : K.Bd 1 ((wheelCost x ^ 2)^n) :=
    (h.pow n).mono (le_trans
      (mul_le_mul_of_nonneg_left hn (by price only))
      (by price only))
  dominance only [k]

lemma zoom_bench (m : Mode) :
    Zoom (day m (Winding.cost γ) x) (bench γ x) :=
  Zoom.cost le_top (cost_price _ _) (fun _ => m.cap_wheel x)

-- end internal

namespace Fabric

variable (h : Fabric m γ s Q)
include h
variable {g : ℋ TenF}

-- begin internal

/-! ## Removing gap errors

Locality first:
* on the patch the estimate reduces to that on the host, via
  exact agreement there; use the patch perturbation estimate `macroF_add`;
* off it one is computing just the frozen law. -/

lemma clip_patch (hx : Ev (chart x ∈ readPatch)) :
    Like (s.clip Q) s.host (chart x) :=
  h.off_patch (port_bay hx) (h.zone_patch hx)

lemma gap_patch (hx : Ev (chart x ∈ readPatch)) (hg : Harmless g x) (b : ℝ) :
    Seen (bench γ x) (s.answer Q g - forcing s (s.clip Q)) (pay b) := by
  refine (((h.bond _).macroF_add (port_bay hx) hg b).zoom (zoom_bench m)).congr target_bench ?_
  exact (force_local ((h.clip_patch hx).add (.refl (f := fun _ => g)))
      (fun _ hz => (h.clip_patch hz).add .refl) s).sub
    (force_local (h.clip_patch hx) (fun _ => h.clip_patch) s)

lemma safe_clip (hx : On x) : Checked (bench γ x) (chart x) s.coldPlot (s.clip Q) :=
  ⟨settings ((h.rig.ice_day hx.wet.full).zoom (zoom_bench m)),
    (h.observed (.inl hx.wet)).1, (h.observed (.inl hx.wet)).2⟩

lemma gap_off (hx : On x) (ho : Ev (chart x ∉ readPatch))
    (hg : Harmless g x) (b : ℝ) :
    Seen (bench γ x) (s.answer Q g - forcing s (s.clip Q)) (pay b) := by
  have r : Seen (bench γ x) ((s.clip Q + fun _ => g) - s.clip Q) (pay (min b 0 - 2)) := by
    simp only [add_sub_cancel_left]
    exact Seen.of_slice ((evap_sym hg.here _).cost (fun _ => high_cost x))
  obtain ⟨n, f, hn⟩ := Basis.degreeF
  have z := ((h.safe_clip hx).step (lens_flat (high_cost x)) r (by dominance only)).diff
    (lens_flat (high_cost x)) f
  refine (z.mono ?_).congr target_bench ((force_off _ _ ho).sub (force_off _ _ ho))
  dominance only [fee x (n := n+1) (by price only [hn])]

lemma remove (hx : On x) (hg : Harmless g x) {f : ℋ Film}
    (k : Seen (bench γ x) (forcing s (s.clip Q) - s.flare - f) (target x)) :
    Seen (bench γ x) (s.answer Q g - s.flare - f) (target x) := by
  obtain ⟨b, hb⟩ := target_floor x
  have z := Classical.byCases
    (fun hp => h.gap_patch hp hg b)
    (fun hp => h.gap_off hx (Ev.not_iff.mpr hp) hg b)
  refine ((z.mono hb).add k).of_eq ?_
  evt []
  abel

/-! ## Deep interior

As in `bowl_quad`, the quadratic remainder pays because two tail
factors spare a lot of depth decay (`Deep.tail` here). The linear
term pays via `spark_balance`, plus a linearization on a splice
error (already accurate enough). -/

lemma reg_deep (hd : Deep x) :
    Checked (bench γ x) (chart x) s.coldPlot s.regular :=
  (h.rig.day_reg hd.zoned).zoom (zoom_bench m)

lemma deep_tail (hd : Deep x) (hx : Wet x) :
    Seen (bench γ x) (s.clip Q - s.regular) (tail x) :=
  (h.whole (.inl hx)).tail_at (.inl hx) hd.not_far

lemma deep_quad (hd : Deep x) (hx : Wet x) :
    Seen (bench γ x)
      (law s.coldPlot (s.clip Q) - law s.coldPlot s.regular -
        s.lin (s.clip Q - s.regular)) (target x) := by
  obtain ⟨n, f, hn⟩ := Basis.degreeF
  refine ((h.reg_deep hd).quad (lens_flat (high_cost x))
    (h.deep_tail hd hx) hd.tail_small f).mono ?_
  have u := fee x (n := n+2) (by price only [hn])
  have z : K.g.Dom (tail x ^ 2) (wheel x ^ (nTail - 100)) := by
    have : nTail - 100 ≤ 2*slope := by price only [nTail_eq]
    dominance only [wheel_pos x, wheel_hi x, this]
  refine Dom.trans ?_ (((z.trans hd.tail).mul u).trans ?_)
  · dominance only
  · dominance only

lemma linear_err (hd : Deep x) (hx : Wet x) :
    Seen (bench γ x)
      (s.lin (s.clip Q - (s.regular + s.spark))) (target x) := by
  obtain ⟨n, d, hn⟩ := Basis.degreeD
  refine ((h.reg_deep hd).lin_seen (lens_flat (high_cost x)) (h.clip_in hx hd) d).mono ?_
  dominance only [fee x (n := n+1) (by price only [hn])]

lemma linear (hd : Deep x) (hx : Wet x) :
    Seen (bench γ x)
      (s.lin (s.clip Q - s.regular) - s.flare) (target x) := by
  have j : Joint s.spark (chart x) := by
    simpa only [sub_zero] using
      ((h.spark_shape hd).tail_at (.inl hx) hd.not_far).joint
  have e : Like (s.clip Q - s.regular) (s.clip Q - (s.regular + s.spark) + s.spark)
      (chart x) := Like.of_eq (by evt []; abel)
  refine Seen.congr ?_ target_bench
    (((e.lin s).trans (lin_add (h.clip_in hx hd).joint j s)).sub .refl)
  simpa only [add_sub_assoc] using
    (h.linear_err hd hx).add ((h.spark_balance hd).mono (by dominance only))

lemma deep_error (hd : Deep x) (hx : Wet x) :
    Seen (bench γ x)
      (forcing s (s.clip Q) - s.flare - law s.coldPlot s.regular) (target x) := by
  refine Seen.congr ?_ target_bench (((force_off _ _ hd.zoned.dry).sub .refl).sub .refl)
  refine ((h.deep_quad hd hx).add (h.linear hd hx)).of_eq ?_
  evt []
  abel

-- end internal

/-- Deep law response, with gap allowed. -/
public lemma inner_response (hx : On x) (hd : Deep x) (hg : Harmless g x) :
    Seen (bench γ x) (s.answer Q g - s.flare - restore s.core) (err x (-800)) := /-impl-/ by
  obtain ⟨b, hb⟩ := target_floor x
  apply h.remove hx hg
  have r : Seen (bench γ x) (law s.coldPlot s.regular - restore s.core) (target x) :=
    (h.core_balance hd b).mono hb
  simpa only [sub_add_sub_cancel] using (h.deep_error hd hx.wet).add r

/-- Outer law response off deep, with gap allowed. -/
public lemma outer_response (hx : On x) (hd : ¬ Deep x) (hg : Harmless g x) :
    Seen (bench γ x) (s.answer Q g - s.flare - restore (s.skin Q)) (err x (-800)) := /-impl-/ by
  obtain ⟨b, hb⟩ := target_floor x
  apply h.remove hx hg
  refine Seen.congr ?_ target_bench
    (((force_local (h.clip_out hd)
      (fun _ hz => h.clip_out (port_bay hz).2.not_deep) s).sub (h.no_flare hd)).sub .refl)
  simp only [sub_zero]
  exact (h.outer_balance hx ((fresh_or_deep x).resolve_right hd) b).mono hb

end Fabric

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
