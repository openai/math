module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUTrialLip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationPack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.HaloTransfer

/-!
# Changing station requests

Extends `TiltLip` to the actual knobs, and proves both by
transferring absolute Lipschitz estimates for the press (on
pairs of requests in its filter) to YY.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Stab
open Ultra.Budget (level)

variable [Cal.Device] [Cal.Program]

namespace Stab

class KnobLip [Bench] [Display] [Stock] : Prop where
  knobs {q q' : Hy Req} {d : Hy ℝ} (h : TiltChange q q' d) (i : Hy Hb.Knob) :
    (Display.cmd (factory q)).knobs i - (Display.cmd (factory q')).knobs i ≲[level YY] d

end Stab

namespace CPU.Trial.Live

variable [Built] [Scale] [Bench] [Display] [Stock] [KnobLip]

lemma twist_knobs {t u : Hy Trial} (ht : Live t) (hu : Live u)
    (h : Ev (t.Twist u (hh ^ (0.98 : ℝ)))) (i : Hy Hb.Knob) :
    (Display.cmd (factory t.req)).knobs i -
      (Display.cmd (factory u.req)).knobs i ≲[sub] hh ^ (0.98 : ℝ) :=
  (KnobLip.knobs (ht.change hu h) i).mono level_le_sub

end CPU.Trial.Live

end
end

/-! ## Lipschitz estimates from the press -/

noncomputable section

section
namespace Stab

open Filter Ultra Param Topology
open Ultra.Budget (level)

namespace Lip

variable {θ : Turf} {β : Type}

abbrev Pair (β : Type) := (ℕ × Req) × (ℕ × Req) × ℝ × β

def amount (x : Pair β) := x.2.2.1

def test (q r : Req) (d : ℝ) : Prop :=
  r = { q with tilt := r.tilt } ∧ ∀ i, |r.tilt i - q.tilt i| ≤ d

def side (x : Pair β) : Prop := test x.1.2 x.2.1.2 (amount x)

abbrev Obs (β : Type) := (θ : Turf) → Console θ → Console θ → β → ℝ

def changeOf (p : Press θ) (f : Obs β) (x : Pair β) : ℝ :=
  f θ (p.ticket x.1.1 x.1.2) (p.ticket x.1.1 x.2.1.2) x.2.2.2

def LipAt (p : Press θ) (f : Obs β) : Prop :=
  ∀ (n : Hy ℕ) (q r : Hy Req) (d : Hy ℝ) (y : Hy β),
    Near p.roll (n, q) → Near p.roll (n, r) → Ev (test q r d) →
      f θ (p.ticket n q) (p.ticket n r) y ≲ d

lemma near {p : Press θ} {f : Obs β} (h : LipAt p f) :
    NearBound (p.roll ×ˢ (p.roll ×ˢ (⊤ ×ˢ ⊤))) side (changeOf p f) amount := by
  intro x hx
  have hx₁ := hx.tendsto.fst
  exact h x.1.1 x.1.2 x.2.1.2 _ x.2.2.2 hx₁ (hx₁.fst.prodMk hx.tendsto.snd.fst.snd)

def changeU : Obs (V 4) := fun _ s t x => ‖s.u.uncurry x - t.u.uncurry x‖

def changeKnob : Obs Hb.Knob := fun _ s t i => s.cmd.knobs i - t.cmd.knobs i

lemma promote [Cal.Device] [Cal.Program] [Bench] [Stock] [Studio] [Scope] [Venue] [Display]
    [Master] (f : Obs β) (hf : Ev (LipAt press f)) {q r : Hy Req} {d : Hy ℝ}
    (h : TiltChange q r d) (y : Hy β) :
    f turf (view (factory q) turf) (view (factory r) turf) y ≲[level YY] d := by
  have a {w : Hy Req} (hw : IsTiny w) : InHalo YY press.roll (Studio.issue, w) :=
    ⟨by unfold press; ustd [Master.std_machine, Master.std_turf], Master.tiny hw⟩
  have hb := ((a h.left).prod ((a h.right).prod ((InHalo.top YY d).prod (.top YY y)))).bound_of_near
    (f := changeOf press f) (.of_forall (by infer_instance)) (.const side)
    (by unfold press; ustd [Master.std_machine, Master.std_turf]) (.const amount)
    (hf.mono (fun hx => near hx)) (h.update.and h.diff)
  refine .trans (.of_ev_eq ?_) hb
  filter_upwards [Master.factory] with i he
  rw [he, he]
  rfl

open scoped FastInstances

variable [DeskService] [Cusp.Engine] {p : Press θ}

lemma changeU_at (hp : p.Packed) : LipAt p changeU := by
  intro n q r d x hq hr h
  obtain ⟨a, ha, had⟩ := (hp.lip hq hr (h.mono (·.1)) (h.mono (·.2))).image
  refine .trans (.of_abs_le ?_) (Budget.bound_base.mp had)
  filter_upwards [ha] with i hi
  unfold changeU
  rw [abs_norm, norm_sub_rev]
  refine le_trans ?_ (le_abs_self _)
  exact Gauge.cube_apply hi.1 (x := x) trivial

lemma changeKnob_at (hp : p.Packed) : LipAt p changeKnob := by
  intro n q r d x hq hr h
  obtain ⟨a, ha, had⟩ := (hp.lip hq hr (h.mono (·.1)) (h.mono (·.2))).knobs
  refine .trans (.of_abs_le ?_) (Budget.bound_base.mp had)
  filter_upwards [ha] with i hi
  unfold changeKnob
  rw [abs_sub_comm]
  exact (hi.2 x).trans (le_abs_self _)

end Lip

section

open Lip

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Studio] [Scope] [Venue] [Display]

public theorem makeTiltLip [Master] [DeskService] [Cusp.Engine] [Pressing] : TiltLip where
  u h x := promote changeU (Pressing.packed.mono (fun h => changeU_at h)) h x

public theorem makeKnobLip [Master] [DeskService] [Cusp.Engine] [Pressing] : KnobLip where
  knobs h i := promote changeKnob (Pressing.packed.mono (fun h => changeKnob_at h)) h i

end

end Stab
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.makeTiltLip SmoothBranching.Stab.makeKnobLip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
