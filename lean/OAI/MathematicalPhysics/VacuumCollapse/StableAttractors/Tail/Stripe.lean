module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Rider -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal

-- internal

/-!
# Stripe-cost upgrade

For ESlow, EAux. The same proof as the [V] H3 upgrade works with more
expensive differentiation (price inflated by R; two-cap schedule
on comoving angular derivatives). For use after the nonlinear upgrade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false
public section
noncomputable section

open ER Set Wedge Aug

variable {G : Gauge} {S : ℋ Slow} {w : ℋ (ℝ → ℝ)} {k : ℕ∞}

/-- From higher-precision non-stripe estimates. -/
theorem WSmooth.split_slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℝ} {f : ℋ (X 4 → E)}
    (h : WSmooth G S.toDrum univ w n f) (hs : GoodSlow G S)
    (ha : ∀ t : ℋ ℝ, UCAt k f (S.axis t)) :
    Split G S k n w f := /-impl-/ by
  obtain ⟨_, hp⟩ := Loft.Patch.of_smooth hs h
  exact hp.split hs ha

variable {c : Source.Config} [c.Ready] {s : Station c} {p : ℋ (Play c)}

namespace Nominal
open scoped EvRW

variable (hp : Nominal G s S.toDrum p) (hs : s.Good) (hS : GoodSlow G S)
  (hc : Clear G s.v S.toDrum p)

include hp hs hS hc

local notation "hem" => (65*c.r/100 : ℕ)

/-- Background estimates, in the Split classes. -/
theorem splits :
    Split G S hem (Source.m s.v) 1 p.G ∧
    Split G S hem (order c) 1 p.tail := /-impl-/ by
  let B : Loft c := ⟨G, s, S.toDrum, p⟩
  have h : B.Good := ⟨hp, hs⟩
  have k : (Loft.hem c : ℕ∞) ≤ mid c := by exact_mod_cast Nat.le_of_succ_le Loft.hem_mid
  refine ⟨hc.smooth.split_slow hS (fun t => ?_), hc.tail.split_slow hS (fun t => ?_)⟩
  · evrw [Loft.axis_axis hS t]
    apply UCAt.of_ev
    evt [h.solved, h.ray_lab (t := t) (I := univ) (Ev.all trivial)] with g z
    exact CAt.lower ((g.reg.g (p.phi (X.cons t Cyl.focus)) z).comp _ (g.charts.phi_reg _)) k
  · evrw [Loft.axis_axis hS t]
    apply UCAt.of_ev
    evt [h.valid, h.feed, h.solved, h.axis t] with v f g z
    exact (g.tail_reg v f _ z).lower k

variable (hw : Envelope G s.v.κ univ w)
include hw

local notation "ŵ" => (fun t => w t * S.R^(10*c.r))

/-- Metric upgrade on linearized histories. Profile variation allowed
if it already has unit-cost estimates. -/
theorem stripe {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)} {f : ℋ TenF}
    (hx : History G S.toDrum p univ w u x)
    (hf : Split G S k (order c - 1) w f)
    (eqn : Ev (EqOn (u.force ∘ p.phi) f S.wedge)) :
    (∀ t : ℋ ℝ, G.Sym ⊤ x.slots t (fun _ => S.R) (ŵ t)) ∧
    Split G S hem (order c) ŵ (p.linTail u (extendRun p x)) := /-impl-/ by
  let B : Loft c := ⟨G, s, S.toDrum, p⟩
  let P : B.Room := ⟨univ, S.radi, S.R, S.stripe⟩
  have scene : Loft.Scene P := ⟨⟨hp, hs⟩, hS, Ev.all Past.univ⟩
  obtain ⟨a, ha⟩ := hf
  have h := scene.kick hw hx ⟨_, _, eqn, Loft.Patch.of_split ha⟩
  have patch := h.tail_patch hc h.repair
  have slot (t : ℋ ℝ) := h.var_slot t (Ev.all trivial)
  refine ⟨slot, patch.split hS fun t => ?_⟩
  -- Recover through-axis regularity using lower price tier.
  have g : Ev (∀ z, CAt hem (B.ext x.g) z) :=
    Ev.forall_iff.mpr fun _ => h.extend_hem hw (fun z hz => (h.line.g z hz).uc.continuous)
      (fun _ => h.lab_low hc) _ (Ev.all trivial)
  have ss : Ev (∀ s, CAt hem x.slots s) :=
    Ev.forall_iff.mpr fun _ => (slot _).uc _ le_top
  evrw [Loft.axis_axis h.slow t]
  apply UCAt.of_ev
  evt [h.valid, h.feed, h.solved, h.axis t, (h.cue t (Ev.all trivial)).valid, g, ss]
    with v f b d hu g ss
  exact b.linTail_reg v f hu Loft.hem_mid (I := univ) (x := extendRun B.p x)
    ⟨fun t _ => ss t, fun z _ => g z⟩ _ ⟨d, trivial⟩

-- Common input interface (Clear is redundant here).

set_option linter.unusedSectionVars false in -- internal
/-- Auxiliary (constraint) upgrade. -/
theorem aux_stripe {h f : ℋ VecF}
    (hx : ∀ x : ℋ (X 4), Ev (x ∈ p.domain) →
      G.Sym (40*c.r/100 : ℕ) h x 1 (w (x 0)))
    (hf : Split G S k (0.8*c.r - 1) w f)
    (eqn : Ev (EqOn (p.law.cF p.g h ∘ p.phi) f S.wedge)) :
    Split G S hem (0.8*c.r) ŵ (extend p.domain h ∘ p.phi) := /-impl-/ by
  let B : Loft c := ⟨G, s, S.toDrum, p⟩
  let P : B.Room := ⟨univ, S.radi, S.R, S.stripe⟩
  have base : B.Good := ⟨hp, hs⟩
  have scene : Loft.Scene P := ⟨base, hS, Ev.all Past.univ⟩
  obtain ⟨a, ha⟩ := hf
  have hn : 1 ≤ Loft.auxOrder c := by
    unfold Loft.auxOrder
    linarith only [Loft.r_big (c := c)]
  have receipt : Loft.Prepaid P w (Loft.auxOrder c) (B.labAux h) :=
    ⟨_, _, eqn, Loft.Patch.of_split ha⟩
  have prices := scene.priced hw
  have warm := base.aux base.fresh prices hx (receipt.input scene hn)
  have hb : Loft.Brace P w h := ⟨scene, hw, warm, base.prep_aux prices warm hx, receipt⟩
  refine hb.patch.split hS fun _ => ?_
  -- Recover through-axis regularity using lower price tier.
  have d := hb.extend_hem hw (fun z hz =>
    (hx z (hz.mono fun hy => ((Play.Charts.lab _).mp hy).1)).uc.continuous)
    (fun _ hy => by simpa using hb.tier hb.patch hy (.low Loft.hem_bound))
  exact UCAt.comp (UCAt.of_ev (d _ (Ev.all trivial))) (hb.chart.phi.uc.lower le_top)

end Nominal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail
