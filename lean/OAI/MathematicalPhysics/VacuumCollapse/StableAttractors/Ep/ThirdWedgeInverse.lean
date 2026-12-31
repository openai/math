module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeInversion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeInstallation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeTie -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeLine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Retard -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Stripe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRuns

-- internal

/-!
# Proving inversion

See `Inversion`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

-- begin internal

namespace SkeinRoom
open scoped Epoch EvRW Price
open Wedge Cyl ER Aug Gauge Set Topology Filter Function
open scoped Accelerate

attribute [local instance] Setup.ready Setup.ladder

epoch_bundle Inputs where
  setup := Setup.usually
  stable := station_stable

attribute [local instance] Inputs.setup

variable [Epoch] [Inputs] {S : Spool}

theorem steady : Ev deck.Stable := by
  evt [Inputs.stable, Setup.anchored] with h ha
  exact ha.deck_ok.stable_iff.mpr h

/-- Prepare force by `relay`, solve at low regularity globally,
upgrade and normalize through the wedge. -/
theorem deliver {w : ℋ (ℝ → ℝ)} {f : ℋ TenF}
    (hs : S.Ok) (hw : K.g.StepEnv w) (hf : S.Force w f) :
    ∃ v : ℋ (ℝ → ℝ), ∃ g : ℋ TenF, ∃ z : ℋ Orb,
      Relay S w v (root + 15000) f g ∧ Target S (charge w) g z ∧
      Ev (Cyl.Periodic f Δ → Echo z) := by
  obtain ⟨v, g, r⟩ := relay hs hw hf (by
    change ((root + 15000 : ℕ) : ℝ) + 1 ≤ root + α * srcDepth / 1000 - 1
    have : Ladder := Setup.ladder
    price) le_rfl
  obtain ⟨y, h₀, hp⟩ := Retard.Metric.retarded (Setup.anchored.mono (·.station_ok)) Inputs.stable
    (Setup.anchored.mono (·.period)) (drum 100) r.weight r.reg
  have h := h₀.restrict
  obtain ⟨hslots, htail⟩ := Setup.nominal.stripe (S := S.slow) Setup.flat
    (hs.good Setup.rims) Setup.clear (step_envelope r.weight) h (hf.mono r.enlarge) r.agree
  have lin : Ev (deck.Lin univ (.ofForce g) (Tail.extendRun deck y)) := by
    evt [h.lin, Setup.anchored] with hu ha
    exact ha.deck_ok.extend_lin .univ hu
  refine ⟨v, g, Tail.extendRun deck y, r,
    ⟨hs, step_charge hw, lin, fun t ↦ (hslots t).mono (r.shrink t),
      htail.mono r.shrink⟩, ?_⟩
  evt [r.period, hp, Setup.anchored] with hg hp ha
  intro hper
  obtain ⟨hy, hs⟩ := hp (hg hper)
  refine ⟨hs, ?_⟩
  have hΔ : deck.L = Δ := ha.period
  rw [← hΔ] at hy ⊢
  exact ha.deck_ok.extend_periodic hy

theorem decode_periodic [Cur] (ha : Anchored) {z : Orb} (h : Echo z) :
    (decode z).Periodic := by
  have hΔ : deck.L = Δ := ha.period
  have hz : z.shift Δ = z :=
    Prod.ext (funext h.g) (funext h.slots)
  refine ⟨fun t ↦ congrArg Prod.fst (h.slots t), ?_⟩
  intro x
  have eqn := ha.host.linSnap_shift 1 0 z (x 0)
  rw [Int.cast_one, one_mul, hΔ, hz] at eqn
  have eq : deck.linTail 0 z (X.cons (x 0 + Δ) (X.tail x)) =
      deck.linTail 0 z (X.cons (x 0) (X.tail x)) :=
    congrArg (fun a ↦ (a.pair (X.tail x)).1) eqn.symm
  rw [← X.cons_tail x, ← X.cons_add, add_zero]
  exact eq

/-- Transfer across agreeing drafts on the wedge. -/
theorem adopt {w v : ℋ (ℝ → ℝ)} {x y : ℋ Draft} (hs : S.Ok)
    (hx : S.Small w x) (hy : S.Small v y)
    (he : Ev (x.frame = y.frame ∧ EqOn x.rem y.rem deck.D ∧ x.msg = y.msg)) :
    S.Small w y := by
  have e : Ev (x.frame = y.frame) := he.mono fun h ↦ h.1
  have m : Ev (x.msg = y.msg) := he.mono fun h ↦ h.2.2
  refine Spool.Small.mk (by evrw [← e]; exact hx.frame) ?_ (by evrw [← m]; exact hx.msg)
  obtain ⟨_, h⟩ := hy.rem
  exact hx.rem.congr (hs.good Setup.rims) (he.mono fun h ↦ h.2.1)
    (fun z ↦ (h z).uc) (fun z ↦ (h z).smooth)

theorem inversion : Inversion where
  right hs hw hf := by
    obtain ⟨_, _, z, r, hz, hp⟩ := deliver hs hw hf
    obtain ⟨hf', he⟩ := Ev.and_iff.mp (hz.realized extra.2 extra.1)
    refine ⟨decode z, hz.small, Ev.all rfl, hf', ?_, ?_⟩
    · evt [he, r.agree] with h he
      exact h.trans he
    · evt [hp, Setup.anchored] with hp ha
      exact fun h ↦ decode_periodic ha (hp h)
  periodic_dacc hs hx hp := (periodic extra.2 hs hx hp).mono (·.2)
  left {S x c C} hs hp hm hx hc hf := by
    obtain ⟨v, g, z, r, hz, he⟩ := deliver hs (StepEnv.const hc) hf
    obtain ⟨ox, ht, ha, _, coarse⟩ := response extra.2 extra.1 hs hx hp
      (by evt [hm]; rw [hm]; exact .zero) (r.agree.mono fun h ↦ h.symm)
    have oz : Ev (deck.LinOrbit (.ofForce g) z) :=
      orbit hs hz.small (Ev.all Source.Valid.zero) (ha.mp he)
        (hz.lin.mono fun h ↦ ⟨h, fun _ _ ↦ rfl⟩)
    -- The same admissible force
    have hu : Ev (deck.Admits (Aug.work cfg) (.ofForce g)) := by
      evt [r.bounded] with hb
      obtain ⟨d, hd⟩ := hb ⟨c, fun _ ↦ le_rfl⟩
      exact ⟨⟨.zero, d, hd.lower (by change root + 10 + 500 ≤ root + 15000; omega)⟩, .inl rfl⟩
    -- Transfer the sharp bound from the delivered solution
    apply adopt hs hz.small coarse
    evt [ht, hm, ox, oz, hu, steady, Setup.anchored] with t hm ox oz hu st anc
    rw [hm] at ox
    have hh := st.unique anc.host hu oz ox
    obtain ⟨hs', he⟩ := (anc.tail_iff oz.lin.reg t.reg).mp hh
    have mx := t.tail
    rw [hm] at mx
    refine ⟨?_, he.trans mx.symm, hm.symm⟩
    rw [t.frame, ← hs']
    rfl
  bridge {S x c y} hs hp hx hf hv hy := by
    have ho : Ev (deck.LinOrbit (.ofProfile x.msg) (vary x)) :=
      (response extra.2 extra.1 hs hx hp hv (f := 0) hf).1
    evt [hv, hy, ho, steady, Setup.anchored] with hv hy hx st ha
    have hy' : deck.LinOrbit (.ofProfile x.msg) y :=
      ⟨ha.deck_ok.restrict_lin hy.lin, hy.data.mono (ha.deck_ok.slice_subset _), hy.slots, hy.g⟩
    have hh := st.unique ha.host ⟨⟨hv, 0, CBd.zero⟩, .inl rfl⟩ hx hy'
    rintro _ ⟨p, hp, rfl⟩
    exact hh.g ⟨p, ⟨hp, trivial⟩, rfl⟩

end SkeinRoom

-- end internal

public theorem slowInversion : Usually Inversion := /-impl-/ by
  exact SkeinRoom.Inputs.usually.mono fun _ ↦ SkeinRoom.inversion

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
