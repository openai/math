module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law.API
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.BeamRFTransferDeliveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.EnergySmoothGalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Angular.ModalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairNoiseAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Core
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Preserve
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Providers
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.PairRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Streak.PairEnsemble
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairPacket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Deals
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Batch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Slab.Render
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Pricing.Residual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Exit

/-!
# Rendering with a packed backend

Construction of the statistical solutions and measurements promised
in `Screening`. The analytic engine is Rf exit and resolution;
here we assemble all the ingredients that depend on the backend.
Postprocessing:

* honest-smooth extension,
* preservation of packing,
* measurement control and hence optical statistics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF

set_option autoImplicit false

noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf Set Filter
open SmoothBranching.DeckStat.Rh (Session Toss Spect Batch)
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {Y : Mfd 3} [Pack Y] {X : Indices}

/-! ## From prepared data to hits

As in Rh `Venue` (we avoid importing all the dependencies).
-/

open SmoothBranching.Stat.Freq (N)

private lemma hits {S : Session} {q : Spect I} {w}
    (h : Birth.Seedable S q w) :
    ∃ b : Batch I, ∀ᶠ ω in S.hp, ∃ x : Family b.Param,
      Hit q ω.dice (w ω) (b.clips x) := by
  obtain ⟨b,g⟩ := h.ready
  refine ⟨b, ?_⟩
  filter_upwards [g, h.bounds] with ω h a
  obtain ⟨f,m,bnd⟩ := h
  obtain ⟨x,e⟩ := m.performed
  refine ⟨x, ?_, a.1, S.s, S.lower, bnd.congr (e.mono fun e => by rw [e])⟩
  refine ⟨⟨PairBd.congr m.match_.close ?_, PairBall.congr m.match_.cost ?_⟩,
    PairBall.congr m.cross ?_, m.small.congr ?_⟩ <;>
    exact e.mono fun e => by beta_reduce; rw [e]

private lemma noise : ↑(Fintype.card NoiseSlot) ≲[poly] 1 :=
  Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _)) noise_card)
    (by simpa using! (Budget.Bound.const 3).mul (Freq.huge.same_poly.1.pow 12))

/-! ## True principal bounds -/

open Optic.Law

private lemma Layer.true_bound {A : ℝ → FOp 3 I J} {m a}
    (h : Layer Y m A a) (hm : m = -1 ∨ m = 1) : TrueTop m a where
  parity := .of_forall fun t _ => h.parity t
  amplitude t _ x ξ hξ := by
    have n : Ev (0 ≤ ‖ξ‖) := .of_forall (norm_nonneg _)
    have lo : Ev (‖ξ‖ ≤ eucl ξ) := .of_forall (norm_le_eucl _)
    have hi : Ev (eucl ξ ≤ 1 + 3 * ‖ξ‖) :=
      .of_forall (by intro; simpa using (eucl_le_brk ξ).trans (brk_le _))
    have hn : Ev (0 < ‖ξ‖) := by fgrow [Freq.huge.one_lt, hξ, n]
    refine (h.top.val_std t x ξ (hn.mono fun p => norm_pos_iff.mp p)).trans ?_
    have ep : Ev (0 < eucl ξ) := (hn.and lo).mono fun h => h.1.trans_le h.2
    have e : eucl ξ ≐ N := by fgrow [Freq.huge.one_lt, hξ, lo, hi, hn, ep]
    rcases hm with rfl | rfl <;> fgrow [e, ep, Freq.huge.pos]

section
variable [QTAPI] [DeliveryAPI] [FIO.API] {p : StageSetup Y I X}

private lemma rig (hp : Valid p) (hl : QuadraticLength p.base)
    {O : Slot I J} (ho : Layer Y (-1) O.op O.top) :
    Rig (paint Y .wide) p.sys O where
  sys := hp.sound
  quad := hl
  slot := ho.sound
  true_sys := hp.H.true_bound (.inr rfl)
  true_slot := ho.true_bound (.inl rfl)

end

/-! ## Finishing resolution -/

omit [Freq] in
public theorem screening [DeliveryAPI] [FIO.API] [Optic.Law.API] [SmoothGalAPI]
    [RegularityAPI] [QTAPI] [VertexAPI] [PassAPI] [Angular.ModalAPI]
    [MaskTheory] [WickTheory] [PairBoundsAPI] [PairingAPI] [SmoothFastAPI] :
    Screening where
  render := by
    intro _ _ S Y _ I J _ _ X p q hp hq hl O ho w hs hw
    obtain ⟨q',played,forecast,windows⟩ := exists_played hp hq
    obtain ⟨Q,hQ,works⟩ := API.query (rig hp hl ho)
    have seed := hs _ forecast
    obtain ⟨b,hb⟩ := hits seed

    let := backend Y
    let := backendSpec Y
    have good : Good p.sys := Ready.intro p hp
    have model : Model p.sys q' := SpecReady.intro p q q' hp hq played
    have ok : ProjectOK p.sys := fun hk t _ prof re =>
      (RegularityAPI.taylor hp.coat prof re hk t).vsob_weak (by norm_num)

    -- Assemble backend APIs. First our system-specific inputs:
    have : GalAPI := ⟨by
      intro I _ X s hs
      change Ready Y @s at hs
      cases hs with
      | intro _ h => exact Stability.data h.coat⟩
    have : EnergyAPI := Providers.energyAPI Y
    have : Energy.GateAPI := Providers.gateAPI Y
    have : RawAPI := Providers.rawAPI Y
    have : LocalDivision := Providers.localDivision Y
    have : CovBasisAPI := covBasisAPI Y
    have : TargetStressAPI := targetStressAPI Y

    -- Then leverage all the generic analysis:
    have : OpenEnergyAPI := Energy.makeOpen
    have : Ticket := Pricing.provides_ticket
    have : ResidualAPI := Pricing.provides_residual
    have : NaturalAPI := Streak.naturalTheory
    have : CubicPairAPI := Streak.cubicPairTheory
    have : PairPacketAPI := makePairPacket
    have : Slab.VertexRule := Slab.vertexRule
    have : Slab.ScoreAPI := Slab.scoreAPI
    have : RenderAPI := Slab.renderAPI

    -- Run.
    let := b.test
    have rendered := S.dice.eventually (RenderAPI.render good model hQ b.seed noise)
    filter_upwards [seed.bounds, hw, hb, rendered] with ω h packed hit render
    obtain ⟨smooth,real⟩ := ev_and.mp h.2
    obtain ⟨x,hx⟩ := hit
    obtain ⟨u,r,f,f',init,inh,wave,res⟩ :=
      b.seed.resolve good ok (render x hx.toPassed) real hx

    obtain ⟨v,e,sol,sv⟩ := RegularityAPI.extend_full hp.coat res.solution (by
      filter_upwards [smooth, inh, Freq.huge.one_lt] with _ su ih hn j
      exact SmoothGalAPI.all _ hp.core hp.perturbed_sys hn.le su ih j)
    have res' : Resolved p.sys v r f f' := { res with
      solution := sol.toSolution
      error := fun ht => (res.error ht).congr ((e.and ht).mono fun h => by rw [h.1 h.2]) }
    have iv : Ev (v 0 = w ω) :=
      (e.and init).mono fun h => (h.1 (left_mem_Icc.mpr zero_le_one)).trans h.2

    refine ⟨v, sol, sv, iv, ?_, ?_⟩
    · filter_upwards [sv, sol.real_all, sol.deriv, iv, packed] with _ s r d i pk
      exact hp.preserve s r d (by rw [i]; exact pk)
    · intro i U hU sub
      exact works ⟨sol,wave,res'.slow ho.slot (.inl rfl)⟩ hU (windows i U sub).some

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.RF.screening

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF
