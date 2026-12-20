module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LinkCone
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Profile of a row with bounded first moments

Even without UI we can relax the generic degrees: this uses just
boundedness (by call at zero) and countable incompleteness. We get
a usc raw degree "raw", supermodular, and the escapes

* p = raw(⊥)
* q = raw(full) - d, d = limiting total degree.

These are also outer tails of limiting calls and puts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit
open OAI.NumberTheory.HeckeWeil.AR Sheet Filter Topology

variable [UPTheory] {ι : Type*} [Small.{1} ι]
  {U : Ultrafilter ι} {W : ι → Coh} {X : Coh}

/-- A bounded-moments family of bundles on a generic link.
Passing to an ultralimit in ℝ we can specify the limiting degree. -/
structure Row (L : Limit U W X) where
  g : L.g.UPLink
  src : ∀ i, (W i).C.Ob
  bundle : ∀ᶠ i in U, (W i).Bundle (src i)
  eta : ∀ᶠ i in U, (W i).η.ob (src i) = g.src i
  d : ℝ
  degree : Tendsto (fun i => (W i).d (src i)) U (𝓝 d)
  bdd : ∃ c, ∀ᶠ i in U, ((W i).slope (src i)).call 0 ≤ c

variable {L : Limit U W X}

namespace Row

variable (a : Row L)

abbrev source (i : ι) := ((W i).η.ob (a.src i)).full
abbrev grading (i : ι) := (W i).D (a.src i)
abbrev slope (i : ι) := (W i).slope (a.src i)

abbrev top := a.g.tgt.full
abbrev r := a.g.tgt.rk

def raw := Deg.relax U a.g.Cut a.grading
def p := a.raw.deg ⊥
def q := a.raw.deg a.top - a.d

abbrev Recover := Deg.Recover U a.g.Cut a.grading a.raw

theorem valCone : ValCone U a.source a.top a.g.Cut :=
  a.g.valCone.congr_host (a.eta.mono fun _ hi => congrArg _ hi.symm)

theorem rank : Tendsto (fun i => (W i).r (a.src i)) U (𝓝 a.r) :=
  a.valCone.tendsto_len_one a.valCone.top

def C := a.raw.H
def P (t : ℝ) := a.C t - (a.d - t * a.r)

theorem score_bot (t : ℝ) : a.raw.score t ⊥ = a.p := by
  rw [Deg.score, LenZero.len_bot, mul_zero, sub_zero]
  rfl

theorem sub_score_top (t : ℝ) : a.raw.H t - a.raw.score t a.top = a.P t - a.q := by
  change a.C t - (a.raw.deg a.top - t * a.r) = _
  unfold P q
  ring

theorem laws : ∀ᶠ i in U, (a.grading i).Law :=
  a.bundle.mono fun _ hi => hi.law

variable [∀ i, (W i).Core]

theorem mass : Tendsto (fun i => (a.slope i).mass) U (𝓝 a.r) :=
  a.rank.congr' (a.bundle.mono fun _ hi => hi.slope_mass.symm)

theorem relaxBdd : Deg.RelaxBdd U a.grading := by
  obtain ⟨c,hc⟩ := a.bdd
  refine ⟨c, ?_⟩
  filter_upwards [hc,a.bundle] with i le bi x hx
  rw [bi.slope_call] at le
  simpa only [Deg.score_zero] using (bi.fullOn.score_le_H 0 hx).trans le

variable [FreeUl U]

theorem relax : Deg.Relax U a.g.Cut a.grading a.raw :=
  a.relaxBdd.relax a.valCone DistRank.eq

theorem bot_le_raw : a.raw.Reg ⊥ ∧ 0 ≤ a.p :=
  a.relax.lower a.valCone.bot (a.laws.mono fun _ hi => hi.bot)
    (tendsto_const_nhds.congr' (a.laws.mono fun _ hi => hi.deg_bot.symm))

theorem top_le_raw : a.raw.Reg a.top ∧ a.d ≤ a.raw.deg a.top :=
  a.relax.lower a.valCone.top (a.bundle.mono fun _ hi => hi.fullOn.top)
    (a.degree.congr' (.of_forall fun _ => (deg_full _ _).symm))

theorem p_nonneg : 0 ≤ a.p := a.bot_le_raw.2
theorem q_nonneg : 0 ≤ a.q := sub_nonneg.mpr a.top_le_raw.2

theorem relaxed : Deg.Relaxed U a.source a.top a.g.Cut a.grading a.raw :=
  ⟨a.relax, a.valCone, a.bundle.mono (fun _ hi _ => hi.fullOn.le), ⊥, a.bot_le_raw.1⟩

theorem closedLaw : a.raw.ClosedLaw where
  toFeasible := a.relaxed.feasible
  sup hx hy := (a.relax.supermod' a.valCone.repLat a.laws hx hy).2.1
  inf hx hy := (a.relax.supermod' a.valCone.repLat a.laws hx hy).1
  supermod hx hy := (a.relax.supermod' a.valCone.repLat a.laws hx hy).2.2
  usc := a.relax.closed a.valCone DistRank.eq

theorem call (t) : Tendsto (fun i => (a.slope i).call t) U (𝓝 (a.C t)) :=
  (a.relaxed.tendsto_H tendsto_const_nhds).congr'
    (a.bundle.mono fun _ hi => (hi.slope_call t).symm)

theorem put (t) : Tendsto (fun i => (a.slope i).put t) U (𝓝 (a.P t)) :=
  ((a.relaxed.tendsto_H tendsto_const_nhds).sub (a.degree.sub (a.rank.const_mul t))).congr'
    (a.bundle.mono fun _ hi => (hi.slope_put t).symm)

theorem call_tail : Tendsto a.C atTop (𝓝 a.p) := by
  have h := a.closedLaw.relativeLaw.H_tail_atTop a.bot_le_raw.1 (fun _ _ => bot_le)
  simpa only [score_bot, sub_add_cancel, zero_add, C] using h.add_const a.p

theorem put_tail : Tendsto a.P atBot (𝓝 a.q) := by
  have h := a.closedLaw.relativeLaw.H_tail_atBot a.top_le_raw.1 (fun _ => a.relaxed.le)
  simpa only [sub_score_top, sub_add_cancel, zero_add] using h.add_const a.q

variable (b : Row L)

def plus : Row L where
  g := a.g.plus b.g
  src i := a.src i ⊞ b.src i
  bundle := by exact (a.bundle.and b.bundle).mono fun _ h => Bundle.plus h.1 h.2
  eta := by
    filter_upwards [a.eta,b.eta] with i e f
    rw [(W i).η.ob_plusT,e,f]
    rfl
  d := a.d + b.d
  degree := by exact (a.degree.add b.degree).congr' (.of_forall fun _ => (d_plus _ _ _).symm)
  bdd := by
    obtain ⟨c,hc⟩ := a.bdd
    obtain ⟨d,hd⟩ := b.bdd
    refine ⟨c+d, ?_⟩
    filter_upwards [a.bundle,b.bundle,hc,hd] with i h k u v
    rw [slope_plus _ h k, SLaw.call_add]
    exact add_le_add u v

def mul : Row L where
  g := a.g * b.g
  src i := a.src i * b.src i
  bundle := by exact (a.bundle.and b.bundle).mono fun _ h => Bundle.mul h.1 h.2
  eta := by
    filter_upwards [a.eta,b.eta] with i e f
    rw [(W i).η.ob_mulT,e,f]
    rfl
  d := a.r * b.d + a.d * b.r
  degree := ((a.rank.mul b.degree).add (a.degree.mul b.rank)).congr'
    (a.bundle.mono fun _ h => (d_mul _ h _).symm)
  bdd := by
    have h := ((a.call 0).mul b.mass).add (a.mass.mul (b.call 0))
    refine ⟨a.C 0 * b.r + a.r * b.C 0 + 1, ?_⟩
    filter_upwards [a.bundle,b.bundle,h.eventually (ge_mem_nhds (lt_add_one _))]
      with i ha hb le
    rw [slope_mul _ ha hb]
    have h' := SLaw.call_mul_le (a.slope i) (b.slope i) 0 0
    rw [zero_add] at h'
    exact h'.trans le

theorem p_plus : (a.plus b).p = a.p + b.p := by
  refine tendsto_nhds_unique (a.plus b).call_tail
    ((a.call_tail.add b.call_tail).congr fun t => ?_)
  symm
  refine tendsto_nhds_unique ((a.plus b).call t)
    (((a.call t).add (b.call t)).congr' ?_)
  filter_upwards [a.bundle,b.bundle] with i h k
  change _ = ((W i).slope (a.src i ⊞ b.src i)).call _
  rw [slope_plus _ h k, SLaw.call_add]

theorem p_mul_le : (a.mul b).p ≤ a.r * b.p + a.p * b.r := by
  rw [add_comm]
  apply le_of_tendsto_of_tendsto' ((a.mul b).call_tail.comp
    (tendsto_id.atTop_add_atTop tendsto_id))
    ((a.call_tail.mul_const b.r).add (b.call_tail.const_mul a.r))
  intro t
  apply le_of_tendsto_of_tendsto ((a.mul b).call (t+t))
    (((a.call t).mul b.mass).add (a.mass.mul (b.call t)))
  filter_upwards [a.bundle,b.bundle] with i h k
  change ((W i).slope (a.src i * b.src i)).call _ ≤ _
  rw [slope_mul _ h k]
  exact SLaw.call_mul_le _ _ _ _

theorem q_plus : (a.plus b).q = a.q + b.q := by
  refine tendsto_nhds_unique (a.plus b).put_tail
    ((a.put_tail.add b.put_tail).congr fun t => ?_)
  symm
  refine tendsto_nhds_unique ((a.plus b).put t)
    (((a.put t).add (b.put t)).congr' ?_)
  filter_upwards [a.bundle,b.bundle] with i h k
  change _ = ((W i).slope (a.src i ⊞ b.src i)).put _
  rw [slope_plus _ h k, SLaw.put_add]

theorem q_mul_le : (a.mul b).q ≤ a.r * b.q + a.q * b.r := by
  rw [add_comm]
  apply le_of_tendsto_of_tendsto' ((a.mul b).put_tail.comp
    (tendsto_id.atBot_add_atBot tendsto_id))
    ((a.put_tail.mul_const b.r).add (b.put_tail.const_mul a.r))
  intro t
  apply le_of_tendsto_of_tendsto ((a.mul b).put (t+t))
    (((a.put t).mul b.mass).add (a.mass.mul (b.put t)))
  filter_upwards [a.bundle,b.bundle] with i h k
  change ((W i).slope (a.src i * b.src i)).put _ ≤ _
  rw [slope_mul _ h k]
  exact SLaw.put_mul_le _ _ _ _

end Row
end OAI.NumberTheory.BSD.RADCOM.Coh.Limit
