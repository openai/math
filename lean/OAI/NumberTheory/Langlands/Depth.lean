module

public import OAI.NumberTheory.Langlands.SlotRecord
public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Dense
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
public import OAI.NumberTheory.Langlands.Riesz

/-!
# Reading depths on a Lie level

Under contact-ideal and braid inputs. At evaluations with finite
depths the overlaps obey the core law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory FundamentalCurve.Contact
open scoped Ac ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G]
  {B : Base}
  {r : ℝ} {t : Tape B.P r}

namespace ArithmeticIntersections.Tape.Label

variable [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

structure BroadOK (l : t.Label G) (w : ℝ) (A : Profile G) : Prop where
  good : l.RegularLsc A
  wide : A.mass < w

theorem broadOK_pair {w A E} (hh : l.BraidOK w 0 A E) :
    l.BroadOK w A ∧ l.BroadOK w E := by
  have hw := hh.broad
  rw [zero_add, Profile.mass_add] at hw
  exact ⟨⟨hh.left, (le_add_of_nonneg_left E.mass_nonneg).trans_lt hw⟩,
    ⟨hh.right, (le_add_of_nonneg_right A.mass_nonneg).trans_lt hw⟩⟩

structure DepthInputs (l : t.Label G) : Prop where
  slots : l.HasSlots
  ok {w A} : l.BroadOK w A → l.SlotOK w A
  rational {w A} : l.BroadOK w A → (t.T w).Rational (l.kernel w A)

theorem DepthInputs.record_mark (h : l.DepthInputs) {w A E} (ha : l.BroadOK w A)
    (he : l.BroadOK w E) :
    l.Record w A E (l.mark w A E).quot :=
  h.slots.record_mark (h.ok ha) (h.ok he) (h.rational ha) (h.rational he) ha.wide

def FillTest (l : t.Label G) (A : Profile G) : Prop :=
  l.Regular A ∧ Continuous A

theorem FillTest.reg {A} (h : l.FillTest A) : l.RegularLsc A :=
  ⟨h.1, h.2.lowerSemicontinuous⟩

end ArithmeticIntersections.Tape.Label

variable [IsCompactLie G] {m : PrimeMotion B.P G} {l : t.Label G}

namespace ArithmeticIntersections.PrimeMotion

/-- Representation of depth at a single evaluation. -/
structure ReadsDepth (m : PrimeMotion B.P G) {v : B.R.Place} (e : v.Eval)
    (μ : Measure (TimeGroup G)) : Prop where
  reads {b : Profile G} : b.ContactTest → b.fee μ = m.contactDepth e b

namespace BraidLaw

variable (h : m.BraidLaw l) (hi : l.DepthInputs)
    {v : B.R.Place} {e : v.Eval} {s : Specialization v} (hs : s.Rat)

include h hi

theorem record_braid {w A E} (hb : l.BraidOK w 0 A E) :
    l.Record w A E (l.slots.braid w 0 A E).range.quot := by
  obtain ⟨ha,he⟩ := Tape.Label.broadOK_pair hb
  apply (hi.record_mark ha he).of_iso
  obtain ⟨hf,hp⟩ := h.braid_mark hb
  exact (Sb.proj_epic _).iso (hf.epic.seq (l.mark w A E).proj_epic) (by
    rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj, ← hp, hf.monic.pull_push])

include hs

theorem full [TraceKit B.R] {w A E} (ha : l.BroadOK w A) (he : l.BroadOK w E)
    {b : Profile G} (hb : b.ContactTest) (hc : E.Covers (Profile.grow A.shadow b.shadow))
    {d : ℝ} (hd : 0 ≤ d) (hfee : ENNReal.ofReal d ≤ m.contactDepth e b) :
    e.tapeOverlap s l w d A E = d * (t.mult * A.mass) := by
  rw [← Tape.Label.trace_record (hi.record_mark ha he) e hs]
  have hl := h.lower e ha.good he.good ha.wide hb hc hfee
  rw [hl, e.trace_bundle, max_eq_left hd, hi.slots.valid.rank (hi.ok ha), mul_comm]
  rfl

theorem core [TraceKit B.R] {μ} (rd : m.ReadsDepth e μ) (hf : m.FiniteDepth v)
    (hz : l.RegularLsc 0) :
    OverlapCore l.FillTest μ t.mult (e.tapeOverlap s l) where
  lower pa pu pe hu hc _ _ wa we hd hfee := by
    have hh : Profile.ContactTest _ := ⟨pu.2,hu⟩
    exact h.full hi hs ⟨pa.reg, wa⟩ ⟨pe.reg, we⟩ hh hc hd (hfee.trans (rd.reads hh).le)
  upper {A E U} pa pe pu hu hc {w d} hw _ hfee := by
    have hh : Profile.ContactTest _ := ⟨pu.2,hu⟩
    have hd := Dense.away_of_upper hc hu
    have hb : l.BraidOK w 0 A E := by
      refine ⟨hz,pa.reg,pe.reg, ?_, by simpa [Profile.mass_add, add_comm] using hw⟩
      ext x
      change min (A x) (E x) = 0
      by_cases h : A x = 0
      · exact min_eq_left_iff.mpr (h.le.trans (E.nonneg x)) |>.trans h
      have h' : E x = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp hd (subset_closure h) (subset_closure hn)
      exact (min_eq_right (h'.le.trans (A.nonneg x))).trans h'
    have he := (h.upper e hb hh hc ((rd.reads hh).ge.trans hfee)).loss
    have ha : Profile.ContactTest (A.crossing E) :=
      ⟨A.continuous_crossing E, A.one_notMem_tsupport_interaction E hd⟩
    rw [← Tape.Label.trace_record (h.record_braid hi hb) e hs, ← he, h.loss e hf hb hd, rd.reads ha]
    rfl

end BraidLaw

end ArithmeticIntersections.PrimeMotion

theorem Profile.ContactTest.testsOffOne :
    TestsOffOne (fun f => ∃ A : Profile G, A.ContactTest ∧ A.toFun = f) where
  continuous := by rintro _ ⟨A,h,rfl⟩; exact h.continuous
  compact := by rintro _ ⟨A,_,rfl⟩; exact A.hasCompactSupport
  away := by rintro _ ⟨A,h,rfl⟩; exact h.off
  bump {K U} hk hu hu' hku := by
    obtain ⟨V,hv,hkv,hvu⟩ := normal_exists_closure_subset hk.isClosed hu hku
    obtain ⟨f,hf,hf',hc,hf01⟩ := exists_continuous_one_zero_of_isCompact hk
      hv.isClosed_compl (disjoint_compl_right.mono_left hkv)
    have ht : tsupport f ⊆ U :=
      (closure_mono (show Function.support f ⊆ V from
        fun _ hx => by_contra fun hn => hx (hf' hn))).trans hvu
    let A : Profile G := ⟨f, .of_continuous f.continuous hc, fun x => (hf01 x).1⟩
    exact ⟨f, ⟨A, ⟨f.continuous, mt (@ht 1) hu'⟩, rfl⟩, hf01, fun _ hx => hf hx, ht⟩

theorem ArithmeticIntersections.PrimeMotion.ContactLaw.exists_readsDepth
    (h : m.ContactLaw) {v} (hf : m.FiniteDepth v) (e : v.Eval) :
    ∃ μ, FiniteOffOne μ ∧ m.ReadsDepth e μ := by
  refine Exists.imp ?_ (Profile.ContactTest.testsOffOne.exists_measure ?_ ?_ ?_
    (fun f => (m.contactDepth e f).toReal) ?_ ?_ ?_)
  · rintro μ ⟨hμ,hh⟩
    refine ⟨hμ,⟨?_⟩⟩
    intro b hb
    rw [b.fee_eq (hμ.integrable hb.continuous b.hasCompactSupport hb.off),
      hh _ ⟨b,hb,rfl⟩, ENNReal.ofReal_toReal (hf e b hb).ne]
  · exact ⟨0, ⟨continuous_const, by simp [Profile.coe_zero]⟩, rfl⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b, ⟨ha.continuous.add hb.continuous, fun hx =>
      (tsupport_add a b hx).elim ha.off hb.off⟩,rfl⟩
  · rintro c _ hc ⟨a,ha,rfl⟩
    let d : NNReal := ⟨c,hc⟩
    refine ⟨d • a, ⟨continuous_const.mul ha.continuous, ?_⟩, rfl⟩
    exact fun hx => ha.off (closure_mono
      (show Function.support (fun x => c * a x) ⊆ Function.support a from
        fun x hx he => hx (show c * a x = 0 by rw [he, mul_zero])) hx)
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    rw [h.depth_add e (h.cone ha) (h.cone hb), ENNReal.toReal_add (hf e a ha).ne (hf e b hb).ne]
  · rintro c _ hc ⟨a,ha,rfl⟩
    rw [h.depth_smul e (h.cone ha) hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ hab
    exact ENNReal.toReal_mono (hf e b hb).ne (h.depth_mono e (h.cone ha) (h.cone hb)
      (Filter.Eventually.of_forall hab))

end OAI.NumberTheory.Langlands
