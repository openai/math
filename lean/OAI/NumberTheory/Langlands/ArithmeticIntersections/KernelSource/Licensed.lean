module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Tender
public import OAI.NumberTheory.Langlands.KeepsOpt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongAt

/-! # Optimizer propagation from tapes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac NNReal Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G}

variable {A : R.Bundle}

structure Licensed (Z : A.Cut → Prop) (N : k.Clerk A) : Prop where
  keep w hw : ((k.T w).tensor A).KeepsOpt {x | N w hw x}
  cyl w hw {x} : Z x → N w hw ((tLeft (k.T w).gen).sub x)
  mask w hw f : N w hw ((tRight A.gen).sub (k.ker w f))
  span w hw (f : Profile G) (hf : 0 < f.mass) (hfw : f.mass ≤ w) :
    ∃ g : Mor (k.T f.mass).gen (k.T w).gen,
      g.pull (k.ker w f) = ⊥ ∧
        ∀ x, N w hw x → N f.mass hf ((g ▷ₐ A.gen).pull x)
  close x : (∀ ε : ℝ, 0 < ε →
    ∃ u, ∃ hu : 0 < u, ∃ c, N u hu c ∧
      dist ((tLeft (k.T u).gen).sub x) c < ε * (k.T u).rank) → Z x

variable {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    [T2Space G] [SecondCountableTopology G] [R.Ambient] [FocusSlopeAPI]
    [DeviationAPI] [ChargeTensorAPI]
    (hk : k.Good s m)
    {Z : A.Cut → Prop} {N : k.Clerk A}
    (h : Licensed Z N)

include hk h

theorem Good.highBid {B : R.Bundle} {i : Mor B.obj A.obj} (hi : i.Monic)
    (hu : k.Upfront A N i.range) {J : CutTilt A.Cut} (hJ : J.Uses Z) (v) :
    Z (A.highBid B J i v) := by
  apply h.close
  intro ε hε
  obtain ⟨w,hw,n,hn,f,hf,hfw,bid⟩ := hk.upfront_tender A B J hi hu v hε
  obtain ⟨g,hg,pull⟩ := h.span w hw f hf hfw
  obtain ⟨t,ht⟩ := bid g hg
  rw [dist_comm, mul_comm] at ht
  refine ⟨_,hf,_, pull _ ?_, ht⟩
  have hp := h.keep w hw
  have hm := h.mask w hw f
  exact hp.sup ((hp.charged_mem hp.bot hn bot_le
    (((k.T w).tensor A).degree.bot.trans_ne EReal.zero_ne_bot) _ (by
      rw [Bundle.maskCharge, CutTilt.uses_cons, CutTilt.uses_refMap]
      exact ⟨hm, fun p hp' => hp.sup (h.cyl w hw (hJ p hp')) hm⟩)
    _).1) hm

theorem Good.keeps_shadow (hz : A.KeepsOpt {x | Z x})
    {L : Form A.gen} (hl : L ≤ A.form)
    (hu : k.Upfront A N (A.shadow L)) :
    L.rep.KeepsOpt {x | Z x} where
  closed := hz.closed
  bot := hz.bot
  top := hz.top
  sup := hz.sup
  inf := hz.inf
  optimum J hJ x := by
    refine ⟨_, ?_, Bundle.payoff_ge _ J x⟩
    rw [← A.range_fromForm hl] at hu
    have hg := hk.highBid h (A.fromForm_monic hl) hu hJ (J.weightSum - x)
    rw [Bundle.highBid, Bundle.map_fromForm,
      show (aid L.rep.gen).pull = id from funext Mor.aid_pull,
      CutTilt.refMap_id, Mor.aid_push] at hg
    exact hg

theorem Good.attains {U : Sb A.obj} (hu : k.Upfront A N U)
    (v : ℝ) :
    ∃ Y, Z Y ∧ A.Rational Y ∧ R.chi v (U ⊓ A.sat Y : Sb _).obj = R.capacity v U.obj := by
  let B := Bundle.of U.obj
  let J : CutTilt A.Cut := []
  let J' := J.refMap (B.map A U.incl).pull
  obtain ⟨V,hv,hV,hwin⟩ := B.exists_winner J' v (U := ⊤)
    (by simpa using B.rational_top.isSat)
  let W := U.incl.push V
  have hw : A.NearBest J v U W 0 := by
    rw [← U.range_incl]
    apply Bundle.nearBest_mono_push U.incl_monic (B := B)
    exact ⟨hv, fun X hX => by simpa using hwin X hX⟩
  have hr : A.Rational (A.fiber W) := ⟨W,rfl⟩
  refine ⟨_, ?_, hr, le_antisymm (R.chi_le_capacity_obj v inf_le_left) ?_⟩
  · rw [B.fiber_push, hV, B.fiber_top, Degree.topOpt_univ]
    exact hk.highBid h (B := B) U.incl_monic (by simpa) (J := J) (CutTilt.uses_nil Z) v
  · apply R.capacity_obj_le
    intro T hT
    have : R.chi v T.obj ≤ R.chi v W.obj := by
      simpa [Bundle.bid, J] using hw.2 _ hT
    have le : W ≤ U ⊓ A.sat (A.fiber W) :=
      le_inf hw.1 (hr.le_sat_iff.mpr le_rfl)
    have eq : R.rk W.obj = R.rk (U ⊓ A.sat (A.fiber W) : Sb _).obj := by
      rw [← A.rank_fiber, ← A.rank_fiber]
      exact congrArg rk (le_antisymm (A.monotone_fiber le) (hr.le_sat_iff.mp inf_le_right))
    apply this.trans
    rw [Arith.chi, Arith.chi, eq]
    gcongr
    exact R.deg_le_of_le le eq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
