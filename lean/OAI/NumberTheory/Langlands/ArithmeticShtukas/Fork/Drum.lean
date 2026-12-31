module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork.AJ
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadBasic

/-!
# AJ tape cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

open FundamentalCurve.Jet
variable {B : Base} [Ambient B.R] {L : ℝ} {t : Tape B.P L} {l : t.Label Unit} {w : ℝ}

structure Drum (l : t.Label Unit) : Prop where
  setup : Setup l (sm B)
  jets : SpecializationLaws l (sm B)
  sec : (jetSource l).SectionLaws (sm B)
  opts : (sm B).OptimizerLaws
  uses : t.uses = Set.univ
  mult : t.mult = 1

theorem drum_fit {i : Box L} (hi : i.mass ≤ w) :
    Port.tape.Fits (L := L) w (i.profile (G := Unit)) := by
  change i.profile.mass ≤ w
  rwa [Box.mass_profile]

namespace Drum

open FundamentalCurve

variable (h : Drum l)
include h

theorem use (p) : p ∈ t.uses := by rw [h.uses]; trivial

theorem places : B.P.Valid := h.setup.tape.places.mono (by rw [h.uses])

theorem neutral (hw : 0 ≤ w) : (t.T w).Neutral :=
  h.setup.good.source.neutral hw

theorem as_F (hw : 0 ≤ w) (i : Box L) :
    K t w i = Port.tape.F l w i.profile :=
  (h.setup.label.kernel_profile h.setup.tape hw i).symm

theorem rank {i : Box L} (hi : i.mass ≤ w) : (t.T w).rank - rk (K t w i) = i.mass := by
  rw [h.as_F (drum_fit hi).valid, h.jets.packet.rank (drum_fit hi), Box.mass_profile, h.mult, one_mul]
  exact sub_sub_cancel _ _

theorem anti (hw : 0 ≤ w) : Antitone (K t w) := by
  intro i j hij
  rw [h.as_F hw, h.as_F hw]
  exact h.jets.packet.anti (P₀ := .tape) hw (Box.profile_mono hij)

theorem rat (hw : 0 ≤ w) (i) : (t.T w).Rational (K t w i) := by
  rw [h.as_F hw]
  exact h.jets.packet.rational (P₀ := .tape) hw
    (h.setup.label.regular_profile h.setup.tape i)

theorem move (hw : 0 ≤ w) (i : Box L) :
    (sm B).IsCoreFamily (t.T w) (fun z => K t w (i.shift z.1.toAdd)) := by
  have e (z : TimeGroup Unit) :
      K t w (i.shift z.1.toAdd) = (sm B).act (t.T w) z ((jetSource l).ker w i.profile) := by
    rw [h.as_F hw, ← Fuse.Pad.shift_profile]
    exact (h.sec.act_ker hw _ _).symm
  rw [funext e]
  exact (h.sec.core_ker hw _).family

private theorem sp {i : Box L} (hi : i.mass ≤ w) (p a b) :
    B.P.sp p a b _ (K t w i) = ((B.P.reduce p a b).map (t.ev i w)).ker := by
  have := h.places.spec (Set.mem_univ p)
  have f := drum_fit hi
  have e := (h.jets.slots.res_window f (Port.le_tape (.slot i)) le_rfl
    (B.P.spec p) a b).pull
  have eq : (Port.slot i).F l w i.profile = ⊥ := h.jets.packet.slotK_bot i w
  rw [eq, Specialization.sp_bot, Mor.pull_bot] at e
  rw [h.as_F f.valid]
  exact e.symm

theorem cross {i j : Box L} (hi : i.mass ≤ w) (hj : j.mass ≤ w)
    {p n a b} (c : Cross p n i j a b) :
    B.P.sp p a b _ (K t w i) ≤ B.P.sp p a b _ (K t w j) := by
  rw [h.sp hi, h.sp hj, ← h.setup.tape.ev_cross (h.use p) c (drum_fit hi).valid]
  exact Mor.ker_le_seq _ _

end Drum

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
