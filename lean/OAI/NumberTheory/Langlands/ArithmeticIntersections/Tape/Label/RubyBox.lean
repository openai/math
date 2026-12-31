module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ruby
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Ruby at a focus covered by a box
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

private theorem proj_ker (l : t.Label G) (u : ℝ) (f : Profile G) :
    (l.source.slotProj u f).ker = (t.T u).sat (l.kernel u f) :=
  Sb.ker_proj _

namespace Engaged

variable [LengthComplete R.G] (hl : l.Engaged)
  {u v : ℝ} {B : Box L} {f : Profile G}

include hl

private theorem box_desc (hu : B.mass < u) (hf : f ≤ B.profile)
    (hr : (t.T u).Rational (l.kernel u f)) :
    ∃ g, t.ev B u ≫ₐ g = l.source.slotProj u f := by
  have hu' := (B.mass_pos.trans hu).le
  apply (hl.epic hu).exists_desc
  rw [proj_ker, hr.le_sat_iff, Bundle.fiber_ker _ (t.S B u)]
  rw [hl.label.kernel_fit hl.tape hu' hf]
  exact Mor.ker_le_pull _ _

private theorem eval_monic {p} (hp : p ∈ t.uses) (hu : 0 ≤ u) (hv : u ≤ v)
    (hr : (t.T v).Rational (l.kernel v f)) :
    l.source.slotProj u f ≫ₐ l.ruby p u v f =
      t.radT p u v ≫ₐ l.source.slotProj v f ∧
    (l.ruby p u v f).Monic := by
  have he : (t.radT p u v ≫ₐ l.source.slotProj v f).ker =
      (l.source.slotProj u f).ker := by
    rw [Mor.ker_seq, proj_ker, proj_ker, ← hr.sat_pull (t.T u)]
    exact congrArg _ (hl.label.kernel_rad_pull hl.tape hp hu hv f)
  have h0 := l.source.slotProj_epic u f
  have h1 := h0.exists_desc _ he.ge
  have ee : l.source.slotProj u f ≫ₐ l.ruby p u v f =
      t.radT p u v ≫ₐ l.source.slotProj v f := by
    rw [ruby, dite_eq_left h1]
    exact h1.choose_spec
  refine ⟨ee, Mor.monic_iff_ker.mpr (h0.pull_injective ?_)⟩
  rw [← Mor.ker_seq, ee, he, Mor.pull_bot]

theorem red_box {p} (hp : p ∈ t.uses) (hu : B.mass < u) (hv : u ≤ v)
    (hf : f ≤ B.profile)
    (h1 : (t.T u).Rational (l.kernel u f))
    (h2 : (t.T v).Rational (l.kernel v f)) :
    l.Red p u v f ∧ (P.place p).VanishesTo (l.ruby p u v f) (B.lowerDepth p (v-u)) := by
  have hu' := (B.mass_pos.trans hu).le
  obtain ⟨a,ha⟩ := hl.box_desc hu hf h1
  obtain ⟨b,hb⟩ := hl.box_desc (hu.trans_le hv) hf h2
  obtain ⟨e,m⟩ := hl.eval_monic hp hu' hv h2
  have comm : t.radS p B u v ≫ₐ b = a ≫ₐ l.ruby p u v f := by
    apply (hl.epic hu).cancel.mp
    rw [← Mor.seq_assoc, ← hl.tape.radT_ev B hp hu' hv,
      Mor.seq_assoc, hb, ← e, ← Mor.seq_assoc, ha]
  have ea : a.Epic := .of_seq (by rw [ha]; apply l.source.slotProj_epic)
  have eb : b.Epic := .of_seq (by rw [hb]; apply l.source.slotProj_epic)
  have s := hl.tape.sharp B hp hv
  have i : (R.η.map (l.ruby p u v f)).IsIso := by
    refine (R.exact.map_monic m).isIso (.of_seq (f := R.η.map a) ?_)
    rw [← AF.map_seq, ← comm, AF.map_seq]
    exact s.generic.epic.seq (R.exact.map_epic eb)
  exact ⟨⟨e, ((P.place p).tailLE_epi s.generic i eb comm).sharp s⟩,
    (hl.tape.lower B hp hv).of_epi ea comm⟩

end Engaged
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
