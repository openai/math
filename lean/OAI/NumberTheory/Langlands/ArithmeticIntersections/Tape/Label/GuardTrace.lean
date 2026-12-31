module

public import OAI.NumberTheory.Langlands.Prior
public import OAI.NumberTheory.Langlands.Depth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.After
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Guard cost reads overlaps after prior
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith
open scoped Ac

section Algebra

variable {C : Ac} [Abel C] {X W V : C}

private theorem gate {f : Mor X V} (hf : f.Epic) {i : Mor W V}
    (hi : i.Monic) (p q : Sb X) (r : Sb W)
    (hp : i.range = f.push p)
    (hq : i.push r = f.push q) :
    Nonempty (IsoA r.quot ((f.ker ⊔ q).proj.push p).obj) := by
  let a := f.ker ⊔ q
  obtain ⟨g,hg⟩ := hf.exists_desc a.proj (by rw [Sb.ker_proj]; exact le_sup_left)
  have hk : g.ker = i.push r := by
    apply hf.pull_injective
    rw [← Mor.ker_seq, hg, Sb.ker_proj, hq, Mor.pull_push, sup_comm]
  have he : (i ≫ₐ g).range = (f.ker ⊔ q).proj.push p := by
    rw [Mor.range_seq, hp, ← Mor.seq_push, hg]
  have hk' : (i ≫ₐ g).ker = r := by rw [Mor.ker_seq, hk, hi.pull_push]
  -- rewriting r in the target, independent of g
  rw [← he, ← hk']
  exact ⟨Mor.quotKerIsoRange _⟩

end Algebra

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {r} {t : Tape B.P r} {l : t.Label G}
  {w : ℝ} {H A E : Profile G}

structure GuardInputs (l : t.Label G) : Prop extends l.DepthInputs where
  add {A E : Profile G} : l.RegularLsc A → l.RegularLsc E → l.RegularLsc (A+E)

namespace GuardInputs

open FundamentalCurve

variable (h : l.GuardInputs) (hb : l.BraidOK w H A E)
include h hb

private theorem broadAll :
    l.BroadOK w H ∧ l.BroadOK w (H+A) ∧ l.BroadOK w (H+E) ∧ l.BroadOK w (H+E+A) := by
  refine ⟨⟨hb.prior,?_⟩,⟨h.add hb.prior hb.left,?_⟩,⟨h.add hb.prior hb.right,?_⟩,
    h.add (h.add hb.prior hb.right) hb.left,hb.broad⟩
  all_goals
    have hw := hb.broad
    simp only [Profile.mass_add] at *
    linarith [A.mass_nonneg,E.mass_nonneg]

theorem iso :
    Nonempty (IsoA (l.slots.braid w H A E).range.quot (l.guardCost w H A E)) := by
  obtain ⟨hp,ha,he,hf⟩ := h.broadAll hb
  have hw := H.mass_nonneg.trans hp.wide.le
  have hpE : H ≤ H+E := fun _ => le_add_of_nonneg_right (E.nonneg _)
  have h₁ : l.slots.GOK w H (H+A) :=
    ⟨(h.ok hp),(h.ok ha),fun _ => le_add_of_nonneg_right (A.nonneg _)⟩
  have h₂ : l.slots.GOK w (H+E) (H+E+A) :=
    ⟨(h.ok he),(h.ok hf),fun _ => le_add_of_nonneg_right (A.nonneg _)⟩
  have h₃ : l.slots.GOK w (H+A) (H+E+A) :=
    ⟨(h.ok ha),(h.ok hf),add_le_add hpE le_rfl⟩
  have v := h.slots.valid
  have ea := v.eval_epic (h.ok ha) ha.wide
  dsimp only [guardCost]
  rw [← v.eval_ker (h.ok hp) hw, ← v.eval_ker (h.ok ha) hw, ← v.eval_ker (h.ok he) hw]
  refine gate ea (l.slots.inc_monic w H (H+A)) _ _ _ ?_ ?_
  · rw [(l.slots.inc_exact _ _ _).range, ← v.eval_res h₁ hw, Mor.ker_seq, ea.push_pull]
  · rw [← Mor.range_seq, Slots.braid, v.gres_inc h₂ h₁ hpE h₃.le,
      Mor.range_seq, (l.slots.inc_exact _ _ _).range, ← v.eval_res h₃ hw,
      ← v.eval_res h₂ hw, Mor.ker_seq, Mor.seq_push, (v.eval_epic (h.ok hf) hf.wide).push_pull]

variable {v : B.R.Place} (e : v.Eval) {s : Specialization v} (hs : s.Rat)

omit h hb in
private theorem trace_diff {V : B.R.Bundle} {p q r : V.Cut}
    (hp : V.Rational p) (hq : V.Rational q) (hr : V.Rational r)
    (h₁ : p ≤ r) (h₂ : q ≤ r) (d : ℝ) (hs : s.Rat) :
    e.trace (((V.sat p ⊔ V.sat q).proj.push (V.sat r)).obj) d =
      e.overlap s d V p q - e.overlap s d V r r := by
  let a := V.sat p ⊔ V.sat q
  let b := V.sat r
  have hab : a ≤ b := sup_le ((hp.sat_le_sat hr).mpr h₁) ((hq.sat_le_sat hr).mpr h₂)
  have hpq : OverlapRecord V p q a.quot := ⟨hp,hq,⟨.refl _⟩⟩
  have hrr : OverlapRecord V r r b.quot := ⟨hr,hr,by rw [sup_idem]; exact ⟨.refl _⟩⟩
  have : IsBundle b.quot := hr.isSat.2
  have hst : ShortExactA (a.proj.push b).incl (Sb.quotOfLE hab) :=
    { monic := Sb.incl_monic _
      epic := Sb.quotOfLE_epic _
      exact := by
        apply ExactA.iff_range.mpr
        apply a.proj_epic.pull_injective
        rw [Sb.range_incl, Mor.pull_push, ← Mor.ker_seq, Sb.proj_quotOfLE, Sb.ker_proj,
            Sb.ker_proj, sup_eq_left.mpr hab] }
  rw [← hpq.trace e hs, ← hrr.trace e hs]
  exact eq_sub_of_add_eq (e.len_exact (v.isLocal_reduce ..) (v.short_reduce _ _ hst)).symm

include hs

theorem trace [TraceKit B.R] (pk : l.RankedPackets)
    {X} (i : IsoA X (l.guardCost w H A E)) (d) :
    e.trace X d = e.afterOverlap s l H (w-H.mass) d A E := by
  obtain ⟨hp,ha,he,-⟩ := h.broadAll hb
  have hw := H.mass_nonneg.trans hp.wide.le
  rw [e.trace_iso i, Place.Eval.afterOverlap, sub_add_cancel]
  exact trace_diff e (h.rational ha) (h.rational he) (h.rational hp)
    (pk.anti _ hw (fun _ => le_add_of_nonneg_right (A.nonneg _)))
    (pk.anti _ hw (fun _ => le_add_of_nonneg_right (E.nonneg _))) d hs

end GuardInputs
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
