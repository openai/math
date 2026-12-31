module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized
public import OAI.NumberTheory.Langlands.AcProjectors
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# The return condition on labels

The condition using specialization of complementary summands (as in the
paper) is equivalent to intertwining the corresponding *reduced*
projectors at every evaluation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac
open Arith

variable {R : Arith}

namespace Arith.Place.Eval

variable {v : R.Place} (e : v.Eval) {X Y : R.C}

private lemma sup_gap_bot_zero (hy : v.IsLocal Y) (a b : Sb Y) :
    e.len (a ⊔ b).obj = 0 ↔ e.gap a ⊥ = 0 ∧ e.gap b ⊥ = 0 := by
  have z : e.len (⊥ : Sb Y).obj = 0 := e.subrank_bot hy
  have k (c : Sb Y) : e.gap c ⊥ = e.len c.obj := by rw [e.gap_eq hy,sup_bot_eq,z,sub_zero]
  rw [← k]
  constructor
  · intro h
    exact ⟨le_antisymm ((e.gap_mono hy le_sup_left le_rfl).trans_eq h) (e.gap_nonneg hy ..),
           le_antisymm ((e.gap_mono hy le_sup_right le_rfl).trans_eq h) (e.gap_nonneg hy ..)⟩
  · rintro ⟨ha,hb⟩
    have eq : e.gap (a ⊔ b) b = e.gap a b := by
      rw [e.gap_eq hy,e.gap_eq hy,sup_assoc,sup_idem]
    refine le_antisymm ((e.gap_triangle hy _ b _).trans ?_) (e.gap_nonneg hy ..)
    rw [eq,hb,add_zero]
    exact (e.gap_mono hy le_rfl bot_le).trans_eq ha

lemma intertwines_iff (hy : v.IsLocal Y) {f : Mor X X} {g : Mor Y Y}
    (hf : f.Idem) (hg : g.Idem) (t : Mor X Y) :
    e.len (f ≫ₐ t - t ≫ₐ g).range.obj = 0 ↔
      e.gap (t.push f.range) g.range = 0 ∧ e.gap (t.push f.ker) g.ker = 0 := by
  let h := f ≫ₐ t - t ≫ₐ g
  have left : f ≫ₐ h = (f ≫ₐ t) ≫ₐ (aid _ - g) := by
    rw [Mor.seq_sub (f ≫ₐ t), Mor.seq_aid, Mor.seq_assoc]
    unfold h
    rw [Mor.seq_sub,← Mor.seq_assoc, hf.eq]
  have right : (aid _ - f) ≫ₐ h = -(((aid _ - f) ≫ₐ t) ≫ₐ g) := by
    unfold h
    rw [Mor.seq_sub,← Mor.seq_assoc,Mor.sub_seq,Mor.aid_seq,hf.eq,sub_self,Mor.zero_seq,
      zero_sub,Mor.seq_assoc]
  rw [← Mor.push_top,← hf.isCompl.sup_eq_top,Mor.push_sup,sup_gap_bot_zero _ hy]
  refine and_congr ?_ ?_
  · rw [← Mor.range_seq,left,Mor.range_seq,Mor.range_seq,
      e.gap_gc hy hy,Mor.pull_bot,hg.ker_compl]
  · rw [← hf.range_compl,← Mor.range_seq,right,Mor.range_neg,Mor.range_seq,Mor.range_seq,
      e.gap_gc hy hy,Mor.pull_bot]

end Arith.Place.Eval

namespace Tape.Label

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- An idempotent on the reduced slot realizing label `s`. -/
structure ReducedIdem (l : t.Label G) (p : Nat.Primes) (B : Box L) (w a b : ℝ) (s : Set G) where
  proj : Mor (P.reduce p a b (t.S B w).obj) (P.reduce p a b (t.S B w).obj)
  idem : proj.Idem
  range : proj.range = l.spCell p B w a b s
  ker : proj.ker = l.spCell p B w a b sᶜ

/-- Direct reduced decompositions and crossings intertwine. -/
structure ReducedReturn (l : t.Label G) (p : Nat.Primes) (h : P.Eval p → G) : Prop where
  has (B w) {a b s} : a ≤ b → MeasurableSet s → Nonempty (l.ReducedIdem p B w a b s)
  cross {j B C} (w) {a b s} (e : P.Eval p) (hc : Cross p j B C a b)
      (ms : MeasurableSet s) (x : l.ReducedIdem p B w a b ((· * h e ^ j) ⁻¹' s))
      (y : l.ReducedIdem p C w a b s) :
    e.len (x.proj ≫ₐ t.cross p B C w a b - t.cross p B C w a b ≫ₐ y.proj).range.obj = 0

variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}

lemma localAt_iff_reducedReturn (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses) :
    l.LocalAt p h ↔ l.ReducedReturn p h := by
  constructor
  · intro j
    have v : l.ValidAt p h := ⟨ht,hl,hp,j⟩
    constructor
    · intro B w a b s le ms
      obtain ⟨p,hp,i,k⟩ := Sb.exists_projector (v.cell_compl B w a b ms)
      exact ⟨⟨p,hp,i,k⟩⟩
    · intro n B C w a b s e hc ms x y
      have hy := (P.place p).isLocal_reduce a b (t.S C w).obj
      rw [e.intertwines_iff hy x.idem y.idem,x.range,y.range,x.ker,y.ker,
        e.gap_eq hy,e.gap_eq hy]
      exact ⟨sub_eq_zero.mpr (j.cross w e hc ms),sub_eq_zero.mpr (j.cross w e hc ms.compl)⟩
  · intro j
    constructor
    · intro B w a b s le ms
      obtain ⟨x⟩ := j.has B w le ms
      rw [← x.range,← x.ker,x.idem.isCompl.inf_eq_bot]
    · intro n B C w a b s e hc ms
      have mt : MeasurableSet ((· * h e ^ n) ⁻¹' s) :=
        ms.preimage ((continuous_id.mul continuous_const).measurable)
      obtain ⟨x⟩ := j.has B w hc.le mt
      obtain ⟨y⟩ := j.has C w hc.le ms
      have hy := (P.place p).isLocal_reduce a b (t.S C w).obj
      have g := ((e.intertwines_iff hy x.idem y.idem _).mp (j.cross w e hc ms x y)).1
      rw [x.range,y.range,e.gap_eq hy] at g
      exact sub_eq_zero.mp g

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
