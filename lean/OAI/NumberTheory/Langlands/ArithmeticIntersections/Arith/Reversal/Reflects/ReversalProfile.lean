module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-!
# Reversal preserves profiles on torsion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  (h : r.Reflects v w)

variable {a b c d : ℝ} (had : a + d = 0) (hbc : b + c = 0) (hab : a ≤ b)
  (X : R.C) [IsTorsion X]

section
include h had hbc hab

theorem ker_tor_trans :
    (w.trans c d (r.tor X)).ker =
      (r.tmap (v.proj a b X) ≫ₐ (h.torShiftIso hbc X).inv).range := by
  rw [← (h.torShiftIso had X).hom_monic.ker_seq,
    h.torShiftIso_trans X had hbc hab, Mor.ker_seq, IsoA.pull_eq_push,
    ← (r.exact_tmap.mpr (v.proj_exact hab X)).range, Mor.range_seq]

/-- Window reduction of a torsion object reverses to a kernel. -/
def kerTorIso : IsoA (r.tor (v.reduce a b X)) (w.trans c d (r.tor X)).ker.obj :=
  ((r.monic_tmap.mpr (v.proj_epic a b X)).seq (h.torShiftIso hbc X).inv_monic).iso
    (Sb.incl_monic _) (by rw [Sb.range_incl]; exact (h.ker_tor_trans had hbc hab X).symm)

theorem kerTorIso_incl :
    (h.kerTorIso had hbc hab X).hom ≫ₐ (w.trans c d (r.tor X)).ker.incl =
      r.tmap (v.proj a b X) ≫ₐ (h.torShiftIso hbc X).inv :=
  Mor.Monic.iso_hom ..

end

namespace Matches

variable {h} {e : v.Eval} {f : w.Eval} [TraceKit R] [TraceKit S]

theorem trace (m : h.Matches e f) (t : ℝ) :
    f.trace (r.tor X) t = e.trace X t := by
  rcases le_total t 0 with ht|ht
  · rw [f.trace_of_nonpos _ ht, e.trace_of_nonpos _ ht]
  have p := f.trace_ker ht (r.tor X)
  rw [sub_zero, IsTorsion.rk_eq, zero_mul, add_zero,
    ← f.isState.iso (h.kerTorIso (neg_add_cancel t) (zero_add 0) (neg_nonpos.mpr ht) X),
    m.len] at p
  exact p

theorem slope (m : h.Matches e f) :
    f.slope (r.tor X) = e.slope X := by
  funext t
  rw [Place.Eval.slope, Place.Eval.slope, funext (m.trace X)]

theorem loss (m : h.Matches e f) :
    f.loss (r.tor X) = e.loss X := by
  simp only [Place.Eval.loss, m.trace X]

end Matches

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
