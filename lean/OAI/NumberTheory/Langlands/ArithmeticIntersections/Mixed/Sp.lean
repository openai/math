module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Specialization and epimorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Sp

open Arith
open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
  (A B : R.Bundle)

theorem range_le (f : Mor A.obj B.obj) :
    ((v.reduce a b).map f).range ≤ s.sp a b B (A.map B f).range := by
  simpa only [s.sp_top, Mor.push_top] using
    s.push_sp_le a b A B f (Mor.push_top _).le

theorem le_ker (f : Mor A.obj B.obj) :
    s.sp a b A (A.map B f).ker ≤ ((v.reduce a b).map f).ker := by
  rw [← Mor.pull_bot ((v.reduce a b).map f), ← s.sp_bot a b B, ← Mor.push_le_iff]
  apply s.push_sp_le
  rw [Mor.push_le_iff, Mor.pull_bot]

theorem ker {f : Mor A.obj B.obj} (hf : f.Epic) :
    s.sp a b A (A.map B f).ker = ((v.reduce a b).map f).ker := by
  refine le_antisymm (le_ker ..) ?_
  rw [← (v.reduce_rightExact a b f.exact_ker hf).1.range]
  have h := range_le s a b (Bundle.of f.ker.obj) A f.ker.incl
  rwa [← Bundle.fiber_range, Sb.range_incl, A.fiber_ker B] at h

theorem range (hA : A.Neutral) (hB : B.Neutral) (f : Mor A.obj B.obj) :
    s.sp a b B (A.map B f).range = ((v.reduce a b).map f).range := by
  have : IsBundle f.range.quot := (hA.obj.coker hB.obj f).isBundle
  have e := ker s a b B (Bundle.of f.range.quot) f.range.proj_epic
  rwa [← Bundle.fiber_ker, Sb.ker_proj, A.fiber_range,
    ← (v.reduce_rightExact a b f.exact_range f.range.proj_epic).1.range] at e

theorem push_clear (hA : A.Neutral) (hB : B.Neutral) (f : Mor A.obj B.obj)
    {x} (hx : A.Clear x) :
    ((v.reduce a b).map f).push (s.sp a b A x) =
      s.sp a b B ((A.map B f).push x) := by
  have hr := Bundle.d_ne_bot.mp (fun e => EReal.zero_ne_bot (hx.symm.trans e))
  have h : hr.subbundle.Neutral :=
    Bundle.neutral_iff.mpr (hA.obj.sub _ (EReal.coe_eq_zero.mp (hr.d_eq.symm.trans hx)))
  have hi : x = (hr.subbundle.map A (A.sat x).incl).range := by
    rw [hr.subbundle_map, Sb.range_incl]
  rw [hi, range s a b _ A h hA, ← Mor.range_seq,
    ← Mor.range_seq, ← AF.map_seq, ← Bundle.map_seq, range s a b _ B h hB]

private theorem eq_iff_le {L} [Lattice L] [Ranked L] {x y : L} (h : x ≤ y) :
    x = y ↔ rk x = rk y :=
  ⟨congrArg _, fun e => eq_of_le_of_rk_ge h e.ge⟩

/-- For epis, commutation of specialization with push is equivalent to
commutation with intersection with the kernel. -/
theorem push_iff {f : Mor A.obj B.obj} (hf : f.Epic) (x : A.Cut) :
    ((v.reduce a b).map f).push (s.sp a b A x) = s.sp a b B ((A.map B f).push x) ↔
    s.sp a b A (x ⊓ (A.map B f).ker) = s.sp a b A x ⊓ s.sp a b A (A.map B f).ker := by
  have eq : rk (((v.reduce a b).map f).push (s.sp a b A x)) =
      rk (s.sp a b A x) -
      rk (s.sp a b A x ⊓ s.sp a b A (A.map B f).ker) := by
    rw [ker s a b A B hf]
    exact R.deg_push _ _
  have eq' : rk ((A.map B f).push x) = rk x - rk (x ⊓ (A.map B f).ker) :=
    eq_sub_of_add_eq ((len R.G).sb_push_add _ _)
  rw [eq_iff_le (s.push_sp_le a b A B f le_rfl),
    eq_iff_le (le_inf ((s.sp_mono a b A) inf_le_left) ((s.sp_mono a b A) inf_le_right)),
    eq, s.rk_sp, s.rk_sp, s.rk_sp, eq', mul_sub, sub_right_inj, eq_comm]

theorem push_of_le {f : Mor A.obj B.obj} (hf : f.Epic) {x}
    (hx : (A.map B f).ker ≤ x) :
    ((v.reduce a b).map f).push (s.sp a b A x) = s.sp a b B ((A.map B f).push x) := by
  rw [push_iff _ _ _ _ _ hf, inf_eq_right.mpr hx, inf_eq_right.mpr (s.sp_mono a b A hx)]

/-- To project a specializing slot along f in the presence of another quotient g,
it suffices to have disjointness with f's kernel after the g-quotient.
Here g's kernel is clear and contained in the slot being projected. -/
theorem push_across (hA : A.Neutral) (hB : B.Neutral) {f : Mor A.obj B.obj} (hf : f.Epic)
    (C : R.Bundle) {g : Mor A.obj C.obj} (hg : g.Epic) {x}
    (hk : A.Clear (A.map C g).ker) (hle : (A.map C g).ker ≤ x)
    (hd : s.sp a b C ((A.map C g).push x) ⊓
      s.sp a b C ((A.map C g).push (A.map B f).ker) = ⊥) :
    ((v.reduce a b).map f).push (s.sp a b A x) = s.sp a b B ((A.map B f).push x) := by
  have key : s.sp a b A x ⊓ s.sp a b A (A.map B f).ker ≤ s.sp a b A (A.map C g).ker := by
    rw [ker s a b A C hg, ← Mor.pull_bot ((v.reduce a b).map g), ← Mor.push_le_iff]
    apply le_trans _ hd.le
    apply le_inf
    · exact le_trans (Mor.push_mono _ inf_le_left) (s.push_sp_le _ _ A C _ le_rfl)
    · exact le_trans (Mor.push_mono _ inf_le_right) (s.push_sp_le _ _ A C _ le_rfl)
  have e := (push_iff s a b A B hf (A.map C g).ker).mp
    (push_clear s a b A B hA hB f hk)
  let m := s.sp_mono a b A
  rw [push_iff _ _ _ _ _ hf]
  refine le_antisymm (le_inf (m inf_le_left) (m inf_le_right)) ?_
  exact (le_inf key inf_le_right).trans (e.ge.trans (m (inf_le_inf hle le_rfl)))

end Sp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
