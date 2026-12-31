module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Radix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Koszul sequences
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem short_rows {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z}
    (m : f.Monic) (e : g.Epic) (z : f ≫ₐ g = 0)
    (r : R.rk Y = R.rk X + R.rk Z) (d : R.deg Y = R.deg X + R.deg Z) :
    ShortExactA f g := by
  have i : IsoA f.range.obj X := f.range.incl_monic.iso m f.range.range_incl
  have s : ShortExactA g.ker.incl g := ⟨g.ker.incl_monic, g.exact_ker, e⟩
  refine ⟨m, ExactA.iff_range.mpr (R.eq_of_le_of_deg (Mor.range_le_ker_iff.mpr z) ?_ ?_), e⟩
  · rw [R.rk_iso i]; exact add_right_cancel (r.symm.trans (R.rk_exact s))
  · rw [R.deg_iso i]; exact (add_right_cancel (d.symm.trans (R.deg_exact s))).ge

namespace Radix
variable (r : R.Radix)

theorem step_seq {a b c : ℝ} (h : a ≤ b) (g : b ≤ c) :
    r.step a b ≫ₐ r.step b c = r.step a c := by
  apply (r.v.lineBundle a).map_injective (r.v.lineBundle c)
  rw [Bundle.map_seq _ (r.v.lineBundle b), r.map_step h, r.map_step g,
    r.map_step (h.trans g), ← r.add, add_comm, sub_add_sub_cancel]

theorem epic_cross {a b c d : ℝ}
    (ab : a ≤ b) (ac : a ≤ c) (bd : b ≤ d) (cd : c ≤ d) :
    (bip.desc (r.v.step b d) (r.step c d)).Epic := by
  apply Mor.Epic.of_seq (f := bip.desc (r.v.step a b ≫ₐ bip.inl) (r.step a c ≫ₐ bip.inr))
  have eq : bip.desc (r.v.step a b ≫ₐ bip.inl) (r.step a c ≫ₐ bip.inr)
      ≫ₐ bip.desc (r.v.step b d) (r.step c d) =
      bip.desc (r.v.step a d) (r.step a d) :=
    bip.ext_out (by simp [r.v.step_seq_step ab bd]) (by simp [r.step_seq ac cd])
  exact eq.symm ▸ r.epic_step (ab.trans bd)

theorem koszul {a b c d : ℝ}
    (ab : a ≤ b) (ac : a ≤ c) (eq : b+c = a+d) :
    ShortExactA (bip.lift (-r.step a b) (r.v.step a c)) (bip.desc (r.v.step b d) (r.step c d)) := by
  have bd : b ≤ d := by linarith
  have cd : c ≤ d := by linarith
  refine short_rows ?_ (r.epic_cross ab ac bd cd) ?_ ?_ ?_
  · apply Mor.Monic.of_seq (g := bip.snd)
    rw [bip.lift_snd]
    exact r.v.step_monic ac
  · rw [bip.lift_desc, Mor.neg_seq, neg_add_eq_zero]
    apply (r.v.lineBundle a).map_injective (r.v.lineBundle d)
    rw [Bundle.map_seq _ (r.v.lineBundle b), Bundle.map_seq _ (r.v.lineBundle c),
      r.map_step ab, r.map_step cd, r.v.map_step bd, r.v.map_step ac, Mor.aid_seq, Mor.seq_aid,
      show b - a = d - c by linarith]
  · simp [l]
  · simp [l,eq]

end Radix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
