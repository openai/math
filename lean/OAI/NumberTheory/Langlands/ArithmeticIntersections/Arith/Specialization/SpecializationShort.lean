module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.AFProd

/-!
# Specialization and exact sequences

On passage to subbundle and quotient, cuts within the corresponding
rational interval specialize compatibly. Also direct sums.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
variable (a b : ℝ) (A B C : R.Bundle)

theorem sp_push_short {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}
    (h : ShortExactA f g) (X : A.Cut) :
    s.sp a b B ((A.map B f).push X) =
      ((v.reduce a b).map f).push (s.sp a b A X) := by
  refine (eq_of_le_of_rk_ge (s.push_sp_le a b A B f le_rfl) ?_).symm
  rw [rk_sp, rk_sb, R.deg_push_of_monic (v.short_reduce a b h).monic, ← rk_sb, rk_sp,
    Sb.rk_eq, Sb.rk_eq, (len R.G).sb_push_monic ((A.monic_map_iff B f).mpr h.monic)]

theorem sp_pull_epic {f : Mor A.obj B.obj} (h : f.Epic) (Y : B.Cut) :
    s.sp a b A ((A.map B f).pull Y) =
      ((v.reduce a b).map f).pull (s.sp a b B Y) := by
  have he := A.epic_map B h
  refine eq_of_le_of_rk_ge (Mor.push_le_iff.mp
    (s.push_sp_le a b A B f (he.push_pull Y).le)) ?_
  let F := v.reduce a b
  have aux (X : B.Cut) :
      rk ((F.map f).pull (s.sp a b B X)) - rk (s.sp a b A ((A.map B f).pull X)) =
        R.deg (F.map f).ker.obj - v.weight * width a b * rk (A.map B f).ker := by
    rw [rk_sp, rk_sb, R.deg_pull_of_epic ((v.reduce_rightExact a b).map_epic h),
      ← rk_sb, ← rk_sb, rk_sp]
    simp only [Sb.rk_eq, Length.sb_pull, he.range, inf_top_eq]
    ring
  rw [← sub_nonpos, aux, ← aux ⊤, sp_top, Mor.pull_top, Mor.pull_top, sp_top, sub_self]

theorem sp_prod_via (X : A.Cut) (Y : B.Cut) :
    ((v.reduce a b).bipIso A.obj B.obj).hom.push (s.sp a b (A.bip B) (X.prod Y))
      = (s.sp a b A X).prod (s.sp a b B Y) := by
  obtain ⟨ha, hb⟩ := Sb.prod_le.mp (show X.prod Y ≤ X.prod Y from le_rfl)
  apply AF.push_bipIso
  · exact s.push_sp_le a b A (A.bip B) bip.inl (by rwa [Bundle.map_inl, Mor.push_le_iff])
  · exact s.push_sp_le a b B (A.bip B) bip.inr (by rwa [Bundle.map_inr, Mor.push_le_iff])
  · exact s.push_sp_le a b (A.bip B) A bip.fst (by simp)
  · exact s.push_sp_le a b (A.bip B) B bip.snd (by simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
