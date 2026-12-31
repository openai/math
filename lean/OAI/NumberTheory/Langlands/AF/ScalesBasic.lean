module

public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Exact functors scaling length: subobjects and rank
-/

public section

namespace OAI.NumberTheory.Langlands.AF

variable {C D E : Ac}
  [Abel C] [Measured C] [Abel D] [Measured D] [Abel E] [Measured E]
  {F F' : AF C D} {G : AF D E} {X Y : C} {r s : ℝ}

namespace Scales

theorem of_iso (h : F.Scales r) (e : AI F F') : F'.Scales r :=
  ⟨h.exact.of_iso e, fun X => ((len D).iso (e.app X)).symm.trans (h.len_mul X), h.nonneg⟩

theorem sb_mul (h : F.Scales r) (S : Sb X) :
    (len D).sb (F.sub S) = r * (len C).sb S :=
  ((len D).rk_monic (h.exact.map_monic S.incl_monic)).trans (h.len_mul _)

theorem rk_mul (h : F.Scales r) (f : Mor X Y) :
    (len D).rk (F.map f) = r * (len C).rk f := by
  rw [Length.rk, ← h.exact.sub_range]
  exact h.sb_mul _

theorem sbDist_mul (h : F.Scales r) (S T : Sb X) :
    (len D).sbDist (F.sub S) (F.sub T) = r * (len C).sbDist S T := by
  rw [Length.sbDist, ← h.exact.sub_sup, ← h.exact.sub_inf, h.sb_mul, h.sb_mul, ← mul_sub]
  rfl

theorem sb_eq (h : F.Scales 1) (S : Sb X) :
    (len D).sb (F.sub S) = (len C).sb S := (h.sb_mul _).trans (one_mul _)

theorem rk_eq (h : F.Scales 1) (f : Mor X Y) :
    (len D).rk (F.map f) = (len C).rk f := (h.rk_mul _).trans (one_mul _)

theorem sbDist_eq (h : F.Scales 1) (S T : Sb X) :
    (len D).sbDist (F.sub S) (F.sub T) = (len C).sbDist S T :=
  (h.sbDist_mul _ _).trans (one_mul _)

theorem faithful (h : F.Scales r) (hr : 0 < r) : F.Faithful := by
  rw [h.exact.faithful_iff]
  intro X hx
  have e := (len D).isZero hx
  rw [h.len_mul, mul_eq_zero] at e
  exact len_faithful C X (e.resolve_left hr.ne')

theorem faithful_one (h : F.Scales 1) : F.Faithful := h.faithful zero_lt_one

theorem of_seq (h : (F.seq G).Scales (r*s)) (k : G.Scales s) (hs : 0 < s) : F.Scales r where
  exact := h.exact.of_seq (k.faithful hs)
  len_mul X := by
    apply mul_left_cancel₀ hs.ne'
    rw [← k.len_mul, ← mul_assoc, mul_comm s r]
    exact h.len_mul X
  nonneg := nonneg_of_mul_nonneg_left h.nonneg hs

theorem of_seq_one (h : (F.seq G).Scales r) (k : G.Scales 1) : F.Scales r :=
  of_seq (by rwa [mul_one]) k zero_lt_one

end Scales

theorem scales_iff_rk (hr : 0 ≤ r) :
    F.Scales r ↔ ∀ ⦃X Y : C⦄ (f : Mor X Y), (len D).rk (F.map f) = r * (len C).rk f := by
  refine ⟨fun h _ _ => h.rk_mul, fun h => ?_⟩
  have hl (X) : len D (F X) = r * len C X := by
    simpa only [map_aid, Length.rk_aid] using h (aid X)
  refine ⟨exact_iff.mpr ?_, hl, hr⟩
  intro X Y Z f g e
  rw [(len_faithful D).exact_iff, h, h, ← mul_add, (len C).rk_add e, hl,
    ← map_seq, e.seq_eq_zero, map_zero]
  exact ⟨rfl, rfl⟩

theorem scales_one_iff_rk :
    F.Scales 1 ↔ ∀ ⦃X Y : C⦄ (f : Mor X Y), (len D).rk (F.map f) = (len C).rk f := by
  rw [scales_iff_rk zero_le_one]
  simp only [one_mul]

end OAI.NumberTheory.Langlands.AF
