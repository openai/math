module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-!
# Absolute deviation: basic inequalities

For a bundle `A`, `A.dPlus x` is computed by supremum over subobjects.
Equivalently test all monos into it; dually, `dNeg` via epis out of it.
We derive subadditivity under short exact sequences and additivity
on binary sums.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B C : R.Bundle) {x : ℝ}

/-- Product with mean slope. -/
theorem avg_mul_rank : A.avg * A.rank = A.deg := by
  by_cases h : A.rank = 0
  · have h' : R.rk A.obj = 0 := (R.rank_iso A.iso).trans h
    rw [h, mul_zero]
    exact (R.deg_eq_zero_of (R.rk_eq_zero_bundle.mp h')).symm
  · exact div_mul_cancel₀ _ h

theorem dNeg_avg : A.dNeg A.avg = A.dPlus A.avg := by
  rw [dNeg, avg_mul_rank, sub_self, sub_zero]

theorem dAbs_avg : A.dAbs A.avg = 2 * A.dPlus A.avg := by
  rw [dAbs, dNeg_avg, two_mul]

variable [Coherent R]

theorem tiltSup_nil_eq (x : ℝ) : A.tiltSup [] x = ⨆ U, A.degree.net x U := by
  unfold tiltSup
  simp only [List.map_nil, List.sum_nil, EReal.coe_zero, add_zero]
  rfl

theorem dPlus_eq_profit (x : ℝ) : A.dPlus x = A.degree.profit x := by
  rw [dPlus, tiltSup_nil_eq]; rfl

theorem tiltSup_nil (x : ℝ) : A.tiltSup [] x = A.dPlus x := by
  rw [tiltSup_nil_eq, dPlus_eq_profit, Degree.coe_profit]

theorem dPlus_nonneg (x : ℝ) : 0 ≤ A.dPlus x :=
  (A.dPlus_eq_profit x).symm ▸ A.degree.profit_nonneg x

theorem net_le_dPlus (x : ℝ) (X : A.Cut) :
    A.d X - (x * R.rank X.obj : ℝ) ≤ A.dPlus x := by
  rw [dPlus_eq_profit]; exact A.degree.net_le_profit x X

omit [Coherent R] in
private theorem fiberRank (S : Sb A.obj) : R.rank (A.fiber S).obj = R.rk S.obj := by
  change (len R.G).sb (A.iso.hom.push (R.η.sub S)) = _
  rw [Length.sb_push_monic _ A.iso.hom_monic]
  exact (len R.G).rk_monic ((R.exact S.short).monic)

/-- Test on subobjects. -/
theorem sb_le_dPlus (x : ℝ) (S : Sb A.obj) :
    R.deg S.obj - x * R.rk S.obj ≤ A.dPlus x := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_sub, ← fiberRank]
  refine le_trans ?_ (A.net_le_dPlus _ (A.fiber S))
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add (A.deg_le_d_fiber S) le_rfl

/-- Test on monos. -/
theorem monic_le_dPlus {X : R.C} {f : Mor X A.obj} (hf : f.Monic) (x : ℝ) :
    R.deg X - x * R.rk X ≤ A.dPlus x := by
  let e := f.range.incl_monic.iso hf f.range.range_incl
  rw [← R.deg_iso e, ← R.rk_iso e]
  exact A.sb_le_dPlus _ _

theorem dPlus_le_of_monic {z : ℝ}
    (h : ∀ ⦃X : R.C⦄ (f : Mor X A.obj), f.Monic → R.deg X - x * R.rk X ≤ z) :
    A.dPlus x ≤ z := by
  rw [dPlus_eq_profit]
  refine A.degree.profit_le fun U => ?_
  change A.d U - (x * R.rank U.obj : ℝ) ≤ _
  rw [sub_eq_add_neg]
  refine A.d_add_le fun S e => ?_
  rw [← e, fiberRank, ← sub_eq_add_neg, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact h _ S.incl_monic

theorem epic_le_dNeg {X : R.C} {f : Mor A.obj X} (hf : f.Epic) (x : ℝ) :
    x * R.rk X - R.deg X ≤ A.dNeg x := by
  have he : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, hf⟩
  change _ ≤ A.dPlus x - (R.deg A.obj - x * R.rank A.gen)
  have : R.rk A.obj = R.rank A.gen := R.rank_iso A.iso
  rw [← this, R.rk_exact he, R.deg_exact he]
  linarith [A.sb_le_dPlus x f.ker]

theorem dNeg_le_of_epic {z : ℝ}
    (h : ∀ ⦃X : R.C⦄ (f : Mor A.obj X), f.Epic → x * R.rk X - R.deg X ≤ z) :
    A.dNeg x ≤ z := by
  have : R.rk A.obj = A.rank := R.rank_iso A.iso
  rw [dNeg, ← this, deg, sub_le_iff_le_add]
  refine A.dPlus_le_of_monic fun X f hf => ?_
  have he : ShortExactA f f.range.proj := ⟨hf, f.exact_range, f.range.proj_epic⟩
  rw [R.rk_exact he, R.deg_exact he]
  linarith [h _ f.range.proj_epic]

theorem dNeg_nonneg (x : ℝ) : 0 ≤ A.dNeg x := by
  have : R.rk A.obj = A.rank := R.rank_iso A.iso
  rw [dNeg, deg, ← this]
  exact sub_nonneg.mpr (A.monic_le_dPlus (Mor.IsIso.aid _).monic x)

theorem dPlus_le_dAbs (x : ℝ) : A.dPlus x ≤ A.dAbs x :=
  le_add_of_nonneg_right (A.dNeg_nonneg _)

theorem dNeg_le_dAbs (x : ℝ) : A.dNeg x ≤ A.dAbs x :=
  le_add_of_nonneg_left (A.dPlus_nonneg _)

theorem dAbs_nonneg (x : ℝ) : 0 ≤ A.dAbs x :=
  add_nonneg (A.dPlus_nonneg _) (A.dNeg_nonneg _)

theorem abs_le_dAbs (x : ℝ) : |A.deg - x * A.rank| ≤ A.dAbs x := by
  have hn := A.dNeg_nonneg x
  rw [dNeg] at hn
  rw [dAbs, dNeg]
  exact abs_le.mpr ⟨by linarith [A.dPlus_nonneg x], by linarith⟩

theorem dPlus_antitone : Antitone A.dPlus := by
  intro x y h; rw [dPlus_eq_profit, dPlus_eq_profit]
  exact A.degree.profit_antitone h

theorem dNeg_monotone : Monotone A.dNeg :=
  fun _ _ h => A.dNeg_le_of_epic fun _ _ hf => le_trans
    (sub_le_sub (mul_le_mul_of_nonneg_right h (R.rk_nonneg _)) le_rfl)
    (A.epic_le_dNeg hf _)

theorem dAbs_lipschitz (x y : ℝ) : |A.dAbs x - A.dAbs y| ≤ |x - y| * A.rank := by
  have aux (x y : ℝ) (h : y ≤ x) : |A.dAbs x - A.dAbs y| ≤ (x - y) * A.rank := by
    have hp := A.dPlus_antitone h
    have hn := A.dNeg_monotone h
    rw [dNeg, dNeg] at hn
    rw [dAbs, dAbs, dNeg, dNeg, abs_le]
    constructor <;> linarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact aux x y h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux y x h

theorem dAbs_avg_le (x : ℝ) : A.dAbs A.avg ≤ 2 * A.dAbs x := by
  rw [dAbs_avg]
  rcases le_total x A.avg with h | h
  · gcongr
    exact (A.dPlus_antitone h).trans (A.dPlus_le_dAbs _)
  · rw [← A.dNeg_avg]
    gcongr
    exact (A.dNeg_monotone h).trans (A.dNeg_le_dAbs _)

theorem dPlus_monic {f : Mor A.obj B.obj} (hf : f.Monic) (x : ℝ) :
    A.dPlus x ≤ B.dPlus x :=
  A.dPlus_le_of_monic fun _ _ h => B.monic_le_dPlus (h.seq hf) _

theorem dNeg_epic {f : Mor A.obj B.obj} (hf : f.Epic) (x : ℝ) :
    B.dNeg x ≤ A.dNeg x :=
  B.dNeg_le_of_epic fun _ _ h => A.epic_le_dNeg (hf.seq h) _

theorem dPlus_iso (e : IsoA A.obj B.obj) (x : ℝ) : A.dPlus x = B.dPlus x :=
  le_antisymm (A.dPlus_monic B e.hom_monic x) (B.dPlus_monic A e.inv_monic x)

theorem dNeg_iso (e : IsoA A.obj B.obj) (x : ℝ) : A.dNeg x = B.dNeg x :=
  le_antisymm (B.dNeg_epic A e.inv_epic x) (A.dNeg_epic B e.hom_epic x)

theorem dAbs_iso (e : IsoA A.obj B.obj) (x : ℝ) : A.dAbs x = B.dAbs x := by
  rw [dAbs, dAbs, A.dPlus_iso B e, A.dNeg_iso B e]

theorem dPlus_exact {f : Mor A.obj B.obj} {g : Mor B.obj C.obj} (hf : f.Monic)
    (he : ExactA f g) (x : ℝ) : B.dPlus x ≤ A.dPlus x + C.dPlus x := by
  refine B.dPlus_le_of_monic fun X m hm => ?_
  have hz : ((m ≫ₐ g).ker.incl ≫ₐ m) ≫ₐ g = 0 := by
    rw [Mor.seq_assoc, ← Mor.range_le_ker_iff, Sb.range_incl]
  have h : (he.lift hf _ hz).Monic :=
    Mor.Monic.of_seq (g := f) (by rw [he.lift_seq]; exact (Sb.incl_monic _).seq hm)
  rw [R.deg_exact (m ≫ₐ g).short_factor, R.rk_exact (m ≫ₐ g).short_factor]
  linarith [A.monic_le_dPlus h x, C.sb_le_dPlus x (m ≫ₐ g).range]

theorem dNeg_short {f : Mor A.obj B.obj} {g : Mor B.obj C.obj} (he : ShortExactA f g)
    (x : ℝ) : B.dNeg x ≤ A.dNeg x + C.dNeg x := by
  have e (A : R.Bundle) : A.rank = R.rk A.obj := (R.rank_iso A.iso).symm
  simp only [dNeg, deg, e, R.rk_exact he, R.deg_exact he]
  linarith [A.dPlus_exact B C he.monic he.exact x]

theorem dAbs_short {f : Mor A.obj B.obj} {g : Mor B.obj C.obj} (he : ShortExactA f g)
    (x : ℝ) : B.dAbs x ≤ A.dAbs x + C.dAbs x := by
  rw [dAbs, dAbs, dAbs, add_add_add_comm (A.dPlus x)]
  exact add_le_add (A.dPlus_exact B C he.monic he.exact x) (A.dNeg_short B C he x)

@[simp] theorem dPlus_bip (x : ℝ) : (A.bip B).dPlus x = A.dPlus x + B.dPlus x := by
  have s := bip.short_inl A.obj B.obj
  apply le_antisymm (A.dPlus_exact _ B s.monic s.exact x)
  rw [← le_sub_iff_add_le]
  refine A.dPlus_le_of_monic fun X f hf => ?_
  rw [le_sub_comm]
  refine B.dPlus_le_of_monic fun Y g hg => ?_
  have := (A.bip B).monic_le_dPlus (bip.monic_map hf hg) x
  rw [R.deg_bip, R.rk_bip] at this
  linarith

@[simp] theorem dNeg_bip (x : ℝ) : (A.bip B).dNeg x = A.dNeg x + B.dNeg x := by
  rw [dNeg, dNeg, dNeg, dPlus_bip]
  simp only [deg, rank, bip, R.deg_bip, R.rank_bip]
  ring

@[simp] theorem dAbs_bip (x : ℝ) : (A.bip B).dAbs x = A.dAbs x + B.dAbs x := by
  simp only [dAbs, dPlus_bip, dNeg_bip]
  ring

theorem neutral_iff_dAbs : A.Neutral ↔ A.dAbs 0 = 0 := by
  constructor
  · intro h
    have z : A.dPlus 0 = 0 := by
      apply le_antisymm _ (A.dPlus_nonneg 0)
      rw [dPlus_eq_profit]
      refine A.degree.profit_le fun X => ?_
      simpa only [Degree.net_zero, degree_apply, EReal.coe_zero] using h.nonpos X
    simp [dAbs, dNeg, z, h.deg]
  · intro he
    obtain ⟨hp,hn⟩ := (add_eq_zero_iff_of_nonneg (A.dPlus_nonneg 0)
      (A.dNeg_nonneg 0)).mp he
    refine ⟨by simpa [dNeg, hp] using hn, fun X => ?_⟩
    simpa [hp] using A.net_le_dPlus 0 X

/-- Jensen lower bound, by tensoring a subobject. -/
theorem dPlus_tensor_ge (x : ℝ) :
    B.rank * A.dPlus x ≤ (A.tensor B).dPlus (x + B.avg) := by
  rcases eq_or_lt_of_le (show 0 ≤ B.rank from R.rank_nonneg _) with h | h
  · rw [← h, zero_mul]; exact dPlus_nonneg ..
  rw [← le_div_iff₀' h]
  refine A.dPlus_le_of_monic fun X f hf => ?_
  rw [le_div_iff₀' h]
  have h' : (f ⊗ₐ aid B.obj).Monic := (R.exact_right B.obj).map_monic hf
  apply le_trans _ ((A.tensor B).monic_le_dPlus h' (x + B.avg))
  have e : R.rk B.obj = B.rank := R.rank_iso B.iso
  have d : R.deg B.obj = B.avg * B.rank := B.avg_mul_rank.symm
  rw [R.rk_tensor, R.deg_tensor_right, d, e]
  exact le_of_eq (by ring)

theorem dNeg_tensor_ge (x : ℝ) :
    B.rank * A.dNeg x ≤ (A.tensor B).dNeg (x + B.avg) := by
  have d : (A.tensor B).deg = A.rank * (B.avg * B.rank) + A.deg * B.rank := by
    rw [avg_mul_rank]
    have r (A : R.Bundle) : R.rk A.obj = A.rank := R.rank_iso A.iso
    rw [← r, ← r]; exact R.deg_tensor ..
  have r : (A.tensor B).rank = A.rank * B.rank := R.rank_tensor ..
  rw [dNeg, dNeg, d, r]
  linarith [A.dPlus_tensor_ge B x]

theorem dAbs_tensor_ge (x : ℝ) :
    B.rank * A.dAbs x ≤ (A.tensor B).dAbs (x + B.avg) := by
  rw [dAbs, dAbs, mul_add]
  exact add_le_add (A.dPlus_tensor_ge B x) (A.dNeg_tensor_ge B x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
