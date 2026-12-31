module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Prize
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.CutMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrizeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GlowGap
import OAI.NumberTheory.Langlands.CutPays
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.WindowPays
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! # Total reference fees -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    [LMS.CompletionTheory.{0}]
    {ι : Type*} {v : ι → M.S.Place}

/-- Families of local points. Usually finite support; we sum over finite subsets. -/
abbrev Locals (v : ι → M.S.Place) :=
  ∀ i, (v i).system (M.hub.row M.quality.pos)

variable (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]

def totalMargin (I : Finset ι) (Z : M.Locals v) (X : Cut M.space) : ℝ :=
  ∑ i ∈ I, (v i).weight * M.margin (s i) (Z i) X

variable [LMS.JTheory.{0}]

@[simp] theorem totalMargin_axis (I : Finset ι) (Z : M.Locals v) (K : Finset Key) :
    M.totalMargin s I Z (Cut.axis K) = 0 := by
  simp [totalMargin]

theorem totalMargin_prod (I : Finset ι) (Z : M.Locals v) (X Y : Cut M.space) :
    M.totalMargin s I Z (X.prod Y) = M.totalMargin s I Z X + M.totalMargin s I Z Y := by
  simp only [totalMargin, margin_prod, mul_add, Finset.sum_add_distrib]

theorem continuous_totalMargin (I : Finset ι) (X : Cut M.space) :
    Continuous (fun Z => M.totalMargin s I Z X) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((M.continuous_margin (s i) X).comp (continuous_apply i))

private theorem exists_margin_J {v : M.S.Place} (s : Specialization v) [s.Good]
    {z : v.system (M.hub.row M.quality.pos)} (hz : IsScalarBound 0 z) :
    ∃ (l : v.Lat M.hub) (C : ℝ), l.Between (-C) C ∧ M.margin s z = M.J s l := by
  obtain ⟨l,e⟩ := Place.exists_pt_iff _ |>.mpr (hz.shift (-Ranked.rk z))
  obtain ⟨a,b,h⟩ := l.exists_between
  refine ⟨l,max (-a) b,h.widen (neg_le.mp (le_max_left _ _)) (le_max_right ..), ?_⟩
  funext X
  rw [margin_eq, ← e, prize_pt]

theorem totalMargin_lip (I : Finset ι) (Z : M.Locals v)
    (hz : ∀ i, IsScalarBound 0 (Z i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y, |M.totalMargin s I Z X - M.totalMargin s I Z Y| ≤ C * dist X Y := by
  choose l c hl he using fun i => exists_margin_J M (s i) (hz i)
  have hc (i) : 0 ≤ c i := neg_le_self_iff.mp (hl i).le
  refine ⟨_, Finset.sum_nonneg (s := I)
    (fun i _ => mul_nonneg (v i).weight_pos.le (hc i)), fun X Y => ?_⟩
  rw [totalMargin, totalMargin, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (v i).weight_pos, he i, mul_assoc]
  exact mul_le_mul_of_nonneg_left (M.abs_J_sub_le (s i) (hl i) X Y) (v i).weight_pos.le

variable {M}

theorem Realizes.margin_loss {g : M.space.Gauge} (h : M.Realizes g)
    (hv : Pairwise (fun i j => (v i).Coprime (v j)))
    (I : Finset ι) (Z : M.Locals v) (X Y : Cut M.space) :
    g.cut (X ⊔ Y) + g.cut (X ⊓ Y) +
      ENNReal.ofReal (M.totalMargin s I Z X + M.totalMargin s I Z Y -
        (M.totalMargin s I Z (X ⊔ Y) + M.totalMargin s I Z (X ⊓ Y))) ≤
      g.cut X + g.cut Y := by
  have hd : Dense ((Set.univ : Set ι).pi (fun i => {z : (v i).system (M.hub.row M.quality.pos)
      | IsScalarBound 0 z})) :=
    dense_pi _ (fun _ _ => dense_isScalarBound _)
  induction Z using hd.denseRange_val.induction_on
  · exact isClosed_le (continuous_const.add
      (ENNReal.continuous_ofReal.comp (((M.continuous_totalMargin ..).add
          (M.continuous_totalMargin ..)).sub
        ((M.continuous_totalMargin ..).add (M.continuous_totalMargin ..)))))
      continuous_const
  rename_i F
  rcases F with ⟨F,hf⟩
  choose l c hl he using fun i => exists_margin_J M (s i) (show IsScalarBound 0 (F i)
    from hf i (Set.mem_univ _))
  let : ∀ i : I, (s i).Good := fun _ => inferInstance
  have hh := RawPP.Height.Pays.pay_cut (h.window_pays (v := fun i : I => v i)
    (fun _ _ hij => hv (fun e => hij (Subtype.ext e)))
    (fun i => s i) (fun i => -c i) (fun i => c i)) X Y
  refine le_trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) hh
  simp only [totalMargin, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_attach]
  rw [← Finset.attach_eq_univ]
  apply Finset.sum_le_sum
  intro i _
  rw [he i, ← mul_add, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (M.J_bonus (s i) (hl i) X Y))
    (v i).weight_pos.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
