module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Market.MarketSlope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Asymptotic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Law.InterpolationAPI

/-!
# Cancelling gives restriction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

variable {N : Profile G → ℝ → ℝ → ℝ} {t : Table G} {f g k : Profile G}

lemma cancel (m : Market N) (h : Bound N f g t)
    (hp : Pays N f g t) (hf : intercept N f ≠ ∞) (hg : intercept N g ≠ ∞)
    (hk : k.Jordan) {x y : ℝ} (hw : Wide N k x y) :
    (∫⁻ z, intercept N (f + g.zoom z⁻¹) * ENNReal.ofReal (k z) ∂kappa G) ≤
      ENNReal.ofReal y * intercept N f + ENNReal.ofReal x * intercept N g := by
  let p := f.moment + g.moment
  have p0 : 0 ≤ p := add_nonneg f.moment_nonneg g.moment_nonneg
  let P : ℝ≥0 := ⟨p,p0⟩
  let X : ℝ≥0 := ⟨x,hw.left.le⟩
  let Y : ℝ≥0 := ⟨y,hw.right.le⟩
  let j : Profile G := P • (X • k + Y • k.weight 1)
  have jm : j.mass = p*(x*k.mass + y*k.moment) := by
    dsimp only [j]
    rw [Profile.mass_smul, Profile.mass_add, Profile.mass_smul, Profile.mass_smul,
      k.moment_eq_mass_weight]
    rfl
  rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_toReal hg,
      ← ENNReal.ofReal_mul hw.right.le, ← ENNReal.ofReal_mul hw.left.le]
  have py := mul_nonneg hw.right.le (ENNReal.toReal_nonneg (a := intercept N f))
  have px := mul_nonneg hw.left.le (ENNReal.toReal_nonneg (a := intercept N g))
  rw [← ENNReal.ofReal_add py px]
  by_contra! ht
  obtain ⟨b,b0,hb,gain⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
  have lower := hp 0 (lt_add_of_pos_right _ hw.left) (lt_add_of_pos_right _ hw.right) hk
    (b + j.mass) (by
      rw [ENNReal.ofReal_add b0 j.mass_nonneg]
      refine (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top gain).trans_le ?_
      rw [show ENNReal.ofReal j.mass = _ from ofReal_integral_eq_lintegral_ofReal j.integrable
        (Eventually.of_forall j.nonneg)]
      refine (le_lintegral_add _ _).trans (lintegral_mono fun z => ?_)
      rw [bill,add_sub_cancel_left,add_sub_cancel_left,add_mul]
      have ew : j z = p * (x + scale z * y) * k z := by
        simp only [j,Profile.smul_apply,Profile.add_apply,k.weight_apply,one_mul]
        change p * (x*k z + y*(scale z * k z)) = _
        ring
      rw [ew, ENNReal.ofReal_mul' (k.nonneg _)])
  have lim := (((m.tendsto_zero hk hw.left hw.right).const_mul p).add_const
    (y*(intercept N f).toReal)).add_const (x*(intercept N g).toReal)
  rw [← jm] at lim
  apply hb.not_ge
  apply ENNReal.ofReal_le_ofReal
  suffices b + j.mass ≤ j.mass + y*(intercept N f).toReal + x*(intercept N g).toReal by
    linear_combination this
  apply ge_of_tendsto lim
  filter_upwards [lower, Ioc_mem_nhdsGT zero_lt_one] with r paid hr
  have hr0 : (0:ℝ) < r := hr.1
  have hr1 : (r:ℝ) ≤ 1 := hr.2
  have rx := mul_pos hr0 hw.left
  have ry := mul_pos hr0 hw.right
  have wr : Wide N (r • k) (r*x) (r*y) := by
    refine ⟨rx,ry, ?_⟩
    rw [m.smul, mul_mul_mul_comm, ← sq]
    exact mul_lt_mul_of_pos_left hw.lt (by positivity)
  have up := h hf hg 0 (d := f.mass+x) (e := g.mass+y) wr
    (by rw [add_sub_cancel_left]; exact mul_le_of_le_one_left hw.left.le hr1)
    (by rw [add_sub_cancel_left]; exact mul_le_of_le_one_left hw.right.le hr1)
  rw [add_sub_cancel_left,add_sub_cancel_left] at up
  have nn := mul_nonneg p0 (m.nonneg (r • k) x y)
  have nn' := add_nonneg (add_nonneg nn (mul_nonneg ry.le
    (ENNReal.toReal_nonneg (a := intercept N f)))) (mul_nonneg rx.le
      (ENNReal.toReal_nonneg (a := intercept N g)))
  have result := (ENNReal.ofReal_le_ofReal_iff nn').mp (paid.trans up)
  apply le_of_mul_le_mul_right _ hr0
  rw [add_mul, add_mul, add_mul, mul_assoc p, div_mul_cancel₀ _ hr0.ne']
  linear_combination result

lemma restriction (m : Market N)
    (h : ∀ f g : Profile G, f.Jordan → g.Jordan →
      ∃ t, Bound N f g t ∧ Pays N f g t) :
    Law.Restriction (intercept N) := by
  intro k hk a b ha hb hcost f g hf hg h'f h'g
  obtain ⟨_,hb₀,hp⟩ := h f g hf hg
  apply cancel m hb₀ hp h'f h'g hk
  exact wide_of_intercept (lt_add_of_pos_right _ ha) (lt_add_of_pos_right _ hb)
    (by simpa using hcost)

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
