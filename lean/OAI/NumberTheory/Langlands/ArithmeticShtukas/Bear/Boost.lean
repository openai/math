module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Boost.DriveSlip
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Amplification carries recipe kernels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Supply

open scoped Ac

namespace Boost

open Cuisine Filter OrderDual Mask
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

private theorem scale_recovery
    {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF C D} {r} (s : F.Scales r)
    {X : C} {Y : D} {K : Z → Sb X} {L : Z → Sb Y} (e : IsoA (F X) Y)
    {fee : Z → ℝ} (k : Revenue K fee) (l : Revenue L (fun z => r * fee z))
    (h : ∀ z, e.hom.push (F.sub (K z)) ≤ L z) (z) :
    e.hom.push (F.sub (K z)) = L z := by
  obtain ⟨m,n⟩ := (revenue_iff l.mass).mp l
  suffices b : Split (fun z => toDual (e.hom.push (F.sub (K z)))) (fun z => r * fee z) from
    congrFun (n.recovery m.mono h b).symm z
  apply split_iff.mpr
  refine ⟨?_, fun a b => ?_, fun a => ?_⟩
  · rw [k.bot, AF.sub_top, Mor.push_top, Mor.epic_iff_range.mp e.hom_epic]
    rfl
  · rw [k.sup, s.exact.sub_inf, e.hom_monic.push_inf]
    rfl
  · rw [rk_flip]
    apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left (k.bound a) s.nonneg)
    apply add_left_cancel (a := (len D).sb _)
    rw [(len D).sb_add_quot, ← (len D).iso e, s.len_mul,
      (len D).sb_push_monic e.hom_monic, s.sb_mul, ← mul_add, (len C).sb_add_quot]

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
  {E : Battery M} {r : ℝ} (p : Slipstream s v E r)
  {a b : Batch M.N} {k : Slipstream.Via M E a b}

private theorem weight_amp (cut : Slipstream.Recut k) (i) :
    weight M a i * (M.bench i).rank (E i) = weight M b i := by
  obtain ⟨e,h⟩ := cut i
  rw [weight, weight, ← e.sum_comp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨_,d,_⟩ := h j
  rw [← Bench.rank_tensor]
  exact (M.bench i).rank_eq ((M.bench i).F.iso d)

theorem scaleRecipe [Serre.Available.{0}]
    (cut : Slipstream.Recut k) (rich : ∀ i, (v.lamp i).eye.Rich)
    {wide fee} {R : Recipe s.U v.lamp Z} (g : R.Good s wide fee) {x y m c d}
    (w : wide x) (a₀ : Swell M s x a y m c) (b₀ : Swell M s x b y m d)
    (ha hb) (z) :
    (align p k ha hb).hom.push ((drive p).send.sub (R.k x a z)) = R.k x b z := by
  have e : r*c = d := tendsto_nhds_unique ((p.tends.mul a₀.mass).congr fun i => by
    rw [← weight_amp cut i, ← mul_assoc, mul_comm _ (weight M a i)]) b₀.mass
  refine scale_recovery (drive p).send_scales _ (g.earns w a₀) ?_ ?_ z
  · simp_rw [← mul_assoc, e]
    exact g.earns w b₀
  · intro u
    apply le p cut rich
    exact fun f => g.sends w a₀ w b₀ le_rfl (.of_forall fun _ => le_rfl) f u

end Boost
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
