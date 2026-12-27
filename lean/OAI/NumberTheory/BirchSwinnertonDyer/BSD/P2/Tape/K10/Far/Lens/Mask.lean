module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.CutGradeDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] [H.Good A]

namespace Lens

variable {T : Tape A} [T.Good] {w : ℝ} {z : TimeAxis} {F : Level}

abbrev kernel (q : Lens T w z) (p : Profile) (n : ℝ) := block T w p n ⊓ q.k

abbrev image (q : Lens T w z) (p : Profile) (n : ℝ) := cutGrade (q.kernel p n) (block T w p n)

abbrev joining (T : Tape A) (w : ℝ) (z : TimeAxis) (F : Level) :=
  (focus T w z F).curry (atTop (α := ℝ))

omit [Shifts A] [H.Good A] [T.Good] in
lemma fst : Tendsto Prod.fst (joining T w z F) (focus T w z F) :=
  tendsto_fst.mono_left curry_le_prod

omit [Shifts A] [H.Good A] [T.Good] in
lemma negligible {u : ℝ → ℝ} (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun i => u i.2 / i.1.m) (joining T w z F) (𝓝 0) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS =>
    eventually_curry_iff.mpr (Eventually.of_forall fun q => ?_)
  exact (show Tendsto (fun n => u n / q.m) atTop (𝓝 0) by
    simpa using h.div_const q.m).eventually hS

variable {p : Profile} (hp : p.Lsc) (lev : p.AtLevel F) (hw : p.mu < w)
  (fr : Free (block T w p))

include hp lev fr

private lemma charge {ε} (he : 0 < ε) :
    ∀ᶠ q in focus T w z F, ∀ᶠ n in atTop, ∀ Y, Rational Y → q.kernel p n ≤ Y →
      Y ≤ block T w p n →
      cutChi Y (-(z.R * (w - p.mu))) - cutChi (q.kernel p n) (-(z.R * (w - p.mu))) ≤
        cutChi (Y ⊔ q.k) (-(z.R * w)) - cutChi q.k (-(z.R * w)) + ε * q.m := by
  obtain ⟨δ,hδ,h⟩ := shrink z.R (half_pos he)
  filter_upwards [slots_bare T w z hp lev hδ] with q s
  filter_upwards [s _ (mul_pos (half_pos he) q.pos)] with n ⟨d,lo,_,bare⟩ Y hy l u
  have fee : d.fee Y q.k ≤ ε/2 * q.m :=
    (dirDist_mono (d.sp_mono hy.visible (fr.rat n).visible u) le_rfl).trans bare
  have gain := d.excess_le hy q.k_rat
  have eq : Y ⊓ q.k = q.kernel p n :=
    le_antisymm (inf_le_inf_right _ u) (le_inf l inf_le_right)
  have lt : dirDist Y q.k ≤ q.m := by
    rw [dirDist_eq_size_sup_sub, ← q.codim]
    exact sub_le_sub ((size_mono le_top).trans_eq (size_top _)) le_rfl
  have err := mul_le_mul lt h (mul_nonneg hδ.le z.R_pos.le) q.pos.le
  have term := mul_le_mul_of_nonneg_left lo (dirDist_nonneg Y q.k)
  unfold Depth.excess at gain
  unfold cutChi
  rw [eq] at gain
  have sz : size (Y ⊔ q.k) = dirDist Y q.k + size q.k := by
    rw [dirDist_eq_size_sup_sub, sub_add_cancel]
  rw [sz, show size (q.kernel p n) = size Y - dirDist Y q.k by rw [← eq, dirDist, sub_sub_cancel]]
  linarith only [err,term,gain,fee]

private lemma calls :
    Tendsto (fun i => H0 (i.1.image p i.2) (-(z.R * (w-p.mu))) / i.1.m)
      (joining T w z F) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    fun i => hb.trans_le (div_nonneg (H0_nonneg ..) i.1.pos.le), ?_⟩
  intro ε he
  refine eventually_curry_iff.mpr ?_
  filter_upwards [charge (z := z) hp lev fr (half_pos he),
    (deviation_lim T w z F).eventually (gt_mem_nhds (half_pos he))] with q h lt
  filter_upwards [h] with n hn
  have rb := fr.rat n
  have rk : Rational (q.kernel p n) := rb.inf q.k_rat
  obtain ⟨Y,hy⟩ := (show HasRational (q.kernel p n) (block T w p n)
    from ⟨_,rk,le_rfl,inf_le_left⟩).exists_wins (-(z.R * (w - p.mu)))
  refine (div_lt_iff₀ q.pos).mpr ?_
  rw [image,H0_cutGrade rk rb inf_le_left,← hy.value]
  refine (hn Y hy.rational hy.lower hy.upper).trans_lt ?_
  linarith only [H0_glass (q := q) (hy.rational.sup q.k_rat) le_sup_right (-(z.R*w)),
    H0_le_deviation q.glass (z.R*w), (div_lt_iff₀ q.pos).mp lt]

omit lev [H.Good A] in
include hw in
lemma image_size :
    ∀ᶠ i in joining T w z F, mass (i.1.image p i.2) = i.1.m := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [crossing T w z F hp.toBasic hw] with q h
  filter_upwards [h] with n hn
  have e := size_inf_add_size_sup (block T w p n) q.k
  rw [hn,size_top,← mass] at e
  rw [image,mass_cutGrade ((fr.rat n).inf q.k_rat) (fr.rat n) inf_le_left]
  linarith only [q.codim,e]

include hw

lemma budget :
    Tendsto (fun i => (deviation (i.1.image p i.2) (z.R * (w-p.mu)) -
      cutChi (i.1.kernel p i.2) i.1.ξ) / i.1.m) (joining T w z F) (𝓝 0) := by
  have sc := ((((calls (z := z) hp lev fr).const_mul 2).sub (negligible fr.cheap)).sub
    (((ratio T w z F).comp fst).mul_const (w-p.mu))).add
    (((tendsto_ξ T w z F).comp fst).add_const (z.R * (w-p.mu)))
  rw [show 2 * (0:ℝ) - 0 - z.R * (w-p.mu) + (0 + z.R * (w-p.mu)) = 0 by ring] at sc
  refine sc.congr' ?_
  filter_upwards [image_size hp hw fr] with ⟨q,n⟩ h
  dsimp [Function.comp_apply] at h ⊢
  have eq := chi_cutGrade ((fr.rat n).inf q.k_rat) (fr.rat n) inf_le_left q.ξ
  have sz : size (block T w p n) = w - p.mu := by
    rw [block,size_kernel _ _ ((Profile.right_nonneg ..).mpr hp.nonneg),
      Profile.mu_right,posPart_of_nonneg (sub_nonneg.mpr hw.le)]
  change H.chi (q.image p n) q.ξ = _ at eq
  rw [H.chi,h,cutChi,sz] at eq
  rw [deviation,H1,H.chi,h]
  field_simp [q.pos.ne']
  linear_combination eq

end Lens

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
