module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Teleport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric

/-!
# Laws for external products

Independence of scores in different registers, and the formula for the
inner product, hence the metric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat H MeasureTheory

variable {A : Arith} {X Y : A.C}

@[simp] theorem law_slideIso (f : Score (Cut X)) (e : X ≅ Y) :
    (e ▶ₛ f).law = f.law := by
  apply ext_real_Ici
  intro a
  rw [law_Ici, level_slideIso, law_Ici]
  rw [size_pushCut, pullCut_bot_of_mono, inf_bot_eq, size_bot, sub_zero]

section
variable (f g : Score (Cut X)) (e : X ≅ Y)

@[simp] theorem pair_slideIso : (e ▶ₛ f).pair (e ▶ₛ g) = f.pair g := by
  apply ext_real_rect
  intro a b
  rw [pair_rect, pair_rect, level_slideIso, level_slideIso, ← pushCut_inf, size_pushCut,
    pullCut_bot_of_mono, inf_bot_eq, size_bot, sub_zero]

@[simp] theorem inner_slideIso : (e ▶ₛ f).inner (e ▶ₛ g) = f.inner g := by simp [inner]
@[simp] theorem d₂_slideIso : (e ▶ₛ f).d₂ (e ▶ₛ g) = f.d₂ g := by simp [d₂]
@[simp] theorem trace_slideIso : (e ▶ₛ f).trace = f.trace := by simp [trace]

@[simp] theorem d₁_slideIso : (e ▶ₛ f).d₁ (e ▶ₛ g) = f.d₁ g := by
  simp only [d₁, level_slideIso, (isometry_pushCut e.hom).dist_eq]

theorem L1.slideIso {f : Score (Cut X)} (h : f.L1) (e : X ≅ Y) :
    (e ▶ₛ f).L1 := by simpa only [L1, law_slideIso] using h

theorem L2.slideIso {f : Score (Cut X)} (h : f.L2) (e : X ≅ Y) :
    (e ▶ₛ f).L2 := by simpa only [L2, law_slideIso] using h

theorem Bounded.slideIso {f : Score (Cut X)} (h : f.Bounded) (e : X ≅ Y) :
    (e ▶ₛ f).Bounded :=
  h.map _

end

section
variable (f g : Score (Cut X)) (Y : A.C)

theorem law_leftCy : (f.leftCy Y).law = (mass Y).toNNReal • f.law := by
  apply ext_real_Ici
  intro a
  rw [measureReal_nnreal_smul_apply, law_Ici, law_Ici, Real.coe_toNNReal _ (mass_nonneg _),
    level_leftCy, size_tensorCut, size_cut_top, mul_comm]

theorem pair_leftCy : (f.leftCy Y).pair (g.leftCy Y) = (mass Y).toNNReal • f.pair g := by
  apply ext_real_rect
  intro a b
  rw [measureReal_nnreal_smul_apply, pair_rect, pair_rect, Real.coe_toNNReal _ (mass_nonneg _),
    level_leftCy, level_leftCy, ← inf_tensorCut, size_tensorCut, size_cut_top, mul_comm]

theorem trace_leftCy : (f.leftCy Y).trace = mass Y * f.trace := by
  rw [trace, trace, law_leftCy, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mass_nonneg _)]

theorem inner_leftCy : (f.leftCy Y).inner (g.leftCy Y) = mass Y * f.inner g := by
  rw [inner, inner, pair_leftCy, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mass_nonneg _)]

theorem d₂_leftCy : (f.leftCy Y).d₂ (g.leftCy Y) = √(mass Y) * f.d₂ g := by
  rw [d₂, d₂, pair_leftCy, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mass_nonneg _), Real.sqrt_mul (mass_nonneg _)]

theorem d₁_leftCy : (f.leftCy Y).d₁ (g.leftCy Y) = mass Y * f.d₁ g := by
  simp only [d₁, level_leftCy, dist_tensorCut_right, size_cut_top, integral_mul_const]
  rw [mul_comm]

variable {f} {Y}

theorem L1.leftCy (h : f.L1) (Y : A.C) : (f.leftCy Y).L1 := by
  rw [L1, law_leftCy]
  exact Integrable.smul_measure_nnreal h

theorem L2.leftCy (h : f.L2) (Y : A.C) : (f.leftCy Y).L2 := by
  rw [L2, law_leftCy]
  exact MemLp.smul_measure h (ENNReal.coe_ne_top)

theorem Bounded.leftCy (h : f.Bounded) (Y : A.C) : (f.leftCy Y).Bounded :=
  h.map _

end

section
variable (f g : Score (Cut X)) (Y : A.C)

theorem law_rightCy : (f.rightCy Y).law = (mass Y).toNNReal • f.law := by
  apply ext_real_Ici
  intro a
  rw [measureReal_nnreal_smul_apply, law_Ici, law_Ici, Real.coe_toNNReal _ (mass_nonneg _),
    level_rightCy, size_tensorCut, size_cut_top]

theorem pair_rightCy : (f.rightCy Y).pair (g.rightCy Y) = (mass Y).toNNReal • f.pair g := by
  apply ext_real_rect
  intro a b
  rw [measureReal_nnreal_smul_apply, pair_rect, pair_rect, Real.coe_toNNReal _ (mass_nonneg _),
    level_rightCy, level_rightCy, ← tensorCut_inf, size_tensorCut, size_cut_top]

theorem trace_rightCy : (f.rightCy Y).trace = mass Y * f.trace := by
  rw [trace, trace, law_rightCy, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mass_nonneg _)]

theorem inner_rightCy : (f.rightCy Y).inner (g.rightCy Y) = mass Y * f.inner g := by
  rw [inner, inner, pair_rightCy, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mass_nonneg _)]

theorem d₂_rightCy : (f.rightCy Y).d₂ (g.rightCy Y) = √(mass Y) * f.d₂ g := by
  rw [d₂, d₂, pair_rightCy, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mass_nonneg _), Real.sqrt_mul (mass_nonneg _)]

theorem d₁_rightCy : (f.rightCy Y).d₁ (g.rightCy Y) = mass Y * f.d₁ g := by
  simp only [d₁, level_rightCy, dist_tensorCut_left, size_cut_top, integral_const_mul]

variable {f} {Y}

theorem L1.rightCy (h : f.L1) (Y : A.C) : (f.rightCy Y).L1 := by
  rw [L1, law_rightCy]
  exact Integrable.smul_measure_nnreal h

theorem L2.rightCy (h : f.L2) (Y : A.C) : (f.rightCy Y).L2 := by
  rw [L2, law_rightCy]
  exact MemLp.smul_measure h (ENNReal.coe_ne_top)

theorem Bounded.rightCy (h : f.Bounded) (Y : A.C) : (f.rightCy Y).Bounded :=
  h.map _

end

theorem pair_leftCy_rightCy (f : Score (Cut X)) (g : Score (Cut Y)) :
    (f.leftCy Y).pair (g.rightCy X) = f.law.prod g.law := by
  apply ext_real_rect
  intro a b
  rw [pair_rect, level_leftCy, level_rightCy, ← tensorCut_eq_inf, size_tensorCut,
    ← law_Ici, ← law_Ici]
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]

theorem inner_leftCy_rightCy (f : Score (Cut X)) (g : Score (Cut Y)) :
    (f.leftCy Y).inner (g.rightCy X) = f.trace * g.trace := by
  rw [inner, pair_leftCy_rightCy]
  exact integral_prod_mul id id

theorem law_boxtimes (f : Score (Cut X)) (g : Score (Cut Y)) :
    (f ⊠ₛ g).law = (f.law.prod g.law).map (fun z => z.1 + z.2) := by
  rw [boxtimes, law_add, pair_leftCy_rightCy]

variable {f f' : Score (Cut X)} {g g' : Score (Cut Y)}

theorem L1.boxtimes (hf : f.L1) (hg : g.L1) : (f ⊠ₛ g).L1 :=
  (hf.leftCy _).add (hg.rightCy _)

theorem L2.boxtimes (hf : f.L2) (hg : g.L2) : (f ⊠ₛ g).L2 :=
  (hf.leftCy _).add (hg.rightCy _)

theorem Bounded.boxtimes (hf : f.Bounded) (hg : g.Bounded) : (f ⊠ₛ g).Bounded :=
  (hf.leftCy _).add (hg.rightCy _)

theorem trace_boxtimes (hf : f.L1) (hg : g.L1) :
    (f ⊠ₛ g).trace = mass Y * f.trace + mass X * g.trace := by
  rw [boxtimes, trace_add (hf.leftCy _) (hg.rightCy _), trace_leftCy, trace_rightCy]

theorem inner_boxtimes_self (hf : f.L2) (hg : g.L2) :
    (f ⊠ₛ g).inner (f ⊠ₛ g) = mass Y * f.inner f + mass X * g.inner g + 2 * f.trace * g.trace := by
  rw [boxtimes, inner_add_self (hf.leftCy _) (hg.rightCy _), inner_leftCy, inner_rightCy,
    inner_leftCy_rightCy, mul_assoc]

theorem inner_boxtimes (hf : f.L2) (hg : g.L2) (hf' : f'.L2) (hg' : g'.L2) :
    (f ⊠ₛ g).inner (f' ⊠ₛ g') =
      mass Y * f.inner f' + mass X * g.inner g' + f.trace * g'.trace + f'.trace * g.trace := by
  have h := inner_add_self (hf.boxtimes hg) (hf'.boxtimes hg')
  rw [inner_boxtimes_self hf hg, inner_boxtimes_self hf' hg', ← boxtimes_add_add,
    inner_boxtimes_self (hf.add hf') (hg.add hg'), inner_add_self hf hf', inner_add_self hg hg',
    trace_add hf.l1 hf'.l1, trace_add hg.l1 hg'.l1] at h
  linear_combination -h/2

theorem d₂_boxtimes_sq (hf : f.L2) (hg : g.L2) (hf' : f'.L2) (hg' : g'.L2) :
    (f ⊠ₛ g).d₂ (f' ⊠ₛ g') ^ 2 =
      mass Y * f.d₂ f' ^ 2 + mass X * g.d₂ g' ^ 2 +
      2 * (f.trace - f'.trace) * (g.trace - g'.trace) := by
  rw [d₂_sq_inner (hf.boxtimes hg) (hf'.boxtimes hg'), d₂_sq_inner hf hf', d₂_sq_inner hg hg']
  rw [inner_boxtimes_self hf hg, inner_boxtimes_self hf' hg', inner_boxtimes hf hg hf' hg']
  ring

theorem d₁_boxtimes_le (hf : f.L1) (hg : g.L1) (hf' : f'.L1) (hg' : g'.L1) :
    (f ⊠ₛ g).d₁ (f' ⊠ₛ g') ≤ mass Y * f.d₁ f' + mass X * g.d₁ g' := by
  apply (d₁_triangle (hf.boxtimes hg) (hf'.boxtimes hg) (hf'.boxtimes hg')).trans
  rw [← d₁_leftCy, ← d₁_rightCy]
  apply add_le_add (d₁_add (hf.leftCy _) (hf'.leftCy _) (hg.rightCy _))
  unfold boxtimes
  rw [add_comm, add_comm (f'.leftCy Y)]
  exact d₁_add (hg.rightCy _) (hg'.rightCy _) (hf'.leftCy _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
