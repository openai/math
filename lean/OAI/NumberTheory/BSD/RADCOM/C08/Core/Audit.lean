module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Observation
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.ST.Germ

/-!
# Discrepancy audit

The scaled discrepancy observable has integral bounded by the degree
surplus (for regular inputs), by the defect sum bound. We deduce
discrepancy vanishing on fixed and cheap pairs. Conversely apply the
germ integral criterion to read lower bounds on the degree surplus
from discrepancy estimates.
-/

set_option maxHeartbeats 60000

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory

/-- Criterion for a nonnegative observable to have bounded integral. -/
lemma EvalBase.integral_le (B : EvalBase) (f : B.Site → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hi : ∀ p, Integrable (fun ω => f ⟨p,ω⟩) (B.μ p)) {r : ℝ}
    (h : ∀ s : Finset B.good, ∑ p ∈ s, pWeight p * ∫ ω, f ⟨p,ω⟩ ∂(B.μ p) ≤ r) :
    Integrable f B.β ∧ ∫ x, f x ∂B.β ≤ r := by
  have hf : Integrable f B.β := by
    apply B.integrable hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact summable_of_sum_le
      (fun p => mul_nonneg (pWeight_pos _).le (integral_nonneg fun _ => hn _)) h
  exact ⟨hf, le_of_tendsto' (B.hasSum_integral hf) h⟩

namespace Rotation
variable {B : EvalBase} {G : QGroup} {R : Rotation B G}
variable (obs : ℝ → B.Site → ℝ)
    (hn : ∀ n i, 0 ≤ obs n i)
    (hi : ∀ n, Integrable (obs n) B.β)
include hn hi

lemma Germ.tendsto_zero_of_integral (g : R.Germ)
    (h : Tendsto (fun n => ∫ i, obs n i ∂B.β) g.U.toFilter (𝓝 0)) :
    Tendsto (fun i => obs i.1 i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_lt g.z.t
  obtain ⟨b, hb⟩ := exists_gt g.z.t
  apply g.tendsto_zero (a := a) (b := b) ⟨ha,hb⟩
    (.of_forall fun n => (hi n).integrableOn)
  simp only [abs_of_nonneg (hn _ _)]
  exact squeeze_zero (fun n => integral_nonneg (hn n))
    (fun n => setIntegral_le_integral (hi n) (.of_forall (hn n))) h

lemma Haar.integral_lower_of_nonneg (H : R.Haar)
    {r : ℝ} (hb : ∀ n i, obs n i ≤ r)
    {u : Ultrafilter ℝ} (hu : u.toFilter ≤ atTop)
    {f : Z G → ℝ} (hf : Integrable f (kappa G))
    (h : ∀ g : R.Germ, g.U = u → f g.z ≤ limUnder g.u.toFilter (Function.uncurry obs))
    {s : ℝ} (hs : s < ∫ z, f z ∂kappa G) :
    ∀ᶠ n in u.toFilter, s < ∫ i, obs n i ∂B.β := by
  let S (a : ℝ) := (Z.t (G := G)) ⁻¹' Set.Icc (-a) a
  have e : ⋃ a, S a = Set.univ := Set.eq_univ_of_forall fun z =>
    Set.mem_iUnion.mpr ⟨|z.t|, neg_abs_le _, le_abs_self _⟩
  have t := tendsto_setIntegral_of_monotone (s := S)
    (fun _ => measurableSet_Icc.preimage Z.continuous_t.measurable)
    (fun _ _ hab => Set.preimage_mono (Set.Icc_subset_Icc (neg_le_neg hab) hab))
    hf.integrableOn
  rw [e, setIntegral_univ] at t
  obtain ⟨a, ha⟩ := (t.eventually_const_lt hs).exists
  have low := H.integral_lower hu (a := -a) (b := a)
    (.of_forall fun n => (hi n).integrableOn) (C := r)
    (.of_forall fun n i _ => (abs_of_nonneg (hn n i)).trans_le (hb n i))
    hf.integrableOn (fun g le _ => h g (Ultrafilter.eq_of_le le)) s ha
  exact low.mono fun n hl => hl.trans_le (setIntegral_le_integral (hi n) (.of_forall (hn n)))

end Rotation

namespace Rotor
variable {W : Coh} [W.Strict] {G : QGroup} (R : Rotor W G) [R.Law]
variable {b : ℝ} (hb : 0 < b) {A : W.C.Ob} {X Y : W.G.Cut}
include hb

lemma eval_integrable (p) (a : W.Bundle A) {U}
    (h : U ≤ (R.strip p b A).full) :
    Integrable (fun ω => R.eval p ω U) (R.base.μ p) := by
  have m := Law.measurable p ((R.v p).local_red (R.duration_nonneg p hb) A) h
  refine .of_bound m.aestronglyMeasurable (b * W.r A * pWeight p) (.of_forall fun ω => ?_)
  have top := R.strip_local p hb ω A
  rw [Real.norm_eq_abs, abs_of_nonneg ((R.eval p ω).nonneg (top.of_le h)),
    ← (div_eq_iff (pWeight_pos _).ne').mp (R.scaled_strip p hb ω a)]
  exact (R.eval p ω).mono top h

lemma integral_discObs_place (p) (hx : W.Visible A X) (Y : W.G.Cut) :
    Integrable (fun ω => R.discObs ⟨p,ω⟩ b A X Y) (R.base.μ p) ∧
    pWeight p * ∫ ω, R.discObs ⟨p,ω⟩ b A X Y ∂(R.base.μ p) =
      (R.v p).cutDefect (R.duration p b) A.id X Y := by
  have h₁ := R.spec_le p hb hx
  have h₂ : R.spec p b A X ⊓ R.spec p b A Y ≤ (R.strip p b A).full :=
    inf_le_left.trans h₁
  have i₁ := R.eval_integrable hb p hx.bundle h₁
  have i₂ := R.eval_integrable hb p hx.bundle h₂
  have ig := (i₁.sub i₂).div_const (pWeight p)
  simp only [Pi.sub_apply] at ig
  have loc := (R.v p).local_red (R.duration_nonneg p hb) A

  simp only [discObs, dropObs, LocLen.gap]
  refine ⟨(integrable_const _).sub ig, ?_⟩
  rw [integral_sub (integrable_const _) ig, integral_const, probReal_univ, one_smul,
    integral_div, integral_sub i₁ i₂, Law.integral p loc h₁, Law.integral p loc h₂,
    mul_sub, mul_div_cancel₀ _ (pWeight_pos _).ne',
    (R.v p).cutDefect_id (R.duration_nonneg p hb) (R.spec_dom p hx),
    Law.weight p, one_mul]
  congr 1
  rw [duration, ← mul_assoc, mul_comm _ b]

lemma integral_discObs (hx : W.Reg A X) (hy : W.Reg A Y) :
    Integrable (fun i => R.discObs i b A X Y) R.base.β ∧
    ∫ i, R.discObs i b A X Y ∂R.base.β ≤ surplus W A X Y := by
  refine R.base.integral_le _
    (fun i => R.discObs_nonneg hb i hx.visible hy.visible)
    (fun p => (R.integral_discObs_place hb p hx.visible Y).1) fun s => ?_
  rw [Finset.sum_congr rfl (fun p _ => (R.integral_discObs_place hb p hx.visible Y).2),
    surplus, ← W.cutLoss_id hx.le hy.le]
  exact Coh.sum_cutDefect_le s R.v (fun p => R.duration p b)
    (fun _ _ _ _ ne => Law.coprime ne) (fun _ _ => R.duration_nonneg _ hb)
    (show A.id :ₒ A ⟶ A from ⟨rfl, rfl⟩) hx hy

/-! ## Lower bound -/

lemma surplus_lower {u : Ultrafilter ℝ} (hu : u.toFilter ≤ atTop)
    (N : ℕ) (x y : ℕ → ℝ → W.G.Cut)
    (hx : ∀ i < N, ∀ n, W.Reg A (x i n)) (hy : ∀ i < N, ∀ n, W.Reg A (y i n))
    (f : Z G → ℝ) (hf : Integrable f (kappa G))
    (h : ∀ g : R.rotation.Germ, g.U = u →
      f g.z ≤ ∑ i ∈ Finset.range N, R.disc g b A (x i) (y i))
    (s : ℝ) (hs : s < ∫ z, f z ∂kappa G) :
    ∀ᶠ n in u.toFilter, s < ∑ i ∈ Finset.range N, surplus W A (x i n) (y i n) := by
  simp only [← Finset.mem_range] at hx hy
  let obs n (j : R.base.Site) := ∑ i ∈ Finset.range N, R.discObs j b A (x i n) (y i n)
  have hn n j : 0 ≤ obs n j :=
    Finset.sum_nonneg fun i hi => R.discObs_nonneg hb j (hx i hi n).visible (hy i hi n).visible
  have hb' n j : obs n j ≤ ∑ _i ∈ Finset.range N, b * W.r A :=
    Finset.sum_le_sum fun i hi => R.discObs_le hb j (hx i hi n).visible _
  have hi n i e := R.integral_discObs hb (hx i e n) (hy i e n)
  have hint n : Integrable (obs n) R.base.β :=
    integrable_finsetSum _ fun i e => (hi n i e).1

  have hl (g : R.rotation.Germ) (e : g.U = u) :
      f g.z ≤ limUnder g.u.toFilter (Function.uncurry obs) := by
    have t : Tendsto (Function.uncurry obs) g.u.toFilter
        (𝓝 (∑ i ∈ Finset.range N, R.disc g b A (x i) (y i))) :=
      tendsto_finsetSum _ fun i m =>
        R.tendsto_discObs hb g (fun n => (hx i m n).visible) (fun n => (hy i m n).visible)
    exact (h g e).trans_eq t.limUnder_eq.symm
  filter_upwards [Law.haar.integral_lower_of_nonneg obs hn hint hb' hu hf hl hs] with n low
  refine low.trans_le ?_
  unfold obs
  rw [integral_finsetSum _ (fun i e => (hi n i e).1)]
  exact Finset.sum_le_sum fun i e => (hi n i e).2

/-! ## Vanishing -/

lemma disc_fixed_regular (g : R.rotation.Germ) (hx : W.Reg A X) (hy : W.Reg A Y) :
    R.disc g b A (fun _ => X) (fun _ => Y) = 0 :=
  tendsto_nhds_unique (R.tendsto_discObs hb g hx.visible.seq hy.visible.seq)
    (g.tendsto_zero_fixed (R.integral_discObs hb hx hy).1)

lemma disc_fixed [R.Atlas] (g : R.rotation.Germ) (hx : W.Visible A X) (hy : W.Visible A Y) :
    R.disc g b A (fun _ => X) (fun _ => Y) = 0 := by
  obtain ⟨v, hv, tv⟩ := hx.approx
  obtain ⟨w, hw, tw⟩ := hy.approx
  apply tendsto_nhds_unique (Atlas.tendsto_disc_const g hb
    (fun i => (hv i).visible) (fun i => (hw i).visible) hx hy tv tw)

  exact tendsto_const_nhds.congr fun i => (R.disc_fixed_regular hb g (hv i) (hw i)).symm

lemma disc_cost_zero (g : R.rotation.Germ) (a : W.Neutral A)
    {x y : ℝ → W.G.Cut}
    (hx : ∀ n, W.Reg A (x n)) (hy : ∀ n, W.Reg A (y n))
    (dx : Tendsto (fun n => W.deg A (x n)) g.U.toFilter (𝓝 0))
    (dy : Tendsto (fun n => W.deg A (y n)) g.U.toFilter (𝓝 0)) :
    R.disc g b A x y = 0 := by
  let obs n j := R.discObs j b A (x n) (y n)
  have hn n j : 0 ≤ obs n j :=
    R.discObs_nonneg hb j (hx n).visible (hy n).visible
  have hi n := R.integral_discObs hb (hx n) (hy n)
  apply tendsto_nhds_unique (R.tendsto_discObs hb g
    (fun n => (hx n).visible) (fun n => (hy n).visible))
  apply g.tendsto_zero_of_integral obs hn (fun n => (hi n).1)
  have h n : ∫ j, obs n j ∂R.base.β ≤ 0 - W.deg A (x n) - W.deg A (y n) :=
    (hi n).2.trans (sub_le_sub_right
      (sub_le_sub_right
        (add_nonpos (a.le ((hx n).inf (hy n))) (a.le ((hx n).sup (hy n)))) _) _)
  exact squeeze_zero (fun n => integral_nonneg (hn n)) h
    (by simpa using ((tendsto_const_nhds (x := (0:ℝ))).sub dx).sub dy)

lemma disc_cheap_zero [R.Atlas] [W.Metric] (g : R.rotation.Germ) (a : W.Neutral A)
    {x y : ℝ → W.G.Cut}
    (hx : W.VisibleSeq A x) (hy : W.VisibleSeq A y)
    (cx : W.Cheap A g.U x) (cy : W.Cheap A g.U y) :
    R.disc g b A x y = 0 := by
  obtain ⟨x', hx', tx, dx⟩ := cx.approx a
  obtain ⟨y', hy', ty, dy⟩ := cy.approx a
  exact (Atlas.disc_eq_of_close g hb hx hy
    (fun n => (hx' n).visible) (fun n => (hy' n).visible) tx ty).trans
    (R.disc_cost_zero hb g a hx' hy' dx dy)

end Rotor

public theorem Rotor.audit_task : C08.CoreTasks.Audit :=
  fun _ _ _ R _ _ => {
    disc_const := fun g {_ _ _ _} hb => R.disc_fixed hb g
    disc_cheap := fun g {_ _ _ _} hb a => R.disc_cheap_zero hb g a
    lower := fun {_ _} N {_} x y hb hu => R.surplus_lower hb hu N x y
  }

end OAI.NumberTheory.BSD.RADCOM
