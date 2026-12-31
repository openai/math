module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT

-- internal

/-!
# Convergence of jets

* Algebra of convergent jets `CvJet`, composition via differentiation.
* Secant and inverse principles, given convergence throughout an infinitesimal halo.
* Mean value estimates for gauges.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology
open scoped FastAdditive

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ι κ : Type} [Axes E ι]
  {k l : ℕ∞} {n : ℕ} {x : ℋ E} {x₀ : E}
  {f g : ℋ (E → F)} {f₀ g₀ : E → F}

theorem Cv.clm_apply {L : ℋ (F →L[ℝ] G)} {L₀ : F →L[ℝ] G} {a : ℋ F} {a₀ : F}
    (hL : Cv L L₀) (ha : Cv a a₀) : Cv (L a) (L₀ a₀) :=
  Cv.post (f := fun p => p.1 p.2) (hL.prodMk_nhds ha) (by fun_prop)

namespace CvJet
open scoped EO

theorem lower (hf : CvJet k f x f₀ x₀) (h : l ≤ k) : CvJet l f x f₀ x₀ :=
  ⟨hf.uc.lower h, hf.reg.lower h, fun w hw => hf.cv w (hw.trans h)⟩

theorem congr (hf : CvJet k f x f₀ x₀) (h : Ev (g =ᶠ[𝓝 x] f)) (h₀ : g₀ =ᶠ[𝓝 x₀] f₀) :
    CvJet k g x g₀ x₀ := by
  refine ⟨hf.uc.congr h, hf.reg.congr h₀, fun w hw => ?_⟩
  rw [pds_congr w h₀]
  exact (hf.cv w hw).congr_ev (h.mono fun hi => pds_congr w hi.symm)

theorem sym (hf : CvJet k f x f₀ x₀) : ordinary.Sym k f x (fun _ => 1) 1 := by
  refine ⟨hf.uc, fun w hw _ => ?_⟩
  simpa using (hf.cv w hw).dom

theorem pds (hf : CvJet k f x f₀ x₀) (w : List ι) (hl : l+w.length ≤ k) :
    CvJet l (pds w f) x (pds w f₀) x₀ := by
  refine ⟨hf.uc.pds w hl, hf.reg.pds w hl, fun u hu => ?_⟩
  simp_rw [← pds_append]
  exact hf.cv _ (by rw [List.length_append]; enat_omega)

theorem pd (hf : CvJet k f x f₀ x₀) (i : ι) (hl : l+1 ≤ k) :
    CvJet l (pd i f) x (pd i f₀) x₀ :=
  hf.pds [i] hl

theorem const {a : ℋ F} {a₀ : F} (ha : Cv a a₀) :
    CvJet k (fun _ => a) x (fun _ => a₀) x₀ := by
  refine ⟨UCAt.const a, contDiffAt_const, fun w _ => ?_⟩
  by_cases he : w = []
  · subst w; exact ha
  · simp_rw [pds_const_of_ne_nil w he]; exact cv_const

theorem fixed (hf : CAt k f₀ x₀) (hx : Cv x x₀) : CvJet k f₀ x f₀ x₀ :=
  ⟨fun _ hn => hx.ev (hf.lower hn).ev_nat, hf, fun w hw =>
    hx.post (hf.pds (l := 0) w (by simpa)).continuousAt⟩

theorem id (hx : Cv x x₀) : CvJet k (fun y => y) x (fun y => y) x₀ :=
  fixed contDiffAt_id hx

theorem of_fin (h : ∀ n : ℕ, n ≤ k → CvJet n f x f₀ x₀) : CvJet k f x f₀ x₀ := by
  exact ⟨fun n hn => (h n hn).uc.ev_nat, CAt.of_nat fun n hn => (h n hn).reg,
    fun w hw => (h _ hw).cv w le_rfl⟩

theorem of_zero (hf : UCAt 0 f x) (hr : CAt 0 f₀ x₀) (h : Cv (f x) (f₀ x₀)) :
    CvJet 0 f x f₀ x₀ :=
  ⟨hf, hr, fun w hw => by rw [show w = [] by simpa using hw]; exact h⟩

theorem of_pd (hf : UCAt (k+1) f x) (hr : CAt (k+1) f₀ x₀) (h : Cv (f x) (f₀ x₀))
    (hd : ∀ i, CvJet k (StableAttractors.pd i f) x (StableAttractors.pd i f₀) x₀) : CvJet (k+1) f x f₀ x₀ := by
  refine ⟨hf, hr, fun w hw => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact h
  | append_singleton w i _ =>
    simp_rw [pds_snoc]
    rw [List.length_append, List.length_singleton] at hw
    exact (hd i).cv _ (by enat_omega)

theorem prodMk {g : ℋ (E → G)} {g₀ : E → G}
    (hf : CvJet k f x f₀ x₀) (hg : CvJet k g x g₀ x₀) :
    CvJet k (fun y => (f y, g y)) x (fun y => (f₀ y, g₀ y)) x₀ := by
  refine ⟨hf.uc.prod hg.uc, hf.reg.prodMk hg.reg, fun w hw => ?_⟩
  rw [pds_prod w (hf.reg.lower hw) (hg.reg.lower hw)]
  exact ((hf.cv w hw).prodMk_nhds (hg.cv w hw)).congr' <|
    ((hf.uc _ hw).and (hg.uc _ hw)).mono fun h => (pds_prod w h.1 h.2).symm

theorem pi [Fintype κ] {f : ℋ (E → κ → F)} {f₀ : E → κ → F}
    (hf : ∀ i, CvJet k (fun y => f y i) x (fun y => f₀ y i) x₀) :
    CvJet k f x f₀ x₀ := by
  have hu : UCAt k f x := UCAt.pi fun i => (hf i).uc
  have hr : CAt k f₀ x₀ := contDiffAt_pi.mpr fun i => (hf i).reg
  refine ⟨hu, hr, fun w hw => tendsto_pi_nhds.mpr fun i => ?_⟩
  rw [← pds_apply w (hr.lower hw) i]
  exact ((hf i).cv w hw).congr_ev ((hu _ hw).mono fun h => pds_apply w h i)

theorem map {L : ℋ (F →L[ℝ] G)} {L₀ : F →L[ℝ] G} (hf : CvJet k f x f₀ x₀)
    (hL : Cv L L₀) :
    CvJet k (fun y => L (f y)) x (fun y => L₀ (f₀ y)) x₀ := by
  refine ⟨hf.uc.clm L, hf.reg.clm L₀, fun w hw => ?_⟩
  rw [pds_clm _ _ (hf.reg.lower hw)]
  exact (hL.clm_apply (hf.cv w hw)).congr' <|
    (hf.uc _ hw).mono fun h => (pds_clm _ _ h).symm

theorem clm (hf : CvJet k f x f₀ x₀) (L : F →L[ℝ] G) :
    CvJet k (fun y => L (f y)) x (fun y => L (f₀ y)) x₀ :=
  hf.map cv_const

theorem fst {f : ℋ (E → F × G)} {f₀ : E → F × G} (hf : CvJet k f x f₀ x₀) :
    CvJet k (fun y => (f y).1) x (fun y => (f₀ y).1) x₀ :=
  hf.clm (.fst ..)

theorem snd {f : ℋ (E → F × G)} {f₀ : E → F × G} (hf : CvJet k f x f₀ x₀) :
    CvJet k (fun y => (f y).2) x (fun y => (f₀ y).2) x₀ :=
  hf.clm (.snd ..)

theorem apply [Fintype κ] {f : ℋ (E → κ → F)} {f₀ : E → κ → F}
    (hf : CvJet k f x f₀ x₀) (j : κ) :
    CvJet k (fun y => f y j) x (fun y => f₀ y j) x₀ :=
  hf.clm (.proj j)

theorem add (hf : CvJet k f x f₀ x₀) (hg : CvJet k g x g₀ x₀) :
    CvJet k (fun y => f y + g y) x (fun y => f₀ y + g₀ y) x₀ :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem neg (hf : CvJet k f x f₀ x₀) :
    CvJet k (fun y => -f y) x (fun y => -f₀ y) x₀ :=
  hf.clm (-(ContinuousLinearMap.id ℝ F))

theorem sub (hf : CvJet k f x f₀ x₀) (hg : CvJet k g x g₀ x₀) :
    CvJet k (fun y => f y - g y) x (fun y => f₀ y - g₀ y) x₀ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum (s : Finset κ) {f : ℋ (κ → E → F)} {f₀ : κ → E → F}
    (hf : ∀ i ∈ s, CvJet k (f i) x (f₀ i) x₀) :
    CvJet k (fun y => ∑ i ∈ s, f i y) x (fun y => ∑ i ∈ s, f₀ i y) x₀ := /-impl-/ by
  rw [← sum_fn₂, ← Finset.sum_fn]
  exact sum_induction₂ (fun g g₀ => CvJet k g x g₀ x₀) add (const cv_const) hf

theorem bilinear {g : ℋ (E → G)} {g₀ : E → G}
    (hf : CvJet k f x f₀ x₀) (hg : CvJet k g x g₀ x₀) (B : F →L[ℝ] G →L[ℝ] H) :
    CvJet k (fun y => B (f y) (g y)) x (fun y => B (f₀ y) (g₀ y)) x₀ := by
  refine ⟨hf.uc.bilinear hg.uc B, (hf.reg.clm B).clm_apply hg.reg, fun w hw => ?_⟩
  rw [pds_bilinear B w (hf.reg.lower hw) (hg.reg.lower hw)]
  refine Cv.congr_ev ?_ (((hf.uc _ hw).and (hg.uc _ hw)).mono fun h =>
    (pds_bilinear B w h.1 h.2).symm)
  apply tendsto_list_sum
  intro p hp
  rw [← (splits_perm hp).length_eq, List.length_append] at hw
  exact ((hf.cv _ (by enat_omega)).post B.continuous.continuousAt).clm_apply
    (hg.cv _ (by enat_omega))

theorem eval {L : ℋ (E → F →L[ℝ] G)} {L₀ : E → F →L[ℝ] G}
    (hL : CvJet k L x L₀ x₀) (hf : CvJet k f x f₀ x₀) :
    CvJet k (fun y => L y (f y)) x (fun y => L₀ y (f₀ y)) x₀ :=
  hL.bilinear hf (.id ..)

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f : ℋ (E → A)} {f₀ : E → A}

theorem mul {g : ℋ (E → A)} {g₀ : E → A}
    (hf : CvJet k f x f₀ x₀) (hg : CvJet k g x g₀ x₀) :
    CvJet k (fun y => f y * g y) x (fun y => f₀ y * g₀ y) x₀ :=
  hf.bilinear hg (.mul ℝ A)

theorem smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hf : CvJet k f x f₀ x₀) (hg : CvJet k g x g₀ x₀) :
    CvJet k (fun y => f y • g y) x (fun y => f₀ y • g₀ y) x₀ :=
  hf.bilinear hg (.lsmul ℝ A)
end

theorem fderivJet [Fintype ι] (hf : CvJet k f x f₀ x₀) (hl : l+1 ≤ k) :
    CvJet l (fderiv ℝ f) x (fderiv ℝ f₀) x₀ := by
  simp_rw [fderiv_columns]
  exact sum _ fun i _ => (hf.pd i hl).clm _

section
open ContinuousLinearMap

-- begin internal

private theorem sliced [Fintype ι] (hf : CvJet k f x f₀ x₀) (hl : l+1 ≤ k)
    (Φ : E → G → E) (p : E → G) (A : G →L[ℝ] E)
    (hid : ∀ z, Φ z (p z) = z) (hd : ∀ z, HasFDerivAt (Φ z) A (p z)) :
    CvJet l (fun z => fderiv ℝ (f ∘ Φ z) (p z)) x (fun z => fderiv ℝ (f₀ ∘ Φ z) (p z)) x₀ := by
  let L := (compL ℝ G E F).flip A
  have eq {x} {g : E → F} (h : CAt 1 g x) :
      ∀ᶠ z in 𝓝 x, fderiv ℝ (g ∘ Φ z) (p z) = L (fderiv ℝ g z) := by
    filter_upwards [h.eventually (by simp)] with z h
    have hh : HasFDerivAt g (fderiv ℝ g z) (Φ z (p z)) := (hid z).symm ▸ (CAt.diff1 h).hasFDerivAt
    exact (hh.comp _ (hd z)).fderiv
  have hk := le_add_self.trans hl
  exact ((hf.fderivJet hl).clm L).congr ((hf.uc 1 hk).mono fun h => eq h) (eq (hf.reg.lower hk))

-- end internal

variable [Axes (G × H) κ] [Fintype κ] {x : ℋ (G × H)} {x₀ : G × H}
    {f : ℋ (G × H → F)} {f₀ : G × H → F}

theorem fderivL (hf : CvJet k f x f₀ x₀) (hl : l+1 ≤ k) :
    CvJet l (fun z => fderiv ℝ (fun y => f (y, z.2)) z.1) x
      (fun z => fderiv ℝ (fun y => f₀ (y, z.2)) z.1) x₀ := /-impl-/
  sliced hf hl (fun z y => (y, z.2)) Prod.fst (inl ℝ G H) (fun _ => rfl)
    (fun _ => hasFDerivAt_prodMk_left ..)

theorem fderivR (hf : CvJet k f x f₀ x₀) (hl : l+1 ≤ k) :
    CvJet l (fun z => fderiv ℝ (fun y => f (z.1, y)) z.2) x
      (fun z => fderiv ℝ (fun y => f₀ (z.1, y)) z.2) x₀ := /-impl-/
  sliced hf hl (fun z y => (z.1, y)) Prod.snd (inr ℝ G H) (fun _ => rfl)
    (fun _ => hasFDerivAt_prodMk_right ..)
end

section
variable {g : ℋ (F → G)} {g₀ : F → G}

private theorem comp_pd {g : F → G} {f : E → F} {x : E}
    (hg : CAt 1 g (f x)) (hf : CAt 1 f x) (i : ι) :
    StableAttractors.pd i (g ∘ f) =ᶠ[𝓝 x] fun y => fderiv ℝ g (f y) (StableAttractors.pd i f y) := by
  filter_upwards [hf.ev (by simp), hf.continuousAt.eventually (hg.ev (by simp))]
  exact fun y h h' => pd_chain i h'.diff1 h.diff1

private theorem comp_succ (hf : CvJet (k+1) f x f₀ x₀)
    (hu : UCAt (k+1) g (f x)) (hr : CAt (k+1) g₀ (f₀ x₀))
    (hv : Cv (g (f x)) (g₀ (f₀ x₀)))
    (hd : CvJet k (fderiv ℝ g ∘ f) x (fderiv ℝ g₀ ∘ f₀) x₀) :
    CvJet (k+1) (g ∘ f) x (g₀ ∘ f₀) x₀ := by
  have hk : 1 ≤ k+1 := by simp
  refine of_pd (hu.comp hf.uc) (hr.chain hf.reg) hv fun i => ?_
  refine (hd.eval (hf.pd i le_rfl)).congr ?_
    (comp_pd (hr.lower hk) (hf.reg.lower hk) i)
  exact ((hu.ev_one hk).and (hf.uc.ev_one hk)).mono fun h => comp_pd h.1 h.2 i

private theorem comp_fin [Axes F κ] [Fintype κ]
    (hg : CvJet n g (f x) g₀ (f₀ x₀)) (hf : CvJet n f x f₀ x₀) :
    CvJet n (g ∘ f) x (g₀ ∘ f₀) x₀ := by
  induction n generalizing G with
  | zero => exact of_zero (hg.uc.comp hf.uc) (hg.reg.chain hf.reg) hg.val
  | succ n ih =>
    rw [Nat.cast_succ] at *
    exact comp_succ hf hg.uc hg.reg hg.val (ih (hg.fderivJet le_rfl) (hf.lower (by simp)))

theorem comp [Axes F κ] [Fintype κ]
    (hg : CvJet k g (f x) g₀ (f₀ x₀)) (hf : CvJet k f x f₀ x₀) :
    CvJet k (g ∘ f) x (g₀ ∘ f₀) x₀ :=
  of_fin fun _ hn => comp_fin (hg.lower hn) (hf.lower hn)

@[elab_without_expected_type]
theorem thenPost [Axes F κ] [Fintype κ]
    (hf : CvJet k f x f₀ x₀) (hg : CvJet k g (f x) g₀ (f₀ x₀)) :
    CvJet k (g ∘ f) x (g₀ ∘ f₀) x₀ :=
  hg.comp hf

private theorem smooth_fin (hf : CvJet n f x f₀ x₀) (hg : CAt n g₀ (f₀ x₀)) :
    CvJet n (g₀ ∘ f) x (g₀ ∘ f₀) x₀ := by
  induction n generalizing G with
  | zero =>
    have hu : UCAt 0 g₀ (f x) := UCAt.of_ev (hf.val.ev hg.ev_nat)
    exact of_zero (hu.comp hf.uc) (hg.chain hf.reg) (hf.val.post hg.continuousAt)
  | succ n ih =>
    have hu : UCAt (n+1) g₀ (f x) := by
      rw [← Nat.cast_succ]
      exact UCAt.of_ev (hf.val.ev hg.ev_nat)
    rw [Nat.cast_succ] at hf hg ⊢
    exact comp_succ hf hu hg (hf.val.post hg.continuousAt)
      (ih (hf.lower (by simp)) (hg.fderiv_c le_rfl))

theorem smooth (hf : CvJet k f x f₀ x₀) (hg : CAt k g₀ (f₀ x₀)) :
    CvJet k (g₀ ∘ f) x (g₀ ∘ f₀) x₀ :=
  of_fin fun _ hn => smooth_fin (hf.lower hn) (hg.lower hn)

end

theorem fderiv_cv [Fintype ι] (hf : CvJet k f x f₀ x₀) (hk : 1 ≤ k) :
    Cv (fderiv ℝ f x) (fderiv ℝ f₀ x₀) :=
  (hf.fderivJet (l := 0) (by simpa)).val

end CvJet

open Metric

omit [Axes E ι] in
/-- Surjectivity in halos. Use the quantitative Banach-space inverse
theorem on an infinitesimal ball with radius adapted to the target. -/
theorem exists_cv_preimage [CompleteSpace E] [CompleteSpace F] {L : E →L[ℝ] F}
    (hf : ∀ z : ℋ E, Cv z x₀ → Ev (DifferentiableAt ℝ f z) ∧ Cv (fderiv ℝ f z) L)
    (hs : Function.Surjective L)
    {y : ℋ F} (hy : Cv (y - f x₀) 0) :
    ∃ z : ℋ E, Cv z x₀ ∧ Ev (f z = y) := by
  have hr : L.range = ⊤ := top_unique fun z _ => hs z
  let D := L.nonlinearRightInverseOfSurjective hr
  have hp : 0 < (D.nnnorm : ℝ) :=
    L.nonlinearRightInverseOfSurjective_nnnorm_pos hr
  let c : NNReal := ⟨(D.nnnorm : ℝ)⁻¹ / 2, by positivity⟩
  have hc : 0 < (c : ℝ) := half_pos (inv_pos.mpr hp)
  have he : (D.nnnorm : ℝ)⁻¹ - c = c := sub_eq_of_eq_add (add_halves _).symm
  let r : ℋ ℝ := ‖y - f x₀‖ / (c : ℝ)
  have hr : Cv r 0 := by simpa using hy.norm.div_const (c : ℝ)
  have small (z : ℋ E) (hz : Ev (z ∈ closedBall x₀ r)) : Cv z x₀ :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero' (Ev.all dist_nonneg) hz hr
  have hb : Ev (∀ z ∈ closedBall x₀ r,
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z - L‖ ≤ c) := by
    refine Ev.forall_imp.mpr fun z hz => ?_
    obtain ⟨hd, ht⟩ := hf z (small z hz)
    exact hd.and ((ht.ev (closedBall_mem_nhds _ hc)).mono fun h => by
      rw [← dist_eq_norm]; exact h)
  have hex : Ev (∃ z ∈ closedBall x₀ r, f z = y) := by
    evt [hb]
    have ha : ApproximatesLinearOn f L (closedBall x₀ r) c :=
      fun _ hx _ hz => (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
        (fun z h => (hb z h).1) (fun z h => (hb z h).2) hz hx
    apply ha.surjOn_closedBall_of_nonlinearRightInverse D (div_nonneg (norm_nonneg _) hc.le)
      Set.Subset.rfl
    rw [he, mem_closedBall, dist_eq_norm, mul_div_cancel₀ _ hc.ne']
  obtain ⟨z, hz, he⟩ := Ev.exists_and.mp hex
  exact ⟨z, small z hz, he⟩

theorem CvJet.exists_cv_preimage [Fintype ι]
    (hf : ∀ z : ℋ E, Cv z x₀ → CvJet 1 f z f₀ x₀)
    (hs : Function.Surjective (fderiv ℝ f₀ x₀))
    {y : ℋ F} (hy : Cv y (f₀ x₀)) :
    ∃ z : ℋ E, Cv z x₀ ∧ Ev (f z = y) := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  have := FiniteDimensional.of_surjective (fderiv ℝ f₀ x₀).toLinearMap hs
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ F
  apply StableAttractors.exists_cv_preimage
    (fun z hz => ⟨(hf z hz).uc.diff le_rfl, (hf z hz).fderiv_cv le_rfl⟩) hs
  simpa using hy.sub (hf _ cv_const).val

variable {y : ℋ E}

omit [Axes E ι] in
/-- Along a hyper-segment, some derivative controls the change in
value (also after subtracting a predicted change). -/
theorem mvt_offset (b : ℋ F)
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → Ev (DifferentiableAt ℝ f z)) :
    ∃ z : ℋ E, Ev (z ∈ segment ℝ x y) ∧
      Ev (‖f y - f x - b‖ ≤ ‖fderiv ℝ f z (y-x) - b‖) := /-impl-/ by
  have h : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    Ev.forall_imp.mpr hf
  exact Ev.exists_and.mp (h.mono fun h => mvt_segment_offset b
    (fun z hz => (h z hz).hasFDerivAt.hasFDerivWithinAt))

omit [Axes E ι] in
theorem mvt_segment
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → Ev (DifferentiableAt ℝ f z)) :
    ∃ z : ℋ E, Ev (z ∈ segment ℝ x y) ∧
      Ev (‖f y - f x‖ ≤ ‖fderiv ℝ f z (y-x)‖) := by
  simpa only [sub_zero] using mvt_offset 0 hf

omit [Axes E ι] in
theorem cv_segment_deriv {c : ℋ ℝ} {b : F}
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ Cv (fderiv ℝ f z (c • (y-x))) b) :
    Cv (c • (f y - f x)) b := by
  obtain ⟨z, hz, hb⟩ := mvt_offset (f := fun z => c • f z) b fun z hz =>
    (h z hz).1.mono fun hd => hd.const_smul _
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_iff_norm_sub_tendsto_zero.mp (h z hz).2))
  evt [(h z hz).1, hb] with hd hb
  rw [smul_sub, map_smul]
  rwa [fderiv_fun_const_smul hd] at hb

omit [Axes E ι] in
theorem cv_segment {z : ℋ E} (hx : Cv x x₀) (hy : Cv y x₀)
    (hz : Ev (z ∈ segment ℝ x y)) : Cv z x₀ := by
  rw [Cv, Metric.tendsto_nhds]
  intro ε hε
  evt [hz, hx.ev (ball_mem_nhds x₀ hε), hy.ev (ball_mem_nhds x₀ hε)] with hz hx hy
  exact (convex_ball ..).segment_subset hx hy hz

omit [Axes E ι] in
/-- Convergence of rescaled secants in a halo where derivatives converge. -/
theorem cv_secant {L : E →L[ℝ] F}
    (hf : ∀ z : ℋ E, Cv z x₀ → Ev (DifferentiableAt ℝ f z) ∧ Cv (fderiv ℝ f z) L)
    (hx : Cv x x₀) (hy : Cv y x₀) {c : ℋ ℝ} {v : E} (hv : Cv (c • (y-x)) v) :
    Cv (c • (f y - f x)) (L v) := by
  refine cv_segment_deriv fun z hz => ?_
  obtain ⟨hd, ht⟩ := hf z (cv_segment hx hy hz)
  exact ⟨hd, ht.clm_apply hv⟩

namespace CvJet

variable [Fintype ι]

theorem secant (hf : ∀ z : ℋ E, Cv z x₀ → CvJet 1 f z f₀ x₀)
    (hx : Cv x x₀) (hy : Cv y x₀) {c : ℋ ℝ} {v : E} (hv : Cv (c • (y-x)) v) :
    Cv (c • (f y - f x)) (fderiv ℝ f₀ x₀ v) :=
  cv_secant (fun z hz => ⟨(hf z hz).uc.diff le_rfl, (hf z hz).fderiv_cv le_rfl⟩) hx hy hv

theorem inj (hf : ∀ z : ℋ E, Cv z x₀ → CvJet 1 f z f₀ x₀)
    (hi : Function.Injective (fderiv ℝ f₀ x₀))
    (hx : Cv x x₀) (hy : Cv y x₀) (he : Ev (f x = f y)) : Ev (x = y) := by
  by_contra h
  let c : ℋ ℝ := ‖y-x‖⁻¹
  have hu : Ev (c • (y-x) ∈ sphere 0 1) := by
    evt [Ev.not_iff.mpr h] with h
    rw [mem_sphere, dist_zero_right, norm_smul]
    simp [c, sub_ne_zero.mpr (Ne.symm h)]
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  obtain ⟨v, hv, ht⟩ := exists_cv_mem (isCompact_sphere ..) hu
  have hz : Cv (0 : ℋ F) (fderiv ℝ f₀ x₀ v) :=
    (secant hf hx hy ht).congr_ev (he.mono fun h => by rw [h, sub_self, smul_zero])
  have hv0 : v = 0 := hi (by rw [map_zero]; exact tendsto_nhds_unique hz cv_const)
  simp [hv0] at hv

end CvJet

namespace Gauge

variable {P : Gauge} {s : ℋ ℝ}

omit [Axes E ι] in
theorem dom_segment' (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) →
    Ev (DifferentiableAt ℝ f z) ∧ P.Dom (fderiv ℝ f z (y-x)) s) :
    P.Dom (f y - f x) s := by
  obtain ⟨z, hz, hb⟩ := mvt_segment fun z hz => (hf z hz).1
  exact (hf z hz).2.mono_left hb

variable [Fintype ι]

theorem dom_segment_coord (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) →
    Ev (DifferentiableAt ℝ f z) ∧ ∀ i : ι, P.Dom (Axes.coord i (y-x) • pd i f z) s) :
    P.Dom (f y - f x) s :=
  dom_segment' fun z hz => ⟨(hf z hz).1, by
    simp_rw [fderiv_eq_sum]
    exact Dom.sum _ fun i _ => (hf z hz).2 i⟩

theorem dom_segment (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) →
    Ev (DifferentiableAt ℝ f z) ∧ ∀ i : ι, P.Dom (pd i f z) s) :
    P.Dom (f y - f x) (s * ‖y-x‖) :=
  dom_segment_coord fun z hz => ⟨(hf z hz).1, fun i =>
    ((Dom.self_norm.clm (Axes.coord i)).smul ((hf z hz).2 i)).congr_right
      (Ev.all (mul_comm ..))⟩

theorem drift_segment {c : ℋ (ι → ℝ)} {r : ℋ ℝ}
    (hf : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) → P.Drift 1 f z c s)
    (hd : ∀ i : ι, P.Dom (c i * Axes.coord i (y-x)) r) :
    P.Dom (f y - f x) (s * r) := by
  refine dom_segment_coord fun z hz => ⟨(hf z hz).uc.diff le_rfl, fun i => ?_⟩
  refine (Dom.refl.smul ((hf z hz).pd i (l := 0) (by simp)).val).trans ?_
  simpa only [mul_comm, mul_assoc, mul_left_comm] using (hd i).mul_left s

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
