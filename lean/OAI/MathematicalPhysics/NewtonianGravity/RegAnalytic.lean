module

public import OAI.MathematicalPhysics.NewtonianGravity.RegAlgebra
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.Analytic

/-!
# Regularization charts are analytic

Includes system-parameter dependence; also imported by `RegCharts`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

-- Local cd rules to work directly with AnalyticAt, without completeness.
@[local ad_rule lift hf g]
private theorem analytic_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {y : F} {f : F → G} {g : E → F}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g x) (hy : g x = y) :
    AnalyticAt ℝ (fun a => f (g a)) x := by
  subst y; exact hf.comp hg

attribute [local ad_rule const] analyticAt_const
attribute [local ad_rule] analyticAt_id AnalyticAt.prod AnalyticAt.ngFst AnalyticAt.ngSnd
  AnalyticAt.fun_add AnalyticAt.fun_sub AnalyticAt.fun_mul
  AnalyticAt.fun_div AnalyticAt.fun_inv AnalyticAt.fun_pow
  AnalyticAt.ngInner AnalyticAt.ngNorm AnalyticAt.ngClmApply
  Finset.analyticAt_fun_sum Finset.analyticAt_fun_prod
attribute [local ad_rule 2000] AnalyticAt.ngNormSq

@[local ad_rule 2000] private theorem analytic_smul
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → ℝ} {g : E → G}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun a => f a • g a) x :=
  hf.fun_smul hg

namespace Kepler

theorem analyticAt_invert_fst (u : V d × V d) :
    AnalyticAt ℝ (fun v => (invert v).1) u := by
  unfold invert
  cd

theorem analyticAt_invert {u : V d × V d} (h : u.2 ≠ 0) :
    AnalyticAt ℝ invert u := by
  apply (analyticAt_invert_fst u).prod
  cd
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)

end Kepler

namespace RegPoint

variable {c : Option ι} {x : RegPoint ι Z}

theorem isOpen_has [TopologicalSpace Z] (c : Option ι) :
    IsOpen {x : RegPoint ι Z | x.Has c} :=
  isOpen_lt continuous_const (continuous_apply c).fst

theorem isOpen_ordinary [TopologicalSpace Z] :
    IsOpen {x : RegPoint ι Z | x.Ordinary} :=
  isOpen_has none

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable [Fintype ι]

private theorem slot (c : Option ι) (x : RegPoint ι Z) : AnalyticAt ℝ (fun y => y c) x :=
  (ContinuousLinearMap.proj c : RegPoint ι Z →L[ℝ] ℝ × Z).analyticAt _

theorem analyticAt_read (hc : x.Has c) : AnalyticAt ℝ (read c) x :=
  ((AnalyticAt.ngFst (slot c x)).fun_inv (ne_of_gt hc)).fun_smul (AnalyticAt.ngSnd (slot c x))

open ContinuousLinearMap in
private theorem analytic_readNum (c : Option ι) (x : RegPoint ι Z) :
    AnalyticAt ℝ (readNum c) x :=
  AnalyticAt.ngClmComp (((AnalyticAt.ngFst (slot c x)).fun_smul
    (analyticAt_const (v := snd ℝ ℝ Z))).fun_sub
    (AnalyticAt.ngClm (AnalyticAt.ngSnd (slot c x)) (smulRightL ℝ _ _ (fst ℝ ℝ Z)))) analyticAt_const

open ContinuousLinearMap in
@[local ad_rule] private theorem analytic_pull
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → Bil G} {g : E → F →L[ℝ] G} {a : E} (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    AnalyticAt ℝ (fun b => pull (f b) (g b)) a := by
  have h := AnalyticAt.ngClmComp (AnalyticAt.ngClm hg (compL ℝ F G ℝ).flip) (AnalyticAt.ngClmComp hf hg)
  exact h

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem sum_wt_pos (hc : x.Has c) : 0 < ∑ i, wt i x ^ 4 :=
  Finset.sum_pos' (fun _ _ => (even_two_mul 2).pow_nonneg _)
    ⟨_, Finset.mem_univ c, pow_pos hc _⟩

theorem analyticAt_form (hc : x.Has c) (Ω : Bil Z) :
    AnalyticAt ℝ (fun p : Bil Z × RegPoint ι Z => form p.1 p.2) (Ω, x) := by
  unfold form
  have hw (i : Option ι) : AnalyticAt ℝ (wt i) x := AnalyticAt.ngFst (slot i x)
  cd [hw, fun i => analytic_readNum i x]
  exact (sum_wt_pos hc).ne'

end RegPoint

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : RegSys ι d Z} {h : ℝ}
variable {i j : ι} {c : Option ι} {x y : RegPoint ι Z} {z : Z}
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F : A → RegSys ι d Z} {s : Set A} {a : A}

theorem Valid.familyOn (hR : R.Valid) :
    FamilyOn (fun _ : A => R) univ := by
  exact {
    isOpen := isOpen_univ
    valid := fun _ _ => hR
    proj := fun _ _ _ => analyticAt_const
    inj := fun _ _ _ => analyticAt_const
    k := fun _ _ _ => analyticAt_const
    pois := fun _ _ => analyticAt_const
    dom := isOpen_univ.prod hR.isOpen
    h0 := fun _ _ z hz => by cd [hR.analytic z hz] }

namespace FamilyOn

variable (hF : FamilyOn F s)
include hF

theorem comp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u : Set B} {g : B → A} (hu : IsOpen u) (hg : ∀ b ∈ u, AnalyticAt ℝ g b)
    (hm : MapsTo g u s) :
    FamilyOn (fun b => F (g b)) u := by
  exact {
    isOpen := hu
    valid := fun _ hb => hF.valid _ (hm hb)
    proj := fun b hb i => (hF.proj _ (hm hb) i).comp (hg b hb)
    inj := fun b hb i => (hF.inj _ (hm hb) i).comp (hg b hb)
    k := fun b hb i => (hF.k _ (hm hb) i).comp (hg b hb)
    pois := fun b hb => (hF.pois _ (hm hb)).comp (hg b hb)
    h0 := fun b hb z hz => by cd [hF.h0 _ (hm hb) _ hz, hg b hb]
    dom := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨b, z⟩ ⟨hb, hz⟩
      have hc : ContinuousAt (fun x : B × Z => (g x.1, x.2)) (b, z) :=
        ((hg b hb).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
      filter_upwards [continuousAt_fst (hu.mem_nhds hb),
        hc (hF.dom.mem_nhds ⟨hm hb, hz⟩)] with _ hb hz
      exact ⟨hb, hz.2⟩ }

theorem analyticAt_q (ha : a ∈ s) (i : ι) (z : Z) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).q i x.2) (a, z) := by
  unfold q
  cd [hF.proj _ ha i]

theorem analyticAt_p (ha : a ∈ s) (i : ι) (z : Z) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).p i x.2) (a, z) := by
  unfold p
  cd [hF.proj _ ha i]

theorem analyticAt_rest (ha : a ∈ s) (i : ι) (z : Z) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).rest i x.2) (a, z) := by
  unfold rest
  cd [hF.proj _ ha i, hF.inj _ ha i]

theorem analyticAt_base (ha : a ∈ s) (i : ι) (z : Z) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).base i x.2) (a, z) := by
  unfold base put
  cd [@Kepler.analyticAt_invert_fst, hF.proj _ ha i, hF.inj _ ha i, hF.analyticAt_rest ha i z]

theorem analyticAt_put (ha : a ∈ s) (i : ι) (z : Z) (u : V d × V d) :
    AnalyticAt ℝ (fun x : A × Z × V d × V d => (F x.1).put i x.2.1 x.2.2) (a, z, u) := by
  unfold put
  cd [hF.analyticAt_rest ha i z, hF.inj _ ha i]

theorem analyticAt_invert (ha : a ∈ s) (hp : (F a).p i z ≠ 0) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).invert i x.2) (a, z) := by
  unfold invert
  cd [Kepler.analyticAt_invert hp, hF.analyticAt_put ha i z, hF.proj _ ha i]

variable [Fintype ι]

theorem isOpen_ordinary :
    IsOpen {x : A × Z | x.1 ∈ s ∧ x.2 ∈ (F x.1).ordinary} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a, z⟩ ⟨ha, hz, hq⟩
  have he : ∀ᶠ x in 𝓝 (a, z), ∀ i, (F x.1).q i x.2 ≠ 0 :=
    eventually_all.mpr fun i => (hF.analyticAt_q ha i z).continuousAt.eventually_ne (hq i)
  filter_upwards [hF.dom.mem_nhds ⟨ha, hz⟩, he] with _ hm hq
  exact ⟨hm.1, hm.2, hq⟩

theorem isOpen_chartDom (c : Option ι) :
    IsOpen {x : A × Z | x.1 ∈ s ∧ x.2 ∈ (F x.1).chartDom c} := by
  cases c with
  | none => exact hF.isOpen_ordinary
  | some i =>
    rw [isOpen_iff_mem_nhds]
    rintro ⟨a, z⟩ ⟨ha, hq, hz, hj⟩
    have hb := continuousAt_fst.prodMk (hF.analyticAt_base ha i z).continuousAt
    have he : ∀ᶠ x in 𝓝 (a, z), ∀ j, j ≠ i → (F x.1).q j ((F x.1).base i x.2) ≠ 0 := by
      refine eventually_all.mpr fun j => eventually_all.mpr fun hji => ?_
      exact hb.tendsto.eventually
        ((hF.analyticAt_q ha j _).continuousAt.eventually_ne (hj j hji))
    filter_upwards [(hF.analyticAt_q ha i z).continuousAt.eventually_ne hq,
      hb (hF.dom.mem_nhds ⟨ha, hz⟩), he] with _ hq hm hj
    exact ⟨hm.1, hq, hm.2, hj⟩

theorem analyticAt_Hrest (ha : a ∈ s) (hz : z ∈ (F a).dom)
    (hsep : ∀ j, j ≠ i → (F a).q j z ≠ 0) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).Hrest i x.2) (a, z) := by
  classical
  unfold Hrest
  cd [hF.h0 _ ha _ hz, hF.k _ ha, hF.analyticAt_q ha]
  · rename_i hj; exact hsep _ (Finset.mem_erase.mp hj).1
  · rename_i hj; exact norm_ne_zero_iff.mpr (hsep _ (Finset.mem_erase.mp hj).1)

theorem analyticAt_H (ha : a ∈ s) (hz : z ∈ (F a).ordinary) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).H x.2) (a, z) := by
  unfold H
  cd [hF.h0 _ ha _ hz.1, hF.k _ ha, hF.analyticAt_q ha]
  · exact hz.2 _
  · exact norm_ne_zero_iff.mpr (hz.2 _)

theorem analyticAt_vec (ha : a ∈ s) (hz : z ∈ (F a).ordinary) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).vec x.2) (a, z) := by
  unfold vec
  cd [hF.pois _ ha, hF.analyticAt_H ha hz]

omit [Fintype ι] in
theorem analyticAt_clock (ha : a ∈ s) (hz : z ∈ (F a).chartDom c) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).clock c x.2) (a, z) := by
  cases c with
  | none => exact analyticAt_const
  | some i =>
    simp only [clock]
    cd [hF.analyticAt_q ha i z, hF.analyticAt_p ha i z]
    exact hz.1

theorem analyticAt_K (ha : a ∈ s) (h : ℝ) (hz : z ∈ (F a).chartDom c) :
    AnalyticAt ℝ (fun x : A × ℝ × Z => (F x.1).K c x.2.1 x.2.2) (a, h, z) := by
  cases c with
  | none =>
    simp only [K]
    cd [hF.analyticAt_H ha hz]
  | some i =>
    simp only [K]
    cd [hF.analyticAt_Hrest ha hz.2.1 hz.2.2, hF.analyticAt_base ha i z,
      hF.analyticAt_q ha i z, hF.k _ ha i, hF.analyticAt_clock ha hz]
    · exact hz.1
    · exact two_ne_zero

theorem analyticAt_XK (ha : a ∈ s) (h : ℝ) (hz : z ∈ (F a).chartDom c) :
    AnalyticAt ℝ (fun x : A × ℝ × Z => (F x.1).XK c x.2.1 x.2.2) (a, h, z) := by
  unfold XK
  cd [hF.pois _ ha, hF.analyticAt_K ha h hz]

omit [Fintype ι] in
private theorem analyticAt_homogenize (ha : a ∈ s) (i : ι) (r : ℝ) (W : ℝ × Z)
    (hr : r ≠ 0) :
    AnalyticAt ℝ (fun x : A × ℝ × ℝ × Z => (F x.1).homogenize i x.2.1 x.2.2)
      (a, r, W) := by
  unfold homogenize
  cd [@Kepler.analyticAt_invert_fst, hF.analyticAt_p ha i, hF.analyticAt_rest ha i,
    hF.proj _ ha i, hF.inj _ ha i]
  exact pow_ne_zero _ hr

theorem analyticAt_ofOrd (ha : a ∈ s) (hz : z ∈ (F a).ordinary) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).ofOrd x.2) (a, z) := by
  have hw : AnalyticAt ℝ (fun x : A × Z => (F x.1).ofOrd x.2 none) (a, z) := by
    simp only [ofOrd_none]
    cd [hF.analyticAt_q ha]
    exact hz.2 _
  apply analyticAt_pi_iff.mpr
  rintro (_|i)
  · exact hw
  · simp only [ofOrd_homogenize]
    cd [hF.analyticAt_homogenize ha i, hw, hF.analyticAt_q ha i]
    · exact hz.2 i
    · exact norm_ne_zero_iff.mpr (hz.2 i)

theorem analyticAt_write (ha : a ∈ s) (hz : z ∈ (F a).chartDom c) :
    AnalyticAt ℝ (fun x : A × Z => (F x.1).write c x.2) (a, z) := by
  classical
  rcases c with _ | i
  · exact hF.analyticAt_ofOrd ha hz
  have aux {j} {g : A × Z → ℝ × Z}
      (he : ∀ x : A × Z, (F x.1).Valid → (F x.1).write (some i) x.2 j = g x)
      (hg : AnalyticAt ℝ g (a, z)) :
      AnalyticAt ℝ (fun x : A × Z => (F x.1).write (some i) x.2 j) (a, z) := by
    apply hg.congr
    filter_upwards [continuousAt_fst (hF.isOpen.mem_nhds ha)] with x hx
    exact (he x (hF.valid _ hx)).symm
  have hb := hF.analyticAt_base ha i z
  have hq := hF.analyticAt_q ha
  have hr : AnalyticAt ℝ
      (fun x : A × Z => (F x.1).prodRest i ((F x.1).base i x.2)) (a, z) := by
    unfold prodRest
    cd [hq, hb]
    rename_i hj; exact hz.2.2 _ (Finset.mem_erase.mp hj).1
  have hw : AnalyticAt ℝ (fun x : A × Z => (F x.1).write (some i) x.2 none)
      (a, z) := by
    refine aux (fun _ hv => hv.write_leading i _) ?_
    cd [hq, hr, hb, hF.inj _ ha i, hF.analyticAt_p ha i z]
    exact hz.1
  apply analyticAt_pi_iff.mpr
  rintro (_ | j)
  · exact hw
  by_cases hji : j = i
  · subst j
    refine aux (fun _ hv => hv.write_self i _) ?_
    cd [hq, hr]
    exact hz.1
  · refine aux (fun _ hv => hv.write_homogenize hji _) ?_
    cd [hF.analyticAt_homogenize ha j, hq, hb, hw]
    · exact hz.2.2 _ hji
    · exact norm_ne_zero_iff.mpr (hz.2.2 _ hji)

end FamilyOn

/-! ### Fixed-system versions -/

theorem analyticAt_base (R : RegSys ι d Z) (i : ι) (z : Z) :
    AnalyticAt ℝ (R.base i) z := by
  unfold base put rest
  cd [@Kepler.analyticAt_invert_fst]

theorem analyticAt_invert (hp : R.p i z ≠ 0) :
    AnalyticAt ℝ (R.invert i) z := by
  unfold invert put rest
  cd [Kepler.analyticAt_invert hp]

theorem analyticAt_clock (hz : z ∈ R.chartDom c) :
    AnalyticAt ℝ (R.clock c) z := by
  rcases c with _ | i
  · exact analyticAt_const
  · change AnalyticAt ℝ (fun y => ‖R.p i y‖ ^ 2 * ‖R.q i y‖) _
    unfold p q
    cd
    exact hz.1

namespace Valid

omit [NormedSpace ℝ Z] in
private theorem open_fixed {t : Set Z}
    (ht : IsOpen {x : ℝ × Z | x.1 ∈ univ ∧ x.2 ∈ t}) : IsOpen t := by
  have hc : Continuous fun z : Z => ((0 : ℝ), z) := continuous_const.prodMk continuous_id'
  simpa using ht.preimage hc

private theorem analytic_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : A → E} (hf : AnalyticAt ℝ (fun x : ℝ × A => f x.2) (0, a)) :
    AnalyticAt ℝ f a :=
  hf.comp (analyticAt_const.prod analyticAt_id)

variable [Fintype ι] (hR : R.Valid)
include hR

theorem analyticAt_K_joint (h : ℝ) (hz : z ∈ R.chartDom c) :
    AnalyticAt ℝ (fun x : ℝ × Z => R.K c x.1 x.2) (h, z) :=
  analytic_fixed (hR.familyOn.analyticAt_K (mem_univ _) h hz)

theorem analyticAt_XK_joint (h : ℝ) (hz : z ∈ R.chartDom c) :
    AnalyticAt ℝ (fun x : ℝ × Z => R.XK c x.1 x.2) (h, z) :=
  analytic_fixed (hR.familyOn.analyticAt_XK (mem_univ _) h hz)

theorem isOpen_ordinary : IsOpen R.ordinary :=
  open_fixed hR.familyOn.isOpen_ordinary

theorem isOpen_chartDom (c : Option ι) : IsOpen (R.chartDom c) :=
  open_fixed (hR.familyOn.isOpen_chartDom c)

theorem analyticAt_Hrest (hz : z ∈ R.dom)
    (hsep : ∀ j, j ≠ i → R.q j z ≠ 0) :
    AnalyticAt ℝ (R.Hrest i) z :=
  analytic_fixed (hR.familyOn.analyticAt_Hrest (mem_univ _) hz hsep)

theorem analyticAt_H (hz : z ∈ R.ordinary) :
    AnalyticAt ℝ R.H z :=
  analytic_fixed (hR.familyOn.analyticAt_H (mem_univ _) hz)

theorem analyticAt_vec (hz : z ∈ R.ordinary) :
    AnalyticAt ℝ R.vec z :=
  analytic_fixed (hR.familyOn.analyticAt_vec (mem_univ _) hz)

theorem analyticAt_K (h : ℝ) (hz : z ∈ R.chartDom c) :
    AnalyticAt ℝ (R.K c h) z := by
  cd [hR.analyticAt_K_joint h hz]

theorem analyticAt_XK (h : ℝ) (hz : z ∈ R.chartDom c) :
    AnalyticAt ℝ (R.XK c h) z := by
  cd [hR.analyticAt_XK_joint h hz]

theorem analyticAt_ofOrd (hz : z ∈ R.ordinary) :
    AnalyticAt ℝ R.ofOrd z :=
  analytic_fixed (hR.familyOn.analyticAt_ofOrd (mem_univ _) hz)

theorem analyticAt_write (hz : z ∈ R.chartDom c) :
    AnalyticAt ℝ (R.write c) z :=
  analytic_fixed (hR.familyOn.analyticAt_write (mem_univ _) hz)

end Valid

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
