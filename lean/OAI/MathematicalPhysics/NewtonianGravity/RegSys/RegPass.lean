module

public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegFlow
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegTrace
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : RegSys ι d Z} {h : ℝ}
variable {i j : ι} {c : Option ι} {x y : RegPoint ι Z} {z : Z}
variable [Fintype ι] [FiniteDimensional ℝ Z]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F : A → RegSys ι d Z} {s : Set A} {a : A}
variable {t : ℝ} {w : Z}

omit [FiniteDimensional ℝ Z] in
private theorem Continues.covers {σ : ℝ} {f : (A × ℝ × RegPoint ι Z) × ℝ → RegPoint ι Z × ℝ}
    (hc : Continues F a h x y t c σ f) {U : Set ℝ} (hU : U ∈ 𝓝 σ)
    {Y : Set (RegPoint ι Z)} (hY : Y ∈ 𝓝 y) :
    ∀ᶠ p in 𝓝 ((a, h, x), t), (F p.1.1).Good p.1.2.1 p.1.2.2 →
      ∃ y' ∈ Y, (F p.1.1).Pass p.1.2.1 p.1.2.2 y' p.2 ∧
        ∃ u ∈ U, f (p.1, u) = (y', p.2) := by
  have hv : ∀ᶠ p in 𝓝 ((a, h, x), σ), (f p).1 ∈ Y :=
    hc.analytic.continuousAt.fst (by simpa only [hc.value])
  obtain ⟨S, hS, T, hT, hs⟩ := mem_nhds_prod_iff.mp (hv.and hc.pass)
  filter_upwards [continuousAt_fst hS, hc.surj _ (inter_mem hU hT)]
  rintro p hp ⟨u, ⟨hu, hu'⟩, he⟩ hx
  have h := hs (a := (p.1, u)) ⟨hp, hu'⟩
  exact ⟨_, h.1, he ▸ h.2 hx, u, hu, Prod.ext rfl he⟩

/-- Converse: all nearby passages are described by the analytic continuation. -/
theorem Continues.lifts {σ : ℝ} {f : (A × ℝ × RegPoint ι Z) × ℝ → RegPoint ι Z × ℝ}
    (hc : Continues F a h x y t c σ f) (hF : FamilyOn F s) (ha : a ∈ s)
    {U : Set ℝ} (hU : U ∈ 𝓝 σ) :
    ∀ᶠ p in 𝓝 ((a, h, x), y, t),
      (F p.1.1).Pass p.1.2.1 p.1.2.2 p.2.1 p.2.2 →
      ∃ u ∈ U, f (p.1, u) = p.2 := by
  have ht : ContinuousAt (fun p => (p.1, p.2.2)) ((a, h, x), y, t) :=
    continuousAt_fst.prodMk continuousAt_snd.snd
  filter_upwards [ht.tendsto.eventually (hc.covers hU univ_mem),
    ht.fst.fst (hF.isOpen.mem_nhds ha)] with p hc ha hp
  obtain ⟨y', _, hp', u, hu, he⟩ := hc hp.good_left
  exact ⟨u, hu, he.trans (Prod.ext (hp'.unique hp (hF.valid _ ha)) rfl)⟩

/-- Feed ordinary initial data to the regularized flow. -/
def ordInput (F : A → RegSys ι d Z) (p : A × ℝ × Z) :=
  (p.1, (F p.1).H p.2.2, p.2.1, (F p.1).ofOrd p.2.2)

namespace FamilyOn

variable [FiniteDimensional ℝ A] (hF : FamilyOn F s)
include hF

/-- Local analytic continuation of any passage, with a free regularized final
time parameter in any given final chart. See `Continues` in `RegMoreDefs`. -/
theorem exists_continues (ha : a ∈ s) (hp : (F a).Pass h x y t) (hc : y.Has c) :
    ∃ σ f, Continues F a h x y t c σ f := by
  obtain ⟨L, σ, hr, hs, he⟩ := (extPass_iff.mpr hp).itinerary (hF.valid a ha) hc
  exact ⟨σ, _, hF.continues ha hp.good_left hr hs he⟩

private theorem eventually_flow (ha : a ∈ s) (hp : (F a).Pass h x y t)
    {Y : Set (RegPoint ι Z)} (hY : Y ∈ 𝓝 y) :
    ∀ᶠ p in 𝓝 (a, h, t, x), (F p.1).Good p.2.1 p.2.2.2 →
      p.2.2.1 ∈ (F p.1).times p.2.1 p.2.2.2 ∧ (F p.1).flow p.2.1 p.2.2.1 p.2.2.2 ∈ Y := by
  obtain ⟨c, hc⟩ := hp.good_right.exists_has (hF.valid a ha)
  obtain ⟨σ, f, hf⟩ := hF.exists_continues ha hp hc
  have ht : ContinuousAt (fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)) (a, h, t, x) :=
    (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_snd.snd.snd)).prodMk
      continuousAt_snd.snd.fst
  filter_upwards [ht.tendsto.eventually (hf.covers univ_mem hY),
    continuousAt_fst (hF.isOpen.mem_nhds ha)] with p hp ha hx
  obtain ⟨y', hy, hp, _⟩ := hp hx
  exact ⟨hp.mem_times, (hp.flow (hF.valid _ ha)).symm ▸ hy⟩

/-- Joint openness of the flow domain relative to good initial data. -/
theorem eventually_times (ha : a ∈ s) (ht : t ∈ (F a).times h x) :
    ∀ᶠ p in 𝓝 (a, h, t, x), (F p.1).Good p.2.1 p.2.2.2 →
      p.2.2.1 ∈ (F p.1).times p.2.1 p.2.2.2 :=
  (hF.eventually_flow ha ((F a).pass_flow ht) univ_mem).mono fun _ hp hx => (hp hx).1

theorem continuousWithinAt_flow (ha : a ∈ s) (ht : t ∈ (F a).times h x) :
    ContinuousWithinAt
      (fun p : A × ℝ × ℝ × RegPoint ι Z => (F p.1).flow p.2.1 p.2.2.1 p.2.2.2)
      {p | (F p.1).Good p.2.1 p.2.2.2} (a, h, t, x) := by
  intro Y hY
  exact eventually_nhdsWithin_iff.mpr
    ((hF.eventually_flow ha ((F a).pass_flow ht) hY).mono fun _ hp hx => (hp hx).2)

/-- Local analytic extension of the flow near a passage with ordinary final point. -/
theorem exists_analyticAt_flow (ha : a ∈ s) (hp : (F a).Pass h x y t) (ho : y.Ordinary) :
    ∃ f, AnalyticAt ℝ f (a, h, t, x) ∧ f (a, h, t, x) = y ∧
      ∀ᶠ p in 𝓝 (a, h, t, x), (F p.1).Good p.2.1 p.2.2.2 →
        (F p.1).Pass p.2.1 p.2.2.2 (f p) p.2.2.1 := by
  obtain ⟨L, hs, he⟩ := (extPass_iff.mpr hp).exists_advance (hF.valid a ha) ho
  exact ⟨_, hF.analyticAt_extFun ha hs, congrArg Prod.fst he, hF.pass_extFun ha hs⟩

omit [FiniteDimensional ℝ A] in
private theorem analyticAt_ordInput (ha : a ∈ s) (hz : z ∈ (F a).ordinary) (t : ℝ) :
    AnalyticAt ℝ (ordInput F) (a, t, z) := by
  unfold ordInput
  cd [hF.analyticAt_H ha hz, hF.analyticAt_ofOrd ha hz]

omit [FiniteDimensional ℝ A] in
theorem eventually_flowOrd_ext (ha : a ∈ s) (hz : z ∈ (F a).ordinary)
    {f : A × ℝ × ℝ × RegPoint ι Z → RegPoint ι Z}
    (hc : ContinuousAt f (ordInput F (a, t, z)))
    (ho : (f (ordInput F (a, t, z))).Ordinary)
    (hp : ∀ᶠ p in 𝓝 (ordInput F (a, t, z)), (F p.1).Good p.2.1 p.2.2.2 →
      (F p.1).Pass p.2.1 p.2.2.2 (f p) p.2.2.1) :
    ∀ᶠ p in 𝓝 (a, t, z), (F p.1).PassOrd p.2.2 ((F p.1).flowOrd p.2.1 p.2.2) p.2.1 ∧
      (f (ordInput F p)).read none = (F p.1).flowOrd p.2.1 p.2.2 := by
  have ht := (hF.analyticAt_ordInput ha hz t).continuousAt
  filter_upwards [ht.tendsto.eventually hp,
    hc.comp ht (RegPoint.isOpen_ordinary.mem_nhds ho),
    (continuousAt_fst.prodMk continuousAt_snd.snd) (hF.isOpen_ordinary.mem_nhds ⟨ha, hz⟩)]
  rintro p hp ho ⟨ha, hz⟩
  have hv := hF.valid _ ha
  have h := (hp (good_ofOrd hz)).passOrd hv (ordinary_ofOrd hz) ho
  dsimp only [ordInput] at h
  rw [read_ofOrd hz] at h
  rw [h.flowOrd hv]
  exact ⟨h, rfl⟩

theorem analyticAt_flowOrd (ha : a ∈ s) (hp : (F a).PassOrd z w t) :
    AnalyticAt ℝ (fun p : A × ℝ × Z => (F p.1).flowOrd p.2.1 p.2.2) (a, t, z) := by
  have hw := ordinary_ofOrd hp.right_mem
  obtain ⟨f, hf, hy, hm⟩ := hF.exists_analyticAt_flow ha hp.pass hw
  have ho : (f (ordInput F (a, t, z))).Ordinary := hy ▸ hw
  apply AnalyticAt.congr (f := fun p => (f (ordInput F p)).read none)
  · cd [RegPoint.analyticAt_read ho, hf, hF.analyticAt_ordInput ha hp.left_mem t]
    rfl
  · exact (hF.eventually_flowOrd_ext ha hp.left_mem hf.continuousAt ho hm).mono fun _ h => h.2

theorem analyticWithinAt_flow (ha : a ∈ s) (hp : (F a).Pass h x y t) (ho : y.Ordinary) :
    AnalyticWithinAt ℝ
      (fun p : A × ℝ × ℝ × RegPoint ι Z => (F p.1).flow p.2.1 p.2.2.1 p.2.2.2)
      {p | (F p.1).Good p.2.1 p.2.2.2} (a, h, t, x) := by
  obtain ⟨f, hf, hy, hm⟩ := hF.exists_analyticAt_flow ha hp ho
  refine hf.analyticWithinAt.congr_of_eventuallyEq ?_ ((hp.flow (hF.valid a ha)).trans hy.symm)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hm, continuousAt_fst (hF.isOpen.mem_nhds ha)] with p hp ha hx
  exact (hp hx).flow (hF.valid _ ha)

theorem eventually_passOrd (ha : a ∈ s) (hp : (F a).PassOrd z w t) :
    ∀ᶠ p in 𝓝 (a, t, z), (F p.1).PassOrd p.2.2 ((F p.1).flowOrd p.2.1 p.2.2) p.2.1 := by
  have hw := ordinary_ofOrd hp.right_mem
  obtain ⟨f, hf, hy, hm⟩ := hF.exists_analyticAt_flow ha hp.pass hw
  have ho : (f (ordInput F (a, t, z))).Ordinary := hy ▸ hw
  exact (hF.eventually_flowOrd_ext ha hp.left_mem hf.continuousAt ho hm).mono fun _ h => h.1

end FamilyOn

namespace Valid

variable (hR : R.Valid)
include hR

/-! ### Fixed system -/

theorem eventually_times (ht : t ∈ R.times h x) :
    ∀ᶠ p in 𝓝 (h, t, x), R.Good p.1 p.2.2 → p.2.1 ∈ R.times p.1 p.2.2 := by
  have hc : ContinuousAt (fun p => ((0 : ℝ), p)) (h, t, x) :=
    continuousAt_const.prodMk continuousAt_id
  exact hc.tendsto.eventually (hR.familyOn.eventually_times (mem_univ _) ht)

theorem continuousWithinAt_flow (ht : t ∈ R.times h x) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × RegPoint ι Z => R.flow p.1 p.2.1 p.2.2)
      {p | R.Good p.1 p.2.2} (h, t, x) := by
  exact (hR.familyOn.continuousWithinAt_flow (mem_univ (0 : ℝ)) ht).comp
    (continuousWithinAt_const.prodMk continuousWithinAt_id) (fun _ => id)

theorem analyticWithinAt_flow (hp : R.Pass h x y t) (ho : y.Ordinary) :
    AnalyticWithinAt ℝ
      (fun p : ℝ × ℝ × RegPoint ι Z => R.flow p.1 p.2.1 p.2.2)
      {p | R.Good p.1 p.2.2} (h, t, x) := by
  exact (hR.familyOn.analyticWithinAt_flow (mem_univ (0 : ℝ)) hp ho).comp
    (analyticAt_const.prod analyticAt_id).analyticWithinAt (fun _ => id)

theorem eventually_passOrd (hp : R.PassOrd z w t) :
    ∀ᶠ p in 𝓝 (t, z), R.PassOrd p.2 (R.flowOrd p.1 p.2) p.1 := by
  have hc : ContinuousAt (fun p => ((0 : ℝ), p)) (t, z) :=
    continuousAt_const.prodMk continuousAt_id
  exact hc.tendsto.eventually (hR.familyOn.eventually_passOrd (mem_univ _) hp)

theorem analyticAt_flowOrd (hp : R.PassOrd z w t) :
    AnalyticAt ℝ (fun p : ℝ × Z => R.flowOrd p.1 p.2) (t, z) := by
  exact (hR.familyOn.analyticAt_flowOrd (mem_univ (0 : ℝ)) hp).comp
    (analyticAt_const.prod analyticAt_id)

theorem hasDerivAt_flowOrd (hp : R.PassOrd z w t) :
    HasDerivAt (fun s => R.flowOrd s z) (R.vec w) t := by
  have ht := hp.pass.mem_times
  have hd := ((hR.arc_flow _ _).deriv ht
    (by rw [hp.pass.flow hR]; exact ordinary_ofOrd hp.right_mem)).hasDerivAt
      ((hR.isOpen_times _ _).mem_nhds ht)
  rw [hp.pass.flow hR, read_ofOrd hp.right_mem] at hd
  exact hd

/-! ### Preservation of extended symplectic forms -/

variable {Ω : Bil Z}

/-- For a differentiable family of regularized passages (in one fixed system), the
endpoint forms, extended by the clock and negative-energy pair, have equal pullbacks.
Here written with initial clock zero. -/
theorem pull2_pass (hΩ : R.Compatible Ω)
    {f g : A → RegPoint ι Z} {e T : A → ℝ}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (he : DifferentiableAt ℝ e a) (hT : DifferentiableAt ℝ T a)
    (hp : ∀ᶠ b in 𝓝 a, R.Pass (e b) (f b) (g b) (T b)) :
    pull2 (RegPoint.form Ω) g a =
      pull2 (RegPoint.form Ω) f a + wedge1 (fderiv ℝ T a) (fderiv ℝ e a) := by
  have h := hR.pull_extPass hΩ
    (hf.prodMk (he.prodMk (differentiableAt_const (0 : ℝ))))
    (hg.prodMk (he.prodMk hT)) (hp.mono fun _ h => extPass_iff.mpr h)
  refine bil_ext fun u v => ?_
  replace h := congrArg (fun B : Bil A => B u v) h
  simp only [pull2_apply, extForm, prodForm_apply] at h
  fd [hf, hg, he, hT] at h
  simp only [canon_real_apply, mul_zero, sub_zero, add_zero] at h
  simp only [add_apply, pull2_apply, wedge1_apply, h]
  ring

theorem pull_passOrd (hΩ : R.Compatible Ω)
    {f g : A → Z} {T : A → ℝ}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (hT : DifferentiableAt ℝ T a)
    (hp : ∀ᶠ b in 𝓝 a, R.PassOrd (f b) (g b) (T b)) :
    pull Ω (fderiv ℝ g a) =
      pull Ω (fderiv ℝ f a) +
        wedge1 (fderiv ℝ T a) (fderiv ℝ (fun b => R.H (f b)) a) := by
  have hp₀ := hp.self_of_nhds
  have h₁ := (hR.analyticAt_ofOrd hp₀.left_mem).differentiableAt
  have h₂ := (hR.analyticAt_ofOrd hp₀.right_mem).differentiableAt
  have he := (hR.analyticAt_H hp₀.left_mem).differentiableAt
  have h := hR.pull2_pass hΩ (h₁.comp a hf) (h₂.comp a hg) (he.comp a hf) hT
    (hp.mono fun _ h => h.pass)
  rw [pull2_comp _ h₁ hf, pull2_comp _ h₂ hg] at h
  conv at h =>
    lhs; rw [pull2, hR.pull2_ofOrd hΩ hp₀.right_mem]
  conv at h =>
    rhs; lhs; rw [pull2, hR.pull2_ofOrd hΩ hp₀.left_mem]
  exact h

/-- In particular, a fixed-time passage with ordinary endpoints is symplectic. -/
theorem preserves_flowOrd (hΩ : R.Compatible Ω) (hp : R.PassOrd z w t) :
    Preserves Ω Ω (fderiv ℝ (R.flowOrd t) z) := by
  have hd : DifferentiableAt ℝ (R.flowOrd t) z := by
    change DifferentiableAt ℝ (fun x => R.flowOrd t x) z
    cd [hR.analyticAt_flowOrd hp]
  have hc : ContinuousAt (fun x => (t, x)) z := continuousAt_const.prodMk continuousAt_id
  rw [preserves_iff, hR.pull_passOrd hΩ differentiableAt_id hd (differentiableAt_const t)
    (hc.tendsto.eventually (hR.eventually_passOrd hp)), fderiv_id, pull_id]
  exact bil_ext fun u v => by simp [wedge1_apply]

end Valid

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
