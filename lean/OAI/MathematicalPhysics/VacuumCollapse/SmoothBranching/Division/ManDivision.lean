module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Division by defining functions

Suppose `f` vanishes nondegenerately, and `g` vanishes where `f` vanishes.
Then the differential of `g` on this zero set is proportional to that
of `f`. Further, one can divide `g` by `f`, paying one degree of regularity.
We give the continuation `Division.quot f g` by a formula that works at all
such points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division

set_option autoImplicit false
@[expose] public section

noncomputable section

open Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def quot (f : E → ℝ) (g : E → F) (x : E) : F :=
  if f x = 0 then fderiv ℝ g x (Classical.epsilon (fun v => fderiv ℝ f x v = 1))
  else (f x)⁻¹ • g x

variable {f : E → ℝ} {g : E → F} {x : E} {k : ℕ∞ω}

theorem smul_quot (h : f x = 0 → g x = 0) : f x • quot f g x = g x := by
  by_cases h0 : f x = 0
  · rw [h0, zero_smul, h h0]
  · rw [quot, ite_eq_right h0, smul_inv_smul₀ h0]

private theorem exists_unit {L : E →L[ℝ] ℝ} (hL : L ≠ 0) : ∃ v, L v = 1 := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  exact ⟨(L v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

theorem quot_eq (h0 : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    {c : F} (h : ∀ v, fderiv ℝ g x v = fderiv ℝ f x v • c) :
    quot f g x = c := by
  rw [quot, ite_eq_left h0, h, Classical.epsilon_spec (exists_unit hn), one_smul]

/-- Vary the value of `f`, locally. -/
theorem section_exists [CompleteSpace E] (hk : k ≠ 0) (hf : ContDiffAt ℝ k f x)
    (hn : fderiv ℝ f x ≠ 0) :
    ∃ q : E × ℝ → E, ContDiffAt ℝ k q (x, f x) ∧
      (∀ᶠ y in 𝓝 x, q (y, f y) = y) ∧
      (∀ᶠ p in 𝓝 (x, f x), f (q p) = p.2) := by
  obtain ⟨v, hv⟩ := exists_unit hn
  let H (p : (E × ℝ) × ℝ) := p.1.1 + p.2 • v
  let S (p : (E × ℝ) × ℝ) := f (H p) - p.1.2
  let a : (E × ℝ) × ℝ := ((x, f x), 0)
  have hx : H a = x := by simp [H, a]
  have ha : S a = 0 := sub_eq_zero.mpr (congrArg f hx)
  have hf' : ContDiffAt ℝ k f (H a) := by rwa [hx]
  have hH : ContDiffAt ℝ k H a :=
    contDiffAt_fst.fst.add (contDiffAt_snd.smul contDiffAt_const)
  have hS : ContDiffAt ℝ k S a := (hf'.comp a hH).sub contDiffAt_fst.snd
  have hi : (fderiv ℝ S a ∘L .inr ℝ _ _).IsInvertible := by
    have hd := (hf'.differentiableAt hk).hasFDerivAt
    have ds := (hd.comp a (f := H) (hasFDerivAt_fst.fst.add
      (hasFDerivAt_snd.smul_const v))).sub hasFDerivAt_fst.snd
    change HasFDerivAt S _ _ at ds
    rw [ds.fderiv]
    refine ⟨.refl ℝ ℝ, ContinuousLinearMap.ext fun t => ?_⟩
    change t = fderiv ℝ f (H a) (0 + t • v) - 0
    rw [hx, zero_add, map_smul, hv, smul_eq_mul, mul_one, sub_zero]
  let α := hS.implicitFunction hk hi
  refine ⟨fun p => p.1 + α p • v, contDiffAt_fst.add
    ((hS.contDiffAt_implicitFunction hk hi).smul contDiffAt_const), ?_, ?_⟩
  · have ht : Tendsto (fun y => ((y, f y), 0)) (𝓝 x) (𝓝 a) :=
      (tendsto_id.prodMk_nhds hf.continuousAt).prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually (hS.eventually_apply_eq_iff_implicitFunction hk hi)]
      with y hy
    have : α (y, f y) = 0 := hy.mp (by rw [ha]; simp [S, H])
    rw [this, zero_smul, add_zero]
  · filter_upwards [hS.eventually_apply_implicitFunction hk hi] with p hp
    exact sub_eq_zero.mp (hp.trans ha)

omit [NormedSpace ℝ F] in
private theorem via_section [CompleteSpace E]
    (hk : k ≠ 0) (hf : ContDiffAt ℝ k f x) (h0 : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    ∃ q : E × ℝ → E, ContDiffAt ℝ k q (x, 0) ∧ q (x, 0) = x ∧
      ∀ᶠ y in 𝓝 x, g y = g (q (y, f y)) - g (q (y, 0)) := by
  obtain ⟨q, hc, hq, hp⟩ := section_exists hk hf hn
  have hx := hq.self_of_nhds
  rw [h0] at hc hx hp
  refine ⟨q, hc, hx, ?_⟩
  have ht : Tendsto (fun y => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hct := hc.continuousAt.tendsto
  rw [hx] at hct
  filter_upwards [hq, ht.eventually hp, ht.eventually (hct.eventually he)] with y hq hp he
  rw [hq, he hp, sub_zero]

private theorem via_derivative {G : E × ℝ → F}
    (hf : DifferentiableAt ℝ f x) (h0 : f x = 0) (hd : DifferentiableAt ℝ G (x, 0))
    (he : ∀ᶠ y in 𝓝 x, g y = G (y, f y) - G (y, 0)) (v : E) :
    fderiv ℝ g x v = fderiv ℝ f x v • fderiv ℝ G (x, 0) (0, 1) := by
  have hd' : HasFDerivAt G (fderiv ℝ G (x, 0)) (x, f x) := by
    rw [h0]; exact hd.hasFDerivAt
  have h := hd'.comp x (f := fun y => (y, f y)) ((hasFDerivAt_id x).prodMk hf.hasFDerivAt)
  have hz := hd.hasFDerivAt.comp x (f := fun y => (y, 0))
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ _))
  rw [((h.sub hz).congr_of_eventuallyEq he).fderiv]
  change fderiv ℝ G _ (v, fderiv ℝ f x v) - fderiv ℝ G _ (v, 0) = _
  rw [← map_sub, ← map_smul]
  congr 1
  ext <;> simp

theorem fderiv_eq_smul_quot [CompleteSpace E]
    (hf : ContDiffAt ℝ 1 f x) (h0 : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (hg : DifferentiableAt ℝ g x) (he : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0)
    (v : E) :
    fderiv ℝ g x v = fderiv ℝ f x v • quot f g x := by
  obtain ⟨q, hq, hx, he⟩ := via_section one_ne_zero hf h0 hn he
  have hg' : DifferentiableAt ℝ g (q (x, 0)) := by rwa [hx]
  have h := via_derivative (hf.differentiableAt one_ne_zero) h0
    (hg'.comp _ (hq.differentiableAt one_ne_zero)) he
  rw [quot_eq h0 hn h]
  exact h v

theorem contDiffAt_quot_of_ne (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) (hne : f x ≠ 0) :
    ContDiffAt ℝ k (quot f g) x :=
  ((hf.inv hne).smul hg).congr_of_eventuallyEq <|
    (hf.continuousAt.eventually_ne hne).mono fun _ hy => ite_eq_right hy

variable [FiniteDimensional ℝ E] [CompleteSpace F]

private theorem via_secant {n : ℕ} {G : E × ℝ → F}
    (hf : ContDiffAt ℝ ((n : ℕ∞ω) + 1) f x) (h0 : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (hc : ContDiffAt ℝ ((n : ℕ∞ω) + 1) G (x, 0))
    (he : ∀ᶠ y in 𝓝 x, g y = G (y, f y) - G (y, 0)) :
    ContDiffAt ℝ n (quot f g) x := by
  have h1 : (n : ℕ∞ω) + 1 ≠ 0 := by simp
  have hfin : (n : ℕ∞ω) + 1 ≠ ∞ := by simp
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hc.eventually hfin)
  obtain ⟨K, hK, hx, hKU⟩ := exists_compact_subset ho hx
  have hd : ∀ p ∈ K, ContDiffAt ℝ ((n : ℕ∞ω) + 1) G p :=
    fun _ hp => hU (hKU hp)
  obtain ⟨S, hs, hsec, hdiag⟩ := PDE.exists_secant n hK hd
  have hp : ContDiffAt ℝ n (fun y => (y, f y)) x :=
    contDiffAt_id.prodMk (hf.of_le le_self_add)
  have hz : ContDiffAt ℝ n (fun y : E => (y, (0 : ℝ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ((hs.contDiffAt.comp x (hp.prodMk hz)).clm_apply
    (contDiffAt_const (c := (0, 1)))).congr_of_eventuallyEq ?_
  have ht : Tendsto (fun y => (y, f y)) (𝓝 x) (𝓝 (x, 0)) := by
    simpa only [h0] using hp.continuousAt.tendsto
  have hm : K ∈ 𝓝 (x, 0) := mem_interior_iff_mem_nhds.mp hx
  filter_upwards [ht.eventually (eventually_mem_set.mpr hm),
    hz.continuousAt.eventually (eventually_mem_set.mpr hm),
    hf.eventually hfin, (hf.continuousAt_fderiv h1).eventually_ne hn, he.eventually_nhds]
      with y hp hz hf hn he
  change quot f g y = S ((y, f y), (y, 0)) (0, 1)
  by_cases hy : f y = 0
  · rw [hy, hdiag _ hz]
    exact quot_eq hy hn (via_derivative (hf.differentiableAt h1) hy
      ((hd _ hz).differentiableAt h1) he)
  · have hv : (y, f y) - (y, (0 : ℝ)) = f y • (0, (1 : ℝ)) := by ext <;> simp
    rw [quot, ite_eq_right hy, he.self_of_nhds, hsec _ hp _ hz, hv, map_smul,
      inv_smul_smul₀ hy]

theorem contDiffAt_quot (hk : k ≤ ∞)
    (hf : ContDiffAt ℝ (k + 1) f x) (hg : ContDiffAt ℝ (k + 1) g x)
    (hn : fderiv ℝ f x ≠ 0) (he : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    ContDiffAt ℝ k (quot f g) x := by
  by_cases h0 : f x = 0
  · obtain ⟨q, hq, hx, he⟩ := via_section (by simp) hf h0 hn he
    have hd : ContDiffAt ℝ (k + 1) g (q (x, 0)) := by rwa [hx]
    have hc := hd.comp _ hq
    have aux (n : ℕ) (hnk : (n : ℕ∞ω) ≤ k) : ContDiffAt ℝ n (quot f g) x :=
      via_secant (hf.of_le (by gcongr)) h0 hn (hc.of_le (by gcongr)) he
    cases k with
    | top => exact False.elim ((by decide : ¬ (⊤ : ℕ∞ω) ≤ ∞) hk)
    | coe k =>
      cases k with
      | top => exact contDiffAt_infty.mpr (fun n => aux n (WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞)))))
      | coe n => exact aux n le_rfl
  · exact contDiffAt_quot_of_ne (hf.of_le le_self_add) (hg.of_le le_self_add) h0

theorem continuousAt_quot (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hn : fderiv ℝ f x ≠ 0) (he : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    ContinuousAt (quot f g) x := by
  rw [← zero_add (1 : ℕ∞ω)] at hf hg
  exact (contDiffAt_quot (by decide) hf hg hn he).continuousAt

variable {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem fderiv_eq_quot_smul [CompleteSpace E]
    (hf : ContDiffAt ℝ 1 f x) (h0 : f x = 0) (hn : fderiv ℝ f x ≠ 0)
    (hu : DifferentiableAt ℝ u x) (he : ∀ᶠ y in 𝓝 x, f y = 0 → u y = 0) :
    fderiv ℝ u x = quot f u x • fderiv ℝ f x := by
  refine ContinuousLinearMap.ext fun v => ?_
  exact (fderiv_eq_smul_quot hf h0 hn hu he v).trans (mul_comm ..)

omit [FiniteDimensional ℝ E] in
theorem quot_mul (h : f x = 0 → u x = 0) : quot f u x * f x = u x :=
  (mul_comm ..).trans (smul_quot h)

theorem quot_pos (hf : ContDiffAt ℝ 1 f x) (hu : ContDiffAt ℝ 1 u x)
    (hn : fderiv ℝ f x ≠ 0) (hm : fderiv ℝ u x ≠ 0) (h0 : f x = 0)
    (hs : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, 0 < c ∧ u y = c * f y) :
    0 < quot f u x := by
  have he : ∀ᶠ y in 𝓝 x, f y = 0 → u y = 0 :=
    hs.mono fun y ⟨_, _, hy⟩ h => by rw [hy, h, mul_zero]
  by_contra! h
  rcases h.eq_or_lt with h | h
  · exact hm (by rw [fderiv_eq_quot_smul hf h0 hn
      (hu.differentiableAt one_ne_zero) he, h, zero_smul])
  · have hz : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hs, he, (continuousAt_quot hf hu hn he).eventually
        (gt_mem_nhds h)] with y hs he hq
      obtain ⟨c, hc, hy⟩ := hs
      by_contra hne
      exact ((show quot f u y < 0 from hq).trans hc).ne
        (mul_right_cancel₀ hne ((quot_mul he).trans hy))
    exact hn (hz.fderiv_eq.trans (by simp))

theorem eventually_pos_mul (hf : ContDiffAt ℝ 1 f x) (hu : ContDiffAt ℝ 1 u x)
    (hn : fderiv ℝ f x ≠ 0) (h0 : f x = 0)
    (he : ∀ᶠ y in 𝓝 x, f y = 0 → u y = 0)
    {c : ℝ} (hc : 0 < c) (hd : fderiv ℝ u x = c • fderiv ℝ f x) :
    ∀ᶠ y in 𝓝 x, ∃ d : ℝ, 0 < d ∧ u y = d * f y := by
  have eq : quot f u x = c := quot_eq h0 hn fun v => by rw [hd]; exact mul_comm ..
  have hp : 0 < quot f u x := eq.symm ▸ hc
  filter_upwards [he, (continuousAt_quot hf hu hn he).eventually (lt_mem_nhds hp)] with y he hp
  exact ⟨_, hp, (quot_mul he).symm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division
