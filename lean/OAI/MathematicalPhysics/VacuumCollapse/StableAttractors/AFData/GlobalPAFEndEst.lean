module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFReg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFEnvelope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntHOnSym

-- internal

/-!
# Asymptotically flat end estimates

Uniform symbol bounds associated with the weighted norms, for Q5.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData

set_option autoImplicit false

open Global.Q

open AFWeight Gauge

-- begin internal

open Filter

section
variable {E : Type} [NormedAddCommGroup E]
  {f : ℋ (X 3 → E)} {a : ℋ ℝ}

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {j : ℕ}

private theorem ob_hd (h : ∀ y : ℋ (X 3), Ev (y ∈ annulus) → OB j f y a) :
    HDom j f annulus a := by
  have hs : IsCompact (closure annulus) := (bounded_zone 1).isCompact_closure
  obtain ⟨hm, hd⟩ := hOn_sym hs (.all (fun hx => subset_closure hx)) h
  exact ⟨hm, hd⟩

private theorem radius_split (i : ℋ ℕ) :
    (∃ k : ℕ, Ev (i = k)) ∨ ∀ r : ℝ, Ev (r ≤ radius i) := by
  by_cases h : ∀ r : ℝ, Ev (r ≤ radius i)
  · exact .inr h
  · left
    push Not at h
    obtain ⟨r, hr⟩ := h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2)
    suffices hb : Ev (i ∈ Set.Iic n) by
      obtain ⟨_, _, he⟩ := Ev.exists_mem_const (Set.finite_Iic n) hb
      exact ⟨_, he⟩
    change Ev (i ≤ n)
    refine ((Ev.not_iff.mpr hr).mono fun he => ?_)
    by_contra! h
    exact he (hn.le.trans (by rw [radius_eq]; exact pow_le_pow_right₀ (by norm_num) (by omega)))

private theorem mem_of_end {δ δ' : ℝ} (hlt : δ < δ') {g : X 3 → E}
    (hc : ContDiff ℝ j g)
    (h : ∀ D : ℋ ℝ, (∀ r : ℝ, Ev (r ≤ D)) →
      HDom j (fun x => g (D • x)) annulus (D ^ δ)) :
    WMem j δ' g := by
  suffices hb : WDom .sup j δ g 1 from (hb.wloosen (m' := .l2) hlt).has_std
  apply RDom.wsup_of
  intro i
  rcases radius_split i with ⟨k, hk⟩ | hi
  · have hm : HOn j (piece δ g k) (zone k) := by
      have hf : ContDiff ℝ j (piece δ g k) :=
        contDiff_const.smul (hc.comp (contDiff_id.const_smul (radius k)))
      exact (COn.hOn (fun _ _ => hf.contDiffAt) (bounded_zone k).isCompact_closure).mono
        subset_closure
    exact ((RDom.hConst hm).hMono (hk.mono fun he => by rw [he])).congr
      (hk.mono fun he => by rw [he])
  · have hz : Ev (zone i ⊆ annulus) := by
      evt [hi 2] with he
      revert he
      cases i
      · rw [radius]
        exact fun hh => False.elim ((by norm_num : ¬(2 : ℝ) ≤ 1) hh)
      · exact fun _ => le_rfl
    exact (((h _ hi).hMono hz).smul (Dom.refl (a := radius i ^ (-δ)))).congr_right
      (Ev.all (by intro; rw [← Real.rpow_add (radius_pos _), neg_add_cancel, Real.rpow_zero]))

end

-- end internal

/-- A sufficient condition for validity using symbol bounds:
first-order Schwarzschild with symbol-class errors of order −2 (k: −3).
Only need the estimates along sequences going to infinity.
No global bound assumed. -/
theorem valid_of_end {J : ℕ} {d : AFData}
    (hh : ContDiff ℝ J d.data.1)
    (hk : ContDiff ℝ ((J-1 : ℕ) : WithTop ℕ∞) d.data.2)
    (hpos : ∀ x, (d.data.1 x).PosDef)
    (hsym : ∀ x, (d.data.2 x).Symm)
    (hc : ∀ x, ConstraintsAt 0 d.data.1 d.data.2 x)
    (hend : ∀ (D : ℋ ℝ), (∀ r : ℝ, Ev (r ≤ D)) →
      ∀ y : ℋ (X 3), Ev (1/2 ≤ len y ∧ len y ≤ 2) →
        OB J (fun z => d.data.1 (D • z) -
          (1 + 2*d.mass / len (D • z)) • Mat.one 3) y (D⁻¹ ^ 2) ∧
        OB ((J-1 : ℕ) : ℕ∞) (fun z => d.data.2 (D • z)) y (D⁻¹ ^ 3)) :
    d.Valid J := /-impl-/ by
  have hb : annulus ⊆ {x | 1/2 ≤ len x ∧ len x ≤ 2} :=
    fun _ hx => ⟨hx.1.le, hx.2.le⟩
  refine ⟨mem_of_end (δ := -2) (by norm_num) ?_ ?_,
    mem_of_end (δ := -3) (by norm_num) hk ?_, hpos, hsym, hc⟩
  · exact hh.sub ((contDiff_const.add (contDiff_const.mul
      (mass_profile_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)))).smul contDiff_const)
  · intro D hD
    have hu := ob_hd (fun y hy => (hend D hD y (hy.mono fun h => hb h)).1)
    refine (hu.hEq ?_).congr_right ?_
    · evt [hD 4] with hd
      intro z hz
      have h1 : 1 ≤ len (D • z) - 1 := by
        have h := mul_le_mul hd hz.1.le (by norm_num) (by linarith only [hd])
        rw [len_smul, abs_of_nonneg (by linarith only [hd])]
        linarith only [h]
      dsimp only [rem, g1]
      rw [Real.smoothTransition.one_of_one_le h1, mul_one_div]
    · evt [hD 0] with hd
      rw [Real.rpow_neg hd, Real.rpow_two, inv_pow]
  · intro D hD
    have hu := ob_hd (fun y hy => (hend D hD y (hy.mono fun h => hb h)).2)
    refine hu.congr_right ?_
    evt [hD 0] with hd
    rw [Real.rpow_neg hd, Real.rpow_ofNat, inv_pow]

-- begin internal

private theorem ratio_control {k : ℋ ℕ} {D : ℋ ℝ} {y : ℋ (X 3)} {x : X 3}
    (hD : Ev (0 < D)) (hc : Cv ((D / radius k) • y) x)
    (h : ordinary.Dom D 1 ∨ ordinary.Dom (1 : ℋ ℝ) (len y)) :
    ordinary.Dom (D / radius k) 1 := by
  rcases h with h | h
  · apply h.mono_left
    evt []
    rw [norm_div, Real.norm_of_nonneg (radius_pos _).le]
    exact div_le_self (norm_nonneg _) (radius_ge _)
  · have hl := (hc.post continuous_len.continuousAt).dom
    have hm : ordinary.Dom (D / radius k) ((D / radius k) * len y) :=
      (h.mul_left _).congr (Ev.all (mul_one _))
    apply hm.trans (hl.congr ?_)
    evt [hD]
    rw [len_smul, abs_of_pos (div_pos hD (radius_pos _))]

private theorem ob_zoom {J i : ℕ} (hi : i + 2 ≤ J) {δ : ℝ} (hδ : δ ≤ 0)
    {f : ℋ (X 3 → Mat 3)} {ε D : ℋ ℝ} {y : ℋ (X 3)}
    (h : WDom .l2 J δ f ε)
    (hD : Ev (0 < D)) (hy : ordinary.Dom D 1 ∨ ordinary.Dom (1 : ℋ ℝ) (len y)) :
    OB i (fun z => f (D • z)) y (D ^ δ * ε) := by
  obtain ⟨k, x, hx, hc⟩ := exists_chart (D • y)
  have hl := h.wdyad (goodPt_zone (hx.mono fun h => subset_closure h))
  let r : ℋ ℝ := D / radius k
  have hc' : Cv (r • y) x := Cv.congr_ev hc (Ev.all (by intro; rw [smul_smul, ← div_eq_inv_mul]))
  have he : Ev ((fun z => f (D • z)) = ((fun z => f (radius k • z)) ∘ fun z => r • z)) := by
    evt []
    funext z
    rw [Function.comp_apply, smul_smul]
    dsimp only [r]
    rw [mul_div_cancel₀ _ (radius_pos _).ne']
  constructor
  · intro n hn
    have hn' : n ≤ i := by exact_mod_cast hn
    have hca := hl.cAt hc' (k := n) (by omega)
    evt [he, hca]
    rw [he]
    exact hca.comp y (contDiffAt_id.const_smul r)
  · intro w hw _
    have hw' : w.length ≤ i := by exact_mod_cast hw
    have hb := hl.pds_dom hc' (w := w) (by omega)
    have hr : ordinary.Dom r 1 := ratio_control hD hc' hy
    have hd : ordinary.Dom D (radius k) :=
      ((hr.mul_right (radius k)).congr
        (Ev.all (div_mul_cancel₀ _ (radius_pos _).ne'))).congr_right (Ev.all (one_mul _))
    have ht := hb.trans ((hd.rpow_nonpos hD (Ev.all (radius_pos _).le) hδ).mul_left _)
    refine (((hr.pow w.length).smul ht).congr ?_).congr_right ?_
    · evt [he]
      rw [he]
      let g := (fun z => f (radius k • z))
      exact (congrFun (pds_comp_smul w g r) y).symm
    · evt []
      simp [mul_comm]

-- end internal

/-- Weighted error estimates. When D≫1 we require y bounded
away from zero. -/
theorem ob_of_gap {J i : ℕ} (hi : i + 8 ≤ J)
    {d d₀ : ℋ AFData} {ε D : ℋ ℝ} {y : ℋ (X 3)}
    (hd : Ev (d.Valid J)) (hd₀ : Ev (d₀.Valid J))
    (hm : Ev (d.mass = d₀.mass))
    (hg : Ev (gap J d d₀ ≤ ε))
    (hD : Ev (0 < D))
    (h : ordinary.Dom D 1 ∨ ordinary.Dom (1 : ℋ ℝ) (len y)) :
    OB i (fun z => d.data.1 (D • z) - d₀.data.1 (D • z)) y (D ^ (-3/2 : ℝ) * ε) ∧
    OB i (fun z => d.data.2 (D • z) - d₀.data.2 (D • z)) y (D ^ (-5/2 : ℝ) * ε) := /-impl-/ by
  let S := space .l2 J (-3/2) (Mat 3)
  let T := space .l2 (J-1) (-5/2) (Mat 3)
  have he : Ev (S.Bd ε (d.data.1 - d₀.data.1) ∧ T.Bd ε (d.data.2 - d₀.data.2)) := by
    evt [hd, hd₀, hm, hg]
    have h₁ := S.sub hd.remMem hd₀.remMem
    have h₂ := T.sub hd.kMem hd₀.kMem
    rw [show d.data.1 - d₀.data.1 = d.rem - d₀.rem by
      funext x; simp only [Pi.sub_apply, rem, hm, sub_sub_sub_cancel_right]]
    have hl : S.size (d.rem - d₀.rem) + T.size (d.data.2 - d₀.data.2) ≤ ε := by
      rwa [gap, hm, sub_self, abs_zero, zero_add] at hg
    exact ⟨⟨h₁, (le_add_of_nonneg_right (T.nonneg h₂)).trans hl⟩,
      ⟨h₂, (le_add_of_nonneg_left (S.nonneg h₁)).trans hl⟩⟩
  obtain ⟨h₁, h₂⟩ := Ev.and_iff.mp he
  exact ⟨ob_zoom (by omega) (by norm_num) (RDom.of_bd h₁) hD h,
    ob_zoom (by omega) (by norm_num) (RDom.of_bd h₂) hD h⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData
