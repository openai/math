module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep.Strength

/-!
# Common weaker windows
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep

open P1 P2 P4 Stars Recovery Real smoothTransition Filter Set
open scoped NNReal Topology

variable {F : Level}

private lemma bracket (L u : ℝ) (p : Window) {ε : ℝ} (hε : 0 < ε) :
    let w := send L u p
    ∃ r s : Window, r ≤ w ∧ w ≤ s ∧ w.mass < r.mass + ε ∧ s.mass < w.mass + ε ∧
      ∀ᶠ x in 𝓝 u, r ≤ send L x p ∧ send L x p ≤ s := by
  intro w
  obtain ⟨R,hR⟩ := p.support_bound
  let a := u-R-1
  let b := u+R+1
  let k := Window.plateau a b 1
  have hs {x t} (hx : x ∈ Ioo (u-1) (u+1)) (ht : 0 < send L x p t) : t ∈ Icc a b := by
    rw [send_apply] at ht
    have h := abs_le.mp (hR _ (pos_of_mul_pos_right ht (exp_pos _).le))
    exact ⟨by unfold a; linarith [hx.1], by unfold b; linarith [hx.2]⟩
  have hu : u ∈ Ioo (u-1) (u+1) := by simp
  let d := ε/(2*k.mass+1)
  have hd : 0 < d := div_pos hε (by have := k.mass_nonneg; linarith)
  let f (t : ℝ) := (w t - d) * smoothTransition ((w t - d)/d)
  have hf0 (t) (ht : w t ≤ d) : f t = 0 := by
    simp [f, zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le)]
  have hf (t) : 0 ≤ f t := by
    rcases le_total (w t) d with h|h
    · rw [hf0 t h]
    · exact mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _)
  let r : Window := ⟨f, hf, (w.smooth.sub contDiff_const).mul
      (smoothTransition.contDiff.comp ((w.smooth.sub contDiff_const).div_const _)),
    w.compact.mono' fun t ht ↦ subset_closure fun he ↦ ht (hf0 t (he.trans_le hd.le))⟩
  let d' : ℝ≥0 := ⟨2*d, by positivity⟩
  let z := d' • k
  have hz : z.mass < ε := by
    rw [Window.mass_smul]
    have := div_mul_cancel₀ ε (by have := k.mass_nonneg; positivity : 2*k.mass+1 ≠ 0)
    change 2*d*k.mass < ε
    change d * _ = ε at this
    linarith
  have hev : ∀ᶠ x in 𝓝 u, r ≤ send L x p ∧ send L x p ≤ w+z := by
    have ho : IsOpen {z : ℝ × ℝ | |w z.2 - send L z.1 p z.2| < d} := by
      apply isOpen_lt _ continuous_const
      simp_rw [send_apply]
      exact ((w.continuous.comp continuous_snd).sub
        (Continuous.mul (by fun_prop) (p.continuous.comp (continuous_snd.sub continuous_fst)))).abs
    obtain ⟨s,t,os,_,us,it,h⟩ := generalized_tube_lemma (isCompact_singleton (x := u))
      (isCompact_Icc (a := a) (b := b)) ho (by simp [prod_subset_iff, w, hd])
    filter_upwards [os.mem_nhds (us rfl), Ioo_mem_nhds hu.1 hu.2] with x xs hx
    have hdif {v} (hv : v ∈ Icc a b) :=
      abs_lt.mp (show |w v - send L x p v| < d from @h (x,v) ⟨xs,it hv⟩)
    constructor
    · intro t
      change f t ≤ send L x p t
      rcases le_total (w t) d with h|h
      · rw [hf0 t h]; exact (send L x p).nonneg _
      exact (mul_le_of_le_one_right (sub_nonneg.mpr h) (smoothTransition.le_one _)).trans
        (by linarith [hdif (hs hu (hd.trans_le h))])
    · intro t
      rcases le_or_gt (send L x p t) 0 with h|h
      · exact h.trans ((w+z).nonneg _)
      change send L x p t ≤ w t + 2*d*k t
      rw [show k t = 1 from Window.plateau_one zero_lt_one (hs hx h)]
      linarith [hdif (hs hx h)]
  have h0 := hev.self_of_nhds
  refine ⟨_, _, h0.1, h0.2, ?_, by simpa, hev⟩
  have hw : w ≤ r + z := by
    intro t
    rcases le_or_gt (w t) 0 with h|h
    · exact h.trans ((r+z).nonneg _)
    change w t ≤ f t + 2*d*k t
    rw [show k t = 1 from Window.plateau_one zero_lt_one (hs hu h)]
    rcases le_total (w t) (2*d) with ht|ht
    · linarith [hf t]
    have : 1 ≤ (w t - d)/d := by rw [le_div_iff₀ hd]; linarith
    unfold f
    rw [one_of_one_le this]
    linarith
  apply lt_of_le_of_lt (Window.mass_mono hw)
  simpa

lemma link (γ : F.G) (w v : Window) (L u b : ℝ)
    (h : b < (ink γ (send L u w) - ink γ (send L u v)).mu) :
    ∀ᶠ x in 𝓝 u, ∃ a c : Window,
      (a ≤ send L u w ∧ a ≤ send L x w) ∧ (send L u v ≤ c ∧ send L x v ≤ c) ∧
      b ≤ (ink γ a - ink γ c).mu := by
  have hk : (0:ℝ) < Nat.card F.G := by exact_mod_cast Nat.card_pos
  have eq (p q : Window) :
      (ink γ p - ink γ q).mu = (p.mass-q.mass)/Nat.card F.G := by
    rw [Seam.toProfile_sub, Profile.mu_sub, mu_ink, mu_ink, sub_div]
  rw [eq,lt_div_iff₀ hk] at h
  have he := half_pos (sub_pos.mpr h)
  obtain ⟨a,_,au,_,am,_,ha⟩ := bracket L u w he
  obtain ⟨_,c,_,cu,_,cm,hc⟩ := bracket L u v he
  filter_upwards [ha,hc] with x ha hc
  refine ⟨a,c,⟨au,ha.1⟩,⟨cu,hc.2⟩,?_⟩
  rw [eq,le_div_iff₀ hk]
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Sweep
