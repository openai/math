module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPatch

-- internal

/-!
# Paraproduct: main estimates

Torus counterpart of V §A4 items 1 (operator bound, here for
continuous coefficient) and 2: `op_para` and `op_para_sub_mulD`.
For symbols see `Micro`.

`para c b f u` is defined in `Basic`. Parameters:
* c is the cone cover. The samples condition tells which inputs suffice
  for an output restriction.
* b : ℕ is the coarse dyadic frequency index (V's n₀). The coarse term
  is included, so constants are exact multipliers.

Always bilinear and local on distributions; bounded on any Sobolev
level with continuous coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

public section
noncomputable section

variable {d : ℕ}

section Bilinear

variable (c : ConeCover d) (b : ℕ) {f g u v : D d}

theorem Slow.paraproduct (hf : Slow f) (hu : Slow u) : Slow (para c b f u) := /-impl-/ by
  exact Slow.sum _ fun i _ => c.slow_localize i ((c.stub i).slow_para b hf hu)

theorem para_smul_right (z : ℂ) (f u : D d) :
    para c b f (z • u) = z • para c b f u := /-impl-/ by
  simp only [para, Stub.para_smul_right, ConeCover.localize_smul, Finset.smul_sum]

theorem para_smul_left (z : ℂ) (f u : D d) :
    para c b (z • f) u = z • para c b f u := /-impl-/ by
  simp only [para, Stub.para_smul_left, ConeCover.localize_smul, Finset.smul_sum]

@[simp] theorem para_zero_right (f : D d) : para c b f 0 = 0 := /-impl-/ by
  simpa only [zero_smul] using para_smul_right c b 0 f f

@[simp] theorem para_zero_left (u : D d) : para c b 0 u = 0 := /-impl-/ by
  simpa only [zero_smul] using para_smul_left c b 0 u u

theorem para_add_right (hf : Slow f) (hu : Slow u) (hv : Slow v) :
    para c b f (u + v) = para c b f u + para c b f v := /-impl-/ by
  unfold para
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Stub.para_add_right _ _ hf hu hv]
  exact c.localize_add i ((c.stub i).slow_para b hf hu) ((c.stub i).slow_para b hf hv)

theorem para_add_left (hf : Slow f) (hg : Slow g) (hu : Slow u) :
    para c b (f + g) u = para c b f u + para c b g u := /-impl-/ by
  unfold para
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Stub.para_add_left _ _ hf hg hu]
  exact c.localize_add i ((c.stub i).slow_para b hf hu) ((c.stub i).slow_para b hg hu)

theorem para_sub_right (hf : Slow f) (hu : Slow u) (hv : Slow v) :
    para c b f (u - v) = para c b f u - para c b f v := /-impl-/ by
  rw [eq_sub_iff_add_eq, ← para_add_right _ _ hf (hu.sub hv) hv, sub_add_cancel]

theorem para_sub_left (hf : Slow f) (hg : Slow g) (hu : Slow u) :
    para c b (f - g) u = para c b f u - para c b g u := /-impl-/ by
  rw [eq_sub_iff_add_eq, ← para_add_left _ _ (hf.sub hg) hg hu, sub_add_cancel]

theorem conjD_para (f u : D d) :
    conjD (para c b f u) = para c b (conjD f) (conjD u) := /-impl-/ by
  have h (p : Fin c.N → D d) : conjD (∑ i, p i) = ∑ i, conjD (p i) := by
    funext k
    simp [conjD]
  simp_rw [para, h, ConeCover.conjD_localize, Stub.conj_para]

theorem para_const (z : ℂ) (hu : Slow u) :
    para c b (fc (fun _ => z)) u = z • u := /-impl-/ by
  simp_rw [para, fc_const, fun a : Stub d => a.para_const_single b z hu]
  exact c.sum_localize (hu.smul z)

end Bilinear

section Local

variable {c : ConeCover d} {s t : Set (X d)} {f g u v : D d}

theorem ConeCover.Valid.samples_self (hc : c.Valid s) : c.Samples s s := /-impl-/ by
  exact fun i _ hx hw _ hz => hc.add_shift i (subset_closure hx) hw hz

theorem ConeCover.Samples.mono {s' t' : Set (X d)} (hc : c.Samples s t)
    (hs : cell s' ⊆ cell s) (ht : cell t ⊆ cell t') : c.Samples s' t' := /-impl-/
  fun i x hx hw w hz => ht (hc i x (hs hx) hw w hz)

/-- The output on s is determined by both inputs on t, if the stencil
samples only t when evaluating on s. -/
theorem EqIn.paraproduct (b : ℕ) (hc : c.Samples s t)
    (hf : Slow f) (hg : Slow g) (hu : Slow u) (hv : Slow v)
    (hfg : EqIn f g t) (huv : EqIn u v t) :
    EqIn (para c b f u) (para c b g v) s := /-impl-/
  ConeCover.para_local b hc hf hg hu hv hfg huv

end Local

/-- Order zero on all Sobolev levels. -/
theorem op_para (d : ℕ) (s : ℝ) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (b : ℕ) ⦃f A⦄, CBdD 0 f A →
      (tor d).Op s (tor d) s (para c b f) (C * (c.cost N * 2^b)^N * A) := /-impl-/ by
  obtain ⟨P, HP⟩ := bd_para_bill d s
  obtain ⟨N, C, hC, H⟩ := P.poly
  refine ⟨N, C, hC, fun c b f A hf => ⟨
    fun hu hv => para_add_right _ _ hf.has.slow hu.slow hv.slow,
    fun z _ _ => para_smul_right _ _ z _ _, fun hu => ?_⟩⟩
  apply (HP (c.fits_tabB b) (c.coarse_tabB b) hf hu).mono
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (H _) hf.nonneg) hu.nonneg

theorem bd_para_sob (d : ℕ) (r s : ℝ) (hr : d / 2 < r) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (b : ℕ) ⦃f u A B⦄,
      (tor d).Bd r f A → (tor d).Bd s u B →
      (tor d).Bd s (para c b f u) (C * (c.cost N * 2^b)^N * A * B) := /-impl-/ by
  obtain ⟨N, C, hC, H⟩ := op_para d s
  obtain ⟨D, hD, HD⟩ := cBdD_of_bd d 0 (s := r) (by simpa using hr)
  refine ⟨N, C*D, mul_pos hC hD, fun c b f u A B hf hu => ?_⟩
  exact ((H c b (HD hf)).bd hu).mono (le_of_eq (by ring))

/-- Direct comparison with ordinary multiplication. Here b is the coarse
dyadic index; any ε as indicated, in particular ε=0 whenever s-a < .8 r. -/
theorem op_para_sub_mulD (d r : ℕ) (a s ε : ℝ)
    (hs : 0 ≤ s) (hsr : s ≤ r) (he : 0 ≤ ε)
    (h₁ : ε ≤ 0.8 * (r - s)) (h₂ : ε < 0.8 * r - s + a) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (c : ConeCover d) (b : ℕ) ⦃f A⦄, CBdD r f A →
      (tor d).Op a (tor d) s (fun u => para c b f u - mulD f u)
        (C * c.cost N ^ N * ((2:ℝ)^b) ^ (-ε) * A) := /-impl-/ by
  obtain ⟨Q, HQ⟩ := Stub.bd_para_diff d r a s ε hs hsr he h₁ h₂
  obtain ⟨P, HP⟩ := ConeCover.bd_patch d s
  obtain ⟨N, C, hC, H⟩ := (P * Q).poly
  have hra : 0 ≤ ↑r + a := by linarith only [hs, hsr, h₂, he]
  refine ⟨N, C, hC, fun c b f A hf => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    rw [para_add_right _ _ hf.has.slow hu.slow hv.slow,
      mulD_add (hf.has.compat hu hra) (hf.has.compat hv hra)]
    abel
  · intro z u _
    rw [para_smul_right, mulD_smul, smul_sub]
  · intro u B hu
    have hm := hf.has_mulD (hu.has.lower (neg_le_iff_add_nonneg'.mpr hra)) (by simp)
    rw [para_sub c b hf.has.slow hu.has.slow hm.slow]
    apply (HP c.fits_tab (fun i => HQ c.tab _ (c.fits_tab.aperture i) b hf hu)).mono
    simp only [← mul_assoc]
    have := hf.nonneg
    have := hu.nonneg
    gcongr ?_ * _ * _ * _
    exact H c.tab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
