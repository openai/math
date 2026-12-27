module

public import OAI.NumberTheory.BirchSwinnertonDyer.DisplacementKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement.Explicit


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.MeasureTheory MeasureTheory Displacement

variable {F : Level} {p q : Profile}

lemma potential_nonneg (hp : 0 ≤ p) (w : Place F) (x : F.Time) :
    0 ≤ potential F w p x := by
  exact mul_nonneg x.R_pos.le (integral_nonneg fun _ => hp _)

lemma seamContact_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) (w : Place F) :
    0 ≤ seamContact F w p q := by
  exact mul_nonneg (F.mass_pos w).le (integral_nonneg fun _ => mul_nonneg (hp _) (potential_nonneg hq w _))

namespace Profile.Phase

variable (hp : p.Phase F) (hq : q.Phase F) (hd : ∀ᵐ x, p x * q x = 0)

include hp hq hd

/-- The off-diagonal energy identity. -/
lemma off_diagonal :
    Integrable (kernel F p q) (volume.prod (gammaTotal F)) ∧
    p.contact q = ∫ z, kernel F p q z ∂volume.prod (gammaTotal F) := by
  exact Displacement.off_diagonal hp hq hd

lemma integrable_kernel (w : Place F) :
    Integrable (kernel F p q) (volume.prod (gamma F w)) :=
  integrable_prod_gamma (hp.off_diagonal hq hd).1 w

lemma seamContact_eq (w : Place F) :
    seamContact F w p q =
      F.mass w * ∫ z, kernel F p q z ∂volume.prod (gamma F w) :=
  (integral_kernel_gamma w (hp.integrable_kernel hq hd w)).symm

lemma integrable_gammaTotal :
    Integrable (fun z : F.Time × F.Time ↦
      z.1.R * p.down F z.1 * q.down F (z.1 * z.2))
      (volume.prod (gammaTotal F)) := by
  exact (hp.off_diagonal hq hd).1

lemma contact_eq :
    p.contact q =
      ∫ x : F.Time, (∫ y, x.R * p.down F x * q.down F (x*y) ∂gammaTotal F) := by
  rw [(hp.off_diagonal hq hd).2, integral_prod _ (hp.off_diagonal hq hd).1]
  rfl

lemma integrable_potential (w : Place F) :
    Integrable fun x ↦ p.down F x * potential F w q x := by
  exact integrable_potential_gamma w (hp.integrable_kernel hq hd w)

lemma seamContact_comm (w : Place F) : seamContact F w p q = seamContact F w q p := by
  exact Displacement.seamContact_comm w hp.nonneg hq.nonneg
    (hp.integrable_kernel hq hd w) (hq.integrable_kernel hp (by simpa only [mul_comm] using hd) w)

lemma hasSum_seamContact : HasSum (fun w => seamContact F w p q) (p.contact q) := by
  rw [(hp.off_diagonal hq hd).2]
  exact Displacement.hasSum_seamContact (hp.off_diagonal hq hd).1

lemma contact_nonneg : 0 ≤ p.contact q := by
  rw [(hp.off_diagonal hq hd).2]
  exact integral_nonneg (kernel_nonneg hp.nonneg hq.nonneg)

variable {s : Set F.Time} {C : ℝ}

lemma contact_lower (hs : MeasurableSet s) (ht : gammaTotal F s ≠ ⊤)
    (h : ∀ x, p.down F x ≠ 0 → ∀ y ∈ s, C ≤ q.down F (x*y) * x.R) :
    p.mu * (C * (gammaTotal F).real s) ≤ p.contact q := by
  rw [(hp.off_diagonal hq hd).2]
  exact integral_kernel_lower hp.level hp.nonneg hq.nonneg (hp.off_diagonal hq hd).1 hs ht h

lemma contact_upper (hs : MeasurableSet s) (ht : gammaTotal F s ≠ ⊤)
    (h : ∀ x, p.down F x ≠ 0 → ∀ y ∈ s, q.down F (x*y) * x.R ≤ C)
    (h' : ∀ x, p.down F x ≠ 0 → ∀ y, q.down F (x*y) ≠ 0 → y ∈ s) :
    p.contact q ≤ p.mu * (C * (gammaTotal F).real s) := by
  rw [(hp.off_diagonal hq hd).2]
  exact integral_kernel_upper hp.level hp.nonneg (hp.off_diagonal hq hd).1 hs ht h h'

lemma seamContact_lower (w : Place F) (hs : MeasurableSet s) (ht : gamma F w s ≠ ⊤)
    (h : ∀ x, p.down F x ≠ 0 → ∀ y ∈ s, C ≤ q.down F (x*y) * x.R) :
    F.mass w * (p.mu * (C * (gamma F w).real s)) ≤ seamContact F w p q := by
  rw [hp.seamContact_eq hq hd]
  gcongr
  · exact (F.mass_pos _).le
  · exact integral_kernel_lower hp.level hp.nonneg hq.nonneg (hp.integrable_kernel hq hd w) hs ht h

lemma seamContact_upper (w : Place F) (hs : MeasurableSet s) (ht : gamma F w s ≠ ⊤)
    (h : ∀ x, p.down F x ≠ 0 → ∀ y ∈ s, q.down F (x*y) * x.R ≤ C)
    (h' : ∀ x, p.down F x ≠ 0 → ∀ y, q.down F (x*y) ≠ 0 → y ∈ s) :
    seamContact F w p q ≤ F.mass w * (p.mu * (C * (gamma F w).real s)) := by
  rw [hp.seamContact_eq hq hd]
  gcongr
  · exact (F.mass_pos _).le
  · exact integral_kernel_upper hp.level hp.nonneg (hp.integrable_kernel hq hd w) hs ht h h'

end Profile.Phase

lemma Profile.BV.contact_nonneg (hp : p.BV) (hq : q.BV)
    (hp' : p.Compact) (hq' : q.Compact) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hd : ∀ᵐ x, p x * q x = 0) :
    0 ≤ p.contact q := by
  obtain ⟨F,hpF,hqF⟩ := p.common_level q
  exact Profile.Phase.contact_nonneg ⟨hp0,hp',hpF,hp⟩ ⟨hq0,hq',hqF,hq⟩ hd

namespace Profile.Phase

variable {P Q : Profile} (hp : p.Phase F) (hq : q.Phase F)
  (hP : P.Phase F) (hQ : Q.Phase F) (hd : ∀ᵐ x, P x * Q x = 0)
include hp hq hd

open Filter Topology

private lemma mul_zero_smaller (hp' : ∀ᵐ x, p x ≤ P x) (hq' : ∀ᵐ x, q x ≤ Q x) :
    ∀ᵐ x, p x * q x = 0 := by
  filter_upwards [hd, hp', hq'] with x hx hx₁ hx₂
  exact le_antisymm
    ((mul_le_mul hx₁ hx₂ (hq.nonneg x) ((hp.nonneg x).trans hx₁)).trans_eq hx)
    (mul_nonneg (hp.nonneg x) (hq.nonneg x))

include hP hQ

lemma contact_mono (hp' : ∀ᵐ x, p x ≤ P x) (hq' : ∀ᵐ x, q x ≤ Q x) :
    p.contact q ≤ P.contact Q := by
  have hh := hp.off_diagonal hq (hp.mul_zero_smaller hq hd hp' hq')
  have hh' := hP.off_diagonal hQ hd
  rw [hh.2, hh'.2]
  exact integral_mono_ae hh.1 hh'.1
    (kernel_mono hp.level hq.level hp.nonneg hq.nonneg hP.level hQ.level hp' hq')

lemma seamContact_mono (hp' : ∀ᵐ x, p x ≤ P x) (hq' : ∀ᵐ x, q x ≤ Q x) (w : Place F) :
    seamContact F w p q ≤ seamContact F w P Q := by
  have hh := hp.mul_zero_smaller hq hd hp' hq'
  rw [hp.seamContact_eq hq hh, hP.seamContact_eq hQ hd]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae (hp.integrable_kernel hq hh w) (hP.integrable_kernel hQ hd w)
      (kernel_mono hp.level hq.level hp.nonneg hq.nonneg hP.level hQ.level hp' hq'))
    (F.mass_pos w).le

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ps qs : ι → Profile}
    (hd' : ∀ᵐ x, p x * q x = 0)
    (hps : ∀ᶠ i in l, (ps i).Phase F ∧ ∀ᵐ x, ps i x ≤ P x)
    (hqs : ∀ᶠ i in l, (qs i).Phase F ∧ ∀ᵐ x, qs i x ≤ Q x)
    (tp : ∀ᵐ x, Tendsto (fun i => ps i x) l (𝓝 (p x)))
    (tq : ∀ᵐ x, Tendsto (fun i => qs i x) l (𝓝 (q x)))

include hd' hps hqs tp tq

lemma tendsto_contact :
    Tendsto (fun i => (ps i).contact (qs i)) l (𝓝 (p.contact q)) := by
  rw [(hp.off_diagonal hq hd').2]
  refine (tendsto_integral_kernel hp.level hq.level hP.level hQ.level
    (hP.off_diagonal hQ hd).1
    (hps.mono fun _ h => ⟨h.1.level, h.1.nonneg, h.2⟩)
    (hqs.mono fun _ h => ⟨h.1.level, h.1.nonneg, h.2⟩) tp tq).congr' ?_
  filter_upwards [hps, hqs] with i pi qi
  exact (pi.1.off_diagonal qi.1 (pi.1.mul_zero_smaller qi.1 hd pi.2 qi.2)).2.symm

lemma tendsto_seamContact (w : Place F) :
    Tendsto (fun i => seamContact F w (ps i) (qs i)) l (𝓝 (seamContact F w p q)) := by
  rw [hp.seamContact_eq hq hd']
  refine ((tendsto_integral_kernel hp.level hq.level hP.level hQ.level
    (hP.integrable_kernel hQ hd w)
    (hps.mono fun _ h => ⟨h.1.level, h.1.nonneg, h.2⟩)
    (hqs.mono fun _ h => ⟨h.1.level, h.1.nonneg, h.2⟩) tp tq).const_mul _).congr' ?_
  filter_upwards [hps, hqs] with i pi qi
  exact (pi.1.seamContact_eq qi.1 (pi.1.mul_zero_smaller qi.1 hd pi.2 qi.2) w).symm

end Profile.Phase

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
