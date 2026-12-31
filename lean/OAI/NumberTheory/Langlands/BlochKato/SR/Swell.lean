module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Oblique

/-! # Transverse secants -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open Skew (Slice Open)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {R : Spectrum ι} {K : ℝ}

namespace Shot

variable (z : Shot R K) (s r : ℝ)

def body (Q) := z.τ * z.surplus (z.ob s r Q) - z.swell s r Q

lemma body_one : z.body s r 1 = z.τ * z.S s r := by
  rw [body, ob_one, swell_one, sub_zero]
  rfl

lemma body_eq :
    ∃ c, ∀ Q, (z.st (z.ob s r Q)).M = c + z.τ * z.body s r Q := by
  refine ⟨z.t * (z.h₀ + z.v₀) - z.τ * (z.H s + z.V r), fun Q => ?_⟩
  rw [Station.M_eq,z.h_eq,z.v_eq]
  change z.t * _ + z.t * _ + z.t * z.t * _ = _
  have := z.Λpos
  unfold body τ surplus swell
  field_simp
  ring

lemma body_lo (Q) : -z.swell s r Q ≤ z.body s r Q :=
  neg_le_sub_iff_le_add.mpr (by linarith [mul_nonneg z.τpos.le (z.surplus_nn (z.ob s r Q))])

lemma body_hi {Q} (h : Open Q) : z.body s r Q ≤ z.τ * z.surplus (z.ob s r Q) :=
  sub_le_self _ (z.swell_nonneg s r h)

variable {t : ℝ}

lemma spans (P Q) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Spans (z.st (z.ob s r P)) (z.st (z.ob s r Q))
      (z.st (z.ob s r (Cov.line P Q t))) t :=
  ⟨ht, ht', (z.ob_line s r P Q ht ht').symm⟩

private lemma st_peer {x y} : (z.st x).peer (z.st y) := ⟨rfl,rfl⟩

lemma body_concave (P Q) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*z.body s r P + t*z.body s r Q ≤ z.body s r (Cov.line P Q t) := by
  have g := (z.spans s r P Q ht ht').concave z.st_peer z.st_peer
  obtain ⟨c,e⟩ := z.body_eq s r
  rw [e,e,e] at g
  apply le_of_mul_le_mul_left _ z.τpos
  linear_combination g

lemma ob_tail (Q) (ht : 0 < t) :
    z.surplus (z.ob s r Q) ≤ (1+t)*z.S s r +
      (z.swell s r Q + t*z.swell s r (Cov.pow Q (-t⁻¹)))/z.τ := by
  have a : 0 ≤ t/(1+t) := by positivity
  have b : t/(1+t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have g := z.body_concave s r (Cov.pow Q 1) (Cov.pow Q (-t⁻¹)) a b
  rw [Cov.line_pow, show 1 + (-t⁻¹ - 1) * (t/(1+t)) = 0 by field_simp; ring,
    Cov.pow_zero, body_one,Cov.pow_one] at g
  field_simp at g
  rw [body,one_div] at g
  rw [← sub_le_iff_le_add', le_div_iff₀ z.τpos]
  linear_combination g + t*z.body_lo s r (Cov.pow Q (-t⁻¹))

lemma ob_chord {f C} (F : Flex R f C) (P Q) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (op : Open (Cov.line P Q t)) :
    |jump (z.ob s r P) (z.ob s r Q) (z.ob s r (Cov.line P Q t)) t (z.pulse f)| ≤
      C * (2*((1-t)*z.swell s r P+t*z.swell s r Q)
        + 3*z.τ*z.surplus (z.ob s r (Cov.line P Q t))) := by
  obtain ⟨L,_,h⟩ := z.bright
  have g := (z.spans s r P Q ht ht').equal_time F h z.st_peer z.st_peer rfl
  obtain ⟨c,e⟩ := z.body_eq s r
  rw [z.chord_eq, abs_neg, abs_mul, abs_of_pos z.Λpos, e,e,e] at g
  let Z := Cov.line P Q t
  have pay : z.t*z.t*(z.st (z.ob s r Z)).S = z.τ^2*z.surplus (z.ob s r Z) := by
    have := z.Λpos
    unfold τ surplus
    field_simp
  apply le_of_mul_le_mul_left _ z.τpos
  rw [mul_left_comm z.τ C]
  change (z.t*z.Λ)*_ ≤ _
  rw [mul_assoc]
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ F.nn
  change _ + z.t*z.t*_ ≤ _
  rw [pay]
  have := z.τpos
  have := sub_nonneg.mpr ht'
  linear_combination
    2*z.τ*(1-t) * z.body_lo s r P +
    2*z.τ*t * z.body_lo s r Q +
    2*z.τ * z.body_hi s r op

end Shot

namespace Study

open Filter
open scoped Topology

/-- Microscope around a fixed interior point of the diagonal. -/
structure Scope (S : Study R) where
  s : ℝ
  r : ℝ
  hs : s < 0
  hr : r < 0
  e : ℝ
  B : ℝ
  pe : 0 < e
  pB : 0 ≤ B
  mild : ∀ᶠ n in S.l, (S.z n).Mild s r e B
  energy : ℝ
  budget : Upper S.l (fun n => (S.z n).S s r) energy

variable (S : Study R)

def scale (n : S.I) := √(S.z n).τ * √√(S.z n).τ

lemma pos (n) : 0 < S.scale n := by
  have := (S.z n).τpos
  unfold scale
  positivity

lemma vanishes : Tendsto S.scale S.l (𝓝 0) := by
  unfold scale
  simpa using S.adm.time.sqrt.mul S.adm.time.sqrt.sqrt

lemma thin : Tendsto (fun n => S.scale n ^ 2 / (S.z n).τ) S.l (𝓝 0) := by
  have h n : S.scale n ^ 2 / (S.z n).τ = √(S.z n).τ := by
    have := (S.z n).τpos
    rw [scale,mul_pow,Real.sq_sqrt this.le,Real.sq_sqrt (by positivity),
      mul_div_cancel_left₀ _ this.ne']
  simp_rw [h]
  simpa using S.adm.time.sqrt

lemma thick : Tendsto (fun n => (S.z n).τ / S.scale n) S.l (𝓝 0) := by
  have h n : (S.z n).τ / S.scale n = √√(S.z n).τ := by
    rw [div_eq_iff (S.pos n).ne',scale,mul_left_comm,← sq,Real.sq_sqrt (by positivity),
      ← sq,Real.sq_sqrt (S.z n).τpos.le]
  simp_rw [h]
  simpa using S.adm.time.sqrt.sqrt

/-- Normalized precision Q is within microscopic radius c. -/
def Near (n : S.I) (c : ℝ) (Q : Slice ι) : Prop :=
  Open Q ∧ ‖Cov.log Q‖ ≤ c * S.scale n

variable {S} {n : S.I} {c : ℝ} {Q : Slice ι}

lemma Near.pow (h : S.Near n c Q) (t : ℝ) :
    S.Near n (|t| *c) (Cov.pow Q t) := by
  refine ⟨h.1.pow _, ?_⟩
  rw [Cov.log_pow,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _)

namespace Scope

variable (p : Scope S)

def atQ (n) (Q) := (S.z n).ob p.s p.r Q

lemma nn : 0 ≤ p.energy := by
  have h : Upper S.l (fun _ => (0 : ℝ)) p.energy :=
    p.budget.cover (.of_forall fun n => (S.z n).S_nn _ _)
  exact h.test tendsto_const_nhds

lemma swell (c : ℝ) :
    ∀ᶠ n in S.l, ∀ Q, S.Near n c Q →
      (S.z n).swell p.s p.r Q ≤ p.B * c^2 * S.scale n ^ 2 := by
  have h : Tendsto (fun n => (c*S.scale n)^2) S.l (𝓝 0) := by
    simpa using (S.vanishes.const_mul c).pow 2
  filter_upwards [p.mild, h.eventually_le_const p.pe] with n m hn
  intro Q near
  have le := pow_le_pow_left₀ (norm_nonneg _) near.2 2
  rw [mul_assoc,← mul_pow]
  exact (m _ near.1 (le.trans hn)).trans (mul_le_mul_of_nonneg_left le p.pB)

lemma tail (c) {E} (he : p.energy < E) :
    ∀ᶠ n in S.l, ∀ Q, S.Near n c Q →
      (S.z n).surplus (p.atQ n Q) ≤ E := by
  obtain ⟨t,gt,ht⟩ : ∃ t : ℝ, (1+t)*p.energy < E ∧ 0 < t := by
    have h : Tendsto (fun t => (1+t)*p.energy) (𝓝[>] 0) (𝓝 p.energy) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
        ).const_add 1).mul_const p.energy
    exact ((h.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin).exists
  let d := |-t⁻¹| * c
  have u := (p.budget.scale (show 0 ≤ 1+t by positivity)).add
    (Upper.lim (S.thin.const_mul (p.B * c^2 + t * (p.B * d^2))))
  rw [mul_zero, add_zero] at u
  filter_upwards [p.swell c, p.swell d, u E gt] with n a b v
  intro Q near
  refine ((S.z n).ob_tail p.s p.r Q ht).trans (le_trans ?_ v)
  rw [← mul_div_assoc, add_mul (p.B * c^2), mul_assoc t]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (a _ near) (mul_le_mul_of_nonneg_left (b _ (near.pow _)) ht.le))
    (S.z n).τpos.le)

end Scope
end Study
end OAI.NumberTheory.Langlands.BlochKato.SR
