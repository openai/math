module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Neb.Neb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.JCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ShortStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Energy

/-! Proof for TangentPath. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
open CAT RS _root_.Filter Filter Topology Set
open scoped NNReal

private def TwinLaw (D C : ℝ) : Prop :=
  ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Fintype ι] [Nonempty ι]
    (H : Config X (ι ⊕ ι)) (r : ℝ), Twins D r H →
    ∀ {S : World} {A : Type} [Finite A] [Nonempty A]
    (x : ι ⊕ ι → S.Sky A) (t : ℝ),
      ∑ i, td t (x (.inl i)) (x (.inr i)) ^ 2 ≤
        C * (1 - Real.log r) * W.j H (neb ∘ x)

private theorem twins : ∃ D : ℝ, 4 ≤ D ∧ ∃ C : ℝ, 0 < C ∧ TwinLaw D C := by
  obtain ⟨D,hD,C,hC,h⟩ := Core.twins
  refine ⟨D,hD,C,hC,?_⟩
  intro X _ _ _ _ _ ι _ _ H r tw S A _ _ x t
  obtain ⟨w,a,ha⟩ := Space.common (fun i => (x i).neb.val)
  simp only [← td_neb]
  apply le_of_tendsto_of_tendsto'
    (tendsto_finsetSum _ fun i _ => (Neb.td_lim t (ha (.inl i)) (ha (.inr i))).pow 2)
    ((Neb.j_lim H (x:=neb ∘ x) ha).const_mul _)
  intro n
  simp only [Layout.shotTd, mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm (C * _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← finsum_eq_sum_of_fintype]
  exact h _ _ tw (fun i => a i n) _

private def rad (L : ℝ) := Real.exp (-L) / 32

private theorem small {L : ℝ} (hL : 0 ≤ L) : rad L ∈ Ioo 0 (1/16) := by
  unfold rad
  exact ⟨by positivity, by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)]⟩

private theorem rad_sq {L : ℝ} (hL : 0 ≤ L) (k : ℝ) :
    1000 * (k * rad L) ^ 2 ≤ Real.exp (-L) * k ^ 2 := by
  rw [mul_pow, mul_left_comm, mul_comm (k^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold rad
  nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL), Real.exp_pos (-L)]

private theorem rad_log {L : ℝ} (hL : 0 ≤ L) :
    1 - Real.log (rad L / 2) ∈ Icc 0 (64 * (1 + L)) := by
  rw [show rad L / 2 = Real.exp (-L) / 64 by unfold rad; ring,
    Real.log_div (by positivity) (by norm_num), Real.log_exp]
  constructor
  · linarith [Real.log_nonneg (show 1 ≤ (64:ℝ) by norm_num)]
  · linarith [Real.log_le_sub_one_of_pos (show 0 < (64:ℝ) by norm_num)]

universe u

variable {R Γ : Type} [MetricSpace R] [Surface R] [Group Γ] [MulAction Γ R]
    [ConnectedSpace R] [SecondCountableTopology R] [Countable Γ]
    [MeasurableSpace R] [BorelSpace R]

section
variable {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    {a : Arena R Γ} {f : R → X}

private theorem step {D C : ℝ} (hC : 0 < C) (tw : TwinLaw D C)
    (p : ShortStep R Γ D)
    (hr : a.Reg f) {k : ℝ≥0} (hlip : LipschitzWith k f)
    (hi : ∀ (g : Γ) x y, dist (f (g • x)) (f (g • y)) = dist (f x) (f y))
    {S : World} {A : Type} [Finite A] [Nonempty A]
    {P : X → S.Sky A} (hP : W.Contracts (neb ∘ P))
    (mono : ∀ g : Γ, ∃ e : A ≃ A, ∀ x, P (f (g • x)) = e ◂ₛ P (f x))
    (t : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    td t (P (f (p.map 0))) (P (f (p.map 1))) ^ 2 ≤
      (C * 64) * (1 + L) * (a.J f + Real.exp (-L) * (k:ℝ)^2) := by
  obtain ⟨K,_,_,hK⟩ := hr.per
  obtain ⟨h₀,h₁⟩ := small hL
  have hσ : rad L ∈ Ioo 0 1 := ⟨h₀,h₁.trans (by norm_num)⟩
  obtain ⟨c⟩ := a.exists_filling K
  have hc := c.j_config_le p.kit hr hK k.coe_nonneg (by
    intro i g z hz
    rw [hi]
    exact (hlip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (p.kit_lip i (hz.trans_lt (by norm_num))) k.coe_nonneg)) hσ (by linarith)
  rw [show (500:ℝ) * Nat.card Bool = 1000 by simp [Nat.card_eq_fintype_card]; norm_num] at hc
  let H := c.config p.kit hσ
  let tag := ShortStep.tag (Γ ⧸ K)
  let F (i : Bool × Γ ⧸ K) := f (i.2.out • p.kit.map i.1 0)
  let x := P ∘ F ∘ tag
  have hj : W.j (H.reindex tag) (neb ∘ x) / K.index ≤
      a.J f + Real.exp (-L) * (k:ℝ)^2 :=
    calc
      _ ≤ W.j H F / K.index := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (hP.cost _ _).trans (W.j_reindex_le H tag F)
      _ ≤ _ := hc.trans (by gcongr 1; exact rad_sq hL _)
  have ht i : td t (x (.inl i)) (x (.inr i)) =
      td t (P (f (p.map 0))) (P (f (p.map 1))) := by
    obtain ⟨e,he⟩ := mono i.out
    simp [x,F,tag,ShortStep.tag,p.kit_zero,ShortStep.center,he]
  let := Fintype.ofFinite (Γ ⧸ K)
  have hb := tw (H.reindex tag) _ (p.twins c hσ (by linarith)) x t
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card] at hb
  have hk : 0 < (K.index:ℝ) := by rw [K.index_eq_card]; exact_mod_cast Nat.card_pos
  have hb' := (le_div_iff₀' hk).mpr hb
  rw [mul_div_assoc] at hb'
  obtain ⟨hl,hu⟩ := rad_log hL
  rw [mul_assoc C 64]
  have hj₀ := hr.J_nonneg
  exact hb'.trans (mul_le_mul_of_nonneg
    (mul_le_mul_of_nonneg_left hu hC.le) hj (by positivity) (by positivity))
end

public theorem tangent_path_aux [GoodMetric R] (a : Arena R Γ) (x y : R) :
    ∃ C > (0:ℝ),
    ∀ {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
      {f : R → X}, a.Reg f →
    ∀ {k : ℝ≥0}, LipschitzWith k f →
      (∀ (g : Γ) z w, dist (f (g • z)) (f (g • w)) = dist (f z) (f w)) →
    ∀ {S : World} {A : Type} [Finite A] [Nonempty A]
      {P : X → S.Sky A}, W.Contracts (neb ∘ P) →
      (∀ g : Γ, ∃ e : A ≃ A, ∀ z, P (f (g • z)) = e ◂ₛ P (f z)) →
    ∀ (t : ℝ) {L : ℝ}, 0 ≤ L →
      td t (P (f x)) (P (f y)) ^ 2 ≤
        C * (1 + L) * (a.J f + Real.exp (-L) * (k:ℝ)^2) := by
  obtain ⟨D,hD,C,hC,tw⟩ := twins
  revert x y
  refine a.chain hD _ ?_ ?_ ?_ ?_
  · refine fun x => ⟨1,one_pos,?_⟩
    intro X _ _ _ _ f hr k hl hi S A _ _ P hp m t L hL
    rw [td_self, zero_pow (by decide)]
    have := hr.J_nonneg
    positivity
  · rintro x y ⟨E,hE,h⟩
    refine ⟨E,hE,?_⟩
    intro X _ _ _ _ f hr k hl hi S A _ _ P hp m t L hL
    rw [td_comm]
    exact h hr hl hi hp m t hL
  · rintro x y z ⟨E,hE,h⟩ ⟨F,hF,h'⟩
    refine ⟨2*(E+F),by positivity,?_⟩
    intro X _ _ _ _ f hr k hl hi S A _ _ P hp m t L hL
    have ht := pow_le_pow_left₀ (td_nonneg ..)
      (td_triangle t (P (f x)) (P (f y)) (P (f z))) 2
    have he := h hr hl hi hp m t hL
    have hf := h' hr hl hi hp m t hL
    linarith only [he,hf,ht,
      sq_nonneg (td t (P (f x)) (P (f y)) - td t (P (f y)) (P (f z)))]
  · refine fun p => ⟨C * 64, by positivity,?_⟩
    intro X _ _ _ _ f hr k hl hi S A _ _ P hp m t L hL
    exact step hC tw p hr hl hi hp m t hL

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
