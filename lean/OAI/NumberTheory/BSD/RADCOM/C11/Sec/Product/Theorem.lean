module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Prefix
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Product
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Product.Inclusion
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Product.Total
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Product.Transfer
import OAI.NumberTheory.BSD.RADCOM.C05.EI.IntProbe
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

namespace OAI.NumberTheory.BSD.RADCOM.C11
open OAI.NumberTheory.HeckeWeil.AR

lemma cell_readout {I L₁ L₂ L : Type*} [RankLat L₁] [RankLat L₂] [RankLat L]
    (d₁ : (I → ℝ) → Deg L₁ ℝ) (d₂ : (I → ℝ) → Deg L₂ ℝ) (d : (I → ℝ) → Deg L ℝ)
    {X₁ Y₁ : L₁} {X₂ Y₂ : L₂} {X Y : L}
    (h₁ : ∀ W, Continuous (fun x ↦ (d₁ x).deg W))
    (h₂ : ∀ W, Continuous (fun x ↦ (d₂ x).deg W))
    (h : ∀ W, Continuous (fun x ↦ (d x).deg W))
    (read : ∀ (z : I → ℤ) (c : ℝ),
      let x := c • (fun i ↦ (z i : ℝ))
      ∃ a b, Readout (d₁ x) X₁ Y₁ c a ∧ Readout (d₂ x) X₂ Y₂ c b ∧ Readout (d x) X Y c (a*b))
    (x : I → ℝ) (hx : (d x).Reg X) (hy : (d x).Reg Y) :
    CellLaw (d₁ x) (d₂ x) (d x) X₁ Y₁ X₂ Y₂ X Y
      (∃ (z : I → ℤ) (c : ℝ), 0 < c ∧ ∀ i, (z i : ℝ) = c * x i) := by
  refine ⟨hx,hy,?_,?_⟩
  · clear hx hy
    induction x using dense_pos_mul_int with
    | hc =>
      exact isClosed_eq ((h Y).sub (h X))
        ((continuous_const.mul ((h₁ Y₁).sub (h₁ X₁))).add
          (continuous_const.mul ((h₂ Y₂).sub (h₂ X₂))))
    | h c _ z =>
      obtain ⟨a,b,p,q,r⟩ := read z c
      rw [p.degree, q.degree, r.degree, SLaw.moment_mul, p.mass, q.mass]
      ring
  · rintro _ _ _ ⟨z,c,hc,hz⟩
    rw [show x = c⁻¹ • (fun i ↦ (z i : ℝ)) by
      funext i; simp [hz, hc.ne']]
    obtain ⟨a,b,p,q,r⟩ := read z c⁻¹
    rw [p.variance, q.variance, r.variance, SLaw.VarE_mul, p.mass, q.mass,
      EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _)]
    ac_rfl

open Sheet C11EC

public theorem sectionProduct [CodeFacts] [DeltaQuad] [DeltaCalls] [Clamp] [PrefixCell] :
    SectionProduct where
  cell {C} _ _ _ _ _ _ _ _ _ {V₁ V₂ V I₁ I₂ I Λ₁ Λ₂ Λ} _ _ _ _ _ _ _ _ _
      {g₁ g₂ g e l f} hg {A₁ A₂ A} hA {X₁ Y₁} le₁ hx₁ hy₁ {X₂ Y₂} le₂ hx₂ hy₂ {X Y} hx hy x := by
    have le : X ≤ Y := by
      rw [Subtype.mk_le_mk, hx, hy]
      exact f.map_mono (sup_le_sup le_rfl (mul_le_mul' le_rfl le₂))
    have prefix_data (z : I → ℤ) :
        PrefixCompat V₁ V₂ V f
          (g₁.delta A₁ (z ∘ e ∘ Sum.inl))
          (g₂.delta A₂ (z ∘ e ∘ Sum.inr))
          (g.delta A z) :=
      ⟨hg.on, hg.iso, g₁.delta_fullOn .., g₂.delta_fullOn .., g.delta_fullOn .., hg.total hA z,
        fun F G _ _ _ _ ↦ hg.inclusion hA z F G⟩
    have data (z : I → ℤ) := PrefixCell.convolution (prefix_data z) (A := X₁.val)
      (B := Y₁.val) (A' := X₂.val) (B' := Y₂.val) le₁ le₂ (hx₁ _) (hy₁ _) (hx₂ _) (hy₂ _)
    rw [← hx, ← hy] at data
    have rx : (g.dLat A).Reg X := fun z ↦ (data z).1
    have ry : (g.dLat A).Reg Y := fun z ↦ (data z).2.1
    refine cell_readout
      (fun x ↦ (g₁.dLat A₁).test ((1 : Beta).sq (x ∘ e ∘ Sum.inl)))
      (fun x ↦ (g₂.dLat A₂).test ((1 : Beta).sq (x ∘ e ∘ Sum.inr)))
      (fun x ↦ (g.dLat A).test ((1 : Beta).sq x))
      (fun W ↦ (g₁.continuous_test_deg A₁ W).comp (continuous_pi fun _ ↦ continuous_apply _))
      (fun W ↦ (g₂.continuous_test_deg A₂ W).comp (continuous_pi fun _ ↦ continuous_apply _))
      (g.continuous_test_deg A) ?_ x rx ry
    intro z c
    refine ⟨_, _, g₁.readout A₁ le₁ hx₁ hy₁ (z ∘ e ∘ Sum.inl) c,
      g₂.readout A₂ le₂ hx₂ hy₂ (z ∘ e ∘ Sum.inr) c, ?_⟩
    rw [← (data z).2.2]
    exact g.readout A le rx ry z c

end OAI.NumberTheory.BSD.RADCOM.C11
