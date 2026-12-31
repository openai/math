module

public import OAI.NumberTheory.Langlands.ED.Mix.FairAPI.FairAPI
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Mix.HeightCylinderAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.ED.Mix.RenewalRate
import OAI.NumberTheory.Langlands.ED.Mix.Device.DevicePlain
import OAI.NumberTheory.Langlands.ED.Mix.LandsProof
import OAI.NumberTheory.Langlands.ED.Mix.Patch

/-! # Pairing renewal from cylinder estimates -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections Arith FundamentalCurve Filter Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

private def due (neg : Bool) (r d b e v : ℝ) :=
  r * e + d * b + multiplier neg * (r * b) * v

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G] {g : Profile G} {a : TimeGroup G → ℝ}

omit [Group G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
private theorem cont_due (ha : Continuous a) (neg : Bool) (r d b e : ℝ) :
    Continuous (fun z => due neg r (d * z.scale) b e (a z)) := by
  unfold due
  have := TimeGroup.continuous_scale (G := G)
  fun_prop

private theorem settle {r d b e v P : ℝ}
    (ha : Continuous a) (hr : 0 < r) (hb : 0 < b)
    (h : ∀ neg, due neg (g.mass * r) (r * P + d * g.moment) b e v ≤
      r * b * P + income g (fun z => due neg r (d * z.scale) b e (a z))) :
    g.mass * v = income g a := by
  have hd : Continuous (fun z : TimeGroup G => d * z.scale * b) :=
    (continuous_const.mul TimeGroup.continuous_scale).mul continuous_const
  have k neg : multiplier neg * (r*b) * (g.mass * v) ≤ multiplier neg * (r*b) * income g a := by
    specialize h neg
    have hd₁ : Continuous (fun z : TimeGroup G => r * e + d * z.scale * b) :=
      continuous_const.add hd
    have hd₂ : Continuous (fun z => multiplier neg * (r*b) * a z) := continuous_const.mul ha
    unfold due at h
    rw [income_add _ hd₁ hd₂, income_add _ continuous_const hd, income_const,
      income_mul', income_mul, income_scale, income_mul] at h
    linear_combination h
  have hp : 0 < multiplier true := by norm_num [multiplier]
  rw [← mul_right_inj' (mul_pos hp (mul_pos hr hb)).ne']
  apply le_antisymm (k true)
  have hf := k false
  rwa [show multiplier false = -multiplier true from rfl, neg_mul, neg_mul, neg_mul,
    neg_le_neg_iff] at hf

end

variable [Division]
section
variable {S : Arith} {s : Scalar S} {d e : Type} [Fintype d] [Fintype e]
  {A : Diagram d S.B} {B : Diagram e S.B}

private theorem fallback (he : ¬s.IsHeight s.space) (v : d → ℂ) : s.vec A v = 0 := by
  let p (X : Scalar.Space S) : Prop := X.vec A v = 0
  change p s.space
  unfold Scalar.space at he ⊢
  by_cases h : ∃ X, s.IsHeight X
  · rw [dite_eq_left h] at he
    exact (he h.choose_spec).elim
  · rw [dite_eq_right h]
    rfl

variable [Division.Laws] [PencilExtension.{0}] [RelAPI]
  {I : Type} {U : UFrame I} {R V : Arith} {p : Passage U (fun _ => R) S}
  {X : I → RelDiagram d V} {Y : I → RelDiagram e R}
  {W : Ac.{0}} [Tensor W] {F : TFun W V.B} {G : TFun W R.B}
  {x : d → GaussRat} {y : e → GaussRat}

private theorem sound (he : s.IsHeight s.space) (hs : s.Valid)
    {a : I → AddMap V R} {M : ∀ i, (a i).Mover F G} (coh : ∀ i, (M i).Coh)
    (ha : s.Horizontal A) (hb : s.Horizontal B)
    (ha' : Lands p (fun i => (X i).post (a i)) A) (hb' : Lands p Y B)
    {neg : Bool} (K : Pattern (conjugate x (if neg then -y else y))) :
    Patch.Sound U (fun i => (Device.plain F G K (X i) (Y i)).cylinder.patch (M i))
      (brank (A (-twice x)) * brank (B 0))
      (due neg (brank (A (-twice x))) (bdeg (A (-twice x))) (brank (B 0))
        (bdeg (B (-twice y))) ⟪s.vec A (rowC x), s.vec B (rowC y)⟫_ℝ) := by
  have hj := ha.product_cross hs hb
  refine (plain_sound hs ha hb ha' hb' hj K ?_).transport
    (Eventually.of_forall fun i => Device.plain_match _ _ _ (coh i))
  rw [ha.rank hs]
  obtain ⟨hr,hd⟩ := lone_worth ha hb hj hs K
  refine ⟨hr, hd.trans (congrArg _ ?_)⟩
  refine (theta_degree hs ha hb hj x y neg).trans ?_
  rw [real_inner_comm, ← he.inner_vec ha hb]
  rfl

end

public theorem FairAPI.of_cylinder [Division.Laws] [PencilExtension.{0}]
    [CylinderAPI] [RelAPI] :
    FairAPI := by
  constructor
  intro G _ _ _ _ _ L I U _ R _ P t S p s m l cl h hs d e _ _ x y X v c w g hg
    A ha slot Y B hb ref a co moved
  by_cases he : ¬s.IsHeight s.space
  · have h z : a z = 0 := by
      obtain ⟨D,_,_,k⟩ := moved (r := z) tendsto_const_nhds Set.finite_range_const.isCompact.closure
      rw [← k, fallback he, inner_zero_left]
    rw [fallback he]
    simp [h]
  replace he := not_not.mp he
  obtain ⟨C,hc,base,_⟩ := moved (r := 1) tendsto_const_nhds Set.finite_range_const.isCompact.closure
  have b := baseline_of_lands h base
  have pos : 0 < brank (C (-twice x)) := (hc.rank hs _).symm ▸ hc.pos
  apply settle (P := price l g w) (d := bdeg (C (-twice x))) (e := bdeg (B (-twice y)))
    co pos hb.pos
  intro neg
  obtain ⟨K⟩ := exists_pattern (conjugate x (if neg then -y else y))
  obtain ⟨r,d⟩ := b.slot h hg slot (-twice x)
  rw [← r, ← d]
  refine (renewal_bound h _ v c w hg (cont_due co neg _ _ _ _)
    (sound he hs (fun _ => (slot_facts h hg).mover) ha hb slot ref K) ?_).2 (by
      rw [r,mul_assoc])
  intro z r hz hc
  obtain ⟨D,hD,tr,val⟩ := moved hz hc
  obtain ⟨r,d⟩ := b.moved h hz tr (-twice x)
  rw [← r, ← d, ← val]
  exact sound he hs (fun _ => m.coh_movedMover ..) hD hb tr ref K

end OAI.NumberTheory.Langlands.ED.Mix
