module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.FoundrySolar
import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
import OAI.NumberTheory.Langlands.BlochKato.Field
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Support
import OAI.Analysis.Langlands.Age.Score.Sound.AgeSpace
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Scalar twist and length reading

Derived here by running solar forward and backward. Of course it
can also be obtained more directly from the assumed affine law.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

def reading (S : Foundry F L) (g : Age G) (M : F.Model) : ℝ :=
  S.mint.bill (fun z => B.score.r g z * rk (S.loc M z))

private lemma const_eq (F : Fam B.D) (a) :
    (Score2.constant a : Score2 F.Generic) = (0 : Score2 F.Generic).addConst a := by
  apply Score2.toScore_injective
  ext t
  simp [Score.zero_def]

section

variable [F.Sound] [BasicAPI]

private lemma const_halfDist (a) :
    halfDist (.constant a : Score2 F.Generic) 0 = a ^ 2 / 2 := by
  unfold halfDist
  rw [← pairing_self, Score2.pairing_eq]
  simp [F.basic.rk_top,pow_two]

variable [Slate.API]

omit [BasicAPI] in
private lemma const_curve (F : Fam B.D) [F.Sound] :
    ∃ n, ∃ C : FlagChain F.Generic n,
      (∀ i, F.Regular (C.cut i)) ∧
      ∀ a, Score2.constant a = C.point (fun _ => a) := by
  obtain ⟨u,hx,-⟩ := F.trialFacts.approx 0
  obtain ⟨n,C,-,hc,-⟩ := hx 0
  exact ⟨n,C,hc,fun _ => Score2.toScore_injective (C.point_const _).symm⟩

omit [BasicAPI] in
private lemma const_trial (a) : F.Trial (.constant a) := by
  obtain ⟨n,C,hx,he⟩ := const_curve F
  exact ⟨n,C,_,hx,antitone_const, he a⟩

variable [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

omit [BasicAPI] in
private lemma negate (S : Slate F L) (i a) :
    (S.axis i).potential (.constant (-a)) = -(S.axis i).potential (.constant a) := by
  have d b : Score2.constant b ∈ (F.free.axis i).potential.dom := by
    have hx : Score2.constant b ∈ F.free.pair.dom := (const_trial _).mem
    cases i
    · exact hx.1
    · exact hx.2
  rw [S.projection.pot_eq _ (d _), S.projection.pot_eq _ (d _),
    ← Lottery.avg_neg]
  refine Lottery.avg_congr _ (fun k => ?_)
  let D := (S.model k).axis i
  have p := D.pf ((S.model k).axis_l2 i)
  change D.potential (.constant (-a)) = -D.potential (.constant a)
  rw [const_eq F, const_eq F, p.addConst_val D.zero_mem_dom,
    p.addConst_val D.zero_mem_dom, D.potential_zero]
  ring

namespace Valid

variable (h : S.Valid)
include h

variable [AxisAPI]

omit [BasicAPI] in
lemma negate_fare (g a) :
    S.mint.fare g (.constant (-a) : Score2 F.Generic) =
      -S.mint.fare g (.constant a : Score2 F.Generic) := by
  have field : F.free.field (.constant (-a)) = -F.free.field (.constant a) := by
    obtain ⟨n,C,hc,he⟩ := const_curve F
    have r := h.radar.affine.free.response h.radar.affine h.sound.dense
    rw [he,he,r.point C hc antitone_const,r.point C hc antitone_const]
    simp
  change Age.V g * (S.base.axis false).potential (.constant (-a)) +
    Age.H g * (S.base.axis true).potential (.constant (-a)) -
    ⟪B.score.vec g,F.free.field (.constant (-a))⟫ =
    -(Age.V g * (S.base.axis false).potential (.constant a) +
      Age.H g * (S.base.axis true).potential (.constant a) -
      ⟪B.score.vec g,F.free.field (.constant a)⟫)
  rw [negate,negate,field,inner_neg_right]
  ring

end Valid
end

namespace Valid

variable [F.Sound] [OrdinaryAPI]
  (h : S.Valid)
include h

private lemma update_const [Scope.SunAPI] (g) (M : F.Model) (a) :
    S.mint.update (B.score.r g) (S.spot M) (.constant a : Score2 F.Generic) =
      a * S.reading g M := by
  rw [const_eq F]
  unfold Mint.update reading
  gather_meter
  congr 1
  funext z
  let R := (S.R.rel z).scope
  change B.score.r g z * R.J ((0 : Score2 F.Generic).addConst a) (S.loc M z) =
    a * (B.score.r g z * rk (S.loc M z))
  have p : R.Valid := h.scope z
  rw [p.sf.J_add,p.sf.J_zero_left]
  ring

variable [Scope.RoomAPI] [PaintAPI]

lemma reading_twist (hg : B.score.Test g) (f) (M : F.Model) (a : ℝ) :
    S.reading g (twist (a • B.rel f) M) =
      S.reading g M + a * B.score.I f g := by
  rw [hg.I, ← S.mint.bill.integral (hg.integrable_r _)]
  unfold reading
  gather_meter
  refine S.mint.bill.congr ?_
  filter_upwards [h.loc_twist M (a • B.rel f)] with z e
  rw [e, rk_shift, h.bt_mass, map_smul, Surface.age_rel, Age.smul_apply]
  ring

variable [BasicAPI] [AxisAPI] [RRAPI] [Scope.SunAPI]
  [Scope.MeasAPI] [Radar.BlendAPI] [Slate.API]
  [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private lemma twist_gain (hm : On f M) (hc : f.Compact) (hg : Paper B.score g) (a : ℝ) :
    S.price M + S.mint.fare g (.constant a : Score2 F.Generic) + a * S.reading g M +
      B.score.I g g * (a^2/2) ≤ S.price (twist (a • B.rel g) M) := by
  have w := h.solar_gain hm hc hg (const_trial a)
  rw [h.update_const, const_halfDist, Score2.toScore_constant,
      Model.paint_constant M (B.rel_nonneg.mpr hg.nonneg)] at w
  exact w

lemma price_twist (hm : On f M) (hc : f.Compact) (hg : Paper B.score g) (a : ℝ) :
    S.price (twist (a • B.rel g) M) =
      S.price M + S.mint.fare g (.constant a : Score2 F.Generic) + a * S.reading g M +
        B.score.I g g * (a^2/2) := by
  have ht := h.painted hm hg.nonneg (const_trial a)
  rw [Score2.toScore_constant, Model.paint_constant M (B.rel_nonneg.mpr hg.nonneg)] at ht
  have w := h.twist_gain ht (hc.add hg.compact) hg (-a)
  rw [h.reading_twist hg.test, h.negate_fare, neg_smul, twist_neg] at w
  exact (h.twist_gain hm hc hg a).antisymm' (by linarith)

lemma nonneg_kernel [T2Space G] (hf : Paper B.score f)
    (hg : Paper B.score g) (sep : f ⊓ g = 0)
    (z) (hz : 0 < f z) : 0 ≤ B.score.r g z := by
  refine h.sound.nonneg_on_age hf.nonneg hf.continuous hf.compact hg.test ?_ z hz
  intro a ha le
  have disj : B.rel a ⊓ B.rel g = 0 := by
    have e : a ⊓ g = 0 := le_antisymm ((inf_le_inf_right g le).trans_eq sep)
      (le_inf ha hg.nonneg)
    rw [← InfHomClass.map_inf,e,map_zero]
  have join : B.rel a ⊔ B.rel g = B.rel g + B.rel a := by
    simpa [disj,add_comm] using inf_add_sup (B.rel a) (B.rel g)
  have ma := h.twist_on (h.free ha) 1
  have mg := h.twist_on (h.free hg.nonneg) 1
  rw [one_smul] at ma mg
  have w := h.price_sort (ma.mono (le_sup_left (b:=g))) (mg.mono le_sup_right)
  rw [← twist_sup, ← twist_inf, disj,twist_zero,join,twist_add] at w
  have ca := hf.compact.of_le ha le
  have aa := h.price_twist ma ca hg 1
  have ag := h.price_twist (h.free ha) ca hg 1
  have e := h.reading_twist hg.test a F.free 1
  rw [one_smul] at aa ag e
  linarith

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
