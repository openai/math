module

public import OAI.NumberTheory.Langlands.BlochKato.Weighs
public import OAI.NumberTheory.Langlands.BlochKato.Field
public import OAI.Analysis.Langlands.Age.Valid
import OAI.Analysis.Langlands.Age.Extend

/-!
# Lifting ordinary transverse projection to scores

Weighted interactions integrate Lipschitzly in the score, so give a response;
its identification on trial flags then extends to all scores in both domains.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Radar

open Analysis.Langlands
open Section _root_.MeasureTheory TimeGroup _root_.Filter
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F}

variable [F.Sound] [Fam.OrdinaryAPI] [Fam.BasicAPI] [Fam.PaintAPI]
  [Scope.RoomAPI] [Scope.MeasAPI] [Scope.SunAPI]

theorem Weighs.response_Jpt {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → Gauge F} {i : Bool} {k : Ω → ℝ}
    (w : Weighs g μ k) (h : R.GaugeLaws i μ g) (M : F.Model) :
    F.Response
      (fun x => ∫ z, k z * (g z).J x M ∂μ)
      (fun x => ∫ z, k z * (g z).Jpt x M ∂μ) where
  point C _ _ hs := w.Jpt_point h M C hs
  tendsto e := ((w.lip_Jpt h M).continuous.tendsto _).comp e.lim

variable [Fam.AxisAPI] [Fam.RRAPI] [Slate.API]
  {M : F.Model} {f : Age G} {x : Score2 F.Generic}

theorem Core.field_formula_of_regular (h : R.Core) (hd : DenseRange B.score.vec)
    (hm : M.Admissible) (hf : B.score.Test f)
    (hr : ∀ {y}, F.Regular y →
      ⟪M.spectral y - F.free.spectral y, B.score.vec f⟫ =
        ∫ z, Age.rt z * (R.rel z).J y M * B.score.K f z ∂kappa G)
    (hx : x ∈ F.free.pair.dom) :
    ⟪M.field x - F.free.field x, B.score.vec f⟫ =
      ∫ z, Age.rt z * (R.rel z).Jpt x M * B.score.K f z ∂kappa G := by
  have hk : B.score.Kernel f (B.score.K f) := by
    rw [Age.Score.K, dite_eq_left hf]
    exact hf.choose_spec
  obtain ⟨C, hb⟩ := hk.bounded
  have rhs := (h.rel_rt.mul_bdd hk.continuous.aemeasurable (.of_forall hb)).response_Jpt
    h.rel_laws M
  have lhs := ((hm.response h.affine hd).sub (h.affine.free.response h.affine hd)).inner_const
    (B.score.vec f)
  simp_rw [mul_right_comm (Age.rt _) _ (B.score.K f _)] at hr ⊢
  exact (lhs.congr hr).unique rhs F.trialFacts hx

theorem Core.field_formula (h : R.Core) (hd : DenseRange B.score.vec)
    (hm : M.Tame) (hc : f.Compact) (hf : B.score.Test f)
    (hx : x ∈ F.free.pair.dom) :
    ⟪M.field x - F.free.field x, B.score.vec f⟫ =
      ∫ z, Age.rt z * (R.rel z).Jpt x M * B.score.K f z ∂kappa G :=
  h.field_formula_of_regular hd hm.1 hf (fun hy => h.spectral hm hy hc hf) hx

theorem Core.field_formula' [SecondCountableTopology G] (h : R.Core)
    (hs : B.score.Sound) (hr : Age.Rich G) (hm : M.Tame) (hf : B.score.Test f)
    (hx : x ∈ F.free.pair.dom) :
    ⟪M.field x - F.free.field x, B.score.vec f⟫ =
      ∫ z, Age.rt z * (R.rel z).Jpt x M * B.score.K f z ∂kappa G :=
  hs.extend_compact_tests hr _ _
    (h.rel_rt.integrable_Jpt h.rel_laws x M)
    (fun _ hc ht => h.field_formula hs.dense hm hc ht hx) _ hf

end OAI.NumberTheory.Langlands.BlochKato.Radar
