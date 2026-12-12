module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Descend
public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal

/-!
# The rational compactification
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG

lemma qself {X : Type} [Var X] [QForm X] {x : X} {P : X → Prop}
    (h : ∀ᶠ y in qnhds x, P y) : P x :=
  self_of_znhds (h.filter_mono znhds_le_qnhds)

lemma finer_q {X : Type} [Var X] [QForm X] (x : X) :
    𝓝 x ≤ qnhds x :=
  nhds_le_znhds.trans znhds_le_qnhds

lemma qev {X : Type} [Var X] [QForm X] {x : X} {P : X → Prop}
    (h : ∀ᶠ y in qnhds x, P y) : ∀ᶠ y in qnhds x, ∀ᶠ t in qnhds y, P t :=
  @Filter.Eventually.eventually_nhds _ (qzar X) _ _ h

namespace SNCModel

variable {s : PureDomain} {V : PeriodQuotient s}

structure AlgebraicSNCModel (C : SNCModel V) [QForm V.X] [QForm C.T] : Prop extends C.Rational where
  cm : V.CM
  bright : HasHeckeForms V

variable {C : SNCModel V} [QForm C.T] {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T} {d : s.D}

lemma QChart.chart (hz : C.QChart z b x) : C.Chart z b x :=
  qself hz.eventually_chart

lemma QChart.eventually (hz : C.QChart z b x) :
    ∀ᶠ y in qnhds x, C.QChart z b y :=
  (hz.qmorphAt.eventually.and (qev hz.eventually_chart)).mono fun _ hy => ⟨hy.1,hy.2⟩

lemma QChart.δ_zero (hz : C.QChart z b (C.p d)) (hd : QPt (C.p d)) (δ : CDer) :
    δ ∘ (z ∘ C.p) d = 0 :=
  δ_zero_vec δ (hz.qmorphAt.map_qpt hd)

lemma qev_p {P : C.T → Prop} (h : ∀ᶠ y in qnhds (C.p d), P y) :
    ∀ᶠ t in 𝓝 d, P (C.p t) :=
  (C.continuous.tendsto d).eventually (h.filter_mono (finer_q _))

variable [QForm V.X]

lemma AlgebraicSNCModel.pt (G : C.AlgebraicSNCModel) (hd : d ∈ s.cm) : QPt (C.p d) :=
  G.u.map_qpt (G.cm d hd)

lemma EquivariantDerivation.coefficientDeriv_eq {δ} (W : C.EquivariantDerivation δ) (G : C.AlgebraicSNCModel) (hz : C.QChart z b (C.p d))
    {L : FlagLine s} {q} (hq : L.Form V.Γ q) :
    W.lineDeriv L z q d = W.delta L q d := by
  apply s.eq_cm (W.hol_form hz.chart.coord hq).continuousAt
    ((W.delta_form hq).hol d).continuousAt
  filter_upwards [qev_p hz.eventually] with t ht h
  rw [W.delta_cm hq h,lineDeriv,coefficientDeriv,ht.δ_zero (G.pt h),map_zero,sub_zero]

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
