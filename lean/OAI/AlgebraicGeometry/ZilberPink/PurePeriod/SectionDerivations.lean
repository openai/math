module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.AlgebraicSNCModel
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.VecTwist
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectionGerms
import OAI.AlgebraicGeometry.ZilberPink.AG.CPRep
import OAI.AlgebraicGeometry.ZilberPink.AG.QBasics

/-!
# Wild derivations act in spaces of global sections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel
variable {C : SNCModel V} {N : ℕ} {x : C.T} {d : s.D} {i : C.ι}
variable {I : Type} [Fintype I] {z : C.T → I → ℂ} {b : Finset I} {δ : CDer}

lemma VT.eq_cm {v w}
    (hv : C.VT N v x) (hw : C.VT N w x)
    (hi : C.projModel.v x i ≠ 0)
    (h : ∀ᶠ d in C.above x, d ∈ s.cm →
      C.markSection (C.strip N i v) d = C.markSection (C.strip N i w) d) :
    v x = w x := by
  apply (smul_right_injective _ (inv_ne_zero (pow_ne_zero N hi)))
  apply (hv hi).ext (hw hi)
  filter_upwards [(C.tendsto_above x).eventually
    ((hv hi).eventually.and (hw hi).eventually),above_eventually h] with d hd eq
  exact s.eq_cm hd.1.hol.continuousAt hd.2.hol.continuousAt eq

namespace EquivariantDerivation
variable (W : C.EquivariantDerivation δ)

/-- A section w echoes the action of the wild derivation on v at d. -/
def SectionDerivative (v w : C.T → s.n → ℂ) (d : s.D) (N : ℕ) : Prop :=
  ∀ ⦃i⦄, C.projModel.v (C.p d) i ≠ 0 →
    (W.core d).act (C.markSection (C.strip N i v) d) = C.markSection (C.strip N i w) d

variable [QForm V.X] [QForm C.T] (G : C.AlgebraicSNCModel)
include G

lemma sectionDerivative_of_one (hd : d ∈ s.cm) (hi : C.projModel.v (C.p d) i ≠ 0)
    {v w} (eq : (W.core d).act (C.markSection (C.strip N i v) d) = C.markSection (C.strip N i w) d) :
    W.SectionDerivative v w d N := by
  intro j hj
  have move u : C.markSection (C.strip N j u) d =
      (C.projModel.v (C.p d) i ^ N / C.projModel.v (C.p d) j ^ N) • C.markSection (C.strip N i u) d := by
    rw [markSection,markSection,← strip_scale hi,mulVec_smul]
  have qp := (qmorphAt_normVec (C.projModel.chart.mpr hj)).map_qpt (G.j.map_qpt (G.pt hd))
  have p := qpt_complex.mp (qpt_pi_iff.mp qp i)
  rw [move,move w,Slot.rule,eq,← div_pow,C.projModel.v_div hj,δ.eq_zero_qbar (pow_mem p N),
    zero_smul,add_zero]

lemma local_sectionDerivative {v} (hv : v ∈ C.VO N) (x : C.T) :
    ∃ w, C.VT N w x ∧ ∀ᶠ d in C.above x, d ∈ s.cm → W.SectionDerivative v w d N := by
  obtain ⟨_,_,z,_,hz⟩ := G.snc x
  obtain ⟨i,hi⟩ := C.projModel.some x
  obtain ⟨t,ht,e⟩ := W.sails hz.chart (av_strip hv hi)
  let w y := C.projModel.v y i ^ N • t y
  have eq : t =ᶠ[𝓝 x] C.strip N i w := by
    filter_upwards [C.projModel.open_v hi] with y hy
    exact (inv_smul_smul₀ (pow_ne_zero N hy) _).symm
  refine ⟨w,vt_at hi (ht.congr eq),?_⟩
  filter_upwards [e,(C.tendsto_above x).eventually (eq.and ((C.projModel.open_v hi).and
    (hz.eventually.filter_mono (finer_q _))))] with d he ⟨a,b,k⟩ hd
  apply W.sectionDerivative_of_one G hd b
  rw [vectorDeriv,coefficientDeriv,k.δ_zero (G.pt hd),map_zero,sub_zero,markSection,markSection,a] at he
  exact he

lemma exists_sectionDerivative {v} (hv : v ∈ C.VO N) :
    ∃ w ∈ C.VO N, ∀ d ∈ s.cm, W.SectionDerivative v w d N := by
  choose f hf he using W.local_sectionDerivative G hv
  refine ⟨fun y => f y y,?_,?_⟩
  · intro x i hi
    apply (hf x hi).congr
    filter_upwards [(hf x).eventually,C.eventually_eventually (he x),C.projModel.open_v hi]
      with y hy eq hn
    rw [strip,strip]
    congr 1
    apply hy.eq_cm (hf y) hn
    filter_upwards [eq,he y,(C.tendsto_above y).eventually (C.projModel.open_v hn)] with d a b k h
    exact (a h k).symm.trans (b h k)
  · intro d hd i hi
    exact C.self_above (he _) hd hi

lemma sectionDerivative_coefficientDeriv (hz : C.QChart z b (C.p d)) (hi : C.projModel.v (C.p d) i ≠ 0)
    {v w} (hv : v ∈ C.VO N) (hw : w ∈ C.VO N) (he : ∀ y ∈ s.cm, W.SectionDerivative v w y N) :
    vectorDeriv (z ∘ C.p) δ W.β (C.markSection (C.strip N i v)) d =
      C.markSection (C.strip N i w) d := by
  classical
  apply s.eq_cm (W.calm_markSection hz.chart.coord (av_strip hv hi)).good.continuousAt
    (hw _ hi).hol.continuousAt
  filter_upwards [qev_p hz.eventually,(C.continuous.tendsto d).eventually (C.projModel.open_v hi)]
    with y k n h
  rw [coefficientDeriv,k.δ_zero (G.pt h),map_zero,sub_zero]
  exact he y h n

end EquivariantDerivation
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
