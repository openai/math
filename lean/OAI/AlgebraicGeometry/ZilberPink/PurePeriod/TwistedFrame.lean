module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectionDerivations
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.GeneratedTwist
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectionGerms
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Twisted frames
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
abbrev TwistedFrame (C : SNCModel V) (N : ℕ) := s.n → C.VO N

namespace TwistedFrame

def rawAt (x : C.T) : C.TwistedFrame N →ₗ[ℂ] Mat s.n where
  toFun f := of (fun k j => (f j).val x k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def raw (f : C.TwistedFrame N) (x : C.T) := rawAt x f

def roll (f : C.TwistedFrame N) (i : C.ι) := C.stripM N i f.raw

def markedFrame (f : C.TwistedFrame N) (i) := C.mark (f.roll i)

def tensorSystem (i : C.ι) (d : s.D) : C.TwistedFrame N →ₗ[ℂ] Mat s.n where
  toFun f := f.markedFrame i d
  map_add' _ _ := by simp only [markedFrame,mark,roll,stripM,raw,map_add,smul_add,mul_add]
  map_smul' _ _ := by
    simp only [markedFrame,mark,roll,stripM,raw,map_smul,RingHom.id_apply,Matrix.mul_smul]
    exact smul_comm ..

variable (f : C.TwistedFrame N)

lemma woven (h : IsUnit (f.raw x)) : C.TwistGeneration N f.raw x :=
  ⟨fun j => (f j).property,h⟩

lemma af (h : IsUnit (f.raw x)) (hi : C.projModel.v x i ≠ 0) : C.AF (f.roll i) x :=
  (f.woven h).af hi

lemma stem (j : s.n) (d i) :
    C.markSection (C.strip N i (f j).val) d = (f.markedFrame i d).col j := rfl

lemma hol (hi : C.projModel.v (C.p d) i ≠ 0) : HolAt (f.markedFrame i) d :=
  regAt_matrix.mpr fun k j => ((f j).property _ hi).hol.apply k

lemma detect (B : HasHeckeForms V) (hi : C.projModel.v (C.p d) i ≠ 0)
    {ℓ : (s.n → ℂ) →L[ℂ] ℂ} (hn : ℓ ≠ 0)
    (hz : ∀ᶠ y in 𝓝 d, ∀ j, ℓ ((tensorSystem i y f).col j) = 0) :
    f = 0 := by
  funext j
  refine Subtype.ext (vo_visibility (p := d) B (f j).property hn ?_)
  filter_upwards [hz,(C.continuous.tendsto d).eventually (C.projModel.open_v hi)] with y hy n
  have : ℓ (C.markSection (C.strip N i (f j).val) y) = 0 := hy j
  rw [C.markSection_strip,map_smul,smul_eq_zero] at this
  exact this.resolve_left (inv_ne_zero (pow_ne_zero N n))

lemma scalar (B : HasHeckeForms V) (hi : C.projModel.v (C.p d) i ≠ 0)
    (g : C.TwistedFrame N) (A : Mat s.n)
    (h : ∀ᶠ y in 𝓝 d, g.markedFrame i y = A * f.markedFrame i y) :
    ∃ a : ℂ, g = a • f := by
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (A.mulVecLin.dualMap)
  obtain ⟨l,hl⟩ := ha.exists_hasEigenvector
  have n : l.toContinuousLinearMap ≠ 0 :=
    (map_ne_zero_iff _ LinearMap.toContinuousLinearMap.injective).mpr hl.2
  refine ⟨a, sub_eq_zero.mp (detect _ B hi n ?_)⟩
  filter_upwards [h] with y hy j
  rw [map_sub,map_smul,show tensorSystem i y g = _ from hy]
  change l (A *ᵥ (f.markedFrame i y).col j - a • (f.markedFrame i y).col j) = 0
  rw [map_sub,map_smul,sub_eq_zero]
  exact DFunLike.congr_fun hl.apply_eq_smul _

/-- Section action given at CM points, after untwisting by projective coordinates. -/
def FrameDerivative (W : C.EquivariantDerivation δ) (g : C.TwistedFrame N) :=
  ∀ j d, d ∈ s.cm → W.SectionDerivative (f j).val (g j).val d N

def ConstantFrame :=
  ∀ (δ : CDer) (W : C.EquivariantDerivation δ), f.FrameDerivative W 0

lemma sectionDerivative [QForm V.X] [QForm C.T] (G : C.AlgebraicSNCModel) (W : C.EquivariantDerivation δ) :
    ∃ g, f.FrameDerivative W g := by
  choose v hv h using fun j => W.exists_sectionDerivative G (f j).property
  exact ⟨fun j => ⟨v j,hv j⟩,h⟩

variable {f} {g : C.TwistedFrame N} {W : C.EquivariantDerivation δ}

lemma FrameDerivative.cm (h : f.FrameDerivative W g) (hd : d ∈ s.cm) (hi : C.projModel.v (C.p d) i ≠ 0) :
    (ms δ (W.β d) 0).act (f.markedFrame i d) = g.markedFrame i d := by
  ext k j
  exact congrFun ((ms_col δ (W.β d) (f.markedFrame i d) j).trans (h j d hd hi)) k

lemma ConstantFrame.cm (h : f.ConstantFrame) (W : C.EquivariantDerivation δ) (hd : d ∈ s.cm) (hi : C.projModel.v (C.p d) i ≠ 0) :
    (ms δ (W.β d) 0).act (f.markedFrame i d) = 0 :=
  ((h _ W).cm hd hi).trans (map_zero (tensorSystem i d))

lemma FrameDerivative.ax_cm [QForm V.X] [QForm C.T] [DecidableEq I]
    (h : f.FrameDerivative W g) (G : C.AlgebraicSNCModel)
    (hd : d ∈ s.cm) (hi : C.projModel.v (C.p d) i ≠ 0)
    (hz : C.QChart z b (C.p d)) (k) :
    (ms δ (W.β d) 0).act (ax (z ∘ C.p) k (f.markedFrame i) d) =
      ax (z ∘ C.p) k (g.markedFrame i) d := by
  have iso := hz.chart.sncChart.isoD
  have col j :
      (vs δ (W.β d)).act (ax (z ∘ C.p) k (cv (f.markedFrame i) j) d) =
        ax (z ∘ C.p) k (cv (g.markedFrame i) j) d := by
    have calm : VectorCompatible (z ∘ C.p) δ W.β (cv (f.markedFrame i) j) d :=
      W.calm_markSection hz.chart.coord (av_strip (f j).property hi)
    have e := calm.comm k
    conv_rhs at e => rw [coefficientDeriv]
    rw [hz.δ_zero (G.pt hd),map_zero,sub_zero] at e
    refine e.symm.trans (ax_congr iso ?_ _)
    filter_upwards [qev_p hz.eventually,(C.continuous.tendsto d).eventually (C.projModel.open_v hi)]
      with y hy n
    exact W.sectionDerivative_coefficientDeriv G hy n (f j).property (g j).property (h j)
  ext l j
  specialize col j
  unfold cv at col
  rw [ax,chart_col iso (f.hol hi),ax,chart_col iso (g.hol hi)] at col
  exact congrFun ((ms_col ..).trans col) l

end TwistedFrame
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
