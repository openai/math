module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TangentRigidity
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.QuadraticPerturbation

/-!
# Normalizing a TwistedFrame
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
variable [QForm C.T]

namespace TwistedFrame
variable [DecidableEq I]

/-- A test at a CM point. -/
structure Test (i : C.ι) (z : C.T → I → ℂ) (b : Finset I) where
  d : s.D
  cm : d ∈ s.cm
  hi : C.projModel.v (C.p d) i ≠ 0
  hz : C.QChart z b (C.p d)
  k : Option I
  m : s.n
  n : s.n

variable (f g : C.TwistedFrame N)

def Test.probe (t : Test i z b) :
    C.TwistedFrame N →ₗ[ℂ] C.TwistedFrame N →ₗ[ℂ] ℂ := by
  let F := tensorSystem (N := N) i t.d
  let G := beatLin (N := N) t.hi t.hz.chart.sncChart.isoD t.k
  exact LinearMap.mk₂ ℂ (fun f g => ((F f)ᵀ * s.B.Q * G g) t.m t.n)
    (by intros; rw [map_add,transpose_add,add_mul,add_mul]; rfl)
    (by intros; rw [map_smul,transpose_smul,Matrix.smul_mul,Matrix.smul_mul]; rfl)
    (by intros; rw [map_add,mul_add]; rfl)
    (by intros; rw [map_smul,Matrix.mul_smul]; rfl)

lemma probe_rigid (B : HasHeckeForms V) (hi : C.projModel.v x i ≠ 0)
    (hz : C.QChart z b x) (u : IsUnit (f.raw x))
    (h : ∀ t : Test i z b, t.probe f g + t.probe g f = 0) : g = 0 := by
  have ev := (C.projModel.open_v hi).and (hz.eventually.filter_mono (finer_q _))
  obtain ⟨d,hd,a⟩ := ((C.tendsto_above x).eventually (ev.and (f.af u hi).frame.eventually)).exists
  refine zero_of_skewAt _ _ B hd.1 hd.2.chart.sncChart.isoD a.mark_unit ?_
  have p := ((C.continuous.tendsto d).eventually (C.projModel.open_v hd.1)).and (qev_p hd.2.eventually)
  filter_upwards [p.eventually_nhds] with y py k
  obtain ⟨n,w⟩ := py.self_of_nhds
  have hol (f g : C.TwistedFrame N) : HolAt (f.pairedDerivative g i z k) y :=
    ((f.hol n).lit_transpose.lit_matmul (regAt_const (c := s.B.Q))).lit_matmul (g.hol_beat n w.chart.sncChart.isoD k)
  refine s.eq_cm ((hol f g).continuousAt.add (hol g f).continuousAt) continuousAt_const ?_
  filter_upwards [py] with q hq cm
  ext r l
  exact h ⟨q,cm,hq.1,hq.2,k,r,l⟩

lemma probe_sectionDerivative [QForm V.X] (G : C.AlgebraicSNCModel) {W : C.EquivariantDerivation δ}
    (h : f.FrameDerivative W g) (t : Test i z b) :
    δ (t.probe f f) = t.probe f g + t.probe g f := by
  have a : (ms δ (W.β t.d) 0).act (f.beat i z t.k t.d) = g.beat i z t.k t.d := by
    cases t.k with
    | none => exact h.cm t.cm t.hi
    | some k => exact h.ax_cm G t.cm t.hi t.hz k
  have e := W.act_B t.d (f.markedFrame i t.d) (f.beat i z t.k t.d)
  rw [a,h.cm t.cm t.hi] at e
  exact congrArg (· t.m t.n) e

end TwistedFrame

variable [QForm V.X]

lemma AlgebraicSNCModel.constantFrame (G : C.AlgebraicSNCModel) (h : C.Generates N) (x : C.T) :
    ∃ f : C.TwistedFrame N, f.ConstantFrame ∧ IsUnit (f.raw x) := by
  obtain ⟨_,a⟩ := h x
  let f : C.TwistedFrame N := fun j => ⟨_,a.vo j⟩
  have u : IsUnit (f.raw x) := a.unit
  obtain ⟨i,hi⟩ := C.projModel.some x
  obtain ⟨_,_,z,b,hz⟩ := G.snc x
  classical
  have := h.finite N
  have t := tune (fun t : TwistedFrame.Test i z b => t.probe) f
    (fun g => f.probe_rigid g G.bright hi hz u)
  have c := (TwistedFrame.rawAt (N := N) x).continuous_of_finiteDimensional
  have ev : ∀ᶠ g in 𝓝 f, IsUnit (g.raw x) :=
    (c.tendsto f).eventually (unit_near regAt_id u)
  obtain ⟨g,hg,ug⟩ := (t.and_eventually ev).exists
  refine ⟨g,fun δ W => ?_,ug⟩
  obtain ⟨q,hq⟩ := g.sectionDerivative G W
  have e : q = 0 :=
    hg q (fun t ht => (g.probe_sectionDerivative _ G hq t).symm.trans (δ.eq_zero_qbar ht))
  exact e ▸ hq

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
