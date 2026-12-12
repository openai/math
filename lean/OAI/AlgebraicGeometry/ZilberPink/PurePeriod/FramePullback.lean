module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ModelCorrespondence
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularFrame

/-!
# Pullback on frames for compactified correspondences
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {U V : PeriodQuotient s} {S : SNCModel U} {C : SNCModel V} {g : s.G}

namespace ModelCorrespondence

variable (r : ModelCorrespondence S C g) {x : S.T}

lemma boundaryFrame {t} (ht : C.BoundaryFrame t (r.map x)) :
    S.BoundaryFrame (fun d => s.r g⁻¹ * t (g • d)) x := by
  have hg : Soft (S.above x) s.radius (fun d => s.radius (g • d)) :=
    Soft.radius_smul (.const _) .self
  refine ⟨?_,?_,?_,(Soft.const _).mul (ht.soft.pull (r.tendsto x) hg),?_⟩
  · filter_upwards [(r.tendsto x).eventually ht.hol] with d hd
    exact regAt_const.lit_matmul (hd.comp (s.hol _ _))
  · filter_upwards [(r.tendsto x).eventually ht.unit] with d hd
    exact (s.runit _).mul hd
  · filter_upwards [(r.tendsto x).eventually ht.eqvt] with d hd h hh
    have eq := hd _ (r.conj h hh)
    rw [mul_smul,inv_smul_smul,mul_smul] at eq
    rw [eq, ← mul_assoc, ← map_mul, ← mul_assoc, inv_mul_cancel_left,map_mul,mul_assoc]
  · simp only [Matrix.mul_inv_rev]
    exact (ht.soft_inv.pull (r.tendsto x) hg).mul (.const _)

/-- Hecke transport on the bundle at any point (pullback direction). -/
def trans (x : S.T) :=
  S.frameChange (fun d => s.r g⁻¹ * C.anchor (r.map x) (g • d)) x

lemma trans_unit (x) : IsUnit (r.trans x) :=
  (r.boundaryFrame (C.boundaryFrame_anchor _)).frame.unit

lemma limit (x) :
    Tendsto (fun d => (S.anchor x d)⁻¹ * (s.r g⁻¹ * C.anchor (r.map x) (g • d)))
      (S.above x) (𝓝 (r.trans x)) :=
  ((S.boundaryFrame_anchor x).ratio (r.boundaryFrame (C.boundaryFrame_anchor _))).tendsto

lemma interior (d) :
    S.gauge d * r.trans (S.p d) = s.r g⁻¹ * C.gauge (g • d) := by
  have t := S.self_above (d := d) (r.boundaryFrame (C.boundaryFrame_anchor _)).mark_frameChange
  rw [mark] at t
  unfold trans
  rw [t,r.eqn]
  rfl

def pull (e : C.T → Mat s.n) (x : S.T) :=
  r.trans x * e (r.map x)

lemma mark_pull (e d) :
    S.mark (r.pull e) d = s.r g⁻¹ * C.mark e (g • d) := by
  rw [mark,pull,← mul_assoc,r.interior,r.eqn,mul_assoc,mark]

lemma frame {e} (he : C.Frame e (r.map x)) : S.Frame (r.pull e) x where
  boundaryFrame := (r.boundaryFrame he.boundaryFrame).congr (.of_forall fun _ => (r.mark_pull ..).symm)
  endpt := by
    filter_upwards [r.morph.continuous.continuousAt.eventually he.eventually] with y hy
    apply ((r.limit y).mul (hy.tendsto.comp (r.tendsto y))).congr'
    filter_upwards [(r.tendsto y).eventually (C.boundaryFrame_anchor _).unit] with d hd
    rw [Function.comp_apply,mul_assoc,mul_assoc,mir hd,r.mark_pull]

lemma af {e} (he : C.AF e (r.map x)) : S.AF (r.pull e) x := by
  refine ⟨fun j => ⟨fun y => ?_,?_⟩, (r.trans_unit x).mul he.unit⟩
  · have f := C.frame_origin (r.map y)
    apply (r.frame f).mv
    apply (((he.av j).mer (r.map y) f).pull (r.morph.holAt _) (r.freq y)).congr
    exact .of_forall fun t => by
      change _ = (_ * _)⁻¹ *ᵥ r.trans t *ᵥ cv e j _
      rw [Matrix.mul_inv_rev,← mulVec_mulVec,imv (r.trans_unit t)]
  · exact ((r.morph.morphAt x).tendsto.eventually he.eventually).mono
      fun _ hy => (r.frame hy.frame).hv_col j

end ModelCorrespondence
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
