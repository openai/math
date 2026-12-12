module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Regularization
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FramePullback
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover

/-!
# Hecke comparison of regularizations

On a knot (compactified Hecke), pull back in two ways; compare on a frame.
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
variable {I : Type} [Fintype I] [DecidableEq I] {δ : CDer} {β : s.D → Mat s.n} {d : s.D}

namespace ModelCorrespondence

variable {z : S.T → I → ℂ}

lemma af_exists (r : ModelCorrespondence S C g) (B : HasHeckeForms V) (x : S.T) : ∃ e, S.AF e x :=
  let ⟨_,h⟩ := C.af B (r.map x)
  ⟨_,r.af h⟩

lemma calm (r : ModelCorrespondence S C g) (B : HasHeckeForms V) (h : C.RegularizedAt δ β (g • d))
    (hz : EtaleCoord z (S.p d)) {e} (he : S.AF e (S.p d)) :
    MatrixCompatible (z ∘ S.p) δ (fun q => β (g • q)) 0 (fun q => s.r g * S.mark e q) d := by
  classical
  obtain ⟨J,_,w,_,hw⟩ := C.snc (C.p (g • d))
  obtain ⟨f,hf⟩ := C.af B (C.p (g • d))
  have old := isoD hw.coord
  have k := (h hw.coord hf).pull (s.holIsoAt g d) old
  have k' : MatrixCompatible (z ∘ S.p) δ (fun q => β (g • q)) 0 (fun q => C.mark f (g • q)) d := by
    refine k.change (old.comp (s.holIsoAt g d)) (isoD hz) fun i => ?_
    have m : MorphAt w (r.map (S.p d)) := (r.eqn d).symm ▸ hw.coord.morphAt
    simpa only [Function.comp_def,r.eqn] using
      calmScD hz ((m.comp (r.morph.morphAt _)).apply i) δ
  have p := r.af (x := S.p d) (by rw [r.eqn]; exact hf)
  refine ((k'.matmul (calmMD hz (p.ratio he) δ) (isoD hz)).congr (isoD hz) ?_)
  filter_upwards [ev_p p.eventually] with q hq
  have eq : s.r g * S.mark (r.pull f) q = C.mark f (g • q) := by
    rw [r.mark_pull,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
  rw [← eq,mul_assoc,mark,mul_assoc,Function.comp_apply,mir hq.unit,mark]

end ModelCorrespondence

namespace HeckeSpan

lemma calm (r : HeckeSpan C g) (B : HasHeckeForms V) (h : ∀ q, C.RegularizedAt δ β q)
    {z : r.S.T → I → ℂ} (hz : EtaleCoord z (r.S.p d)) :
    MatrixCompatible (z ∘ r.S.p) δ (fun q => β (g • q)) β (fun _ => s.r g) d := by
  obtain ⟨e,he⟩ := r.left.af_exists B (r.S.p d)
  have k : MatrixCompatible (z ∘ r.S.p) δ β 0 (r.S.mark e) d := by
    simpa only [one_smul,map_one,one_mul] using r.left.calm B (h _) hz he
  exact k.cancel_right (isoD hz) he.frame.mark_unit regAt_const (r.right.calm B (h _) hz he)

lemma independent (r : HeckeSpan C g) (B : HasHeckeForms V) (h : ∀ q, C.RegularizedAt δ β q) (d d') :
    β (g • d) * s.r g - s.r g * β d = β (g • d') * s.r g - s.r g * β d' := by
  classical
  have a : IsLocallyConstant (fun q => (ms δ (β (g • q)) (β q)).act (s.r g)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    obtain ⟨I,_,z,_,hz⟩ := r.S.snc (r.S.p q)
    exact fixed_of_calm (isoD hz.coord)
      ((ev_p hz.coord.eventually).mono fun _ hq => r.calm B h hq)
  simpa only [ms_act,add_sub_assoc,add_right_inj] using a.apply_eq_of_preconnectedSpace d d'

end HeckeSpan
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
