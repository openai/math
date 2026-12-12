module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeightDataRegular
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.HeckeLine
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineAlg

/-!
# Pulling a heightData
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
variable {C : SNCModel V} {N : ℕ} {d : s.D} {i : C.ι}
variable [QForm V.X] [QForm C.T] {e : C.T → Mat s.n}
variable {P : FormEmbedding V}
namespace HeightData
variable (E : HeightData C P)
variable {U : PeriodQuotient s} {S : SNCModel U} {x : S.T} {g : s.G}

variable (r : ModelCorrespondence S C g)

def ride (x : S.T) :=
  (E.t (r.map x)).turn _ (inv_ne_zero (r.lineFactor_ne P.L x))

lemma chant {u} (n : u x ≠ (0 : ℂ))
    (h : ∀ a, S.AF a x → MorphAt (fun y => u y • P.L.ray (a y)) x) :
    HeightDifference.RegularScale (E.ride r) u x := by
  obtain ⟨e,he⟩ := E.gold.qf (r.map x)
  obtain ⟨i,hi⟩ := C.projModel.some (r.map x)
  have m := r.morph.morphAt x
  refine ⟨n, E.scale i ∘ r.map, E.scale_ne hi, MorphAt.pi (fun k => ?_),
    (E.back_reg hi).morphAt.comp m⟩
  apply ((((E.reg_block hi he k.1).morphAt.comp m).matrix_mulVec
    (h _ (r.af he.af))).apply k.2).congr
  filter_upwards [m.tendsto.eventually he.af.eventually] with y hy
  have b := E.front_eq (u y * (r.lineFactor P.L y)⁻¹) k i hy.unit
  rw [← r.lineFactor_ray, mul_smul,inv_smul_smul₀ (r.lineFactor_ne P.L y),
      HeightDifference.front,mul_smul] at b
  exact b.symm

lemma chants (K : HeckeSpan C g) (x) :
    ∃ u, HeightDifference.RegularScale (E.ride K.left) u x ∧ HeightDifference.RegularScale (E.ride K.right) u x := by
  obtain ⟨_,he⟩ := E.gold.qf (K.left.map x)
  have f := K.left.af he.af
  obtain ⟨u,n,h⟩ := f.light P.L
  have h' a (ha : K.S.AF a x) : MorphAt (fun y => u y • P.L.ray (a y)) x :=
    (((P.L.morph.morphAt _).comp (ha.ratio f)).matrix_mulVec h).congr
      (f.eventually.mono fun _ hy => P.L.pass hy.unit ..)
  exact ⟨_,E.chant K.left n h',E.chant K.right n h'⟩

def hint (j) (x : S.T) :=
  E.word (r.map x) j * r.lineFactor P.L x

lemma played (j d) :
    S.beam P.L (E.hint r j) d = E.c • (P.L.R (s.r g⁻¹) *ᵥ P.f j (g • d)) := by
  refine (r.lineFactor_beam P.L (fun x => E.word x j) d).trans ?_
  rw [beam,mulVec_smul]

lemma read (q : QPt (V.p (g • d))) {j} (n : P.f j (g • d) ≠ 0) :
    (E.ride r (S.p d)).Clear (E.hint r j (S.p d)) ∧
      (E.ride r (S.p d)).heightDiff = E.cost (g • d) := by
  rw [ride,hint,r.eqn]
  have t := r.lineFactor_ne P.L (S.p d)
  exact ⟨(E.clear q n).turn t, (E.clear q n).turn_heightDiff (inv_ne_zero t)⟩

end HeightData
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
