module

public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.SU2Basic
import OAI.NumberTheory.Langlands.SU2.Torus
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Presenting a finite stabilizer
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open WeilDegree MeasureTheory Set _root_.Topology Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F}

/-- A presentation of a field stabilizer by a closed subgroup and SU(2). -/
structure Presentation (P : Prolong K ι v) where
  W : ClosedSubgroup P.D
  s : SU2 →ₜ* P.D
  comm (w : W) (u) : Commute (w : P.D) (s u)
  onto (d : P.D) : ∃ w : W, ∃ u, (w : P.D) * s u = d

namespace Presentation

open Langlands

variable {P : Prolong K ι v} (S : Presentation P)

def joint : S.W × SU2 →ₜ* P.D where
  toFun z := z.1 * S.s z.2
  map_one' := by simp
  map_mul' x y := by
    change ((x.1:P.D) * y.1) * S.s (x.2*y.2) = (x.1 * S.s x.2) * (y.1 * S.s y.2)
    rw [map_mul,mul_assoc,← mul_assoc (y.1 : P.D), (S.comm _ _).eq, mul_assoc, mul_assoc]
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
    ((map_continuous _).comp continuous_snd)


lemma joint_apply (z) : S.joint z = z.1 * S.s z.2 := rfl

lemma joint_surjective : Surjective S.joint := by
  intro d
  obtain ⟨w,u,h⟩ := S.onto d
  exact ⟨(w,u),h⟩

variable [StabProjection K]

/-- Projection to the Weil group. -/
def π : S.W →ₜ* LocalWeil v.Comp :=
  P.toWeil.comp S.W.subtypeₜ

lemma toWeil_s (u) : P.toWeil (S.s u) = 1 := by
  let c := (LocalWeil.toGalois v.Comp).comp (P.toWeil.comp S.s)
  have h := (isPreconnected_range (map_continuous c)).subsingleton
    (mem_range_self u) (mem_range_self 1)
  rw [map_one] at h
  exact LocalWeil.injective_toGalois _ (h.trans (map_one _).symm)

lemma toWeil_joint (z) : P.toWeil (S.joint z) = S.π z.1 := by
  rw [joint_apply,map_mul,toWeil_s,mul_one]
  rfl

lemma π_surjective : Surjective S.π := by
  intro w
  obtain ⟨d,rfl⟩ := P.toWeil_surjective w
  obtain ⟨z,rfl⟩ := S.joint_surjective d
  exact ⟨z.1,(S.toWeil_joint z).symm⟩

lemma proper_π : IsProperMap S.π :=
  P.toWeil_isProperMap.comp S.W.isClosed'.isClosedEmbedding_subtypeVal.isProperMap

end Presentation

variable [StabProjection K] {P : Prolong K ι v} (S : Presentation P)

scoped instance : WeilDegree S.W where
  q := q (LocalWeil v.Comp)
  deg w := deg (S.π w)
  one_lt_q := one_lt_q
  deg_mul x y := by rw [map_mul,deg_mul]
  deg_surjective := deg_surjective.comp S.π_surjective
  continuous_deg := continuous_deg.comp (map_continuous _)
  compact_ker := S.proper_π.isCompact_preimage compact_ker

lemma Presentation.q_eq : q S.W = v.q := v.resCard_comp

abbrev step (v : FinPlace F) := Real.log v.q

lemma step_pos (v : FinPlace F) : 0 < step v := Place.finite_period_pos v

lemma Presentation.time_joint (z) :
    (P.time (S.joint z)).toAdd = deg z.1 * step v := by
  rw [← P.ntime_toWeil, S.toWeil_joint, LocalWeil.ntime_apply_na, v.resCard_comp]
  rfl

lemma Presentation.time_joint_iff (z) (n : ℤ) :
    (P.time (S.joint z)).toAdd = n * step v ↔ deg z.1 = n := by
  rw [S.time_joint, mul_left_inj' (step_pos v).ne', Int.cast_inj]

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
