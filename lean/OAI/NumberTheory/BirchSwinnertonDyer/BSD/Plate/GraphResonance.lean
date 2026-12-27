module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.CrossZip

/-!
# Tate cord from the multiplicative group

The winding class gives an isomorphism from Tate(-1) to the degree
one cord.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Mesh ExtQ Function Sing
open scoped TensorProduct

namespace Dia

variable {R V : Type} [CommRing R] (D : Dia (QP R)) (b : V → R →+* Qbar)

open LinearMap
open scoped TensorProduct

private theorem tate_span_bc {K : Type} [Field K] [CharZero K]
    {U : Type} [AddCommGroup U] [Module ℚ U] (x : U) (z : K ⊗[ℚ] ℚ) :
    (toSpanSingleton ℚ U x).baseChange K z = aug K z • emb K x := by
  induction z using induction_emb with
  | add | smul => simp [*,add_smul,smul_smul]
  | emb q => simp [Rat.cast_smul_eq_qsmul]

private theorem cordN_tate
    (n t : ℤ)
    (x : ∀ (a : R →+* ℂ) (K : Type) [Field K] [CharZero K],
      ((D.pt a).B K).slice n)
    (coeff : ∀ a K [Field K] [CharZero K] (φ : ℚ →+* K),
      (D.pt a).extB φ (x a ℚ) = x a K)
    (act : ∀ v w (e : Arrow b v w), e.act.cross e.h.eq D (x (arch (b v)) ℂ) =
      (e.wave : ℂ)^t • (x (arch (b w)) ℂ).val) :
    (Cord.tate (geo b) t).Hom (D.cordN b n)
      (fun v => toSpanSingleton ℚ _ (x (arch (b v)) ℚ)) := by
  refine ⟨fun {v w} (e : Arrow b v w) (z : ℂ ⊗[ℚ] ℚ) => ?_⟩
  have hz : (Cord.tate (geo b) t).fly e z = (e.wave : ℂ)^t • z := Cord.twist_fly ..
  rw [hz, map_smul]
  have hspan (u : V) := tate_span_bc (K := ℂ) (U := (D.cordN b n).fiber u)
    (x (arch (b u)) ℚ) z
  erw [hspan w, hspan v]
  rw [map_smul, smul_comm]
  refine congrArg (aug ℂ z • ·) ?_
  apply inflateN_injective
  rw [map_smul,fly_cordN]
  apply Subtype.ext
  change (e.wave : ℂ)^t • (inflateN _ _ _ _).val = _
  simp only [DG.Hom.coe_slice,coe_inflateN,
    baseChange_emb,inflate_emb,DG.sliceIn_apply,coeff]
  exact (act v w e).symm

end Dia

namespace CircleMark

variable {X : Type} [TopologicalSpace X] (c : CircleMark X) (K : Type) [Field K]

@[expose] def windSlice : (Betti X K).slice 1 :=
  ⟨c.winding K,c.deg_winding⟩

theorem bijective_windSlice :
    Bijective (LinearMap.toSpanSingleton K _ (c.windSlice K)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    have h : a • c.winding K = 0 := congrArg Subtype.val ha
    rw [smul_winding] at h
    rw [← c.evalLoop_wind a,h,map_zero]
  · intro x
    exact ⟨_,Subtype.ext (c.evalLoop_smul_winding (DG.mem_slice.mp x.2))⟩

/-- Winding basis in degree one. -/
@[expose] def windingIso : K ≃ₗ[K] (Betti X K).slice 1 :=
  LinearEquiv.ofBijective _ (c.bijective_windSlice K)

@[simp] theorem coe_windingIso (a) :
    (c.windingIso K a : Betti X K) = a • c.winding K := rfl

theorem windingIso_symm_apply (x) :
    (c.windingIso K).symm x = evalLoop c.loop x.val :=
  (c.windingIso K).injective ((LinearEquiv.apply_symm_apply _ _).trans
    (Subtype.ext (c.evalLoop_smul_winding (DG.mem_slice.mp x.2))).symm)

end CircleMark

namespace QP

variable {R V : Type} [CommRing R] (b : V → R →+* Qbar)

open scoped Common.Analytic

theorem cord_gm_winding :
    (Cord.tate (geo b) (-1)).Over ((gm R).cordN b 1)
      (fun v => (gmMark (arch (b v))).windingIso ℚ) := by
  refine (Dia.of (gm R)).cordN_tate b 1 (-1) (fun a K _ _ => (gmMark a).windSlice K)
    (fun a _ _ _ φ => (gmMark a).bCoeff_winding φ) ?_
  intro v w e
  rw [Actor.cross_eq, zpow_neg_one]
  exact Filter.eventually_pure.mp (e.act.zip_good e.h.eq).mark

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
