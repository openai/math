module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange

/-!
# Lie algebras of Weil restrictions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common

variable {K L S T : Type} [CommRing K] [CommRing L] [CommRing S] [CommRing T]

open scoped DualNumber

lemma RingPushout.dualNumber (f : K →+* L) :
    RingPushout f (algebraMap K K[ε]) (algebraMap L L[ε]) (DualNum.map f) := by
  have hε : DualNum.map f ε = ε := by ext <;> simp
  refine .mk (DualNum.map_comp_algebraMap f).symm ?_
  intro X _ a b h
  let := a.toAlgebra
  let u : L[ε] →ₐ[L] X :=
    DualNumber.lift ⟨(Algebra.ofId L X, b ε), by simp [← map_mul], fun _ => Commute.all _ _⟩
  have hu : u ε = b ε := DualNumber.lift_apply_eps _
  refine ⟨↑u, ⟨u.comp_algebraMap, ?_⟩, ?_⟩
  · apply DualNumber.ringHom_ext
    · rw [RingHom.comp_assoc, DualNum.map_comp_algebraMap, ← RingHom.comp_assoc,
        u.comp_algebraMap]
      exact h
    · rw [RingHom.comp_apply, hε]
      exact hu
  · rintro v ⟨h₁, h₂⟩
    apply DualNumber.ringHom_ext
    · rw [h₁, u.comp_algebraMap]
      rfl
    · simpa [hε, hu] using DFunLike.congr_fun h₂ ε

namespace GS

variable (K) [Algebra K L] (X : GS L) [HasRes K X]

local notation "η" => algebraMap K L

lemma bijective_resLie :
    Bijective fun x => (X.resEval K).lie ((X.res K).lieExtend L x) := by
  have hd := RingPushout.dualNumber η
  refine ⟨fun x y h => Lie.ext ((X.bijective_resPt hd).injective
    (congrArg Lie.val h)), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := (X.bijective_resPt hd).surjective y.val
  refine ⟨⟨x, ?_⟩, Lie.ext hx⟩
  apply (X.resPts K).injective
  rw [map_zero]
  have hy := y.reduce_eq_zero
  rw [← hx, map_resPt] at hy
  change X.resPt (i := .id L) (f := .id K) η rfl ((X.res K).map _ _ _) = _
  rw [resPt_map]
  exact hy

@[instance_reducible]
def resLie : (X.res K).Lie ≃ₗ[K] X.Lie :=
  LinearEquiv.ofBijective
    (((X.resEval K).lie.restrictScalars K).comp ((X.res K).lieExtend L))
    (X.bijective_resLie K)

lemma resLie_def (x : (X.res K).Lie) :
    X.resLie K x = (X.resEval K).lie ((X.res K).lieExtend L x) := rfl

lemma resLie_val (x : (X.res K).Lie) :
    (X.resLie K x).val = X.resPt _ (RingPushout.dualNumber η).comm x.val := rfl

variable {K X}

lemma resLie_resMap {X' : GS L} [HasRes K X'] (u : X ⟶ X') (x : (X.res K).Lie) :
    X'.resLie K ((resMap K u).lie x) = u.lie (X.resLie K x) :=
  Lie.ext (resPt_resMap u _ (RingPushout.dualNumber η).comm x.val)

lemma resLie_resUnit (Y : GS K) [HasRes K (Y.bc η)] (y : Y.Lie) :
    (Y.bc η).resLie K ((Y.resUnit L).lie y) = Y.lieExtend L y :=
  Lie.ext (resPt_resUnit _ (RingPushout.dualNumber η).comm y.val)

lemma resCoord_lieBaseChange {f : K →+* S} (i : L →+* S) (h : i.comp η = f)
    (x : (X.res K).Lie) :
    (X.resCoord f i h).lie ((X.res K).lieBaseChange f x) =
      X.lieBaseChange i (X.resLie K x) := by
  subst f
  rw [resCoord_eq, resLie_def, ← (X.resEval K).lie_baseChange]
  congr 1
  exact ((X.res K).lieMap_lieBaseChange (f := η) i rfl x).symm

lemma resLie_resBCMap [Algebra S T] (f : K →+* S) (i : L →+* T)
    (h : i.comp η = (algebraMap S T).comp f) [HasRes S (X.bc i)] (x : (X.res K).Lie) :
    (X.bc i).resLie S ((X.resBCMap f i h).lie ((X.res K).lieBaseChange f x)) =
      X.lieBaseChange i (X.resLie K x) := by
  rw [resLie_def, ← NatHom.lie_extend, ← LinearMap.comp_apply, ← comp_lie,
    resBCMap_resEval]
  rw [← resCoord_lieBaseChange i h]
  congr 1
  exact (X.res K).lieMap_lieBaseChange (f := f) (algebraMap S T) rfl x

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
