module

public import OAI.NumberTheory.Langlands.CFT.Decomp
public import OAI.NumberTheory.Langlands.CFT.Act
public import OAI.NumberTheory.Langlands.CFT.H2.Map
import OAI.NumberTheory.Langlands.CFT.DecompGal

/-! Local maps for idèle coefficients. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

variable {K L : Type}
  [Field K] [NumberField K]
  [Field L] [NumberField L]
  {f : K →+* L} (hf : f.IsGalois) {v : Place K} {w : Place L}
  (h : w.restrict f = v)

theorem ideleLoc_equivariant :
    Equivariant (ideleAct f) (unitAct (Place.map f h)) (decompGal hf h)
      (Idele.eval w).toMonoidHom := by
  intro g x
  change Idele.map _ x w = _
  rw [Idele.map_apply _ (restrict_decompGal hf h g)]
  exact Units.ext (map_decompGal hf h g _)

/-- Localization. -/
def ideleLoc : H2 (ideleAct f) →* Br (Place.map f h) :=
  H2.map _ _ _ _ (ideleLoc_equivariant hf h)

theorem idele_single_equivariant :
    Equivariant (unitAct (Place.map f h)) ((ideleAct f).comp (decompGal hf h)) (.id _)
      (Idele.single w).toMonoidHom := by
  intro g x
  apply (Idele.equiv L).injective
  ext1 u
  change Idele.single w (unitAct _ g x) u =
    Idele.map (decompGal hf h g).toRingHom (Idele.single w x) u
  have hw := restrict_decompGal hf h g
  by_cases hu : u = w
  · subst u
    rw [Idele.single_same, Idele.map_apply _ hw, Idele.single_same]
    exact Units.ext (map_decompGal hf h g _).symm
  · have hn : u.restrict (decompGal hf h g).toRingHom ≠ w :=
      fun e => hu (restrict_gal_injective _ (e.trans hw.symm))
    rw [Idele.single_of_ne hu, Idele.map_apply _ rfl, Idele.single_of_ne hn, map_one]

theorem class_single_equivariant :
    Equivariant (unitAct (Place.map f h)) ((classAct f).comp (decompGal hf h)) (.id _)
      (IdeleClass.single w).toMonoidHom := by
  intro g x
  change IdeleClass.single w _ = classAct f (decompGal hf h g) (IdeleClass.single w x)
  rw [← IdeleClass.mk_single, ← IdeleClass.mk_single]
  exact (congrArg (IdeleClass.mk L) (idele_single_equivariant hf h g x)).trans
    (class_equivariant f (decompGal hf h g) _)

/-- Inserting a local class at one place (target cohomology on the local
group, not induced up). -/
def classSingle : Br (Place.map f h) →* H2 ((classAct f).comp (decompGal hf h)) :=
  H2.map _ _ _ _ (class_single_equivariant hf h)

end OAI.NumberTheory.Langlands.CFT
