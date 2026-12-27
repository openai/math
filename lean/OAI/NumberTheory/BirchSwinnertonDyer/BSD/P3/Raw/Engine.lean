module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Motor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushNat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic

/-!
# Running motor

Push-forward by arithmetic evaluation of the raw scalar ribbon
wide systems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common P4
open _root_.CategoryTheory CategoryTheory Limits

namespace Sheet

variable {C : Context}

abbrev source (D : Sheet C) (a : Spokes) := (D.ribbon a).wide C

lemma can (D : Sheet C) (a : Spokes) (M : FAb) :
    (D.source a).CanPush (C.R.eval.obj M.obj) :=
  (D.source a).canPush_of_split _ ((D.ribbon a).isSplit _)

end Sheet

variable {C : Context} {D E : Sheet C} {a b : Spokes}

lemma Pass.link (h : Pass D E a b) : Ribbon.Link C (D.ribbon a) (E.ribbon b) :=
  Ribbon.scalar_link (D.valid h.src) (E.valid h.trg) h.star h.sheet

def engine (C : Context) : Motor C where
  W D := C.R.eval.flip.obj D.lamp
  inc d := C.R.eval.flip.map (Sheet.spread d)
  additive D := inferInstance
  finiteLimits D := inferInstance
  leftAdjoint D := inferInstance
  inc_refl D := by rw [Sheet.spread_refl, C.R.eval.flip.map_id]
  inc_inc d e := by rw [← Functor.map_comp,Sheet.spread_spread]
  split h := h.lamp.post C.R.eval.flip
  wide D a M := (D.source a).push _ (D.can a M)
  ceil _ _ _ := rfl
  floor _ _ _ := rfl
  coeff D a _ _ f := Wide.pushNat (C.R.eval.map f.hom) _ _
  shift D E a b M := (Ribbon.res C (D.ribbon a) (E.ribbon b)).push _ _ _
  coeff_fits _ _ _ _ _ := Wide.pushNat_fits _ _ _
  coeff_id D a M := by
    change Wide.pushNat (C.R.eval.map (𝟙 _)) _ _ = _
    rw [C.R.eval.map_id, Wide.pushNat_id]
  coeff_comp D a _ M _ f g := by
    change Wide.pushNat (C.R.eval.map (f.hom ≫ g.hom)) _ _ = _
    rw [C.R.eval.map_comp]
    exact (Wide.pushNat_comp _ _ _ (D.can a M) _).symm
  coeff_add D a _ _ f g := by
    change Wide.pushNat (C.R.eval.map (f.hom + g.hom)) _ _ = _
    rw [C.R.eval.map_add,Wide.pushNat_add]
  coeff_shift _ _ _ _ _ _ _ := (Wide.pushNat_naturality ..).symm
  fits {D E _ _} h _ :=
    (Ribbon.scalar_fits (D.valid h.src) (E.valid h.trg) h.star h.sheet).push _ _ _
  shift_refl D _ h _ := by rw [Ribbon.res_self (D.valid h), Wide.Hom.push_id]
  shift_shift h k _ := by rw [← Wide.Hom.push_comp,h.link.comp k.link]

/-- Seal against kernel unfolding. -/
noncomputable opaque sealedMotor (C : Context) : { m : Motor C // m = engine C } :=
  ⟨_, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
