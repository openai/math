module

public import OAI.NumberTheory.Langlands.CFT.Brauer
public import OAI.NumberTheory.Langlands.AdeleMap

/-! Idèle module structure and functoriality. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

variable {K L K' L' : Type}
  [Field K] [NumberField K]
  [Field L] [NumberField L]
  [Field K'] [NumberField K']
  [Field L'] [NumberField L']
  (f : K →+* L)

omit [NumberField K] in
/-- Galois action on `Idele`. -/
def ideleAct : Act f.Gal (Idele L) where
  toFun g := (Idele.map g.toRingHom).toMonoidHom
  map_one' := MonoidHom.ext fun x => Idele.map_id x
  map_mul' g h := MonoidHom.ext fun x => Idele.map_comp g.toRingHom h.toRingHom x

omit [NumberField K] in
theorem ideleAct_apply (g : f.Gal) (x : Idele L) :
    ideleAct f g x = Idele.map g.toRingHom x := rfl

theorem ideleAct_map (g : f.Gal) (x : Idele K) :
    ideleAct f g (Idele.map f x) = Idele.map f x := by
  rw [ideleAct_apply, ← Idele.map_comp, show g.toRingHom.comp f = f by ext; simp]

/-- Cyclic symbol with `Idele` coefficients. -/
def ideleSymbol (χ : f.Gal →* Multiplicative QZ) : Idele K →* H2 (ideleAct f) :=
  symHom _ χ (Idele.map f).toMonoidHom (ideleAct_map f)

omit [NumberField K] in
/-- Galois action on `IdeleClass`. -/
def classAct : Act f.Gal (IdeleClass L) where
  toFun g := (IdeleClass.map g.toRingHom).toMonoidHom
  map_one' := MonoidHom.ext fun x => IdeleClass.map_id x
  map_mul' g h := MonoidHom.ext fun x => IdeleClass.map_comp g.toRingHom h.toRingHom x

omit [NumberField K] in
theorem classAct_apply (g : f.Gal) (x : IdeleClass L) :
    classAct f g x = IdeleClass.map g.toRingHom x := rfl

theorem classAct_map (g : f.Gal) (x : IdeleClass K) :
    classAct f g (IdeleClass.map f x) = IdeleClass.map f x := by
  rw [classAct_apply, ← IdeleClass.map_comp, show g.toRingHom.comp f = f by ext; simp]

/-- Cyclic symbol with `IdeleClass` coefficients. -/
def classSymbol (χ : f.Gal →* Multiplicative QZ) : IdeleClass K →* H2 (classAct f) :=
  symHom _ χ (IdeleClass.map f).toMonoidHom (classAct_map f)

omit [NumberField K] in
theorem principal_equivariant :
    Equivariant (unitAct f) (ideleAct f) (.id _) (Idele.principal L) :=
  fun g x => (Idele.map_principal g.toRingHom x).symm

/-- Inserting principal idèles. -/
def brIdele : Br f →* H2 (ideleAct f) :=
  H2.map _ _ _ _ (principal_equivariant f)

omit [NumberField K] in
theorem class_equivariant :
    Equivariant (ideleAct f) (classAct f) (.id _) (IdeleClass.mk L).toMonoidHom :=
  fun g x => (IdeleClass.map_mk g.toRingHom x).symm

/-- Passing to idèle classes. -/
def toClass : H2 (ideleAct f) →* H2 (classAct f) :=
  H2.map _ _ _ _ (class_equivariant f)

variable {f} (hf : f.IsGalois) (f' : K' →+* L')
  (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i)

omit [NumberField K] [NumberField K']

theorem ideleEquivariant :
    Equivariant (ideleAct f) (ideleAct f') (hf.restrict f' i j sq)
      (Idele.map j).toMonoidHom := by
  intro g x
  change Idele.map _ _ = Idele.map _ (Idele.map j x)
  rw [ideleAct_apply, ← Idele.map_comp, ← Idele.map_comp]
  exact congrArg (fun k => Idele.map k x)
    (RingHom.ext (hf.map_restrict f' i j sq g))

/-- Restriction for `Idele` coefficients. -/
def ideleRes : H2 (ideleAct f) →* H2 (ideleAct f') :=
  H2.map _ _ _ _ (ideleEquivariant hf f' i j sq)

theorem classEquivariant :
    Equivariant (classAct f) (classAct f') (hf.restrict f' i j sq)
      (IdeleClass.map j).toMonoidHom := by
  intro g x
  change IdeleClass.map _ _ = IdeleClass.map _ (IdeleClass.map j x)
  rw [classAct_apply, ← IdeleClass.map_comp, ← IdeleClass.map_comp]
  exact congrArg (fun k => IdeleClass.map k x)
    (RingHom.ext (hf.map_restrict f' i j sq g))

/-- Restriction for `IdeleClass` coefficients. -/
def classRes : H2 (classAct f) →* H2 (classAct f') :=
  H2.map _ _ _ _ (classEquivariant hf f' i j sq)

end OAI.NumberTheory.Langlands.CFT
