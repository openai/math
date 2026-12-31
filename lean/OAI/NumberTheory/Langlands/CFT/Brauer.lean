module

public import OAI.NumberTheory.Langlands.CFT.Symbol
public import OAI.NumberTheory.Langlands.RingHom.IsGalois.GalRestrict

/-!
# Relative Brauer groups

We use the cohomological Brauer group; here explicit relative classes in
`H²(Gal(L/K), Lˣ)`, for explicit embeddings `K →+* L`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Langlands

open Function

variable {K L K' L' : Type} [Field K] [Field L] [Field K'] [Field L']
  (f : K →+* L)

/-- The multiplicative module. -/
def unitAct : Act f.Gal Lˣ where
  toFun g := Units.map g.toRingHom.toMonoidHom
  map_one' := MonoidHom.ext fun _ => Units.ext rfl
  map_mul' _ _ := MonoidHom.ext fun _ => Units.ext rfl

@[simp] theorem coe_unitAct (g : f.Gal) (x : Lˣ) : (unitAct f g x : L) = g x := rfl

theorem unitAct_map (g : f.Gal) (x : Kˣ) :
    unitAct f g (Units.map f.toMonoidHom x) = Units.map f.toMonoidHom x :=
  Units.ext (g.fix _)

/-- Relative cohomological Brauer group. -/
abbrev Br := H2 (unitAct f)

/-- Cyclic algebra symbol. -/
def brSymbol (χ : f.Gal →* Multiplicative QZ) : Kˣ →* Br f :=
  symHom (unitAct f) χ _ (unitAct_map f)

theorem brSymbol_apply (χ : f.Gal →* Multiplicative QZ) (x : Kˣ) :
    brSymbol f χ x = symbol (unitAct f) χ (Units.map f.toMonoidHom x) (fun g => unitAct_map f g x) :=
  rfl

variable {f} (hf : f.IsGalois) (f' : K' →+* L')
  (i : K →+* K') (j : L →+* L') (sq : j.comp f = f'.comp i)

theorem brEquivariant :
    Equivariant (unitAct f) (unitAct f') (hf.restrict f' i j sq) (Units.map j.toMonoidHom) :=
  fun g _ => Units.ext (hf.map_restrict f' i j sq g _)

/-- Restriction (including inflation) for a square of embeddings. -/
def brRes : Br f →* Br f' :=
  H2.map (unitAct f) (unitAct f') (hf.restrict f' i j sq)
    (Units.map j.toMonoidHom) (brEquivariant hf f' i j sq)

theorem brRes_mk (z : Z2 (unitAct f)) :
    brRes hf f' i j sq (H2.mk _ z) =
      H2.mk _ (zmap _ _ _ _ (brEquivariant hf f' i j sq) z) :=
  H2.map_mk ..

theorem brRes_symbol (χ : f.Gal →* Multiplicative QZ) (x : Kˣ) :
    brRes hf f' i j sq (brSymbol f χ x) =
      brSymbol f' (χ.comp (hf.restrict f' i j sq)) (Units.map i.toMonoidHom x) := by
  rw [brRes, brSymbol_apply, map_symbol, brSymbol_apply]
  congr 1
  exact Units.ext (DFunLike.congr_fun sq _)

end OAI.NumberTheory.Langlands.CFT
