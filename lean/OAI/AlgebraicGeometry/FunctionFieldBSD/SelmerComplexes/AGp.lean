module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Condition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Pocket
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp

/-!
# Pockets of algebraic groups on the Laurent line

Arithmetic (`A.pocket`) and geometric (`A.pocketG`) coefficients,
base change and Frobenius. Use global structure map literally
the identity for the arithmetic one.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

variable (p : ℕ) [Fact p.Prime]

abbrev Coeff := Pocket.{1,0} (EtSite (Sp (G p))) (fun _ => EtSite (Sp (L p)))

abbrev CoeffG := Pocket.{1,0} (EtSite (Sp (Gg p))) (fun _ => EtSite (Sp (Lg p)))

scoped instance : IsNoetherianRing (G p) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X (R := ZMod p))) _
    inferInstance

lemma cL_comp_ι (v : Bool) :
    (cL p).comp (ι v) = (ιg v).comp (cG p) :=
  RingHom.ext fun x => Subtype.ext (Lmap_ι (ck p) v x)

lemma tipg_hom (v : Bool) :
    Sp.map (ιg v) ≫ Sp.map (cG p) = (tipg p v).hom := by
  rw [← Sp.map_comp, ← cL_comp_ι]; rfl

lemma φL_comp_ιg (v : Bool) :
    (φL p).toRingHom.comp (ιg v) = (ιg v).comp (φG p).toRingHom :=
  RingHom.ext fun x => Subtype.ext (Lequiv_ι (φk p) v x)

lemma φG_comp_cG :
    (φG p).toRingHom.comp (cG p) = cG p := by
  apply RingHom.ext
  intro x
  apply (aG p).injective
  change aG p ((aG p).symm (Gmap (ck p) x)) = Gequiv (ak p) (Gmap (ck p) x)
  rw [RingEquiv.apply_symm_apply]
  ext
  rw [coeff_Gequiv, coeff_Gmap, ak_ck]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

namespace OAI.NumberTheory.Transcendence.AGp
open scoped OAI.AlgebraicGeometry.FunctionFieldBSD.Sel

lemma etPull_congr {S X Y : Scheme} {s : X ⟶ S} {s' : Y ⟶ S}
    [IsLocallyNoetherian S] (A : AGp S)
    {f g : Y ⟶ X} (hf : f ≫ s = s') (hg : g ≫ s = s') (h : f = g) :
    A.etPull f hf = A.etPull g hg := by cases h; rfl

variable {p : ℕ} [Fact p.Prime]
variable (A : AGp (Sp (G p)))

abbrev pocket : Coeff p where
  U := A.et (𝟙 _)
  L v := A.et (tip p v).hom
  res _ := A.etPull _ (Category.comp_id _)

abbrev pocketG : CoeffG p where
  U := A.et (Sp.map (cG p))
  L v := A.et (tipg p v).hom
  res v := A.etPull _ (tipg_hom p v)

def pocketBase : A.pocket.Arrow A.pocketG where
  U := A.etPull (Sp.map (cG p)) (Category.comp_id _)
  L v := A.etPull (Sp.map (cL p)) (congrArg Scheme.pt.hom (tip_map_cL p v))
  res v := by
    dsimp only [pocket, pocketG]
    rw [etPull_comp, etPull_comp]
    exact etPull_congr _ _ _ (by
      change _ = _ ≫ Sp.map (ι v)
      rw [← Sp.map_comp, ← Sp.map_comp, cL_comp_ι])

def pocketFrob : A.pocketG.Arrow A.pocketG where
  U := A.etPull (Sp.map (φG p).toRingHom) (by rw [← Sp.map_comp, φG_comp_cG])
  L v := A.etPull (Sp.map (φL p).toRingHom)
    (congrArg Scheme.pt.hom (tipg_map_φL p v))
  res v := by
    dsimp only [pocketG]
    rw [etPull_comp, etPull_comp]
    exact etPull_congr _ _ _ (by rw [← Sp.map_comp, ← Sp.map_comp, φL_comp_ιg])

variable {A} {B : AGp (Sp (G p))}

def Hom.pocket (f : A ⟶ B) : A.pocket.Hom B.pocket where
  U := f.et _
  L _ := f.et _
  res _ := (et_etPull _ _ _ (Category.comp_id _)).symm

def Hom.pocketG (f : A ⟶ B) : A.pocketG.Hom B.pocketG where
  U := f.et _
  L _ := f.et _
  res _ := (et_etPull _ _ _ (tipg_hom _ _)).symm

end OAI.NumberTheory.Transcendence.AGp
