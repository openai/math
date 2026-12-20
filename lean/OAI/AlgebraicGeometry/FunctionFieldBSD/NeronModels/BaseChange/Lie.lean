module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.BC
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ModuleEvaluation.Natural

/-!
# Lie algebra of a Weil restriction
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

open DualNumber AGp

variable {A B : Type} [CommRing A] [CommRing B]

lemma AlgebraicGeometry.Sp.dual_cart (φ : A →+* B) :
    IsPullback (Sp.map (mapCoeff φ)) (Sp.dualProj B) (Sp.dualProj A) (Sp.map φ) := by
  apply isPullback_SpecMap_of_isPushout
  refine .mk' ?_ ?_ ?_

  · exact CommRingCat.hom_ext (mapCoeff_comp_algebraMap φ)
  · intro T a b e f
    refine CommRingCat.hom_ext (ringHom_ext (congrArg CommRingCat.Hom.hom f) ?_)
    have h : mapCoeff φ ε = ε := by ext <;> simp
    rw [← h]
    exact ConcreteCategory.congr_hom e ε
  · intro T a b e
    let g : B[ε] →+* T :=
      (DualNumber.lift ⟨(b.hom.toIntAlgHom, a.hom ε),
        by rw [← map_mul, eps_mul_eps, map_zero], fun _ => Commute.all ..⟩).toRingHom
    have hg (z) : g z = b.hom z.fst + b.hom z.snd * a.hom ε := rfl
    have b' : g.comp (algebraMap B B[ε]) = b.hom := by ext; simp [hg]
    refine ⟨CommRingCat.ofHom g, CommRingCat.hom_ext ?_, CommRingCat.hom_ext b'⟩
    change g.comp (mapCoeff φ) = a.hom
    apply ringHom_ext
    · rw [RingHom.comp_assoc,mapCoeff_comp_algebraMap,← RingHom.comp_assoc,b']
      exact congrArg CommRingCat.Hom.hom e.symm
    · simp [hg]

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

variable {X Y : Scheme.{0}} {f : Y ⟶ X} {H : AGp X} {G : AGp Y}
  (w : WeilRes f H G) {x : X.pt A} {y : Y.pt B} (φ : A →+* B)
  (e : x.map φ = f.pt y)

include e in
lemma thick_sq : (thick x).map (mapCoeff φ) = f.pt (thick y) :=
  (thick_map φ e).trans (thick_pt rfl).symm

lemma pt_red (v : H.pt (thick x)) :
    w.pt φ e (H.redDual x v) =
      G.redDual y (w.pt _ (thick_sq φ e) v) :=
  w.natural_pt _ _ _ _ (red_comp_mapCoeff φ).symm v

def tan : H.Tan x →ₛₗ[φ] G.Tan y where
  toFun v := .mk (w.pt _ (thick_sq φ e) v.pt) (by rw [← w.pt_red φ e, v.red_pt,map_zero])
  map_add' _ _ := Tan.ext (map_add _ _ _)
  map_smul' _ v := Tan.ext (w.natural_pt _ _ _ _ (by ext <;> simp) v.pt)

lemma tan_pt (v) : (w.tan φ e v).pt = w.pt _ (thick_sq φ e) v.pt := rfl


lemma tan_bijective (sq : IsPullback (Sp.map φ) y.hom x.hom f) :
    Bijective (w.tan φ (Scheme.pt.ext sq.w)) := by
  have pb : IsPullback (Sp.map (mapCoeff φ)) (thick y).hom (thick x).hom f :=
    (Sp.dual_cart φ).paste_vert sq
  refine ⟨fun v v' h => Tan.ext ((w.bijective_pt pb).1 (congrArg Tan.pt h)), fun z => ?_⟩
  obtain ⟨v,hv⟩ := (w.bijective_pt pb).2 z.pt
  exact ⟨.mk v ((w.bijective_pt sq).1 (by rw [pt_red,hv,z.red_pt,map_zero])), Tan.ext hv⟩

lemma tan_natural {A' B' : Type} [CommRing A'] [CommRing B']
    {x' : X.pt A'} {y' : Y.pt B'}
    {φ' : A' →+* B'} {a : A →+* A'} {b : B →+* B'}
    (e' : x'.map φ' = f.pt y')
    (hx : x.map a = x') (hy : y.map b = y')
    (g : φ'.comp a = b.comp φ) (v : H.Tan x) :
    w.tan φ' e' (H.tanMap a hx v) = G.tanMap b hy (w.tan φ e v) := by
  apply Tan.ext
  rw [tan_pt, pt_tanMap, pt_tanMap, tan_pt]
  apply w.natural_pt
  ext <;> simp
  exact DFunLike.congr_fun g _


variable [Smooth H.alg.π] [Smooth G.alg.π]

def lieNat : ModSh.PtNat f H.lieBundle G.lieBundle where
  map φ e :=
    (G.tanEquiv _).toLinearMap.comp ((w.tan φ e).comp (H.tanEquiv _).symm.toLinearMap)
  natural e e' hx hy g s := by
    obtain ⟨v,rfl⟩ := (H.tanEquiv _).surjective s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← tanEquiv_tanMap, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      tan_natural w _ e e' hx hy g, tanEquiv_tanMap]

def lieMap : ModSh.Map f.map𝒪 H.lieBundle G.lieBundle :=
  w.lieNat.assemble H.vb_lieBundle.fp.qc G.vb_lieBundle.fp.qc

lemma lie_isPush [IsAffineHom f] : w.lieMap.IsPush :=
  w.lieNat.isPush _ _ (fun sq =>
    (G.tanEquiv _).bijective.comp ((w.tan_bijective _ sq).comp (H.tanEquiv _).symm.bijective))

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
