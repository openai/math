module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomOver
/-!
# The coordinate algebra of an isogeny kernel, realizing the degree

Using finrank from Scheme.Hom, as also in
OAI.NumberTheory.Transcendence.Modularity.EC.MapFiber (related lemmas for
a specified coordinate algebra with heavier dependencies).
Here we just need the existence.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.AGp

variable {k R : Type} [Field k] [CommRing R] {A B X : AGp (Sp k)}

lemma IsKernel.degree_eq_finrank {f : A ⟶ B} {i : X ⟶ A}
    (h : IsKernel i f) (hf : Isogeny f) (s : Sp k) :
    f.degree = X.alg.π.finrank s := by
  have := hf.finite
  have := hf.flat
  rw [Hom.degree, Scheme.Hom.finrank_of_isPullback _ _ _ _ h.pb,
      ← zeroHom_val (Sp.pt (.id k))]
  obtain rfl : s = (Sp.pt (.id k)).support := Subsingleton.elim ..
  rfl

lemma exists_point_iso (X : AGp (Sp k)) [IsAffine X.alg.X] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (x : X.atPt (algebraMap k R)),
      IsIso x.val.hom := by
  let R := Γ(X.alg.X, ⊤)
  let g : X.alg.X.pt R := ⟨X.alg.X.isoSpec.inv⟩
  let i := X.alg.π.pt g
  let := i.toRingHom.toAlgebra
  let x : X.atPt (algebraMap k R) := ⟨g,(Sp.pt_toRingHom i).symm⟩
  exact ⟨R,_,_,x,inferInstanceAs (IsIso X.alg.X.isoSpec.inv)⟩

variable [Algebra k R]

lemma of_point_iso [IsFinite X.alg.π] [Flat X.alg.π]
    (x : X.atPt (algebraMap k R)) [IsIso x.val.hom] (s : Sp k) :
    Module.Finite k R ∧ X.alg.π.finrank s = Module.finrank k R := by
  have e : x.val.hom ≫ X.alg.π = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
    congrArg Scheme.pt.hom x.property
  have : Module.Finite k R := by
    rw [← RingHom.finite_algebraMap]
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap k R))).mp
    rw [← e]
    infer_instance
  refine ⟨this,?_⟩
  rw [← Scheme.Hom.finrank_comp_left_of_isIso x.val.hom, e,
    Scheme.Hom.finrank_SpecMap_algebraMap k R s, Module.rankAtStalk_eq_finrank_of_free]
  rfl

lemma unique_map_of_point_iso (x : X.atPt (algebraMap k R)) [IsIso x.val.hom]
    {T : Type} [CommRing T] [Algebra k T] (y : X.atPt (algebraMap k T)) :
    ∃! φ : R →ₐ[k] T, X.mapPt _ φ.comp_algebraMap x = y := by
  obtain ⟨f,hf⟩ := Sp.ptEquiv.symm.surjective ((inv x.val.hom).pt y.val)
  have e : x.val.map f = y.val := by
    change x.val.hom.pt (Sp.ptEquiv.symm f) = _
    rw [hf]
    apply Scheme.pt.ext
    change (_ ≫ inv x.val.hom) ≫ x.val.hom = _
    simp
  have hf : f.comp (algebraMap k R) = algebraMap k T := by
    apply Sp.ptEquiv.symm.injective
    change Sp.pt _ = Sp.pt _
    rw [← Sp.pt_map, ← x.property, ← y.property, ← e]
    rfl
  let g : R →ₐ[k] T := ⟨f,DFunLike.congr_fun hf⟩
  have hg : X.mapPt _ g.comp_algebraMap x = y := pt.ext e
  refine ⟨g, hg, fun φ h => ?_⟩
  have : (φ : R →+* T) = g := Sp.ptEquiv.symm.injective
    (x.val.hom.pt_injective (congrArg pt.val (Eq.trans h hg.symm)))
  have e := DFunLike.congr_fun this
  exact AlgHom.ext e

lemma Isogeny.exists_kernel_algebra {f : A ⟶ B} (hf : Isogeny f) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R), Module.Finite k R ∧
      Module.finrank k R = f.degree ∧
      ∃ x : A.atPt (algebraMap k R), f.pt _ x = 0 ∧
        ∀ {T : Type} [CommRing T] [Algebra k T] (y : A.atPt (algebraMap k T)),
          f.pt _ y = 0 → ∃! φ : R →ₐ[k] T, A.mapPt _ φ.comp_algebraMap x = y := by
  have := hf.finite_kernel
  have := hf.flat_kernel
  have := isAffine_of_isAffineHom (kernel f).alg.π
  have h := isKernel_ι f
  obtain ⟨R,_,_,x,_⟩ := exists_point_iso (kernel f)
  obtain ⟨hfin,he⟩ := of_point_iso x (IsLocalRing.closedPoint k)
  have hd := h.degree_eq_finrank hf (IsLocalRing.closedPoint k)
  refine ⟨R,_,_,hfin,(hd.trans he).symm,(kernel.ι f).pt _ x,(h.exact _ _).mpr ⟨x,rfl⟩,?_⟩
  intro T _ _ y hy
  obtain ⟨z,rfl⟩ := (h.exact _ _).mp hy
  simp only [← Hom.pt_mapPt, (h.inj _).eq_iff]
  exact unique_map_of_point_iso x z

end OAI.NumberTheory.Transcendence.AGp
