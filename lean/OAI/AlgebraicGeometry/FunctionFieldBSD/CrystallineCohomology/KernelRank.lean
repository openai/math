module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.KernelAlgebra
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LinearInd
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomCart
/-!
# Kernel of a fibrewise isogeny
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp

variable {k l K R T : Type} [CommRing k] [CommRing l]
    [CommRing R] [CommRing T]
    {A : AGp (Sp k)} {B : AGp (Sp l)}

section
variable [CommRing K]

lemma Cart.overPt_map' {s : k →+* K} {X : AGp (Sp K)}
    (a : Cart (Sp.map s) X A)
    {i : K →+* R} {j : K →+* T} (φ : R →+* T) (h : φ.comp i = j) (x : X.atPt i) :
    a.overPt j (X.mapPt φ h x) =
      A.mapPt φ (UVBase.over s h) (a.overPt i x) := by
  subst j; exact a.overPt_map ..

/-- Lift an affine point after faithfully flat base change. -/
lemma Hom.liftFF_over {X Y : AGp (Sp K)} (f : X ⟶ Y)
    [Flat f.alg.hom] [AlgebraicGeometry.Surjective f.alg.hom]
    {i : K →+* T} (y : Y.atPt i) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra T D) (_ : Module.FaithfullyFlat T D),
      ∃ x, f.pt _ x = Y.mapPt (algebraMap T D) rfl y := by
  obtain ⟨D,_,_,h,x,hx⟩ := FF.liftFF f.alg.hom y.val
  have he : X.alg.π.pt x = Sp.pt ((algebraMap T D).comp i) := by
    rw [← f.alg.pt_over, hx, Scheme.pt.pt_map, y.property, Sp.pt_map]
  let z : X.atPt ((algebraMap T D).comp i) := ⟨x, he⟩
  exact ⟨D, _, _, h, z, pt.ext ((alg_val f z).symm.trans hx)⟩

lemma HomOver.fpSurj_of_isogeny {s : k →+* K} {t : l →+* K}
    {X Y : AGp (Sp K)} (a : Cart (Sp.map s) X A) (b : Cart (Sp.map t) Y B)
    (f : HomOver A s B t) (h : Isogeny (f.toHom a b)) :
    f.FPSurj := by
  have := h.flat
  have := h.surj
  intro T _ i y
  obtain ⟨y,rfl⟩ := (b.overPt i).surjective y
  obtain ⟨D,_,_,h',x,hx⟩ := (f.toHom a b).liftFF_over y
  refine ⟨D,_,_,h',a.overPt _ x,?_⟩
  rw [← overPt_toHom a b, hx, Cart.overPt_map]

end

namespace HomOver

variable [Field K] {s : k →+* K} {t : l →+* K}

open UVBase

def KernelRank (f : HomOver A s B t) (d : ℕ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Module.Finite K R),
    Module.finrank K R = d ∧
    ∃ x, f.pt (algebraMap K R) x = 0 ∧
      ∀ {T : Type} [CommRing T] [Algebra K T] y, f.pt (algebraMap K T) y = 0 →
        ∃! φ : R →ₐ[K] T, A.mapPt _ (over s φ.comp_algebraMap) x = y

lemma kernelRank_of_isogeny
    {X Y : AGp (Sp K)} (a : Cart (Sp.map s) X A) (b : Cart (Sp.map t) Y B)
    (f : HomOver A s B t) (h : Isogeny (f.toHom a b)) :
    f.KernelRank (f.toHom a b).degree := by
  obtain ⟨R,_,_,hf,hd,x,hx,hun⟩ := h.exists_kernel_algebra
  refine ⟨R,_,_,hf,hd,a.overPt _ x,by rw [← overPt_toHom a b,hx,map_zero],?_⟩
  intro T _ _ y hy
  obtain ⟨y,rfl⟩ := (a.overPt _).surjective y
  rw [← overPt_toHom a b, map_eq_zero_iff _ (b.overPt _).injective] at hy
  refine (existsUnique_congr fun φ => ?_).mp (hun y hy)
  rw [← (a.overPt _).injective.eq_iff, a.overPt_map']

end HomOver

open UVBase

lemma HomOver.range_of_ff [CommRing K]
    {s : k →+* K} {t : l →+* K} (g : HomOver A s B t)
    (inj : ∀ {D : Type} [CommRing D] (j : K →+* D), Injective (g.pt j))
    (i : K →+* R) (y : B.atPt (i.comp t))
    (T : Type) [CommRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    (h : B.mapPt (algebraMap R T) (over t (i := i) rfl) y ∈ Set.range (g.pt _)) :
    y ∈ Set.range (g.pt i) := by
  obtain ⟨x,hx⟩ := h
  have key {D : Type} [CommRing D] [Algebra R D] (φ : T →ₐ[R] D) :
      let h : (φ : T →+* D).comp ((algebraMap R T).comp i) = (algebraMap R D).comp i :=
        over i φ.comp_algebraMap
      g.pt ((algebraMap R D).comp i) (A.mapPt _ (over s h) x) =
        B.mapPt _ (over t (φ := algebraMap R D) (i := i) rfl) y := by
    intro h
    rw [g.naturality' _ h,hx,mapPt_mapPt]
    exact DFunLike.congr_fun (B.mapPt_congr φ.comp_algebraMap) _
  have he {D : Type} [CommRing D] [Algebra R D] (φ ψ : T →ₐ[R] D) :
      x.val.map (φ : T →+* D) = x.val.map (ψ : T →+* D) := by
    have e := congrArg AGp.pt.val (inj _ ((key φ).trans (key ψ).symm))
    rwa [val_mapPt,val_mapPt] at e
  obtain ⟨x',hx'⟩ := FF.descend (R := R) x.val (he FF.l FF.r)
  have hxπ : A.alg.π.pt x' = Sp.pt (i.comp s) := by
    apply FF.injective_map (B := T)
    dsimp only
    rw [← Scheme.pt.pt_map, hx', x.property, Sp.pt_map, RingHom.comp_assoc]
  let a : A.atPt (i.comp s) := ⟨x',hxπ⟩
  have ha : A.mapPt (algebraMap R T) (over s (i := i) rfl) a = x := pt.ext hx'
  rw [← ha, g.naturality] at hx
  have ev := congrArg pt.val hx
  rw [val_mapPt,val_mapPt] at ev
  exact ⟨a,pt.ext (FF.injective_map ev)⟩

end OAI.NumberTheory.Transcendence.AGp
