module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Fpqc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# The rigidity lemma
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch

open AlgebraicGeometry CategoryTheory

variable {K L : Type} [Field K] [Field L]
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch K}

open IsLocalRing

private theorem eq_support {f : K →+* L} {y : Y.pt f} {o : Y.pt (.id K)}
    (h : Y.support y = Y.support o) : y = Y.map f rfl o := by
  obtain ⟨c,hc⟩ := Y.exists_affChart (Y.support o)
  obtain ⟨i,hi,rfl⟩ := c.exists_lift ((c.contains_iff o).mpr hc)
  obtain ⟨j,hj,rfl⟩ := c.exists_lift ((c.contains_iff y).mpr (h.symm ▸ hc))
  rw [support,support,probe_map,probe_map,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at h
  have e : PrimeSpectrum.comap j (closedPoint L) = PrimeSpectrum.comap i (closedPoint K) :=
    (Y.probe c.pt).isOpenEmbedding.injective h
  have eq : j = f.comp i := by
    ext x
    have h' : j (x - c.a (i x)) ∈ maximalIdeal L := by
      change _ ∈ (PrimeSpectrum.comap j (closedPoint L)).asIdeal
      rw [e]
      change i (x - c.a (i x)) ∈ maximalIdeal K
      rw [map_sub,← RingHom.comp_apply,hi]
      simp
    rw [map_sub,← RingHom.comp_apply,hj] at h'
    simpa [sub_eq_zero] using h'
  rw [map_map]
  subst j; rfl

private def slice (u : X.prod Y ⟶ Z) (f : K →+* L) (y : Y.pt f) :
    X.bc f ⟶ Z.bc f where
  app i x := u.app _ (x, Y.map i rfl y)
  naturality i e x := by
    cases e
    rw [← Y.map_map _ rfl _ rfl]
    exact u.naturality i rfl (x,Y.map _ rfl y)

private theorem constant (u : X.prod Y ⟶ Z) (f : K →+* L) (y : Y.pt f)
    [AlgebraicGeometry.IsIntegral (X.bc f).scheme.left]
    [UniversallyClosed (X.bc f).scheme.hom]
    (A : Z.scheme.left.Opens) (ha : IsAffineOpen A)
    (h : ∀ p, (prodSnd X Y).scheme.left p = Y.support y → u.scheme.left p ∈ A)
    (x o : X.pt f) :
    u.app f (x,y) = u.app f (o,y) := by
  let V := X.bc f
  let v := slice u f y
  let g := v.scheme.left ≫ Z.bcProj f
  have hg : Set.range g ⊆ Set.range A.ι := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨F,_,i,t,rfl⟩ := exists_support_field p
    rw [Scheme.Hom.comp_apply, ← support_app, support_bc]
    change Z.support (u.app (i.comp f) (t,_)) ∈ _
    rw [support_app]
    have := h _ ((by rw [← support_app]; exact support_map _ _ _) :
      (prodSnd X Y).scheme.left ((X.prod Y).support (f := i.comp f) (t, Y.map i rfl y)) = Y.support y)
    exact ⟨⟨_,this⟩,rfl⟩
  have : IsAffine (A : Scheme) := ha
  let w := IsOpenImmersion.lift _ _ hg
  let p (x : X.pt f) := V.probe (f := .id L) x
  have po (x) : p x ≫ V.scheme.hom = 𝟙 _ := by rw [probe_over]; simp
  have e : w = V.scheme.hom ≫ p o ≫ w := by
    apply Common.affine_ext_point V.scheme.hom (p o)
    rw [← Category.assoc,po,Category.id_comp]
  have probe (t) : Z.probe (u.app f (t,y)) = p t ≫ w ≫ A.ι := by
    rw [IsOpenImmersion.lift_fac,← Category.assoc,← probe_app,probe_bc]
    change _ = Z.probe (u.app f (t,Y.map _ _ y))
    rw [map_id]
  apply Z.probe_injective
  rw [probe,probe,e]
  simp only [Category.assoc]
  rw [← Category.assoc,po,← Category.assoc (p o) V.scheme.hom,po]

private theorem rigid
    [UniversallyClosed X.scheme.hom] [AlgebraicGeometry.IsIntegral (X.prod Y).scheme.left]
    (bc : ∀ {F : Type} [Field F] (f : K →+* F),
      AlgebraicGeometry.IsIntegral (X.bc f).scheme.left ∧
      UniversallyClosed (X.bc f).scheme.hom)
    [IsSeparated Z.scheme.hom] (u : X.prod Y ⟶ Z)
    (x : X.pt (.id K)) (y : Y.pt (.id K)) (z : Z.pt (.id K))
    (h : ∀ {F : Type} [Field F] (f : K →+* F) (t : X.pt f),
      u.app f (t,Y.map f rfl y) = Z.map f rfl z)
    (g : ∀ {F : Type} [Field F] (f : K →+* F) (t : Y.pt f),
      u.app f (X.map f rfl x,t) = Z.map f rfl z)
    (f : K →+* R) (t : (X.prod Y).pt f) : u.app f t = Z.map f rfl z := by
  let P := X.prod Y
  let v : P ⟶ Z :=
    ⟨fun i _ => Z.map i rfl z, fun i e _ => by cases e; rw [map_map]⟩
  suffices u = v by rw [this]
  apply hom_ext_eta
  obtain ⟨A,ha,hz,-⟩ := exists_isAffineOpen_mem_and_subset
    (show Z.support z ∈ (⊤ : Z.scheme.left.Opens) from True.intro)
  let π := (prodSnd X Y).scheme.left
  have : UniversallyClosed π := prodSnd_prop _ inferInstance
  let bad := u.scheme.left ⁻¹' (A : Set _)ᶜ
  have hb : IsClosed (π '' bad) :=
    π.isClosedMap _ (A.isOpen.isClosed_compl.preimage u.scheme.left.continuous)
  have hy : Y.support y ∉ π '' bad := by
    rintro ⟨p,hp,e⟩
    obtain ⟨F,_,i,⟨a,b⟩,rfl⟩ := exists_support_field p
    have : b = Y.map i rfl y := eq_support ((support_app (prodSnd _ _) (a,b)).trans e)
    subst b
    apply hp
    rw [← support_app,h,support_map]; exact hz
  let i := algebraMap K P.ff
  obtain ⟨a,b⟩ := bc i
  have sp : Y.support P.eta.2 ⤳ Y.support y := by
    rw [show P.eta.2 = (prodSnd X Y).app i P.eta from rfl,
      support_app,support_eta,
      show Y.support y = π (P.support (x,y)) from support_app (prodSnd X Y) (x,y)]
    exact (genericPoint_specializes _).map π.continuous
  refine Eq.trans (constant u i P.eta.2 A ha ?_ P.eta.1 (X.map i rfl x)) (g ..)
  intro p e
  by_contra hp
  exact hy (sp.mem_closed hb ⟨p,hp,e⟩)

end Sch

namespace GS

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {G H : GS K} {R : Type} [CommRing R]

private theorem integ (G : GS K) [G.IsAV] :
    AlgebraicGeometry.IsIntegral G.space.scheme.left :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian G.scheme.hom

private theorem complete (G : GS K) [G.IsAV] : UniversallyClosed G.space.scheme.hom :=
  inferInstanceAs (UniversallyClosed G.scheme.hom)

variable [G.IsAV] [H.Separated]

@[expose] public section

/-- A pointed morphism from an abelian variety is additive. -/
theorem spaceApp_add (u : G.space ⟶ H.space)
    (z : spaceApp u (.id K) 0 = 0)
    (f : K →+* R) (x y : G.pt f) :
    spaceApp u f (x+y) = spaceApp u f x + spaceApp u f y := by
  have nat {A B : Type} [CommRing A] [CommRing B] {f : K →+* A} {g : K →+* B}
      (i : A →+* B) (e : i.comp f = g) (x : G.pt f) :
      spaceApp u g (G.map i e x) = H.map i e (spaceApp u f x) := u.naturality i e x
  have zero {A : Type} [CommRing A] (f : K →+* A) :
      spaceApp u f 0 = 0 := by simpa [z] using nat (f := .id K) (g := f) f rfl 0
  let v : G.space.prod G.space ⟶ H.space :=
    { app := fun f p =>
        spaceApp u f ((fun x y : G.pt f => x+y) p.1 p.2) - (spaceApp u f p.1 + spaceApp u f p.2)
      naturality := by
        intro A B _ _ f g i e p
        change spaceApp u g (G.map i e p.1 + G.map i e p.2) -
          (spaceApp u g (G.map i e p.1) + spaceApp u g (G.map i e p.2)) =
            H.map i e (_ - (_ + _))
        rw [map_sub, map_add, ← map_add, nat,nat,nat] }
  have := complete G
  have : AlgebraicGeometry.IsIntegral (G.space.prod G.space).scheme.left := integ (G.prod G)
  have : IsSeparated H.space.scheme.hom := inferInstanceAs (IsSeparated H.scheme.hom)
  apply sub_eq_zero.mp
  refine (Sch.rigid (fun f => ⟨integ (G.bc f), complete (G.bc f)⟩) v
    (0 : G.pts K) (0 : G.pts K) (0 : H.pts K) ?_ ?_ f (x,y)).trans (map_zero (H.map _ _))
  · intro F _ i t
    let t' : G.pt i := t
    change spaceApp u i (t' + G.map i _ 0) -
      (spaceApp u i t' + spaceApp u i (G.map i _ 0)) = H.map i _ 0
    simp [zero]
  · intro F _ i t
    let t' : G.pt i := t
    change spaceApp u i (G.map i _ 0 + t') -
      (spaceApp u i (G.map i _ 0) + spaceApp u i t') = H.map i _ 0
    simp [zero]

def homOfZero (u : G.space ⟶ H.space) (z : spaceApp u (.id K) 0 = 0) : G ⟶ H :=
  homOfAdd u (spaceApp_add u z)

end
end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
