module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct

/-!
# Isogenies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace GS

variable {G H J : GS R}

/-- Invertible up to an integer. On AVs this is the usual notion of isogeny. -/
def NatHom.IsIsogeny (u : G ⟶ H) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (v : H ⟶ G), u ≫ v = n • 𝟙 G ∧ v ≫ u = n • 𝟙 H

abbrev IsIsogeny (u : G ⟶ H) := u.IsIsogeny

/-- There exists an isogeny (an equivalence relation). -/
def Isogenous (G H : GS R) : Prop := ∃ (u : G ⟶ H), u.IsIsogeny

namespace NatHom.IsIsogeny

lemma of_isIso (u : G ⟶ H) [IsIso u] : u.IsIsogeny :=
  ⟨1, by decide, inv u, by simp, by simp⟩

lemma comp {u : G ⟶ H} {v : H ⟶ J} (hu : u.IsIsogeny) (hv : v.IsIsogeny) :
    (u ≫ v).IsIsogeny := by
  obtain ⟨m,hm,u',h₁,h₂⟩ := hu
  obtain ⟨n,hn,v',h₃,h₄⟩ := hv
  refine ⟨m*n, Nat.mul_pos hm hn, v' ≫ u', ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc v, h₃,
      Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, h₁,
      Nat.mul_comm, mul_smul]
  · rw [Category.assoc, ← Category.assoc u', h₂,
      Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, h₄, mul_smul]

lemma bc {u : G ⟶ H} (hu : u.IsIsogeny) (a : R →+* S) :
    (u.bc a).IsIsogeny := by
  obtain ⟨n,hn,v,h,h'⟩ := hu
  exact ⟨n,hn,v.bc a, congrArg (fun w => w.bc a) h, congrArg (fun w => w.bc a) h'⟩

lemma isogenous {u : G ⟶ H} (hu : u.IsIsogeny) : G.Isogenous H := ⟨u,hu⟩

lemma nsmul_id (G : GS R) (n : ℕ) (hn : 0 < n) : GS.IsIsogeny (n • 𝟙 G) :=
  ⟨n,hn,𝟙 G,Category.comp_id _,Category.id_comp _⟩

lemma nsmul {u : G ⟶ H} (hu : u.IsIsogeny) (n : ℕ) (hn : 0 < n) :
    (n • u).IsIsogeny := by
  rw [← Category.id_comp u, ← Preadditive.nsmul_comp]
  exact (nsmul_id G n hn).comp hu

private lemma upsize {u : G ⟶ H} {v : H ⟶ G} {m n : ℕ}
    (h : u ≫ v = m • 𝟙 G) (h' : v ≫ u = m • 𝟙 H) (hd : m ∣ n) :
    ∃ w : H ⟶ G, u ≫ w = n • 𝟙 G ∧ w ≫ u = n • 𝟙 H := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_comm, mul_smul, mul_smul]
  exact ⟨k • v, by rw [Preadditive.comp_nsmul, h], by rw [Preadditive.nsmul_comp, h']⟩

lemma simultaneous {ι : Type*} [Finite ι] {G H : ι → GS R}
    {u : ∀ i, G i ⟶ H i} (h : ∀ i, (u i).IsIsogeny) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ v : H i ⟶ G i, u i ≫ v = n • 𝟙 _ ∧ v ≫ u i = n • 𝟙 _ := by
  choose m hm h using h
  let := Fintype.ofFinite ι
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm i), ?_⟩
  intro i
  obtain ⟨v,h₁,h₂⟩ := h i
  exact upsize h₁ h₂ (Finset.dvd_prod_of_mem m (Finset.mem_univ _))

lemma pi {ι : Type} [Finite ι] {G H : ι → GS R}
    {u : ∀ i, G i ⟶ H i} (h : ∀ i, (u i).IsIsogeny) :
    (piMap u).IsIsogeny := by
  obtain ⟨n,hn,h⟩ := simultaneous h
  choose v h₁ h₂ using h
  refine ⟨n,hn,piMap v,hom_ext ?_,hom_ext ?_⟩
  · intro S _ f x; funext i; exact congr($(h₁ i).app f (x i))
  · intro S _ f x; funext i; exact congr($(h₂ i).app f (x i))

lemma prod {G' H' : GS R} {u : G ⟶ H} {v : G' ⟶ H'}
    (hu : u.IsIsogeny) (hv : v.IsIsogeny) : (prodMap u v).IsIsogeny := by
  obtain ⟨m,hm,u',h₁,h₂⟩ := hu
  obtain ⟨n,hn,v',h₃,h₄⟩ := hv
  obtain ⟨u',h₁,h₂⟩ := upsize h₁ h₂ (dvd_mul_right m n)
  obtain ⟨v',h₃,h₄⟩ := upsize h₃ h₄ (dvd_mul_left n m)
  refine ⟨m*n,Nat.mul_pos hm hn,prodMap u' v',hom_ext ?_,hom_ext ?_⟩
  · intro S _ f x
    exact Prod.ext congr($(h₁).app f x.1) congr($(h₃).app f x.2)
  · intro S _ f x
    exact Prod.ext congr($(h₂).app f x.1) congr($(h₄).app f x.2)

end NatHom.IsIsogeny

namespace Isogenous

lemma of_iso (e : G ≅ H) : G.Isogenous H := ⟨_, .of_isIso e.hom⟩

@[refl] lemma refl (G : GS R) : G.Isogenous G := of_iso (.refl _)

@[symm] lemma symm (h : G.Isogenous H) : H.Isogenous G := by
  obtain ⟨u,n,hn,v,h₁,h₂⟩ := h
  exact ⟨v,n,hn,u,h₂,h₁⟩

lemma trans (h : G.Isogenous H) (h' : H.Isogenous J) : G.Isogenous J := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,h'⟩ := h'
  exact ⟨_, h.comp h'⟩

lemma bc (h : G.Isogenous H) (a : R →+* S) : (G.bc a).Isogenous (H.bc a) := by
  obtain ⟨u,h⟩ := h
  exact ⟨_, h.bc a⟩

lemma prod {G' H' : GS R} (h : G.Isogenous H) (h' : G'.Isogenous H') :
    (G.prod G').Isogenous (H.prod H') := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,h'⟩ := h'
  exact ⟨_, h.prod h'⟩

lemma pi {ι : Type} [Finite ι] {G H : ι → GS R}
    (h : ∀ i, (G i).Isogenous (H i)) : (GS.pi G).Isogenous (GS.pi H) := by
  choose u h using h
  exact ⟨_, .pi h⟩

end Isogenous

variable {K L : Type} [Field K] [Field L]

/-- Isogenous after base change to an algebraic closure. -/
def GeomIsogenous (G H : GS K) : Prop :=
  (G.bc (algebraMap K (AlgebraicClosure K))).Isogenous
    (H.bc (algebraMap K (AlgebraicClosure K)))

section

variable {G₁ G₂ G₃ : GS K}

lemma Isogenous.geom (h : G₁.Isogenous G₂) : G₁.GeomIsogenous G₂ := h.bc _

namespace GeomIsogenous

@[refl] lemma refl (G : GS K) : G.GeomIsogenous G := Isogenous.refl _

@[symm] lemma symm (h : G₁.GeomIsogenous G₂) : G₂.GeomIsogenous G₁ := Isogenous.symm h

lemma trans (h : G₁.GeomIsogenous G₂) (h' : G₂.GeomIsogenous G₃) : G₁.GeomIsogenous G₃ :=
  Isogenous.trans h h'

lemma isogenous [IsAlgClosed L] (h : G₁.GeomIsogenous G₂) (a : K →+* L) :
    (G₁.bc a).Isogenous (G₂.bc a) := by
  let := a.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  have he : e.toRingHom.comp (algebraMap K _) = a := e.comp_algebraMap
  have h' := Isogenous.bc h e.toRingHom
  exact (congrArg (fun b => (G₁.bc b).Isogenous (G₂.bc b)) he).mp h'

lemma bc (h : G₁.GeomIsogenous G₂) (a : K →+* L) :
    (G₁.bc a).GeomIsogenous (G₂.bc a) :=
  h.isogenous ((algebraMap L (AlgebraicClosure L)).comp a)

lemma prod {G₄ : GS K} (h : G₁.GeomIsogenous G₂) (h' : G₃.GeomIsogenous G₄) :
    (G₁.prod G₃).GeomIsogenous (G₂.prod G₄) :=
  Isogenous.prod h h'

lemma pi {ι : Type} [Finite ι] {G H : ι → GS K}
    (h : ∀ i, (G i).GeomIsogenous (H i)) : (GS.pi G).GeomIsogenous (GS.pi H) :=
  Isogenous.pi h

end GeomIsogenous

end

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
