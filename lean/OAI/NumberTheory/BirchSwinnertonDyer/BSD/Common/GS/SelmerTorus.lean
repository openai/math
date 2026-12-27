module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerInvariant

/-!
# Sha for split torus extensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open _root_.CategoryTheory CategoryTheory Function

variable {K L : Type} [Field K] [Field L]


variable {G H J : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType] [J.LocallyFiniteType]

section

variable {i : G ⟶ H} {p : H ⟶ J} (h : SmoothExact i p)

include h in
lemma SmoothExact.galSES : CRep.StrictSES i.onGalPts p.onGalPts :=
  .of_discrete
    (h.injective (algebraMap K (AlgebraicClosure K)))
    (h.exact (algebraMap K (AlgebraicClosure K)))
    (h.surjective_app (algebraMap K (AlgebraicClosure K)))

variable [Algebra K L] (f : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

variable (G) in
/-- Restriction on cohomology. -/
def galResH (n : ℤ) :
    G.galPts.H n ⟶ (G.bc (algebraMap K L)).galPts.H n :=
  G.galPts.restH (GalAbs.restrict f) n ≫ (G.galPtsRes f).H n


lemma galResH_one (c : G.galPts.H 1) :
    (G.bc (algebraMap K L)).galPts.h1Equiv (G.galResH f 1 c) =
      G.galResH1 f (G.galPts.h1Equiv c) := by
  rw [galResH, ConcreteCategory.comp_apply, CRep.h1Equiv_natural, CRep.h1Equiv_rest]
  generalize G.galPts.h1Equiv c = x
  cases x with | mk => rfl

lemma galResH_naturality (u : G ⟶ H) (n : ℤ) :
    u.onGalPts.H n ≫ H.galResH f n =
      G.galResH f n ≫ (u.bc (algebraMap K L)).onGalPts.H n := by
  unfold galResH
  rw [← Category.assoc, ← CRep.restH_naturality, Category.assoc, Category.assoc,
    ← CRep.Hom.H_comp, ← CRep.Hom.H_comp, G.galPtsRes_natural f u]

include h in
lemma SmoothExact.galResH_δ (n : ℤ) :
    J.galResH f n ≫ (h.bc (algebraMap K L)).galSES.δ n =
      h.galSES.δ n ≫ G.galResH f (n+1) := by
  unfold galResH
  rw [Category.assoc,
    (h.galSES.res (GalAbs.restrict f)).δ_naturality (h.bc _).galSES
      _ _ _ (G.galPtsRes_natural f i).symm (H.galPtsRes_natural f p).symm,
    ← Category.assoc, h.galSES.restH_δ, Category.assoc]

end

/-- Functoriality on cohomology, evaluated at a fixed class. -/
def galEval (n : ℤ) (x : G.galPts.H n) :
    (G ⟶ H) →+ H.galPts.H n where
  toFun u := u.onGalPts.H n x
  map_zero' := by rw [onGalPts_zero, CRep.Hom.H_zero]; rfl
  map_add' u v := by rw [onGalPts_add, CRep.Hom.H_add]; rfl


lemma Split.detect (hs : G.Split) (n : ℤ) (x : G.galPts.H n)
    (h : ∀ f : G ⟶ Gm K, f.onGalPts.H n x = 0) : x = 0 := by
  obtain ⟨r, ⟨e⟩⟩ := hs
  let T : Fin r → GS K := fun _ => Gm K
  have hid : 𝟙 G = ∑ i, ((e.hom ≫ piπ T i) ≫ piι T i ≫ e.inv) := by
    calc
      _ = e.hom ≫ (∑ i, (piπ T i ≫ piι T i)) ≫ e.inv := by
        rw [pi_total, Category.id_comp, e.hom_inv_id]
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  have : x = galEval n x (𝟙 G) := by
    show x = (𝟙 G : G ⟶ G).onGalPts.H n x
    rw [onGalPts_id, CRep.Hom.H_id]
    rfl
  rw [this, hid, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  let f : G ⟶ Gm K := e.hom ≫ piπ T i
  let g : Gm K ⟶ G := piι T i ≫ e.inv
  show (f ≫ g).onGalPts.H n x = 0
  rw [onGalPts_comp, CRep.Hom.H_comp, ConcreteCategory.comp_apply, h f, map_zero]

/-- Hilbert 90 for a split torus. -/
lemma Split.hilbert90 (hs : G.Split) (x : G.galPts.H 1) : x = 0 := by
  refine hs.detect 1 x fun f => ?_
  apply (Gm K).galPts.h1Equiv.injective
  have : Subsingleton (Gm K).galPts.H1 :=
    inferInstanceAs (Subsingleton (unitsRep K).H1)
  exact Subsingleton.elim _ _

/-- Local-global principle on H² of a split torus, by BHN. -/
lemma Split.hasse [NumberField K] [Places K] (hs : G.Split) (x : G.galPts.H 2)
    (h : ∀ v : Place K, G.galResH v.prolong 2 x = 0) :
    x = 0 := by
  refine hs.detect 2 x fun f => ?_
  refine Br.bhn.injective_global (Ref.canon K) _ fun v => ?_
  change (Gm K).galResH v.prolong 2 (f.onGalPts.H 2 x) = 0
  rw [← ConcreteCategory.comp_apply, galResH_naturality, ConcreteCategory.comp_apply,
    h, map_zero]

namespace SmoothExact
variable {i : G ⟶ H} {p : H ⟶ J} (h : SmoothExact i p) (hs : G.Split)

include h hs

lemma onGalH_injective : Injective (p.onGalPts.H 1) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := ((h.galSES.exact₂ 1).ex x).mp hx
  rw [hs.hilbert90 y, map_zero]

lemma onGalH1_injective : Injective p.onGalPts.H1 := by
  intro x y hx
  obtain ⟨x,rfl⟩ := H.galPts.h1Equiv.surjective x
  obtain ⟨y,rfl⟩ := H.galPts.h1Equiv.surjective y
  apply congrArg
  apply h.onGalH_injective hs
  apply J.galPts.h1Equiv.injective
  rwa [CRep.h1Equiv_natural, CRep.h1Equiv_natural]

variable [NumberField K] [Places K]

lemma mem_sha_of_image {x : H.galPts.H1} (hx : p.onGalPts.H1 x ∈ J.sha) :
    x ∈ H.sha := by
  refine (H.mem_sha_iff _).mpr fun v => ?_
  apply (h.bc _).onGalH1_injective (hs.bc _)
  rw [map_zero, galLocH1, ← H.galResH1_natural]
  exact (J.mem_sha_iff _).mp hx v

lemma δ_sha (x : J.galPts.H 1) (hx : J.galPts.h1Equiv x ∈ J.sha) :
    h.galSES.δ 1 x = 0 := by
  refine hs.hasse _ fun v => ?_
  have hx' : J.galResH v.prolong 1 x = 0 := by
    apply (J.bc _).galPts.h1Equiv.injective
    rw [galResH_one, map_zero]
    exact (J.mem_sha_iff _).mp hx v
  change G.galResH v.prolong (1+1) (h.galSES.δ 1 x) = 0
  rw [← ConcreteCategory.comp_apply, ← h.galResH_δ, ConcreteCategory.comp_apply, hx', map_zero]

/-- A split-torus extension does not change the Tate–Shafarevich group. -/
theorem onSha_bijective : Bijective p.onSha := by
  constructor
  · exact fun x y e => Subtype.ext (h.onGalH1_injective hs (congrArg Subtype.val e))
  rintro ⟨y,hy⟩
  obtain ⟨y,rfl⟩ := J.galPts.h1Equiv.surjective y
  obtain ⟨x,rfl⟩ := ((h.galSES.exact₃ 1).ex y).mp (h.δ_sha hs y hy)
  rw [CRep.h1Equiv_natural] at hy
  exact ⟨⟨_, h.mem_sha_of_image hs hy⟩, Subtype.ext (CRep.h1Equiv_natural _ _).symm⟩

end SmoothExact
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
