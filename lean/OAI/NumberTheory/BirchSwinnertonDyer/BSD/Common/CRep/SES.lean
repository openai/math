module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.AmbientMap
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice

/-!
# Exactness of the cochain functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Function Topology

variable {R : Type} [CommRing R]

private lemma isSES {A B C : CochainComplex (ModuleCat R) ℤ}
    {u : A ⟶ B} {v : B ⟶ C}
    (ha : ∀ {i}, i < 0 → Limits.IsZero (A.X i))
    (hb : ∀ {i}, i < 0 → Limits.IsZero (B.X i))
    (hc : ∀ {i}, i < 0 → Limits.IsZero (C.X i))
    (h : ∀ n : ℕ, IsSES (u.f n) (v.f n)) : IsSES u v := by
  apply IsSES.of_f
  intro i
  rcases lt_or_ge i 0 with hi|hi
  · have := ModuleCat.isZero_iff_subsingleton.mp (ha hi)
    have := ModuleCat.isZero_iff_subsingleton.mp (hb hi)
    have := ModuleCat.isZero_iff_subsingleton.mp (hc hi)
    exact .of_module (fun _ _ _ => Subsingleton.elim ..)
      (fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ => Subsingleton.elim ..⟩)
      (fun _ => ⟨0, Subsingleton.elim ..⟩)
  · lift i to ℕ using hi
    exact h i

variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
    {X Y Z : CRep R H}
    {f : X ⟶ Y} {g : Y ⟶ Z}

namespace StrictSES

lemma exists_continuous_lift (e : StrictSES f g)
    {A : Type*} [TopologicalSpace A] (p : C(A,Y)) (h : ∀ a, g (p a) = 0) :
    ∃ q : C(A,X), ∀ a, f (q a) = p a := by
  choose q hq using fun a => (e.exact _).mp (h a)
  exact ⟨⟨q, e.inducing.continuous_iff.mpr
    (p.continuous.congr (fun a => (hq a).symm))⟩, hq⟩

lemma cochains [IsTopologicalGroup H] (e : StrictSES f g) :
    IsSES f.cochains g.cochains := by
  apply isSES cochains_isZero_neg cochains_isZero_neg cochains_isZero_neg
  intro n
  apply IsSES.of_module
  · intro x y h
    ext a
    exact e.injective (congrArg (fun p : Y.Cochain n => p a) h)
  · intro p
    constructor
    · intro h
      obtain ⟨q,hq⟩ := e.exists_continuous_lift p (fun a =>
        congrArg (fun z : Z.Cochain n => z a) h)
      exact ⟨q, ContinuousMap.ext hq⟩
    · rintro ⟨q,rfl⟩
      ext a
      exact e.exact.apply_apply_eq_zero _
  · obtain ⟨s,hs⟩ := e.split
    exact fun p => ⟨s.comp p, ContinuousMap.ext (fun a => hs _)⟩

variable [IsTopologicalGroup H]

/-- Rectify a lift along a set section using a slice. -/
def rectify {ι : H →ₜ* G} (r : C(G,H)) (hr : ∀ x h, r (x * ι h) = r x * h)
    (s : C(Z,Y)) {n : ℕ} (p : Z.Amb ι n) : Y.Amb ι n :=
  ⟨⟨fun x => Y.ρ (r (x 0))⁻¹ (s (Z.ρ (r (x 0)) (p.1 x))), by fun_prop⟩, by
    intro x h
    dsimp
    rw [hr, mul_inv_rev, p.equivariance, map_mul, map_mul]
    simp⟩

lemma rectify_eq {ι : H →ₜ* G} (r : C(G,H)) (hr : ∀ x h, r (x * ι h) = r x * h)
    (s : C(Z,Y)) (hs : ∀ z, g (s z) = z) {n : ℕ} (p : Z.Amb ι n) (x) :
    g ((rectify r hr s p).1 x) = p.1 x := by
  simp [rectify, g.comm, hs]

lemma ambient_of_slice (e : StrictSES f g)
    (ι : H →ₜ* G) (r : C(G,H)) (hr : ∀ x h, r (x * ι h) = r x * h) :
    IsSES (f.ambient ι) (g.ambient ι) := by
  apply isSES ambient_isZero_neg ambient_isZero_neg ambient_isZero_neg
  intro n
  apply IsSES.of_module
  · intro x y h
    ext a
    exact e.injective (congrArg (fun p : Y.Amb ι n => p.1 a) h)
  · intro (p : Y.Amb ι n)
    constructor
    · intro h
      obtain ⟨q,hq⟩ := e.exists_continuous_lift p.1 (fun a =>
        congrArg (fun z : Z.Amb ι n => z.1 a) h)
      have hqq : q ∈ X.ambModule ι n := by
        intro x g
        apply e.injective
        rw [f.comm, hq, hq, p.equivariance]
      exact ⟨⟨q,hqq⟩, Subtype.ext (ContinuousMap.ext hq)⟩
    · rintro ⟨q,rfl⟩
      ext a
      exact e.exact.apply_apply_eq_zero _
  · obtain ⟨s,hs⟩ := e.split
    intro p
    refine ⟨rectify r hr s p, ?_⟩
    ext a
    exact rectify_eq r hr s hs p _

lemma ambient [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G] [CompactSpace H]
    (e : StrictSES f g) (ι : H →ₜ* G) (hι : Injective ι) :
    IsSES (f.ambient ι) (g.ambient ι) := by
  obtain ⟨r,-,hr⟩ := exists_slice ι hι
  exact e.ambient_of_slice ι r hr

lemma homogeneous (e : StrictSES f g) :
    IsSES f.homogeneous g.homogeneous :=
  e.ambient_of_slice _ (ContinuousMap.id _) (fun _ _ => rfl)

abbrev δ (e : StrictSES f g) (i : ℤ) : Z.H i ⟶ X.H (i+1) :=
  e.cochains.δ i

lemma exact₁ (e : StrictSES f g) (i : ℤ) :
    ExactPair (e.δ i) (f.H (i+1)) :=
  e.cochains.exact₁ i

lemma exact₂ (e : StrictSES f g) (i : ℤ) :
    ExactPair (f.H i) (g.H i) :=
  e.cochains.exact₂ i

lemma exact₃ (e : StrictSES f g) (i : ℤ) :
    ExactPair (g.H i) (e.δ i) :=
  e.cochains.exact₃ i

end StrictSES

variable [IsTopologicalGroup H] [IsTopologicalGroup G]

namespace Hom

lemma cochains_id : cochains (𝟙 X) = 𝟙 _ := map_id

lemma cochains_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    cochains (f ≫ g) = f.cochains ≫ g.cochains :=
  (cochainsFunctor R H).map_comp f g

lemma cochains_zero : cochains (0 : X ⟶ Y) = 0 :=
  (cochainsFunctor R H).map_zero _ _

lemma cochains_add (f g : X ⟶ Y) :
    cochains (f + g) = f.cochains + g.cochains :=
  (cochainsFunctor R H).map_add

lemma cochains_smul (f : X ⟶ Y) (r : R) :
    cochains (r • f) = r • f.cochains :=
  (cochainsFunctor R H).map_smul r f

open _root_.HomologicalComplex HomologicalComplex

lemma H_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    Hom.H (f ≫ g) i = f.H i ≫ g.H i := by
  rw [Hom.H, cochains_comp, homologyMap_comp]

lemma H_id (i : ℤ) : Hom.H (𝟙 X) i = 𝟙 _ := by
  rw [Hom.H, cochains_id, homologyMap_id]

lemma H_zero (i : ℤ) : Hom.H (0 : X ⟶ Y) i = 0 := by
  rw [Hom.H, cochains_zero, homologyMap_zero]

lemma H_add (f g : X ⟶ Y) (i : ℤ) :
    Hom.H (f + g) i = f.H i + g.H i := by
  rw [Hom.H, cochains_add, homologyMap_add]

lemma H_smul (f : X ⟶ Y) (r : R) (i : ℤ) :
    Hom.H (r • f) i = r • f.H i := by
  rw [Hom.H, cochains_smul, homologyMap_smul]

end Hom

lemma restH_naturality (f : X ⟶ Y) (φ : G →ₜ* H) (i : ℤ) :
    X.restH φ i ≫ (f.res φ).H i = f.H i ≫ Y.restH φ i :=
  HomologicalComplex.homologyMap_square (rest_naturality f φ) i

lemma StrictSES.δ_naturality {X' Y' Z' : CRep R H}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (e : StrictSES f g) (e' : StrictSES f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) (i : ℤ) :
    c.H i ≫ e'.δ i = e.δ i ≫ a.H (i+1) :=
  e.cochains.δ_natural e'.cochains a.cochains b.cochains c.cochains
    (by rw [← Hom.cochains_comp, ← Hom.cochains_comp, hf])
    (by rw [← Hom.cochains_comp, ← Hom.cochains_comp, hg]) i

lemma StrictSES.restH_δ (e : StrictSES f g) (φ : G →ₜ* H) (i : ℤ) :
    Z.restH φ i ≫ (e.res φ).δ i = e.δ i ≫ X.restH φ (i+1) :=
  e.cochains.δ_natural (e.res φ).cochains _ _ _
    (rest_naturality _ _) (rest_naturality _ _) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
