module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Local

/-!
# Pointwise exactness for matrices over raw rings

Detect by evaluation at every geometric point.

-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
open Function Matrix

namespace ProductCheck

variable {ι i j k : Type*} {R : Type*} [CommRing R] {A : ι → Type*} [∀ p, CommRing (A p)]
  (ev : ∀ p, R →+* A p) (h : Bijective fun a p ↦ ev p a)
include h

lemma vec_bijective : Bijective fun (s : i → R) p ↦ ev p ∘ s := by
  constructor
  · exact fun s t e ↦ funext fun a ↦ h.1 (funext fun p ↦ congrFun (congrFun e p) a)
  · intro s
    choose t ht using fun a ↦ h.2 (fun p ↦ s p a)
    exact ⟨t,funext fun p ↦ funext fun a ↦ congrFun (ht a) p⟩

variable [Fintype i] (F : Matrix j i R)

lemma injective_iff : Injective F.mulVec ↔ ∀ p, Injective (F.map (ev p)).mulVec := by
  rw [← Pi.map_injective, ← Injective.of_comp_iff' _ (vec_bijective (i := i) ev h),
    ← (vec_bijective (i := j) ev h).1.of_comp_iff]
  exact iff_of_eq (congrArg Injective (funext fun _ ↦ funext fun _ ↦ rmap_mulVec ..))

lemma range_iff (s) : (∃ t, F *ᵥ t = s) ↔ ∀ p, ∃ t, F.map (ev p) *ᵥ t = ev p ∘ s := by
  constructor
  · rintro ⟨t,rfl⟩ p
    exact ⟨_, (rmap_mulVec ..).symm⟩
  · intro e
    choose t ht using e
    obtain ⟨w,rfl⟩ := (vec_bijective ev h).2 t
    exact ⟨w,(vec_bijective ev h).1 (funext fun p ↦ (rmap_mulVec ..).trans (ht p))⟩

lemma surjective_iff [Fintype j] :
    Function.Surjective F.mulVec ↔ ∀ p, Function.Surjective (F.map (ev p)).mulVec :=
  ⟨fun H _ ↦ mulVec_surj_map H _,
    fun H s ↦ (range_iff ev h F s).mpr fun p ↦ H p _⟩

lemma exact_iff [Fintype j] (G : Matrix k j R) :
    Exact F.mulVec G.mulVec ↔ ∀ p, Exact (F.map (ev p)).mulVec (G.map (ev p)).mulVec := by
  classical
  have q s : G *ᵥ s = 0 ↔ ∀ p, G.map (ev p) *ᵥ (ev p ∘ s) = 0 := by
    rw [← (vec_bijective ev h).1.eq_iff, funext_iff]
    exact forall_congr' fun _ ↦ by rw [rmap_mulVec, vmap_zero]
  constructor
  · intro E p s
    obtain ⟨w,hw⟩ := (vec_bijective (i := j) ev h).2 (Pi.single p s)
    have e (r) : ev r ∘ w = (Pi.single p s : ∀ q, j → A q) r := congrFun hw r
    have he := (q w).symm.trans ((E w).trans (range_iff ev h F w))
    simp_rw [e] at he
    constructor
    · intro h
      have u := he.mp (fun r ↦ by
        by_cases d : r = p
        · subst r; simpa
        · simp [d]) p
      simpa using u
    · rintro ⟨t,ht⟩
      have u := he.mpr (fun r ↦ by
        by_cases d : r = p
        · subst r; exact ⟨t,by simpa⟩
        · exact ⟨0,by simp [d]⟩) p
      simpa using u
  · intro E s
    exact (q s).trans ((forall_congr' fun p ↦ E p _).trans (range_iff ev h F s).symm)

end ProductCheck

variable {X : Scheme.{0}} {i j k : Type*} [Fintype i]

namespace R0

variable (F : Matrix j i X.R0)

lemma injective_iff :
    Injective F.mulVec ↔ ∀ p : X.GeomPt, Injective (F.map p.r0).mulVec :=
  ProductCheck.injective_iff _ X.prodR0.bijective F

lemma range_iff (s) :
    (∃ t, F *ᵥ t = s) ↔ ∀ p : X.GeomPt, ∃ t, F.map p.r0 *ᵥ t = p.r0 ∘ s :=
  ProductCheck.range_iff _ X.prodR0.bijective F s

variable [Fintype j]

lemma surjective_iff :
    Function.Surjective F.mulVec ↔ ∀ p : X.GeomPt, Function.Surjective (F.map p.r0).mulVec :=
  ProductCheck.surjective_iff _ X.prodR0.bijective F

lemma exact_iff (G : Matrix k j X.R0) :
    Exact F.mulVec G.mulVec ↔
      ∀ p : X.GeomPt, Exact (F.map p.r0).mulVec (G.map p.r0).mulVec :=
  ProductCheck.exact_iff _ X.prodR0.bijective F G

end R0

namespace R1

variable (F : Matrix j i X.R1)

lemma injective_iff :
    Injective F.mulVec ↔ ∀ p : X.GeomPt, Injective (F.map p.r1).mulVec :=
  ProductCheck.injective_iff _ X.prodR1.bijective F

lemma range_iff (s) :
    (∃ t, F *ᵥ t = s) ↔ ∀ p : X.GeomPt, ∃ t, F.map p.r1 *ᵥ t = p.r1 ∘ s :=
  ProductCheck.range_iff _ X.prodR1.bijective F s

variable [Fintype j]

lemma surjective_iff :
    Function.Surjective F.mulVec ↔ ∀ p : X.GeomPt, Function.Surjective (F.map p.r1).mulVec :=
  ProductCheck.surjective_iff _ X.prodR1.bijective F

lemma exact_iff (G : Matrix k j X.R1) :
    Exact F.mulVec G.mulVec ↔
      ∀ p : X.GeomPt, Exact (F.map p.r1).mulVec (G.map p.r1).mulVec :=
  ProductCheck.exact_iff _ X.prodR1.bijective F G

end R1

namespace R2

variable (F : Matrix j i X.R2)

lemma injective_iff :
    Injective F.mulVec ↔ ∀ p : X.GeomPt, Injective (F.map p.r2).mulVec :=
  ProductCheck.injective_iff _ X.prodR2.bijective F

lemma range_iff (s) :
    (∃ t, F *ᵥ t = s) ↔ ∀ p : X.GeomPt, ∃ t, F.map p.r2 *ᵥ t = p.r2 ∘ s :=
  ProductCheck.range_iff _ X.prodR2.bijective F s

variable [Fintype j]

lemma surjective_iff :
    Function.Surjective F.mulVec ↔ ∀ p : X.GeomPt, Function.Surjective (F.map p.r2).mulVec :=
  ProductCheck.surjective_iff _ X.prodR2.bijective F

lemma exact_iff (G : Matrix k j X.R2) :
    Exact F.mulVec G.mulVec ↔
      ∀ p : X.GeomPt, Exact (F.map p.r2).mulVec (G.map p.r2).mulVec :=
  ProductCheck.exact_iff _ X.prodR2.bijective F G

end R2

end AlgebraicGeometry.Scheme
