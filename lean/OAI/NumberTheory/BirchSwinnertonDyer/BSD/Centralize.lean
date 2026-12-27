module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RelativeTower

/-!
# Centralization and laws

Proofs behind `LawAPI`. Each global law is equivalently the
centralization of the local law at any fixed place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Law

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

/-- Conjugate by a uniform element. -/
def centralize (μ : Law G) : Law G :=
  (uniform G).bind (fun g ↦ μ.map (MulAut.conj g))

lemma isCentral_centralize (μ : Law G) : μ.centralize.IsCentral := by
  intro x g
  rw [centralize,bind_apply,bind_apply]
  conv_lhs =>
    rw [← map_uniform_of_bijective (Group.mulLeft_bijective x),expect_map]
  congr 1
  funext y
  rw [show ⇑(MulAut.conj (x*y)) = MulAut.conj x ∘ MulAut.conj y from
    by rw [map_mul]; rfl, ← map_map]
  exact map_apply_of_injective _ (MulAut.conj x).injective g

lemma map_centralize (μ : Law G) (φ : G →* H) (hφ : Function.Surjective φ) :
    μ.centralize.map φ = (μ.map φ).centralize := by
  apply ext_expect
  intro f
  simp [centralize, ← map_uniform_of_surjective φ hφ]


lemma uniform_bind_eq_centralize {α : Type*} [Nonempty α] [Finite α]
    (t : G → α → α) (ht : ∀ x y a, t x (t y a) = t (x*y) a)
    (hi : ∀ x, Function.Injective (t x)) (hs : ∀ a b, ∃ x, t x a = b)
    (μ : α → Law G) (he : ∀ x a, (μ a).map (MulAut.conj x) = μ (t x a)) (a : α) :
    (uniform α).bind μ = (μ a).centralize := by
  have hm : (uniform G).map (fun x ↦ t x a) = uniform α := by
    apply map_uniform_of_homogeneous
    intro b c
    obtain ⟨x,rfl⟩ := hs b c
    exact ⟨_,_,Group.mulLeft_bijective x,hi x,rfl,funext fun y ↦ (ht x y a).symm⟩
  ext
  rw [← hm,bind_apply,expect_map,centralize,bind_apply]
  simp_rw [he]

omit [Group G] [Group H] in
lemma point_map (f : G → H) (x : G) : (point x).map f = point (f x) := by
  apply ext_expect; simp

end BSD.Common.Law

namespace BSD.FPlace
open Common

variable (K : Type) [Field K] [NumberField K]
    {L E : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    [Field E] [NumberField E] [Places E] [Algebra K E]
    (w : FPlace L)

lemma map_ramDist_of (v : FPlace E) (r : ℝ) (φ : Gal(L/K) →* Gal(E/K))
    (h : (w.upper K r).map φ = v.upper K r) :
    (w.ramDist K r).map φ = v.ramDist K r := by
  rw [ramDist,ramDist,Law.map_subgroup,h]


lemma coset_eq_frobDist [IsGalois K L] (n : ℤ) (g : Gal(L/K)) (hg : g ∈ w.frobCoset K n) :
    Law.coset (w.inertiaOver K) g = w.frobDist K n := by
  classical
  ext x
  simp only [frobDist,Law.coset_apply, ← mem_frobCoset, mem_frobCoset_iff _ _ hg]

lemma map_frobDist_of [IsGalois K L] [IsGalois K E]
    (v : FPlace E) (n : ℤ) (φ : Gal(L/K) →* Gal(E/K))
    (h : (w.inertiaOver K).map φ = v.inertiaOver K)
    (hf : φ '' w.frobCoset K n = v.frobCoset K n) :
    (w.frobDist K n).map φ = v.frobDist K n := by
  rw [frobDist,Law.map_coset,h]
  apply coset_eq_frobDist
  rw [← hf]
  exact ⟨_,by simp [mem_frobCoset],rfl⟩

lemma map_conj_ramDist (r : ℝ) (σ : Gal(L/K)) :
    (w.ramDist K r).map (MulAut.conj σ) = (σ • w).ramDist K r :=
  map_ramDist_of K w _ _ (MulAut.conj σ).toMonoidHom (w.upper_smul σ r).symm

lemma map_conj_frobDist [IsGalois K L] (n : ℤ) (σ : Gal(L/K)) :
    (w.frobDist K n).map (MulAut.conj σ) = (σ • w).frobDist K n :=
  map_frobDist_of K w _ _ (MulAut.conj σ).toMonoidHom
    (w.inertiaOver_smul σ).symm (w.frobCoset_smul σ n).symm


variable [IsGalois K L] [IsGalois K E] [Algebra E L] [IsScalarTower K E L]

lemma map_frobDist' (n : ℤ) :
    (w.frobDist K n).map (AlgEquiv.restrictNormalHom E) = (w.below E).frobDist K n :=
  map_frobDist_of _ _ _ _ _ (map_inertiaOver ..) (image_frobCoset ..)

lemma map_ramDist' (r : ℝ) :
    (w.ramDist K r).map (AlgEquiv.restrictNormalHom E) = (w.below E).ramDist K r :=
  map_ramDist_of _ _ _ _ _ (map_upper ..)

end BSD.FPlace

namespace BSD.Common

variable (F : Type) [Field F] [NumberField F] [Places F] [IsGalois ℚ F]

private lemma above_aux (p : Nat.Primes) (a : AbovePrime F p)
    (μ : FPlace F → Law Gal(F/ℚ))
    (he : ∀ x w, (μ w).map (MulAut.conj x) = μ (x • w)) :
    (Law.uniform (AbovePrime F p)).bind (fun b ↦ μ b.1) = (μ a.1).centralize := by
  apply Law.uniform_bind_eq_centralize (fun x b ↦ ⟨x • b.1, (b.1.below_smul x).trans b.2⟩)
  · exact fun x y b ↦ Subtype.ext (mul_smul ..).symm
  · exact fun x b c h ↦ Subtype.ext (MulAction.injective x (congrArg Subtype.val h))
  · intro b c
    obtain ⟨x,hx⟩ := FPlace.exists_smul_eq (b.2.trans c.2.symm)
    exact ⟨x,Subtype.ext hx⟩
  · exact fun x b ↦ he x b.1


lemma ramLaw_eq (p : Nat.Primes) (r : ℝ) (w : FPlace F) (hw : w.below ℚ = ratPlace p) :
    ramLaw F p r = (w.ramDist ℚ r).centralize :=
  above_aux F p ⟨w,hw⟩ _ (fun x v ↦ v.map_conj_ramDist ℚ r x)

lemma frobLaw_eq (p : Nat.Primes) (n : ℤ) (w : FPlace F) (hw : w.below ℚ = ratPlace p) :
    frobLaw F p n = (w.frobDist ℚ n).centralize :=
  above_aux F p ⟨w,hw⟩ _ (fun x v ↦ v.map_conj_frobDist ℚ n x)

lemma archLaw_eq (w : IPlace F) :
    archLaw F = (Law.point (w.conjOver ℚ)).centralize := by
  let := nonempty_iPlace F
  exact Law.uniform_bind_eq_centralize (· • ·) (fun _ _ _ ↦ (mul_smul ..).symm)
    MulAction.injective (fun _ _ ↦ IPlace.exists_smul_eq (Subsingleton.elim ..))
    (fun v ↦ Law.point (v.conjOver ℚ)) (fun x v ↦ by
      rw [Law.point_map,IPlace.conjOver_smul]; rfl) w

omit [IsGalois ℚ F] in
lemma archLaw_inv' (g : Gal(F/ℚ)) : archLaw F g⁻¹ = archLaw F g := by
  classical
  let := nonempty_iPlace F
  have he (w : IPlace F) : w.conjOver ℚ = g⁻¹ ↔ w.conjOver ℚ = g := by
    rw [← inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right (by rw [← sq,IPlace.conjOver_sq])]
  simp only [archLaw,Law.map_apply,he]

variable (E : Type) [Field E] [NumberField E] [Places E] [IsGalois ℚ E] [Algebra E F]

lemma map_frobLaw' (p : Nat.Primes) (n : ℤ) :
    (frobLaw F p n).map (AlgEquiv.restrictNormalHom E) = frobLaw E p n := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AbovePrime F p))
  rw [frobLaw_eq _ _ _ _ w.2, Law.map_centralize _ _ (AlgEquiv.restrictNormalHom_surjective F),
    FPlace.map_frobDist', ← frobLaw_eq _ p]
  rw [FPlace.below_below, w.2]

lemma map_ramLaw' (p : Nat.Primes) (r : ℝ) :
    (ramLaw F p r).map (AlgEquiv.restrictNormalHom E) = ramLaw E p r := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (AbovePrime F p))
  rw [ramLaw_eq _ _ _ _ w.2, Law.map_centralize _ _ (AlgEquiv.restrictNormalHom_surjective F),
    FPlace.map_ramDist', ← ramLaw_eq _ p]
  rw [FPlace.below_below,w.2]

lemma map_archLaw' :
    (archLaw F).map (AlgEquiv.restrictNormalHom E) = archLaw E := by
  obtain ⟨w⟩ := nonempty_iPlace F
  rw [archLaw_eq F w, Law.map_centralize _ _ (AlgEquiv.restrictNormalHom_surjective F),
    Law.point_map,archLaw_eq E (w.below E),
    ← IPlace.restrictNormal_conjOver ℚ E w]
  rfl

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
