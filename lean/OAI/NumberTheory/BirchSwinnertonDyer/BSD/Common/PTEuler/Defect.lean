module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Devissage

/-!
Additivity and dévissage tools for the Euler defects.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex

lemma lc_posarg (A : Type) [Finite A] [Nonempty A] :
    0 < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos

lemma lc_add {A B C : Type} [Finite A] [Nonempty A] [Finite C] [Nonempty C]
    (h : Nat.card B = Nat.card A * Nat.card C) :
    lc B = lc A + lc C := by
  rw [lc,h,Nat.cast_mul,Real.log_mul (lc_posarg A).ne' (lc_posarg C).ne',lc,lc]

lemma lc_zero (A : Type) [Nonempty A] [Subsingleton A] : lc A = 0 := by
  rw [lc,Nat.card_unique,Nat.cast_one,Real.log_one]

section

variable {A B C : ModuleCat.{0} ℤ}

lemma lc_iso (e : A ≅ B) : lc A = lc B := by
  rw [lc,lc,Nat.card_congr e.toLinearEquiv.toEquiv]

def lr (f : A ⟶ B) := lc (LinearMap.range f.hom)

lemma card_exact {f : A ⟶ B} {g : B ⟶ C} (e : ExactPair f g) :
    Nat.card B = Nat.card (LinearMap.range f.hom) * Nat.card (LinearMap.range g.hom) := by
  have h : LinearMap.ker g.hom = LinearMap.range f.hom := Submodule.ext e.ex
  rw [← h,← Nat.card_congr g.hom.quotKerEquivRange.toEquiv,mul_comm]
  exact (LinearMap.ker g.hom).toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup


lemma card_ses {f : A ⟶ B} {g : B ⟶ C} (e : IsSES f g) :
    Nat.card B = Nat.card A * Nat.card C := by
  let u := Equiv.ofBijective f.hom.rangeRestrict
    ⟨fun _ _ h ↦ e.inj (congrArg Subtype.val h),by rintro ⟨_,a,rfl⟩; exact ⟨a,rfl⟩⟩
  let v := Equiv.ofBijective (Subtype.val : LinearMap.range g.hom → C)
    ⟨Subtype.val_injective,fun c ↦ ⟨⟨c,e.surj c⟩,rfl⟩⟩
  rw [card_exact e.toExactPair,← Nat.card_congr u,Nat.card_congr v]

lemma lc_exact {f : A ⟶ B} {g : B ⟶ C} (e : ExactPair f g) (fin : Finite B) :
    lc B = lr f + lr g := by
  have := Finite.of_surjective g.hom.rangeRestrict (by rintro ⟨_,a,rfl⟩; exact ⟨a,rfl⟩)
  exact lc_add (card_exact e)

lemma lr_zero {f : A ⟶ B} (h : f = 0) : lr f = 0 := by
  subst f
  have : Subsingleton (LinearMap.range (0 : A ⟶ B).hom) := by
    constructor
    rintro ⟨_,a,rfl⟩ ⟨_,a',rfl⟩
    rfl
  exact lc_zero _

lemma lr_left (f : A ⟶ B) (h : Subsingleton A) : lr f = 0 := by
  refine lr_zero ?_
  ext a
  rw [Subsingleton.elim a 0,map_zero,map_zero]

lemma lr_right (f : A ⟶ B) (h : Subsingleton B) : lr f = 0 :=
  lr_zero (by ext; exact Subsingleton.elim ..)

end

section

variable {A B C : CochainComplex (ModuleCat.{0} ℤ) ℤ}

def e3 (a : ℤ) (A : CochainComplex (ModuleCat.{0} ℤ) ℤ) :=
  lc (A.homology (a+1)) - lc (A.homology (a+1+1)) + lc (A.homology (a+1+1+1))

lemma e3_iso (a : ℤ) (e : A ≅ B) : e3 a A = e3 a B := by
  have h (i) : lc (A.homology i) = lc (B.homology i) :=
    lc_iso ((homologyFunctor _ _ i).mapIso e)
  simp only [e3,h]

lemma e3_ses {f : A ⟶ B} {g : B ⟶ C} (e : IsSES f g) (a : ℤ)
    (fa : ∀ i, Finite (A.homology i)) (fb : ∀ i, Finite (B.homology i))
    (fc : ∀ i, Finite (C.homology i)) (lo : Subsingleton (C.homology a))
    (hi : Subsingleton (A.homology (a+1+1+1+1))) :
    e3 a B = e3 a A + e3 a C := by
  have h (i) :
      lc (B.homology (i+1)) =
        lc (A.homology (i+1)) + lc (C.homology (i+1)) - lr (e.δ i) - lr (e.δ (i+1)) := by
    rw [lc_exact (e.exact₁ _) (fa _),lc_exact (e.exact₂ _) (fb _),lc_exact (e.exact₃ _) (fc _)]
    ring
  rw [e3,e3,e3,h,h,h, lr_left _ lo, lr_right _ hi]
  ring

end

variable {G : Type} [Group G] [TopologicalSpace G]
open CRep

structure AddOn (S : Finset Nat.Primes) (D : CRep ℤ G → ℝ) : Prop where
  congr : ∀ {M N}, (M ≅ N) → D M = D N
  ses : ∀ {M N P : CRep ℤ G} [DiscreteTopology M] [DiscreteTopology N] [DiscreteTopology P],
    Admissible S M → Admissible S N → Admissible S P →
    ∀ {f : M ⟶ N} {g : N ⟶ P}, StrictSES f g → D N = D M + D P

variable {S : Finset Nat.Primes} {D : CRep ℤ G → ℝ} (h : AddOn S D)
include h

lemma AddOn.isAdditive {p : ℕ} (hp : SupportedOn S p) : IsAdditive p D where
  congr := h.congr
  ses km kn kp := h.ses (km.admissible hp) (kn.admissible hp) (kp.admissible hp)

lemma AddOn.zero (hp : ∀ p ∈ S, ∀ M : CRep ℤ G, [Finite M] → [DiscreteTopology M] →
    KilledBy p.val M → D M = 0)
    (M : CRep ℤ G) [DiscreteTopology M] (hm : Admissible S M) :
    D M = 0 := by
  have := hm.finite
  refine devissage (fun M _ _ _ ↦ D M = 0) ?_ (fun M _ _ _ p hp' ↦ hp p hp' M) ?_ hm
  · intro M _ _ hx s
    have e : StrictSES (𝟙 M) (𝟙 M) := .of_discrete Function.injective_id
      (fun x ↦ iff_of_true (Subsingleton.elim ..) ⟨x,rfl⟩) Function.surjective_id
    simpa using (h.ses hx hx hx e).symm
  · intro X Y Z _ _ _ _ _ _ hx hz _ _ e h₁ h₂ hy
    rw [h.ses hx hy hz e,h₁,h₂,zero_add]

omit h in
lemma ker_iso {Y Z : CRep ℤ G} (e : Y ≅ Z) : Y.ρ.ker ≤ Z.ρ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y,rfl⟩ := (Hom.bijective e.hom).surjective z
  rw [← e.hom.comm,MonoidHom.mem_ker.mp hg]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
