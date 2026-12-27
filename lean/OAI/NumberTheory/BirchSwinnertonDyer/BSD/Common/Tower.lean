module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Milnor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FGP.Nakayama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UCT
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Module


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes}
  {A B : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
  {X Y : ℕ → CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}

/-- A termwise complete tower with regular reductions. -/
structure IsReductionTower (t : ∀ n, X (n+1) ⟶ X n) (f : ∀ n, A ⟶ X n) : Prop where
  reduction (n) : IsReduction n (f n)
  limit (i) : IsTowerLimit (fun n ↦ (t n).f i) (fun n ↦ (f n).f i)

namespace IsReductionTower

variable {t : ∀ n, X (n+1) ⟶ X n} {f : ∀ n, A ⟶ X n}
  (h : IsReductionTower t f)

include h

lemma comm (n : ℕ) : f (n+1) ≫ t n = f n :=
  towerLimit_comm t f h.limit n

lemma surjective (n : ℕ) (i : ℤ) : Function.Surjective ((t n).f i) := by
  intro x
  obtain ⟨a, rfl⟩ := (h.reduction n).surjective i x
  exact ⟨_, (h.limit i).comm n a⟩

lemma diff_isSES : IsSES (piComplex.lift f) (towerDiff t) :=
  towerDiff_isSES t f h.limit h.surjective

variable (i : ℤ) [∀ n, Finite ((X n).homology (i-1))]

lemma homology :
    IsTowerLimit (fun n ↦ homologyMap (t n) i) (fun n ↦ homologyMap (f n) i) :=
  tower_homology t f h.limit h.surjective i

lemma subsingleton [∀ n, Subsingleton ((X n).homology i)] :
    Subsingleton (A.homology i) :=
  ⟨fun _ _ ↦ (h.homology i).ext fun _ ↦ Subsingleton.elim ..⟩

/-- Finite generation from cohomological finiteness at finite levels. -/
lemma finite [Finite ((X 1).homology i)] : Module.Finite ℤ_[p] (A.homology i) := by
  refine FGP.finite_of_modPow p _ (Finite.of_injective _ ((h.reduction 1).incl_injective i)) ?_
  intro x hx
  apply (h.homology i).ext
  intro n
  rw [map_zero, ← (h.reduction n).incl_mk, hx, map_zero]

end IsReductionTower

section pi
variable {ι : Type}
  {U V : ι → CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
  {W : ι → ℕ → CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}

lemma IsReduction.pi {n : ℕ} {f : ∀ i, U i ⟶ V i}
    (h : ∀ i, IsReduction n (f i)) : IsReduction n (piComplex.map f) :=
  piComplex.map_isSES _ f (fun i ↦ (h i).ses)

lemma IsReductionTower.pi {t : ∀ i n, W i (n+1) ⟶ W i n}
    {f : ∀ i n, U i ⟶ W i n}
    (h : ∀ i, IsReductionTower (t i) (f i)) :
    IsReductionTower (fun n ↦ piComplex.map (fun i ↦ t i n))
      (fun n ↦ piComplex.map (fun i ↦ f i n)) where
  reduction n := .pi fun i ↦ (h i).reduction n
  limit j := IsTowerLimit.pi (X := fun i n ↦ (W i n).X j)
    (t := fun i n ↦ (t i n).f j) (f := fun i n ↦ (f i n).f j) fun i ↦ (h i).limit j

end pi

open _root_.CochainComplex CochainComplex CochainComplex.mappingFiber

lemma IsReduction.mappingFiber {A' B' : CochainComplex (ModuleCat.{0} ℤ_[p]) ℤ}
    {n : ℕ} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : IsReduction n f) (hg : IsReduction n g)
    (φ : A ⟶ B) (ψ : A' ⟶ B') (w : f ≫ ψ = φ ≫ g) :
    IsReduction n (map φ ψ f g w) := by
  refine IsSES.of_f fun i ↦ ?_
  let j := i - 1
  have h : j + 1 = i := sub_add_cancel ..
  let c := (p : ℤ_[p]) ^ n
  refine .of_module ?_ ?_ ?_
  · intro x y e
    apply element_ext φ i j h
    · apply (hf.ses.f i).inj
      change c • fst φ i x = c • fst φ i y
      rw [← map_smul, ← map_smul]
      exact congrArg _ e
    · apply (hg.ses.f j).inj
      change c • snd φ i j h x = c • snd φ i j h y
      rw [← map_smul, ← map_smul]
      exact congrArg _ e
  · intro x
    constructor
    · obtain ⟨a,b,rfl⟩ := exists_pair φ i j h x
      rw [map_f_pair, pair_eq_zero, hf.exact_term i a, hg.exact_term j b]
      rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
      exact ⟨pair φ i j h u v, (pair_smul _ _ _ _ _ _ c).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨u,v,rfl⟩ := exists_pair φ i j h y
      change (map φ ψ f g w).f i (c • pair φ i j h u v) = 0
      rw [← pair_smul, map_f_pair, pair_eq_zero]
      exact ⟨(hf.exact_term i).apply_apply_eq_zero _, (hg.exact_term j).apply_apply_eq_zero _⟩
  · intro y
    obtain ⟨a,b,rfl⟩ := exists_pair ψ i j h y
    obtain ⟨u,rfl⟩ := hf.surjective i a
    obtain ⟨v,rfl⟩ := hg.surjective j b
    exact ⟨pair φ i j h u v, map_f_pair ..⟩

lemma IsReductionTower.mappingFiber
    {t : ∀ n, X (n+1) ⟶ X n} {f : ∀ n, A ⟶ X n}
    {s : ∀ n, Y (n+1) ⟶ Y n} {g : ∀ n, B ⟶ Y n}
    (hf : IsReductionTower t f) (hg : IsReductionTower s g)
    (φ : A ⟶ B) (ψ : ∀ n, X n ⟶ Y n)
    (w : ∀ n, f n ≫ ψ n = φ ≫ g n)
    (v : ∀ n, t n ≫ ψ n = ψ (n+1) ≫ s n) :
    IsReductionTower (fun n ↦ map _ _ _ _ (v n)) (fun n ↦ map _ _ _ _ (w n)) where
  reduction n := (hf.reduction n).mappingFiber (hg.reduction n) φ (ψ n) (w n)
  limit i := by
    let j := i - 1
    have h : j + 1 = i := sub_add_cancel ..
    refine ((hf.limit i).prod (hg.limit j)).of_equiv
      (termEquiv φ i j h).toEquiv (fun n ↦ (termEquiv (ψ n) i j h).toEquiv) ?_ ?_
    · intros; exact Prod.ext (fst_map_f ..) (snd_map_f ..)
    · intros; exact Prod.ext (fst_map_f ..) (snd_map_f ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
