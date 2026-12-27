module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reductions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Banner
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex
open Replay

section Total

/- Elements of a sparse sum. -/

private lemma sparse_bijective {R : Type} [CommRing R] {I : Type}
    {A : ModuleCat R} {X : I → ModuleCat.{0} R} (s : Parts X A) :
    Function.Bijective (fun x i ↦ s.π i x) := by
  let unit : ModuleCat R := ModuleCat.of R R
  let val {M : ModuleCat.{0} R} (x : M) : unit ⟶ M :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)
  have one {M : ModuleCat.{0} R} (x : M) : val x (1:R) = x := one_smul R x
  constructor
  · intro x y h
    have e : val x = val y := by
      refine s.π_ext fun i ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
      change s.π i ((a:R) • x) = s.π i ((a:R) • y)
      rw [map_smul, map_smul, show s.π i x = s.π i y from congrFun h i]
    rw [← one x, ← one y, e]
  · intro v
    let w : ∀ i, unit ⟶ X i := fun i ↦ val (v i)
    refine ⟨s.lift w (1:R), funext fun i ↦ ?_⟩
    exact (ConcreteCategory.congr_hom (s.lift_π w i) (1:R)).trans (one (v i))

variable {p : Nat.Primes}
  {K : Bichain (Modules ℤ_[p])} {L : ℕ → Bichain (Modules ℤ_[p])}
  [K.Lower] [∀ n, (L n).Lower]

/-- Complete reduction tower on the total complex. -/
theorem tower_total (t : ∀ n, L (n+1) ⟶ L n) (f : ∀ n, K ⟶ L n)
    (h : ∀ i, IsReductionTower (fun n ↦ (t n).f i) (fun n ↦ (f n).f i)) :
    IsReductionTower (fun n ↦ Bichain.map (t n)) (fun n ↦ Bichain.map (f n)) where
  reduction n := by
    apply IsSES.of_f
    intro j
    let s := K.parts j
    let c := (p : ℤ_[p]) ^ n
    have e : (c • 𝟙 K.tot).f j = s.diag s (fun _ ↦ c • 𝟙 _) := by
      change c • 𝟙 (K.tot.X j) = _
      exact s.eq_diag_of_ι s _ fun _ ↦ by simp
    rw [e, Bichain.map_eq_diag]
    exact s.diag_isSES _ _ _ _ fun i ↦ ((h i.1.1).reduction n).ses.f i.1.2
  limit j := by
    refine (IsTowerLimit.pi (X := fun i n ↦ (L n).family j i)
      (t := fun i n ↦ ((t n).f i.1.1).f i.1.2)
      (f := fun i n ↦ ((f n).f i.1.1).f i.1.2)
      fun i ↦ (h i.1.1).limit i.1.2).transfer _ _
        (sparse_bijective (K.parts j)) (fun n ↦ (sparse_bijective ((L n).parts j)).injective) ?_ ?_
    · intro n x
      funext i
      exact ConcreteCategory.congr_hom (Bichain.map_π (f n) _ _ _ i.2) x
    · intro n x
      funext i
      exact ConcreteCategory.congr_hom (Bichain.map_π (t n) _ _ _ i.2) x

end Total

abbrev lower (n : ℕ) : op (n+1) ⟶ op n :=
  (homOfLE (Nat.le_succ n)).op

variable {p : Nat.Primes}

/-- Complete reduction tower with finite cohomology in each degree at each precision. -/
structure Stable (A : CochainComplex (Modules ℤ_[p]) ℤ)
    (X : ℕᵒᵖ ⥤ CochainComplex (Modules ℤ_[p]) ℤ)
    (f : ∀ n, A ⟶ X.obj (op n)) : Prop where
  tower : IsReductionTower (fun n ↦ X.map (lower n)) f
  finite (n i) : Finite ((X.obj (op n)).homology i)

namespace Stable

variable {A : CochainComplex (Modules ℤ_[p]) ℤ}
  {X : ℕᵒᵖ ⥤ CochainComplex (Modules ℤ_[p]) ℤ}
  {f : ∀ n, A ⟶ X.obj (op n)} (s : Stable A X f)

include s

lemma fg (i : ℤ) : Module.Finite ℤ_[p] (A.homology i) :=
  have := s.finite
  s.tower.finite i

lemma sub (i : ℤ) (hz : ∀ n, Subsingleton ((X.obj (op n)).homology i)) :
    Subsingleton (A.homology i) :=
  have := s.finite
  s.tower.subsingleton i

lemma homology (i : ℤ) :
    IsTowerLimit (fun n ↦ homologyMap (X.map (lower n)) i)
      (fun n ↦ homologyMap (f n) i) :=
  have := s.finite
  s.tower.homology i

def reductions : Reductions A X where
  red := f
  isRed := s.tower.reduction
  comm {m n} i := by
    have h : n ≤ m := leOfHom i.unop
    induction m, h using Nat.le_induction with
    | base =>
      rw [show i = 𝟙 _ from Subsingleton.elim .., X.map_id, Category.comp_id]
    | succ m h ih =>
      rw [show i = lower m ≫ (homOfLE h).op from Subsingleton.elim .., X.map_comp,
        ← Category.assoc, s.tower.comm m, ih]

end Stable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
