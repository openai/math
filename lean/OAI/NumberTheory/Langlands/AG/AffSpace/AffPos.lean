module

public import OAI.NumberTheory.Langlands.AG.LocalCut
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Positivity of local degrees over affine space
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace AffSpace
open Space

variable {k : Type} [Field k] {ι : Type} {n : ℕ}

private def tailMap (e : Fin (n+1) ≃ ι) :
    AffSpace (pt k) ι ⟶ AffSpace (pt k) (Fin n) :=
  lift (π _ _) fun i => coord _ (e i.succ)

private def splitMap (e : Fin (n+1) ≃ ι) (y : pt k ⟶ AffSpace (pt k) ι) :
    AffSpace (pt k) ι ⟶ (QC.unit (AffSpace (pt k) (Fin n))).total :=
  QC.totalLift (tailMap e)
    ((coord _ (e 0) - (coord _ (e 0)).pull (π _ _ ≫ y)) :
      (QC.unit (AffSpace (pt k) ι)).Sec)

private lemma split_eq (e : Fin (n+1) ≃ ι) (y : pt k ⟶ AffSpace (pt k) ι) :
    y ≫ splitMap e y = (y ≫ tailMap e) ≫ QC.Sec.toTotal 0 := by
  apply Space.hom_ext
  rintro A ⟨⟩
  exact congrArg (Sigma.mk _) (sub_self ((y.app ()).2 (e 0)))

private lemma split_open (e : Fin (n+1) ≃ ι) (y : pt k ⟶ AffSpace (pt k) ι) :
    OpenImm (splitMap e y) := by
  suffices IsIso (splitMap e y) from .of_isIso _
  rw [Space.isIso_iff_bijective]
  intro A
  let c : A := (y.app ()).2 (e 0)
  change Function.Bijective (fun x : Unit × (ι → A) =>
    (⟨((), fun i => x.2 (e i.succ)), x.2 (e 0) - c⟩ :
     Σ _ : Unit × (Fin n → A), A))
  constructor
  · rintro ⟨_,v⟩ ⟨_,w⟩ h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, sub_left_inj, true_and] at h
    refine Prod.ext rfl (funext fun i => ?_)
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i using Fin.cases with
    | zero => exact h.2
    | succ i => exact congrFun h.1 i
  · rintro ⟨⟨_,v⟩,a⟩
    refine ⟨((), (Fin.cons (a+c) v : Fin (n+1) → A) ∘ e.symm), ?_⟩
    simp

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
  [FlatCyclesAPI k] [ChowModelAPI k] [FlatAPI k] [TotalChowAPI k]
  [LocalDegreeAPI k] [ChowPointAPI k] [LineCutAPI k]

lemma posOver [Finite ι] (y : pt k ⟶ AffSpace (pt k) ι) :
    PosOver (Nat.card ι) y := by
  generalize h : Nat.card ι = n
  induction n generalizing ι with
  | zero =>
    have : IsEmpty ι := (Finite.card_eq_zero_iff ..).mp h
    have : IsIso (π (pt k) ι) := by
      rw [Space.isIso_iff_bijective]
      exact fun _ => ⟨fun _ _ _ => Prod.ext rfl (Subsingleton.elim ..),
        fun x => ⟨(x,0), rfl⟩⟩
    exact .of_open (.of_isIso (π _ _)) (BSmooth.iso (𝟙 _)) (.pt _)
  | succ n ih =>
    obtain ⟨e⟩ : Nonempty (Fin (n+1) ≃ ι) := Finite.card_eq.mp (by simp [h])
    have he : (QC.unit (AffSpace (pt k) (Fin n))).HasRank 1 := fun _ _ => HasRank.self _
    have hy : BSmooth (toPt (AffSpace (pt k) (Fin n))) n := by
      change BSmooth (π _ _) _
      simpa using bsmooth (pt k) (Fin n)
    apply PosOver.of_open (split_open e y)
    · rw [add_comm]
      exact he.bsmooth.comp hy
    · rw [split_eq]
      exact (ih _ (by simp)).total hy he

end AffSpace
end OAI.NumberTheory.Langlands.AG
