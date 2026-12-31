module

public import OAI.NumberTheory.Langlands.DG.Gloss.Walk.Path
public import OAI.NumberTheory.Langlands.DG.Left.Criterion
public import OAI.NumberTheory.Langlands.DG.LinRich
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Gloss

open _root_.CategoryTheory Limits


namespace Walk

open _root_.OAI.NumberTheory.Langlands.DG.Left Vec

variable (Q : Graph) (i : Cat Q)

structure Based (X : Diag Q.shape vec) where
  atPath (j : Cat Q) : (i ⟶ j) → (X.ob j).H 0
  data (j : Cat Q) (Y : vec.Obj) :
    Function.Bijective (fun f : X.ob j ⟶ Y => fun p => H 0 f (atPath j p))
  follow {j k : Cat Q} (e : Q.edge j k) (p : i ⟶ j) :
    H 0 (X.arm (Q.arrow_gen e)) (atPath j p) = atPath k (p ≫ step Q e)

def next (Y : Diag Q.shape vec) (y : (Y.ob i).H 0) :
    ∀ j : Cat Q, (i ⟶ j) → (Y.ob j).H 0 :=
  fun _ p => Quiver.Path.rec
    (motive := fun (j : V Q) _ => (Y.ob j).H 0)
    y (fun _ e ih => H 0 (Y.arm (Q.arrow_gen e)) ih) p

set_option backward.isDefEq.respectTransparency.types false in
theorem basis_rep {X} (b : Based Q i X) : Represents i X (b.atPath i (𝟙 i)) := by
  apply Represents.of_weak
  · intro Y y
    choose m hm using fun j => (b.data j (Y.ob j)).surjective (next Q i Y y j)
    have hx j p : H 0 (m j) (b.atPath j p) = next Q i Y y j p := congrFun (hm j) p
    obtain ⟨f,h⟩ := Q.full (X := X) (Y := Y) m (by
      intro j k e
      refine (b.data _ _).injective (funext fun p => ?_)
      rw [H_comp,H_comp,LinearMap.comp_apply,LinearMap.comp_apply,b.follow,
          hx,hx]
      rfl)
    refine ⟨f, ?_⟩
    rw [h,hx]
    rfl

  · intro f h
    apply isIso_of_atV
    intro j
    have : atV f j = 𝟙 _ := by
      apply (b.data j _).injective
      dsimp only
      rw [H_id]
      exact funext <| Quiver.Path.rec
        (motive := fun (k : V Q) p => H 0 (atV f k) (b.atPath k p) = b.atPath k p)
        h (fun {k l} p e ih => by
          change H 0 (atV f l) (b.atPath l (p ≫ step Q e)) = b.atPath l (p ≫ step Q e)
          rw [← b.follow e, ← LinearMap.comp_apply,← H_comp,
              atV_naturality,H_comp,LinearMap.comp_apply,ih])
    rw [this]
    infer_instance


def cls {j : Cat Q} (p : i ⟶ j) : ((Free Q).hom ⟨i⟩ ⟨j⟩).H 0 :=
  lin.extZero (Linearization (Cat Q)) ⟨i⟩ ⟨j⟩ (Linearization.gen p)

theorem cls_data (j : Cat Q) (Y : vec.Obj) :
    Function.Bijective (fun f : Quiver.Hom (V := vec.Obj) ((Free Q).hom ⟨i⟩ ⟨j⟩) Y =>
      fun p => H 0 f (cls Q i p)) := by
  let x : Linearization (Cat Q) := ⟨i⟩
  let y : Linearization (Cat Q) := ⟨j⟩
  let b : Module.Basis (i ⟶ j) ℚ (x ⟶ y) := Finsupp.basisSingleOne
  have h := (lin.pure x y).hom (b.map (lin.extZero _ x y)) Y
  simp only [Module.Basis.map_apply,b] at h
  exact h

open DGCat

theorem cls_letter {j k : Cat Q} (e : Q.edge j k) (p : i ⟶ j) :
    H 0 (((Free Q).represented ⟨i⟩).h.map ((Free Q).π (letter Q e)))
      (cls Q i p) = cls Q i (p ≫ step Q e) := by
  have h := Linearization.mul_gen p (step Q e)
  exact congrArg (lin.extZero (Linearization (Cat Q)) ⟨i⟩ ⟨k⟩) h


lemma y_arm {j k : Cat Q} (e : Q.edge j k) :
    (((edgeMap Q).pull vec).obj (((Free Q).represented ⟨i⟩).enh)).arm (Q.arrow_gen e) =
      ((Free Q).represented ⟨i⟩).h.map ((Free Q).π (letter Q e)) := by
  apply congrArg vec.π
  apply Subtype.ext
  change (((edgeMap Q).pull vec).obj (((Free Q).represented ⟨i⟩).enh)).on (Q.gen e) =
    ((Free Q).represented ⟨i⟩).map (letter Q e).1
  erw [Shape.Hom.pull_on,Strict.enh_on,edgeMap_gen,DGCat.eta_single]

def y_based : Based Q i (((edgeMap Q).pull vec).obj (((Free Q).represented ⟨i⟩).enh)) where
  atPath _ := cls Q i
  data := cls_data Q i
  follow e p := by
    rw [y_arm]
    exact cls_letter Q i e p

theorem pull : RepPull (edgeMap Q) := fun i =>
  ⟨_,_,(Free Q).y_rep ⟨i⟩,basis_rep Q i (y_based Q i)⟩


/-- For any quiver, restriction from the path-linearization definition
of coherent diagrams to our free quiver shape definition
is a quasi-equivalence. -/
theorem equivalence (D : DGCat.{0}) [Stable D] :
    ((edgeMap Q).pull D).QEquiv :=
  criterion (pull Q) (builds_covers (edgeMap Q) (fun j => ⟨j.1,⟨.refl _⟩⟩)) D

end Walk

end Gloss
end OAI.NumberTheory.Langlands.DG
