module

public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.SpacePullback

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.Rose
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span

/-! Standard blowup square. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model

open CategoryTheory NumberTheory.Langlands.AG Space QC


variable (K : Type) [Field K] (d : ℕ)

abbrev Y := AffSpace (spec K) (Fin d)
abbrev base : Y K d ⟶ spec K := AffSpace.π _ _
abbrev c : free (Y K d) (Fin d) ⟶ QC.unit (Y K d) := freeLift (AffSpace.coord _)
abbrev B := Rose (c K d)
abbrev ambient := ProjSpace (Y K d) (Fin d)
abbrev E := ProjSpace (spec K) (Fin d)

abbrev touch : B K d ⟶ ambient K d := Rose.ι (c K d)
abbrev π : B K d ⟶ Y K d := Rose.π (c K d)
abbrev p : E K d ⟶ spec K := ProjSpace.π _ _
abbrev stamp := Rose.stamp (c K d)
abbrev center := imageIdeal (c K d)
abbrev i : spec K ⟶ Y K d := AffSpace.lift (𝟙 _) (fun _ => 0)


variable {A : CommAlgCat.{0} ℤ}

lemma val_i (x : (spec K).obj A) : (center K d).val ((i K d).app x) = ⊥ :=
  (QIdeal.val_span ..).trans (bot_unique (Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact rfl)))

def toAmbient : E K d ⟶ ambient K d where
  app x := ⟨(i K d).app x.base,x.pt⟩
  naturality φ x := by
    exact congrArg (fun y => (Grass.Point.mk (M:=free (Y K d) _) y
      (((E K d).map φ x).pt) : (ambient K d).obj _)) ((i K d).naturality φ x.base)

def j : E K d ⟶ B K d :=
  Subsp.lift _ (toAmbient K d) (fun x => (Rose.mem ..).mpr (fun r _ =>
    show ((c K d).app _ r : _) ∈ (⊥ : Ideal _) by
      rw [← val_i K d x.base]
      exact ⟨_,rfl⟩))

lemma o1 : (stamp K d).L.pull (j K d) = ProjSpace.O1 _ _ := rfl

lemma pb : IsPullback (j K d) (p K d) (π K d) (i K d) := by
  refine isPullback_of_app rfl ?_ ?_
  · rintro A ⟨x,r⟩ ⟨y,t⟩ e h
    obtain rfl : x = y := h
    exact congrArg (Grass.Point.mk x)
      (eq_of_heq (Grass.Point.mk.inj (congrArg Subtype.val e)).2)
  · rintro A ⟨⟨x,r⟩,h⟩ y e
    obtain rfl : x = (i K d).app y := e
    exact ⟨⟨y,r⟩,rfl,rfl⟩

lemma defines : (center K d).Defines (i K d) := by
  constructor
  · rw [Space.mono_iff_injective]; exact fun A _ _ e => congrArg Prod.fst e
  · intro A x
    refine ⟨by rintro ⟨y,rfl⟩; exact val_i ..,fun e => ⟨x.1,Prod.ext rfl (funext fun k => ?_)⟩⟩
    have h : x.2 k ∈ (center K d).val x := QIdeal.mem_span _ x k
    rw [e] at h
    exact Eq.symm h

lemma exceptional : (stamp K d).ideal.Defines (j K d) := by
  rw [Rose.ideal_stamp]
  exact (defines K d).pull (pb K d).flip

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model
