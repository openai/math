module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.RealizationMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CountFT.CountFT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable

/-!
# Countability up to isomorphism

Over ℚ, schemes of finite type fall into countably many isomorphism
classes; and morphisms between any two also form a countable set.
(Using universes as in our definitions of finite type group schemes.)
Thus the same goes for group schemes of finite type.

See CountFT for the statement on schemes. Here we deduce the statement
on group schemes, using countability of multiplication maps to compare
the group structures.

Thus realized coefficients for 1-motives (on semiabelian varieties)
are countable up to isomorphism. We needn't count logarithm choices:
the coefficients for two choices are canonically isomorphic anyway.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

universe u

namespace CountFT

variable {X Y : Scheme.{0}}

private lemma base_unique (f g : X ⟶ Spec (.of ℚ)) : f = g := by
  apply AffineDensity.ext
  intro R x
  rw [← spMap_spPreimage (x ≫ f), ← spMap_spPreimage (x ≫ g)]
  exact congrArg spMap (Subsingleton.elim _ _)

variable {G H K : GS ℚ}

private lemma space_iso (e : G.scheme.left ≅ H.scheme.left) : Nonempty (G.space ≅ H.space) :=
  ⟨(Sch.toOver ℚ).preimageIso (Over.isoMk e (base_unique _ _))⟩

private lemma ft (G : GS ℚ) [G.FiniteType] : FiniteTypeQ G.scheme.left :=
  ⟨G.scheme.hom, inferInstance, inferInstance⟩

private lemma space_countable [G.FiniteType] [H.FiniteType] : Countable (G.space ⟶ H.space) := by
  have := countable_hom (ft G) (ft H)
  apply Function.Injective.countable (f := fun f ↦ f.scheme.left)
  intro f g h
  apply (Sch.toOver ℚ).map_injective
  ext1
  exact h

public theorem points_countable (G : GS ℚ) [G.FiniteType] : Countable (G.pts ℚ) := by
  have := countable_hom (X := Spec (.of ℚ)) ⟨𝟙 _,inferInstance,inferInstance⟩ (ft G)
  refine Function.Injective.countable (β := Spec (.of ℚ) ⟶ G.scheme.left)
    (f := fun x ↦ (G.model.equiv _ x).left) ?_
  intro x y h
  apply (G.model.equiv _).injective
  ext1
  exact h

private noncomputable def law (e : G.space ≅ K.space) :
    (K.prod K).space ⟶ K.space :=
  Sch.prodLift ((K.prodFst K).space ≫ e.inv) ((K.prodSnd K).space ≫ e.inv) ≫
    (G.prodFst G + G.prodSnd G).space ≫ e.hom

private lemma transport {A B C : Type} [Add A] [Add B] (e : A ≃ C) (d : B ≃ C)
    (h : ∀ x y, e (e.symm x + e.symm y) = d (d.symm x + d.symm y))
    (x y : A) :
    d.symm (e (x + y)) = d.symm (e x) + d.symm (e y) := by
  apply d.injective
  simpa using h (e x) (e y)

private lemma iso_law (e : G.space ≅ K.space) (d : H.space ≅ K.space)
    (h : law e = law d) : Nonempty (G ≅ H) := by
  let t := e ≪≫ d.symm
  let u : G ⟶ H := ⟨
    fun f ↦ AddMonoidHom.mk' (M := G.pt f) (G := H.pt f) (t.hom.app f)
      (transport (A := G.pt f) (B := H.pt f) (Sch.isoPt e f) (Sch.isoPt d f)
        (fun a b ↦ congr($(h).app f (a,b)))),
    fun i hi x ↦ t.hom.naturality i hi x⟩
  exact ⟨GS.isoOfBijective u (fun f ↦ (Sch.isoPt t f).bijective)⟩

/-- Countable up to isomorphism, group scheme version. -/
public theorem countable_groups {A : Type*} (X : A → GS ℚ) (h : ∀ a, (X a).FiniteType) :
    ∃ S : Set A, S.Countable ∧ ∀ a, ∃ b ∈ S, Nonempty (X a ≅ X b) := by
  let : ∀ a, (X a).FiniteType := h
  obtain ⟨S,hS,hs⟩ := countable_schemes (fun a ↦ (X a).scheme.left) (fun a ↦ ft (X a))
  let B := Σ i : S, ((X i).prod (X i)).space ⟶ (X i).space
  have := hS.to_subtype
  have : ∀ i : S, Countable (((X i).prod (X i)).space ⟶ (X i).space) :=
    fun _ ↦ space_countable
  have H (a : A) :
      ∃ b : B, ∃ e : (X a).space ≅ (X b.1).space, b.2 = law e := by
    obtain ⟨i,hi,⟨f⟩⟩ := hs a
    obtain ⟨e⟩ := space_iso f
    exact ⟨⟨⟨i,hi⟩, law e⟩, e, rfl⟩
  choose c hc using H
  refine by_code c fun a b he ↦ ?_
  have H' := hc a
  rw [he] at H'
  obtain ⟨e,h₁⟩ := H'
  obtain ⟨d,h₂⟩ := hc b
  exact iso_law e d (h₁.symm.trans h₂)

end CountFT

namespace OneMotive

open P4 CountFT

/-- Countability of the realization image up to isomorphism.
Marks and semiabelian varieties defined over ℚ. -/
public theorem cof_countable_semi :
    ∃ S : Set Coeff, S.Countable ∧
      ∀ (Y : GS ℚ) (a : Shape) (M : OneMotive Y a),
        Y.IsSemiAV → ∃ A ∈ S, Nonempty (M.cof ≅ A) := by
  let A := {Y : GS ℚ // Y.IsSemiAV}
  have h (Y : A) : Y.val.IsSemiAV := Y.property
  obtain ⟨S,hS,hs⟩ := countable_groups (fun Y : A ↦ Y.val) (fun _ ↦ inferInstance)
  have := hS.to_subtype
  let B := Σ i : S, Σ a : Shape, a → i.val.val.pts ℚ
  have : ∀ Y : A, Countable (Y.val.pts ℚ) := fun _ ↦ points_countable _
  let c : B → Coeff := fun b ↦ (ofPoints b.2.2).cof
  refine ⟨Set.range c, Set.countable_range _, ?_⟩
  intro Y a M hY
  obtain ⟨Z,hZ,⟨e⟩⟩ := hs ⟨Y,hY⟩
  let f : a → Z.val.pts ℚ := fun i ↦ e.hom.onPts ℚ (M.point i)
  refine ⟨(ofPoints f).cof, ⟨⟨⟨Z,hZ⟩,a,f⟩,rfl⟩,
    ⟨mapIso e 1 1 (one_mul _) (one_mul _) ?_⟩⟩
  rw [isMap_one_iff]
  exact fun _ ↦ rfl

public theorem ImageImpl.cof_countable :
    ∃ S : Set Coeff, S.Countable ∧
      ∀ (Y : GS ℚ) (a : Shape) (M : OneMotive Y a),
        Y.IsSplitSemiAV → ∃ A ∈ S, Nonempty (M.cof ≅ A) := by
  obtain ⟨S,hS,h⟩ := cof_countable_semi
  exact ⟨S,hS,fun Y a M _ ↦ h Y a M inferInstance⟩

end OneMotive
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
