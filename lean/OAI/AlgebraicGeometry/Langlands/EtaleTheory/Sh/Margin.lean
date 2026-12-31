module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Focus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Boundary support on finitely many sections
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function

namespace Sh

variable {X Y : Spc} {A B : Sh etale X}

lemma SES.of_surj {b : A.Hom B} (s : b.Surjective) : SES b.ker.ι b :=
  fun q => ⟨b.ker.injective q,fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩,
    by rintro ⟨⟨_,h⟩,rfl⟩; exact h⟩,s q⟩

/-- Supported on a finite union of section images. -/
def Margin (A : Sh etale X) (f : X ⟶ Y) : Prop :=
  ∃ s : Finset (Y ⟶ X), (∀ i ∈ s, i ≫ f = 𝟙 _) ∧
  ∀ p : etale.Pt X, (¬ ∃ i ∈ s, p.loc ∈ Set.range (ptMap i)) → Subsingleton (A.pt p)

variable {f : X ⟶ Y}

lemma margin_of {I : Type*} [Finite I] (i : I → (Y ⟶ X)) (e : ∀ t, i t ≫ f = 𝟙 _)
    (h : ∀ p : etale.Pt X, (¬ ∃ t, p.loc ∈ Set.range (ptMap (i t))) → Subsingleton (A.pt p)) :
    A.Margin f := by
  classical
  let := Fintype.ofFinite I
  refine ⟨Finset.univ.image i, ?_, ?_⟩
  · simpa
  · simpa using h

lemma Margin.sub (h : A.Margin f) (b : B.Hom A) (inj : b.Injective) : B.Margin f := by
  obtain ⟨s,e,g⟩ := h
  exact ⟨s,e,fun p hp => have := g p hp; (inj p).subsingleton⟩

private theorem Margin.induction (h : A.Margin f) (hf : Separated f)
    (P : Sh etale X → Prop)
    (blank : ∀ B : Sh etale X, B.Blank → P B)
    (mask : ∀ (B : Sh etale X) (i : Y ⟶ X), i ≫ f = 𝟙 _ →
      P (B.mask i).ker.obj → P B) :
    P A := by
  classical
  obtain ⟨s,e,g⟩ := h
  induction s using Finset.induction_on generalizing A with
  | empty => exact blank _ (fun p => g p (by simp))
  | @insert i s _ ih =>
    have ei := e i (Finset.mem_insert_self ..)
    refine mask A i ei (ih (fun j hj => e j (Finset.mem_insert_of_mem hj)) ?_)
    intro p hp
    by_cases hp' : p.loc ∈ Set.range (ptMap i)
    · obtain ⟨q,rfl⟩ := etale.lift_integral (closed_section hf ei).finiteMap.integralMap p hp'
      constructor
      rintro ⟨x,hx⟩ ⟨y,hy⟩
      exact Subtype.ext (A.mask_inj i q ((show (A.mask i).pt _ x = 0 from hx).trans (Eq.symm hy)))
    have := g p (by
      rintro ⟨j,hj,k⟩
      rcases Finset.mem_insert.mp hj with rfl|g
      · exact hp' k
      · exact hp ⟨j,g,k⟩)
    exact ((A.mask i).ker.injective p).subsingleton

variable [IsScheme X] [IsScheme Y] [IntegralBC]

lemma Margin.vanish (h : A.Margin f) (hf : Separated f) (i : ℕ) :
    (A.image f (i+1)).Blank := by
  refine h.induction hf (fun B => (B.image f (i+1)).Blank) (fun _ b => b.image _ _) ?_
  intro B j e k p
  have hj := closed_section hf e
  refine ((SES.of_surj (mask_surj hj B)).image_exact_middle f (i+1)).small p (k p) ?_
  have := IntegralBC.higher ((show ClosedImm (j ≫ f) by rw [e]; exact .of_isIso _)
    |>.finiteMap.integralMap) (B.pull j) i p
  exact ((IntegralBC.acyclic hj.finiteMap.integralMap
    (B.pull j)).composeImage f (i+1) p).injective.subsingleton

lemma Margin.beam [Concrete] (h : A.Margin f) (hf : Separated f)
    (a : A.Constructible) : A.Beam f 0 := by
  rintro (_|i)
  · refine ⟨?_,by simp⟩
    refine h.induction hf (fun B => B.Constructible → (B.image f 0).Constructible)
      (fun _ b _ => (b.image f 0).lisse.constructible) ?_ a
    intro B j e k b
    have hj := closed_section hf e
    refine ((SES.of_surj (mask_surj hj B)).image_exact_middle f 0).constructible
      (k (b.sub _ (B.mask j).ker.injective)) ?_
    have t : ((B.pull j).image (j ≫ f) 0).Constructible := by
      rw [e]
      refine (b.pull j).sub ((B.pull j).review (𝟙 _)) (fun p =>
        (IntegralBC.review_closed (.of_isIso (𝟙 Y)) _ p).injective)
    exact t.sub _ (fun p => ((IntegralBC.acyclic hj.finiteMap.integralMap
      (B.pull j)).composeImage f 0 p).injective)
  · exact (h.vanish hf i).clear

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
