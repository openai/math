module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolve.Rose
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-! Base change for Roses before reduction. -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolve

open CategoryTheory NumberTheory.Langlands.AG Space QC

variable {k : Type} [CommRing k] {X Y : Space k} {M : QC X}

lemma transplant (c : M ⟶ unit X) (f : Y ⟶ X) :
    let b := (pull f).map c
    ∃ t, IsPullback t (Rose.π b) (Rose.π c) f ∧
      ((Rose.stamp c).L.pull t = (Rose.stamp b).L) := by
  intro b
  let t := (Rose.locus c).lift (Rose.ι b ≫ Grass.pullback f M 1) (fun x =>
    (Rose.mem ..).mpr ((Rose.mem ..).mp x.2))
  refine ⟨t,isPullback_of_app rfl ?_ ?_,rfl⟩
  · rintro A ⟨⟨y,a⟩,ha⟩ ⟨⟨z,b⟩,hb⟩ e g
    obtain rfl : y = z := g
    cases e; rfl
  · rintro A ⟨⟨x,a⟩,ha⟩ y e
    obtain rfl : x = f.app y := e
    exact ⟨⟨⟨y,a⟩, (Rose.mem ..).mpr ((Rose.mem ..).mp ha)⟩,rfl,rfl⟩

lemma sprout {A : CommAlgCat.{0} k} {N P : QC (Spec A)} (b : N ⟶ unit (Spec A))
    (c : P ⟶ unit (Spec A)) (h : imageIdeal b = imageIdeal c)
    (i : Function.Injective (c.app (𝟙 A))) :
    ∃ p, Surjective p ∧ p ≫ c = b := by
  have e : (b.appL (𝟙 A)).range = (c.appL (𝟙 A)).range :=
    congrArg (fun I => I.val (𝟙 A)) h
  choose q w using fun x =>
    (e.le (LinearMap.mem_range_self (b.appL (𝟙 A)) x) :
      ∃ y, c.appL (𝟙 A) y = b.appL (𝟙 A) x)
  have j : Function.Injective (c.appL (𝟙 A)) := i
  let t : _ →ₗ[A] _ :=
    { toFun := q
      map_add' := fun _ _ => j (by rw [map_add,w,w,w,map_add])
      map_smul' := fun _ _ => j (by rw [w,map_smul,map_smul,w]; rfl) }
  refine ⟨specHom t, ?_, spec_hom_ext fun x => by erw [QC.comp_app,specHom_app]; exact w _⟩
  intro B y m
  change m ∈ ((specHom t).appL y).range
  induction m using (P.specMap_isBC y).inductionOn with
  | mem x =>
    obtain ⟨z,hz⟩ := e.ge (LinearMap.mem_range_self _ x)
    exact ⟨_, (specHom_specMap t y z).trans (congrArg _ (j ((w z).trans hz)))⟩
  | add => exact add_mem ‹_› ‹_›
  | smul => exact Submodule.smul_mem _ _ ‹_›

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolve
