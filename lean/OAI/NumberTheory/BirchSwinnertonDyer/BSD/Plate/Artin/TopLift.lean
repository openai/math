module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.TotalDia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Bundle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy

/-!
# Lifting over topological families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Common Sing CategoryTheory Function
open scoped Analytic

variable {R B C : Type} [CommRing R] [TopologicalSpace B] [TopologicalSpace C]
  {M : Type} [AddCommGroup M]
  {r : R →+* ℂ}

private def read (M : Type) [AddCommGroup M]
    (σ : Param R B) (b : B) (h : r = σ b) :=
  (Sing M).nat (QP.ptIncl' σ b h)

private def changeBase (M : Type) [AddCommGroup M] (σ : Param R B)
    (g : C → B) (hg : Continuous g) :=
  (Sing M).nat (QP.pullTotal σ g hg)

private lemma sq (M : Type) [AddCommGroup M] (σ : Param R B)
    (g : C → B) (hg : Continuous g)
    (b : B) (c : C) (e : g c = b) (h : r = σ b) (h' : r = σ (g c))
    (X : QP R) (a) :
    (read M (σ.pull g hg) c h').app X ((changeBase M σ g hg).app X a) =
      (read M σ b h).app X a := by
  subst b
  exact ((Sing M).pull_comp ((QP.ptIncl' (σ.pull g hg) c h').app X)
    ((QP.pullTotal σ g hg).app X) a).symm

private lemma surj (M : Type) [AddCommGroup M] (σ : Param R B)
    (b : B) (h : r = σ b) (X : QP R) :
    Surjective ((read M σ b h).app X) := by
  subst r
  rw [read,QP.ptIncl'_rfl]
  exact pull_surjective (X.space.isEmbedding_incl σ b).continuous M
    (X.space.isEmbedding_incl σ b).injective

private lemma zero_iff (σ : Param R B) (b : B) (h : r = σ b) (X : QP R)
    (a : Co (X.space.total σ) M) :
    (read M σ b h).app X a = 0 ↔ res (X.space.projTotal σ ⁻¹' {b}) M a = 0 := by
  subst r
  rw [read,QP.ptIncl'_rfl]
  let e := X.space.inclHomeo σ b
  have inject : Injective (pull e.continuous M) := by
    apply LeftInverse.injective (g := pull e.symm.continuous M)
    intro x
    rw [pull_pull]
    rw [pull_congr (e.continuous.comp e.symm.continuous) continuous_id _ e.apply_symm_apply,pull_id]
    rfl
  rw [← inject.eq_iff,map_zero]
  exact iff_of_eq (congrArg (· = 0) (pull_pull e.continuous continuous_subtype_val a).symm)

private lemma nice (h : Nice B) (σ : Param R B) (X : QP R) :
    Nice (X.space.total σ) := by
  obtain ⟨_,_,_⟩ := h
  exact ⟨inferInstance,inferInstance,inferInstance⟩

private lemma finite_fiber (M : Type) [AddCommGroup M] (σ : Param R B)
    (X : QP R) (hf : ∀ r, Finite (Betti (X.pt r) M)) (b : B) :
    Finite (Betti (X.space.projTotal σ ⁻¹' {b}) M) := by
  have : Finite (Betti (X.space.pt (σ b)) M) := hf _
  exact Finite.of_injective _ (pull_qi_homeomorph (X.space.inclHomeo σ b) M).1

/-- Pointed stage over a fixed parameter. -/
private structure Stage (b : B) where
  C : Type
  [top : TopologicalSpace C]
  q : C → B
  cov : IsFiniteCover q
  c : C
  over : q c = b

attribute [instance] Stage.top

variable {D : Dia (QP R)}

/-- A fiber class comes from total cohomology after a pointed finite cover. -/
theorem topLift (hw : D.Woven)
    (fin : ∀ i r, Finite (Betti ((D.X i).pt r) M))
    (h : Erases B) (σ : Param R B) (b : B) (hb : r = σ b)
    (x : (D.pt r).B M) :
    ∃ (C : Type) (_ : TopologicalSpace C) (q : C → B) (hq : IsFiniteCover q)
      (c : C) (e : r = σ (q c))
      (y : _), q c = b ∧ (D.ptIncl' (σ.pull q hq.continuous) c e).B M y = x := by
  have ee (j : Stage b) : r = σ (j.q j.c) := hb.trans (congrArg σ j.over.symm)
  let τ (j : Stage b) := σ.pull j.q j.cov.continuous
  let T j := (Sing M).pre (QP.totalFunctor (τ j))
  let U := (Sing M).pre (QP.ptFunctor r)
  let f (j) : (T j).Hom U := read M (τ j) j.c (ee j)
  suffices ∃ j y, (f j).ev D y = x by
    obtain ⟨j,y,hy⟩ := this
    exact ⟨_,_,j.q,j.cov,j.c,(ee j),y,j.over,hy⟩
  refine efface D T U f ⟨B,id,idCover _,b,rfl⟩ (fun _ => surj _ _ _ _ _) ?_ x
  intro j i a ha
  have hj := h.pull j.cov
  obtain ⟨_,_,_⟩ := hj.nice
  let X := D.X i
  have hp := hw.fibered (τ j) i
  obtain ⟨Y,_,q,c,hq,e,kill⟩ := bundle hj (nice hj.nice (τ j) X) hp
    (finite_fiber M _ _ (fin i)) j.c a
    ⟨ha.1,(zero_iff (τ j) _ (ee j) _ _).mp ha.2⟩
  have := h.nice.lc
  let k : Stage b :=
    ⟨Y,j.q ∘ q, j.cov.comp hq, c, (congrArg j.q e).trans j.over⟩
  refine ⟨k,changeBase M (τ j) q hq.continuous,
    sq M (τ j) q hq.continuous j.c c e (ee j) (ee k),?_⟩
  have hn := hj.nice.pull hq
  obtain ⟨z,hz,hz0⟩ := kill (nice hn ((τ j).pull q _) X) (hp.pull q hq.continuous)
    (X.space.continuous_pullTotal _ _ _) rfl
  exact ⟨z,hz,(zero_iff (τ k) k.c (ee k) X z).mpr hz0⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
