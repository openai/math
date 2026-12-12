module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Tests
public import OAI.AlgebraicGeometry.ZilberPink.AG.HolExtend

/-!
# Interpolating from sparse samples

If samples in X×Y over each parameter t determine a graph by Zariski
closure, sparse samples imply that the resulting graph is sparse.
Use countably many finite recipes for closure, and require unique
evaluation of each recipe.

This will turn fiberwise algebraicity into global algebraicity.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set
open _root_.AlgebraicGeometry Analytic

variable {X Y T : Type} [Var X] [Var Y] [Var T]

def UniqueAbove (S : Set (X × Y)) (x : X) (y : Y) : Prop :=
  (x,y) ∈ S ∧ ∀ y', (x,y') ∈ S → y' = y

private lemma sparse_unique {S : T → Set (X × Y)}
    (h : ZK {p : T × X × Y | p.2 ∈ S p.1}) :
    Sparse (fun p : T × X => UniqueAbove (S p.1) p.2) := by
  refine Sparse.of_thin ?_ (fun _ => Set.Subsingleton.finite (fun _ ha _ hb => hb.2 _ ha.1))
  unfold UniqueAbove
  rw [ofPred_and]
  apply ZK.inter
  · exact h.preimage
      ((morph_fst.comp morph_fst).prodMk ((morph_snd.comp morph_fst).prodMk morph_snd))
  apply zk_all
  exact zk_imp (h.preimage
    (((morph_fst.comp morph_fst).comp morph_fst).prodMk
      (((morph_snd.comp morph_fst).comp morph_fst).prodMk morph_snd)))
    (zc_eq morph_snd (morph_snd.comp morph_fst)).zk

lemma Sparse.interpolate {S : T → Set (X × Y)} (h : Sparse (fun t z => z ∈ S t)) :
    Sparse (fun p : T × X => UniqueAbove (zcl (S p.1)) p.2) := by
  obtain ⟨ι,hι,F,hf⟩ := ClosureTest.exists_separating (X × Y)
  let recipe (J : Finset ι) (n : ℕ) (f : Fin n → X × Y) :=
    {z | ∀ i ∈ J, z ∈ (F i).hull (range f)}
  have hs : Sparse (fun (p : T × X) (y : Y) =>
      ∃ J n f, (∀ j, f j ∈ S p.1) ∧ UniqueAbove (recipe J n f) p.2 y) := by
    refine Sparse.any fun J => Sparse.any fun n => ?_
    have hu : ZK {z : (Fin n → X × Y) × X × Y | z.2 ∈ recipe J n z.1} := by
      have hu' : ZK (⋂ i : J,
          {z : (Fin n → X × Y) × X × Y | z.2 ∈ (F i).hull (range z.1)}) :=
        zk_iInter (fun i => (F i).zk_hull _)
      convert hu' using 1
      ext
      simp [recipe]
    exact ((h.pull morph_fst).tuple (Fin n)).bind
      ((sparse_unique hu).pull (morph_snd.prodMk (morph_snd.comp morph_fst)))
  refine hs.mono fun p y hy => ?_
  obtain ⟨J,n,f,h,e⟩ := ClosureTest.finite_recipe hf (S p.1)
  rw [e] at hy
  exact ⟨J,n,f,h,hy⟩

lemma Sparse.morph {P : X → Y → Prop} (hp : Sparse P)
    (hs : Smooth (model X).π) {f : X → Y} (hf : ∀ x, HolAt f x)
    (h : ∀ x, P x (f x)) :
    Morph f := by
  obtain ⟨ι,hι,r,hr,he⟩ := hp
  exact morph_of_hol_countable hs hf r (fun i => (hr i).zk)
    (fun i x => ((hr i).finite x).countable) (fun x => he x _ (h x))

lemma morph_interpolate {S : T → Set (X × Y)} (h : Sparse (fun t z => z ∈ S t))
    {A : Type} [Var A] (hs : Smooth (model A).π)
    {i : A → X} (hi : Morph i) {p : A → T} (hp : Morph p)
    {f : A → Y} (hf : ∀ x, HolAt f x)
    (hu : ∀ a, UniqueAbove (zcl (S (p a))) (i a) (f a)) :
    Morph f :=
  (h.interpolate.pull (hp.prodMk hi)).morph hs hf hu

end OAI.AlgebraicGeometry.ZilberPink.AG
