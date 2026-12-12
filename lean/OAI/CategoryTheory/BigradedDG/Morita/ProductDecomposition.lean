import OAI.CategoryTheory.BigradedDG.Morita.GradedRestriction
import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions

/-!
Decomposition of tensor factors and reflection of diagonal retracts.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG Function

section Binary
variable {S T U : BundledCategory}

theorem Orthogonal.reflect {f : S ⥤ₕ T} (ff : f.underlying.FullyFaithful)
    {x y : S} (h : T.Orthogonal (f.obj x) (f.obj y)) : S.Orthogonal x y :=
  ⟨⟨fun _ _ => (ff _ _).1 (h.1.allEq _ _)⟩, ⟨fun _ _ => (ff _ _).1 (h.2.allEq _ _)⟩⟩

theorem Orthogonal.send {f : S ⥤ₕ T} (ff : f.underlying.FullyFaithful)
    {x y : S} (h : S.Orthogonal x y) : T.Orthogonal (f.obj x) (f.obj y) :=
  ⟨⟨by
      rintro a b
      obtain ⟨a, rfl⟩ := (ff _ _).2 a
      obtain ⟨b, rfl⟩ := (ff _ _).2 b
      rw [h.1.allEq a b]⟩,⟨by
      rintro a b
      obtain ⟨a, rfl⟩ := (ff _ _).2 a
      obtain ⟨b, rfl⟩ := (ff _ _).2 b
      rw [h.2.allEq a b]⟩⟩

private theorem tensor_sub {X Y : Cochain}
    (h : Subsingleton (Cohomology X) ∨ Subsingleton (Cohomology Y)) :
    Subsingleton (Cohomology (tensor X Y)) := by

  suffices e : ∀ z : Cohomology (tensor X Y), z = 0 from ⟨fun a b => (e a).trans (e b).symm⟩
  intro z
  induction z using Kunneth.induction with
  | zero => rfl
  | add _ _ ex ey => rw [ex,ey,zero_add]
  | outer x y =>
    rcases h with h|h
    · rw [h.allEq x 0, map_zero, LinearMap.zero_apply]
    · rw [h.allEq y 0, map_zero]

theorem orthogonal_tensorProduct {x x' : S} {y y' : T} (h : S.Orthogonal x x' ∨ T.Orthogonal y y') :
    (S.tensorProduct T).Orthogonal (x, y) (x', y') :=
  ⟨tensor_sub (h.imp And.left And.left), tensor_sub (h.imp And.right And.right)⟩

end Binary

variable {ι : Type} {S : ι → BundledCategory} {U : BundledCategory}

structure ProductDecomposition (ear : ∀ i, U → S i) : Prop where
  onto (xs : ∀ i, S i) : ∃ a, ∀ i, ear i a = xs i
  isomorphic {a b} : (∀ i, (S i).Isomorphic (ear i a) (ear i b)) → U.Isomorphic a b
  orthogonal {a b} (i) : (S i).Orthogonal (ear i a) (ear i b) → U.Orthogonal a b
  diagonalGenerated {a} {p : ∀ i, S i → Prop} :
    (∀ i, (S i).DiagonalGenerated (ear i a) (p i)) → U.DiagonalGenerated a (fun b => ∀ i, p i (ear i b))
  builtFrom {a} {p : ∀ i, S i → Prop} :
    (∀ i, (S i).BuiltFrom (p i) (ear i a)) → U.BuiltFrom (fun b => ∀ i, p i (ear i b)) a

namespace ProductDecomposition

variable {ear : ∀ i, U → S i}

theorem empty [IsEmpty ι] (a : U) (h : Subsingleton U.Obj) : ProductDecomposition ear where
  onto _ := ⟨a, fun i => isEmptyElim i⟩
  isomorphic {b c} _ := h.allEq b c ▸ .refl _ _
  orthogonal i := isEmptyElim i
  diagonalGenerated _ := .of (fun i => isEmptyElim i)
  builtFrom _ := .of (fun i => isEmptyElim i)

theorem head (i : ι) {W : BundledCategory}
    {rest : ∀ j : {j // j ≠ i}, W → S j}
    (k : ProductDecomposition rest)
    (f : U ⥤ₕ ((S i).tensorProduct W)) (ff : f.underlying.FullyFaithful) (onto : Surjective f.obj)
    (hd : ∀ a, ear i a = (f.obj a).1)
    (tl : ∀ a (j : {j // j ≠ i}), ear j.val a = rest j (f.obj a).2) : ProductDecomposition ear := by
  have all (p : ∀ j, S j → Prop) (a) :
      (∀ j, p j (ear j a)) ↔
      p i (f.obj a).1 ∧ ∀ j, p j.val (rest j (f.obj a).2) := by
    refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
    · rw [← hd]; apply h
    · intro j; rw [← tl]; apply h
    · intro h j
      by_cases e : j = i
      · subst j; rw [hd]; exact h.1
      · rw [tl a ⟨j, e⟩]; exact h.2 ⟨j, e⟩
  constructor
  · intro xs
    obtain ⟨w, hw⟩ := k.onto (fun j => xs j)
    obtain ⟨a, ha⟩ := onto (xs i, w)
    refine ⟨a, (all (fun j x => x = xs j) a).mpr ?_⟩
    rw [ha]
    exact ⟨rfl, hw⟩

  · intro a b h
    apply Isomorphic.lift (F := f) ff
    refine ⟨CohomologyIso.tensor ?_ ?_⟩
    · rw [← hd, ← hd]; exact (h _).some
    · exact (k.isomorphic (fun j => by rw [← tl, ← tl]; apply h)).some
  · intro a b j h
    apply Orthogonal.reflect (f := f) ff
    apply orthogonal_tensorProduct
    by_cases e : j = i
    · subst j; left; rw [← hd, ← hd]; exact h
    · right; apply k.orthogonal ⟨j, e⟩
      rw [← tl, ← tl]; exact h
  · intro a p h
    have l : (S i).DiagonalGenerated (f.obj a).1 (p i) := by rw [← hd]; apply h
    have r : W.DiagonalGenerated (f.obj a).2 (fun b => ∀ j, p j.val (rest j b)) :=
      k.diagonalGenerated (p := fun j => p j) (fun j => by rw [← tl]; apply h)
    apply (DiagonalGenerated.map_iff f ff).mp
    apply (l.map (((S i).tensorProduct W).identity.left (f.obj a).2)).trans
    rintro _ ⟨x, hx, rfl⟩
    apply r.map_to (((S i).tensorProduct W).identity.right x)
    intro y hy
    obtain ⟨u, hu⟩ := onto (x, y)
    exact ⟨u, (all p u).mpr (by rw [hu]; exact ⟨hx, hy⟩), hu.symm⟩
  · intro a p h
    have l : (S i).BuiltFrom (p i) (f.obj a).1 := by rw [← hd]; apply h
    have r : W.BuiltFrom (fun b => ∀ j, p j.val (rest j b)) (f.obj a).2 :=
      k.builtFrom (p := fun j => p j) (fun j => by rw [← tl]; apply h)
    apply (BuiltFrom.map_iff f ff).mp

    apply l.map (((S i).tensorProduct W).identity.left (f.obj a).2)
    intro x hx
    apply r.map (((S i).tensorProduct W).identity.right x)
    intro y hy
    obtain ⟨u, hu⟩ := onto (x, y)
    exact .of ⟨u, (all p u).mpr (by rw [hu]; exact ⟨hx, hy⟩), hu⟩

theorem generates {Xi : ι → Type*}
    (k : ProductDecomposition ear) (g : ∀ i, Xi i → S i) (gen : ∀ i, (S i).Generates (g i))
    (put : (∀ i, Xi i) → U)
    (comp : ∀ xs i, (S i).Isomorphic (ear i (put xs)) (g i (xs i))) :
    U.Generates put := by
  rw [generates_iff]
  intro a
  apply (k.builtFrom (fun i => (gen i).builtFrom (ear i a))).bind
  intro b h
  choose xs e using h
  exact (.isomorphic (.of ⟨xs, rfl⟩)
    (k.isomorphic (fun i => (e i).symm ▸ comp xs i)))

theorem diagonalRetract (k : ProductDecomposition ear) {a b}
    (v : ∀ i, (S i).DiagonalRetract (ear i a) (ear i b)) :
    U.DiagonalRetract a b :=
  (k.diagonalGenerated (fun i => (v i).diagonalGenerated)).diagonalRetract fun _ e =>
    (k.isomorphic (fun i => by rw [e]; exact .refl _ _)).diagonalRetract

end ProductDecomposition

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
