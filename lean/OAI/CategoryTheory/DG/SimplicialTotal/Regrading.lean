import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import OAI.CategoryTheory.DG.Chains.Cofibrations

/-!
We place the nth term of a nonnegatively indexed chain complex in bidegree (−n,0).
-/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

abbrev NatChainComplex := ChainComplex Vect ℕ

def weight (n : ℕ) : Degree := (-(n : ℤ), 0)

lemma weight_succ (n) : weight (n+1) + step = weight n := by
  ext <;> simp [weight, step]

lemma weight_add (i j) : weight (i+j) = weight i + weight j := by
  ext <;> simp [weight]
  omega

lemma weight_injective : Function.Injective weight := by
  intro i j h
  simpa [weight] using h

namespace Regrade

open scoped DirectSum
variable {X Y : NatChainComplex}

abbrev V (X : NatChainComplex) := ⨁ n : ℕ, X.X n

def ι (X : NatChainComplex) (i : ℕ) : X.X i →ₗ[ℂ] V X :=
  DirectSum.lof ℂ _ (fun i => X.X i) i

def π (a : Degree) : V X →ₗ[ℂ] V X :=
  DirectSum.toModule ℂ _ _ fun i => if a = weight i then ι X i else 0

lemma π_ι (a i) (x : X.X i) :
    π a (ι _ _ x) = if a = weight i then ι X i x else 0 := by
  rw [π, ι, DirectSum.toModule_lof]
  split <;> rfl

@[elab_as_elim]
lemma induction {p : V X → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (gen : ∀ i x, p (ι X i x)) (x) : p x :=
  DirectSum.induction_on x zero gen add

def levels (X : NatChainComplex) : Grading ℂ (V X) where
  proj := π
  proj_idempotent a x := by
    induction x using induction with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | gen i x => rw [π_ι]; split <;> simp [π_ι, *]
  proj_orthogonal a b x h := by
    induction x using induction with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | gen i x =>
      rw [π_ι]
      split
      · subst b; rw [π_ι, ite_eq_right h]
      · simp
  spans p a h x := by
    induction x using induction with
    | zero => exact h 0 _ (map_zero _)
    | add x y hx hy => exact a hx hy
    | gen i x => exact h (weight i) _ (by simp [π_ι])

lemma mem (i) (x : X.X i) : ι X i x ∈ (levels X).component (weight i) := by
  rw [Grading.mem_component]
  change π _ _ = _
  rw [π_ι, ite_eq_left rfl]

lemma on_level {p : Degree → V X → Prop} (zero : ∀ i, p i 0)
    (add : ∀ i x y, p i x → p i y → p i (x+y))
    (gen : ∀ n x, p (weight n) (ι X n x))
    {i x} (hx : x ∈ (levels X).component i) : p i x := by

  rw [← (levels X).mem_component.mp hx]; clear hx
  change p _ (π _ _)
  induction x using induction with
  | zero => rw [map_zero]; apply zero
  | add x y hx hy => rw [map_add]; exact add _ _ _ hx hy
  | gen i x =>
    rw [π_ι]
    split
    · subst_vars; apply gen
    · apply zero

def d : V X →ₗ[ℂ] V X :=
  DirectSum.toModule ℂ _ _ fun
    | 0 => 0
    | n+1 => (ι X n).comp (X.d _ _).hom

lemma d_zero (x : X.X 0) :
    Regrade.d (ι X _ x) = 0 := by
  rw [Regrade.d, ι, DirectSum.toModule_lof]; rfl

lemma d_succ (n) (x : X.X (n+1)) :
    Regrade.d (ι X _ x) = ι X n (X.d _ _ x) := by
  rw [Regrade.d, ι, DirectSum.toModule_lof]; rfl

@[implicit_reducible]
def obj (X : NatChainComplex) : Cochain where
  V := V X
  cx := {
    levels X with
    d := Regrade.d
    d_mem i x hx :=
      on_level (p := fun i x => Regrade.d x ∈ (levels X).component (i+step))
        (by simp) (fun _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (by
          rintro (_|n) x
          · rw [d_zero]; exact Submodule.zero_mem _
          · rw [d_succ, weight_succ]; exact mem ..)
        hx
    d_sq x := by
      induction x using induction with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
      | gen i x =>
        match i with
        | 0 => rw [d_zero,map_zero]
        | 1 => rw [d_succ,d_zero]

        | i+2 =>
          rw [d_succ, d_succ, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
          exact map_zero _
    }

def linearMap (f : X ⟶ Y) : V X →ₗ[ℂ] V Y :=
  DirectSum.toModule ℂ _ _ fun i => (ι Y i).comp (f.f i).hom

lemma linearMap_ι (f : X ⟶ Y) (i x) :
    linearMap f (ι X i x) = ι Y i (f.f i x) := by
  rw [linearMap, ι, DirectSum.toModule_lof]; rfl

def map (f : X ⟶ Y) : obj X ⟶ obj Y where
  map := linearMap f
  preservesDegree i x hx :=
    on_level (p := fun i x => linearMap f x ∈ (levels Y).component i)
      (by simp) (fun _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (by intros; rw [linearMap_ι]; exact mem ..) hx
  comm x := by
    change linearMap f (Regrade.d x) = Regrade.d (linearMap f x)
    induction x using induction with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | gen i x =>
      rw [linearMap_ι]
      match i with
      | 0 => rw [d_zero,d_zero,map_zero]
      | n+1 =>
        rw [d_succ, d_succ, linearMap_ι, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply]

lemma map_ι (f : X ⟶ Y) (i x) :
    map f (ι X i x) = ι Y i (f.f i x) := linearMap_ι ..

lemma ext {Z : Cochain} {f g : obj X ⟶ Z}
    (h : ∀ i x, f (ι X i x) = g (ι X i x)) : f = g := by
  apply DFunLike.ext
  intro x
  induction x using induction with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | gen => exact h ..

@[implicit_reducible]
def total : NatChainComplex ⥤ Cochain where
  obj := obj
  map := map
  map_id _ := ext fun i x => by rw [map_ι]; rfl
  map_comp _ _ := ext fun i x => by rw [comp_apply,map_ι,map_ι,map_ι]; rfl

lemma add_app {A B : Vect} (f g : A ⟶ B) (x : A) : (f+g) x = f x + g x := rfl

lemma homotopic {f g : X ⟶ Y} (H : _root_.Homotopy f g) :
    homologySet.map (total.map f) = homologySet.map (total.map g) := by
  let K : V X →ₗ[ℂ] V Y :=
    DirectSum.toModule ℂ _ _ fun i => (ι Y (i+1)).comp (H.hom i (i+1)).hom
  have Ki (i x) : K (ι X i x) = ι Y (i+1) (H.hom i _ x) := by
    unfold K; rw [ι, DirectSum.toModule_lof]; rfl
  have comm (x : V X) : linearMap f x = K (Regrade.d x) + Regrade.d (K x) + linearMap g x := by
    induction x using induction with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
    | gen i x =>
      rw [linearMap_ι, linearMap_ι, Ki, d_succ, H.comm, Homotopy.prevD_chainComplex]
      cases i with
      | zero =>
        rw [d_zero, map_zero, zero_add, Homotopy.dNext_zero_chainComplex,
          zero_add, add_app, map_add]
        rw [zero_add]
        rfl
      | succ i =>
        rw [d_succ, Ki, Homotopy.dNext_succ_chainComplex,
          add_app, add_app, map_add, map_add]
        rfl
  ext x
  obtain ⟨x, hx, rfl⟩ := (obj X).surj x
  change mapH (map f) _ = mapH (map g) _
  rw [mapH_cl, mapH_cl, Cochain.cl_eq]
  refine ⟨K x, ?_⟩
  change Regrade.d x = 0 at hx
  change Regrade.d (K x) = linearMap f x - linearMap g x
  rw [comm x, hx, map_zero, zero_add, add_sub_cancel_right]

end Regrade

end

end OAI.CategoryTheory.DG.SimplicialTotal
