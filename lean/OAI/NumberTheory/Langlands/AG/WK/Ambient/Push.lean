module

public import OAI.NumberTheory.Langlands.AG.WK.Ambient.Cut
public import OAI.NumberTheory.Langlands.AG.EG.EGroupCore
import OAI.NumberTheory.Langlands.IsBC.Res
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-! # Pushing modules on all points
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Mesh
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}

namespace WK.Ambient

variable {W : Space k} {H : GD W} {u : W ⟶ X} {i : H.Map G u}
variable {A B C : CommAlgCat.{0} k} {x : X A} {y : X B}
variable {φ : A ⟶ B}

variable (h : Ambient i s)

def path (i : H.Map G u) : H.mesh.Map G.mesh where
  app := u.app
  arr := i.steps.arr
  comp := i.steps.arr_comp

def restrict (i : H.Map G u) (N : MD G.mesh) : MD H.mesh :=
  N.pull (path i)

def plain (q : A ⟶ B) (N : ModuleCat.{0} B) : ModuleCat.{0} A :=
  letI := Module.compHom N (ring q)
  ModuleCat.of A N

def lower {D} {q : A ⟶ C} {p : B ⟶ D} {l : C ⟶ D}
    (e : q ≫ l = φ ≫ p)
    {M : ModuleCat.{0} C} {N : ModuleCat.{0} D}
    (f : M →ₛₗ[ring l] N) : plain q M →ₛₗ[ring φ] plain p N where
  toFun := f
  map_add' := map_add f
  map_smul' a v := (f.map_smulₛₗ (q a) v).trans (congrArg (fun b => b a • f v) e)

def push (h : Ambient i s) (M : MD H.mesh) : MD G.mesh where
  obj x := plain (h.q x) (M.obj (h.pt x))
  map a := lower (h.comm a) (M.map (h.step a))
  comp a b v := (M.map_map_step (h.step a) (h.step b) v).trans
    (M.step_congr _ _ (h.l_comp a b) (h.step_comp a b) v)

def map (h : Ambient i s) {M N : MD H.mesh} (f : M ⟶ N) : h.push M ⟶ h.push N where
  app x := lower (l := 𝟙 _) (φ := 𝟙 _) (by simp) (f.app (h.pt x))
  nat a v := f.nat (h.step a) v

def down (q : A ⟶ B) {M : ModuleCat.{0} A} {N : ModuleCat.{0} B}
    (f : M →ₛₗ[ring q] N) : M →ₗ[A] plain q N where
  toFun := f
  map_add' := map_add f
  map_smul' := f.map_smulₛₗ

def unit (h : Ambient i s) (N : MD G.mesh) :
    N ⟶ h.push (restrict i N) where
  app x := down _ (N.map (h.π x))
  nat a v := by
    refine (N.map_map_step (h.π _) ((h.step a).push i) v).trans
      ((N.step_congr _ _ (h.comm a) (h.step_π a) v).trans ?_)
    exact (N.map_map_step a _ v).symm

def unit' (h : Ambient i s) (M : MD H.mesh) :
    M ⟶ restrict i (h.push M) where
  app x := down _ (M.map (h.j x))
  nat a v := by
    refine (M.map_map_step (h.j _) (h.step (GD.Step.push a i)) v).trans
      ((M.step_congr _ _ (h.comm _) (h.step_j a) v).trans ?_)
    exact (M.map_map_step a _ v).symm

private lemma pushout {A B C D : CommRingCat.{0}}
    {q : A ⟶ C} {φ : A ⟶ B} {l : C ⟶ D} {p : B ⟶ D}
    (w : q ≫ l = φ ≫ p)
    (hq : Function.Surjective q.hom) (hp : Function.Surjective p.hom)
    (e : (RingHom.ker q.hom).map φ.hom = RingHom.ker p.hom) :
    IsPushout q φ l p := by
  refine .mk' w ?_ ?_
  · intro _ _ _ _ a
    ext r
    obtain ⟨r,rfl⟩ := hp r
    exact congrArg (·.hom r) a
  intro T f g a
  have k : RingHom.ker p.hom ≤ RingHom.ker g.hom := by
    rw [← e,Ideal.map_le_iff_le_comap]
    intro r (n : q.hom r = 0)
    change (φ ≫ g).hom r = 0
    rw [← a]
    exact (congrArg f.hom n).trans (map_zero _)
  let d : D ⟶ T := CommRingCat.ofHom (p.hom.liftOfSurjective hp ⟨g.hom,k⟩)
  have b : p ≫ d = g := CommRingCat.hom_ext (RingHom.liftOfSurjective_comp ..)
  have c : q ≫ l ≫ d = q ≫ f := by rw [← Category.assoc,w,Category.assoc,b,a]
  refine ⟨d,?_,b⟩
  ext r
  obtain ⟨r,rfl⟩ := hq r
  exact congrArg (·.hom r) c

private abbrev drop (φ : A ⟶ B) : CommRingCat.of A ⟶ CommRingCat.of B :=
  CommRingCat.ofHom (ring φ)

lemma push_cart {M : MD H.mesh} (m : M.Cart) : (h.push M).Cart := by
  intro A B φ x y a
  have sq : IsPushout (drop (h.q x)) (drop φ) (drop (h.l a)) (drop (h.q y)) := by
    refine pushout (congrArg drop (h.comm a)) (h.cut x).surj (h.cut y).surj ?_
    change (RingHom.ker (h.cut x).q.hom).map φ.hom = RingHom.ker (h.cut y).q.hom
    rw [(h.cut x).ker,(h.cut y).ker]
    exact h.map_I a
  exact IsBC.res sq (m (h.step a))

lemma bc_bij {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {p : R →+* S} (hp : Function.Surjective p) {f : M →ₛₗ[p] N} (c : IsBC f)
    (z : ∀ r, p r = 0 → ∀ x : M, r • x = 0) : Function.Bijective f := by
  constructor
  · have e : RingHom.ker p ≤ RingHom.ker (Module.toAddMonoidEnd R M) :=
      fun r hr => AddMonoidHom.ext (z r hr)
    let g := p.liftOfSurjective hp ⟨_,e⟩
    let := Module.compHom M g
    let t : M →ₛₗ[p] M := {
      toFun := id
      map_add' _ _ := rfl
      map_smul' r x := congrArg (· x) (p.liftOfSurjective_comp_apply hp ⟨_,e⟩ r).symm
    }
    obtain ⟨l,a,_⟩ := c t
    exact Function.LeftInverse.injective (g := l) a
  · intro n
    induction n using c.inductionOn with
    | mem m => exact ⟨m,rfl⟩
    | add x y a b =>
      obtain ⟨x,rfl⟩ := a
      obtain ⟨y,rfl⟩ := b
      exact ⟨_,map_add f x y⟩
    | smul s x a =>
      obtain ⟨x,rfl⟩ := a
      obtain ⟨r,rfl⟩ := hp s
      exact ⟨_,f.map_smulₛₗ r x⟩

def Killed (h : Ambient i s) (V : MD G.net) :=
  ∀ ⦃A⦄ (x : G.net.pt A) (r : A), r ∈ h.I x.val → ∀ m : V.obj x, r • m = 0

lemma push_killed (M : MD H.mesh) : h.Killed (h.push M).net := by
  intro A x r e m
  rw [← (h.cut x.val).ker] at e
  change M.obj (h.pt x.val) at m
  change (h.q x.val) r • (m : M.obj (h.pt x.val)) = 0
  rw [show (h.q x.val) r = 0 from e, zero_smul]

lemma unit_bij {N : MD G.mesh} (n : N.Cart) (z : h.Killed N.net) :
    MD.Bij (h.unit N).net := by
  intro A x
  change Function.Bijective (N.map (h.π x.val))
  refine bc_bij (h.cut x.val).surj (n (h.π x.val)) fun r e => z x r ?_
  rw [← (h.cut x.val).ker]
  exact e

lemma unit'_bij {M : MD H.mesh} (m : M.Cart) : MD.Bij (h.unit' M) := by
  intro A x
  change Function.Bijective (M.map (h.j x))
  refine bc_bij (h.q_bij x).2 (m (h.j x)) fun r e v => ?_
  rw [show r = 0 from (h.q_bij x).1 (e.trans (map_zero (ring _)).symm), zero_smul]

end WK.Ambient

end OAI.NumberTheory.Langlands.AG
