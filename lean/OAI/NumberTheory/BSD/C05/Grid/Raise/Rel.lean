module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Prod
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Sub
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Transport of diagram relations

Here we consider just the equational relations (`Rep.Rels`). They are
inherited by subobjects, quotients and finite products and preserved
by linear functors. In `Transport` we add pencil and cutting exactness
(which do not enjoy all these closures).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Rep
open ShaFiniteness Stage

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
  {ok : DFace ι → Prop} {C C' : Stage} {k : C.Scalars Kalg}

variable {X Y : Diagram M ι ok C}

theorem op_run_post (X : Diagram M ι ok C) (F : C.AddFun C') (f) (a) (U V) :
    ((X.post F).op f a).run U V = F.map ((X.op f a).run U V) := by
  by_cases h : U + a.deg = V
  · rw [op_run _ _ _ h, op_run _ _ _ h]
    rfl
  · rw [GOp.off _ h, GOp.off _ h, F.map_zero]

theorem res_post (X : Diagram M ι ok C) (F : C.AddFun C') {f g} (h : f ≤ g) (U) :
    (X.post F).res h U = F.map (X.res h U) := rfl

theorem Rels.post (h : X.Rels k) (F : C.AddFun C') {k' : C'.Scalars Kalg}
    (hF : F.Linear k k') :
    (X.post F).Rels k' where
  add f _ _ _ e U V := by
    rw [op_run_post, op_run_post, op_run_post, ← F.map_add, h.add f e]
  scalar f r U := by
    rw [op_run_post, h.scalar]
    exact hF _ r
  zero f w _ ht hw U V := by
    rw [op_run_post, h.zero f w ht hw, F.map_zero]

namespace Rels

open Obj.Hom

/-- Inherited by anything mapping jointly monomorphically into diagrams
with the relations. -/
theorem of_jointly_mono {J : Type*} {D : J → Diagram M ι ok C}
    (φ : ∀ j, X ⟶ᵣ D j)
    (mono : ∀ i {Z : C.Obj} {f g : Z ⟶ₒ X.obj i},
      (∀ j, (φ j).app i ∘ₒ f = (φ j).app i ∘ₒ g) → f = g)
    (h : ∀ j, (D j).Rels k) :
    X.Rels k where
  add f _ _ _ e U V := by
    refine mono ⟨f, V⟩ (fun j => ?_)
    rw [comp_add, (φ j).naturality_op, (φ j).naturality_op, (φ j).naturality_op,
      ← add_comp, (h j).add f e]
  scalar f r U := by
    refine mono ⟨f, U⟩ (fun j => ?_)
    rw [(φ j).naturality_op, (h j).scalar]
    exact (k.comm _ r).symm
  zero f w _ ht hw U V := by
    refine mono ⟨f, V⟩ (fun j => ?_)
    rw [(φ j).naturality_op, (h j).zero f w ht hw, zero_comp, comp_zero]

theorem of_injective (h : Y.Rels k) {φ : X ⟶ᵣ Y} (hφ : φ.Injective) :
    X.Rels k := by
  refine of_jointly_mono (D := fun _ : Unit => Y) (fun _ => φ) ?_ (fun _ => h)
  intro i _ _ _ e
  ext x
  exact hφ i (DFunLike.congr_fun (e ()) x)

theorem of_surjective (h : X.Rels k) {φ : X ⟶ᵣ Y} (hφ : φ.Surjective) :
    Y.Rels k := by
  have epi (i) {Z : C.Obj} {f g : Y.obj i ⟶ₒ Z}
      (e : f ∘ₒ φ.app i = g ∘ₒ φ.app i) : f = g := by
    ext y
    obtain ⟨x, rfl⟩ := hφ i y
    exact DFunLike.congr_fun e x
  constructor
  · intro f a b c e U V
    apply epi ⟨f, U⟩
    rw [add_comp, ← φ.naturality_op, ← φ.naturality_op, ← φ.naturality_op,
      ← comp_add, h.add f e]
  · intro f r U
    apply epi ⟨f, U⟩
    rw [← φ.naturality_op, h.scalar]
    exact k.comm _ r
  · intro f w t ht hw U V
    apply epi ⟨f, U⟩
    rw [← φ.naturality_op, h.zero f w ht hw, comp_zero, zero_comp]

theorem of_iso (h : X.Rels k) (e : X ≅ᵣ Y) :
    Y.Rels k :=
  h.of_surjective e.surjective

theorem sub (h : X.Rels k) (U : X.Cut) : U.sub.Rels k :=
  h.of_injective U.incl_injective

theorem quot (h : X.Rels k) (U : X.Cut) : U.quot.Rels k :=
  h.of_surjective U.proj_surjective

theorem interval (h : X.Rels k) (U V : X.Cut) : (U.interval V).Rels k :=
  (h.quot U).sub (U.proj.map V)

theorem pi {J : Type} [Finite J] {D : J → Diagram M ι ok C}
    (h : ∀ j, (D j).Rels k) :
    (pi D).Rels k := by
  refine of_jointly_mono (eval D) ?_ h
  intro i _ _ _ e
  ext x
  exact funext fun j => DFunLike.congr_fun (e j) x

theorem prod (h : X.Rels k) (g : Y.Rels k) :
    (X.prod Y).Rels k :=
  (pi (D := Bool.rec X Y) (Bool.rec h g)).of_iso (piBool _)

end Rels

variable {J : Type} [Finite J] (D : J → Diagram M ι ok C)
variable (X Y)

theorem res_pi {f g} (h : f ≤ g) (U) :
    (pi D).res h U = Obj.Hom.piMap (fun j => (D j).res h U) := rfl

theorem op_run_pi (f a U V) :
    ((pi D).op f a).run U V = Obj.Hom.piMap (fun j => ((D j).op f a).run U V) := by
  ext x
  exact funext fun j => (eval D j).naturality_op_apply f a U V x

theorem res_prod {f g} (h : f ≤ g) (U) :
    (X.prod Y).res h U = (X.res h U).prodMap (Y.res h U) := rfl

theorem op_run_prod (f a U V) :
    ((X.prod Y).op f a).run U V =
      ((X.op f a).run U V).prodMap ((Y.op f a).run U V) := by
  ext x
  exact Prod.ext ((X.fst Y).naturality_op_apply f a U V x)
    ((X.snd Y).naturality_op_apply f a U V x)

end OAI.NumberTheory.BSD.C05.Rep
