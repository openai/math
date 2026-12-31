module

public import OAI.NumberTheory.Langlands.DG.Shape.TensorUnit
public import OAI.NumberTheory.Langlands.DG.QuiverDiag

/-!
# Diagrams on the tensor unit

Canonically strictly isomorphic to coefficient category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Shape.one

variable {D : DGCat}

abbrev projection (D : DGCat) : Strict (one ⤇ D) D :=
  vert D v

@[instance_reducible]
def obj (X : D.Obj) : Diag one D :=
  oneGraph.ofZ (fun _ => X) fun e => e.elim

variable {f g : Diag one D}

theorem on_zero (f : Diag one D) (a : one.edge v v) : f.on a = 0 := by
  rw [← expand a, map_smul, show f.on _ = 0 from f.point v, smul_zero]

theorem ext (h : f.ob v = g.ob v) : f = g := by
  refine Diag.ext (funext fun _ => h) ?_
  rintro ⟨⟩ ⟨⟩ a
  rw [on_zero, on_zero]
  rw [h]

theorem map_injective : Function.Injective
    (fun a : (one ⤇ D).hom f g => (projection D).map a) := by
  intro _ _ h
  exact Diag.co.injective (oneGraph.co_ext (fun _ => h) (fun e => e.elim))

private theorem lift_deg {n} {x : D.hom (f.ob v) (g.ob v)} (hx : Deg n x) :
    ∃ a : (one ⤇ D).hom f g, Deg n a ∧ (projection D).map a = x := by
  obtain ⟨z,hz,e,_⟩ := oneGraph.exists_co (f := f.ob) (g := g.ob) n
    (fun _ => x) (fun e => e.elim) (fun _ => hx) (fun e => e.elim)
  exact ⟨z,hz,e v⟩

theorem map_surjective : Function.Surjective
    (fun a : (one ⤇ D).hom f g => (projection D).map a) := by
  intro x
  dsimp only
  induction x using Gr.induction with
  | add _ _ h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    exact ⟨_, map_add _ a b⟩
  | pure _ _ hx =>
    obtain ⟨a,_,e⟩ := lift_deg (f := f) (g := g) hx
    exact ⟨a,e⟩

def inverse : D.hom (f.ob v) (g.ob v) ≃ₗ[ℚ] (one ⤇ D).hom f g :=
  (LinearEquiv.ofBijective (projection D).map.val ⟨map_injective, map_surjective⟩).symm

theorem map_inverse (x : D.hom (f.ob v) (g.ob v)) :
    (projection D).map (inverse (f := f) (g := g) x) = x :=
  (inverse (f := f) (g := g)).symm_apply_apply x

def invChain : Chain (D.hom (f.ob v) (g.ob v)) ((one ⤇ D).hom f g) where
  val := inverse.toLinearMap
  deg := by
    intro n x hx
    obtain ⟨y,hy,e⟩ := lift_deg (f := f) (g := g) hx
    have g : inverse.toLinearMap x = y :=
      map_injective ((map_inverse x).trans e.symm)
    rwa [g]
  d := by
    intro x
    apply map_injective
    dsimp only
    rw [← Chain.d]
    exact (congrArg (D.hom _ _).d (map_inverse (f := f) (g := g) x)).trans
      (map_inverse (f := f) (g := g) _).symm

theorem map_invChain (x : D.hom (f.ob v) (g.ob v)) :
    (projection D).map (invChain (f := f) (g := g) x) = x :=
  map_inverse x

@[instance_reducible]
def constant (D : DGCat) : Strict D (one ⤇ D) where
  obj := obj
  map {X Y} := invChain (f := obj X) (g := obj Y)
  map_id X := by
    apply map_injective
    dsimp only
    rw [map_invChain, (projection D).map_id]
    rfl
  map_comp y x := by
    apply map_injective
    dsimp only
    rw [map_invChain, (projection D).map_comp, map_invChain, map_invChain]

theorem projection_constant (D : DGCat) :
    (projection D).comp (constant D) = Strict.id D :=
  Strict.ext (fun _ => rfl) (fun {X Y} x => heq_of_eq (map_invChain (f := obj X) (g := obj Y) x))

theorem map_heq {f' g' : Diag one D} (h : f = f') (k : g = g')
    {x : (one ⤇ D).hom f g} {y : (one ⤇ D).hom f' g'}
    (e : HEq ((projection D).map x) ((projection D).map y)) : HEq x y := by
  cases h
  cases k
  exact heq_of_eq (map_injective (eq_of_heq e))

theorem constant_projection (D : DGCat) :
    (constant D).comp (projection D) = Strict.id _ := by
  have i (f : Diag one D) :
      ((constant D).comp (projection D)).obj f = (Strict.id _).obj f := ext rfl
  refine Strict.ext i (fun {f g} x => map_heq (i f) (i g) ?_)
  exact heq_of_eq (map_invChain (f := obj (f.ob v)) (g := obj (g.ob v))
    ((projection D).map x))

end OAI.NumberTheory.Langlands.DG.Shape.one
