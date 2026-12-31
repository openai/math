module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorUnary
public import OAI.NumberTheory.Langlands.DG.Touch

/-! Vertexwise lifting criterion for isomorphisms. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {A B : DGCat.{0}} {f : Enh A B}

namespace DGCat.Obj

/-- Faithful on one hom. -/
def Injects (f : Enh A B) (X Y : A.Obj) : Prop :=
  Function.Injective (f.h.map (X := X) (Y := Y))

theorem Injects.ext {X Y : A.Obj} (h : f.Injects X Y)
    {x y : Cord A} (s : x.src = X) (t : x.tgt = Y) (s' : y.src = X) (t' : y.tgt = Y)
    (w : f.route x = f.route y) : x = y := by
  rw [← Cord.asHom_cord x s t, ← Cord.asHom_cord y s' t']
  refine Cord.congr (h (Cord.eq ?_))
  rw [← Cord.asHom_cord x s t, ← Cord.asHom_cord y s' t'] at w
  exact w

end DGCat.Obj

namespace Touch

open Anchor

variable {K : Shape} {T : Touch K} {F : Enh (K ⤇ A) (K ⤇ B)}
  {X Y : Diag K A} {y : Cord (K ⤇ B)}

theorem go_comp (T : Touch K) (f : Enh A B) (X : Diag K A) {i j} (g : T.step i j) :
    T.go (f.comp X) g = f.route (T.go X g) :=
  Journey.run_comp ..

/-- Lift if we can lift at the test vertices, assuming rigidity for this pair,
detection after the functor, and enough vertexwise faithfulness to verify
naturality of the lift data. -/
theorem Rigid.lift (h : T.Rigid X Y)
    (d : T.Detect (f.comp X) (f.comp Y))
    (inj : ∀ i j, f.Injects (X.ob (T.v i)) (Y.ob (T.v j)))
    (ext : Unary (std K A) (std K B) f F)
    (l : y.Links (F.ob X) (F.ob Y))
    (lift : ∀ i, ∃ x : Cord A, x.Links (X.ob (T.v i)) (Y.ob (T.v i)) ∧ f.route x = y.tip (T.v i)) :
    ∃ z : Cord (K ⤇ A), z.Links X Y ∧ F.route z = y := by
  rw [ext.post, ext.post] at l
  choose x k e using lift
  obtain ⟨z,kz,ez⟩ := h.link x k (by
    intro i j g
    refine (inj i j).ext (src_go ..) (k j).tgt (k i).src (tgt_go ..) ?_
    rw [f.route_seq _ _ ((tgt_go ..).trans (k j).src.symm),
      f.route_seq _ _ ((k i).tgt.trans (src_go ..).symm), ← go_comp, ← go_comp,
      e, e, ← l.src, ← l.tgt]
    exact go_nat ..)
  have m := kz.route F
  rw [ext.post, ext.post] at m
  refine ⟨z,kz,d.ext m.src m.tgt l.src l.tgt ?_⟩
  intro i
  rw [ext.tip, ez, e]

end Touch
end OAI.NumberTheory.Langlands.DG
