module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Helix.HelixStem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq

/-!
# Root compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Helix

open scoped Swing
open Stalks Token Filter Function Set

variable {I : Type} {l : Filter I} {T : I → Arith}
  {R S : Arith} {m : Map R S}

abbrev axis (l : Filter I) (T : I → Arith) : TFun (Ringlet l T .c) (Ringlet l T .g) :=
  Stalks.map fun i => (T i).ηT

abbrev push {W : I → Arith} (s : Side) (n : ∀ i, Map (T i) (W i)) :
    TFun (Ringlet l T s) (Ringlet l W s) :=
  Stalks.map fun i => s.functor (n i)

def pushFiber {W : I → Arith} (n : ∀ i, Map (T i) (W i)) :
    TI (push .c n ⋙ₜ axis l W) (axis l T ⋙ₜ push .g n) where
  app X := iso fun i => (n i).fiber.app (X i)
  natural f := by
    cases f using morElim
    exact G.all fun i => (n i).fiber.natural _
  mul X Y := G.all fun i => (n i).fiberTI.mul (X i) (Y i)
  unit := G.all fun i => (n i).fiberTI.unit

open TFun.TIso

namespace Coil.Root

variable {c : Coil l T S} (r : c.Root .c) (g : c.Root .g)

def path : TI ((r.lift ⋙ₜ axis l T) ⋙ₜ c.into .g) (S.ηT ⋙ₜ constant l S.G) :=
  (assoc ..).trans <| ((pushFiber c.rise).symm.pre r.lift).trans <|
  (assoc ..).symm.trans <| (r.via.post (axis l _)).trans <| constTI l S.ηT

theorem path_app (X) : (r.path.app X).hom =
    ((pushFiber c.rise).app _).inv ≫ₐ
    (eFiber l S).map (r.via.app X).hom ≫ₐ aid _ := by
  simp [path,constTI,-Mor.seq_aid]
  rfl

theorem link : r.lift ⋙ₜ axis l T ≋ₜ S.ηT ⋙ₜ g.lift := by
  refine g.joint r.path fun X => ?_
  obtain ⟨f,hf,h⟩ := r.fits X
  refine ⟨?_,?_,?_⟩
  rotate_left
  · rw [path_app,hf]
    rfl
  · filter_upwards [h,c.covers (.fiber (.refl (S.η X))),c.covers (.obj .g (S.η X))]
    exact fun i p a => Frame.fiberAny (c.inj i) p a

private theorem localPre {W : Arith} (n : Map R W) (j : Map W S) (h : n.seq j = m) :
    ∃ e : TI (n.cT ⋙ₜ j.cT) (m.cT ⋙ₜ TFun.id _),
      ∀ X, Frame j .c (n.c X) (m.c X) (e.app X).hom := by
  subst m
  exact ⟨(seqId (n.seq j).cT).symm,fun X => Frame.id⟩

theorem pre (n : ∀ i, Map R (T i)) (h : ∀ i, (n i).seq (c.rise i) = m) :
    point (fun i => (n i).cT) ≋ₜ m.cT ⋙ₜ r.lift := by
  choose e he using fun i => localPre _ _ (h i)
  let t : TI (point (fun i => (n i).cT) ⋙ₜ c.into .c) (m.cT ⋙ₜ constant l S.C) := {
    app X := iso fun i => (e i).app X
    natural f := G.all fun i => (e i).natural f
    mul X Y := G.all fun i => (e i).mul X Y
    unit := G.all fun i => (e i).unit
  }
  exact r.joint t fun X => ⟨_,rfl,.of_forall fun i => he i X⟩

end Coil.Root

end Helix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
