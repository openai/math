import OAI.CategoryTheory.DG.BaseChange.Mates

/-!
Extension of scalars commutes with external tensor products.
-/

/-! Extension of scalars commutes with external tensor products. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

open Grassmann _root_.OAI.CategoryTheory.DG.DGCat

namespace DGModule

variable {A B C D : DG.DGCat} (F : A ⟶ B) (G : C ⟶ D)
  (M : DGModule A) (N : DGModule C)

section
variable (b : B.Obj) {W : Cochain}
    (f : ∀ a : A.Obj, GrassmannHom B (F.obj a) b → GrassmannFiber M a → Grassmann W)
    (l : ∀ a m, EvenLinear (fun x => f a x m))
    (r : ∀ a x, EvenLinear (f a x))
    (h : ∀ a a' (z : GrassmannHom A a a') (x : GrassmannHom B (F.obj a') b) m,
        f a (x ⋄ₛ via F z) m = f a' x (act M z m))
include l r h

def viaPushPair : GrassmannFiber ((push F).obj M) b → Grassmann W :=
  balancedTensor.desc ((graph F).row b) M f l r (fun a a' z x m => by erw [graph_row, h])

@[fun_prop] lemma evenLinear_viaPushPair : EvenLinear (viaPushPair F M b f l r h) :=
  balancedTensor.evenLinear_desc ..

lemma viaPushPair_pushPair (a x m) :
    viaPushPair F M b f l r h (pushPair F M a b x m) = f a x m := by
  unfold viaPushPair pushPair; erw [balancedTensor.desc_balancedPair]

end

namespace PushTensor

def comparison : (push (F ⊗ₘ G)).obj (M.externalTensor N) ⟶
    ((push F).obj M).externalTensor ((push G).obj N) :=
  ((pushPullAdj (F ⊗ₘ G)).homEquiv _ _).symm
    (externalMapOver ((pushPullAdj F).unit.app M) ((pushPullAdj G).unit.app N))

lemma comparison_pushPair (a : A.Obj) (c : C.Obj) (b : B.Obj) (d : D.Obj)
    (x : GrassmannHom B (F.obj a) b) (y : GrassmannHom D (G.obj c) d) (m : GrassmannFiber M a)
      (n : GrassmannFiber N c) :
    send (comparison F G M N) (b, d)
      (pushPair (F ⊗ₘ G) (M.externalTensor N) (a, c) (b, d) (tensorHom x y)
          (externalPair _ _ m n)) =
    externalPair _ _ (pushPair F M a b x m) (pushPair G N c d y n) := by
  unfold comparison
  point_spine_rw [push_adjunct, send_boxMap, act_externalPair, push_unit, act_pushPair, mul_ident]

variable (b : B.Obj) (d : D.Obj)
  {a a' : A.Obj} {c c' : C.Obj}

abbrev generatorPair (x : GrassmannHom B (F.obj a) b) (m : GrassmannFiber M a)
    (y : GrassmannHom D (G.obj c) d) (n : GrassmannFiber N c) :=
  pushPair (F ⊗ₘ G) (M.externalTensor N) (a, c) (b, d) (tensorHom x y) (externalPair _ _ m n)

lemma generatorPair_balance (z : GrassmannHom A a a') (w : GrassmannHom C c c')
    (x : GrassmannHom B (F.obj a') b) (m : GrassmannFiber M a)
    (y : GrassmannHom D (G.obj c') d) (n : GrassmannFiber N c) :
    generatorPair F G M N b d (x ⋄ₛ via F z) m (y ⋄ₛ via G w) n =
      generatorPair F G M N b d x (act M z m) y (act N w n) := by
  unfold generatorPair
  point_spine_rw [← mul_tensorHom, ← via_tensorHom, pushPair_balance, act_externalPair]

def firstLeg (c : C.Obj) (y : GrassmannHom D (G.obj c) d) (n : GrassmannFiber N c) :
    GrassmannFiber ((push F).obj M) b →
    GrassmannFiber ((push (F ⊗ₘ G)).obj (M.externalTensor N)) (b, d) :=
  viaPushPair F M b (fun _ x m => generatorPair F G M N b d x m y n)
    (by unfold generatorPair; point_spine_rw)
    (by unfold generatorPair; point_spine_rw)
    (fun a a' z x m => by
      simpa only [via_ident, mul_ident, act_ident] using!
        generatorPair_balance F G M N b d z (ident C c) x m y n)

lemma evenLinear_first (c y n) : EvenLinear (firstLeg F G M N b d c y n) :=
  evenLinear_viaPushPair ..

lemma first_pushPair (c y n a x m) :
    firstLeg F G M N b d c y n (pushPair F M a b x m) =
      generatorPair F G M N b d x m y n := by rw [firstLeg, viaPushPair_pushPair]

def secondLeg (p : GrassmannFiber ((push F).obj M) b) :
    GrassmannFiber ((push G).obj N) d →
    GrassmannFiber ((push (F ⊗ₘ G)).obj (M.externalTensor N)) (b, d) :=
  viaPushPair G N d (fun c y n => firstLeg F G M N b d c y n p)
    (fun c n =>
      Determining.external (pushPair_determining F M)
        (fun y => firstLeg F G M N b d c y n) (fun _ => evenLinear_first ..)
        (by intro; simp only [first_pushPair]; unfold generatorPair; point_spine_rw) p)
    (fun c y =>
      Determining.external (pushPair_determining F M)
        (firstLeg F G M N b d c y) (fun _ => evenLinear_first ..)
        (by intro; simp only [first_pushPair]; unfold generatorPair; point_spine_rw) p)
    (fun c c' w y n =>
      pushPair_ext F (evenLinear_first ..) (evenLinear_first ..)
        (fun a x m => by
          erw [first_pushPair, first_pushPair]
          simpa only [via_ident, mul_ident, act_ident] using!
            generatorPair_balance F G M N b d (ident A a) w x m y n) p)

lemma evenLinear_second (p) : EvenLinear (secondLeg F G M N b d p) :=
  evenLinear_viaPushPair ..

lemma second_pushPair (p c y n) :
    secondLeg F G M N b d p (pushPair G N c d y n) =
      firstLeg F G M N b d c y n p := by rw [secondLeg,viaPushPair_pushPair]

lemma evenLinear_second_left (q) : EvenLinear (fun p => secondLeg F G M N b d p q) :=
  Determining.external (pushPair_determining G N) (secondLeg F G M N b d)
    (evenLinear_second F G M N b d)
    (by intro; simp only [second_pushPair]; exact evenLinear_first ..) q

def retract :
    (((push F).obj M).externalTensor ((push G).obj N)).C (b, d) ⟶
      ((push (F ⊗ₘ G)).obj (M.externalTensor N)).C (b, d) :=
  pairingMap (secondLeg F G M N b d) (evenLinear_second_left F G M N b d)
    (evenLinear_second F G M N b d)
    (by
      intro t p q
      refine Determining.transform_ext (pushPair_determining G N) t (evenLinear_second ..)
        (evenLinear_second ..) ?_ q
      intro j
      rw [transform_pushPair, second_pushPair, second_pushPair]
      refine Determining.transform_ext (pushPair_determining F M) t (evenLinear_first ..)
        (evenLinear_first ..) ?_ p
      intro i
      rw [transform_pushPair, first_pushPair, first_pushPair]
      unfold generatorPair
      point_spine_rw [transform_pushPair, transform_tensorHom, transform_externalPair])

lemma retract_spec (a x m c y n) :
    Grassmann.map (retract F G M N b d)
      (externalPair _ _ (pushPair F M a b x m) (pushPair G N c d y n)) =
      generatorPair F G M N b d x m y n := by
  unfold retract Grassmann.externalPair
  erw [map_pairingMap, second_pushPair, first_pushPair]

lemma iso_component : IsIso ((ev (A := B ⊗ D) (b, d)).map (comparison F G M N)) := by
  refine ⟨retract F G M N b d, ?_, ?_⟩
  · apply faithful
    intro z
    point_spine_rw_nf [map_comp, map_send, map_id]
    revert z
    refine pushPair_ext (F ⊗ₘ G) (by point_spine_rw) (by point_spine_rw) ?_
    rintro ⟨a, c⟩ k m
    revert k
    refine tensorHom_ext (by point_spine_rw) (by point_spine_rw) ?_
    intro x y
    revert m
    refine externalPair_ext (by point_spine_rw) (by point_spine_rw) ?_
    point_spine_rw [comparison_pushPair, retract_spec]
  · apply faithful
    intro z
    point_spine_rw_nf [map_comp, map_send, map_id]
    revert z
    refine externalPair_ext (by point_spine_rw) (by point_spine_rw) ?_
    intro p q
    revert p
    refine pushPair_ext F (by point_spine_rw) (by point_spine_rw) ?_
    intro a x m
    revert q
    refine pushPair_ext G (by point_spine_rw) (by point_spine_rw) ?_
    intro c y n
    point_spine_rw_nf [retract_spec]
    exact comparison_pushPair ..

instance iso : IsIso (comparison F G M N) :=
  BaseChange.iso_components _ (fun p => iso_component F G M N p.1 p.2)

end PushTensor

end DGModule

end

end OAI.CategoryTheory.DG
