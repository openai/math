module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarDefs

/-!
# Operations in families

Convenience lemmas, including naturality and splitting of structure maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι}

lemma eq_of_evalOver {s : ι → Subring R} {X Y : VP L b s} {f g : X ⟶ Y}
    (h : ∀ i, (VP.evalOver i).map f = (VP.evalOver i).map g) : f = g := by
  apply VP.Hom.ext
  intro i
  rw [← VP.raw_evalOver_map, ← VP.raw_evalOver_map, h]

namespace ScalarCore

variable (W : ScalarCore G L M)
variable {s t z : ι → Set A} {D E F : ι → Twist A P S}

lemma evalOver_obj (d : G.Fits b s D) (i : ι) :
    (VP.evalOver i).obj (W.obj d) = W.here (d.on i) := rfl

lemma evalOver_map (d : G.Fits b s D) (e : G.Fits b s E) (h : D ≤ E) (i : ι) :
    (VP.evalOver i).map (W.map d e h) = W.hereMap (d.on i) (e.on i) (h i) := rfl

lemma Eqv.evalOver_app {W V : ScalarCore G L M} (g : W.Eqv V) (d : G.Fits b s D) (i : ι) :
    (VP.evalOver i).map (g.app d) = g.hereApp (d.on i) := rfl

end ScalarCore

namespace Scalar

variable (W : Scalar G L M)

section
variable {s t z : ι → Set A} {D E F : ι → Twist A P S}
variable {D' E' F' : ι → Twist A P S}

section

variable (x : ∀ i, Forked (s i) (t i) (z i))
variable (d : G.Fits b s D) (e : G.Fits b t E) (f : G.Fits b z F)

@[reassoc]
lemma mul_nat
    (d' : G.Fits b s D') (e' : G.Fits b t E') (f' : G.Fits b z F')
    (h : ∀ i, (D i).boxplus r (E i) ≤ F i) (h' : ∀ i, (D' i).boxplus r (E' i) ≤ F' i)
    (a : D ≤ D') (j : E ≤ E') (k : F ≤ F') :
    (M.tensor x).map (W.map d d' a) (W.map e e' j) ≫ W.mul x d' e' f' h' =
      W.mul x d e f h ≫ W.map f f' k := by
  apply eq_of_evalOver
  intro i
  rw [Functor.map_comp, Functor.map_comp, VP.evalOver_tensor_map, evalOver_mul, evalOver_mul,
    ScalarCore.evalOver_map, ScalarCore.evalOver_map, ScalarCore.evalOver_map]
  exact W.laws.mul_nat ..

@[reassoc]
lemma mul_map (f' : G.Fits b z F') (h : ∀ i, (D i).boxplus r (E i) ≤ F i) (k : F ≤ F') :
    W.mul x d e f h ≫ W.map f f' k =
      W.mul x d e f' (fun i => (h i).trans (k i)) := by
  rw [← W.mul_nat x d e f d e f' h (fun i => (h i).trans (k i)) le_rfl le_rfl k]
  rw [ScalarCore.map_id, ScalarCore.map_id, SharedCat.BiAdd.map_id, Category.id_comp]

instance (h : ∀ i, (D i).boxplus r (E i) ≤ F i) : IsSplitMono (W.mul x d e f h) := by
  rw [← W.mul_map x d e (d.fork e x) f (fun _ => le_rfl) h]
  infer_instance

end

variable (d : G.Fits b s D)

@[reassoc]
lemma unit_nat (d' : G.Fits b s D') (h : ∀ i, Twist.base r ≤ D i) (a : D ≤ D') :
    W.unit d h ≫ W.map d d' a = W.unit d' (fun i => (h i).trans (a i)) := by
  apply eq_of_evalOver
  intro i
  rw [Functor.map_comp, evalOver_unit, evalOver_unit, ScalarCore.evalOver_map]
  exact W.laws.unit_nat ..

instance (h : ∀ i, Twist.base r ≤ D i) : IsSplitMono (W.unit d h) := by
  rw [← W.unit_nat (G.base_fits b s) d (fun _ => le_rfl) h]
  infer_instance

end

section

variable {s t z : Set A} {D E F : Twist A P S}

@[reassoc]
lemma hereMul_map {F' : Twist A P S} (x : Forked s t z)
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (f' : G.On z F')
    (h : D.boxplus r E ≤ F) (k : F ≤ F') :
    W.hereMul x d e f h ≫ W.hereMap f f' k = W.hereMul x d e f' (h.trans k) := by
  rw [← W.laws.mul_nat x d e f d e f' h (h.trans k) le_rfl le_rfl k,
    ScalarCore.hereMap_id, ScalarCore.hereMap_id, Kronecker.map_id, Category.id_comp]

instance (x : Forked s t z)
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (h : D.boxplus r E ≤ F) :
    IsSplitMono (W.hereMul x d e f h) := by
  rw [← W.hereMul_map x d e (d.boxplus e x) f le_rfl h]
  infer_instance

instance (d : G.On s D) (h : Twist.base r ≤ D) : IsSplitMono (W.hereUnit d h) := by
  rw [← W.laws.unit_nat (G.on_base _) d le_rfl h]
  infer_instance

@[reassoc]
lemma rawMul_map {F' : Twist A P S}
    (d : G.Good D) (e : G.Good E) (hd : Disjoint (D.live r) (E.live r))
    (f : G.Good F) (f' : G.Good F') (h : D.boxplus r E ≤ F) (k : F ≤ F') :
    W.rawMul d e hd f h ≫ W.rawMap f f' k = W.rawMul d e hd f' (h.trans k) := by
  have u := congrArg Proj.Hom.raw (W.hereMul_map ⟨Set.subset_univ _, Set.subset_univ _, hd⟩
    (G.on_self d) (G.on_self e) ⟨f, Set.subset_univ _⟩ ⟨f', Set.subset_univ _⟩ h k)
  rw [Proj.Hom.raw_comp, ScalarOps.raw_hereMul, ScalarCore.raw_hereMap, ScalarOps.raw_hereMul] at u
  exact u

@[reassoc]
lemma rawUnit_map (d : G.Good D) (e : G.Good E) (h : Twist.base r ≤ D) (k : D ≤ E) :
    W.rawUnit d h ≫ W.rawMap d e k = W.rawUnit e (h.trans k) := by
  have u := congrArg Proj.Hom.raw
    (W.laws.unit_nat ⟨d, Set.subset_univ _⟩ ⟨e, Set.subset_univ _⟩ h k)
  rw [Proj.Hom.raw_comp, ScalarOps.raw_hereUnit, ScalarCore.raw_hereMap, ScalarOps.raw_hereUnit] at u
  exact u

instance (d : G.Good D) (e : G.Good E) (hd : Disjoint (D.live r) (E.live r))
    (f : G.Good F) (h : D.boxplus r E ≤ F) :
    IsSplitMono (W.rawMul d e hd f h) := by
  rw [← W.rawMul_map d e hd (G.good_boxplus d e hd) f le_rfl h]
  infer_instance

instance (d : G.Good D) (h : Twist.base r ≤ D) : IsSplitMono (W.rawUnit d h) := by
  rw [← W.rawUnit_map G.base d le_rfl h]
  infer_instance

end

namespace Eqv

variable {W} {V : Scalar G L M} (g : W.Eqv V)
variable {s t z : ι → Set A} {D E F : ι → Twist A P S}

@[reassoc]
lemma unit_app (d : G.Fits b s D) (h : ∀ i, Twist.base r ≤ D i) :
    W.unit d h ≫ g.app d = V.unit d h := by
  apply eq_of_evalOver
  intro i
  rw [Functor.map_comp, evalOver_unit, evalOver_unit, ScalarCore.Eqv.evalOver_app]
  exact g.app_unit ..

variable (x : ∀ i, Forked (s i) (t i) (z i))
variable (d : G.Fits b s D) (e : G.Fits b t E) (f : G.Fits b z F)
variable (h : ∀ i, (D i).boxplus r (E i) ≤ F i)

@[reassoc]
lemma mul_app :
    W.mul x d e f h ≫ g.app f = (M.tensor x).map (g.app d) (g.app e) ≫ V.mul x d e f h := by
  apply eq_of_evalOver
  intro i
  rw [Functor.map_comp, Functor.map_comp, VP.evalOver_tensor_map, evalOver_mul, evalOver_mul,
    ScalarCore.Eqv.evalOver_app, ScalarCore.Eqv.evalOver_app, ScalarCore.Eqv.evalOver_app]
  exact g.app_mul ..

end Eqv
end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
