module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
# Fiber of a morphism of theories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

open Dia

namespace Theory.Hom

variable {T U V W : Theory C} {k l : ℤ}
  {R S : Type} [CommRing R] [CommRing S]
variable (α : T.Hom U)
variable {X Y : C}

/-- Termwise mapping fiber. -/
@[instance_reducible] def fiber : Theory C where
  obj X := (α.app X).Fiber
  pull {X Y} f := (α.app Y).fiberMap (α.app X) (T.pull f) (U.pull f) (α.natural f)
  pull_id X z := by simp
  pull_comp f g z := by simp

lemma fiber_obj (X : C) : α.fiber.obj X = (α.app X).Fiber := rfl

lemma fiber_pull (f : X ⟶ Y) (z) :
    α.fiber.pull f z = (T.pull f z.1, U.pull f z.2) := rfl

lemma fiber_pre (F : C' ⥤ C) :
    (α.pre F).fiber = α.fiber.pre F := rfl

@[instance_reducible] def fiberFst : α.fiber.Hom T where
  app X := (α.app X).fiberFst
  natural _ _ := rfl

@[instance_reducible] def fiberIn : U.Hom α.fiber 1 where
  app X := (α.app X).fiberIn
  natural f _ := Prod.ext (map_zero (T.pull f)).symm rfl

lemma fiberFst_app (X : C) : α.fiberFst.app X = (α.app X).fiberFst := rfl
lemma fiberIn_app (X : C) : α.fiberIn.app X = (α.app X).fiberIn := rfl

section

variable [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]

instance (X : C) : Module R (α.fiber.obj X) :=
  (inferInstance : Module R (α.app X).Fiber)

lemma Linear.fiber [T.Linear R] [U.Linear R] {α : T.Hom U} (h : α.Linear R) :
    α.fiber.Linear R where
  obj X := DG.Hom.Linear.fiber (h X)
  pull f := DG.Hom.fiberMap_semilinear _ _ (T.pull_linear R f) (U.pull_linear R f) (α.natural f)

lemma fiberFst_linear : α.fiberFst.Linear R :=
  fun X => (α.app X).fiberFst_linear R

lemma fiberIn_linear : α.fiberIn.Linear R :=
  fun X => (α.app X).fiberIn_linear R

end

section Map

variable (β : V.Hom W) (s : T.Hom V k) (t : U.Hom W k)
  (h : ∀ X x, β.app X (s.app X x) = t.app X (α.app X x))

@[instance_reducible] def fiberMap
    (h : ∀ X x, β.app X (s.app X x) = t.app X (α.app X x)) :
    α.fiber.Hom β.fiber k where
  app X := (α.app X).fiberMap (β.app X) (s.app X) (t.app X) (h X)
  natural f z := Prod.ext (s.natural f z.1)
    (show tw k (t.app _ (U.pull f z.2)) = W.pull f (tw k (t.app _ z.2)) by
      rw [map_tw, t.natural])

lemma fiberMap_app (X : C) :
    (α.fiberMap β s t h).app X =
      (α.app X).fiberMap (β.app X) (s.app X) (t.app X) (h X) := rfl

lemma fiberMap_semilinear
    [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]
    [∀ X, Module S (V.obj X)] [∀ X, Module S (W.obj X)]
    {σ : R →+* S} (hs : s.Semilinear σ) (ht : t.Semilinear σ) :
    (α.fiberMap β s t h).Semilinear σ :=
  fun X => DG.Hom.fiberMap_semilinear _ _ (hs X) (ht X) (h X)

end Map

section Eval

variable (D E : Dia C)

@[instance_reducible] def fiberSnd (X : C) : (α.fiber.obj X) →+ U.obj X :=
  .snd _ _

/-- The signed second component. -/
def fiberSndEval (D : Dia C) : D.eval α.fiber →+ D.eval U where
  toFun z := D.pack U (fun i => tw (D.deg i) (α.fiberSnd _ (D.get _ z i)))
  map_zero' := eval_ext fun _ => by simp
  map_add' _ _ := eval_ext fun _ => by simp

lemma get_fiberSndEval (z) (i) :
    D.get U (α.fiberSndEval D z) i = tw (D.deg i) (α.fiberSnd _ (D.get _ z i)) :=
  congrFun (D.get_pack U _) i

lemma fiberSndEval_deg : DG.OfDeg _ _ (-1) (α.fiberSndEval D) := by
  intro k z hz
  rw [eval_deg_iff] at hz ⊢
  intro i
  rw [get_fiberSndEval]
  exact (((DG.Hom.Fiber.deg_iff _).mp (hz i)).2.cast (by omega)).tw _

lemma d_fiberSndEval (z) :
    α.eval D (α.fiberFst.eval D z) =
      (D.eval U).d (α.fiberSndEval D z) + α.fiberSndEval D ((D.eval α.fiber).d z) := by
  refine eval_ext fun i => ?_
  simp [get_d, get_fiberSndEval]
  rw [add_add_add_comm]
  refine Eq.trans (add_zero _).symm (congrArg₂ (· + ·) ?_ ?_)
  · exact (add_sub_cancel ..).symm
  · rw [eq_comm, add_eq_zero_iff_neg_eq, ← Word.run_neg_fn, Word.map_run, Word.tw_run]
    refine (D.δ_deg' i).congr fun b hb => ?_
    rw [hb, add_comm, tw_add_apply]
    rfl

/-- Evaluation of termwise fiber agrees with fiber of evaluations. -/
def fiberCmp (D : Dia C) : (D.eval α.fiber).Hom (α.eval D).Fiber :=
  (α.eval D).toFiber (α.fiberFst.eval D) (α.fiberSndEval D)
    (α.fiberSndEval_deg D) (α.d_fiberSndEval D)

lemma fiberCmp_fst (z) : (α.fiberCmp D z).1 = α.fiberFst.eval D z := rfl
lemma fiberCmp_snd (z) : (α.fiberCmp D z).2 = α.fiberSndEval D z := rfl

lemma get_fiberCmp_fst (z) (i) :
    D.get T (α.fiberCmp D z).1 i = (D.get _ z i).1 :=
  α.fiberFst.get_eval₀ D z i

lemma get_fiberCmp_snd (z) (i) :
    D.get U (α.fiberCmp D z).2 i = tw (D.deg i) (D.get _ z i).2 :=
  α.get_fiberSndEval D z i

lemma fiberCmp_bijective : Function.Bijective (α.fiberCmp D) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun z => D.pack _ (fun i => (D.get T z.1 i, tw (D.deg i) (D.get U z.2 i))), ?_, ?_⟩
  · intro z
    refine eval_ext fun i => ?_
    simp [get_fiberCmp_fst, get_fiberCmp_snd]
  · intro z
    refine DG.Hom.Fiber.ext (eval_ext fun i => ?_) (eval_ext fun i => ?_)
    · rw [get_fiberCmp_fst, get_pack]
    · simp [get_fiberCmp_snd]

lemma fiberCmp_linear [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] :
    (α.fiberCmp D).Linear R := by
  intro r z
  change _ = r • _
  refine DG.Hom.Fiber.ext (eval_ext fun i => ?_) (eval_ext fun i => ?_)
  all_goals simp [get_fiberCmp_fst, get_fiberCmp_snd, smul_tw]
  all_goals rfl

lemma fiber_fst_tw (k : ℤ) (z : α.fiber.obj X) : (tw k z).1 = tw k z.1 :=
  map_tw (α.fiberFst.app X) k z

lemma fiber_snd_tw (k : ℤ) (z : α.fiber.obj X) : (tw k z).2 = tw k z.2 :=
  map_tw (α.fiberSnd X) k z

lemma fiberCmp_in (y) :
    α.fiberCmp D (α.fiberIn.eval D y) = (α.eval D).fiberIn y := by
  refine DG.Hom.Fiber.ext (eval_ext fun i => ?_) (eval_ext fun i => ?_)
  all_goals simp [get_fiberCmp_fst, get_fiberCmp_snd, fiber_fst_tw, fiber_snd_tw]
  all_goals rfl

lemma fiberCmp_natural {D E : Dia C} (f : D.Hom E k) (z) :
    α.fiberCmp D (f.eval α.fiber z) =
      (α.eval E).fiberMap (α.eval D) (f.eval T) (f.eval U)
        (α.eval_natural f) (α.fiberCmp E z) := by
  rw [DG.Hom.fiberMap_apply, fiberCmp_fst, fiberCmp_snd]
  refine DG.Hom.Fiber.ext (α.fiberFst.eval_natural f z)
    (show α.fiberSndEval D (f.eval α.fiber z) =
      tw k (f.eval U (α.fiberSndEval E z)) from eval_ext fun i => ?_)
  rw [get_fiberSndEval, Dia.Hom.get_eval, map_tw, tw_pi_apply, Dia.Hom.get_eval,
    Word.map_run, Word.tw_run, Word.tw_run]
  refine (f.deg i).congr fun b hb => ?_
  rw [get_fiberSndEval, map_tw, hb, add_comm, tw_add_apply]
  rfl

variable (β : V.Hom W) (s : T.Hom V k) (t : U.Hom W k)
  (h : ∀ X x, β.app X (s.app X x) = t.app X (α.app X x))

include h in
lemma eval_sq (x) :
    β.eval D (s.eval D x) = t.eval D (α.eval D x) :=
  eval_ext fun _ => by simp [h]

lemma fiberCmp_sq (z) :
    β.fiberCmp D ((α.fiberMap β s t h).eval D z) =
      (α.eval D).fiberMap (β.eval D) (s.eval D) (t.eval D)
        (α.eval_sq D β s t h) (α.fiberCmp D z) := by
  rw [DG.Hom.fiberMap_apply]
  refine DG.Hom.Fiber.ext (eval_ext fun i => ?_) (eval_ext fun i => ?_)
  · simp [get_fiberCmp_fst, fiber_fst_tw]
    rfl
  · simp [get_fiberCmp_snd, fiber_snd_tw]
    rw [tw_comm k, tw_comm (D.deg i), tw_comm k]
    rfl

lemma fiberCmp_qi : (α.fiberCmp D).QI :=
  DG.Hom.qi_of_bijective _ (α.fiberCmp_bijective D)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Hom.qi_sq_iff {A B C D : DG} {i j k l : ℤ}
    {f : A.Hom B i} {g : B.Hom D j} {s : A.Hom C k} {t : C.Hom D l}
    (e : ∀ x, g (f x) = t (s x)) (hg : g.QI) (hs : s.QI) :
    f.QI ↔ t.QI := by
  have E : g.H ∘ f.H = t.H ∘ s.H :=
    funext (DG.Hom.H_comm e)
  rw [DG.Hom.QI, DG.Hom.QI, ← hg.bijective.of_comp_iff', E, hs.bijective.of_comp_iff]

lemma eval_fiberMap_qi
    (p : ∀ i, ((α.app (D.X i)).fiberMap (β.app _) (s.app _) (t.app _) (h _)).QI) :
    ((α.eval D).fiberMap (β.eval D) (s.eval D) (t.eval D)
      (α.eval_sq D β s t h)).QI :=
  (DG.Hom.qi_sq_iff (α.fiberCmp_sq D β s t h) (β.fiberCmp_qi D) (α.fiberCmp_qi D)).mp
    ((α.fiberMap β s t h).eval_qi D p)

end Eval

end Theory.Hom
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
