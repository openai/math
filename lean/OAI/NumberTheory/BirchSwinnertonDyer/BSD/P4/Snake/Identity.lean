module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Triple.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L M : Finset ι} {i j k : ι} {F G : List (Edge ι)}

namespace PosSys

lemma acyclic (X : PosSys S (CochainComplex C ℤ) K) (d : T)
    (h : ∀ ⦃i⦄ (hi : i ∈ K), ((X.v hi).obj.obj (d + -(S.prev K i : T))).Acyclic) :
    (X.tuple.obj.obj d).Acyclic :=
  X.filtered _ d HomologicalComplex.acyclic_of_isZero (fun s => s.les.acyclic₂) h

lemma Hom.quasiIso {X Y : PosSys S (CochainComplex C ℤ) K} (a : Hom [] X Y) (d : T)
    (h : ∀ ⦃i⦄ (hi : i ∈ K), QuasiIso ((a.v hi).hom.app (d + -(S.prev K i : T)))) :
    QuasiIso ((a.map .nil).hom.app d) := by
  induction K using Snoc.induction with
  | empty =>
    have : IsIso ((a.map .nil).hom) := X.isZero.isIso Y.isZero _
    infer_instance
  | step L K j w ih =>
    have hs := ih (a.sub w.sub) fun i hi => by
      rw [← w.prev hi]
      exact h (w.sub hi)
    have ht := h w.mem
    rw [w.prev_last] at ht
    have ladder := ((X.step w).ses.app d).ladder ((Y.step w).ses.app d)
      ((twMap (a.v w.mem).hom _).app d) ((a.map .nil).hom.app d)
      (((a.sub w.sub).map .nil).hom.app d)
      (NatTrans.congr_app (a.gr w).symm d)
      (NatTrans.congr_app (a.map_res_hom w.sub) d)
    exact ladder.quasiIso₂ ht hs

end PosSys

namespace NegSys

lemma acyclic (X : NegSys S (CochainComplex C ℤ) K) (d : T)
    (h : ∀ ⦃i⦄ (hi : i ∈ K), ((X.v hi).obj.obj (d + (S.prev K i : T))).Acyclic) :
    (X.tuple.obj.obj d).Acyclic :=
  X.filtered _ d HomologicalComplex.acyclic_of_isZero (fun s => s.les.acyclic₂) h

lemma Hom.quasiIso {X Y : NegSys S (CochainComplex C ℤ) K} (a : Hom [] X Y) (d : T)
    (h : ∀ ⦃i⦄ (hi : i ∈ K), QuasiIso ((a.v hi).hom.app (d + (S.prev K i : T)))) :
    QuasiIso ((a.map .nil).hom.app d) := by
  induction K using Snoc.induction with
  | empty =>
    have : IsIso ((a.map .nil).hom) := X.isZero.isIso Y.isZero _
    infer_instance
  | step L K j w ih =>
    have hs := ih (a.sub w.sub) fun i hi => by
      rw [← w.prev hi]
      exact h (w.sub hi)
    have ht := h w.mem
    rw [w.prev_last] at ht
    have ladder := ((X.step w).ses.app d).ladder ((Y.step w).ses.app d)
      (((a.sub w.sub).map .nil).hom.app d) ((a.map .nil).hom.app d)
      ((twMap (a.v w.mem).hom _).app d)
      (NatTrans.congr_app (a.map_res_hom w.sub).symm d)
      (NatTrans.congr_app (a.gr w) d)
    exact ladder.quasiIso₂ hs ht

end NegSys

variable {I J A B : Finset ι}

lemma Eval.quasiIso_back {G : PGrid S (CochainComplex C ℤ) I J}
    {W : NegSys S (CochainComplex C ℤ) J} (E : Eval G W) (d : T)
    (h : ∀ ⦃i⦄ (hi : i ∈ J),
      ((W.v hi).obj.obj (d + (S.prev J i : T) + -(S.div I i : T))).Acyclic) :
    QuasiIso (E.back.hom.app d) :=
  E.short.quasiIso d fun _ hi =>
    ((E.atRow hi).shape.ses.app _).les.quasiIso_g_iff.mpr (h hi)

lemma Coeval.quasiIso_back {G : NGrid S (CochainComplex C ℤ) I J}
    {W : PosSys S (CochainComplex C ℤ) J} (E : Coeval G W) (d : T)
    (h : ∀ ⦃i⦄ (hi : i ∈ J),
      ((W.v hi).obj.obj (d + -(S.prev J i : T) + (S.div I i : T))).Acyclic) :
    QuasiIso (E.back.hom.app d) :=
  E.short.quasiIso d fun _ hi =>
    ((E.atRow hi).shape.ses.app _).les.quasiIso_f_iff.mpr (h hi)

namespace Triple

/-- Critical-cell vanishing criterion.

* `eval`: minus the full star from L; other twists miss L.
* `coeval`, `joint`: plus the full star from A; other twists miss A.

In particular the marked vertex (the cell being tested) is never in
the contracting list of the corresponding condition.
-/
structure Vanish (X : Triple S (CochainComplex C ℤ) L A B) (d : T) : Prop where
  eval {i a : ι} (hi : i ∈ B) (ha : a ∈ A) :
    ((X.right.v hi).obj.obj
      (d + -(S.prev B i : T) + S.prev A a + -(S.div L a : T))).Acyclic
  coeval {x i : ι} (hi : i ∈ B) (hx : x ∈ L) :
    ((X.left.v hx).obj.obj
      (d + -(S.prev B i : T) + S.div A i + -(S.prev L x : T))).Acyclic
  joint {x i : ι} (hi : i ∈ B) (hx : x ∈ L ∪ B) :
    ((X.joint.v hx).obj.obj
      (d + -(S.prev B i : T) + S.div A i + -(S.prev (L ∪ B) x : T))).Acyclic

variable (X : Triple S (CochainComplex C ℤ) L A B) {d : T} (h : X.Vanish d)
include h

lemma quasiIso_alpha : QuasiIso (X.alpha.hom.app d) :=
  X.project.quasiIso d fun _ hi =>
    (X.ev hi).quasiIso_back _ fun _ ha => h.eval hi ha

lemma quasiIso_beta : QuasiIso (X.beta.hom.app d) :=
  X.coeval.quasiIso_back d fun _ hi =>
    X.left.acyclic _ fun _ hx => h.coeval hi hx

lemma quasiIso_beta' : QuasiIso (X.beta'.hom.app d) :=
  X.refined.quasiIso_back d fun _ hi =>
    X.joint.acyclic _ fun _ hx => h.joint hi hx

lemma relation {D : Type*} [Category* D] (M : CochainComplex C ℤ ⥤ D)
    (m : ∀ {U V} (f : U ⟶ V), QuasiIso f → IsIso (M.map f))
    {U : D}
    (y : U ⟶ M.obj (X.joint.tuple.obj.obj d))
    (z : U ⟶ M.obj (X.tip.base.tuple.obj.obj d))
    (w : y ≫ M.map (X.jointLeft.hom.app d) ≫ M.map (X.d.hom.app d) =
      z ≫ M.map (X.alpha.hom.app d) ≫ M.map (X.beta.hom.app d)) :
    y ≫ M.map (X.jointRight.hom.app d) = z ≫ M.map (X.e.hom.app d) :=
  X.relation_of_iso ((evaluation _ _).obj d ⋙ M)
    (m _ (X.quasiIso_alpha h)) (m _ (X.quasiIso_beta h)) (m _ (X.quasiIso_beta' h))
    y z w

end Triple

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
