import OAI.CategoryTheory.DG.BimoduleGraph.ExternalProduct
import OAI.CategoryTheory.DG.Grassmann.BimoduleActions
import OAI.CategoryTheory.DG.Grassmann.ModuleActions

/-!
A module over a tensor product determines a bimodule with one opposite action. Representing classes
give a marked arrow into the opposite category.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

variable {ι : Type} {A B C D : DG.DGCat}

def toBimodule (m : DGModule (A ⊗ B)) : Morita.Bimodule A.marked.dg (DGCat.opp.obj B).marked.dg :=
  (column m).split (A := A.marked.dg) (B := B.marked.dg) ()

open Grassmann

def fst (A : DG.DGCat) (j : B.Obj) : A ⟶ A ⊗ B :=
  A.marked.dg.leftFactor B.marked.dg j

def snd (i : A.Obj) (B : DG.DGCat) : B ⟶ A ⊗ B :=
  A.marked.dg.rightFactor B.marked.dg i

open scoped symmDiff

lemma comparison_fst (j : B.Obj) {i k : A.Obj} (a : GrassmannHom A i k) :
    Grassmann.via (fst A j) a = Grassmann.tensorHom a (ident B j) := by
  induction a using Grassmann.induction with
  | add _ _ h k =>
    rw [(evenLinear_via _).add, h, k]
    exact ((evenLinear_tensorHom_left _).add ..).symm
  | gen s v h =>
    unfold ident Grassmann.tensorHom
    rw [via_monomial, pair_monomial h (paritySign_invariant B.unit_deg), wedgeSign_empty_right,
        one_smul,
      show s ∆ ∅ = s from symmDiff_bot _]
    rfl

lemma comparison_snd (i : A.Obj) {j l : B.Obj} (b : GrassmannHom B j l) :
    Grassmann.via (snd i B) b = Grassmann.tensorHom (ident A i) b := by
  induction b using Grassmann.induction with
  | add _ _ h k =>
    rw [(evenLinear_via _).add, h, k]
    exact ((evenLinear_tensorHom_right _).add ..).symm
  | gen s v h =>
    unfold ident Grassmann.tensorHom
    rw [via_monomial, pair_monomial (paritySign_invariant A.unit_deg) h, wedgeSign_empty, one_smul,
      show ∅ ∆ s = s from bot_symmDiff _]
    rfl

lemma toBimodule_l (m : DGModule (A ⊗ B)) {i k : A.Obj} (j : B.Obj)
    (a : GrassmannHom A i k) (x : GrassmannFiber m (i, j)) :
    leftAct (toBimodule m) (j := j) a x = Grassmann.act m (Grassmann.tensorHom a (ident B j))
      x := by
  rewrite [← comparison_fst]
  exact act_restrict (fst A j) m a x

lemma toBimodule_r (m : DGModule (A ⊗ B)) (i : A.Obj) {j l : B.Obj}
    (x : GrassmannFiber m (i, j)) (b : GrassmannHom B j l) :
    rightAct (toBimodule m) (i := i) x (op b) = Grassmann.act m (Grassmann.tensorHom (ident A i) b)
      x := by
  rewrite [← comparison_snd]
  exact (bi_transform ((DGModule.restrict (snd i B) m).act j l) b x).trans
    (act_restrict (snd i B) m b x)

attribute [local irreducible] Grassmann.act leftAct rightAct Grassmann.map

def toBimoduleMap {m n : DGModule (A ⊗ B)} (f : m ⟶ n) :
    Morita.BimoduleMap (toBimodule m) (toBimodule n) :=
  bimoduleHom (toBimodule m) (toBimodule n) (fun i j => (DGModule.ev (A := A ⊗ B) (i, j)).map f) (by
    intro i k j a x
    erw [toBimodule_l m, toBimodule_l n]
    exact send_act f (Grassmann.tensorHom a (ident B j)) x) (by
    intro i j l x b
    let b' : GrassmannHom B _ _ := unop (A := B) b
    rewrite [← op_unop (A := B) b]
    erw [toBimodule_r m i x b', toBimodule_r n i _ b']
    exact send_act f (Grassmann.tensorHom (ident A i) b') x)

section Restrict

variable (f : A ⟶ C) (g : B ⟶ D) (p : Morita.Bimodule C.marked.dg D.marked.dg)

def res : Morita.Bimodule A.marked.dg B.marked.dg := p.res (toFun f) (toFun g)

lemma lact_res {i k : A.Obj} (j : B.Obj) (a : GrassmannHom A i k)
    (x : Grassmann.BimoduleFiber (BimoduleGraph.res f g p) i j) :
    leftAct (BimoduleGraph.res f g p) a x = leftAct p (j := g.obj j) (Grassmann.via f a) x := by
  have h :=
    (pair_naturality_iff ((BimoduleGraph.res f g p).pairLeft i k j) (p.pairLeft (f.obj i) (f.obj k)
          (g.obj j))
    (viaHom f i k) (𝟙 _) (𝟙 _)).mpr (by intros; rfl) a x
  erw [Grassmann.map_id, Grassmann.map_id] at h
  unfold leftAct
  exact h

lemma ract_res (i : A.Obj) {j l : B.Obj} (x : Grassmann.BimoduleFiber (BimoduleGraph.res f g p) i j)
    (b : GrassmannHom B l j) :
    rightAct (BimoduleGraph.res f g p) x b = rightAct p (i := f.obj i) x (Grassmann.via g b) := by
  have h :=
    (pair_naturality_iff ((BimoduleGraph.res f g p).pairRight i j l)
        (p.pairRight (f.obj i) (g.obj j) (g.obj l))
    (𝟙 _) (viaHom g l j) (𝟙 _)).mpr (by intros; rfl) x b
  erw [Grassmann.map_id, Grassmann.map_id] at h
  unfold rightAct
  exact h

end Restrict

section

private lemma pair_ext {X Y Z : Cochain} {p q : Pairing X Y Z} (e : bi p = bi q) : p = q := by
  have h := (map_pair_eq_iff (tensorLiftOfPair p) (tensorLiftOfPair q)).mp (congrFun₂ e)
  cases p; cases q; rw [Pairing.mk.injEq]
  exact LinearMap.ext fun _ => LinearMap.ext fun _ => h _ _

lemma mat_ext {I J : Type} {U : Morita.IndexedCategory I} {V : Morita.IndexedCategory J}
    {p q : Morita.Bimodule U V}
    (e : p.underlying.C = q.underlying.C)
    (left : ∀ (i k : I) (j : J), HEq (leftAct p (i := i) (i' := k) (j := j))
      (leftAct q (i := i) (i' := k) (j := j)))
    (right : ∀ (i : I) (j l : J), HEq (rightAct p (i := i) (j := j) (j' := l))
      (rightAct q (i := i) (j := j) (j' := l))) :
    p = q := by
  rcases p with ⟨⟨_, _, _, _⟩, _⟩
  rcases q with ⟨⟨_, _, _, _⟩, _⟩
  cases e
  rw [Morita.Bimodule.mk.injEq, Bimodule.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_, heq_of_eq ?_⟩
  · unfold rightAct at right
    exact funext fun _ => funext fun _ => funext fun _ => BimoduleGraph.pair_ext
      (eq_of_heq (right ..))
  · unfold leftAct at left
    exact funext fun _ => funext fun _ => funext fun _ => BimoduleGraph.pair_ext
      (eq_of_heq (left ..))

end

lemma toBimodule_res (f : A ⟶ C) (g : B ⟶ D) (m : DGModule (C ⊗ D)) :
    toBimodule (DGModule.restrict (f ⊗ₘ g) m) = BimoduleGraph.res f (DGCat.opp.map g)
      (toBimodule m) := by
  refine mat_ext rfl ?_ ?_
  · intro i k j
    apply heq_of_eq; funext a x
    erw [lact_res, toBimodule_l (DGModule.restrict (f ⊗ₘ g) m) j a x,
      toBimodule_l m (g.obj j) (Grassmann.via f a) x, act_restrict,
      via_tensorHom, via_ident]
  · intro i j l
    apply heq_of_eq; funext x b
    erw [ract_res]
    rewrite [← op_unop (A := B) b]
    erw [via_opp_op, toBimodule_r (DGModule.restrict (f ⊗ₘ g) m) i x (unop (A := B) b),
      toBimodule_r m (f.obj i) x (Grassmann.via g (unop (A := B) b)), act_restrict,
      via_tensorHom, via_ident]

lemma ClassZigzag.toBimodule_aux {m n : DGModule (A ⊗ B)} {x : ι → FiberClass m}
    {y : ι → FiberClass n}
    (h : ClassZigzag x y) : ∃ z : Morita.DerivedMap (toBimodule m) (toBimodule n), ∀ k,
      (⟨(x k).obj, z.cohomMap (i := (x k).obj.1) (j := (x k).obj.2) (x k).val⟩ : FiberClass n) =
        y k := by
  induction h with
  | fwd f =>
    refine ⟨(toBimoduleMap f).toZigzag, fun k => ?_⟩
    rewrite [Morita.BimoduleMap.toZigzag_h]
    rfl
  | @bwd m n f w x =>
    refine ⟨.backward (toBimoduleMap f) (fun _ _ => w _), fun k => ?_⟩
    have e : (x k).map f = ⟨(x k).obj, (toBimoduleMap f).mapCohomology
        (i := (x k).obj.1) (j := (x k).obj.2) (x k).val⟩ := rfl
    beta_reduce; rewrite [e]
    dsimp only
    rw [Morita.Zigzag.backward_cohomMap, Morita.CohomologyMap.inv_apply]
  | trans _ _ h k =>
    obtain ⟨z, hz⟩ := h
    obtain ⟨z', hz'⟩ := k
    exact ⟨z.trans z', fun i => by rw [← hz', ← hz, Morita.Zigzag.trans_cohomMap]⟩

lemma toBimodule_into {m n : DGModule (A ⊗ B)} (i : ι → A.Obj) (j : ι → B.Obj)
    (a : ∀ k, fiber m (i k, j k)) (b : ∀ k, fiber n (i k, j k))
    (h : ClassZigzag (fun k => (⟨_, a k⟩ : FiberClass m)) (fun k => (⟨_, b k⟩ : FiberClass n)))
    {p : Morita.Bimodule A.marked.dg (DGCat.opp.obj B).marked.dg} (e : toBimodule n = p)
    (v : ∀ k, p.cohomology (i k) (j k)) (eh : HEq b v) :
    ∃ z : Morita.DerivedMap (toBimodule m) p, ∀ k, z.cohomMap (i := i k) (j := j k) (a k) =
      v k := by
  subst e; obtain rfl := eq_of_heq eh
  obtain ⟨z, hz⟩ := h.toBimodule_aux
  exact ⟨z, fun k => val_inj (m := n) (i := (i k, j k)) (hz k)⟩

end BimoduleGraph

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph
open MarkedDG MonoidalCategory

attribute [local irreducible] Cochain.coh BigradedDG.tensor

section Mat

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

def Presents (p : Morita.Bimodule A B) (a : I → J) (x : ∀ i, p.cohomology i (a i)) : Prop :=
  (∀ i, Morita.Homogeneous 0 (x i)) ∧ (∀ i j, Bijective (fun b : B.cohomHom j (a i) => p.rightAction
        (x i) b))

lemma res_right (g : Morita.DGFunctor B C) (q : Morita.Bimodule A C) {i : I} {j l : J}
    (x : (q.resR g).cohomology i j) (b : B.cohomHom l j) :
    (q.resR g).rightAction x b = q.rightAction x ((strict g).map b) := by
  rw [strict_map]
  obtain ⟨_, _, rfl⟩ := (B.homComplex ..).surj b
  obtain ⟨_, _, rfl⟩ := ((q.resR g).c ..).surj x
  rfl

lemma presents_back (p : Morita.Bimodule A B) (a : I → J) (x : ∀ i, p.cohomology i (a i))
    (g : Morita.DGFunctor B C) (ff : QuasiFullyFaithful (strict g))
    (Q : Morita.QuasiFunctor A C (fun i => g.obj (a i)))
    (e : p = Q.bimodule.resR g) (he : HEq x Q.mark) :
    Presents p a x := by
  subst e; obtain rfl := eq_of_heq he
  refine ⟨Q.degree_mark, fun i j => ?_⟩
  simp only [res_right]
  exact (Q.universal i (g.obj j)).comp (ff ..)

lemma post_of_heq {a : I → J} {b : I → K}
    (P : Morita.QuasiFunctor A B a) (g : Morita.DGFunctor B C) (Q : Morita.QuasiFunctor A C b)
    (z : Morita.DerivedMap P.bimodule (Q.bimodule.resR g))
    (e : ∀ i, g.obj (a i) = b i)
    (mark : ∀ i, HEq (z.cohomMap (P.mark i)) (Q.mark i)) :
    P.markedMap ≫ strict g = Q.markedMap := by
  obtain rfl := funext e
  exact post P g Q z (fun i => eq_of_heq (mark i))

lemma post_of_restriction {a : I → J} (P : Morita.QuasiFunctor A B a)
    (g : Morita.DGFunctor B C) (Q : Morita.QuasiFunctor A C (fun i => g.obj (a i)))
    (e : P.bimodule = Q.bimodule.resR g) (mark : HEq P.mark Q.mark) :
    P.markedMap ≫ strict g = Q.markedMap := by
  rcases P with ⟨_, _, _, _⟩; dsimp only at e mark
  subst e; obtain rfl := eq_of_heq mark
  refine post _ g Q (Morita.BimoduleMap.id _).toZigzag (fun i => ?_)
  rw [Morita.BimoduleMap.toZigzag_h, Morita.BimoduleMap.id_h]

end Mat

variable {X Y X' Y' : MarkedDG}

structure Graph (X Y : MarkedDG) where
  rep : DGModule (X.dgCat ⊗ Y.dgCat)
  obj : X.Obj → Y.Obj
  generator : ∀ i, fiber rep (i, obj i)
  presents : Presents (toBimodule rep) obj generator

namespace Graph

def fiberClass (p : Graph X Y) (i : X.Obj) : FiberClass p.rep := ⟨_, p.generator i⟩

def arrow (p : Graph X Y) : Morita.QuasiFunctor X.dg (opp.obj Y).dg p.obj :=
  ⟨toBimodule p.rep, p.generator, p.presents.1, p.presents.2⟩

def hom (p : Graph X Y) : X ⟶ opp.obj Y := p.arrow.markedMap

lemma strict_rule (f : X.dgCat ⟶ X'.dgCat) (g : Y.dgCat ⟶ Y'.dgCat)
    (p : Graph X Y) (q : Graph X' Y')
    (h : RelatesClasses (strict (f ⊗ₘ g)) p.fiberClass (fun i => q.fiberClass (f.obj i))) :
    p.hom ≫ opp.map (strict g) = strict f ≫ q.hom := by
  obtain ⟨b, eb, hb⟩ := (relatesClasses_strict (f ⊗ₘ g) q.rep _ _).mp h
  let Q := q.arrow.res (toFun f)
  let v : Morita.DGFunctor (opp.obj Y).dg (opp.obj Y').dg := toFun (DGCat.opp.map g)
  have es : toBimodule (DGModule.restrict (f ⊗ₘ g) q.rep) = Q.bimodule.resR v :=
    toBimodule_res f g q.rep
  obtain ⟨z, hz⟩ := toBimodule_into (m := p.rep) (n := DGModule.restrict (f ⊗ₘ g) q.rep)
    id p.obj p.generator b hb es b HEq.rfl
  rewrite [opp_strict]
  refine (post_of_heq p.arrow v Q z ?_ ?_).trans (res_marked ..)

  · exact fun i => congrArg (fun x => x.obj.2) (congrFun eb.symm i)
  · exact fun i => (heq_of_eq (hz i)).trans (FiberClass.mk.inj (congrFun eb.symm i)).2

def pullRoof {f : X ⟶ X'} {g : Y ⟶ Y'} (p : Graph X Y) (c : StrictLeftRoof f)
    (d : StrictLeftRoof g) :
    Graph c.dg.indexed d.dg.indexed where
  rep := DGModule.restrict (c.left ⊗ₘ d.left) p.rep
  obj := p.obj
  generator := p.generator
  presents := by
    let Q := p.arrow.res (toFun c.left)
    have ff : QuasiFullyFaithful (strict (DGCat.opp.map d.left)) := by
      rw [← opp_strict, qff_opp]
      exact d.qff
    exact presents_back (toBimodule (DGModule.restrict (c.left ⊗ₘ d.left) p.rep)) p.obj p.generator
      (toFun (DGCat.opp.map d.left)) ff Q
      (toBimodule_res c.left d.left p.rep) HEq.rfl

theorem rule (f : X ⟶ X') (g : Y ⟶ Y')
    (p : Graph X Y) (q : Graph X' Y')
    (h : RelatesClasses (f ⊗ₘ g) p.fiberClass (fun i => q.fiberClass (f.obj i))) :
    p.hom ≫ opp.map g = f ≫ q.hom := by
  obtain ⟨c⟩ := strictLeftRoof f
  obtain ⟨d⟩ := strictLeftRoof g
  let r := p.pullRoof c d
  have hl : RelatesClasses (strict (c.left ⊗ₘ d.left)) r.fiberClass p.fiberClass :=
    restrictClass_canonicalLift (c.left ⊗ₘ d.left) p.rep (fun i => (i, p.obj i)) p.generator
  have hr := hl.comp h
  rewrite [strict_tensor, tensorHom_comp_tensorHom, c.comm, d.comm, ← strict_tensor] at hr
  have L := strict_rule (X := c.dg.indexed) (Y := d.dg.indexed) (X' := X) (Y' := Y)
    c.left d.left r p hl
  have R := strict_rule (X := c.dg.indexed) (Y := d.dg.indexed) (X' := X') (Y' := Y')
    c.right d.right r q hr
  have := c.isIso
  apply (cancel_epi (strict c.left)).mp
  rw [← assoc, ← L, assoc, ← Functor.map_comp, d.comm, R, ← c.comm, assoc]

end Graph

section

private lemma exchange {U V W : Cochain} (p : Pairing U V W) (a : Morita.Cohomology U)
    (b : Morita.Cohomology V) (hb : Morita.Homogeneous 0 b) : p.braided.H.e b a = p.H.e a b := by
  induction a using U.coh.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ h => rw [Pairing.braided_H _ h hb,koszulSign_zero,one_smul]

variable (X Y : MarkedDG) (m : DGModule (X.dgCat ⊗ Y.dgCat))

lemma left_action {i k : X.Obj} {j : Y.Obj} (a : X.dg.cohomHom i k) (x : fiber m (i, j)) :
    (toBimodule m).leftAction (j := j) a x = act (m := m) (pair a (Y.dg.one j)) x := by
  obtain ⟨_, _, rfl⟩ := (X.dg.homComplex ..).surj a
  obtain ⟨_, _, rfl⟩ := (m.C ..).surj x
  rfl

lemma right_action {i : X.Obj} {j l : Y.Obj} (x : fiber m (i, j)) (hx : Morita.Homogeneous 0 x)
    (b : Y.dg.cohomHom j l) :
    (toBimodule m).rightAction (i := i) x (Morita.opposite Y.dg b) = act (m := m)
      (pair (X.dg.one i) b) x := by
  refine (exchange ((DGModule.restrict (snd (A := X.dgCat) i Y.dgCat) m).act j l) b x hx).trans ?_
  obtain ⟨_, _, rfl⟩ := (Y.dg.homComplex ..).surj b
  obtain ⟨_, _, rfl⟩ := (m.C ..).surj x
  rfl

lemma presents (r : X.Obj → Y.Obj) (x : ∀ i, fiber m (i, r i))
    (gr : ∀ i, Morita.Homogeneous 0 (x i))
    (univ : ∀ i j, Bijective (fun b : Y.dg.cohomHom (r i) j =>
      act (m := m) (pair (X.dg.one i) b) (x i))) :
    Presents (toBimodule m) r x := by
  refine ⟨gr, fun i j => ?_⟩
  have h := univ i j
  simp_rw [← right_action X Y m (x i) (gr i)] at h
  exact h

end

lemma Graph.map_eq (p : Graph X Y) {i k : X.Obj} (a : X.dg.cohomHom i k)
    (b : Y.dg.cohomHom (p.obj k) (p.obj i))
    (e : act (m := p.rep) (pair a (Y.dg.one (p.obj i))) (p.generator i) =
      act (m := p.rep) (pair (X.dg.one k) b) (p.generator k)) :
    p.hom.map a = Morita.opposite Y.dg b := by
  unfold Graph.hom
  rw [marked_map]
  apply (p.arrow.universal k (p.obj i)).injective
  beta_reduce
  rewrite [p.arrow.lift_mark]
  rewrite [← left_action X Y p.rep, ← right_action X Y p.rep _ (p.presents.1 k)] at e
  exact e

end BimoduleGraph

end

end OAI.CategoryTheory.DG
