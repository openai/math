import OAI.CategoryTheory.DG.ActionAdjunctions
import OAI.CategoryTheory.DG.BeckChevalley.Cancellation

/-!
Graded adjunctions test the Beck–Chevalley condition for action squares on marked generators.
-/

/-! Simultaneous pasting, tensor and Morita cube. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open MonoidalCategory _root_.OAI.CategoryTheory.DG.DGCat

namespace TwoSidedBeckChevalley

variable {A B C X Y Z : DG.DGCat}
    {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

theorem sq (h : TwoSidedBeckChevalley s t u v) : CommSq s t u v := h.fst.sq

theorem horiz {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
    (h : TwoSidedBeckChevalley s t u v) (h' : TwoSidedBeckChevalley s' u u' v') :
    TwoSidedBeckChevalley (s ≫ s') t u' (v ≫ v') :=
  ⟨h.fst.horiz h'.fst, h.snd.vert h'.snd⟩

theorem vert {t' : Y ⟶ B} {u' : Z ⟶ C} {v' : B ⟶ C}
    (h : TwoSidedBeckChevalley s t u v) (h' : TwoSidedBeckChevalley v t' u' v') :
    TwoSidedBeckChevalley s (t ≫ t') (u ≫ u') v' :=
  (h.swap.horiz h'.swap).swap

theorem weakEquivalence_horiz (w : CommSq s t u v) (hs : WeakEq s) (hv : WeakEq v) :
    TwoSidedBeckChevalley s t u v :=
  ⟨BeckChevalley.morita_horiz w hs hv, BeckChevalley.morita_vert w.flip hs hv⟩

theorem weakEquivalence_vert (w : CommSq s t u v) (ht : WeakEq t) (hu : WeakEq u) :
    TwoSidedBeckChevalley s t u v :=
  (weakEquivalence_horiz w.flip ht hu).swap

theorem id_horiz (t : A ⟶ Y) : TwoSidedBeckChevalley (𝟙 A) t t (𝟙 Y) :=
  weakEquivalence_horiz ⟨by simp⟩ (WeakEq.id _) (WeakEq.id _)

theorem id_vert (s : A ⟶ X) : TwoSidedBeckChevalley s (𝟙 A) (𝟙 X) s :=
  (id_horiz s).swap

section
variable {A' X' Y' Z' : DG.DGCat}
    {s' : A' ⟶ X'} {t' : A' ⟶ Y'} {u' : X' ⟶ Z'} {v' : Y' ⟶ Z'}

theorem tensor (h : TwoSidedBeckChevalley s t u v) (h' : TwoSidedBeckChevalley s' t' u' v') :
    TwoSidedBeckChevalley (s ⊗ₘ s') (t ⊗ₘ t') (u ⊗ₘ u') (v ⊗ₘ v') :=
  ⟨h.fst.tensor h'.fst, h.snd.tensor h'.snd⟩

theorem compare (w : CommSq s t u v) (h : TwoSidedBeckChevalley s' t' u' v')
    {a : A ⟶ A'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}
    (ha : WeakEq a) (hx : WeakEq x) (hy : WeakEq y) (hz : WeakEq z)
    (hs : s ≫ x = a ≫ s') (ht : t ≫ y = a ≫ t')
    (hu : u ≫ z = x ≫ u') (hv : v ≫ z = y ≫ v') :
    TwoSidedBeckChevalley s t u v :=
  ⟨(BeckChevalley.morita_iff w h.sq ha hx hy hz hs ht hu hv).mpr h.fst,
   (BeckChevalley.morita_iff w.flip h.sq.flip ha hy hx hz ht hs hv hu).mpr h.snd⟩

end

theorem pre {e : B ⟶ A} (k : WeakEq e) (h : TwoSidedBeckChevalley s t u v) :
    TwoSidedBeckChevalley (e ≫ s) (e ≫ t) u v :=
  compare ⟨by rw [assoc, assoc, h.sq.w]⟩ h k (WeakEq.id _) (WeakEq.id _) (WeakEq.id _)
    (comp_id _) (comp_id _) (by simp) (by simp)

variable (a : A.Obj) {f : A ⟶ Y}

theorem point (hf : WeakEq f) :
    TwoSidedBeckChevalley (DGCat.point a) (𝟙 _) f (DGCat.point (f.obj a)) :=
  weakEquivalence_vert ⟨by rw [id_comp, DGCat.point_comp]⟩ (WeakEq.id _) hf

theorem leftPt (hf : WeakEq f) (g : B ⟶ C) :
    TwoSidedBeckChevalley (DGCat.leftPt a B) g (f ⊗ₘ g) (DGCat.leftPt (f.obj a) C) := by
  unfold DGCat.leftPt
  refine horiz ?_ ((TwoSidedBeckChevalley.point a hf).tensor (id_horiz g))
  apply weakEquivalence_horiz _ (WeakEq.iso _) (WeakEq.iso _)
  constructor
  rw [id_tensorHom, leftUnitor_inv_naturality]

end TwoSidedBeckChevalley

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open MonoidalCategory Function

namespace BarGluing

abbrev qLine (n : ℤ) := Morita.quantumShift n (𝟙_ Cochain)

namespace qLine
variable (n : ℤ)

def gen : GrassmannH (qLine n) := GrassmannH.shift n GrassmannH.unitVec

variable (P : Cochain)

open GrassmannH

private def removeShift : GrassmannH (P ⊗ qLine n) → GrassmannH P :=
  fun x => Grassmann.tensorLift
    (fun (a : GrassmannH P) (b : GrassmannH (qLine n)) =>
        arrow (ρ_ _).hom (GrassmannH.pair a (unshift n b)))
    (by intro; fun_prop)
    (by intro; fun_prop)
    (Grassmann.map (μ _ _).inv x)

private theorem evenLinear_removeShift : EvenLinear (removeShift n P) :=
  (Grassmann.evenLinear_tensorLift ..).comp (Grassmann.evenLinear_map ..)

private theorem removeShift_gen (x : GrassmannH P) :
    removeShift n P (GrassmannH.pair x (gen n)) = x := by
  rw [removeShift, GrassmannH.pair, Grassmann.map_hom_inv, Grassmann.tensorLift_pair, gen,
      unshift_shift, arrow_rightUnitor]

theorem pair_bijective :
    Bijective (fun x : GrassmannH P => GrassmannH.pair x (gen n)) := by
  refine ⟨LeftInverse.injective (removeShift_gen n P), fun y => ⟨removeShift n P y, ?_⟩⟩
  revert y
  have hs := evenLinear_removeShift n P
  apply GrassmannH.pair_ext
  · exact (evenLinear_pair_left _).comp hs
  · exact EvenLinear.id
  · intro a b
    obtain ⟨b, rfl⟩ := (shift_bijective n).surjective b
    revert b
    apply GrassmannH.unitVec_ext
    · exact (evenLinear_pair_left _).comp (hs.comp ((evenLinear_pair_right _).comp
            (evenLinear_shift _)))
    · exact (evenLinear_pair_right _).comp (evenLinear_shift _)
    · rw [← gen, removeShift_gen]

private theorem all_mem (x : qLine n) : x ∈ (qLine n).G (0, n) := by
  change x ∈ (𝟙_ Cochain).G (_ - _)
  rw [sub_self]
  exact DGCat.TensorUnit.mem_degree_zero _

variable {P}

private def fromGen {p : P} (g : p ∈ P.G (0, n)) (h : P.d p = 0) : qLine n ⟶ P where
  map := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight p
  comm x := by
    change (0 : ℂ) • p = P.d ((show ℂ from x) • p)
    rw [_root_.map_smul, h, smul_zero, zero_smul]
  preservesDegree := by
    intro i x hx
    by_cases e : i = (0, n)
    · subst i; exact Submodule.smul_mem _ (show ℂ from x) g
    have z := (qLine n).cx.proj_orthogonal i (0, n) x e
    rw [(qLine n).cx.mem_component.mp (all_mem _ _), (qLine n).cx.mem_component.mp hx] at z
    rw [z, map_zero]; exact Submodule.zero_mem _

theorem lift {a : GrassmannH P} (m : IsPure (0, n) a) :
    ∃ f : qLine n ⟶ P, arrow f (gen n) = a := by
  obtain ⟨p, g, c, h⟩ := Morita.Homogeneous.representative m.1
  refine ⟨fromGen n g c, ?_⟩
  apply ((represents_unitVec.shift n).map (fromGen n g c)).unique
  rw [Grassmann.unitVec, Grassmann.shift_monomial, Grassmann.map_monomial]
  change Represents (Grassmann.monomial ∅ ((1 : ℂ) • p)) a
  rw [one_smul]
  suffices Represents (Grassmann.monomial ∅ p) (GrassmannH.pure (Grassmann.coeff ∅ a)) by rwa [m.rest] at this
  exact represents_monomial (Grassmann.matchesParity g (by simp [sign]))
    (Grassmann.matchesParity m.1 (by simp [sign])) ⟨c, h⟩

end qLine

open GrassmannH _root_.OAI.CategoryTheory.DG.DGCat DGModule
open scoped Grassmann
variable {A X Y Z : DG.DGCat}

/-- The H-arrow is initial among arrows to the image of `s`. -/
def UniversalArrow (s : A ⟶ X) (x : X.Obj) (a : A.Obj) (b : BundledGrassmannHom X) : Prop :=
  ∃ c : GrassmannHomH X x (s.obj a), BundledGrassmannHom.put c = b ∧
    ∀ a', Bijective (fun p : GrassmannHomH A a a' => GrassmannH.via s p ⋄ₕ c)

namespace AdjunctionCriterion

variable {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
  {x : X.Obj} {a : A.Obj} {n : ℤ} (f : qLine n ⟶ X.homComplex x (s.obj a))

private def representableMap : (free a).obj (qLine n) ⟶ restrict s (DGModule.corep x) :=
  (free a).map f ≫ freeApply a (restrict s (DGModule.corep x))

private theorem send_apply (M : DGModule A) (i j r p) :
    Grassmann.send (freeApply i M) j (Grassmann.pair r p) = Grassmann.act M r p := rfl

private theorem send_representableMap (a' p q) :
    Grassmann.send (representableMap f) a' (Grassmann.pair p q) =
      Grassmann.via s p ⋄ₛ Grassmann.map f q := by
  rw [representableMap, Grassmann.send_comp, Grassmann.send_free, send_apply,
      Grassmann.act_restrict, Grassmann.act_y]

private theorem quasi_of_tensor_generator {P Q : Cochain} (k : P ⊗ qLine n ⟶ Q)
    (g : GrassmannH P → GrassmannH Q) (hg : Bijective g)
    (h : ∀ x, Represents (Grassmann.map k (Grassmann.pair (rep x) (rep (qLine.gen n)))) (g x)) :
    WeakEq k := by
  apply (arrow_bij k).mp
  have e : (arrow k) ∘ (fun x => GrassmannH.pair x (qLine.gen n)) = g :=
    funext fun x => (((represents_rep x).pair (represents_rep _)).map k).unique (h x)
  exact (Bijective.of_comp_iff _ (qLine.pair_bijective n _)).mp (e.symm ▸ hg)

private theorem weakEq_of_eval {M N : DGModule A} (k : M ⟶ N)
    (h : ∀ a, WeakEq ((ev a).map k)) : WeakEq k :=
  (DGModule.weakEq_iff k).mpr h

private theorem weakEq_representableMap
    (e : ∀ a', Bijective (fun p : GrassmannHomH A a a' => GrassmannH.via s p ⋄ₕ arrow f
          (qLine.gen n))) :
    WeakEq (representableMap f) := by
  refine weakEq_of_eval _ (fun a' => quasi_of_tensor_generator (P := A.homComplex a a')
      (Q := X.homComplex x (s.obj a')) ((ev a').map (representableMap f)) _ (e a') ?_)
  intro p
  rw [Grassmann.map_send, send_representableMap]
  exact Represents.mul (A := Morita.IndexedCategory.ofCategory X) ((represents_rep p).via s)
    ((represents_rep _).map f)

open BaseChange

private theorem class_transportHom_mul {r r' : A ⟶ Z} (e : r = r') (a : A.Obj) {z : Z.Obj}
    {p : GrassmannHom Z z (r.obj a)} {c : GrassmannHomH Z z (r.obj a)}
    {c' : GrassmannHomH Z z (r'.obj a)}
    (h : Represents p c) (b : BundledGrassmannHom.put c' = BundledGrassmannHom.put c) :
    Represents (transportHom e a ⋄ₛ p) c' := by
  subst r'
  rwa [transportHom_rfl, Grassmann.ident_mul, BundledGrassmannHom.put_injective b]

theorem bc (w : CommSq s t u v)
    (h : ∀ x, ∃ a b, ∃ n : ℤ, BarGluing.UniversalArrow s x a b ∧ b.Homogeneous (0, n) ∧
      BarGluing.UniversalArrow v (u.obj x) (t.obj a) (b.map u)) :
    BeckChevalley s t u v := by
  apply (BeckChevalley.iff_isDerivedTensor w).mpr
  intro x y
  obtain ⟨a, b, n, ⟨c, rfl, hc⟩, m, d, bd, hd⟩ := h x
  obtain ⟨k, rfl⟩ := qLine.lift (a := c) n m
  apply (balancedTensor.isDerivedTensor_iff_map_second _ (weakEq_representableMap k hc)
      (projCof_free _ _)).mpr
  apply (WeakEq.iso (balancedTensor.Free.freeIso _ _ _).inv).right.mp
  change WeakEq (balancedTensor.Free.insertFree _ _ _ ≫ _)
  apply quasi_of_tensor_generator _ _ (hd y)
  intro p
  rw [Grassmann.map_comp, Grassmann.map_comp, balancedTensor.Free.insertFree_pair,
      balancedTensor.map_balancedPair, Grassmann.send_id,
    AdjunctionCriterion.send_representableMap, Grassmann.via_ident, Grassmann.ident_mul, collapse_balancedPair]
  exact Represents.mul (A := Morita.IndexedCategory.ofCategory Z) ((represents_rep p).via v)
    (class_transportHom_mul w.w a (((represents_rep _).map k).via u) bd)

end AdjunctionCriterion

namespace GradedAdjunction

variable {s : A ⟶ X} {l : X ⟶ A} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
  {r : Z ⟶ Y}

private theorem object_eq (w : CommSq l u t r) (x : X.Obj) :
    t.obj (l.obj x) = r.obj (u.obj x) :=
  congrArg (fun k => k.obj x) w.w

theorem universalArrow (c : GradedAdjunction l s) (x : X.Obj) :
    BarGluing.UniversalArrow s x (l.obj x) (c.unit x) :=
  ⟨c.η x, c.put_η x, fun _ => (c.homEquiv ..).bijective⟩

theorem bc_unit (c : GradedAdjunction l s) (d : GradedAdjunction r v)
    (w : CommSq s t u v) (w' : CommSq l u t r)
    (e : ∀ x, (c.unit x).map u = d.unit (u.obj x)) :
    BeckChevalley s t u v := by
  apply AdjunctionCriterion.bc w
  intro x
  refine ⟨_, _, _, c.universalArrow x, c.gr_unit x, ?_⟩
  rw [e, object_eq w']
  exact d.universalArrow _

private def opBundled (b : BundledGrassmannHom X) : BundledGrassmannHom (opp.obj X) :=
  ⟨b.dst, b.src, b.val⟩

private def op {x y : X.Obj} (p : GrassmannHomH X x y) :
    GrassmannHomH (opp.obj X) y x := p

private theorem op_class {x y : X.Obj} {p : GrassmannHom X x y} {P : GrassmannHomH X x y}
    (h : Represents p P) : Represents (Grassmann.op p) (GradedAdjunction.op P) := h

private theorem op_mul {x y z : X.Obj} (p : GrassmannHomH X y z) (q : GrassmannHomH X x y) :
    GradedAdjunction.op (p ⋄ₕ q) = GradedAdjunction.op q ⋄ₕ GradedAdjunction.op p := by
  apply (op_class (Represents.mul (A := Morita.IndexedCategory.ofCategory X) (represents_rep p)
        (represents_rep q))).unique
  rw [Grassmann.op_mul]
  exact Represents.mul (A := Morita.IndexedCategory.ofCategory (opp.obj X))
    (op_class (represents_rep q)) (op_class (represents_rep p))

private theorem universalArrow_op (c : GradedAdjunction s l) (x : X.Obj) :
    BarGluing.UniversalArrow (opp.map s) x (l.obj x) (opBundled (c.counit x)) := by
  refine ⟨GradedAdjunction.op (c.ε x), congrArg opBundled (c.put_ε x), ?_⟩
  intro a
  have e :
      (fun p : GrassmannHomH A a (l.obj x) => GrassmannH.via (opp.map s)
          (GradedAdjunction.op p) ⋄ₕ GradedAdjunction.op (c.ε x))
       = (c.homEquiv a x).symm := funext fun p => (GradedAdjunction.op_mul (c.ε x) (GrassmannH.via s p)).symm
  exact (congrArg Bijective e).mpr (c.homEquiv a x).symm.bijective

theorem bc_counit (c : GradedAdjunction s l) (d : GradedAdjunction v r)
    (w : CommSq s t u v) (w' : CommSq l u t r)
    (e : ∀ x, (c.counit x).map u = d.counit (u.obj x)) :
    BeckChevalley t s v u := by
  apply BeckChevalley.ofOpp
  apply AdjunctionCriterion.bc (w.map opp)
  intro x
  refine ⟨_, _, -c.degree, c.universalArrow_op x, c.gr_counit x, ?_⟩
  change BarGluing.UniversalArrow (opp.map v) (u.obj x) (t.obj (l.obj x))
    (opBundled ((c.counit x).map u))
  rw [e, object_eq w']
  exact d.universalArrow_op _

end GradedAdjunction
end BarGluing

end

end OAI.CategoryTheory.DG

/-! ## Action `BeckChevalley` -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open MonoidalCategory

namespace BarGluing
open Seam

section
variable {C : Type u} [SubstitutionSystem.{v} C] {s : Seam.{u'}} {I : CompositionIndex s C}
    {F G : SplitDiagram (TermContext C) DG.DGCat}

theorem weakEq_split {x y z : TermContext C} (e : F.Segal) (c : ContextPartition x y z) :
    WeakEq (F.splitPartition c) := e _

section
open BigradedDG.Morita.BundledCategory

private theorem generates_tensor {A B : DG.DGCat} {U : Type u''} {f : U → A.Obj}
    (h : A.bundled.Generates f) :
    (A ⊗ B).bundled.Generates (fun j : U × B.Obj => (f j.1, j.2)) := by
  apply generates_iff.mpr
  rintro ⟨a, b⟩
  refine (h.builtFrom a).map (DGCat.quasiFunctor (DGCat.rightPt A b)) ?_
  rintro _ ⟨u, rfl⟩
  exact .of ⟨(u, b), rfl⟩

theorem insertOp_generates {U : Type u''} {a : C} {m : U → NullaryOp ctx⟦a⟧}
    (h : (F.obj ctx⟦a⟧).bundled.Generates (fun i => F.nullaryValue (m i)))
    (e : G.Segal) (τ : F ⟶ G) (w : DGCat.SplitGenerates (τ.app ctx⟦a⟧)) (x : TermContext C) :
    (G.obj (x.cons a)).bundled.Generates (fun j : (Σ _i : U, (G.obj x).Obj) =>
      (G.act (insertOp (m j.1) x)).obj j.2) := by
  have g : (G.obj ctx⟦a⟧).bundled.Generates (fun i => G.nullaryValue (m i)) :=
    generates_image h w (fun i => ⟨i, (τ.nullaryValue_map _).symm⟩)
  refine generates_of_fullyFaithful (generates_tensor g) (weakEq_split e (ContextPartition.first a x)).1 ?_
  rintro ⟨i, b⟩
  exact ⟨⟨i, b⟩, DGCat.obj_congr (insertOp_split ..) b⟩

end

namespace ActionIndex.Change

variable {X Y : ActionIndex I}
    (k : X.Change Y) (τ : F ⟶ G) (d : F.Segal) (e : G.Segal)
    {p q : s.Node} (h : WeakEq (τ.app ctx⟦I.homColor p q⟧))

include d e h in
theorem insertOp_twoSidedBeckChevalley (m : NullaryOp ctx⟦I.homColor p q⟧) :
    TwoSidedBeckChevalley (F.act (insertOp m (X.space q))) (k.vertical τ q)
      (k.paired τ p q) (G.act (insertOp m (Y.space q))) := by
  have u := TwoSidedBeckChevalley.leftPt (F.nullaryValue m) h (k.vertical τ q)
  rw [τ.nullaryValue_map] at u
  refine TwoSidedBeckChevalley.compare (k.insertOp_square τ p q m) u (WeakEq.id _)
    (weakEq_split d (ContextPartition.first ..)) (WeakEq.id _) (weakEq_split e (ContextPartition.first ..))
    ?_ ?_ (k.paired_split ..) ?_
  · rw [insertOp_split, id_comp]
  · rw [comp_id, id_comp]
  · rw [insertOp_split, id_comp]

include d e in
theorem baseChange_of_left_adjoint {a : NullaryArrow p q} {b : NullaryArrow q p}
    (w : GeneratorAdjunction I F a b) :
    BeckChevalley (X.action F a) (k.vertical τ q) (k.vertical τ p) (Y.action G a) :=
  GradedAdjunction.bc_unit (X.gradedAdjunction d w) (Y.gradedAdjunction e (w.mapDiagram τ))
    (k.action_square τ a) (k.action_square τ b)
    (k.unit d τ e w)

include d e in
theorem baseChange_of_right_adjoint {a : NullaryArrow p q} {b : NullaryArrow q p}
    (w : GeneratorAdjunction I F b a) :
    BeckChevalley (k.vertical τ q) (X.action F a) (Y.action G a) (k.vertical τ p) :=
  GradedAdjunction.bc_counit (X.gradedAdjunction d w) (Y.gradedAdjunction e (w.mapDiagram τ))
    (k.action_square τ a) (k.action_square τ b)
    (k.counit d τ e w)

include d e h

theorem twoSidedBeckChevalley (rig : (I.markedComposition F).Rigid) :
    TwoSidedBeckChevalley (F.act (X.act p q)) (k.paired τ p q)
      (k.vertical τ p) (G.act (Y.act p q)) := by
  constructor
  · refine BeckChevalley.cancel_horiz_family
      (fun a : {a : NullaryArrow p q // (I.markedComposition F).HasRight a} =>
        (k.insertOp_twoSidedBeckChevalley τ d e h (I.generator a.1)).fst)
      (k.square ..) ?_
      (insertOp_generates (F := F)
        (m := fun a : {a : NullaryArrow p q // (I.markedComposition F).HasRight a} => I.generator a.1) (rig.right p q) e τ h.2 _)
    rintro ⟨a, b, ⟨j⟩⟩
    rw [← SplitDiagram.act_comp, ← SplitDiagram.act_comp]
    exact k.baseChange_of_left_adjoint τ d e (I.generatorAdjunction j)
  · refine BeckChevalley.cancel_vert_family
      (fun a : {a : NullaryArrow p q // (I.markedComposition F).HasLeft a} =>
        (k.insertOp_twoSidedBeckChevalley τ d e h (I.generator a.1)).snd)
      (k.square ..).flip ?_
      (insertOp_generates (F := F)
        (m := fun a : {a : NullaryArrow p q // (I.markedComposition F).HasLeft a} => I.generator a.1) (rig.left p q) e τ h.2 _)
    rintro ⟨a, b, ⟨j⟩⟩
    rw [← SplitDiagram.act_comp, ← SplitDiagram.act_comp]
    exact k.baseChange_of_right_adjoint τ d e (I.generatorAdjunction j)

omit h e in
theorem local_twoSidedBeckChevalley (rig : (I.markedComposition F).Rigid) (p q : s.Node) :
    TwoSidedBeckChevalley (F.act (X.act p q)) (F.act (consMap (𝟙 _) (k.step q)))
      (F.act (k.step p)) (F.act (Y.act p q)) := by
  have b := k.twoSidedBeckChevalley (p := p) (q := q) (𝟙 F) d d (WeakEq.id _) rig
  erw [paired, id_comp, vertical, id_comp] at b
  exact b

theorem natural_twoSidedBeckChevalley (X : ActionIndex I) (rig : (I.markedComposition F).Rigid) :
    TwoSidedBeckChevalley (F.act (X.act p q)) (τ.app _)
      (τ.app _) (G.act (X.act p q)) := by
  have b := (same X).twoSidedBeckChevalley τ d e h rig
  simpa only [paired, vertical, same, consMap_id, SplitDiagram.act_id, comp_id] using b

end ActionIndex.Change

theorem weakEq_iso {x y : TermContext C} (F : SplitDiagram (TermContext C) DG.DGCat)
    (f : ActiveMap x y) [IsIso f] :
    WeakEq (F.act f) := by
  suffices IsIso (F.act f) from WeakEq.iso _
  exact ⟨F.act (inv f),
    by rw [← SplitDiagram.act_comp,IsIso.hom_inv_id,SplitDiagram.act_id],
    by rw [← SplitDiagram.act_comp,IsIso.inv_hom_id,SplitDiagram.act_id]⟩

end

namespace ActionBaseChange

open Seam.Color

theorem left_left {s : Seam.{u}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    (h : F.Segal) (rig : F.Rigid)
    (p q r t : s.Node) :
    TwoSidedBeckChevalley (F.act (LL p q r t)) (F.act (mergeTwo p q r r t))
      (F.act (left p q t)) (F.act (left p r t)) := by
  rw [LL_eq]
  exact ((s.lowersLeft r t).local_twoSidedBeckChevalley h rig p q).swap

theorem right_right {s : Seam.{u}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    (h : F.Segal) (rig : F.Rigid)
    (p q r t : s.Node) :
    TwoSidedBeckChevalley (F.act (RR p q r t)) (F.act (mergeTwo p q r t p))
      (F.act (right t q r)) (F.act (right t p r)) := by
  have b :=
    TwoSidedBeckChevalley.pre (weakEq_iso F (swapFirstTwo (arrow p q) (arrow q r) (bimodule t p)))
    ((s.lowersRight t p).local_twoSidedBeckChevalley h rig.turn r q).swap
  dsimp only [lowersRight, withRight, beforeRight] at b
  erw [← SplitDiagram.act_comp, ← SplitDiagram.act_comp, ← RR_eq, ← assoc,
    swapFirstTwo_swapFirstTwo, id_comp] at b
  exact b

theorem left_right {s : Seam.{u}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    (h : F.Segal) (rig : F.Rigid)
    (p q r t : s.Node) :
    TwoSidedBeckChevalley (F.act (LR p q r t)) (F.act (RL p q r t))
      (F.act (right p r t)) (F.act (left p q t)) := by
  rw [RL_eq]
  exact (s.lowersAcross r t).local_twoSidedBeckChevalley h rig p q

theorem left_change {s : Seam.{u}} {F G : SplitDiagram (TermContext s.Color) DG.DGCat}
    (τ : F ⟶ G) (hf : F.Segal) (hg : G.Segal) (rig : F.Rigid)
    (p q r : s.Node) (h : WeakEq (τ.app ctx⟦arrow p q⟧)) :
    TwoSidedBeckChevalley (F.act (left p q r)) (τ.app _) (τ.app _) (G.act (left p q r)) :=
  ActionIndex.Change.natural_twoSidedBeckChevalley (p := p) (q := q)
    (I := s.colorComposition) τ hf hg h (s.withLeft r) rig

theorem right_change {s : Seam.{u}} {F G : SplitDiagram (TermContext s.Color) DG.DGCat}
    (τ : F ⟶ G) (hf : F.Segal) (hg : G.Segal) (rig : F.Rigid)
    (p q r : s.Node) (h : WeakEq (τ.app ctx⟦arrow q r⟧)) :
    TwoSidedBeckChevalley (F.act (right p q r)) (τ.app _) (τ.app _) (G.act (right p q r)) :=
  ActionIndex.Change.natural_twoSidedBeckChevalley (p := r) (q := q)
    (I := s.colorComposition.turn) τ hf hg h (s.withRight p) rig.turn

end ActionBaseChange
end BarGluing

end

end OAI.CategoryTheory.DG
