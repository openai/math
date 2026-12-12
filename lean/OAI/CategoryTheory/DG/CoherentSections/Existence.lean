import OAI.CategoryTheory.DG.CoherentSections.Gluing
import OAI.CategoryTheory.DG.IndexedTensor

/-!
Tensor products of singleton values give a comparison on subsets from which coherent sections can be
lifted.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open MonoidalCategory BarGluing

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  {I : Type} [Finite I] {G S : SplitDiagram (SubsetIndex I) C}

variable (Φ : C ⥤ DG.DGCat)

section Pale
attribute [local instance] DGCat.relativeDK

structure TensorDK {X Y : C} (f : X ⟶ Y) : Prop where
  dk : DGCat.DKEquivalence (Φ.map f)
  right (Z : C) : DGCat.DKEquivalence (Φ.map (f ▷ Z))

namespace TensorDK

variable {Φ} {X Y Z X' Y' : C} {f : X ⟶ Y}

private lemma dk_iso {A B : DG.DGCat} (f : A ⟶ B) [IsIso f] : DGCat.DKEquivalence f := WeakEq.iso f

private lemma dk_comp {A B D : DG.DGCat} {f : A ⟶ B} {g : B ⟶ D}
    (h : DGCat.DKEquivalence f) (k : DGCat.DKEquivalence g) : DGCat.DKEquivalence (f ≫ g) :=
      WeakEq.comp (f := f) (g := g) h k

omit [SymmetricCategory C] in
lemma iso (Φ : C ⥤ DG.DGCat) (f : X ⟶ Y) [IsIso f] : TensorDK Φ f :=
  ⟨dk_iso _, fun _ => dk_iso _⟩

omit [SymmetricCategory C] in
lemma comp {g : Y ⟶ Z} (h : TensorDK Φ f) (k : TensorDK Φ g) :
    TensorDK Φ (f ≫ g) := by
  constructor
  · rw [map_comp]; exact dk_comp h.dk k.dk
  · intro W
    rw [comp_whiskerRight, map_comp]
    exact dk_comp (h.right W) (k.right W)

omit [SymmetricCategory C] in
lemma whiskerRight (h : TensorDK Φ f) (Z : C) : TensorDK Φ (f ▷ Z) := by
  refine ⟨h.right Z, fun W => ?_⟩
  have e : (f ▷ Z) ▷ W = ((α_ _ _ _).hom ≫ f ▷ (Z ⊗ W)) ≫ (α_ _ _ _).inv := by
    rw [← associator_naturality_left, assoc, Iso.hom_inv_id, comp_id]
  rw [e, map_comp, map_comp]
  exact dk_comp (dk_comp (dk_iso _) (h.right _)) (dk_iso _)

lemma whiskerLeft (h : TensorDK Φ f) (Z : C) : TensorDK Φ (Z ◁ f) := by
  have e : Z ◁ f = (β_ _ _).inv ≫ f ▷ Z ≫ (β_ _ _).hom := by
    rw [BraidedCategory.braiding_naturality_left, Iso.inv_hom_id_assoc]
  rw [e]
  exact (iso _ _).comp ((h.whiskerRight _).comp (iso _ _))

lemma tensor {g : X' ⟶ Y'} (h : TensorDK Φ f) (k : TensorDK Φ g) : TensorDK Φ (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (h.whiskerRight _).comp (k.whiskerLeft _)

end TensorDK
end Pale

variable [Φ.LaxBraided]

def objectLabels : LaxLabels.{0} C where
  obj Y := (Φ.obj Y).Obj
  map f := (Φ.map f).obj
  map_id _ := by rw [Φ.map_id]; rfl
  map_comp _ _ _ := by rw [Φ.map_comp]; rfl
  unit := unitObj Φ
  pair := tensorObj Φ
  map_tensor _ _ x y := tensorObj_tensor Φ x y _ _
  assoc x y z := congrArg BundledGrassmannHom.src (tensorArrow_coassoc Φ (.one x) (.one y) (.one z))
  left x := congrArg BundledGrassmannHom.src (tensorArrow_unit Φ (.one x))
  right := by
    intro X x
    exact congrArg (fun f => f.obj (x, ())) (LaxMonoidal.right_unitality Φ X).symm
  flip x y := congrArg BundledGrassmannHom.src (tensorArrow_flip Φ (.one x) (.one y))

namespace ProductModel

variable {Φ}

omit [Φ.LaxBraided] in
lemma tensorDK_all (h : TensorSegal G Φ)
    (γ : G ⟶ S)
    (strong : ∀ {y a b : SubsetIndex I} {p : y ⟶ a} {q : y ⟶ b}
      (d : Cuts p q), IsIso (S.split d))
    (solo : ∀ i, IsIso (γ.app ⟨{i}⟩)) :
    ∀ x, TensorDK Φ (γ.app x) := by
  rintro ⟨s⟩
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty =>
    have k := γ.unit SubsetIndex.empty_nil
    rw [← cancel_mono (S.unit SubsetIndex.empty_nil).inv,
      assoc, Iso.hom_inv_id, comp_id] at k
    rw [k]; exact TensorDK.iso _ _
  | @insert i s hi _ ih =>
    have d : DisjointUnion (insert i s) {i} s :=
      ⟨Set.disjoint_singleton_left.mpr hi, Set.singleton_union⟩
    let c := SubsetIndex.cuts d
    have := strong c
    have k := γ.split c
    rw [← cancel_mono (inv (S.split c)), assoc, IsIso.hom_inv_id, comp_id] at k
    rw [k]
    have p : TensorDK Φ (G.split c) := ⟨h.split c, h.split_right c⟩
    exact (p.comp ((TensorDK.iso _ _).tensor ih)).comp (TensorDK.iso _ _)

lemma compared (h : TensorSegal G Φ)
    (L : ∀ i, (dgFiber G Φ ⟨{i}⟩).Obj) :
    ∃ (S : SplitDiagram (SubsetIndex I) C) (γ : G ⟶ S) (Y : ∀ x, (dgFiber S Φ x).Obj),
      (∀ x, TensorDK Φ (γ.app x)) ∧
      (∀ i, (Φ.map (γ.app ⟨{i}⟩)).obj (L i) = Y ⟨{i}⟩) ∧
      (∀ x (e : IsEmpty (Slot x)), (Φ.map (S.unit e).hom).obj (Y x) = unitObj Φ) ∧
      (∀ {y a b} {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q),
        (Φ.map (S.split c)).obj (Y y) = tensorObj Φ (Y a) (Y b)) := by
  let X := SubsetIndex.toSubsetDiagram G
  let B := IndexedTensor.choose (fun i : I => X.obj {i})
  let R := B.diagram
  let S := SubsetIndex.fromSubsetDiagram R
  let u : X ⟶ R := B.extend (fun _ => 𝟙 _)
  let γ : G ⟶ S := SubsetIndex.reassemble (u ≫ (SubsetIndex.subsetDiagramIso R).inv)
  let t : (objectLabels Φ).Input R := B.input L
  have gp (i : I) : γ.app ⟨{i}⟩ = (B.singletonIso i).inv := by
    change u.app {i} ≫ 𝟙 _ = _
    rw [comp_id, ← cancel_mono (B.singletonIso i).hom, Iso.inv_hom_id]
    exact B.extend_app_singletonIso _ _
  refine ⟨S, γ, fun x => t.get x.val, tensorDK_all h γ (fun c => B.strong
        ((SubsetIndex.cuts_iff _ _).mp c)) ?_, ?_, ?_, ?_⟩
  · intro i
    rw [gp]
    infer_instance

  · intro i
    rw [gp]
    have a := B.get_singleton t i
    have b : (B.var i).eval t = L i := B.input_var ..
    rw [b] at a
    exact a.symm
  · intro x e
    obtain rfl := SubsetIndex.eq_empty e
    change (Φ.map (𝟙 _ ≫ R.unit.hom)).obj _ = _
    rw [id_comp]
    exact t.unit
  · intro y a b p q c
    exact t.decompose ((SubsetIndex.cuts_iff p q).mp c)

end ProductModel

section

variable {A : DG.DGCat} {x y : A.Obj}

lemma inversePair_iso (i : A.bundled.Iso x y) :
    InversePair (BundledGrassmannHom.plain i.val) (BundledGrassmannHom.plain i.inv) := by
  refine ⟨BundledGrassmannHom.plain_homogeneous i.degree, BundledGrassmannHom.plain_homogeneous
      i.inv_degree, rfl, rfl, ?_, ?_⟩
  · rw [BundledGrassmannHom.plain_compTotal i.degree i.inv_degree rfl rfl, i.inverse_laws.2]; rfl
  · rw [BundledGrassmannHom.plain_compTotal i.inv_degree i.degree rfl rfl, i.inverse_laws.1]; rfl

end

structure SectionLift (G S : SplitDiagram (SubsetIndex I) C) (Φ : C ⥤ DG.DGCat) [Φ.LaxBraided] where
  γ : G ⟶ S
  tensorDK (x : SubsetIndex I) : TensorDK Φ (γ.app x)
  val (x : SubsetIndex I) : (dgFiber G Φ x).Obj
  blank (x : SubsetIndex I) (e : IsEmpty (Slot x)) :
    (Φ.map (G.unit e).hom).obj (val x) = unitObj Φ
  comparison (x : SubsetIndex I) : BundledGrassmannHom (dgFiber S Φ x)
  invertible (x : SubsetIndex I) : Invertible (comparison x)
  src (x : SubsetIndex I) : (comparison x).src = (Φ.map (γ.app x)).obj (val x)
  tensorSegal (x : SubsetIndex I) (e : IsEmpty (Slot x)) : comparison x = .one (comparison x).src
  dst {y a b : SubsetIndex I} {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q) :
    (Φ.map (S.split c)).obj (comparison y).dst = tensorObj Φ (comparison a).dst (comparison b).dst

variable {Φ}

theorem sectionLift_exists (h : TensorSegal G Φ)
    (L : ∀ i, (dgFiber G Φ ⟨{i}⟩).Obj) :
    ∃ (S : SplitDiagram (SubsetIndex I) C) (P : SectionLift G S Φ),
      ∀ i, P.val ⟨{i}⟩ = L i := by
  obtain ⟨S, γ, Y, pale, solo, blank, peel⟩ := ProductModel.compared h L
  have at_x (x : SubsetIndex I) :
      ∃ (z : (dgFiber G Φ x).Obj) (m : BundledGrassmannHom (dgFiber S Φ x)),
      m.src = (Φ.map (γ.app x)).obj z ∧ m.dst = Y x ∧ Invertible m ∧
      (∀ e : IsEmpty (Slot x),
        (Φ.map (G.unit e).hom).obj z = unitObj Φ ∧ m = .one m.src) ∧
      (∀ i, x = ⟨{i}⟩ → HEq z (L i)) := by
    by_cases e : IsEmpty (Slot x)
    · let z := (Φ.map (G.unit e).inv).obj (unitObj Φ)
      have ez : (Φ.map (G.unit e).hom).obj z = unitObj Φ :=
        (objectLabels Φ).map_inv_hom (G.unit e) _
      refine ⟨z, .one _, rfl, ?_, (inversePair_one _).invertible, fun _ => ⟨ez, rfl⟩, ?_⟩
      · change (Φ.map (γ.app x)).obj z = Y x
        apply (objectLabels Φ).map_injective (S.unit e).hom
        change (objectLabels Φ).map _ ((objectLabels Φ).map _ z) = (Φ.map (S.unit e).hom).obj _
        rw [← LaxLabels.map_comp, γ.unit, blank]
        exact ez
      · intro i d
        have ex := (SubsetIndex.empty_iff x).mp e
        rw [d] at ex
        simp at ex

    by_cases hs : ∃ i, x = ⟨{i}⟩
    · obtain ⟨i, rfl⟩ := hs
      refine ⟨L i, .one _, rfl, solo i, (inversePair_one _).invertible,
        fun w => (e w).elim, ?_⟩
      intro j d
      obtain rfl := Set.singleton_injective (congrArg SubsetIndex.val d)
      rfl
    obtain ⟨z, ⟨i⟩⟩ := (pale x).dk.2 (Y x)
    exact ⟨z, BundledGrassmannHom.plain i.val, rfl, rfl, (inversePair_iso i).invertible,
      fun w => (e w).elim, fun j d => (hs ⟨j, d⟩).elim⟩
  choose val m hm using at_x
  refine ⟨S, {
    γ := γ
    tensorDK := pale
    val := val
    blank := fun x e => ((hm x).2.2.2.1 e).1
    comparison := m
    invertible := fun x => (hm x).2.2.1
    src := fun x => (hm x).1
    tensorSegal := fun x e => ((hm x).2.2.2.1 e).2
    dst := ?_
  }, fun i => eq_of_heq ((hm _).2.2.2.2 i rfl)⟩
  intro y a b _ _ c
  rw [(hm y).2.1, (hm a).2.1, (hm b).2.1]
  exact peel c

end CoherentSections

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open MonoidalCategory BarGluing

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  {I : Type} [Finite I] {G S : SplitDiagram (SubsetIndex I) C}

section

variable {A B : DG.DGCat}

structure Factors (p m n : BundledGrassmannHom A) : Prop where
  meet : p.dst = n.src
  eq : p.compTotal n = m

namespace Factors

variable {p p' m n : BundledGrassmannHom A}

lemma src (e : Factors p m n) : p.src = m.src := by rw [← e.eq]; rfl

lemma identity (m : BundledGrassmannHom A) : Factors (.one m.src) m m :=
  ⟨rfl, BundledGrassmannHom.one_compTotal _⟩

lemma pushforward (e : Factors p m n) (f : A ⟶ B) :
    Factors (p.map f) (m.map f) (n.map f) := by
  refine ⟨congrArg f.obj e.meet, ?_⟩
  rw [← BundledGrassmannHom.map_compTotal _ e.meet, e.eq]

lemma pair {q i j : BundledGrassmannHom B} (e : Factors p m n) (d : Factors q i j) :
    Factors (p.pair q) (m.pair i) (n.pair j) := by
  refine ⟨Prod.ext e.meet d.meet, ?_⟩
  rw [BundledGrassmannHom.compTotal_pair e.meet d.meet, e.eq, d.eq]

lemma chain {l : BundledGrassmannHom A} (e : Factors p m n) (d : Factors p' n l) :
    Factors (p.compTotal p') m l := by
  refine ⟨d.meet, ?_⟩
  rw [BundledGrassmannHom.assoc (e.meet.trans d.src.symm) d.meet, d.eq, e.eq]

lemma unique (e : Factors p m n) (d : Factors p' m n) (hn : Invertible n) : p = p' :=
  hn.solve_right p p' e.meet d.meet (e.eq.trans d.eq.symm)

lemma fill (bm : Invertible m) (bn : Invertible n) (eq : m.dst = n.dst) :
    ∃ p, Invertible p ∧ Factors p m n := by
  obtain ⟨v, e⟩ := bn
  have r := eq.trans e.at_dst
  exact ⟨m.compTotal v, bm.compose e.flip.invertible r, e.at_src, e.flip.cancel' _ r⟩

end Factors

lemma Invertible.of_pushforward {f : A ⟶ B} {u : BundledGrassmannHom A}
    (b : Invertible (u.map f)) (h : DGCat.QuasiFullyFaithful f) :
    Invertible u := by
  obtain ⟨v, p⟩ := b
  let w := BundledGrassmannHom.lift h u.dst u.src v p.at_dst p.at_src.symm
  have e : w.map f = v := BundledGrassmannHom.lift_map ..
  refine ⟨w, BundledGrassmannHom.of_map_homogeneous h p.homogeneous,
    BundledGrassmannHom.of_map_homogeneous h (e.symm ▸ p.homogeneous'), rfl, rfl, ?_, ?_⟩
  · refine BundledGrassmannHom.same h rfl rfl ?_
    rw [BundledGrassmannHom.map_compTotal f rfl, BundledGrassmannHom.map_one, e, p.left_inv]
    rfl
  · refine BundledGrassmannHom.same h rfl rfl ?_
    rw [BundledGrassmannHom.map_compTotal f rfl, BundledGrassmannHom.map_one, e, p.right_inv,
        ← p.at_dst]
    rfl

lemma pushforward_injective (f : A ⟶ B) [IsIso f] :
    Function.Injective (fun u => BundledGrassmannHom.map u f) := by
  refine Function.LeftInverse.injective (g := fun v => v.map (inv f)) ?_
  intro u
  change (u.map f).map (inv f) = u
  rw [← BundledGrassmannHom.map_comp, IsIso.hom_inv_id, BundledGrassmannHom.map_id]

end

variable {Φ : C ⥤ DG.DGCat} [Φ.LaxBraided]

namespace SectionLift

variable (P : SectionLift G S Φ)
  {y a b : SubsetIndex I}

abbrev pairMap (a b : SubsetIndex I) := Φ.map (P.γ.app a ⊗ₘ P.γ.app b)

lemma ff (a b : SubsetIndex I) : DGCat.QuasiFullyFaithful (P.pairMap a b) :=
  ((P.tensorDK a).tensor (P.tensorDK b)).dk.1

section

variable {l : y ⟶ a} {r : y ⟶ b}

structure Patch (c : Cuts l r) where
  splitIso : BundledGrassmannHom (Φ.obj (G.obj a ⊗ G.obj b))
  invertible : Invertible splitIso
  src : splitIso.src = (Φ.map (G.split c)).obj (P.val y)
  dst : splitIso.dst = tensorObj Φ (P.val a) (P.val b)
  factors : Factors (splitIso.map (P.pairMap a b))
    ((P.comparison y).map (Φ.map (S.split c))) (tensorArrow Φ (P.comparison a) (P.comparison b))

theorem patch_nonempty (c : Cuts l r) : Nonempty (P.Patch c) := by
  obtain ⟨q, br, f⟩ := Factors.fill
    ((P.invertible y).pushforward (Φ.map (S.split c)))
    (invertible_tensorArrow (P.invertible a) (P.invertible b)) (P.dst c)
  have e₁ : (P.pairMap a b).obj ((Φ.map (G.split c)).obj (P.val y)) = q.src := by
    rw [f.src, BundledGrassmannHom.map_src, P.src]
    change ((objectLabels Φ).map _ ((objectLabels Φ).map _ _)) = (objectLabels Φ).map _
      ((objectLabels Φ).map _ _)
    rw [← LaxLabels.map_comp, ← LaxLabels.map_comp, P.γ.split]

  have e₂ : (P.pairMap a b).obj (tensorObj Φ (P.val a) (P.val b)) = q.dst := by
    unfold pairMap
    rw [f.meet, tensorArrow_src, P.src, P.src, tensorObj_tensor]
  let p := BundledGrassmannHom.lift (P.ff a b) _ _ q e₁ e₂
  have g : p.map (P.pairMap a b) = q := BundledGrassmannHom.lift_map ..
  exact ⟨⟨p, Invertible.of_pushforward (g.symm ▸ br) (P.ff a b), rfl, rfl, g.symm ▸ f⟩⟩

def patch (c : Cuts l r) : P.Patch c := (P.patch_nonempty c).some

lemma flip (c : Cuts l r) :
    (P.patch c.flip).splitIso = (P.patch c).splitIso.map (Φ.map (β_ _ _).hom) := by
  apply BundledGrassmannHom.same (P.ff b a)
  · rw [BundledGrassmannHom.map_src, (P.patch _).src, (P.patch _).src, G.flip, map_comp]; rfl
  · rw [BundledGrassmannHom.map_dst, (P.patch _).dst, (P.patch _).dst]
    exact ((objectLabels Φ).flip _ _).symm
  · refine (P.patch c.flip).factors.unique ?_
      (invertible_tensorArrow (P.invertible b) (P.invertible a))
    have f := (P.patch c).factors.pushforward (Φ.map (β_ _ _).hom)
    rw [tensorArrow_flip] at f
    unfold pairMap at *
    rw [← BundledGrassmannHom.map_comp, ← map_comp, ← BraidedCategory.braiding_naturality,
      map_comp, BundledGrassmannHom.map_comp, S.flip, map_comp, BundledGrassmannHom.map_comp]
    exact f

end

lemma split_blank
    {l : y ⟶ a} (c : Cuts l (𝟙 y)) (e : IsEmpty (Slot a))
    (w : (dgFiber G Φ a).Obj) (blank : (Φ.map (G.unit e).hom).obj w = unitObj Φ)
    (m : BundledGrassmannHom (dgFiber G Φ y)) :
    m.map (Φ.map (G.split c)) = tensorArrow Φ (.one w) m := by
  apply pushforward_injective (Φ.map (((G.unit e).hom ▷ G.obj y) ≫ (λ_ _).hom))
  dsimp only
  rw [← BundledGrassmannHom.map_comp, ← Φ.map_comp, ← assoc, G.cons c rfl e,
    Iso.inv_hom_id, Φ.map_id, BundledGrassmannHom.map_id,
    Φ.map_comp, BundledGrassmannHom.map_comp, tensorArrow_right, BundledGrassmannHom.map_one, blank, tensorArrow_unit]

lemma trivialize {l : y ⟶ a} {r : y ⟶ b}
    (c : Cuts l r) (e : IsEmpty (Slot a)) :
    (P.patch c).splitIso = BundledGrassmannHom.one ((Φ.map (G.split c)).obj (P.val y)) := by
  have by_eq : b = y := by
    apply SubsetIndex.ext
    have h := ((SubsetIndex.cuts_iff _ _).mp c).union_eq
    simpa [(SubsetIndex.empty_iff a).mp e] using h
  subst b
  obtain rfl : r = 𝟙 _ := Subsingleton.elim ..
  have g : (Φ.map (S.unit e).hom).obj (P.comparison a).src = unitObj Φ := by
    rw [P.src]
    change (objectLabels Φ).map _ ((objectLabels Φ).map _ _) = _
    rw [← LaxLabels.map_comp, P.γ.unit]
    exact P.blank _ e
  have u := split_blank c e _ g (P.comparison y)
  rw [← P.tensorSegal _ e] at u

  apply BundledGrassmannHom.same (P.ff _ _)
  · exact (P.patch c).src
  · have t := split_blank c e _ (P.blank _ e) (BundledGrassmannHom.one (P.val y))
    rw [(P.patch c).dst]
    exact (congrArg BundledGrassmannHom.src t).symm
  · refine (P.patch c).factors.unique ?_
      (invertible_tensorArrow (P.invertible a) (P.invertible y))
    rw [BundledGrassmannHom.map_one, ← u]
    have s := (P.patch c).factors.src
    rw [BundledGrassmannHom.map_src, (P.patch c).src] at s
    rw [s]
    exact Factors.identity _

section
variable {c ab bc : SubsetIndex I} {i : y ⟶ ab} {j : y ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : y ⟶ a} {h : y ⟶ c}
    (d : Cuts p q) (e : Cuts r s) (m : Cuts i h) (n : Cuts l j)

abbrev tripleMap (a b c : SubsetIndex I) :=
  Φ.map (P.γ.app a ⊗ₘ (P.γ.app b ⊗ₘ P.γ.app c))

lemma splitLeft_factors :
    Factors
      ((splitLeft Φ (G.split d) (P.patch m).splitIso (P.patch d).splitIso (P.val c)).map
        (P.tripleMap a b c))
      ((P.comparison y).map (Φ.map (S.split m ≫ (S.split d ▷ S.obj c) ≫ (α_ _ _ _).hom)))
      (tensorArrow Φ (P.comparison a) (tensorArrow Φ (P.comparison b) (P.comparison c))) := by
  unfold tripleMap
  rw [splitLeft_natural (comm := P.γ.split d)
        (du := (P.patch m).dst) (sv := (P.patch d).src),
    Φ.map_comp, Φ.map_comp, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_comp, ← tensorArrow_coassoc]
  apply Factors.pushforward
  have k := (P.patch m).factors.pushforward (Φ.map (S.split d ▷ S.obj c))
  rw [tensorArrow_right] at k
  have g := Factors.identity (P.comparison c)
  rw [P.src] at g
  exact k.chain (((P.patch d).factors.pair g).pushforward _)

lemma splitRight_factors :
    Factors
      ((splitRight Φ (G.split e) (P.patch n).splitIso (P.val a) (P.patch e).splitIso).map
        (P.tripleMap a b c))
      ((P.comparison y).map (Φ.map (S.split n ≫ (S.obj a ◁ S.split e))))
      (tensorArrow Φ (P.comparison a) (tensorArrow Φ (P.comparison b) (P.comparison c))) := by
  unfold tripleMap
  rw [splitRight_natural (comm := P.γ.split e)
        (du := (P.patch n).dst) (sv := (P.patch e).src),
    Φ.map_comp, BundledGrassmannHom.map_comp]
  have k := (P.patch n).factors.pushforward (Φ.map (S.obj a ◁ S.split e))
  rw [tensorArrow_left] at k
  have g := Factors.identity (P.comparison a)
  rw [P.src] at g
  exact k.chain ((g.pair (P.patch e).factors).pushforward _)

theorem coassoc :
    splitLeft Φ (G.split d) (P.patch m).splitIso (P.patch d).splitIso (P.val c) =
      splitRight Φ (G.split e) (P.patch n).splitIso (P.val a) (P.patch e).splitIso := by
  have ff : DGCat.QuasiFullyFaithful (P.tripleMap a b c) :=
    ((P.tensorDK a).tensor ((P.tensorDK b).tensor (P.tensorDK c))).dk.1
  apply BundledGrassmannHom.same ff
  · unfold splitLeft splitRight
    simp only [BundledGrassmannHom.map_src, BundledGrassmannHom.compTotal_src, (P.patch m).src,
        (P.patch n).src]
    have r := G.coassoc d e m n rfl rfl rfl
    apply_fun Φ.map at r
    simp only [Φ.map_comp] at r
    exact congrArg (fun f => f.obj (P.val y)) r
  · unfold splitLeft splitRight
    simp only [BundledGrassmannHom.map_dst, BundledGrassmannHom.compTotal_dst, tensorArrow_dst,
        (P.patch d).dst, (P.patch e).dst]
    exact (objectLabels Φ).assoc _ _ _

  · have t := P.splitLeft_factors d m
    rw [S.coassoc d e m n rfl rfl rfl] at t
    exact t.unique (P.splitRight_factors e n)
      (invertible_tensorArrow (P.invertible a) (invertible_tensorArrow (P.invertible b) (P.invertible c)))

end

def liftSection : Section G Φ SubsetGluing.full where
  val {y} _ := P.val y
  map_active := by
    intro y z g _ h
    obtain rfl := SubsetIndex.eq_active h
    obtain rfl : g = 𝟙 _ := Subsingleton.elim ..
    rw [G.map_id, Φ.map_id]
    rfl
  blank _ e := P.blank _ e
  splitIso _ c := (P.patch c).splitIso
  invertible _ c := (P.patch c).invertible
  src _ c := (P.patch c).src
  dst _ c := (P.patch c).dst
  splitIso_active := by
    intro y a b y' a' b' g l r p q p' q' _ c c' hg hl hr _ _
    obtain rfl := SubsetIndex.eq_active hg
    obtain rfl := SubsetIndex.eq_active hl
    obtain rfl := SubsetIndex.eq_active hr
    obtain rfl : l = 𝟙 _ := Subsingleton.elim ..
    obtain rfl : r = 𝟙 _ := Subsingleton.elim ..
    rw [G.map_id, G.map_id, id_tensorHom_id, Φ.map_id, BundledGrassmannHom.map_id]
    obtain rfl : p = p' := Subsingleton.elim ..
    obtain rfl : q = q' := Subsingleton.elim ..
    rfl
  trivialize _ c e := P.trivialize c e
  flip _ c := P.flip c
  coassoc _ d e m n _ _ _ := P.coassoc d e m n

end SectionLift

theorem section_exists
    {J : Type u} [Category.{v} J] [HasProjections J]
    {F : SplitDiagram J C} {x : J}
    (g : TensorSegal F Φ)
    (L : ∀ p : UnaryProjection x, (dgFiber F Φ p.obj).Obj) :
    ∃ T : Section F Φ x, ∀ p : UnaryProjection x, T.val p.map = L p := by
  induction x using SubsetProbe.induction with
  | @step I _ P =>
    obtain ⟨_, R, h⟩ := sectionLift_exists (g.restrict P.preservesSlots.toPreservesCuts)
      (fun i => L (.subsetProbe P i))

    obtain ⟨T, e⟩ := (Section.restrict_bijective P.preservesSlots).surjective R.liftSection
    refine ⟨T, fun p => ?_⟩
    obtain ⟨i, rfl⟩ := UnaryProjection.subsetProbe_surjective P p
    change (T.restrict P.preservesSlots.toPreservesCuts).val (SubsetGluing.projection {i}) = _
    rw [e]
    exact h i

end CoherentSections

end

end OAI.CategoryTheory.DG
