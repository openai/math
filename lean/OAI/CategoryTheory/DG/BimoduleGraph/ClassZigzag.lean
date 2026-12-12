import OAI.CategoryTheory.DG.ArrowMonoid
import OAI.CategoryTheory.DG.DGModule.Restriction

/-!
Zigzags between modules with distinguished cohomology classes describe transport of the classes
along a marked arrow.
-/

/-! ## Marks over named arrows -/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)

namespace BimoduleGraph

variable {ι I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {D : DG.DGCat}

def column (m : DGModule D) : Morita.LeftModule D.marked.dg :=
  .fromLeft m.toLeftModule m.unit

def rep (M : Morita.LeftModule A) : DGModule A.toCategory :=
  ⟨M.underlying.left (), M.unital.b ()⟩

def columnMap {m n : DGModule D} (f : m ⟶ n) : Morita.BimoduleMap (column m) (column n) :=
  ⟨⟨fun _ i => f.app i,
    fun _ _ i x b => (f.app i).map_smul x (b : ℂ),
    fun _ _ _ _ _ => f.linear ..⟩⟩

def repMap {M N : Morita.LeftModule A} (f : Morita.BimoduleMap M N) : rep M ⟶ rep N :=
  ⟨fun i => f.app i (), fun _ _ => f.underlying.left_natural ..⟩

private lemma pair_ext {x y z : Cochain} (p q : Pairing x y z)
    (e : ∀ a b, p.e a b = q.e a b) : p = q := by
  cases p; cases q; rw [Pairing.mk.injEq]
  exact LinearMap.ext fun _ => LinearMap.ext (fun _ => e _ _)

lemma column_rep (M : Morita.LeftModule A) : column (rep M) = M := by
  change Morita.Bimodule.mk (Bimodule.mk ..) _ = Morita.Bimodule.mk (Bimodule.mk ..) _
  rw [Morita.Bimodule.mk.injEq, Bimodule.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_, HEq.rfl⟩
  funext _ _ i
  apply pair_ext
  intro a b
  change ℂ at b
  change b • a = _
  have h := ((M.pairRight i () ()).e a).map_smul b (1 : ℂ)

  have e : (M.pairRight i () ()).e a (1 : ℂ) = a := M.unital.a i () a
  rw [e, show b • (1 : ℂ) = b by simp] at h
  exact h.symm

@[elab_as_elim] lemma column_induction {motive : Morita.LeftModule A → Prop}
    (M : Morita.LeftModule A) (col : ∀ m : DGModule A.toCategory, motive (column m)) : motive M :=
  column_rep M ▸ col (rep M)

abbrev fiber (m : DGModule D) (i : D.Obj) := Morita.Cohomology (m.C i)

def act {m : DGModule D} {i j : D.Obj} (a : D.marked.dg.cohomHom i j) (x : fiber m i) : fiber m j :=
  (m.act i j).H.e a x

structure FiberClass (m : DGModule D) where
  obj : D.Obj
  val : fiber m obj

def FiberClass.act {m : DGModule D} (x : FiberClass m) {j : D.Obj}
    (a : D.marked.dg.cohomHom x.obj j) :
    FiberClass m :=
  ⟨j, BimoduleGraph.act a x.val⟩

lemma val_inj {m : DGModule D} {i : D.Obj} : Injective (@FiberClass.mk D m i) := by
  intro x y h
  exact eq_of_heq (FiberClass.mk.inj h).2

def FiberClass.map {m n : DGModule D} (x : FiberClass m) (f : m ⟶ n) : FiberClass n :=
  ⟨x.obj, mapH (f.app _) x.val⟩

def FiberClass.zig {M N : Morita.LeftModule A} {e : Bool} (z : Morita.Zigzag e M N)
    (x : FiberClass (rep M)) :
    FiberClass (rep N) :=
  ⟨x.obj, z.cohomMap (j := ()) x.val⟩

/-- Transportability by a derived map. -/
inductive ClassZigzag : {m n : DGModule D} → (ι → FiberClass m) → (ι → FiberClass n) → Prop
  | fwd {m n : DGModule D} (f : m ⟶ n) (x : ι → FiberClass m) : ClassZigzag x (fun k => (x k).map f)
  | bwd {m n : DGModule D} (f : m ⟶ n) (w : WeakEq f) (x : ι → FiberClass m) : ClassZigzag (fun k => (x k).map f) x
  | trans {m n p : DGModule D} {x : ι → FiberClass m} {y : ι → FiberClass n} {z : ι → FiberClass p} :
      ClassZigzag x y → ClassZigzag y z → ClassZigzag x z

namespace ClassZigzag
variable {m n : DGModule D} {x : ι → FiberClass m} {y : ι → FiberClass n}

lemma index (h : ClassZigzag x y) (k : ι) : (y k).obj = (x k).obj := by
  induction h with
  | fwd | bwd => rfl
  | trans _ _ e e' => exact e'.trans e

lemma reindex (h : ClassZigzag x y) {ι' : Type} (r : ι' → ι) :
    ClassZigzag (fun l => x (r l)) (fun l => y (r l)) := by
  induction h with
  | fwd f => exact fwd f _
  | bwd f w => exact bwd f w _
  | trans _ _ e e' => exact e.trans e'

lemma refl (x : ι → FiberClass m) : ClassZigzag x x := by
  refine Eq.mp (congrArg (ClassZigzag x) (funext fun k => ?_)) (fwd (𝟙 m) x)
  exact congrArg (FiberClass.mk _) (Morita.BimoduleMap.id_h (P := column m) (j := ()) (x k).val)

lemma target (h : ClassZigzag x y) {y' : ι → FiberClass n} (e : ∀ k, y k = y' k) :
    ClassZigzag x y' :=
  funext e ▸ h

lemma forward (f : m ⟶ n) (e : ∀ k, (x k).map f = y k) : ClassZigzag x y :=
  (fwd f x).target e

lemma backward (f : m ⟶ n) (w : WeakEq f) (e : ∀ k, (x k).map f = y k) : ClassZigzag y x :=
  funext e ▸ bwd f w x

lemma derivedHom_column (h : ClassZigzag x y) :
    ∃ z : Morita.DerivedMap (column m) (column n), ∀ k, FiberClass.zig z (x k) = y k := by
  induction h with
  | fwd f =>
    refine ⟨(columnMap f).toZigzag, fun k => ?_⟩
    simp only [FiberClass.zig, Morita.BimoduleMap.toZigzag_h]; rfl
  | bwd f w x =>
    refine ⟨.backward (columnMap f) (fun i _ => w i), fun k => ?_⟩
    have e :
        (x k).map f = (⟨_, (columnMap f).mapCohomology (j := ()) (x k).val⟩ : FiberClass _) := rfl
    beta_reduce
    rw [e]
    dsimp only [FiberClass.zig]
    rw [Morita.Zigzag.backward_cohomMap, Morita.CohomologyMap.inv_apply]
    rfl
  | trans _ _ ih ih' =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨z', hz'⟩ := ih'
    refine ⟨z.trans z', fun k => ?_⟩
    rw [← hz', ← hz]
    simp only [FiberClass.zig, Morita.Zigzag.trans_cohomMap]

lemma derivedHom {M N : Morita.LeftModule A} {x : ι → FiberClass (rep M)}
    {y : ι → FiberClass (rep N)} (h : ClassZigzag x y) :
    ∃ z : Morita.DerivedMap M N, ∀ k, (x k).zig z = y k := by
  induction M using column_induction
  induction N using column_induction
  exact derivedHom_column h

lemma zig {M N : Morita.LeftModule A} {e : Bool} (z : Morita.Zigzag e M N)
    (x : ι → FiberClass (rep M)) :
    ClassZigzag x (fun k => (x k).zig z) := by
  induction z with
  | forward f =>
    apply forward (repMap f)
    intro k; simp only [FiberClass.zig, Morita.Zigzag.forward_cohomMap]; rfl
  | backward f w =>
    apply backward (repMap f) (fun i => w i ())
    intro k
    simp only [FiberClass.zig, Morita.Zigzag.backward_cohomMap]
    exact congrArg (FiberClass.mk _) (f.mapCohomology.apply_inv (f.bij w _ ()) (x k).val)
  | trans _ _ ih ih' =>
    apply ((ih x).trans (ih' _)).target
    intro k; simp only [FiberClass.zig, Morita.Zigzag.trans_cohomMap]

end ClassZigzag

open MarkedDG

attribute [local irreducible] Morita.Bimodule.comp Morita.barPairing

variable {X Y Z : MarkedDG}

section Raw
variable {f : I → J}

def lift (F : Morita.QuasiFunctor A B f) (N : Morita.LeftModule B) (i : I)
    (a : N.cohomology (f i) ()) :
    FiberClass (rep (F.bimodule ⊚ N)) :=
  ⟨i, F.mark i ⋈ a⟩

def RelatesAlong (F : Morita.QuasiFunctor A B f) (N : Morita.LeftModule B)
    {m : DGModule A.toCategory}
    (x : ι → FiberClass m) (y : ι → FiberClass (rep N)) : Prop :=
  ∃ a : ∀ k, N.cohomology (f (x k).obj) (),
    y = (fun k => ⟨_, a k⟩) ∧ ClassZigzag x (fun k => lift F N _ (a k))

lemma RelatesAlong.path {F G : Morita.QuasiFunctor A B f} (p : F.MarkedIso G)
    {N : Morita.LeftModule B} {m : DGModule A.toCategory}
    {x : ι → FiberClass m} {y : ι → FiberClass (rep N)} (h : RelatesAlong F N x y) :
    RelatesAlong G N x y := by
  obtain ⟨a, e, d⟩ := h
  refine ⟨a, e, (d.trans (ClassZigzag.zig (p.eqv.append N) _)).target ?_⟩
  intro k
  dsimp only [lift, FiberClass.zig]
  rw [Morita.Zigzag.append_barPairing, p.mark]

end Raw

/-- Derived transport over a named map. -/
def RelatesClasses (f : X ⟶ Y) {m : DGModule X.dgCat} {n : DGModule Y.dgCat}
    (x : ι → FiberClass m) (y : ι → FiberClass n) : Prop :=
  RelatesAlong f.rep (column n) x y

section
variable {f : I → J}

lemma relatesClasses_marked (F : Morita.QuasiFunctor A B f) (N : Morita.LeftModule B)
    {m : DGModule A.toCategory}
    {x : ι → FiberClass m} {y : ι → FiberClass (rep N)} :
    RelatesClasses F.markedMap x y ↔ RelatesAlong F N x y := by
  induction N using column_induction with | col n =>
  obtain ⟨p⟩ := marked_eq.mp (rep_marked F.markedMap)
  exact ⟨RelatesAlong.path p, RelatesAlong.path p.symm⟩

lemma relatesClasses_marked_mk (F : Morita.QuasiFunctor A B f) (N : Morita.LeftModule B)
    {m : DGModule A.toCategory}
    (x : ι → FiberClass m) (a : ∀ k, N.cohomology (f (x k).obj) ()) :
    RelatesClasses F.markedMap x (fun k => (⟨_, a k⟩ : FiberClass (rep N))) ↔
      ClassZigzag x (fun k => lift F N _ (a k)) := by
  rewrite [relatesClasses_marked F N]
  constructor
  · rintro ⟨a', e, h⟩
    have ha : a = a' := funext fun k => val_inj (m := rep N) (i := f (x k).obj) (congrFun e k)
    cases ha; exact h
  · exact fun h => ⟨a, rfl, h⟩

lemma canonicalLift (F : Morita.QuasiFunctor A B f) (N : Morita.LeftModule B) (i : ι → I)
    (a : ∀ k, N.cohomology (f (i k)) ()) :
    RelatesClasses F.markedMap (fun k => lift F N (i k) (a k))
      (fun k => (⟨_, a k⟩ : FiberClass (rep N))) :=
  (relatesClasses_marked F N).mpr ⟨a, rfl, .refl _⟩

end

lemma ClassZigzag.transport {M N : Morita.LeftModule A} (z : Morita.DerivedEquivalence M N)
    {x : ι → FiberClass (rep M)} {y : ι → FiberClass (rep N)}
    {m : DGModule A.toCategory} {w : ι → FiberClass m}
    (e : ∀ k, (x k).zig z = y k) :
    ClassZigzag w x ↔ ClassZigzag w y := by
  constructor
  · exact fun h => h.trans ((ClassZigzag.zig z x).target e)
  · intro h
    refine h.trans ((ClassZigzag.zig z.symm y).target ?_)
    intro k
    rw [← e]
    dsimp only [FiberClass.zig]
    rw [Morita.Zigzag.symm_apply]

section
variable {C : Morita.IndexedCategory K} {f : I → J} {g : J → K}

lemma whisker (F : Morita.QuasiFunctor A B f) {M N : Morita.LeftModule B} (i : ι → I)
    (a : ∀ k, M.cohomology (f (i k)) ()) (b : ∀ k, N.cohomology (f (i k)) ())
    (h : ClassZigzag (fun k => (⟨_, a k⟩ : FiberClass (rep M)))
        (fun k => (⟨_, b k⟩ : FiberClass (rep N)))) :
    ClassZigzag (fun k => lift F M (i k) (a k)) (fun k => lift F N (i k) (b k)) := by
  obtain ⟨z, hz⟩ := ClassZigzag.derivedHom (M := M) (N := N) h
  refine (ClassZigzag.zig (z.prepend F.bimodule) _).target ?_
  intro k
  have e : z.cohomMap (a k) = b k :=
    val_inj (m := rep N) (i := f (i k)) (hz k)
  dsimp only [lift, FiberClass.zig]
  rw [Morita.Zigzag.prepend_barPairing, e]

end

/-- Cartesian property. -/
lemma postcomp_iff (f : X ⟶ B.indexed) {g : J → K} {C : Morita.IndexedCategory K}
    (G : Morita.QuasiFunctor B C g) (N : Morita.LeftModule C)
    {m : DGModule X.dgCat} (x : ι → FiberClass m)
    (j : ι → J) (hj : ∀ k, j k = f.obj (x k).obj)
    (a : ∀ k, N.cohomology (g (j k)) ()) :
    RelatesClasses f x (fun k => lift G N (j k) (a k)) ↔
      RelatesClasses (f ≫ G.markedMap) x (fun k => (⟨_, a k⟩ : FiberClass (rep N))) := by
  induction f using MarkedDG.induction with | named f F =>
  obtain rfl : j = fun k => f (x k).obj := funext hj
  refine (relatesClasses_marked_mk F (G.bimodule ⊚ N) x (fun k => G.mark _ ⋈ a k)).trans ?_
  refine Iff.trans ?_ (relatesClasses_marked_mk (F.compose G) N x a).symm
  apply ClassZigzag.transport (Morita.barAssociator F.bimodule G.bimodule N)
  intro k
  dsimp only [FiberClass.zig, lift, Morita.QuasiFunctor.compose]
  exact congrArg (FiberClass.mk _) (Morita.barAssociator_pair ..)

namespace RelatesClasses
variable {f : X ⟶ Y} {g : Y ⟶ Z} {m : DGModule X.dgCat} {n : DGModule Y.dgCat}
  {p : DGModule Z.dgCat}
  {x : ι → FiberClass m} {y : ι → FiberClass n} {z : ι → FiberClass p}

lemma index (h : RelatesClasses f x y) (k : ι) : (y k).obj = f.obj (x k).obj := by
  obtain ⟨_, rfl, _⟩ := h; rfl

lemma reindex (h : RelatesClasses f x y) {ι' : Type} (r : ι' → ι) :
    RelatesClasses f (fun l => x (r l)) (fun l => y (r l)) := by
  obtain ⟨a, rfl, d⟩ := h
  exact ⟨fun l => a (r l), rfl, d.reindex r⟩

lemma comp (h : RelatesClasses f x y) (h' : RelatesClasses g y z) :
    RelatesClasses (f ≫ g) x z := by
  induction g using MarkedDG.induction with | named g G =>
  obtain ⟨a, rfl, d⟩ := h
  obtain ⟨b, rfl, e⟩ := (relatesClasses_marked G (column p)).mp h'
  dsimp only [lift] at e
  refine (postcomp_iff f G (column p) x _ (fun _ => rfl) b).mp ?_
  conv => arg 1; rw [← rep_marked f]
  refine (relatesClasses_marked f.rep (G.bimodule ⊚ column p)).mpr
    ⟨fun k => G.mark _ ⋈ b k, rfl, d.trans ?_⟩
  exact whisker f.rep (M := column n) (N := G.bimodule ⊚ column p)
    (fun k => (x k).obj) a (fun k => G.mark _ ⋈ b k) e

end RelatesClasses

section
variable {S T : DG.DGCat} (g : S ⟶ T) (n : DGModule T)

def restrictClass (i : S.Obj) (a : fiber n (g.obj i)) : FiberClass (DGModule.restrict g n) :=
  ⟨i, a⟩

lemma compare_restrictClass {m : DGModule S} (x : ι → FiberClass m) (i : ι → S.Obj)
    (a : ∀ k, fiber n (g.obj (i k))) :
    ClassZigzag x (fun k => restrictClass g n (i k) (a k)) ↔
    ClassZigzag x (fun k => lift (Morita.toQuasiFunctor (toFun g)) (column n) (i k) (a k)) := by
  apply ClassZigzag.transport ((column n).asRestriction (toFun g))
  intro k; dsimp only [lift, FiberClass.zig, restrictClass]
  rw [Morita.Bimodule.asRestriction_h]

lemma relatesClasses_strict {m : DGModule S} (x : ι → FiberClass m) (y : ι → FiberClass n) :
    RelatesClasses (strict g) x y ↔ ∃ a : ∀ k, fiber n (g.obj (x k).obj),
      y = (fun k => ⟨_, a k⟩) ∧ ClassZigzag x (fun k => restrictClass g n _ (a k)) := by
  refine (relatesClasses_marked (Morita.toQuasiFunctor (toFun g)) (column n)).trans ?_
  exact exists_congr fun a => and_congr_right fun _ =>
    (compare_restrictClass g n x (fun k => (x k).obj) a).symm

lemma restrictClass_canonicalLift (i : ι → S.Obj) (a : ∀ k, fiber n (g.obj (i k))) :
    RelatesClasses (strict g) (fun k => restrictClass g n (i k) (a k))
      (fun k => (⟨_, a k⟩ : FiberClass n)) :=
  (relatesClasses_strict g n _ _).mpr ⟨a, rfl, .refl _⟩

end

lemma exists_fiberValues {n : DGModule D} (y : ι → FiberClass n) (i : ι → D.Obj)
    (h : ∀ k, (y k).obj = i k) :
    ∃ a : ∀ k, fiber n (i k), y = (fun k => ⟨_, a k⟩) := by
  obtain rfl : i = fun k => (y k).obj := (funext h).symm
  exact ⟨fun k => (y k).val, rfl⟩

lemma relatesClasses_id {m n : DGModule X.dgCat} (x : ι → FiberClass m) (y : ι → FiberClass n) :
    RelatesClasses (𝟙 X) x y ↔ ClassZigzag x y := by
  refine (relatesClasses_strict (𝟙 X.dgCat) n x y).trans ?_
  constructor
  · rintro ⟨a, rfl, d⟩; exact d
  · intro h
    obtain ⟨a, rfl⟩ := exists_fiberValues y (fun k => (x k).obj) h.index
    exact ⟨a, rfl, h⟩

lemma relatesClasses_refl {m : DGModule X.dgCat} (x : ι → FiberClass m) :
    RelatesClasses (𝟙 X) x x :=
  (relatesClasses_id x x).mpr (.refl x)

lemma RelatesClasses.post {f : X ⟶ Y} {m : DGModule X.dgCat} {n p : DGModule Y.dgCat}
    {x : ι → FiberClass m} {y : ι → FiberClass n} {z : ι → FiberClass p}
    (h : RelatesClasses f x y) (e : ClassZigzag y z) : RelatesClasses f x z := by
  simpa only [comp_id] using h.comp ((relatesClasses_id (X := Y) y z).mpr e)

section
variable {S T : DG.DGCat} (g : S ⟶ T) [IsIso (strict g)] (n : DGModule T)
  (i : ι → S.Obj) (a : ∀ k, fiber n (g.obj (i k)))

lemma restrict_inverse :
    RelatesClasses (inv (strict g)) (fun k => (⟨_, a k⟩ : FiberClass n))
      (fun k => restrictClass g n (i k) (a k)) := by
  let G := Morita.toQuasiFunctor (toFun g)
  let y : ι → FiberClass n := fun k => ⟨_, a k⟩
  let x := fun k => lift G (column n) (i k) (a k)
  have hj : ∀ k, i k = (inv (strict g)).obj (y k).obj := fun k =>
    congrArg (fun f : S.marked ⟶ S.marked => f.obj (i k))
      (IsIso.hom_inv_id (strict g)).symm
  suffices h : RelatesClasses (inv (strict g)) y x from
    h.post ((compare_restrictClass g n x i a).mpr (.refl x))
  apply (postcomp_iff (inv (strict g)) G (column n) y i hj a).mpr
  change RelatesClasses (inv (strict g) ≫ strict g) y y
  rw [IsIso.inv_hom_id]
  exact relatesClasses_refl (X := T.marked) y

lemma precomp_strict (f : T.marked ⟶ Y) {p : DGModule Y.dgCat} (z : ι → FiberClass p) :
    RelatesClasses f (fun k => (⟨_, a k⟩ : FiberClass n)) z ↔
      RelatesClasses (strict g ≫ f) (fun k => restrictClass g n (i k) (a k)) z := by
  constructor
  · exact (restrictClass_canonicalLift g n i a).comp
  · intro h
    simpa only [IsIso.inv_hom_id_assoc] using (restrict_inverse g n i a).comp h

end

lemma comparison {f g : X ⟶ Y} {t : X.Obj → ArrowUnit Y.dg} (v : Comparison f g t)
    {m : DGModule X.dgCat} (n : DGModule Y.dgCat) (x : ι → FiberClass m)
    (a : ∀ k, fiber n (f.obj (x k).obj))
    (h : RelatesClasses f x (fun k => (⟨_, a k⟩ : FiberClass n))) :
    RelatesClasses g x (fun k =>
      (⟨_,act (m:=n) (v.representsIso (x k).obj).iso.val (a k)⟩ : FiberClass n)) := by
  induction f using MarkedDG.induction with | named f F =>
  induction g using MarkedDG.induction with | named g G =>
  have d := (relatesClasses_marked_mk F (column n) x a).mp h
  refine (relatesClasses_marked_mk G (column n) x
    (fun k => act (m := n) (v.representsIso (x k).obj).iso.val (a k))).mpr ?_
  obtain ⟨p, hp, ⟨z⟩⟩ := comparison_marked.mp v
  refine (d.trans (.zig (z.eqv.append (column n)) _)).target ?_
  intro k
  have he (i) : p i = (v.representsIso i).iso :=
    ArrowUnit.ofIso_inj ((hp i).trans (v.representsIso i).arrowUnit_iso.symm)
  dsimp only [lift, FiberClass.zig]
  rewrite [Morita.Zigzag.append_barPairing, z.app, Morita.barPairing_balance, he]
  rfl

lemma lift_act {f : I → J} (F : Morita.QuasiFunctor A B f) (N : Morita.LeftModule B) {i j : I}
    (u : A.cohomHom i j) (a : N.cohomology (f i) ()) :
    u ▷ (F.mark i ⋈ a) = F.mark j ⋈ (F.mapCohomology u ▷ a) := by
  rw [Morita.barPairing_leftAction, ← F.lift_mark, Morita.barPairing_balance]

lemma extend (f : X ⟶ Y)
    {m : DGModule X.dgCat} (n : DGModule Y.dgCat) (x : ι → FiberClass m)
    (a : ∀ k, fiber n (f.obj (x k).obj))
    (h : RelatesClasses f x (fun k => (⟨_, a k⟩ : FiberClass n)))
    (j : ι → X.Obj) (u : ∀ k, X.dg.cohomHom (x k).obj (j k)) :
    RelatesClasses f (fun k => (x k).act (u k)) (fun k =>
      (⟨_,act (m:=n) (f.map (u k)) (a k)⟩ : FiberClass n)) := by
  induction f using MarkedDG.induction with | named f F =>
  have d := (relatesClasses_marked_mk F (column n) x a).mp h
  obtain ⟨z, hz⟩ := ClassZigzag.derivedHom (M := column m) d
  refine (relatesClasses_marked_mk F (column n) (fun k => (x k).act (u k))
    (fun k => act (m := n) (F.mapCohomology (u k)) (a k))).mpr ?_
  refine (ClassZigzag.zig z _).target ?_
  intro k
  specialize hz k
  dsimp only [FiberClass.zig, lift] at hz
  have e := val_inj hz

  have c := z.leftAction (j := ()) (u k) (x k).val
  rewrite [e] at c
  dsimp only [FiberClass.act, FiberClass.zig, lift]
  have c' := c.trans (lift_act F (column n) (u k) (a k))
  have cp := congrArg (@FiberClass.mk _ (rep (F.bimodule ⊚ column n)) (j k)) c'
  exact cp

end BimoduleGraph

end

end OAI.CategoryTheory.DG
