import OAI.CategoryTheory.DG.PrismReflection
import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.SpatialAlgebra.Restriction

/-!
The envelope of a spatial operad extends diagrams over a prism and relates their compatibility to
disk generation.
-/

/-! Envelopes of arbitrary size and prism compatibility. -/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Functor
open EnhancedSewing PhasedTangle
universe u v
variable {h : PhaseMode} {U : Signatures.{u} h} {T : Decorations U}
variable {P Q : Topology.Prism}

/-- Active spatial arrows. -/
abbrev Envelope (T : Decorations U) := ActiveCat (Index T)

namespace Envelope

abbrev cell (x : Envelope T) := x.underlying.cell

abbrev base (T : Decorations U) := ActiveCat.embed (Index T) ⋙ Grothendieck.projection _

abbrev pull (x : Envelope T) (r : P ⟶ x.cell) : Envelope T :=
  ⟨x.underlying.pull r⟩

abbrev step (x : Envelope T) (r : P ⟶ x.cell) : x ⟶ x.pull r :=
  ⟨_, x.underlying.active_step r⟩

variable {x y : Envelope T}

lemma cocart_step (x : Envelope T) (r : P ⟶ x.cell) :
    Cocart (base T) (x.step r) where
  ext e d := ActiveCat.Hom.ext ((Grothendieck.lift_cocart _ _ _).ext (congrArg ActiveCat.Hom.underlying e) d)
  exists_lift g s e := by
    obtain ⟨k, h, d⟩ :=
      (Grothendieck.lift_cocart (IndexedSubstitution.indexedCat (ColorsOverPrism T)) r.op
          x.underlying.fiber).exists_lift g.underlying s e
    have hg := (Index.active_iff g.underlying).mp g.active
    rw [← h] at hg

    refine ⟨⟨k, (Index.active_iff k).mpr fun i => ?_⟩, ActiveCat.Hom.ext h, d⟩
    obtain ⟨j, hj⟩ := hg i
    refine ⟨j, ?_⟩
    erw [Index.operations_step_comp] at hj
    exact hj

/-- Pullback along a square. -/
abbrev across (f : x ⟶ y) (a : P ⟶ x.cell) (b : Q ⟶ y.cell)
    (r : Q ⟶ P) (e : r ≫ a = b ≫ f.underlying.base.unop) :
    x.pull a ⟶ y.pull b :=
  ⟨Grothendieck.square f.underlying a.op b.op r.op (congrArg Quiver.Hom.op e), by
    rw [Index.active_iff]
    have h :
        x.underlying.step a ≫ Grothendieck.square f.underlying a.op b.op r.op
          (congrArg Quiver.Hom.op e) =
        f.underlying ≫ y.underlying.step b := Grothendieck.canonicalMap_square f.underlying _ _ _ (congrArg Quiver.Hom.op e)
    have g := (Index.active_iff _).mp (f.active.comp (y.underlying.active_step b))
    rw [← h] at g
    intro i
    obtain ⟨j, hj⟩ := g i
    refine ⟨j, ?_⟩
    erw [Index.operations_step_comp] at hj
    exact hj⟩

@[reassoc] lemma step_across (f : x ⟶ y) (a : P ⟶ x.cell) (b : Q ⟶ y.cell)
    (r : Q ⟶ P) (e : r ≫ a = b ≫ f.underlying.base.unop) :
    x.step a ≫ across f a b r e = f ≫ y.step b :=
  ActiveCat.Hom.ext (Grothendieck.canonicalMap_square f.underlying _ _ _ (congrArg Quiver.Hom.op e))

open _root_.CategoryTheory.Prod

def extendPrism (T : Decorations U) : Envelope T × Topology.Prismᵒᵖ ⥤ Envelope T where
  obj z := z.1.pull (Topology.Prism.fst _ z.2.unop)
  map f := across f.1 _ _ (Topology.Prism.prodMap f.1.underlying.base.unop f.2.unop) rfl
  map_id _ := (cocart_step _ _).ext
    (by rw [step_across, prod_id_fst, id_comp, comp_id]) rfl
  map_comp _ _ := (cocart_step _ _).ext
    (by rw [step_across, step_across_assoc, step_across, prod_comp_fst, assoc]) rfl

abbrev start (T : Decorations U) : fst _ _ ⟶ extendPrism T where
  app z := z.1.step _
  naturality _ _ _ := by symm; apply step_across; rfl

abbrev prismExtension (x : Envelope T) : Topology.Prismᵒᵖ ⥤ Envelope T :=
  sectR x _ ⋙ extendPrism T

abbrev focus (x : Envelope T) : (const _).obj x ⟶ x.prismExtension :=
  whiskerLeft (sectR x _) (start T)

lemma prismExtension_map (x : Envelope T) {p q : Topology.Prismᵒᵖ} (r : p ⟶ q) :
    x.prismExtension.map r =
      (x.prismExtension.obj p).step (Topology.Prism.prodMap (𝟙 x.cell) r.unop) :=
  ActiveCat.Hom.ext (Index.ext rfl fun _ => Operation.pull_var ..)

section
variable {U : Signatures.{0} h} (T : Decorations U)

abbrev prismAction : PrismAction (Envelope T) :=
  (Grothendieck.splitPrismAction _).activeCat

lemma real_prismAction : (prismAction T).CompatibleJoin := SplitPrismAction.real_activeCat _

end

variable {I J : Type} [SmallCategory I] [SmallCategory J]

abbrev prismDiagram (y : I ⥤ Envelope T) : I × Topology.Prismᵒᵖ ⥤ Envelope T :=
  y.prod (𝟭 _) ⋙ extendPrism T

abbrev prismInclusion (y : I ⥤ Envelope T) :
    fst _ _ ⋙ y ⟶ prismDiagram y :=
  whiskerLeft (y.prod _) (start T)

abbrev extendMap {y : I ⥤ Envelope T} {z : J ⥤ Envelope T}
    (k : I ⥤ J) (α : y ⟶ k ⋙ z) :
    prismDiagram y ⟶ k.prod (𝟭 _) ⋙ prismDiagram z :=
  whiskerRight (α.prod (𝟙 _)) (extendPrism T)

@[reassoc] lemma tick_extendMap {y : I ⥤ Envelope T} {z : J ⥤ Envelope T}
    (k : I ⥤ J) (α : y ⟶ k ⋙ z) :
    prismInclusion y ≫ extendMap k α =
      whiskerLeft (fst _ _) α ≫ whiskerLeft (k.prod (𝟭 _)) (prismInclusion z) :=
  NatTrans.ext <| funext fun _ => ((start T).naturality _).symm

def CommutesWithPrisms (m : PrismAction I) (y : I ⥤ Envelope T) : Prop :=
  ∃ e : m.action ⋙ y ≅ prismDiagram y,
    ∀ i p, y.map (m.ray i p) ≫ e.hom.app (i, p) = (prismInclusion y).app (i, p)

lemma commutesWithPrisms_iff_commutes {U : Signatures.{0} h} {T : Decorations U}
    (m : PrismAction I) (y : I ⥤ Envelope T) :
    CommutesWithPrisms m y ↔ m.Commutes (prismAction T) y :=
  Iff.rfl

/-- Base compatibility and sends rays to cocartesian arrows. -/
lemma commutesWithPrisms_iff (m : PrismAction I) (y : I ⥤ Envelope T) :
    CommutesWithPrisms m y ↔
      m.Commutes PrismAction.standardAction (y ⋙ base T) ∧
      ∀ i p, Cocart (base T) (y.map (m.ray i p)) := by
  constructor
  · rintro ⟨e, d⟩
    refine ⟨⟨isoWhiskerRight e (base T), ?_⟩, ?_⟩
    · intro i p
      change (base T).map (y.map _) ≫ (base T).map _ = _
      rw [← (base T).map_comp, d]; rfl
    · intro i p
      have l : y.map (m.ray i p) = _ :=
        (e.app (i, p)).eq_comp_inv.mpr (d i p)
      rw [l]
      exact (cocart_step _ _).comp (Cocart.iso _ _)
  · rintro ⟨⟨e, d⟩, c⟩
    obtain ⟨a, b⟩ := Cocart.iso_compare
      (f := whiskerRight m.insertion y)
      (g := prismInclusion y)
      (fun _ => c _ _) (fun _ => cocart_step _ _) e
      (fun _ => d _ _)
    exact ⟨a, fun i p => (b (i, p)).1⟩

lemma cocart_iff {z z' : Envelope T} (f : z ⟶ z') :
    Cocart (base T) f ↔ IsIso f.underlying.fiber := by
  rw [← Grothendieck.cocart_iff]
  obtain ⟨a, h, d⟩ :=
    (cocart_step z f.underlying.base.unop).exists_lift f (𝟙 _) (by rw [comp_id];rfl)
  rw [← h]
  have c := cocart_step z f.underlying.base.unop
  have c' :=
    Grothendieck.lift_cocart (IndexedSubstitution.indexedCat _) f.underlying.base z.underlying.fiber
  constructor
  · intro k
    have := (c.right k).isIso (by rw [d];infer_instance)
    have : IsIso a.underlying :=
      ((ActiveCat.embed _).mapIso (asIso a)).isIso_hom
    exact c'.comp (Cocart.iso _ _)
  · intro k
    have i : IsIso a.underlying :=
      (c'.right k).isIso (show IsIso ((base T).map a) by rw [d];infer_instance)
    have : IsIso a :=
      (ActiveCat.ofIso (asIso a.underlying)).isIso_hom
    exact c.comp (Cocart.iso _ _)

lemma commutesWithPrisms_prismExtension (x : Envelope T) :
    CommutesWithPrisms PrismAction.standardAction x.prismExtension := by
  rw [commutesWithPrisms_iff]
  obtain ⟨e, d⟩ := PrismAction.compatibleJoin_standardAction ((base T).obj x)
  refine ⟨⟨e.symm, ?_⟩, fun i p => ?_⟩
  · intro i p
    exact (e.app (i, p)).eq_comp_inv.mpr (d i p).1 |>.symm
  · rw [prismExtension_map]
    exact cocart_step _ _

/-- Any prism diagram over the identity which is cocartesian on rising rays. -/
lemma commutesWithPrisms_plain (y : Topology.Prismᵒᵖ ⥤ Envelope T) (e : y ⋙ base T = 𝟭 _)
    (c : ∀ i p, Cocart (base T) (y.map (PrismAction.inL i p))) :
    CommutesWithPrisms PrismAction.standardAction y := by
  rw [commutesWithPrisms_iff, e]
  exact ⟨PrismAction.commutes_id _, c⟩

def HasPrismExtension (y : I ⥤ Envelope T) : Prop :=
  ∃ m : PrismAction I, m.CompatibleJoin ∧ CommutesWithPrisms m y

lemma hasPrismExtension_prismExtension (x : Envelope T) : HasPrismExtension x.prismExtension :=
  ⟨_, PrismAction.compatibleJoin_standardAction, commutesWithPrisms_prismExtension x⟩

end Envelope

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Functor
open EnhancedSewing PhasedTangle
universe u v
variable {h : PhaseMode} {U : Signatures.{u} h} {T : Decorations U}
variable {P Q : Topology.Prism}

namespace Envelope
open _root_.CategoryTheory.Prod

variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {y : I ⥤ Envelope T} {z : J ⥤ Envelope T}

/-- Hom weight. -/
abbrev representable (x : Envelope T) := coyoneda.obj (.op x)

abbrev testMap (x : Envelope T) (k : I ⥤ J) (α : y ⟶ k ⋙ z) :
    y ⋙ x.representable ⟶ k ⋙ z ⋙ x.representable :=
  whiskerRight α x.representable

/-- Test on Hom-weights. -/
def MatchesRepresentable (x : Envelope T) (k : I ⥤ J) (α : y ⟶ k ⋙ z) : Prop :=
  DiscreteHocolimEquiv k (testMap x k α)

def MatchesPrismExtension (x : Envelope T) (k : I ⥤ J) (α : y ⟶ k ⋙ z) : Prop :=
  MatchesRepresentable x (k.prod (𝟭 _)) (extendMap k α)

lemma entry_resolves (m : PrismAction I) (r : m.CompatibleJoin) (X : I ⥤ Type) :
    Resolves (whiskerRight m.insertion X) := by
  obtain ⟨Y, e, h⟩ := m.prismReflection_exists (X ⋙ discreteSSet)
  have t := (h.fiberHocolimIso r).totalIso r
  obtain ⟨f, hf, d⟩ := h
  suffices HocolimIso (ho (whiskerRight m.insertion (X ⋙ discreteSSet))) from this
  apply (hf.hocolimEquiv.before_iff (𝟭 _) (ho (whiskerRight m.insertion (X ⋙ discreteSSet)))).mp
  erw [res_id, d]
  exact ((PrismAction.homotopyFinal_fst I).preservesHocolim _).paste_iff _ _ |>.mpr t

lemma HasPrismExtension.tick_resolves (hy : HasPrismExtension y) (R : Envelope T ⥤ Type) :
    Resolves (whiskerRight (prismInclusion y) R) := by
  obtain ⟨m, r, e, h⟩ := hy
  have d : whiskerRight m.insertion y ≫ e.hom = prismInclusion y :=
    NatTrans.ext <| funext fun _ => h _ _
  rw [← d, whiskerRight_comp]
  exact Resolves.trans (entry_resolves m r (y ⋙ R)) (Resolves.iso _)

/-- Raw test suffices when both diagrams already sweep. -/
lemma matchesPrismExtension_iff (hy : HasPrismExtension y) (hz : HasPrismExtension z)
    (x : Envelope T) (k : I ⥤ J) (α : y ⟶ k ⋙ z) :
    MatchesPrismExtension x k α ↔ MatchesRepresentable x k α := by
  unfold MatchesPrismExtension MatchesRepresentable testMap
  rw [← DiscreteHocolimEquiv.pre_iff (hy.tick_resolves x.representable), ← whiskerRight_comp,
    tick_extendMap, whiskerRight_comp]

  refine (DiscreteHocolimEquiv.post_iff (u := k.prod (𝟭 _))
    (Y := fst _ _ ⋙ z ⋙ x.representable) (Y' := prismDiagram z ⋙ x.representable)
    (f := whiskerRight (whiskerLeft (fst _ _) α) x.representable)
    (hz.tick_resolves x.representable)).trans ?_
  unfold DiscreteHocolimEquiv
  refine (((PrismAction.homotopyFinal_fst J).preservesHocolim
        (z ⋙ x.representable ⋙ discreteSSet)).prefix_iff _ _).symm.trans ?_
  erw [← ((PrismAction.homotopyFinal_fst I).preservesHocolim _).paste_iff k, res_ho]
  rfl

def extendOverPrisms {a b : Envelope T} (f : a ⟶ b) : a.prismExtension ⟶ b.prismExtension :=

  whiskerRight (show sectR a Topology.Prismᵒᵖ ⟶ sectR b Topology.Prismᵒᵖ from
    { app := fun p => f ×ₘ 𝟙 p
      naturality := fun _ _ r =>
        Prod.hom_ext ((id_comp f).trans (comp_id _).symm)
          ((comp_id r).trans (id_comp _).symm) }) (extendPrism T)

@[reassoc] lemma focus_extendOverPrisms {a b : Envelope T} (f : a ⟶ b) :
    a.focus ≫ extendOverPrisms f = (const _).map f ≫ b.focus :=
  NatTrans.ext <| funext fun _ => ((start T).naturality _).symm

/-- Resolves from x over a single arrow. -/
def ResolvesRepresentable (x : Envelope T) {a b : Envelope T} (f : a ⟶ b) : Prop :=
  Resolves (whiskerRight (extendOverPrisms f) x.representable)

lemma resolvesRepresentable_bijective (x : Envelope T) {a b : Envelope T} (f : a ⟶ b)
    (i : ∀ p, Function.Bijective
      (fun g => g ≫ (extendOverPrisms f).app p :
        (x ⟶ _) → (x ⟶ _))) :
    ResolvesRepresentable x f := by
  have i' (p) : IsIso ((whiskerRight (extendOverPrisms f) x.representable).app p) :=
    (isIso_iff_bijective _).mpr (i p)
  have := NatIso.isIso_of_isIso_app (whiskerRight (extendOverPrisms f) x.representable)
  exact Resolves.iso _

end Envelope

end

/-! Spatial density criteria and the generation predicate. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Functor
open EnhancedSewing PhasedTangle
universe u v
variable {h : PhaseMode} {U : Signatures.{u} h} {T : Decorations U}
variable {P Q : Topology.Prism}

open _root_.CategoryTheory.Prod Envelope
attribute [local instance] DGCat.relativeDK

structure DiskTest (h : PhaseMode) where
  n : ℕ
  signature : Fin n → Background h diskCylinder
  fill (i : Fin n) : DecoratedTangle (signature i)

namespace DiskTest
variable (a : DiskTest h)

/-- The same signatures as a small box context. -/
def small : Envelope (diskSignatures h) :=
  ⟨Index.atCell (P := Topology.Prism.unit)
    ⟨a.n, fun i => ⟨(), fun _ => a.signature i, fun _ => ⟨a.fill i⟩, .const _⟩⟩⟩

def testObject : Envelope (allSignatures h) :=
  ⟨Index.atCell ⟨a.n, fun i => vertex (a.signature i)⟩⟩

def objectTuple : ObjectTuple a.testObject.underlying := fun i => ofObject (a.fill i)

end DiskTest

abbrev ambientInclusion (U : Signatures.{u} h) : Envelope (plain U) ⥤ Envelope (allSignatures h) :=
  (ambientSignatures U).tight.activeCat

abbrev diskEnvelopeInclusion (h : PhaseMode) := ambientInclusion (diskCylinderSignatures h)

def extendByDisk (h : PhaseMode) {B : Type} (R : B → Manifold.Collars.CollaredPiece 2) :=
  all h (Option.elim · diskCylinder R)

abbrev extendedSignatures (h : PhaseMode) {B : Type} (R : B → Manifold.Collars.CollaredPiece 2) :=
  plain (extendByDisk h R)

abbrev includeDisk (h : PhaseMode) {B : Type} (R : B → Manifold.Collars.CollaredPiece 2) :
    Envelope (diskSignatures h) ⥤ Envelope (extendedSignatures h R) :=
  (addDiskCylinder R).tight.activeCat

variable {F G : GlobalDiagram h}

def RespectsDiskTests (F : GlobalDiagram h) : Prop :=
  ∀ {I J : Type} [SmallCategory I] [SmallCategory J]
    {y : I ⥤ Envelope (allSignatures h)} {z : J ⥤ Envelope (allSignatures h)}
    (k : I ⥤ J) (α : y ⟶ k ⋙ z),
    (∀ a : DiskTest h, MatchesPrismExtension a.testObject k α) →
    HocolimEquiv k (Y := z ⋙ F.activeCat) (ho (whiskerRight α F.activeCat))

structure Generated (F : GlobalDiagram h) : Prop where
  respectsDiskTests : RespectsDiskTests F
  diskDensity {B : Type} (R : B → Manifold.Collars.CollaredPiece 2) :
    (prismAction _).ReflectedLan (includeDisk h R)
      (Y := ambientInclusion (extendByDisk h R) ⋙ F.activeCat)
      (𝟙 (Ho.of (diskEnvelopeInclusion h ⋙ F.activeCat)))

lemma respectsDiskTests_iff {f : F ⟶ G} (w : WeakEq f) :
    RespectsDiskTests F ↔ RespectsDiskTests G := by
  let e : F.activeCat ⟶ G.activeCat := (SplitDiagram.forget _ _).map f
  unfold RespectsDiskTests
  refine forall_congr' fun I => forall_congr' fun J => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun y => forall_congr' fun z =>
      forall_congr' fun k => forall_congr' fun α => imp_congr_right fun _ => ?_
  have : IsIso (ho (whiskerLeft z e)) := WeakEq.isIso (fun _ => w _)
  have : IsIso (ho (whiskerLeft y e)) := WeakEq.isIso (fun _ => w _)
  have q : whiskerRight α F.activeCat ≫ whiskerLeft k (whiskerLeft z e) =
      whiskerLeft y e ≫ whiskerRight α G.activeCat :=
    NatTrans.ext <| funext fun _ => e.naturality _
  erw [← HocolimEquiv.post_iff _ _ (ho (whiskerLeft z e)),
    res_ho, ← ho_comp, q, ho_comp, HocolimEquiv.pre_iff]

private lemma diskDensity_id_congr {I J : Type} [SmallCategory I] [SmallCategory J]
    {Y Z : J ⥤ DGCat} (m : PrismAction J) (u : I ⥤ J) (e : DerivedHom Y Z) [IsIso e] :
    m.ReflectedLan u (Y := Y) (𝟙 _) ↔ m.ReflectedLan u (Y := Z) (𝟙 _) := by
  constructor
  · intro h
    simpa using ((h.post e).pre (inv (res u e)))
  · intro h
    simpa using ((h.post (inv e)).pre (inv (res u (inv e))))

lemma generated_iff {f : F ⟶ G} (w : WeakEq f) :
    Generated F ↔ Generated G := by
  let e : F.activeCat ⟶ G.activeCat := (SplitDiagram.forget _ _).map f

  have w' {B : Type} (R : B → Manifold.Collars.CollaredPiece 2) :
      IsIso (ho (whiskerLeft (ambientInclusion (extendByDisk h R)) e)) :=
    WeakEq.isIso (fun _ => w _)
  let eq {B : Type} (R : B → Manifold.Collars.CollaredPiece 2) :=
    diskDensity_id_congr (prismAction _) (includeDisk h R)
    (ho (whiskerLeft (ambientInclusion (extendByDisk h R)) e))
  exact ⟨fun v => ⟨(respectsDiskTests_iff w).mp v.respectsDiskTests, fun R => (eq R).mp
        (v.diskDensity R)⟩,
    fun v => ⟨(respectsDiskTests_iff w).mpr v.respectsDiskTests, fun R => (eq R).mpr (v.diskDensity R)⟩⟩

lemma RespectsDiskTests.labelledDiagram (r : RespectsDiskTests F) (s : IsLocal F) :
    RespectsDiskTests (labelledDiagram F) :=
  (respectsDiskTests_iff ((weakEq_labelInclusion F).mpr s.labelsEssSurj)).mpr r

lemma Generated.labelledDiagram (r : Generated F) (s : IsLocal F) : Generated (labelledDiagram F) :=
  (generated_iff ((weakEq_labelInclusion F).mpr s.labelsEssSurj)).mpr r

/-- If diagrams already sweep the prism direction, no extra prism needed. -/
lemma RespectsDiskTests.narrow (r : RespectsDiskTests F)
    {I J : Type} [SmallCategory I] [SmallCategory J]
    {y : I ⥤ Envelope (allSignatures h)} {z : J ⥤ Envelope (allSignatures h)}
    (hy : HasPrismExtension y) (hz : HasPrismExtension z)
    (k : I ⥤ J) (α : y ⟶ k ⋙ z)
    (t : ∀ a : DiskTest h, MatchesRepresentable a.testObject k α) :
    HocolimEquiv k (Y := z ⋙ F.activeCat) (ho (whiskerRight α F.activeCat)) :=
  r k α fun a => (matchesPrismExtension_iff hy hz a.testObject k α).mpr (t a)

private lemma constant_dk {J : Type} [SmallCategory J]
    {x y : DGCat} (f : x ⟶ y)
    (e : HocolimIso (ho ((const J).map f))) (j : J) :
    DGCat.DKEquivalence f := by
  let X := (const J).obj x
  let Y := (const J).obj y
  let g : DerivedHom X Y := ho ((const J).map f)
  have i : IsIso g := by
    obtain ⟨a, h⟩ := (e x).2 (𝟙 (Ho.of X))
    simp only [HocolimEquiv.pull, res_id] at h
    refine ⟨a, h, (e y).1 ?_⟩
    simp only [HocolimEquiv.pull, res_id]
    erw [← assoc, h, id_comp]
  have : IsIso (ho f) := by
    have h : IsIso (hoEval j g) := inferInstance
    dsimp only [g] at h
    rw [hoEval_ho] at h
    exact h
  exact DGCat.dk_sat _

/-- Single-arrow version. -/
lemma RespectsDiskTests.dk (r : RespectsDiskTests F) (s : IsLocal F)
    {x y : Envelope (allSignatures h)}
    (f : x ⟶ y) (t : ∀ a : DiskTest h, ResolvesRepresentable a.testObject f) :
    DGCat.DKEquivalence (F.activeCat.map f) := by
  have g : HocolimIso (ho (whiskerRight (extendOverPrisms f) F.activeCat)) :=
    r.narrow x.hasPrismExtension_prismExtension y.hasPrismExtension_prismExtension (𝟭 _) (extendOverPrisms f) t
  let k (a : Envelope (allSignatures h)) :
      (const _).obj (F.activeCat.obj a) ⟶ a.prismExtension ⋙ F.activeCat :=
    (constComp _ a F.activeCat).inv ≫ whiskerRight a.focus F.activeCat
  have w (a : Envelope (allSignatures h)) : HocolimIso (ho (k a)) := by
    have : WeakEq (k a) := fun p =>
      WeakEq.comp (WeakEq.iso ((constComp _ a F.activeCat).inv.app p)) (s.prismLocal _ _)
    exact @HocolimIso.iso _ _ _ _ _ _ _ _ this.isIso
  refine constant_dk _ ?_ (Opposite.op Topology.Prism.unit)
  rw [← (w y).left, ← ho_comp]

  have d : (const _).map (F.activeCat.map f) ≫ k y =
      k x ≫ whiskerRight (extendOverPrisms f) F.activeCat := by
    ext p
    dsimp only [k]
    change F.activeCat.map f ≫ 𝟙 _ ≫ F.activeCat.map _ = (𝟙 _ ≫ F.activeCat.map _) ≫
      F.activeCat.map _
    rw [id_comp, id_comp, ← F.activeCat.map_comp, ← F.activeCat.map_comp]
    exact congrArg _ (congrArg (fun α => NatTrans.app α p) (focus_extendOverPrisms f).symm)
  rw [d, ho_comp]
  exact (w x).comp g

def ForgetPhase.ForgetDiskEquivalence {G' : GlobalDiagram .bare} (e : ForgetPhase F G') : Prop :=
  ∀ x, DGCat.DKEquivalence (e.app ((diskEnvelopeInclusion h).obj x).underlying)

namespace PhasePair

structure DiskGenerated (S : PhasePair) : Prop where
  full (h : PhaseMode) : Generated (S.globalDiagram h)
  forgetDiskEquivalence : S.forgetPhase.ForgetDiskEquivalence

lemma DiskGenerated.on_labelledDiagram {S : PhasePair} (g : S.DiskGenerated) (h : PhaseMode) :
    Generated (labelledDiagram (S.globalDiagram h)) :=
  (g.full h).labelledDiagram (S.isLocal h)

lemma DiskGenerated.labelledDiagram_forgetDiskEquivalence {S : PhasePair} (g : S.DiskGenerated) :
    S.forgetPhase.globalDiagramDim.ForgetDiskEquivalence :=
  fun x => (S.forgetPhase.dk_labelledDiagramArrow (S.isLocal _) (S.isLocal _) _).mpr
    (g.forgetDiskEquivalence x)

end PhasePair

end

end OAI.Geometry.Skein.SpatialAlgebra
