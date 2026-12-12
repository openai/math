import OAI.CategoryTheory.DG.GrassmannH.ModuleActions
import OAI.CategoryTheory.DG.PointedCospans
import OAI.CategoryTheory.DG.RepDiagram
import OAI.CategoryTheory.DG.RepresentationLifts

/-!
A unit class extends along a cocartesian arrow and then by restriction. Marked sections transport
these classes compatibly with splits.
-/

namespace OAI.CategoryTheory.DG.RepLift

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open TotalRepOver GrassmannH
open DGModule hiding assoc

variable {X Y Z : TotalRep}
    {a : X.base.Obj} {b : Y.base.Obj} {c : Z.base.Obj}

abbrev FiberH (X : TotalRep) (a : X.base.Obj) := GrassmannFiberH X.rep a

abbrev mapH (f : X ⟶ Y) (x : FiberH X a) : FiberH Y (f.base.obj a) :=
  arrow (f.hom.app a) x

def transportH (f : X ⟶ Y) (h : f.base.obj a = b) (x : FiberH X a) : FiberH Y b :=
  h ▸ mapH f x

theorem transportH_rfl (f : X ⟶ Y) (x : FiberH X a) :
    transportH f rfl x = mapH f x := rfl

theorem transportH_congr {f g : X ⟶ Y} (e : f = g)
    {h : f.base.obj a = b} {k : g.base.obj a = b}
    (x : FiberH X a) : transportH f h x = transportH g k x := by subst e; rfl

theorem transportH_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f.base.obj a = b) (k : g.base.obj b = c) (x : FiberH X a) :
    transportH g k (transportH f h x) =
      transportH (f ≫ g) ((congrArg g.base.obj h).trans k) x := by
  subst h k
  exact (arrow_comp (f.hom.app a) (g.hom.app _) x).symm

theorem transportH_square {Y' : TotalRep} {b' : Y'.base.Obj}
    {f : X ⟶ Y} {f' : X ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z}
    (e : f ≫ g = f' ≫ g') (h : f.base.obj a = b) (k : g.base.obj b = c)
    (h' : f'.base.obj a = b') (k' : g'.base.obj b' = c)
    (x : FiberH X a) :
    transportH g k (transportH f h x) = transportH g' k' (transportH f' h' x) := by
  rw [transportH_comp, transportH_comp]
  exact transportH_congr e x

lemma transportH_bijective {f : X ⟶ Y} (br : FiberQuasi f) (h : f.base.obj a = b) :
    Function.Bijective (transportH f h) := by
  subst h
  exact (arrow_bij _).mpr (br a)

lemma transportH_id (x : FiberH X a) : transportH (𝟙 _) rfl x = x :=
  arrow_id _

lemma transportH_act {a' : X.base.Obj} {b' : Y.base.Obj} (f : X ⟶ Y)
    (h : f.base.obj a = b) (k : f.base.obj a' = b')
    (u : GrassmannHomH X.base a a') (x : FiberH X a) :
    transportH f k (act X.rep u x) =
      act Y.rep (arrow (DGCat.on f.base h k) u) (transportH f h x) := by
  subst h k; exact send_over_act f.hom u x

@[elab_without_expected_type] def tensorClass (x : FiberH X a) (y : FiberH Y b) :
    FiberH (X ⊗ Y) (a, b) :=
  GrassmannH.pair x y

lemma transportH_tensor {X' Y' : TotalRep} {a' : X'.base.Obj} {b' : Y'.base.Obj}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : f.base.obj a = a') (k : g.base.obj b = b')
    (x : FiberH X a) (y : FiberH Y b) :
    @transportH (X ⊗ Y) (X' ⊗ Y') (Prod.mk a b) (Prod.mk a' b') (f ⊗ₘ g)
      (congrArg₂ Prod.mk h k) (tensorClass x y) =
      tensorClass (transportH f h x) (transportH g k y) := by
  subst h k
  exact arrow_tensorHom (f.hom.app a) (g.hom.app b) x y

lemma tensorClass_act {a' : X.base.Obj} {b' : Y.base.Obj}
    (u : GrassmannHomH X.base a a') (v : GrassmannHomH Y.base b b')
    (x : FiberH X a) (y : FiberH Y b) :
    @act (X.base ⊗ Y.base) (Prod.mk a b) (Prod.mk a' b') (X ⊗ Y).rep
        (without_expected_type tensorHom u v) (tensorClass x y) =
      tensorClass (X := X) (Y := Y) (act X.rep u x) (act Y.rep v y) :=
  post_tensor (X.rep.act a a') (Y.rep.act b b') u v x y

def unitClass : FiberH (𝟙_ TotalRep) () := GrassmannH.unitVec

lemma unitClass_ident :
    unitClass = GrassmannH.ident (𝟙_ DG.DGCat) () := by
  apply represents_unitVec.unique
  exact represents_one (BigradedDG.Morita.IndexedCategory.ofCategory (𝟙_ DG.DGCat)) ()

lemma transportH_unitor (x : FiberH X a) :
    @transportH (𝟙_ TotalRep ⊗ X) X (Prod.mk () a) a
      (λ_ X).hom rfl (tensorClass unitClass x) = x :=
  arrow_leftUnitor x

section Yoneda

variable {A B : DG.DGCat}

/-- Representable lifts. -/
abbrev representable (A : DG.DGCat) (a : A.Obj) := ofRep (corep a)

def mapRepresentable (u : A ⟶ B) (a : A.Obj) : representable A a ⟶ representable B (u.obj a) where
  base := u
  hom := { app b := u.map a b
           linear := fun x z => u.map_comp x z }

private lemma mapRepresentable_comp (u : A ⟶ B) (a : A.Obj)
    (f : representable B (u.obj a) ⟶ X) :
    yonedaEval (mapRepresentable u a ≫ f).hom = yonedaEval f.hom :=
  congrArg (f.hom.app _) (u.map_unit a)

theorem cocartesian_mapRepresentable (u : A ⟶ B) (a : A.Obj) :
    Cocartesian forgetRep (mapRepresentable u a) := by
  rintro T ⟨v, h⟩ k e
  change u ≫ k = v at e
  subst v
  let g : corep (u.obj a) ⟶ restrict k T.rep :=
    fromCorep _ (cycle_yonedaEval h)
  have hg : yonedaEval g = yonedaEval h := yonedaEval_fromCorep _ _
  refine ⟨⟨k, g⟩, ⟨rfl, TotalRepOver.Hom.ext rfl (heq_of_eq (yonedaEval_injective ?_))⟩, ?_⟩
  · exact (mapRepresentable_comp u a (X := T) ⟨k, g⟩).trans hg
  rintro ⟨j, f⟩ ⟨e, hf⟩
  change j = k at e; subst j
  refine TotalRepOver.Hom.ext rfl (heq_of_eq (yonedaEval_injective ?_))
  exact (mapRepresentable_comp u a (X := T) ⟨k, f⟩).symm.trans
    ((congrArg yonedaEval (eq_of_heq (Hom.mk.inj hf).2)).trans hg.symm)

abbrev representableUnit (a : A.Obj) : 𝟙_ TotalRep ⟶ representable A a :=
  mapRepresentable (DGCat.point a) ()

lemma transportH_representableUnit (a : A.Obj) :
    @transportH (𝟙_ TotalRep) (representable _ a) () a (representableUnit a) rfl unitClass =
      GrassmannH.ident A a := by
  erw [unitClass_ident]
  exact via_ident (DGCat.point a) ()

lemma representable_iso_of_cocartesian (a : A.Obj) (M : DGModule A)
    (u : 𝟙_ TotalRep ⟶ ofRep M)
    (co : Cocartesian forgetRep u) (eqn : forgetRep.map u = DGCat.point a) :
    ∃ i : corep a ≅ M, representableUnit a ≫ (TotalRep.fiber A).map i.hom = u := by
  have coc : Cocartesian forgetRep (representableUnit a) :=
    cocartesian_mapRepresentable (DGCat.point a) ()
  obtain ⟨f, hf, s⟩ := (coc u (𝟙 A) ((comp_id _).trans eqn.symm)).exists
  obtain ⟨i, rfl⟩ := fiber_exists (Q := 𝟭 DG.DGCat) (M := corep a) (N := M) f hf
  have hut : IsIso i :=
    (fiber_isIso_iff (Q := 𝟭 DG.DGCat) _).mp
      ((coc.cancel (s.symm ▸ co)).isIso (hf.symm ▸ IsIso.id _))
  exact ⟨asIso i, s⟩

end Yoneda

/-- A cartesian pull and cocartesian unit in one square. -/
structure RepresentableLift (f : PointedTarget) (P : DGModule f.src) (Q : DGModule f.tgt) where
  stack : HomOver P Q f.arrow
  unit : 𝟙_ TotalRep ⟶ ofRep Q
  point : unit.base.obj () = f.basepoint
  cartesian : Cartesian forgetRep (mkHomOver _ _ f.arrow stack)
  cocartesian : Cocartesian forgetRep unit

namespace RepresentableLift

variable {f : PointedTarget} {P : DGModule f.src} {Q : DGModule f.tgt}
    (s : RepresentableLift f P Q)

abbrev stackMap := mkHomOver _ _ f.arrow s.stack

instance : IsIso s.stack := (cartesian_iff _).mp s.cartesian

lemma unit_base : forgetRep.map s.unit = DGCat.point f.basepoint :=
  DGCat.unit_ext s.point

def universalClass : FiberH (ofRep Q) f.basepoint :=
  transportH s.unit s.point unitClass

def representingIso : corep f.basepoint ≅ Q :=
  (representable_iso_of_cocartesian _ _ _ s.cocartesian s.unit_base).choose

lemma representingIso_eq :
    representableUnit f.basepoint ≫ (TotalRep.fiber _).map s.representingIso.hom = s.unit :=
  (representable_iso_of_cocartesian _ _ _ s.cocartesian s.unit_base).choose_spec

lemma send_representingIso_ident :
    send s.representingIso.hom f.basepoint (ident _ f.basepoint) = s.universalClass := by
  have e : @transportH (representable _ f.basepoint) (ofRep Q) f.basepoint f.basepoint
      ((TotalRep.fiber _).map s.representingIso.hom)
      rfl (@transportH (𝟙_ TotalRep) (representable f.tgt f.basepoint) () f.basepoint
        (representableUnit f.basepoint) rfl unitClass) =
      @transportH (𝟙_ TotalRep) (ofRep Q) () f.basepoint s.unit s.point unitClass := by
    rw [transportH_comp]
    exact transportH_congr s.representingIso_eq unitClass
  rw [transportH_representableUnit] at e
  exact e

private lemma act_unitClass {A : DG.DGCat} {x z : A.Obj} {M : DGModule A}
    (g : corep x ⟶ M) (w : GrassmannHomH A x z) :
    send g z w = act M w (send g x (ident A x)) := by
  rw [← send_act, show act (corep x) w (ident A x) = w from GrassmannH.mul_one w]

lemma send_representingIso {z : f.tgt.Obj} (w : GrassmannHomH f.tgt f.basepoint z) :
    send s.representingIso.hom z w = act Q w s.universalClass := by
  rw [← s.send_representingIso_ident]; exact act_unitClass ..

abbrev pullIso : restrict f.arrow (corep f.basepoint) ≅ P :=
  (pull f.arrow).mapIso s.representingIso ≪≫ (asIso s.stack).symm

lemma stack_pullIso : s.pullIso.hom ≫ s.stack = (pull f.arrow).map s.representingIso.hom := by
  change (_ ≫ inv s.stack) ≫ s.stack = _
  rw [_root_.CategoryTheory.Category.assoc, IsIso.inv_hom_id, comp_id]
  rfl

def classEquiv (x : f.src.Obj) : f.PointedHom x ≃ FiberH (ofRep P) x :=
  Equiv.ofBijective (send s.pullIso.hom x)
    ((arrow_bij ((ev x).map s.pullIso.hom)).mpr (WeakEq.iso ((ev x).map s.pullIso.hom)))

lemma send_pullIso (x : f.src.Obj) (m : f.PointedHom x) :
    send s.pullIso.hom x m = s.classEquiv x m := rfl

private lemma send_after {A : DG.DGCat} {M N P : DGModule A}
    {u : M ⟶ N} {v : N ⟶ P} {w : M ⟶ P} (e : u ≫ v = w)
    (x : A.Obj) (m : GrassmannFiberH M x) :
    send v x (send u x m) = send w x m := by
  subst w; exact (arrow_comp (u.app x) (v.app x) m).symm

lemma mapH_classEquiv {x : f.src.Obj} (m : f.PointedHom x) :
    mapH s.stackMap (s.classEquiv x m) = act Q m s.universalClass := by
  rw [← s.send_pullIso]
  exact (send_after s.stack_pullIso x m).trans (s.send_representingIso m)

lemma transportH_classEquiv {x : f.src.Obj} (m : f.PointedHom x) :
    @transportH (ofRep P) (ofRep Q) x (f.arrow.obj x) s.stackMap rfl (s.classEquiv x m)
      = act Q m s.universalClass :=
  s.mapH_classEquiv m

variable {g : PointedTarget} {P' : DGModule g.src} {Q' : DGModule g.tgt}
    (t : RepresentableLift g P' Q')

lemma transportH_universalClass (v : ofRep Q ⟶ ofRep Q')
    (seed : v.base.obj f.basepoint = g.basepoint) (e : s.unit ≫ v = t.unit) :
    transportH v seed s.universalClass = t.universalClass := by
  unfold universalClass
  rw [transportH_comp]
  exact transportH_congr e _

lemma classEquiv_natural (m : PointedTarget.Map f g)
    (u : HomOver P P' m.src) (v : HomOver Q Q' m.tgt)
    (sq : s.stackMap ≫ mkHomOver _ _ m.tgt v = mkHomOver _ _ m.src u ≫ t.stackMap)
    (seed : s.unit ≫ mkHomOver _ _ m.tgt v = t.unit)
    {x : f.src.Obj} {z : g.src.Obj} (e : m.src.obj x = z)
    (w : f.PointedHom x) :
    transportH (mkHomOver P P' m.src u) e (s.classEquiv x w) =
      t.classEquiv z (m.send e w) := by
  apply (transportH_bijective (FiberQuasi.ofCartesian t.cartesian)
    (a := z) (b := g.arrow.obj z) rfl).injective
  rw [transportH_square sq.symm e rfl (b' := f.arrow.obj x) rfl (m.dst e),
    transportH_classEquiv, transportH_classEquiv]
  exact (@transportH_act (ofRep Q) (ofRep Q') f.basepoint g.basepoint
    (f.arrow.obj x) (g.arrow.obj z) (mkHomOver Q Q' m.tgt v)
    m.preservesPoint (m.dst e) w s.universalClass).trans
      (congrArg (@act _ g.basepoint (g.arrow.obj z) Q' (m.send e w))
        (s.transportH_universalClass t (mkHomOver Q Q' m.tgt v) m.preservesPoint seed))

end RepresentableLift

end

end OAI.CategoryTheory.DG.RepLift

namespace OAI.CategoryTheory.DG.RepLift

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open TotalRepOver GrassmannH

@[ext] structure BundledFiberH (X : TotalRep) where
  at' : X.base.Obj
  val : FiberH X at'

namespace BundledFiberH

variable {X Y Z : TotalRep}

def map (f : X ⟶ Y) (r : BundledFiberH X) : BundledFiberH Y :=
  ⟨_, mapH f r.val⟩

lemma map_at' (f : X ⟶ Y) (r : BundledFiberH X) :
    (BundledFiberH.map f r).at' = f.base.obj r.at' := rfl

lemma map_id (r : BundledFiberH X) : BundledFiberH.map (𝟙 _) r = r :=
  BundledFiberH.ext rfl (heq_of_eq (arrow_id r.val))

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (r : BundledFiberH X) :
    BundledFiberH.map (f ≫ g) r = BundledFiberH.map g (BundledFiberH.map f r) :=
  BundledFiberH.ext rfl (heq_of_eq (arrow_comp (f.hom.app _) (g.hom.app _) r.val))

@[elab_without_expected_type] def pair (r : BundledFiberH X) (s : BundledFiberH Y) :
    BundledFiberH (X ⊗ Y) :=
  ⟨(r.at', s.at'), tensorClass r.val s.val⟩

def seed : BundledFiberH (𝟙_ TotalRep) := ⟨(), unitClass⟩

lemma map_tensor {X' Y' : TotalRep} (f : X ⟶ X') (g : Y ⟶ Y')
    (r : BundledFiberH X) (s : BundledFiberH Y) :
    BundledFiberH.map (f ⊗ₘ g) (BundledFiberH.pair r s) = BundledFiberH.pair (BundledFiberH.map f r)
      (BundledFiberH.map g s) :=
  BundledFiberH.ext rfl (heq_of_eq (arrow_tensorHom (f.hom.app _) (g.hom.app _) r.val s.val))

lemma ext_fiberQuasi {f : X ⟶ Y} (b : FiberQuasi f)
    {r s : BundledFiberH X} (w : r.at' = s.at') (e : BundledFiberH.map f r =
        BundledFiberH.map f s) : r = s := by
  obtain ⟨_, r⟩ := r; obtain ⟨_, s⟩ := s; cases w
  exact congrArg _ (((arrow_bij _).mpr (b _)).injective
    (eq_of_heq (BundledFiberH.mk.inj e).2))

lemma lift {f : X ⟶ Y} (b : FiberQuasi f)
    (a : X.base.Obj) (t : BundledFiberH Y) (w : f.base.obj a = t.at') :
    ∃ r : BundledFiberH X, r.at' = a ∧ BundledFiberH.map f r = t := by
  obtain ⟨_, t⟩ := t; cases w
  obtain ⟨r, h⟩ := ((arrow_bij _).mpr (b a)).surjective t
  exact ⟨⟨_, r⟩, rfl, congrArg _ h⟩

end BundledFiberH

variable {J : Type*} [Category* J] [HasProjections J]
  {A B : SplitDiagram J DG.DGCat}

structure Marking (B : SplitDiagram J DG.DGCat) where
  accepts {x : J} (d : (B.obj x).Obj) : Prop
  map {x y : J} {f : x ⟶ y} (hf : Active f) {d} :
    accepts d → accepts ((B.map hf).obj d)
  fst {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) {d} :
    accepts d → accepts ((B.split c).obj d).1
  snd {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) {d} :
    accepts d → accepts ((B.split c).obj d).2

abbrev SplitLift (A : SplitDiagram J DG.DGCat) := RepDiagram (𝟭 DG.DGCat) A

structure MarkedSection (s : Marking B) (P : SplitLift A) (f : B ⟶ A) where
  get {x : J} (d : (B.obj x).Obj) (l : s.accepts d) : BundledFiberH (P.total.obj x)
  at' {x : J} d l : (get d l).at' = (f.app x).obj d
  unit {x : J} (b : IsEmpty (Slot x)) d l :
    BundledFiberH.map (P.total.unit b).hom (get d l) = BundledFiberH.seed
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) d l :
    BundledFiberH.map (P.total.split c) (get d l) =
      BundledFiberH.pair (get _ (s.fst c l)) (get _ (s.snd c l))

namespace MarkedSection

variable {s : Marking B} {P : SplitLift A} {f : B ⟶ A} (m : MarkedSection s P f)

def NaturalAt {x y : J} {g : x ⟶ y} (hg : Active g) : Prop :=
  ∀ d l, BundledFiberH.map (P.total.map hg) (m.get d l) = m.get _ (s.map hg l)

def Natural : Prop := ∀ {x y : J} {g : x ⟶ y} (hg : Active g), m.NaturalAt hg

end MarkedSection

end

end OAI.CategoryTheory.DG.RepLift

/-! Push along any `SplitLift` arrow over a change of label `SplitDiagram`. -/

namespace OAI.CategoryTheory.DG.RepLift

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open TotalRepOver

namespace MarkedSection

variable {J : Type*} [Category* J] [HasProjections J]
  {A B C : SplitDiagram J DG.DGCat}
  {s : Marking B} {P : SplitLift A} {Q : SplitLift C}
  {f : B ⟶ A} {g : A ⟶ C} {k : B ⟶ C}

def Carries (u : P.Hom Q g) (m : MarkedSection s P f) (n : MarkedSection s Q k) : Prop :=
  ∀ {x} d l, BundledFiberH.map (u.total.app x) (m.get d l) = n.get d l

def forward (u : P.Hom Q g) (m : MarkedSection s P f) (e : f ≫ g = k) :
    MarkedSection s Q k where
  get d l := BundledFiberH.map (u.total.app _) (m.get d l)
  at' d l := by rw [BundledFiberH.map_at',m.at',← e]; rfl
  unit b d l := by rw [← BundledFiberH.map_comp,u.total.unit,m.unit]
  split c d l := by
    rw [← BundledFiberH.map_comp, u.total.split, BundledFiberH.map_comp, m.split,
        BundledFiberH.map_tensor]

lemma carries_forward (u : P.Hom Q g) (m : MarkedSection s P f) (e : f ≫ g = k) :
    Carries u m (m.forward u e) :=
  fun _ _ => rfl

lemma exists_backward (u : P.Hom Q g)
    (b : ∀ x, FiberQuasi (u.total.app x))
    (n : MarkedSection s Q k) (e : f ≫ g = k) :
    ∃ m : MarkedSection s P f, Carries u m n := by
  subst k
  choose r hr hw using fun (x : J) d l =>
    BundledFiberH.lift (b x) ((f.app x).obj d) (n.get d l) (n.at' _ _).symm
  refine ⟨⟨fun d l => r _ d l, fun d l => hr _ d l, ?_, ?_⟩, fun d l => hw _ d l⟩
  · intro x bx d l
    rw [← u.total.unit, BundledFiberH.map_comp, hw, n.unit]
  · intro x a z p q c d l
    refine BundledFiberH.ext_fiberQuasi ((b a).tensor (b z)) ?_ ?_
    · change (A.split c).obj (r x d l).at' =
        ((r a _ (s.fst c l)).at', (r z _ (s.snd c l)).at')
      rw [hr, hr, hr]
      exact DGCat.obj_congr (f.split c) d
    · rw [BundledFiberH.map_tensor, ← BundledFiberH.map_comp, ← u.total.split,
          BundledFiberH.map_comp, hw, hw, hw, n.split]

variable {u : P.Hom Q g} {m : MarkedSection s P f} {n : MarkedSection s Q k}

lemma Carries.natural (h : Carries u m n) (r : m.Natural) : n.Natural := by
  intro x y p hp d l
  rw [← h d l, ← BundledFiberH.map_comp, ← u.total.natural, BundledFiberH.map_comp, r hp d l]
  exact h ..

lemma Carries.natural_iff (h : Carries u m n) (b : ∀ x, FiberQuasi (u.total.app x)) :
    m.Natural ↔ n.Natural := by
  refine ⟨h.natural, fun r => ?_⟩
  intro x y p hp d l
  refine BundledFiberH.ext_fiberQuasi (b y) ?_ ?_
  · rw [BundledFiberH.map_at', m.at', m.at']
    exact DGCat.obj_congr (f.natural hp).symm d
  · rw [← BundledFiberH.map_comp, u.total.natural, BundledFiberH.map_comp, h d l, h _ (s.map hp l)]
    exact r hp d l

section
variable (m)
include m

lemma value_exists {x : J} (d : (B.obj x).Obj) (l : s.accepts d) :
    ∃ v : FiberH (P.total.obj x) ((f.app x).obj d),
      BundledFiberH.mk _ v = m.get d l := by
  rw [← m.at' d l]
  exact ⟨(m.get d l).val, rfl⟩

def value {x : J} (d : (B.obj x).Obj) (l : s.accepts d) :
    FiberH (P.total.obj x) ((f.app x).obj d) :=
  (m.value_exists d l).choose

lemma mk_value {x : J} (d : (B.obj x).Obj) (l : s.accepts d) :
    BundledFiberH.mk _ (m.value d l) = m.get d l :=
  (m.value_exists d l).choose_spec

lemma value_unit {x : J} (b : IsEmpty (Slot x)) (d : (B.obj x).Obj)
    (l : s.accepts d) :
    HEq (mapH (P.total.unit b).hom (m.value d l)) unitClass := by
  have w := m.unit b d l
  rw [← mk_value] at w
  exact (BundledFiberH.mk.inj w).2

lemma value_split {x a z : J} {p : x ⟶ a} {q : x ⟶ z}
    (c : Cuts p q) (d : (B.obj x).Obj) (l : s.accepts d) :
    HEq (mapH (P.total.split c) (m.value d l))
      (tensorClass (m.value _ (s.fst c l)) (m.value _ (s.snd c l))) := by
  have w := m.split c d l
  simp only [← mk_value] at w
  exact (BundledFiberH.mk.inj w).2

lemma value_map {x y : J} {p : x ⟶ y} {hp : Active p} (r : m.NaturalAt hp)
    (d : (B.obj x).Obj) (l : s.accepts d) :
    HEq (mapH (P.total.map hp) (m.value d l))
      (m.value _ (s.map hp l)) := by
  have w := r d l
  simp only [← mk_value] at w
  exact (BundledFiberH.mk.inj w).2

end

lemma Carries.value (h : Carries u m n)
    {x : J} (d : (B.obj x).Obj) (l : s.accepts d) :
    HEq (mapH (u.total.app x) (m.value d l)) (n.value d l) := by
  have w := h d l
  simp only [← mk_value] at w
  exact (BundledFiberH.mk.inj w).2

end MarkedSection

end

end OAI.CategoryTheory.DG.RepLift
