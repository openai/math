import OAI.CategoryTheory.DG.CartesianDerivedMaps

/-!
Zigzags of pointwise weak equivalences compare algebra representations with diagonal kernels and
vary coherently in families.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

namespace AlgebraRep

/-- Match two zigzags by squares. -/
inductive ZigzagSquare (c : Map a K L) :
    {K' : AlgebraRep A} → {L' : AlgebraRep B} →
    Map a K' L' → WeakZigzag K K' → WeakZigzag L L' → Prop
| nil : ZigzagSquare c c .refl .refl
| leftF {K₁ K₂ : AlgebraRep A} {L₁ : AlgebraRep B} (r : Map a K₂ L₁)
    {f : K₁ ⟶ K₂} (w : WeakEq f) {p q} :
    ZigzagSquare c (f.comp r) p q → ZigzagSquare c r (p.fwd w) q
| leftB {K₁ K₂ : AlgebraRep A} {L₁ : AlgebraRep B} (r : Map a K₁ L₁)
    {f : K₂ ⟶ K₁} (w : WeakEq f) {p q} :
    ZigzagSquare c r p q → ZigzagSquare c (f.comp r) (p.bwd w) q
| rightF {K₁ : AlgebraRep A} {L₁ L₂ : AlgebraRep B} (r : Map a K₁ L₁)
    {f : L₁ ⟶ L₂} (w : WeakEq f) {p q} :
    ZigzagSquare c r p q → ZigzagSquare c (r.comp f) p (q.fwd w)

| rightB {K₁ : AlgebraRep A} {L₁ L₂ : AlgebraRep B} (r : Map a K₁ L₂)
    {f : L₂ ⟶ L₁} (w : WeakEq f) {p q} :
    ZigzagSquare c (r.comp f) p q → ZigzagSquare c r p (q.bwd w)

namespace ZigzagSquare
variable {K₁ K₂ : AlgebraRep A} {L₁ L₂ : AlgebraRep B}
  {r : Map a K₁ L₁} {p : WeakZigzag K K₁} {q : WeakZigzag L L₁}

theorem append (t : ZigzagSquare c r p q) {p' q'} {r' : Map a K₂ L₂}
    (s : ZigzagSquare r r' p' q') :
    ZigzagSquare c r' (p.append p') (q.append q') := by
  induction s with
  | nil => exact t
  | leftF _ h _ ih => exact leftF _ h ih
  | leftB _ h _ ih => exact leftB _ h ih
  | rightF _ h _ ih => exact rightF _ h ih
  | rightB _ h _ ih => exact rightB _ h ih

theorem symm (t : ZigzagSquare c r p q) : ZigzagSquare r c p.symm q.symm := by
  induction t with
  | nil => exact nil
  | leftF r h _ ih =>
    simpa only [WeakZigzag.refl_append] using! (leftB r h nil).append ih
  | leftB r h _ ih =>
    simpa only [WeakZigzag.refl_append] using! (leftF r h nil).append ih
  | rightF r h _ ih =>
    simpa only [WeakZigzag.refl_append] using! (rightB r h nil).append ih
  | rightB r h _ ih =>
    simpa only [WeakZigzag.refl_append] using! (rightF r h nil).append ih

theorem fwd (t : ZigzagSquare c r p q) {f : K₁ ⟶ K₂} (wf : WeakEq f)
    {g : L₁ ⟶ L₂} (wg : WeakEq g)
    (r' : Map a K₂ L₂) (e : (f.comp r').Agree (r.comp g)) :
    ZigzagSquare c r' (p.fwd wf) (q.fwd wg) := by
  apply leftF
  have eq : (f.comp r' : Map a _ _) = (r.comp g : Map a _ _) := e.eq
  rw [eq]
  exact rightF _ wg t

theorem bwd (t : ZigzagSquare c r p q) {f : K₂ ⟶ K₁} (wf : WeakEq f)
    {g : L₂ ⟶ L₁} (wg : WeakEq g)
    (r' : Map a K₂ L₂) (e : (f.comp r).Agree (r'.comp g)) :
    ZigzagSquare c r' (p.bwd wf) (q.bwd wg) := by
  apply rightB
  have eq : (f.comp r : Map a _ _) = (r'.comp g : Map a _ _) := e.eq
  rw [← eq]
  exact leftB _ wf t

theorem along {C : Type*} [Category* C] [Relative C] {H : C ⥤ AlgebraRep A}
    {J : C ⥤ AlgebraRep B} (l : Homotopical H) (r : Homotopical J)
    (s : ∀ x, Map a (H.obj x) (J.obj x))
    (e : ∀ {x y} (f : x ⟶ y), ((H.map f).comp (s y)).Agree ((s x).comp (J.map f)))
    {x y : C} (p : WeakZigzag x y) :
    ZigzagSquare (s x) (s y) (p.map l) (p.map r) := by
  induction p with
  | refl => exact nil
  | fwd _ h ih => exact ih.fwd (l h) (r h) _ (e _)
  | bwd _ h ih => exact ih.bwd (l h) (r h) _ (e _)

theorem pullback (p : WeakZigzag L L₁) (a : AlgebraDiagram.Map j A B) :
    ZigzagSquare (L.resMap a) (L₁.resMap a) (p.map (pull_homotopical a)) p := by
  induction p with
  | refl => exact nil
  | fwd _ h ih => exact ih.fwd (pull_homotopical a h) h _ fun _ => rfl
  | bwd _ h ih => exact ih.bwd (pull_homotopical a h) h _ fun _ => rfl

theorem square (t : ZigzagSquare c r p q) :
    p.iso.hom ≫ ho r.verticalMap =
      ho c.verticalMap ≫ (q.map (pull_homotopical a)).iso.hom := by
  induction t with
  | nil =>
    exact (id_comp _).trans (comp_id _).symm
  | @leftF _ _ _ r f _ p _ _ ih =>
    change (p.iso.hom ≫ ho f) ≫ ho r.verticalMap = _
    rw [Category.assoc, ←ho_comp]
    exact ih
  | @leftB _ _ _ r f w p _ _ ih =>
    change (p.iso.hom ≫ w.isoHo.inv) ≫ ho (f ≫ r.verticalMap) = _
    rw [ho_comp, Category.assoc, ← WeakEq.isoHo_hom w, Iso.inv_hom_id_assoc]
    exact ih
  | @rightF _ _ _ r f _ _ q _ ih =>
    change _ ≫ ho (r.verticalMap ≫ (pull a).map f) =
      _ ≫ (q.map _).iso.hom ≫ ho ((pull a).map f)
    rw [ho_comp, ←Category.assoc, ih, Category.assoc]
  | @rightB _ _ _ r f w p q _ ih =>
    change _ ≫ ho (r.verticalMap ≫ (pull a).map f) = _ at ih
    rw [ho_comp, ← WeakEq.isoHo_hom (pull_homotopical a w), ←Category.assoc] at ih
    change _ = ho c.verticalMap ≫ (q.map (pull_homotopical a)).iso.hom ≫
      (pull_homotopical a w).isoHo.inv
    rw [←Category.assoc, ←ih, Category.assoc, Iso.hom_inv_id, comp_id]

end ZigzagSquare

theorem ev_homotopical (A : AlgebraDiagram V DG.DGCat) (x : VertexString V) :
    Homotopical (ev A x) :=
  fun _ _ _ h => h x

theorem at_pull {L₂ : AlgebraRep B} (a : AlgebraDiagram.Map j A B)
    (f : DerivedHom L L₂) (x : VertexString V) :
    (ev_homotopical A x).map ((pull_homotopical a).map f) =
      (DGModule.homotopical_pull (a.app x)).map ((ev_homotopical B (x.relabel j)).map f) := by
  refine ((pull_homotopical a).hoAction.trans (ev_homotopical A x).hoAction).same
    ((ev_homotopical B (x.relabel j)).hoAction.trans (DGModule.homotopical_pull (a.app x)).hoAction) ?_ f
  intro _ _ g
  simp only [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho]
  rfl

def evaluationIso {K₂ : AlgebraRep A} (p : WeakZigzag K K₂) (x : VertexString V) :
    Ho.of (K.obj x) ≅ Ho.of (K₂.obj x) :=
  (ev_homotopical A x).lift.mapIso p.iso

theorem ZigzagSquare.read {K₁ L₁ r} {p : WeakZigzag K K₁} {q : WeakZigzag L L₁}
    (t : ZigzagSquare c r p q) (x : VertexString V) :
    (evaluationIso p x).hom ≫ ho (r.app x) =
      ho (c.app x) ≫ (DGModule.homotopical_pull (a.app x)).map
        (evaluationIso q (x.relabel j)).hom := by
  have h := congrArg (ev_homotopical A x).hoAction.map t.square
  rw [WeakZigzag.iso_map, HoAction.comp, HoAction.comp] at h
  simp only [Homotopical.hoAction_apply, Homotopical.map_ho] at h
  change _ = _ ≫ (DGModule.homotopical_pull (a.app x)).map
    ((ev_homotopical B (x.relabel j)).map q.iso.hom)
  rw [← at_pull]
  exact h

end AlgebraRep

end

end OAI.CategoryTheory.DG

/-! ## Comparison with a diagonal -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W U : Type}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}

namespace AlgebraRep.Map

open TotalRepOver

theorem Cartesian.cancel {c' : Map a K L}
    (h : d.Cartesian)
    (e : (c.comp d).Agree (c'.comp d)) :
    c = c' :=
  Agree.eq fun x => (h _).ext rfl (e x)

theorem Quasi.comp (hc : c.Quasi) (hd : d.Quasi) : (c.comp d).Quasi :=
  (quasi_iff (c.comp d)).mpr fun x =>
    FiberQuasi.comp (f := c.total.app x) (g := d.total.app (x.relabel j))
      ((quasi_iff c).mp hc x) ((quasi_iff d).mp hd _)

theorem Quasi.cancel (hd : d.Quasi) (h : (c.comp d).Quasi) : c.Quasi :=
  (quasi_iff _).mpr fun x =>
    ((quasi_iff d).mp hd _).cancel ((quasi_iff _).mp h x)

variable {f : AlgebraDiagram.Map (k ∘ j) A D}

/-- Factor through restriction. -/
def lift (g : Map f K T) (w : f = a.comp b) :
    Map a K (T.res b) :=
  AlgebraRep.factor a b (w ▸ g)

theorem lift_agree (g : Map f K T) (w : f = a.comp b) :
    ((g.lift w).comp (T.resMap b)).Agree g := by
  subst f
  exact fun _ => rfl

theorem Quasi.lift {g : Map f K T} (h : g.Quasi) (w : f = a.comp b) :
    (g.lift w).Quasi := by
  subst f
  exact h

variable {P : AlgebraDiagram V DG.DGCat} {Q : AlgebraDiagram W DG.DGCat}
  {g : AlgebraDiagram.Hom P A} {h : AlgebraDiagram.Hom Q B}
  {s : AlgebraDiagram.Map j P Q}

/-- Pull a map around a strict square. -/
def restrictSquare (c : Map a K L) (w : g.comp a = s.comp h) :
    Map s (K.res g) (L.res h) :=
  ((K.resMap g).comp c).lift (j := j) (k := id) (a := s) (b := h) w

theorem restrictSquare_agree (c : Map a K L) (w : g.comp a = s.comp h) :
    ((c.restrictSquare w).comp (L.resMap h)).Agree ((K.resMap g).comp c) :=
  lift_agree (j := j) (k := id) (a := s) (b := h) ((K.resMap g).comp c) w

theorem Quasi.restrictSquare (hc : c.Quasi) (w : g.comp a = s.comp h) :
    (c.restrictSquare w).Quasi :=
  ((K.resCartesian g).quasi.comp hc).lift (j := j) (k := id) (a := s) (b := h) w

end AlgebraRep.Map

lemma AlgebraRep.ZigzagSquare.pull {K' : AlgebraRep A} {L' : AlgebraRep B}
    {c' : Map a K' L'}
    (hc : c.Quasi) (hc' : c'.Quasi) (q : WeakZigzag L L') :
    ZigzagSquare c c'
      (((WeakZigzag.forward (f := c.verticalMap) hc).append
        (q.map (AlgebraRep.pull_homotopical a))).bwd (f := c'.verticalMap) hc') q := by
  have e : ZigzagSquare c (L.resMap a) (.forward (f := c.verticalMap) hc) .refl :=
    .leftF (L.resMap a) (f := c.verticalMap) hc .nil
  have t := e.append (AlgebraRep.ZigzagSquare.pullback q a)
  rw [WeakZigzag.refl_append] at t
  exact .leftB (L'.resMap a) (f := c'.verticalMap) hc' t

structure DiagonalComparison (K : AlgebraRep A) (P : AlgebraDiagram V DG.DGCat) where
  pair : AlgebraDiagram.Hom A (P.tensor P.op)
  path : WeakZigzag K (P.diagonal.res pair)

namespace DiagonalComparison
variable {P : AlgebraDiagram V DG.DGCat} {Q : AlgebraDiagram W DG.DGCat}
  {R : AlgebraDiagram U DG.DGCat}
  {G : DiagonalComparison K P} {H : DiagonalComparison L Q} {I : DiagonalComparison T R}
  {p : AlgebraDiagram.Map j P Q} {q : AlgebraDiagram.Map k Q R}

abbrev restrictedDiagonal (G : DiagonalComparison K P) : AlgebraRep A := P.diagonal.res G.pair

abbrev restrictionMap (G : DiagonalComparison K P) :
    AlgebraRep.Map G.pair G.restrictedDiagonal P.diagonal :=
  P.diagonal.resMap G.pair

def Compatible (G : DiagonalComparison K P) (H : DiagonalComparison L Q)
    (c : AlgebraRep.Map a K L) (p : AlgebraDiagram.Map j P Q) : Prop :=
  ∃ z : AlgebraRep.Map a G.restrictedDiagonal H.restrictedDiagonal,
    (z.comp H.restrictionMap).Agree (G.restrictionMap.comp p.diagonal) ∧
      AlgebraRep.ZigzagSquare c z G.path H.path

theorem Compatible.mk (w : G.pair.comp (p.tensor p.op) = a.comp H.pair)
    (h : AlgebraRep.ZigzagSquare c (p.diagonal.restrictSquare w) G.path H.path) :
    Compatible G H c p :=
  ⟨_, p.diagonal.restrictSquare_agree _, h⟩

/-! ## Restriction -/

variable (H : DiagonalComparison L Q) (hc : c.Quasi) (hp : p.diagonal.Quasi)
  {pair : AlgebraDiagram.Hom A (P.tensor P.op)}
  (w : pair.comp (p.tensor p.op) = a.comp H.pair)

/-- Given a comparison upstairs, pull back to a comparison downstairs. -/
def pull : DiagonalComparison K P where
  pair := pair
  path :=
    let z := p.diagonal.restrictSquare w
    ((WeakZigzag.forward (f := c.verticalMap) hc).append
        (H.path.map (AlgebraRep.pull_homotopical a))).bwd (f := z.verticalMap) (hp.restrictSquare w)

theorem compatible_pull : Compatible (H.pull hc hp w) H c p := by
  refine Compatible.mk w ?_
  exact AlgebraRep.ZigzagSquare.pull hc (hp.restrictSquare w) H.path

end DiagonalComparison

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Function

universe v v' u u'

section

section

variable {V W U : Type}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K K' K'' : AlgebraRep A} {L L' : AlgebraRep B} {T : AlgebraRep D}

  {j' : V → W} {k' : W → U}
  {a' : AlgebraDiagram.Map j' A B} {b' : AlgebraDiagram.Map k' B D}

namespace AlgebraDiagram.Map

inductive Same (a : Map j A B) : {j' : _} → Map j' A B → Prop
  | refl : Same a a

theorem Same.trans (h : a.Same a') {j''} {a'' : Map j'' A B} (h' : a'.Same a'') :
    a.Same a'' := by cases h; exact h'

theorem Same.comp (h : a.Same a') (e : b.Same b') :
    (a.comp b).Same (a'.comp b') := by cases h; cases e; exact .refl

theorem Same.key (h : a.Same a') : j = j' := by cases h; rfl

theorem Same.eq {a' : Map j A B} (h : a.Same a') : a = a' := by cases h; rfl

theorem Same.of_eq {a' : Map j A B} (h : a = a') : a.Same a' := by subst h; exact .refl

end AlgebraDiagram.Map

namespace AlgebraRep.Map

inductive Same (c : Map a K L) : {j' : _} → {a' : AlgebraDiagram.Map j' A B} → Map a' K L → Prop
  | refl : Same c c

variable {c : Map a K L} {c' : Map a' K L}
  {d : Map b L T} {d' : Map b' L T}

theorem Same.symm (h : c.Same c') : c'.Same c := by cases h; exact .refl

theorem Same.trans (h : c.Same c') {j''} {a'' : AlgebraDiagram.Map j'' A B} {c'' : Map a'' K L}
    (h' : c'.Same c'') : c.Same c'' := by cases h; exact h'

theorem Same.comp (h : c.Same c') (e : d.Same d') :
    (c.comp d).Same (c'.comp d') := by cases h; cases e; exact .refl

theorem Same.base (h : c.Same c') : a.Same a' := by cases h; exact .refl

theorem Same.eq {c' : Map a K L} (h : c.Same c') : c = c' := by cases h; rfl

theorem Same.of_eq {c' : Map a K L} (h : c = c') : c.Same c' := by subst h; exact .refl

variable {a'' : AlgebraDiagram.Map j A B} {c'' : Map a'' K L}

theorem Same.agree (h : c.Same c'') : c.Agree c'' := by cases h; exact .refl _

theorem Agree.same (h : c.Agree c'') : c.Same c'' := by
  obtain rfl := h.base
  exact .of_eq h.eq

end AlgebraRep.Map

end

/-- Graph indexing horizontal moves. -/
structure ColorQuiver where
  Index : Type u
  Edge : Index → Index → Type v
  Colors : Index → Type
  mapColors : ∀ {i j}, Edge i j → Colors i → Colors j

structure ColorQuiver.Map (D : ColorQuiver) (E : ColorQuiver) where
  index : D.Index → E.Index
  edge : ∀ {i j}, D.Edge i j → E.Edge (index i) (index j)
  colors : ∀ i, D.Colors i → E.Colors (index i)

structure AlgebraFamily (D : ColorQuiver) where
  obj : ∀ i, AlgebraDiagram (D.Colors i) DG.DGCat
  map : ∀ {i j} (f : D.Edge i j), AlgebraDiagram.Map (D.mapColors f) (obj i) (obj j)

structure AlgebraRepFamily {D : ColorQuiver} (A : AlgebraFamily D) where
  obj : ∀ i, AlgebraRep (A.obj i)
  map : ∀ {i j} (f : D.Edge i j), AlgebraRep.Map (A.map f) (obj i) (obj j)

variable {D : ColorQuiver} {E : ColorQuiver} {F : ColorQuiver}
  {r : D.Map E} {s : E.Map F}
  {A : AlgebraFamily D} {B : AlgebraFamily E} {C : AlgebraFamily F}
  {K K' K'' : AlgebraRepFamily A} {L L' : AlgebraRepFamily B} {T : AlgebraRepFamily C}

structure RepZigzag (K L : AlgebraRepFamily A) where
  path : ∀ i, WeakZigzag (K.obj i) (L.obj i)
  natural : ∀ {i j} (f : D.Edge i j), AlgebraRep.ZigzagSquare (K.map f) (L.map f) (path i) (path j)

def ColorQuiver.refl (D : ColorQuiver) : D.Map D where
  index := id
  edge f := f
  colors _ := id

def ColorQuiver.Map.comp (r : D.Map E) (s : E.Map F) : D.Map F where
  index := s.index ∘ r.index
  edge f := s.edge (r.edge f)
  colors i := s.colors _ ∘ r.colors i

namespace AlgebraFamily

@[ext]
structure Map (r : D.Map E) (A : AlgebraFamily D) (B : AlgebraFamily E) where
  app : ∀ i, AlgebraDiagram.Map (r.colors i) (A.obj i) (B.obj (r.index i))
  natural : ∀ {i j} (f : D.Edge i j),
    ((A.map f).comp (app j)).Same ((app i).comp (B.map (r.edge f)))

abbrev Hom (A A' : AlgebraFamily D) := Map D.refl A A'

def refl (A : AlgebraFamily D) : Hom A A where
  app i := (A.obj i).refl
  natural _ := .refl

def Map.comp (a : Map r A B) (b : Map s B C) : Map (r.comp s) A C where
  app i := (a.app i).comp (b.app _)
  natural {i j} f := ((a.natural f).comp (.refl (a := b.app (r.index j)))).trans
    ((AlgebraDiagram.Map.Same.refl (a := a.app i)).comp (b.natural _))

end AlgebraFamily

variable {a : A.Map r B} {b : B.Map s C}

namespace AlgebraRepFamily

@[ext]
structure Map (a : A.Map r B) (K : AlgebraRepFamily A) (L : AlgebraRepFamily B) where
  app : ∀ i, AlgebraRep.Map (a.app i) (K.obj i) (L.obj (r.index i))
  natural : ∀ {i j} (f : D.Edge i j),
    ((K.map f).comp (app j)).Same ((app i).comp (L.map (r.edge f)))

abbrev Hom (K L : AlgebraRepFamily A) := Map A.refl K L

def Map.comp (c : Map a K L) (d : Map b L T) : Map (a.comp b) K T where
  app i := (c.app i).comp (d.app _)
  natural {i j} f := ((c.natural f).comp (.refl (c := d.app (r.index j)))).trans
    ((AlgebraRep.Map.Same.refl (c := c.app i)).comp (d.natural _))

def Map.Quasi (c : Map a K L) : Prop := ∀ i, (c.app i).Quasi

end AlgebraRepFamily

namespace RepZigzag

def refl (K : AlgebraRepFamily A) : RepZigzag K K where
  path _ := .refl
  natural _ := .nil

def go {c : K.Hom K'} (h : c.Quasi) : RepZigzag K K' where
  path i := .forward (f := c.app i) (h i)
  natural f := .fwd .nil _ _ _ (c.natural f).agree.symm

def symm (p : RepZigzag K K') : RepZigzag K' K where
  path i := (p.path i).symm
  natural f := (p.natural f).symm

def trans (p : RepZigzag K K') (q : RepZigzag K' K'') : RepZigzag K K'' where
  path i := (p.path i).append (q.path i)
  natural f := (p.natural f).append (q.natural f)

end RepZigzag

end

section

namespace AlgebraRep

variable {V W V₁ W₁ : Type}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {A₁ : AlgebraDiagram V₁ DG.DGCat} {B₁ : AlgebraDiagram W₁ DG.DGCat}
  {j : V → W} {j₁ : V₁ → W₁}
  {a : AlgebraDiagram.Map j A B} {a₁ : AlgebraDiagram.Map j₁ A₁ B₁}
  {K K' : AlgebraRep A} {L L' : AlgebraRep B}

/-- Mapping a tangle. -/
theorem ZigzagSquare.map
    {F : AlgebraRep A ⥤ AlgebraRep A₁} {G : AlgebraRep B ⥤ AlgebraRep B₁}
    (φ : Homotopical F) (ψ : Homotopical G)
    (t : ∀ {K L}, Map a K L → Map a₁ (F.obj K) (G.obj L))
    (pre : ∀ {K K' : AlgebraRep A} {L} (f : K ⟶ K') (c : Map a K' L),
      t (f.comp c) = (F.map f).comp (t c))
    (post : ∀ {K L L'} (c : Map a K L) (f : L ⟶ L'),
      t (c.comp f) = (t c).comp (G.map f))
    {p : WeakZigzag K K'} {q : WeakZigzag L L'}
    {c : Map a K L} {c' : Map a K' L'}
    (h : ZigzagSquare c c' p q) : ZigzagSquare (t c) (t c') (p.map φ) (q.map ψ) := by
  induction h with
  | nil => exact .nil

  | leftF r w _ ih =>
    rw [pre] at ih
    exact .leftF _ (φ w) ih
  | leftB r w _ ih =>
    rw [pre]
    exact .leftB _ (φ w) ih
  | rightF r w _ ih =>
    rw [post]
    exact .rightF _ (ψ w) ih
  | rightB r w _ ih =>
    rw [post] at ih
    exact .rightB _ (ψ w) ih

end AlgebraRep

namespace AlgebraRep.Map

variable {V W U : Type}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K K' K'' : AlgebraRep A} {L L' : AlgebraRep B} {T : AlgebraRep D}

theorem Same.pre {k' : W → U} {b' : AlgebraDiagram.Map k' B D}
    {d : Map b L T} {d' : Map b' L T}
    (h : d.Same d') (c : Map a K L) :
    (c.comp d).Same (c.comp d') := Same.comp .refl h

theorem Same.post {j' : V → W} {a' : AlgebraDiagram.Map j' A B}
    {c : Map a K L} {c' : Map a' K L}
    (h : c.Same c') (d : Map b L T) :
    (c.comp d).Same (c'.comp d) := Same.comp h .refl

theorem Cartesian.cancel_same {j' : V → W} {a' : AlgebraDiagram.Map j' A B}
    {c : Map a K L} {c' : Map a' K L}
    {d : Map b L T} (h : d.Cartesian) (e : a.Same a')
    (w : (c.comp d).Same (c'.comp d)) :
    c.Same c' := by
  cases e
  exact .of_eq (h.cancel w.agree)

variable {ℓ : V → U} {f : AlgebraDiagram.Map ℓ A D}

def liftSame (c : Map f K T) (h : (a.comp b).Same f) :
    Map a K (T.res b) := by cases h; exact AlgebraRep.factor a b c

theorem liftSame_square (c : Map f K T) (h : (a.comp b).Same f) :
    ((c.liftSame h).comp (T.resMap b)).Same c := by
  cases h
  exact .refl

end AlgebraRep.Map

namespace AlgebraRep

variable {V W V₁ W₁ : Type}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat}
  {A₁ : AlgebraDiagram V₁ DG.DGCat} {B₁ : AlgebraDiagram W₁ DG.DGCat}
  {j : V → W} {j₁ : V₁ → W₁}
  {a : AlgebraDiagram.Map j A B} {a₁ : AlgebraDiagram.Map j₁ A₁ B₁}
  {K K' : AlgebraRep A} {L L' : AlgebraRep B}

variable {m : V₁ → V} {n : W₁ → W}
  {s : AlgebraDiagram.Map m A₁ A} {t : AlgebraDiagram.Map n B₁ B}

def Map.pullbackMap (c : Map a K L) (w : (a₁.comp t).Same (s.comp a)) :
    Map a₁ (K.res s) (L.res t) :=
  ((K.resMap s).comp c).liftSame w

theorem Map.pullbackMap_square (c : Map a K L) (w : (a₁.comp t).Same (s.comp a)) :
    ((c.pullbackMap w).comp (L.resMap t)).Same ((K.resMap s).comp c) :=
  Map.liftSame_square _ w

theorem ZigzagSquare.pullbackMap (w : (a₁.comp t).Same (s.comp a))
    {p : WeakZigzag K K'} {q : WeakZigzag L L'}
    {c : Map a K L} {c' : Map a K' L'}
    (h : ZigzagSquare c c' p q) :
    ZigzagSquare (c.pullbackMap w) (c'.pullbackMap w) (p.map (pull_homotopical s))
      (q.map (pull_homotopical t)) := by
  refine h.map (pull_homotopical s) (pull_homotopical t) (fun c => c.pullbackMap w) ?_ ?_
  · intro K K' L f c
    refine (L.resCartesian t).cancel ?_
    exact (((f.comp c).pullbackMap_square w).trans
      ((c.pullbackMap_square w).pre ((AlgebraRep.pull s).map f)).symm).agree
  · intro K L L' c f
    refine (L'.resCartesian t).cancel ?_
    exact (((c.comp f).pullbackMap_square w).trans ((c.pullbackMap_square w).post f).symm).agree

end AlgebraRep

variable {D : ColorQuiver} {E : ColorQuiver} {F : ColorQuiver}
  {r : D.Map E} {s : E.Map F}
  {A : AlgebraFamily D} {B : AlgebraFamily E} {C : AlgebraFamily F}
  {K K' K'' : AlgebraRepFamily A} {L L' : AlgebraRepFamily B} {T : AlgebraRepFamily C}

namespace AlgebraRepFamily

def res (L : AlgebraRepFamily B) (a : A.Map r B) : AlgebraRepFamily A where
  obj i := (L.obj _).res (a.app i)
  map f := (L.map (r.edge f)).pullbackMap (a.natural f)

def resMap (L : AlgebraRepFamily B) (a : A.Map r B) : Map a (L.res a) L where
  app i := (L.obj _).resMap (a.app i)
  natural f := (L.map (r.edge f)).pullbackMap_square (a.natural f)

theorem quasi_resMap (L : AlgebraRepFamily B) (a : A.Map r B) : (L.resMap a).Quasi :=
  fun _ => (AlgebraRep.resCartesian _ _).quasi

variable {a : A.Map r B} {b : B.Map s C}

def factor (a : A.Map r B) (b : B.Map s C) (c : Map (a.comp b) K T) :
    Map a K (T.res b) where
  app i := AlgebraRep.factor (a.app i) (b.app _) (c.app i)
  natural {i j} f := by
    refine ((T.obj _).resCartesian (b.app (r.index j))).cancel_same (a.natural f) ?_
    exact (c.natural f).trans
      (((T.resMap b).natural (r.edge f)).symm.pre (AlgebraRep.factor (a.app i) (b.app _) (c.app i)))

def Map.verticalMap (c : Map a K L) : Hom K (L.res a) :=
  factor A.refl a c

theorem Map.Quasi.verticalMap {c : Map a K L} (h : c.Quasi) : c.verticalMap.Quasi :=
  h

theorem Map.Quasi.comp {c : Map a K L} {d : Map b L T}
    (hc : c.Quasi) (hd : d.Quasi) : (c.comp d).Quasi :=
  fun i => (hc i).comp (hd _)

variable {e : A.Map (r.comp s) C}

def Map.lift (c : Map e K T) (w : e = a.comp b) :
    Map a K (T.res b) := factor a b (w ▸ c)

theorem Map.lift_agree (c : Map e K T) (w : e = a.comp b) (i) :
    (((c.lift w).comp (T.resMap b)).app i).Agree (c.app i) := by
  subst e
  exact fun _ => rfl

theorem Map.Quasi.lift {c : Map e K T} (h : c.Quasi) (w : e = a.comp b) :
    (c.lift w).Quasi := by
  subst e
  exact h

variable {A₀ : AlgebraFamily D} {B₀ : AlgebraFamily E}
  {g : A₀.Hom A} {h : B₀.Hom B} {a₀ : A₀.Map r B₀}

def Map.restrictSquare (c : Map a K L) (w : g.comp a = a₀.comp h) :
    Map a₀ (K.res g) (L.res h) :=
  ((K.resMap g).comp c).lift (a := a₀) (b := h) w

theorem Map.restrictSquare_agree (c : Map a K L) (w : g.comp a = a₀.comp h) (i) :
    (((c.restrictSquare w).comp (L.resMap h)).app i).Agree (((K.resMap g).comp c).app i) :=
  Map.lift_agree (a := a₀) (b := h) ((K.resMap g).comp c) w i

theorem Map.Quasi.restrictSquare {c : Map a K L} (hc : c.Quasi) (w : g.comp a = a₀.comp h) :
    (c.restrictSquare w).Quasi :=
  ((K.quasi_resMap g).comp hc).lift (a := a₀) (b := h) w

end AlgebraRepFamily

namespace RepZigzag

variable {a : A.Map r B}

def res (q : RepZigzag L L') (a : A.Map r B) : RepZigzag (L.res a) (L'.res a) where
  path i := (q.path _).map (AlgebraRep.pull_homotopical (a.app i))
  natural f := (q.natural _).pullbackMap (a.natural f)

variable {c : K.Map a L} {c' : K'.Map a L'}

def pull (q : RepZigzag L L') (hc : c.Quasi) (hc' : c'.Quasi) :
    RepZigzag K K' :=
  ((go hc.verticalMap).trans (q.res a)).trans (go hc'.verticalMap).symm

theorem zigzagSquare_pull (q : RepZigzag L L') (hc : c.Quasi) (hc' : c'.Quasi) (i) :
    AlgebraRep.ZigzagSquare (c.app i) (c'.app i) ((q.pull hc hc').path i) (q.path (r.index i)) :=
  AlgebraRep.ZigzagSquare.pull (hc i) (hc' i) (q.path _)

end RepZigzag

end

/-! ## Diagonals in families -/

namespace AlgebraDiagram.Map.Same

variable {V W U : Type}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K K' K'' : AlgebraRep A} {L L' : AlgebraRep B} {T : AlgebraRep D}

  {A₂ : AlgebraDiagram V DG.DGCat} {B₂ : AlgebraDiagram W DG.DGCat}
  {j' : V → W} {a₂ : AlgebraDiagram.Map j A₂ B₂}
  {a' : AlgebraDiagram.Map j' A B} {a₂' : AlgebraDiagram.Map j' A₂ B₂}

theorem op (h : a.Same a') : a.op.Same a'.op := by cases h; exact .refl

theorem tensor (h : a.Same a') (h₂ : a₂.Same a₂') :
    (a.tensor a₂).Same (a'.tensor a₂') := by cases h; cases h₂; exact .refl

theorem diagonal (h : a.Same a') : a.diagonal.Same a'.diagonal := by cases h; exact .refl

end AlgebraDiagram.Map.Same

variable {D : ColorQuiver} {E : ColorQuiver} {F : ColorQuiver}
  {r : D.Map E} {s : E.Map F}
  {A : AlgebraFamily D} {B : AlgebraFamily E} {C : AlgebraFamily F}
  {K K' K'' : AlgebraRepFamily A} {L L' : AlgebraRepFamily B} {T : AlgebraRepFamily C}

namespace AlgebraFamily

def op (A : AlgebraFamily D) : AlgebraFamily D where
  obj i := (A.obj i).op
  map f := (A.map f).op

def tensor (A A' : AlgebraFamily D) : AlgebraFamily D where
  obj i := (A.obj i).tensor (A'.obj i)
  map f := (A.map f).tensor (A'.map f)

def diagonal (A : AlgebraFamily D) : AlgebraRepFamily (A.tensor A.op) where
  obj i := (A.obj i).diagonal
  map f := (A.map f).diagonal

def Map.op (a : Map r A B) : Map r A.op B.op where
  app i := (a.app i).op
  natural f := (a.natural f).op

variable {A₂ : AlgebraFamily D} {B₂ : AlgebraFamily E} {C₂ : AlgebraFamily F}

def Map.tensor (a : Map r A B) (a₂ : Map r A₂ B₂) :
    Map r (A.tensor A₂) (B.tensor B₂) where
  app i := (a.app i).tensor (a₂.app i)
  natural {i j} f :=
    .trans (.of_eq ((A.map f).tensor_comp (a.app j) (A₂.map f) (a₂.app j)))
      (((a.natural f).tensor (a₂.natural f)).trans (.of_eq
        ((a.app i).tensor_comp (B.map (r.edge f)) (a₂.app i) (B₂.map (r.edge f))).symm))

def Map.diagonal (a : Map r A B) : AlgebraRepFamily.Map (a.tensor a.op) A.diagonal B.diagonal where
  app i := (a.app i).diagonal
  natural {i j} f :=
    ((A.map f).diagonal_comp (a.app j)).same.trans ((a.natural f).diagonal.trans
      ((a.app i).diagonal_comp (B.map (r.edge f))).same.symm)

theorem Map.diagonal_quasi {a : Map r A B}
    (h : ∀ i x i₁ i₂, WeakEq (Grassmann.viaHom ((a.app i).app x) i₁ i₂)) : a.diagonal.Quasi :=
  fun i => AlgebraDiagram.Map.diagonal_quasi (h i)

end AlgebraFamily

namespace RepZigzag
variable {P : AlgebraFamily D} {pair : A.Hom (P.tensor P.op)}
  (q : RepZigzag K (P.diagonal.res pair))

def diagonalComparison (i) : DiagonalComparison (K.obj i) (P.obj i) where
  pair := pair.app i
  path := q.path i

theorem compatible_diagonalComparison {i j} (f : D.Edge i j) :
    (q.diagonalComparison i).Compatible (q.diagonalComparison j) (K.map f) (P.map f) :=
  ⟨_, (P.diagonal.resMap pair).natural f |>.agree, q.natural f⟩

end RepZigzag

end

end OAI.CategoryTheory.DG
