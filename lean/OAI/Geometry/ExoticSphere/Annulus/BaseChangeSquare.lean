import OAI.CategoryTheory.DG.BarBaseChange
import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.Geometry.ExoticSphere.Annulus.BarComparison
import OAI.Geometry.ExoticSphere.Annulus.StackingActions

/-!
Compare two-sided bar maps under changes of the acting category and its boundary labels.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.ParallelCores.PlanarLines

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GraphBaseChange
  OAI.CategoryTheory.DG.DGCat
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

/-- A cut between positive chamber X and negative chamber Y, joining in Z. s acts to positive, t
acts to negative. -/
structure BaseChangeSquare where
  A : DGCat
  X : DGCat
  Y : DGCat
  Z : DGCat
  s : A ⟶ X
  t : A ⟶ Y
  i : X ⟶ Z
  j : Y ⟶ Z
  x : X.Obj
  y : Y.Obj
  bc : BeckChevalley s t i j

/-- Map of squares. -/
structure BaseChangeMap (P Q : BaseChangeSquare) where
  act : P.A ⟶ Q.A
  east : P.X ⟶ Q.X
  west : P.Y ⟶ Q.Y
  stackHom : P.Z ⟶ Q.Z
  s : P.s ≫ east = act ≫ Q.s
  t : P.t ≫ west = act ≫ Q.t
  i : P.i ≫ stackHom = east ≫ Q.i
  j : P.j ≫ stackHom = west ≫ Q.j
  x : east.obj P.x = Q.x
  y : west.obj P.y = Q.y

namespace BaseChangeSquare
variable (P : BaseChangeSquare)

abbrev start := P.i.obj P.x

abbrev stop := P.j.obj P.y

variable {M : Type}
variable (a : M → P.A.Obj)

abbrev leftInclusion := inducedInclusion a ≫ P.s

abbrev rightInclusion := inducedInclusion a ≫ P.t

lemma loop : (P.leftInclusion a) ≫ P.i = (P.rightInclusion a) ≫ P.j :=
  ((Category.assoc ..).trans (congrArg (inducedInclusion a ≫ ·) P.bc.sq.w)).trans
    (Category.assoc ..).symm

abbrev twoSidedBar : BarData :=
  (graphModule (P.leftInclusion a)).underlying.barData (GraphBaseChange.cograph
      (P.rightInclusion a)).underlying P.x P.y

def barMap : Hom (P.twoSidedBar a).bar (P.Z.homComplex P.start P.stop) :=
  (GraphBaseChange.barMap (P.loop a)).app P.y P.x

lemma quasi [BarBaseChange] (gen : SplitGenerates (inducedInclusion a)) :
    (P.barMap a).QuasiIso := by
  let mi (A : DGCat) : MoritaEquivalence (𝟙 A) := (weakEq_morita _).mp (WeakEq.id A)
  have bc : BeckChevalley (P.leftInclusion a) (P.rightInclusion a) P.i P.j :=
    (BeckChevalley.morita_iff ⟨P.loop a⟩ P.bc.sq
      ⟨qff_inducedInclusion a, gen⟩ (mi _) (mi _) (mi _) rfl rfl rfl rfl).mpr P.bc
  exact bc.barMap_quasi _ _

lemma higher (n : ℕ) (z) :
    P.barMap a ((P.twoSidedBar a).inc (n+1) z) = 0 :=
  ((barBarAugmentation (P.loop a)).pair P.y P.x).augment_plus n z

lemma same (m : M) : P.i.obj (P.s.obj (a m)) = P.j.obj (P.t.obj (a m)) :=
  obj_congr P.bc.sq.w (a m)

private lemma snap_on {A B C : DGCat} {s : A ⟶ B} {i : B ⟶ C} {k : A ⟶ C}
    (e : s ≫ i = k) (m x v) :
    (graphMap e).app m x v = (on i (a := x) (b := s.obj m) rfl (object_eq e m)).map v := by
  cases e; rfl

lemma inducedHom (m : M) (v : P.Y.homComplex (P.t.obj (a m)) P.y)
    (w : P.X.homComplex P.x (P.s.obj (a m))) :
    P.barMap a (((P.twoSidedBar a).at0 m).e v w) =
      (P.Z.comp _ (P.j.obj (P.t.obj (a m))) _).e
        ((on P.j rfl rfl).map v)
        ((on P.i rfl (P.same a m)).map w) := by
  refine (barMap_app (P.loop a) P.y m P.x v w).trans ?_
  rw [snap_on]
  rfl

end BaseChangeSquare

private lemma on_square {A B C D : DGCat}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (e : f ≫ i = g ≫ j)
    {s t x y x' y' u v}
    (hx : f.obj s = x) (hy : f.obj t = y)
    (hu : i.obj x = u) (hv : i.obj y = v)
    (hx' : g.obj s = x') (hy' : g.obj t = y')
    (hu' : j.obj x' = u) (hv' : j.obj y' = v) (z : A.homComplex s t) :
    (on i hu hv).map ((on f hx hy).map z) =
      (on j hu' hv').map ((on g hx' hy').map z) := by
  rw [on_comp_map, on_comp_map, on_congr e _ _
      ((congrArg j.obj hx').trans hu') ((congrArg j.obj hy').trans hv')]

namespace BaseChangeMap
variable {P Q : BaseChangeSquare} (r : BaseChangeMap P Q)

lemma start : r.stackHom.obj P.start = Q.start :=
  (obj_congr r.i P.x).trans (congrArg Q.i.obj r.x)

lemma stop : r.stackHom.obj P.stop = Q.stop :=
  (obj_congr r.j P.y).trans (congrArg Q.j.obj r.y)

variable {M N : Type} {a : M → P.A.Obj} {b : N → Q.A.Obj}
  {f : M → N} (hf : ∀ m, r.act.obj (a m) = b (f m))

include hf in
lemma eastOn (m) : r.east.obj (P.s.obj (a m)) = Q.s.obj (b (f m)) :=
  (obj_congr r.s _).trans (congrArg Q.s.obj (hf m))

include hf in
lemma westOn (m) : r.west.obj (P.t.obj (a m)) = Q.t.obj (b (f m)) :=
  (obj_congr r.t _).trans (congrArg Q.t.obj (hf m))

def wire : BarMap (P.twoSidedBar a) (Q.twoSidedBar b) where
  obj := f
  homComplex m n := on r.act (hf m) (hf n)
  rhs m := on r.west (r.westOn hf m) r.y
  lhs m := on r.east r.x (r.eastOn hf m)
  comp := on_mul _ (hf _) (hf _) (hf _)
  right_natural := by
    intro m n z g
    refine (on_mul r.west (r.westOn hf m) (r.westOn hf n) r.y
      z ((on P.t rfl rfl).map g)).trans ?_
    rw [on_square r.t rfl rfl _ _ (hf m) (hf n) rfl rfl]
    rfl
  left_natural := by
    intro m n g z
    refine (on_mul r.east r.x (r.eastOn hf m) (r.eastOn hf n)
      ((on P.s rfl rfl).map g) z).trans ?_
    rw [on_square r.s rfl rfl _ _ (hf m) (hf n) rfl rfl]
    rfl

private lemma barMap_natural_at0 (m : M) (v w) :
    let z := ((P.twoSidedBar a).at0 m).e v w
    (on r.stackHom r.start r.stop).map (P.barMap a z) =
      Q.barMap b ((r.wire hf).onBar z) := by
  dsimp only
  rw [BarMap.onBar_at0, P.inducedHom, Q.inducedHom]
  have edge : r.stackHom.obj (P.j.obj (P.t.obj (a m))) = Q.j.obj (Q.t.obj (b (f m))) :=
    (obj_congr r.j _).trans (congrArg Q.j.obj (r.westOn hf m))
  rw [on_mul r.stackHom r.start edge r.stop,
      on_square r.j rfl rfl edge r.stop (r.westOn hf m) r.y rfl rfl,
      on_square r.i rfl (P.same a m) r.start edge r.x (r.eastOn hf m)
        rfl (Q.same b (f m))]
  rfl

lemma barMap_natural (z : (P.twoSidedBar a).bar) :
    (on r.stackHom r.start r.stop).map (P.barMap a z) =
      Q.barMap b ((r.wire hf).onBar z) := by
  induction z using (P.twoSidedBar a).lengthComplex.induction with
  | _zero => simp
  | _add _ _ h k => simpa using congrArg₂ (· + ·) h k
  | _inc n z =>
    cases n with
    | succ n =>
      change (on r.stackHom r.start r.stop).map ((P.barMap a) ((P.twoSidedBar a).inc _ z)) =
        (Q.barMap b) ((r.wire hf).onBar ((P.twoSidedBar a).inc _ z))
      rw [P.higher, map_zero, BarMap.onBar_inc, Q.higher]
    | zero =>
      induction z using (P.twoSidedBar a).layer_induction with
      | _zero => simp
      | _add _ _ h k => simpa using congrArg₂ (· + ·) h k
      | _box m v w => exact r.barMap_natural_at0 hf m v w

private lemma on_quasi {A B : DGCat} (g : A ⟶ B) {s t x y}
    (hx : g.obj s = x) (hy : g.obj t = y)
    (h : (g.map s t).QuasiIso) : (on g hx hy).QuasiIso := by
  cases hx; cases hy; exact h

private lemma barComparison_on {A B : DGCat} (g : A ⟶ B) {s t x y}
    (hx : g.obj s = x) (hy : g.obj t = y)
    (h : BarComparison (Morita.CohomologyMap.ofMap (on g hx hy))) :
    BarComparison (Morita.CohomologyMap.ofMap (g.map s t)) := by cases hx; cases hy; exact h

include hf in
theorem barComparison [BarBaseChange]
    (gen : SplitGenerates (inducedInclusion a)) (gen' : SplitGenerates (inducedInclusion b))
    (act : QuasiFullyFaithful r.act)
    (neg : ∀ m, (r.west.map (P.t.obj (a m)) P.y).QuasiIso)
    (pos : ∀ m, (r.east.map P.x (P.s.obj (a m))).QuasiIso)
    {S : N → Prop} (inj : Function.Injective f)
    (range : ∀ n, S n ↔ ∃ m, f m = n)
    (meter : BarBounds (homologyBar (Q.twoSidedBar b)) S) :
    BarComparison (Morita.CohomologyMap.ofMap (r.stackHom.map P.start P.stop)) := by
  apply barComparison_on r.stackHom r.start r.stop
  apply (barComparison_quasi (r.wire hf).onBar _ _ _
    (P.quasi a gen) (Q.quasi b gen') (r.barMap_natural hf)).mp
  exact barBounds_barComparison _ ⟨inj, range,
    fun _ _ => on_quasi _ _ _ (act _ _),
    fun m => on_quasi _ _ _ (neg m),
    fun m => on_quasi _ _ _ (pos m)⟩ meter

end BaseChangeMap

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.ParallelCores.PlanarLines

open OAI.CategoryTheory.TwistedComplex Skein.SignedDisk.WebSector
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {P Q : BaseChangeSquare} {F M N : Type}

structure GeneratingCalibrations (a : M → P.A.Obj)
    (tau : Bool → PlanarLines.Pairing F) (ms : M → PlanarLines.Pairing F)
    (n k : ℕ) : Prop where
  west : Nonempty (LeftCalibration (strict P.t) P.y a (tau false) ms n k)
  east : Nonempty (RightCalibration (strict P.s) P.x a (tau true) ms n k)
  fills : DGCat.SplitGenerates (DGCat.inducedInclusion a)

variable {a : M → P.A.Obj} {n k : ℕ}

namespace BaseChangeSquare

lemma rhs (i j) (u : P.Y.marked.dg.cohomHom ((strict P.t).obj (a j)) P.y)
    (v : P.A.marked.dg.cohomHom (a i) (a j)) :
    ((homologyBar (P.twoSidedBar a)).R.act i j).e u v = u ⋄ (strict P.t).map v := by
  rw [strict_map]
  obtain ⟨_, _, rfl⟩ := (P.Y.homComplex _ _).surj u
  obtain ⟨_, _, rfl⟩ := (P.A.homComplex _ _).surj v
  rfl

lemma lhs (i j) (u : P.A.marked.dg.cohomHom (a i) (a j))
    (v : P.X.marked.dg.cohomHom P.x ((strict P.s).obj (a i))) :
    ((homologyBar (P.twoSidedBar a)).L.act i j).e u v = (strict P.s).map u ⋄ v := by
  rw [strict_map]
  obtain ⟨_, _, rfl⟩ := (P.A.homComplex _ _).surj u
  obtain ⟨_, _, rfl⟩ := (P.X.homComplex _ _).surj v
  rfl

def unit : BarUnit (homologyBar (P.twoSidedBar a)) where
  id i := P.A.marked.dg.one (a i)
  graded _ := P.A.marked.dg.one_degree _
  after {i j} x := Morita.id_cohomComp (show P.A.marked.dg.cohomHom (a i) (a j) from x)
  before {i j} x := Morita.cohomComp_id (show P.A.marked.dg.cohomHom (a i) (a j) from x)
  rightAction_unit _ := by rw [lhs,(strict P.s).map_one,Morita.id_cohomComp]
  ends _ := by rw [rhs,(strict P.t).map_one,Morita.cohomComp_id]

end BaseChangeSquare

variable {D : PairingFamily F M}

def WebCalibration.webBounds (b : WebCalibration (A := P.A.marked) a D.wires n k) :
    WebBounds (homologyBar (P.twoSidedBar a)) D where
  source := b.p
  target := b.q
  w := b.w
  e := b.e
  completeOrder := b.completeOrder
  web := b.web
  realizesMatching := b.realizesMatching
  webComparison i j := b.K.gradedWebIso (b.mark i).some (b.mark j).some
  comp _ _ _ _ _ := b.K.inducedHom_mul ..

def LeftCalibration.bounds (b : LeftCalibration (strict P.t) P.y a (D.tau false) D.wires n k) :
    LeftBounds (homologyBar (P.twoSidedBar a)) D where
  toWebBounds := b.toWebCalibration.webBounds
  z := b.z
  x := b.l
  y := b.r
  left := b.left
  right := b.right
  coeff i := b.L.gradedWebIso (b.webComparison i) b.represents.some
  action i j u v := by
    rw [BaseChangeSquare.rhs]
    refine (b.L.inducedHom_mul (b.webComparison i) (b.webComparison j) b.represents.some u
        ((strict P.t).map v)).trans ?_
    exact congrArg _ (b.intertwiner.inducedHom (b.mark i).some (b.mark j).some
      (stackLeft_iso ..) (stackLeft_iso ..) v _ (stackLeft_square ..))

def RightCalibration.bounds (b : RightCalibration (strict P.s) P.x a (D.tau true) D.wires n k) :
    RightBounds (homologyBar (P.twoSidedBar a)) D where
  toWebBounds := b.toWebCalibration.webBounds
  z := b.z
  x := b.l
  y := b.r
  left := b.left
  right := b.right
  coeff i := b.L.gradedWebIso b.represents.some (b.webComparison i)
  action i j u v := by
    rw [BaseChangeSquare.lhs]
    refine (b.L.inducedHom_mul b.represents.some (b.webComparison i) (b.webComparison j)
        ((strict P.s).map u) v).trans ?_
    exact congrArg (fun x => x ⊚₀ (b.L.gradedWebIso b.represents.some (b.webComparison i)).map v)
      (b.intertwiner.inducedHom (b.mark i).some (b.mark j).some
      (stackRight_iso ..) (stackRight_iso ..) u _ (stackRight_square ..))

def GeneratingCalibrations.calibrate [Fintype F] (r : GeneratingCalibrations
      (P := P) a D.tau D.wires n k) :
    BarBounds (homologyBar (P.twoSidedBar a)) D.Safe :=
  bounds_barBounds (D := D) r.west.some.bounds r.east.some.bounds
    (r.west.some.p_n.trans r.east.some.p_n.symm)
    (r.west.some.q_n.trans r.east.some.q_n.symm)
    BaseChangeSquare.unit

private lemma quasiAt {A B : DGCat} (f : A ⟶ B) {x y}
    (h : Function.Bijective ((strict f).map (i := x) (j := y))) :
    (f.map x y).QuasiIso := by
  apply (quasi_iff_total _).mpr
  exact (funext fun z : A.marked.dg.cohomHom x y => strict_map f z) ▸ h

theorem BaseChangeMap.generatingCalibrations [Finite F] [BarBaseChange] (r : BaseChangeMap P Q)
    (act : QuasiFullyFaithful (strict r.act))
    (west : SurjectiveOnEnd (strict r.west) P.y) (east : SurjectiveOnEnd (strict r.east) P.x)
    (deck : PairingFamily F N)
    {b : N → Q.A.Obj} {f : M → N}
    (hf : ∀ m, r.act.obj (a m) = b (f m))
    (inj : Function.Injective f)
    (range : ∀ i, deck.Safe i ↔ ∃ m, f m = i)
    (src : GeneratingCalibrations (P := P) a deck.tau (deck.wires ∘ f) n k)
    (dst : GeneratingCalibrations (P := Q) b deck.tau deck.wires n k) :
    BarComparison (Morita.CohomologyMap.ofMap (r.stackHom.map P.start P.stop)) := by
  let := Fintype.ofFinite F
  refine r.barComparison hf src.fills dst.fills ((qff_strict _).mp act) ?_ ?_ inj range
    (dst.calibrate (D := deck))
  · intro m
    have q := src.west.some.loop.injects
      (show DimensionAndSupport Q.Y.marked (r.west.obj P.y) (r.west.obj P.y) (k/2) from
        r.y.symm ▸ dst.west.some.loop)
      west
    apply quasiAt
    apply (src.west.some.path m).of_representation _ (.inr q)
    erw [strict_obj, r.y, r.westOn hf]
    exact dst.west.some.path (f m)
  · intro m
    have q := src.east.some.loop.injects
      (show DimensionAndSupport Q.X.marked (r.east.obj P.x) (r.east.obj P.x) (n/2) from
        r.x.symm ▸ dst.east.some.loop)
      east
    apply quasiAt
    apply (src.east.some.path m).of_representation _ (.inl q)
    erw [strict_obj, r.x, r.eastOn hf]
    exact dst.east.some.path (f m)

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.ParallelCores.PlanarLines

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

variable {A B C : MarkedDG} {f g : A ⟶ B}

lemma NaturallyIso.barComparison (s : NaturallyIso f g) (x y : A.Obj) :
    BarComparison (f.map (i := x) (j := y)) ↔ BarComparison (g.map (i := x) (j := y)) := by
  obtain ⟨p⟩ := s
  exact barComparison_iff _ _ (.id _) ((p.components x).transportHom (p.components y))
    Function.bijective_id ((p.components x).transportHom_bijective (p.components y))
    (fun u => (p.natural u).transportHom.symm)

lemma isoObjects_barComparison (f : A ⟶ B) {x y x' y'}
    (u : IsoObjects A x x') (v : IsoObjects A y y') :
    BarComparison (f.map (i := x) (j := y)) ↔ BarComparison (f.map (i := x') (j := y')) := by
  obtain ⟨p⟩ := u
  obtain ⟨q⟩ := v
  exact barComparison_iff _ _ _ _ (p.transportHom_bijective q) ((feed f p).transportHom_bijective
      (feed f q))
    (fun w => (feed_square f (p.transportHom_square q w)).transportHom.symm)

lemma NaturallyIso.barComparison_square {D : MarkedDG} {u : A ⟶ C} {v : B ⟶ D} {g : C ⟶ D}
    (sq : NaturallyIso (f ≫ v) (u ≫ g))
    (p : QuasiFullyFaithful u) (q : QuasiFullyFaithful v)
    {x y x' y'} (hx : IsoObjects C (u.obj x) x') (hy : IsoObjects C (u.obj y) y') :
    BarComparison (f.map (i := x) (j := y)) ↔ BarComparison (g.map (i := x') (j := y')) :=
  (barComparison_iff _ ((f ≫ v).map (i := x) (j := y)) (.id _) v.map
    Function.bijective_id (q ..) (fun _ => comp_map ..)).trans <|
    (sq.barComparison x y).trans <|
    (barComparison_iff _ (g.map (i := u.obj x) (j := u.obj y)) u.map (.id _)
      (p ..) Function.bijective_id (fun _ => (comp_map ..).symm)).trans <|
    isoObjects_barComparison g hx hy

lemma dkEquivalence_hits (h : DKEquivalence f) (y) :
    ∃ x, IsoObjects B (f.obj x) y :=
  let ⟨x, _, p, _⟩ := h.cover y
  ⟨x, ⟨p.symm⟩⟩

variable {M N : Type}

lemma fullyFaithful_generates (ff : QuasiFullyFaithful f) {a : M → A.Obj} {b : N → B.Obj}
    (p : ∀ i, ∃ j, IsoObjects B (f.obj (a j)) (b i))
    (g : B.dg.bundled.Generates b) :
    A.dg.bundled.Generates a := by
  let r : A.dg.bundled.QuasiFunctor B.dg.bundled := ⟨_, f.rep⟩
  have e : r.underlying.FullyFaithful := by
    rw [← qff_marked]
    exact (rep_marked f).symm ▸ ff
  rw [CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff]
  intro x
  refine (CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map_iff r e).mp
    ((g.builtFrom _).bind ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, h⟩ := p i
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic
    (.of ⟨_, ⟨j, rfl⟩, rfl⟩) h

structure ActionSquare where
  A : MarkedDG
  X : MarkedDG
  Y : MarkedDG
  Z : MarkedDG
  s : A ⟶ X
  t : A ⟶ Y
  x : X.Obj
  y : Y.Obj
  start : Z.Obj
  stop : Z.Obj

structure SquareMap (P Q : ActionSquare) where
  act : P.A ⟶ Q.A
  east : P.X ⟶ Q.X
  west : P.Y ⟶ Q.Y
  stackHom : P.Z ⟶ Q.Z

variable {P Q P' Q' : ActionSquare} {F : Type}

structure CalibratedGenerators (P : ActionSquare) (a : M → P.A.Obj) (tau : Bool → Pairing F)
    (ms : M → Pairing F) (n k : ℕ) : Prop where
  west : Nonempty (LeftCalibration P.t P.y a (tau false) ms n k)
  east : Nonempty (RightCalibration P.s P.x a (tau true) ms n k)
  generates : P.A.dg.bundled.Generates a

def PreservesCalibration (r : SquareMap P Q) : Prop :=
  QuasiFullyFaithful r.act → SurjectiveOnEnd r.west P.y → SurjectiveOnEnd r.east P.x →
    ∀ {F M N : Type} [Finite F] (deck : PairingFamily F N)
      {a : M → P.A.Obj} {b : N → Q.A.Obj} {f : M → N} {n k : ℕ},
      (∀ m, r.act.obj (a m) = b (f m)) →
      Function.Injective f →
      (∀ i, deck.Safe i ↔ ∃ m, f m = i) →
      CalibratedGenerators P a deck.tau (deck.wires ∘ f) n k →
      CalibratedGenerators Q b deck.tau deck.wires n k →
      BarComparison (r.stackHom.map (i := P.start) (j := P.stop))

def BaseChangeSquare.actionSquare (P : BaseChangeSquare) : ActionSquare where
  A := P.A.marked
  X := P.X.marked
  Y := P.Y.marked
  Z := P.Z.marked
  s := strict P.s
  t := strict P.t
  x := P.x
  y := P.y
  start := P.start
  stop := P.stop

def BaseChangeMap.squareMap {P Q : BaseChangeSquare} (r : BaseChangeMap P Q) :
    SquareMap P.actionSquare Q.actionSquare :=
  ⟨strict r.act, strict r.east, strict r.west, strict r.stackHom⟩

lemma BaseChangeMap.preservesCalibration {P Q : BaseChangeSquare} [BarBaseChange]
    (r : BaseChangeMap P Q) :
    PreservesCalibration r.squareMap := by
  intro act west east F M N _ deck a b f n k h inj range src dst
  have t := r.generatingCalibrations act west east deck h inj range
    ⟨src.west, src.east, src.generates⟩
    ⟨dst.west, dst.east, dst.generates⟩
  refine t.transport _ (.id _) (.id _)
    Function.bijective_id Function.bijective_id (fun x => ?_)
  exact strict_map r.stackHom x

/-- Translation of chambers. -/
structure SquareEquivalence (P P' : ActionSquare) extends SquareMap P P' where
  actDkEquivalence : DKEquivalence act
  eastFullyFaithful : QuasiFullyFaithful east
  westFullyFaithful : QuasiFullyFaithful west
  stackHomFullyFaithful : QuasiFullyFaithful stackHom
  s : NaturallyIso (P.s ≫ east) (act ≫ P'.s)
  t : NaturallyIso (P.t ≫ west) (act ≫ P'.t)
  x : IsoObjects P'.X (east.obj P.x) P'.x
  y : IsoObjects P'.Y (west.obj P.y) P'.y

structure SquareMap.Square (r : SquareMap P Q) (r' : SquareMap P' Q')
    (u : SquareEquivalence P P') (v : SquareEquivalence Q Q') : Prop where
  act : NaturallyIso (r.act ≫ v.act) (u.act ≫ r'.act)
  east : NaturallyIso (r.east ≫ v.east) (u.east ≫ r'.east)
  west : NaturallyIso (r.west ≫ v.west) (u.west ≫ r'.west)
  stackHom : NaturallyIso (r.stackHom ≫ v.stackHom) (u.stackHom ≫ r'.stackHom)
  start : IsoObjects P'.Z (u.stackHom.obj P.start) P'.start
  stop : IsoObjects P'.Z (u.stackHom.obj P.stop) P'.stop

lemma SquareEquivalence.calibratedGenerators (u : SquareEquivalence P P') {a a'}
    {tau : Bool → Pairing F}
    {ms : M → Pairing F} {n k}
    (h : CalibratedGenerators P' a' tau ms n k)
    (lab : ∀ m, IsoObjects P'.A (u.act.obj (a m)) (a' m)) :
    CalibratedGenerators P a tau ms n k :=
  ⟨⟨h.west.some.pre u.actDkEquivalence.qff u.westFullyFaithful u.t lab u.y⟩,
   ⟨h.east.some.pre u.actDkEquivalence.qff u.eastFullyFaithful u.s lab u.x⟩,
   fullyFaithful_generates u.actDkEquivalence.qff (fun i => ⟨_, lab i⟩) h.generates⟩

lemma extend_labels {M N X : Type} {f : M → N} (inj : Function.Injective f)
    (ok : N → X → Prop) (d : M → X)
    (all : ∀ i, ∃ x, ok i x)
    (stay : ∀ m, ok (f m) (d m)) :
    ∃ b : N → X, (∀ m, d m = b (f m)) ∧ ∀ i, ok i (b i) := by
  have h (i) : ∃ x, ok i x ∧ ∀ m, f m = i → d m = x := by
    by_cases w : i ∈ Set.range f
    · obtain ⟨m, rfl⟩ := w
      exact ⟨_, stay m, fun _ e => congrArg d (inj e)⟩
    · exact ⟨_, (all i).choose_spec, fun m e => (w ⟨m, e⟩).elim⟩
  choose b h k using h
  exact ⟨b, fun _ => k _ _ rfl, h⟩

lemma PreservesCalibration.move {r : SquareMap P Q} {r' : SquareMap P' Q'}
    {u : SquareEquivalence P P'} {v : SquareEquivalence Q Q'}
    (hc : PreservesCalibration r)
    (sq : SquareMap.Square r r' u v) :
    PreservesCalibration r' := by
  intro act west east F M N _ deck a' b' f n k h inj range src dst
  apply (sq.stackHom.barComparison_square u.stackHomFullyFaithful v.stackHomFullyFaithful sq.start
      sq.stop).mp
  choose a srcLabel using fun m => dkEquivalence_hits u.actDkEquivalence (a' m)
  have image (m) :
      IsoObjects Q'.A (v.act.obj (r.act.obj (a m))) (b' (f m)) := by
    rw [← h]
    exact (sq.act.obj_iso (a m)).trans (isoObjects r'.act (srcLabel m))
  obtain ⟨b, keep, dstLabel⟩ := extend_labels inj
    (fun i z => IsoObjects Q'.A (v.act.obj z) (b' i))
    (fun m => r.act.obj (a m)) (fun i => dkEquivalence_hits v.actDkEquivalence _) image
  exact hc
    (sq.act.pre_fullyFaithful u.actDkEquivalence.qff v.actDkEquivalence.qff act)
    (west.pre u.westFullyFaithful v.westFullyFaithful sq.west u.y)
    (east.pre u.eastFullyFaithful v.eastFullyFaithful sq.east u.x)
    deck keep inj range
    (u.calibratedGenerators src srcLabel)
    (v.calibratedGenerators dst dstLabel)

end Annulus.ParallelCores.PlanarLines

end

end OAI.Geometry.ExoticSphere
