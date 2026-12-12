import OAI.Geometry.Skein.WeightedTangle.Crossing.Model
import OAI.Geometry.Skein.WeightedTangle.LabelMaps

/-!
An extension of regular transport compares the two ends of a crossing. Parallel arrows respect
degree, composition, reflection and pullback.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X Y : Labels} {C : Interpretation X} {W : FunctorialAction C}
  {E : Interpretation Y} {V : FunctorialAction E}
  {D : Transport W True} {D' : Transport V True}

namespace Crossing

abbrev Before (a b : ℝ) := a ≠ 0 ∧ (b = 0 ∨ b < a)

abbrev Sorted (k : Bool → ℝ) := Before (k false) (k true)

abbrev crossingTerm (X : Labels) (k : Bool → ℝ) (m : Framing)
    (e : Offset) (he : e.val ≠ 0) : ClosedTerm X True (crossingSite k m) :=
  .of _ (regularCrossing k m e he)

abbrev negative (X : Labels) (k : Bool → ℝ) (m : Framing) :=
  crossingTerm X k m minus minus_neg.ne

abbrev positive (X : Labels) (k : Bool → ℝ) (m : Framing) :=
  crossingTerm X k m plus plus_pos.ne'

lemma crossingTerm_plot (X : Labels) (k : Bool → ℝ) {m : P → Framing} (w : FramingPlot m)
    {e : P → Offset} (v : OffsetPlot e) (he : ∀ p, (e p).val ≠ 0) :
    TermPlot (fun p => crossingTerm X k (m p) (e p) (he p)) :=
  TermPlot.of _ (crossingSite_plot k w) (coloredCrossing_plot k w v (fun _ => .inr (he _)) :
    RegularTanglePlot (fun p => regularCrossing k _ _ (he p)))

lemma negative_plot (X : Labels) (k : Bool → ℝ) {m : P → Framing} (w : FramingPlot m) :
    TermPlot (fun p => negative X k (m p)) :=
  crossingTerm_plot _ k w (e := fun _ => minus) (PlotVal.const _) _

lemma positive_plot (X : Labels) (k : Bool → ℝ) {m : P → Framing} (w : FramingPlot m) :
    TermPlot (fun p => positive X k (m p)) :=
  crossingTerm_plot _ k w (e := fun _ => plus) (PlotVal.const _) _

structure CrossingTransport (D : Transport W True) where
  iso (k : Bool → ℝ) (h : Sorted k) (m : Framing) :
    C.iso (negative X k m) (positive X k m)
  moves {P : Topology.Prism} (k : Bool → ℝ) (h : Sorted k)
      {m : P → Framing} (w : FramingPlot m) (p q : P) :
    D.move (TermPath.reg p q (negative_plot _ k w)) (TermPath.reg p q (positive_plot _ k w))
      (iso k h (m p)).val = (iso k h (m q)).val

abbrev CrossingTransport.line (f : CrossingTransport D) (k : Bool → ℝ) (h : Sorted k)
    (m : Framing) :
    Arrow C (crossingSite k m) :=
  C.arrow (negative ..) (positive ..) (f.iso k h m).val

structure PreservesOrder (F : ProfileMap False) (r : ℝ ≃ ℝ) : Prop where
  sort {k : Bool → ℝ} : Sorted k → Sorted (r ∘ k)
  profile {M : Manifold.Collars.CollaredPiece 2} (w : Profile M) (c : ℝ) : F.profile w (r c) = w c
  crossingSite (k : Bool → ℝ) (m : Framing) : F.site (crossingSite k m) = crossingSite (r ∘ k) m

lemma reweighting_clear : PreservesOrder (.id False) (.refl _) :=
  ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def PreservesCrossingTransport (f : CrossingTransport D) (f' : CrossingTransport D')
    {F : ProfileMap False}
    {i : F.LabelLift X Y} (R : TransportMap D D' i.termMap.regular)
    {r : ℝ ≃ ℝ} (s : PreservesOrder F r) : Prop :=
  ∀ k h m, HEq (R.mapArrow (f.line k h m)) (f'.line (r ∘ k) (s.sort h) m)

end Crossing

def regularInterpretationMap {F : TermMap X Y False} (R : InterpretationMap C E F.regular) :
    InterpretationMap C E F :=
  ⟨R.map, R.map_one, R.map_mul⟩

open Crossing

structure ExtensionPrinciple where
  extend {X : Labels} {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
      (f : CrossingTransport D) : Transport W False
  regular {X : Labels} {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
      (f : CrossingTransport D) : (extend f).regular = D
  preserves {X Y : Labels} {C : Interpretation X} {W : FunctorialAction C}
      {E : Interpretation Y} {V : FunctorialAction E} {D : Transport W True} {D' : Transport V True}
      (f : CrossingTransport D) (f' : CrossingTransport D') {F : ProfileMap False}
      {i : F.LabelLift X Y} (R : TransportMap D D' i.termMap.regular)
      {r : ℝ ≃ ℝ} (s : PreservesOrder F r) (h : PreservesCrossingTransport f f' R s) :
    PreservesTransport (regularInterpretationMap R.toInterpretationMap) (extend f) (extend f')

def ExtensionPrinciple.map (T : ExtensionPrinciple)
    (f : CrossingTransport D) (f' : CrossingTransport D') {F : ProfileMap False}
    {i : F.LabelLift X Y} (R : TransportMap D D' i.termMap.regular)
    {r : ℝ ≃ ℝ} (s : PreservesOrder F r) (h : PreservesCrossingTransport f f' R s) :
    TransportMap (T.extend f) (T.extend f') i.termMap where
  toInterpretationMap := regularInterpretationMap R.toInterpretationMap
  action := R.action
  closedPath := T.preserves f f' R s h

end

end OAI.Geometry.Skein.WeightedTangle

/-! `Arrow` endpoints and parallelism. -/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

section
variable {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} {x y z : ClosedTerm X True s}
  {u v : Arrow C s}

structure Ends (x y : ClosedTerm X True s) (u : Arrow C s) : Prop where
  src : u.src = x
  tgt : u.tgt = y

lemma Ends.line (a : C.homology x y) : Ends x y (C.arrow x y a) := ⟨rfl, rfl⟩

lemma Ends.rep (h : Ends x y u) : ∃ a, C.arrow x y a = u :=
  h.src ▸ h.tgt ▸ ⟨u.val, rfl⟩

lemma Ends.mul (k : Ends y z v) (h : Ends x y u) : Ends x z (v * u) :=
  ⟨h.src, k.tgt⟩

lemma Ends.applyContext (W : FunctorialAction C) (h : Ends x y u) (A : Context X True s t) :
    Ends (A.fill x) (A.fill y) (W.applyContext A u) :=
  ⟨congrArg A.fill h.src, congrArg A.fill h.tgt⟩

lemma Ends.left (h : Ends x y u) : C.idArrow y * u = u := h.tgt ▸ Interpretation.idArrow_mul _

lemma Ends.right (h : Ends x y u) : u * C.idArrow x = u := h.src ▸ Interpretation.mul_idArrow _

lemma grade_applyContext (W : FunctorialAction C) {d} (h : u.grade d) (A : Context X True s t) :
    (W.applyContext A u).grade d :=
  (W.act (x := u.src) (y := u.tgt) A).map_degree h

variable {F : TermMap X Y g}

lemma Ends.map (R : InterpretationMap C E F) (h : Ends x y u) :
    Ends (F.mapRegular x) (F.mapRegular y) (R.mapArrow u) :=
  ⟨congrArg F.mapRegular h.src, congrArg F.mapRegular h.tgt⟩

lemma over_mul (R : InterpretationMap C E F) (k : Ends y z v) (h : Ends x y u) :
    R.mapArrow (v * u) = R.mapArrow v * R.mapArrow u := by
  obtain ⟨a, rfl⟩ := h.rep
  obtain ⟨b, rfl⟩ := k.rep
  rw [← Interpretation.arrow_mul]
  exact Eq.trans (congrArg (E.arrow _ _) (R.map_mul b a)) (Interpretation.arrow_mul (R.map b)
      (R.map a))

lemma over_point (R : InterpretationMap C E F) (x : ClosedTerm X True s) :
    R.mapArrow (C.idArrow x) = E.idArrow (F.mapRegular x) :=
  congrArg (E.arrow _ _) (R.map_one x)

structure IsoBetween (x y : ClosedTerm X True s) (u : Arrow C s) : Prop extends Ends x y u where
  grade : u.grade 0
  dual : ∃ v, Ends y x v ∧ v.grade 0 ∧ u * v = C.idArrow y ∧ v * u = C.idArrow x

lemma IsoBetween.line_of {a : C.homology x y} {b : C.homology y x} (ga : Morita.Homogeneous 0 a)
    (gb : Morita.Homogeneous 0 b)
    (p : Morita.AreInverses a b) : IsoBetween x y (C.arrow x y a) :=
  ⟨Ends.line _,ga,_,Ends.line b,gb,by rw [← Interpretation.arrow_mul,p.1],
     by rw [← Interpretation.arrow_mul,p.2]⟩

lemma IsoBetween.iso (i : C.iso x y) : IsoBetween x y (C.arrow x y i.val) :=
  .line_of i.degree i.inv_degree i.inverse_laws

lemma IsoBetween.point (C : Interpretation X) (x : ClosedTerm X True s) :
    IsoBetween x x (C.idArrow x) :=
  .line_of (Morita.IndexedCategory.one_degree ..) (Morita.IndexedCategory.one_degree ..)
    ⟨Morita.id_cohomComp _, Morita.id_cohomComp _⟩

lemma IsoBetween.mul (k : IsoBetween y z v) (h : IsoBetween x y u) :
    IsoBetween x z (v * u) := by
  obtain ⟨a, ea, ga, r, l⟩ := h.dual
  obtain ⟨b, eb, gb, r', l'⟩ := k.dual
  refine ⟨k.toEnds.mul h.toEnds,
    by simpa only [zero_add] using Arrow.grade_mul k.grade h.grade,
    _,ea.mul eb,by simpa only [zero_add] using Arrow.grade_mul ga gb,?_,?_⟩
  · rw [mul_assoc, ← mul_assoc u, r, eb.left, r']
  · rw [mul_assoc, ← mul_assoc b, l', h.left, l]

lemma IsoBetween.applyContext (W : FunctorialAction C) (h : IsoBetween x y u)
    (A : Context X True s t) :
    IsoBetween (A.fill x) (A.fill y) (W.applyContext A u) := by
  obtain ⟨v, e, g, r, l⟩ := h.dual
  exact ⟨h.toEnds.applyContext W A, grade_applyContext W h.grade A,
    _, e.applyContext W A, grade_applyContext W g A,
    by rw [← W.applyContext_mul _ _ _ (h.src.trans e.tgt.symm),r,W.applyContext_idArrow],
    by rw [← W.applyContext_mul _ _ _ (e.src.trans h.tgt.symm),l,W.applyContext_idArrow]⟩

lemma IsoBetween.cancel (h : IsoBetween x y u) {w} (ev : Ends y z v) (ew : Ends y z w)
    (p : v * u = w * u) : v = w := by
  obtain ⟨a, _, _, q, _⟩ := h.dual
  have k := congrArg (· * a) p
  simpa only [mul_assoc, q, ev.right, ew.right] using k

lemma IsoBetween.cancelL (h : IsoBetween x y u) {w} (ev : Ends z x v) (ew : Ends z x w)
    (p : u * v = u * w) : v = w := by
  obtain ⟨a, _, _, _, q⟩ := h.dual
  have k := congrArg (a * ·) p
  simpa only [← mul_assoc, q, ev.left, ew.left] using k

end

variable {s : P → WeightedTangle.Site M} {x y z : ∀ p, ClosedTerm X True (s p)} {p q r : P}

def send (D : Transport W True) (p q : P) (a : TermPlot x) (b : TermPlot y) :
    Morita.CohomologyMap (C.complex (x p) (y p)) (C.complex (x q) (y q)) :=
  D.move (TermPath.reg _ _ a) (TermPath.reg _ _ b)

def Parallel (D : Transport W True) (x y : ∀ p, ClosedTerm X True (s p)) (p q : P)
    (u : Arrow C (s p)) (v : Arrow C (s q)) : Prop :=
  ∃ (a : TermPlot x) (b : TermPlot y) (i : C.homology (x p) (y p)),
    C.arrow _ _ i = u ∧ C.arrow _ _ (send D p q a b i) = v

variable {u : Arrow C (s p)} {v : Arrow C (s q)}

lemma Parallel.line (a : TermPlot x) (b : TermPlot y) (i : C.homology (x p) (y p)) :
    Parallel D x y p q (C.arrow _ _ i) (C.arrow _ _ (send D p q a b i)) :=
  ⟨a, b, i, rfl, rfl⟩

lemma Parallel.start (h : Parallel D x y p q u v) : Ends (x p) (y p) u :=
  let ⟨_, _, _, e, _⟩ := h
  e ▸ Ends.line _

lemma Parallel.finish (h : Parallel D x y p q u v) : Ends (x q) (y q) v :=
  let ⟨_, _, _, _, e⟩ := h
  e ▸ Ends.line _

lemma Parallel.unique (h : Parallel D x y p q u v) {w}
    (h' : Parallel D x y p q u w) : v = w := by
  obtain ⟨_, _, _, rfl, rfl⟩ := h
  obtain ⟨_, _, _, e, rfl⟩ := h'
  cases C.arrow_injective _ _ e
  rfl

lemma Parallel.point (a : TermPlot x) :
    Parallel D x x p q (C.idArrow (x p)) (C.idArrow (x q)) :=
  ⟨a, a, _, rfl, congrArg (C.arrow _ _) (D.move_one _)⟩

lemma Parallel.self (a : TermPlot x) (b : TermPlot y) (h : Ends (x p) (y p) u) :
    Parallel D x y p p u u := by
  obtain ⟨i, rfl⟩ := h.rep
  exact ⟨a, b, i, rfl, congrArg (C.arrow _ _) (D.move_self _ _ _)⟩

lemma Parallel.some (D : Transport W True) (a : TermPlot x) (b : TermPlot y)
    (h : Ends (x p) (y p) u) (q : P) :
    ∃ v, Parallel D x y p q u v := by
  obtain ⟨i, rfl⟩ := h.rep
  exact ⟨_, .line a b i⟩

lemma send_mul (a : TermPlot x) (b : TermPlot y) (c : TermPlot z) (u : C.homology (y p) (z p))
    (v : C.homology (x p) (y p)) :
    send D p q a c (u ⋄ v) = send D p q b c u ⋄ send D p q a b v :=
  D.move_mul (TermPath.reg _ _ a) (TermPath.reg _ _ b) (TermPath.reg _ _ c) u v

lemma Parallel.mul {i j} (h : Parallel D y z p q u v)
    (k : Parallel D x y p q i j) :
    Parallel D x z p q (u * i) (v * j) := by
  obtain ⟨b, c, n, rfl, rfl⟩ := h
  obtain ⟨a, _, m, rfl, rfl⟩ := k
  rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul]
  exact ⟨a, c, _, rfl, congrArg (C.arrow _ _) (send_mul a b c n m)⟩

lemma Parallel.trans (h : Parallel D x y p q u v)
    {w} (k : Parallel D x y q r v w) :
    Parallel D x y p r u w := by
  obtain ⟨a, b, i, rfl, rfl⟩ := h
  obtain ⟨_, _, _, e, rfl⟩ := k
  cases C.arrow_injective _ _ e
  exact ⟨a, b, i, rfl, congrArg (C.arrow _ _) (D.move_split _ _ q (x q).disjointWeights
        (y q).disjointWeights _).symm⟩

lemma Parallel.symm (h : Parallel D x y p q u v) : Parallel D x y q p v u := by
  obtain ⟨a, b, i, rfl, rfl⟩ := h
  exact ⟨a, b, _, rfl, congrArg (C.arrow _ _)
    (D.move_cancel (TermPath.reg _ _ a) (TermPath.reg _ _ b) i)⟩

lemma Parallel.applyContext {t : P → WeightedTangle.Site N} {A : ∀ p, Context X True (s p) (t p)}
    (h : Parallel D x y p q u v) (k : TermPlot A) :
    Parallel D (fun p => (A p).fill (x p)) (fun p => (A p).fill (y p))
      p q (W.applyContext (A p) u) (W.applyContext (A q) v) := by
  obtain ⟨a, b, i, rfl, rfl⟩ := h
  exact ⟨k.fill a, k.fill b, _, rfl, congrArg (C.arrow _ _)
    (D.move_act (TermPath.reg _ _ k) (TermPath.reg _ _ a) (TermPath.reg _ _ b) i)⟩

lemma Parallel.pull {j : Q ⟶ P} {l r : Q} {u v}
    (h : Parallel D x y (j l) (j r) u v) :
    Parallel D (fun q => x (j q)) (fun q => y (j q)) l r u v := by
  obtain ⟨a, b, i, rfl, rfl⟩ := h
  exact ⟨a.reindex _, b.reindex _, i, rfl, congrArg (C.arrow _ _)
    (D.move_pull j (l := l) (r := r) (TermPath.reg _ _ a) (TermPath.reg _ _ b) i)⟩

lemma Parallel.reflect {j : Q ⟶ P} {l r : Q} {u v}
    (h : Parallel D (fun q => x (j q)) (fun q => y (j q)) l r u v)
    (a : TermPlot x) (b : TermPlot y) :
    Parallel D x y (j l) (j r) u v := by
  obtain ⟨w, k⟩ := some D a b h.start (j r)
  exact (k.pull.unique h) ▸ k

lemma Parallel.const {s : WeightedTangle.Site M} {x y : ClosedTerm X True s} {v}
    (h : Ends x y v) :
    Parallel D (fun _ => x) (fun _ => y) p q v v :=
  (.pull (j := Topology.Prism.const P p) (x := fun _ => x) (y := fun _ => y)
    (.self (.const _) (.const _) h))

lemma Parallel.grade {d} (h : Parallel D x y p q u v) (e : u.grade d) :
    v.grade d := by
  obtain ⟨a, b, i, rfl, rfl⟩ := h
  exact (send D p q a b).map_degree e

lemma Parallel.isoBetween (h : Parallel D x y p q u v) (k : IsoBetween (x p) (y p) u) :
    IsoBetween (x q) (y q) v := by

  obtain ⟨a, b, _⟩ := id h
  obtain ⟨r, e, g, h₁, h₂⟩ := k.dual
  obtain ⟨w, i⟩ := some D b a e q
  have l := h.mul i
  have m := i.mul h
  rw [h₁] at l; rw [h₂] at m
  exact ⟨h.finish, h.grade k.grade, w, i.finish, i.grade g,
    l.unique (point b), m.unique (point a)⟩

lemma Parallel.map {F : TermMap X Y True} (R : TransportMap D D' F)
    (h : Parallel D x y p q u v) :
    Parallel D' (fun p => F.mapRegular (x p)) (fun p => F.mapRegular (y p)) p q
      (R.mapArrow u) (R.mapArrow v) := by
  obtain ⟨a, b, i, rfl, rfl⟩ := h
  exact ⟨F.regular.plot a, F.regular.plot b, _, rfl, congrArg (E.arrow _ _)
    (R.closedPath (TermPath.reg _ _ a) (TermPath.reg _ _ b) i).symm⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
