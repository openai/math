import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.Geometry.ExoticSphere.Annulus.CoreHomSupport
import OAI.Geometry.ExoticSphere.Annulus.SortedCharts
import OAI.Geometry.ExoticSphere.Holonomy.TransportedStrands

/-!
Extend the matrix evaluation from ordered standard configurations to all framed configurations using
transport and juxtaposition.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Annulus.ParallelCores.FramedConfigurations

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Skein Skein.TangleCategory Decomposition Skein.SignedDisk MeridianTrace Skein.FramedFamily
  Skein.EnhancedSewing AnnularWords Holonomy
open Skein.PhasedTangle

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG unitInterval Skein.CylinderMovie

abbrev ParallelWire := EnhancedSewing.PhasedTangle FramedPoints.bareVacuumSite

variable {S : PhasedCategories} {m : WireTransport S .bare}
variable {w v : SignedWords} {x y z : ParallelWire}
variable {p q t : Fin w.n → Manifold.Collars.planeDisk.X}
  {f : (FramedPath.plateCategory S).cohomHom x y}
variable {a b : FramedConfigurations.FramedPoints w}

def TransportsBetween (m : WireTransport S .bare) (w : SignedWords)
    (p q : Fin w.n → Manifold.Collars.planeDisk.X)
    {x y : ParallelWire} (f : (FramedPath.plateCategory S).cohomHom x y) : Prop :=
  ∃ (a b : FramedConfigurations.FramedPoints w) (r : FramedPath a b),
    x = a.wire ∧ y = b.wire ∧ p = a.pt ∧ q = b.pt ∧ HEq f (r.transport m)

namespace TransportsBetween

lemma transport (m : WireTransport S .bare) (r : FramedPath a b) :
    TransportsBetween m w a.pt b.pt (r.transport m) := ⟨_, _, r, rfl, rfl, rfl, rfl, HEq.rfl⟩

lemma trans (l : FunctorialTransport m) (h : TransportsBetween m w p q f)
    {g : (FramedPath.plateCategory S).cohomHom y z} (k : TransportsBetween m w q t g) :
    TransportsBetween m w p t (g ⋄ f) := by
  obtain ⟨a, b, r, rfl, rfl, rfl, rfl, e⟩ := h
  obtain ⟨b', c, s, hw, rfl, hp, rfl, e'⟩ := k
  obtain rfl := FramedPoints.ext_wire hp hw
  rw [eq_of_heq e, eq_of_heq e', ← FramedPath.transport_cat l]
  exact transport ..

lemma of_motion (l : FunctorialTransport m)
    {x : I → ParallelWire} {p : I → Fin w.n → Manifold.Collars.planeDisk.X}
    (P : ∀ t, RealizesWord unitDisk w (p t) (x t))
    (cp : Continuous p) (hx : SmoothMotion x) :
    TransportsBetween m w (p 0) (p 1) (m x hx).val := by
  choose a pa xa using fun t => FramedPoints.exists_framedPoints (P t)
  obtain rfl := funext pa
  obtain rfl := funext xa
  obtain ⟨r, e⟩ := smoothen l a (continuous_pi_iff.mp cp) hx
  rw [e]
  exact transport m r

lemma of_transportWire (l : FunctorialTransport m)
    {X : I → ParallelWire} {p : I → Fin w.n → Manifold.Collars.planeDisk.X}
    (P : ∀ t, RealizesWord unitDisk w (p t) (X t))
    (cp : Continuous p) (hx : SmoothMotion X) (a : X 0 = x) (b : X 1 = y) :
    TransportsBetween m w (p 0) (p 1) (transportWire m X hx a b).val := by
  cases a; cases b
  exact of_motion l P cp hx

lemma pearls_reorder {q : Fin v.n → Manifold.Collars.planeDisk.X} (P : RealizesWord unitDisk v q x)
    (e : Fin w.n ≃ Fin v.n) (sg : ∀ i, v.sign (e i) = w.sign i) :
    RealizesWord unitDisk w (q ∘ e) x := by
  obtain ⟨c, Q, h⟩ := P
  exact ⟨c, ⟨Q.inj.comp e.injective,
    fun _ => by rw [Q.hit,e.surjective.range_comp],
    fun _ => (Q.sign _).trans (sg _)⟩, h⟩

lemma reorder (l : FunctorialTransport m) {p q} (h : TransportsBetween m v p q f)
    (e : Fin w.n ≃ Fin v.n) (sg : ∀ i, v.sign (e i) = w.sign i) :
    TransportsBetween m w (p ∘ e) (q ∘ e) f := by
  obtain ⟨a, b, r, rfl, rfl, rfl, rfl, g⟩ := h
  rw [eq_of_heq g, r.transport_eq]
  have z := of_transportWire l (fun t => pearls_reorder (r.curve t).pearls e sg)
    (continuous_pi fun i => (r.smoothFrames.pt_ct (e i)).domRestrict) r.wire_smoothMotion
    (congrArg FramedPoints.wire r.left) (congrArg FramedPoints.wire r.right)
  simpa only [show (0 : I).val = 0 from rfl, show (1 : I).val = 1 from rfl, r.left,
      r.right] using! z

end TransportsBetween

lemma pearl_key (K : OrderedConfig) :
    RealizesWord unitDisk (words K) K.ord.atIndex (meridianWire K.config) := by
  refine ⟨K.config, ⟨K.ord.inc.injective.of_comp, K.ord.hits, fun _ => rfl⟩, ?_⟩
  rw [unitDisk_down]
  exact meridianWire_w _

lemma FramedPoints.exists_sortedChart (a : FramedConfigurations.FramedPoints w) (K : OrderedConfig)
    (e : Fin w.n ≃ Fin K.ord.n) (hp : K.ord.atIndex ∘ e = a.pt)
    (hw : meridianWire K.config = a.wire) :
    ∃ A : SortedChart a, A.key = K := by
  have feet : K.config = a.conf := by
    apply spot_ext
    rw [← a.wire_slice, ← hw, meridianWire_w]
    funext x
    exact (((FramedPoints.smoothAt_slice x).pullFrame_comp smoothAt_fst _).trans
        (congrFun (pullFrame_id _) x)).symm
  rcases K with ⟨_, n, r, hits, inc, bb⟩
  cases feet
  obtain rfl : w.n = n := by simpa using Fintype.card_congr e
  change r ∘ e = a.pt at hp
  have inc' : StrictMono (fun i => y (a.pos (e.symm i))) := by
    change StrictMono (yc ∘ (a.pt ∘ e.symm))
    rw [← hp, Function.comp_assoc, Equiv.self_comp_symm, comp_id]
    exact inc
  have b : a.VerticallyFramed := by
    intro i
    rw [← a.conf_frame, FramedPoints.w, dite_eq_left (a.conf_has i)]
    exact bb _ _
  exact ⟨⟨e.symm, inc', b⟩, key_ext rfl⟩

lemma SortedChart.address (A : SortedChart a)
    {e : Equiv.Perm (Fin w.n)}
    (h : A.key.ord.atIndex ∘ e = a.pt) :
    e = A.e.symm := by
  ext i
  exact congrArg Fin.val (A.e.injective
    ((a.pt_inj (congrFun h i)).trans (A.e.apply_symm_apply i).symm))

abbrev KeyReadout (S : PhasedCategories) := Representation words (threadObj S)

def sortedComparisonRule (r : KeyReadout S) (w : SignedWords) : PathRule S w where
  good A B f := ∀ i j : w.cols,
    r.map (i := A.key) (j := B.key) f (i ∘ B.e) (j ∘ A.e) =
      if i = j then 1 else 0
  trans := by
    intro a b c A B C f g hf hg i j
    have h := r.mul (i := A.key) (j := B.key) (k := C.key) g f
    let e : w.cols ≃ (words B.key).cols :=
      B.e.symm.arrowCongr (.refl _)
    refine (congrFun (congrFun h _) _).trans ?_
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have ee (k) : e k = k ∘ B.e := rfl
    simp [ee, hf, hg]

structure OrderedReadout (m : WireTransport S .bare) (r : KeyReadout S) : Prop where
  flat : FunctorialTransport m
  simple (w : SignedWords) : (sortedComparisonRule r w).Simple m

lemma OrderedReadout.pathRule {r : KeyReadout S} (d : OrderedReadout m r) {K L : OrderedConfig}
    {e : Fin w.n ≃ Fin K.ord.n} {u : Fin w.n ≃ Fin L.ord.n}
    {f : (PlateCategory S).cohomology (threadObj S K) (threadObj S L)}
    (h : TransportsBetween m w (K.ord.atIndex ∘ e) (L.ord.atIndex ∘ u) f)
    (i j : w.cols) :
    r.map f (i ∘ u.symm) (j ∘ e.symm) = if i = j then 1 else 0 := by
  obtain ⟨a, b, p, ha, hb, pa, pb, g⟩ := h
  obtain ⟨A, rfl⟩ := a.exists_sortedChart K e pa ha
  obtain ⟨B, rfl⟩ := b.exists_sortedChart L u pb hb
  obtain rfl := A.address pa
  obtain rfl := B.address pb
  obtain rfl := eq_of_heq g
  exact (sortedComparisonRule _ _).of_simple d.flat (d.simple _) A B p i j

lemma castCol_at (e : w = v) (i : w.cols) (k) :
    Word.castCol e i k = i (Fin.cast (by rw [e]) k) := by
  cases e; rfl

lemma SortedChart.words_eq (A : SortedChart a) (eq : A.e = .refl _) :
    words A.key = w := by
  have h : A.key.sign = w.sign := by rw [A.sign,eq]; rfl
  change Word.ofSigns ⟨_, A.key.sign⟩ = _
  rw [h]
  rfl

structure ComparisonToSorted (m : WireTransport S .bare) (w : SignedWords)
    (p : Fin w.n → Manifold.Collars.planeDisk.X) (x : ParallelWire) where
  framedPoints : FramedConfigurations.FramedPoints w
  sortedChart : SortedChart framedPoints
  sorted : sortedChart.e = .refl _
  iso : (PlateCategory S).Iso x (threadObj S sortedChart.key)
  out : TransportsBetween m w p sortedChart.key.ord.atIndex iso.val
  back : TransportsBetween m w sortedChart.key.ord.atIndex p iso.inv

lemma existsSortedComparison (l : FunctorialTransport m) (P : RealizesWord unitDisk w p x) :
    Nonempty (ComparisonToSorted m w p x) := by
  obtain ⟨a, rfl, rfl⟩ := FramedPoints.exists_framedPoints P
  obtain ⟨b, B, s, ⟨r⟩⟩ := normalize a
  have gr {a b : FramedConfigurations.FramedPoints w} (r : FramedPath a b) :
      Morita.Homogeneous 0 (r.transport m) := by
    rw [r.transport_eq]
    exact (r.pathTransport m).degree
  have k : B.key.ord.atIndex = b.pt := by
    change b.pt ∘ B.e = _
    rw [s]; rfl
  exact ⟨b, B, s, ⟨r.transport m, gr _, r.reverse.transport m, gr _,
    r.transport_rev l, r.rev_transport l⟩,
    by rw [k]; exact TransportsBetween.transport m r,
    by rw [k]; exact TransportsBetween.transport m r.reverse⟩

namespace OrderedReadout
variable {r : KeyReadout S} (d : OrderedReadout m r)

opaque comparisonToSorted (P : RealizesWord unitDisk w p x) (d : OrderedReadout m r) : ComparisonToSorted m w p x :=
  (existsSortedComparison d.flat P).some

def point (d : OrderedReadout m r) (R : FramedWord .bare unitDisk) :=
  (d.comparisonToSorted R.realizesWord).sortedChart.key

lemma word (R : FramedWord .bare unitDisk) : words (d.point R) = R.word :=
  (d.comparisonToSorted R.realizesWord).sortedChart.words_eq
    (d.comparisonToSorted R.realizesWord).sorted

private def pulled :
    Representation (words ∘ d.point) (S := PlateCategory S) FramedWord.boundaryLabel :=
  (r.reindex d.point).ofIso FramedWord.boundaryLabel
    (fun R => (d.comparisonToSorted R.realizesWord).iso)

private opaque chosenReadout (d : OrderedReadout m r) :
    {j : StrandRepresentation unitDisk S .bare //
      j.toRepresentation = d.pulled.rename _ d.word} :=
  ⟨⟨_⟩, rfl⟩

def matrixReadout (d : OrderedReadout m r) := (chosenReadout d).val

lemma matrix {q : Fin v.n → Manifold.Collars.planeDisk.X}
    (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk v q y)
    (f : (PlateCategory S).cohomology x y) :
    d.matrixReadout.matrix P Q f =
      r.map (i := d.point P.framedWord) (j := d.point Q.framedWord)
        ((d.comparisonToSorted Q).iso.val ⋄ f ⋄ (d.comparisonToSorted P).iso.inv) := by
  unfold matrixReadout StrandRepresentation.matrix
  rw [(chosenReadout d).prop]
  ext i j
  have h := d.pulled.rename_map _ d.word (i := P.framedWord) (j := Q.framedWord) f i j
  erw [show Word.castCol (d.word Q.framedWord) i = i from funext (castCol_at _ _),
       show Word.castCol (d.word P.framedWord) j = j from funext (castCol_at _ _)] at h
  exact h

lemma matrix_transportsBetween (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk w q y)
    (h : TransportsBetween m w p q f) :
    d.matrixReadout.matrix P Q f = 1 := by
  rw [matrix]
  ext i j
  rw [Matrix.one_apply]
  exact d.pathRule (K := d.point P.framedWord) (L := d.point Q.framedWord)
    (e := .refl _) (u := .refl _)
    (((d.comparisonToSorted P).back.trans d.flat h).trans d.flat (d.comparisonToSorted Q).out)
    i j

lemma matrix_permutation {q} (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk v q x)
    (e : Fin w.n ≃ Fin v.n) (pq : q ∘ e = p) (i j) :
    d.matrixReadout.matrix P Q ((PlateCategory S).one x) i j = if j = i ∘ e then 1 else 0 := by
  subst p
  have sg : ∀ i, v.sign (e i) = w.sign i := by
    obtain ⟨a, h, rfl⟩ := FramedPoints.exists_framedPoints P
    obtain ⟨b, rfl, g⟩ := FramedPoints.exists_framedPoints Q
    exact fun i => FramedPoints.reorder g (e i) i (congrFun h i).symm
  rw [matrix, Morita.id_cohomComp]
  have pay := d.pathRule (K := d.point P.framedWord) (L := d.point Q.framedWord)
    (e := .refl _) (u := e)
    ((d.comparisonToSorted P).back.trans d.flat ((d.comparisonToSorted Q).out.reorder d.flat e sg))
    (i ∘ e) j
  erw [show (i ∘ e) ∘ e.symm = i by rw [Function.comp_assoc, e.self_comp_symm, comp_id]] at pay
  simp only [eq_comm (a := j)]
  exact pay

def compatibleReadout (d : OrderedReadout m r) : RespectsMotion unitDisk m where
  toStrandRepresentation := d.matrixReadout
  motion P c h := d.matrix_transportsBetween (P _) (P _) (TransportsBetween.of_motion d.flat P c h)
  permutation := d.matrix_permutation

lemma key {K L : OrderedConfig} (f : (PlateCategory S).cohomology (threadObj S K) (threadObj S L)) :
    d.matrixReadout.matrix (pearl_key K) (pearl_key L) f = r.map f := by
  let K' := d.point (pearl_key K).framedWord
  let L' := d.point (pearl_key L).framedWord
  let R : (PlateCategory S).cohomology (threadObj S L) (threadObj S L') :=
    (d.comparisonToSorted (pearl_key L)).iso.val
  let T : (PlateCategory S).cohomology (threadObj S K') (threadObj S K) :=
    (d.comparisonToSorted (pearl_key K)).iso.inv
  have rout : r.map R = (1 : RepHom (words L) (words L)) := by
    ext i j
    rw [Matrix.one_apply]
    exact d.pathRule (w := words L) (K := L) (L := L') (e := .refl _) (u := .refl _)
      (d.comparisonToSorted (pearl_key L)).out i j
  have tin : r.map T = (1 : RepHom (words K) (words K)) := by
    ext i j
    rw [Matrix.one_apply]
    exact d.pathRule (K := K') (w := words K) (L := K) (e := .refl _) (u := .refl _)
      (d.comparisonToSorted (pearl_key K)).back i j
  rw [matrix]
  change r.map (R ⋄ f ⋄ T) = _
  rw [r.mul, r.mul, rout, tin]
  exact (Matrix.one_mul _).trans (Matrix.mul_one _)

end OrderedReadout

section Change

lemma append_continuous {n k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Fin n → Y} {q : X → Fin k → Y}
    (a : Continuous p) (b : Continuous q) :
    Continuous (fun x => Fin.append (p x) (q x)) := by
  apply continuous_pi
  refine Fin.addCases ?_ ?_
  · intro i; simpa using continuous_pi_iff.mp a i
  · intro i; simpa using continuous_pi_iff.mp b i

@[elab_as_elim] lemma TransportsBetween.motion_induction
    {motive : ∀ (x y : ParallelWire) (_p _q : Fin w.n → Manifold.Collars.planeDisk.X),
      (FramedPath.plateCategory S).cohomHom x y → Prop}
    (step : ∀ (X : I → ParallelWire) (P : I → Fin w.n → Manifold.Collars.planeDisk.X)
      (s : SmoothMotion X) (_Q : ∀ t, RealizesWord unitDisk w (P t) (X t))
      (_C : Continuous P), motive _ _ (P 0) (P 1) (m X s).val)
    (h : TransportsBetween m w p q f) : motive x y p q f := by
  obtain ⟨_, _, ⟨a, rfl, rfl, A⟩, rfl, rfl, rfl, rfl, E⟩ := h
  rw [eq_of_heq E, FramedPath.transport_eq]
  exact step _ _ (FramedPath.wire_smoothMotion ⟨a, rfl, rfl, A⟩) (fun _ => FramedPoints.pearls _)
    (continuous_pi fun i => (A.pt_ct i).domRestrict)

lemma TransportsBetween.join (l : FunctorialTransport m)
    (e : SplitDirectEmbedding unitDisk unitDisk unitDisk)
    (h : TransportsBetween m w p q f) {x' y' : ParallelWire}
      {g : (FramedPath.plateCategory S).cohomHom x' y'}
    {p' q'} (k : TransportsBetween m v p' q' g) :
    TransportsBetween m (w.append v)
      (Fin.append (e.l.base ∘ p) (e.r.base ∘ p'))
      (Fin.append (e.l.base ∘ q) (e.r.base ∘ q'))
      ((S.binaryOp (e.two S .bare)).mapCohomology₂ f g) := by
  refine TransportsBetween.motion_induction (x := x) (y := y) (p := p) (q := q) (f := f) ?_ h
  intro X P s a c
  refine TransportsBetween.motion_induction (x := x') (y := y') (p := p') (q := q') (f := g) ?_ k
  intro Y Q t b d
  let u := e.two S .bare
  have q : SmoothMotion (fun i => u.obj (X i) (Y i)) :=
    (InsertionFamily.const (phasedBinary u)).plot.insert_plot
      (fun i => both (decoratedTangle (X i)) (decoratedTangle (Y i)))
      (by rintro (_|_); exact s; exact t)
  rw [l.two u _ _ s t q]
  exact of_motion l (fun i => (a i).join (b i) e S)
    (append_continuous
      (continuous_pi fun j => e.l.cont.comp (continuous_pi_iff.mp c j))
      (continuous_pi fun j => e.r.cont.comp (continuous_pi_iff.mp d j))) q

inductive StandardFamily :
    (w : SignedWords) → (Fin w.n → Manifold.Collars.planeDisk.X) → ParallelWire → Prop
  | key (k : OrderedConfig) : StandardFamily (words k) k.ord.atIndex (meridianWire k.config)

lemma exhibit (A : SortedChart a) (ha : A.e = .refl _) :
    StandardFamily w a.pt a.wire := by
  have rekey {n : ℕ} {f g : Fin n → Bool} (h : f = g)
      (pt : Fin n → Manifold.Collars.planeDisk.X) (x) :
      StandardFamily (Word.ofSigns ⟨_, f⟩) pt x → StandardFamily (Word.ofSigns ⟨_, g⟩) pt x := by
    cases h; exact id
  have pt : A.key.ord.atIndex = a.pt := by
    change a.pt ∘ A.e = _
    rw [ha]; rfl
  rw [← pt]
  exact rekey (g := w.sign) (show A.key.sign = w.sign by rw [A.sign, ha]; rfl) _ _
    (.key A.key)

lemma passing (l : FunctorialTransport m) (P : RealizesWord unitDisk w p x) :
    ∃ y q, StandardFamily w q y ∧ RealizesWord unitDisk w q y ∧
      (∃ f : (FramedPath.plateCategory S).cohomHom x y, TransportsBetween m w p q f ∧
          Morita.Homogeneous 0 f) ∧
      (∃ f : (FramedPath.plateCategory S).cohomHom y x, TransportsBetween m w q p f ∧
          Morita.Homogeneous 0 f) := by
  obtain ⟨T⟩ := existsSortedComparison l P
  have i : T.sortedChart.key.ord.atIndex = T.framedPoints.pt := by
    change T.framedPoints.pt ∘ T.sortedChart.e = _
    rw [T.sorted]; rfl
  refine ⟨_, _, exhibit T.sortedChart T.sorted, T.framedPoints.pearls, ?_, ?_⟩
  · rw [← i]
    exact ⟨_, T.out, T.iso.degree⟩
  rw [← i]
  exact ⟨_, T.back, T.iso.inv_degree⟩

namespace OrderedReadout
variable {r : KeyReadout S} (d : OrderedReadout m r)

lemma sandwich {p' y' x'} {q q' : Fin v.n → Manifold.Collars.planeDisk.X}
    (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk v q y)
    (P' : RealizesWord unitDisk w p' x') (Q' : RealizesWord unitDisk v q' y')
    {l : (FramedPath.plateCategory S).cohomHom x' x} {r : (FramedPath.plateCategory S).cohomHom y
        y'}
    (a : TransportsBetween m w p' p l) (b : TransportsBetween m v q q' r)
      (f : (FramedPath.plateCategory S).cohomHom x y) :
    d.matrixReadout.matrix P' Q' (r ⋄ f ⋄ l) = d.matrixReadout.matrix P Q f := by
  rw [d.matrixReadout.zoom_mul _ Q, d.matrixReadout.zoom_mul _ P,
    d.matrix_transportsBetween P' P a, d.matrix_transportsBetween Q Q' b,
    Matrix.mul_one, Matrix.one_mul]

variable {u t' : SignedWords} {x' y' : ParallelWire} {p' : Fin u.n → Manifold.Collars.planeDisk.X}
variable (e : SplitDirectEmbedding unitDisk unitDisk unitDisk)

def Displays (d : OrderedReadout m r)
    {q : Fin v.n → Manifold.Collars.planeDisk.X} {q' : Fin t'.n → Manifold.Collars.planeDisk.X}
    (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk v q y)
    (P' : RealizesWord unitDisk u p' x') (Q' : RealizesWord unitDisk t' q' y') : Prop :=
  ∀ f g i j k l,
    d.matrixReadout.matrix (P.join P' e S) (Q.join Q' e S)
      ((S.binaryOp (e.two S .bare)).mapCohomology₂ f g)
      (Fin.append i k) (Fin.append j l) =
    d.matrixReadout.matrix P Q f i j * d.matrixReadout.matrix P' Q' g k l

lemma via_keys
    (h : ∀ k l i j : OrderedConfig,
      d.Displays e (pearl_key k) (pearl_key l) (pearl_key i) (pearl_key j))
    {q : Fin v.n → Manifold.Collars.planeDisk.X} {q' : Fin t'.n → Manifold.Collars.planeDisk.X}
    (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk v q y)
    (P' : RealizesWord unitDisk u p' x') (Q' : RealizesWord unitDisk t' q' y') :
    d.Displays e P Q P' Q' := by
  obtain ⟨_, _, a, A, _, l, hl, gl⟩ := passing d.flat P
  obtain ⟨_, _, b, B, ⟨t, ht, _⟩, _⟩ := passing d.flat Q
  obtain ⟨_, _, a', A', _, l', hl', _⟩ := passing d.flat P'
  obtain ⟨_, _, b', B', ⟨t', ht', gt'⟩, _⟩ := passing d.flat Q'
  have done : d.Displays e A B A' B' := by
    cases a; cases b; cases a'; cases b'
    exact h _ _ _ _
  intro f g i j k m
  have key := done (t ⋄ f ⋄ l) (t' ⋄ g ⋄ l') i j k m
  let U := S.binaryOp (e.two S .bare)
  have interchange : U.mapCohomology₂ t t' ⋄ U.mapCohomology₂ f g ⋄ U.mapCohomology₂ l l' =
      U.mapCohomology₂ (t ⋄ f ⋄ l) (t' ⋄ g ⋄ l') := by
    unfold Morita.QuasiFunctor.mapCohomology₂
    rw [← U.mapCohomology_mul, ← U.mapCohomology_mul, Morita.CohomologyIso.tensor_mul f g l l'
        (.inr gl),
      Morita.CohomologyIso.tensor_mul t t' _ _ (.inl gt')]
  rw [d.sandwich P Q A B hl ht, d.sandwich P' Q' A' B' hl' ht', ← interchange] at key
  erw [d.sandwich (P.join P' e S) (Q.join Q' e S) (A.join A' e S) (B.join B' e S)
    (hl.join d.flat e hl') (ht.join d.flat e ht') (U.mapCohomology₂ f g)] at key
  exact key

end OrderedReadout
end Change

lemma ordered_parallel_cores {k : OrderedConfig} {p}
    (P : RealizesWord unitDisk (words k) p (meridianWire k.config))
    (inc : StrictMono (yc ∘ p)) :
    p = k.ord.atIndex := by
  obtain ⟨a, rfl, ha⟩ := FramedPoints.exists_framedPoints P
  obtain ⟨b, h, hb⟩ := FramedPoints.exists_framedPoints (pearl_key k)
  have e := FramedPoints.thread_eq (ha.trans hb.symm)
  refine eq_of_heq (enum_unique yc inc k.ord.inc (Set.ext fun x => ?_)).2
  rw [← h, ← a.conf_shows, ← b.conf_shows, e]

lemma OrderedReadout.matrix_sorted {r : KeyReadout S} (d : OrderedReadout m r) {q}
    (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk v q y)
    (pi : StrictMono (yc ∘ p)) (qi : StrictMono (yc ∘ q))
    {k l : OrderedConfig} (wk : w = words k) (vl : v = words l)
    (xk : x = threadObj S k) (yl : y = threadObj S l)
    {f : (PlateCategory S).cohomology x y} {g : (PlateCategory S).cohomology (threadObj S k)
        (threadObj S l)} (he : HEq g f)
    (i j) :
    d.matrixReadout.matrix P Q f i j = r.map g (Word.castCol vl i) (Word.castCol wk j) := by
  subst w v x y
  cases he
  obtain rfl := ordered_parallel_cores P pi
  obtain rfl := ordered_parallel_cores Q qi
  exact congrFun (congrFun (d.key _) i) j

def standardPair (e : OrderedPair) : SplitDirectEmbedding unitDisk unitDisk unitDisk :=
  ⟨.straight _ _ e.l, .straight _ _ e.r, e.disjointRanges⟩

lemma toCylinderPlacement_straight (s : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
      Manifold.Collars.planeDisk) :
    (DirectEmbedding.straight unitDisk unitDisk s).toCylinderPlacement = meridianPlacement s := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  obtain ⟨t, rfl⟩ := unitDisk.surjective x
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  rfl

lemma toCylinderPlacement_standardPair (e : OrderedPair) :
    (standardPair e).toCylinderPlacement = meridianPair e.toSplitPlace := by
  simp only [SplitDirectEmbedding.toCylinderPlacement, standardPair, toCylinderPlacement_straight, meridianPair]

lemma standardPair_tile (S : PhasedCategories) (e : OrderedPair) :
    (standardPair e).two S .bare = meridianPairAction S.emptyBoundaryOps e.toSplitPlace := by
  rw [SplitDirectEmbedding.two, toCylinderPlacement_standardPair]; rfl

lemma standardPair_inc (e : OrderedPair) (K L : OrderedConfig) :
    StrictMono (yc ∘ Fin.append
      ((standardPair e).l.base ∘ K.ord.atIndex)
      ((standardPair e).r.base ∘ L.ord.atIndex)) := by
  have via (K : OrderedConfig) (s : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
        Manifold.Collars.planeDisk) (hs : IsAffineDisk s)
      {i j} (lt : i < j) :
      yc (s.f (K.ord.atIndex i)) < yc (s.f (K.ord.atIndex j)) := by
    obtain ⟨c, r, h, u⟩ := hs
    rw [yc, yc, u, u]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (K.ord.inc lt) h) _
  refine fun i j => ?_
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    intro h <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  · exact via K _ e.lo h
  · exact e.order _ _
  · rename_i i j
    change K.ord.n + i.val < j.val at h
    have := j.isLt; omega
  · exact via L _ e.hi (by simpa using h)

variable {T : TangleOperations}

def BinaryCompatibility (J : Juxtaposition T) (r : KeyReadout S) : Prop :=
  ∀ (e : OrderedPair) (a b c d : OrderedConfig)
    (f : (PlateCategory S).cohomology (threadObj S a) (threadObj S b))
      (g : (PlateCategory S).cohomology (threadObj S c) (threadObj S d)),
    ∃ h : (PlateCategory S).cohomology (threadObj S (J.cat e a c)) (threadObj S (J.cat e b d)),
      HEq h ((S.binaryOp (meridianPairAction S.emptyBoundaryOps e.toSplitPlace)).mapCohomology₂ f
          g) ∧
      ∀ i j k l,
      r.map h (Word.castCol (words_cat J e b d) (Fin.append i k))
        (Word.castCol (words_cat J e a c) (Fin.append j l)) =
          r.map f i j * r.map g k l

lemma OrderedReadout.standardPair_display {J : Juxtaposition T} {r : KeyReadout S}
    (d : OrderedReadout m r) (side : BinaryCompatibility J r) (e : OrderedPair)
    {u t : SignedWords} {x' y' : ParallelWire} {q p' q'}
    (P : RealizesWord unitDisk w p x) (Q : RealizesWord unitDisk v q y)
    (P' : RealizesWord unitDisk u p' x') (Q' : RealizesWord unitDisk t q' y') :
    d.Displays (standardPair e) P Q P' Q' := by
  refine d.via_keys (standardPair e) ?_ P Q P' Q'
  have endpt (K L : OrderedConfig) :
      ((standardPair e).two S .bare).obj (meridianWire K.config) (meridianWire L.config) =
        threadObj S (J.cat e K L) := by
    rw [standardPair_tile]; exact threadObj_cat ..
  intro A B C D f g i j k l
  obtain ⟨h, he, hh⟩ := side e A B C D f g
  rw [d.key, d.key]
  refine Eq.trans ?_ (hh i j k l)
  refine d.matrix_sorted _ _ (standardPair_inc e A C) (standardPair_inc e B D)
    (words_cat ..) (words_cat ..) (endpt ..) (endpt ..) ?_ _ _
  rw [standardPair_tile]
  exact he

end Annulus.ParallelCores.FramedConfigurations

end

end OAI.Geometry.ExoticSphere
