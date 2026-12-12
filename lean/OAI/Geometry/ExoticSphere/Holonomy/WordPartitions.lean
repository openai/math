import Mathlib.Data.Sigma.Order
import OAI.Geometry.ExoticSphere.Holonomy.PlacedLabels

/-!
Consecutive blocks in a tuple of disk words describe its concatenation, signs, and splitting into
subconfigurations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Skein.EnhancedSewing AnnularWords Function OAI.CategoryTheory.GroupoidCoefficients

set_option backward.isDefEq.respectTransparency false

structure OrderedBlocks {n : ℕ} (d : Fin n → ℕ) (m : ℕ) where
  index (i : Fin n) : Fin (d i) → Fin m
  strict (i) : StrictMono (index i)
  before {i j : Fin n} : i < j → ∀ a b, index i a < index j b
  covers (t : Fin m) : ∃ i a, index i a = t

namespace OrderedBlocks
variable {n : ℕ} {d : Fin n → ℕ} {m : ℕ} (r : OrderedBlocks d m)

def decode : ((i : Fin n) × Fin (d i)) ≃ Fin m :=
  Equiv.ofBijective (fun x => r.index x.1 x.2) (by
    constructor
    · rintro ⟨i, a⟩ ⟨j, b⟩ (e : r.index _ _ = r.index _ _)
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact ((r.before lt _ _).ne e).elim
      · cases (r.strict _).injective e; rfl
      · exact ((r.before gt _ _).ne e.symm).elim
    · intro t; obtain ⟨i, a, e⟩ := r.covers t
      exact ⟨⟨i, a⟩, e⟩)

lemma decode_symm (i) (a) : r.decode.symm (r.index i a) = ⟨i, a⟩ :=
  r.decode.symm_apply_apply ⟨i, a⟩

def fill {V : Type} (f : ∀ i, Fin (d i) → V) (t : Fin m) : V :=
  Sigma.uncurry f (r.decode.symm t)

lemma fill_pin {V : Type} (f : ∀ i, Fin (d i) → V) (i a) :
    r.fill f (r.index i a) = f i a := by
  rw [fill, decode_symm]; rfl

lemma increasing {V : Type} [LinearOrder V]
    (f : ∀ i, Fin (d i) → V)
    (mono : ∀ i, StrictMono (f i))
    (inc : ∀ {i j}, i < j → ∀ a b, f i a < f j b) :
    StrictMono (r.fill f) := by
  intro u v l
  obtain ⟨i, a, rfl⟩ := r.covers u
  obtain ⟨j, b, rfl⟩ := r.covers v
  rw [fill_pin, fill_pin]
  rcases lt_trichotomy i j with e|rfl|e
  · exact inc e ..
  · exact mono i ((r.strict i).lt_iff_lt.mp l)
  · exact (lt_asymm l (r.before e ..)).elim

def width (d : Fin n → ℕ) :=
  Fintype.card (Σ i, Fin (d i))

include r in
lemma length : m = width d :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr r.decode.symm)

def canonical (d : Fin n → ℕ) : OrderedBlocks d (width d) :=
  let e := (Fintype.orderIsoFinOfCardEq (Lex (Σ i, Fin (d i)))
    (k := width d) (Fintype.card_congr ofLex)).symm
  { index := fun i a => e (toLex ⟨i, a⟩)
    strict := fun i _ _ h => e.strictMono (Sigma.Lex.right _ _ h)
    before := fun h _ _ => e.strictMono (Sigma.Lex.left _ _ h)
    covers := by
      intro t
      obtain ⟨x, rfl⟩ := (toLex.trans e.toEquiv).surjective t
      exact ⟨x.1, x.2, rfl⟩ }

lemma pin_le (s : OrderedBlocks d m) (i a) : r.index i a ≤ s.index i a := by
  have z := (r.increasing s.index s.strict s.before).id_le (r.index i a)
  rwa [id_eq, fill_pin] at z

instance : Subsingleton (OrderedBlocks d m) where
  allEq r s := by
    have e := funext fun i => funext fun a =>
      le_antisymm (r.pin_le s i a) (s.pin_le r i a)
    cases r; cases s; cases e; rfl

lemma sum {V : Type*} [AddCommMonoid V] (f : Fin m → V) :
    ∑ t, f t = ∑ i, ∑ a, f (r.index i a) := by
  rw [← Equiv.sum_comp r.decode f, Fintype.sum_sigma]
  rfl

end OrderedBlocks

namespace DiskWords

variable {h : PhaseMode} (s : DiskWords h)

abbrev w (i : s.Pos) := (s.word i).1

abbrev shape : s.Pos → ℕ := fun i => (s.w i).n

abbrev Tag := s.Pos → Bool

abbrev direct : s.Tag := fun _ => false

def signed (d : s.Tag) (i : s.Pos) (a : Fin (s.shape i)) :=
  d i ^^ (s.w i).sign a

lemma zero_signed (d : s.Tag) (i : s.Pos) (e : h = .lifted) :
    ∑ a, chargeSign (s.signed d i a) = 0 := by
  unfold signed
  have t := (s.w i).balanced e
  unfold Signs.weight at t
  cases d i
  · simpa only [Bool.false_xor] using t
  · have v (b : Bool) : chargeSign (true ^^ b) = -chargeSign b := by cases b <;> decide
    simp_rw [v]
    rw [Finset.sum_neg_distrib, t, neg_zero]

structure WordPattern (d : s.Tag) (w : Word h) extends OrderedBlocks s.shape w.n where
  signs (i a) : w.sign (index i a) = s.signed d i a

abbrev Full (w : Word h) := s.WordPattern s.direct w

abbrev width := OrderedBlocks.width s.shape

abbrev orderedBlocks := OrderedBlocks.canonical s.shape

abbrev text (d : s.Tag) : Word h :=
  ⟨⟨s.width, s.orderedBlocks.fill (s.signed d)⟩, by
    intro e
    unfold Signs.weight
    rw [s.orderedBlocks.sum]
    dsimp only
    simp_rw [OrderedBlocks.fill_pin]
    simp [s.zero_signed d _ e]⟩

def wordPattern (d : s.Tag) : s.WordPattern d (s.text d) :=
  ⟨s.orderedBlocks, s.orderedBlocks.fill_pin (s.signed d)⟩

variable {V W : Type}

structure PlacedWordPattern (d : s.Tag) (loc : s.Pos → V) (x : LabelledWord h V)
    extends s.WordPattern d x.w where
  located (i a) : x.label (index i a) = loc i

def fiber (d : s.Tag) (loc : s.Pos → V) : LabelledWord h V where
  w := s.text d
  label := s.orderedBlocks.fill (fun i _ => loc i)
  balance e g := by
    rw [s.orderedBlocks.sum]
    dsimp only [text]
    simp_rw [OrderedBlocks.fill_pin]
    simp_rw [← Finset.sum_mul, s.zero_signed d _ e]
    simp

def placedWordPattern (d : s.Tag) (loc : s.Pos → V) :
    s.PlacedWordPattern d loc (s.fiber d loc) :=
  ⟨s.wordPattern d, s.orderedBlocks.fill_pin (fun i _ => loc i)⟩

variable {s} {d : s.Tag}

lemma WordPattern.agree {u v} (p : s.WordPattern d u) (q : s.WordPattern d v) : u = v := by
  obtain ⟨⟨n, b⟩, _⟩ := u
  obtain ⟨⟨m, c⟩, _⟩ := v
  cases show n = m from p.length.trans q.length.symm
  obtain ⟨r, h⟩ := p; obtain ⟨r', k⟩ := q
  cases Subsingleton.elim r r'
  cases show b = c from funext fun i => by
    obtain ⟨i, a, rfl⟩ := r.covers i
    exact (h i a).trans (k i a).symm
  rfl

instance (w) : Subsingleton (s.WordPattern d w) where
  allEq := by
    rintro ⟨r, _⟩ ⟨r', _⟩; cases Subsingleton.elim r r'; rfl

variable {l : s.Pos → V} {x : LabelledWord h V}

def PlacedWordPattern.push (p : s.PlacedWordPattern d l x) (f : V → W) :
    s.PlacedWordPattern d (f ∘ l) (x.push f) :=
  ⟨p.toWordPattern, fun i a => congrArg f (p.located i a)⟩

lemma PlacedWordPattern.agree {y} (p : s.PlacedWordPattern d l x) (q : s.PlacedWordPattern d l y) :
    x = y := by
  obtain ⟨w, g, _⟩ := x
  obtain ⟨v, h, _⟩ := y
  obtain ⟨m, mh⟩ := p; obtain ⟨n, nh⟩ := q
  cases m.agree n
  cases Subsingleton.elim m n
  cases show g = h from funext fun i => by
    obtain ⟨i, a, rfl⟩ := m.covers i
    exact (mh i a).trans (nh i a).symm
  rfl

namespace Subsequence

variable {t : DiskWords h} (p : Subsequence s t)

lemma word (i) : s.w (p.index i) = t.w i :=
  congrArg _ (p.words i)

lemma shape_eq (i) : t.shape i = s.shape (p.index i) :=
  congrArg (fun x : Word h => x.n) (p.word i).symm

def slotEquiv (i : t.Pos) : Fin (t.shape i) → Fin (s.shape (p.index i)) :=
  Fin.cast (p.shape_eq i)

lemma bit (i : t.Pos) (a) :
    (s.w (p.index i)).sign (p.slotEquiv i a) = (t.w i).sign a := by
  unfold slotEquiv
  suffices ∀ (u v : Word h) (e : u = v) a, u.sign
      (Fin.cast (congrArg (fun w : Word h => w.n) e.symm) a) = v.sign a
    from this _ _ (p.word i) a
  rintro _ _ rfl; exact fun _ => rfl

lemma slotEquiv_surjective (i : t.Pos) : Surjective (p.slotEquiv i) :=
  fun b => ⟨Fin.cast (p.shape_eq i).symm b, rfl⟩

variable {m n : ℕ} (a : OrderedBlocks s.shape m) (b : OrderedBlocks t.shape n)

def column : Fin n → Fin m :=
  b.fill fun i j => a.index (p.index i) (p.slotEquiv i j)

lemma column_pin (i j) :
    p.column a b (b.index i j) = a.index (p.index i) (p.slotEquiv i j) :=
  b.fill_pin (fun i j => a.index _ (p.slotEquiv i j)) i j

lemma increasing : StrictMono (p.column a b) :=
  b.increasing _
    (fun i _ _ h => a.strict _ (show p.slotEquiv i _ < p.slotEquiv i _ from h))
    (fun h => fun _ _ => a.before (p.mono h) ..)

end Subsequence

variable {t : DiskWords h} {e : t.Tag} {k : t.Pos → W} {y : LabelledWord h W}

def PlacedWordPattern.piece
    (a : s.PlacedWordPattern d l x) (b : t.PlacedWordPattern e k y)
    (p : Subsequence s t) (sign : ∀ i, d (p.index i) = e i)
    (g : V → Option W) (atPos : ∀ i, g (l (p.index i)) = some (k i))
    (live : ∀ j, g (l j) ≠ none → j ∈ Set.range p.index) :
    x.Subword g y where
  pick := p.column a.toOrderedBlocks b.toOrderedBlocks
  strict := p.increasing ..
  orientation u := by
    obtain ⟨i, j, rfl⟩ := b.covers u
    rw [Subsequence.column_pin, a.signs, b.signs, signed, signed, sign, Subsequence.bit]
  loc u := by
    obtain ⟨i, j, rfl⟩ := b.covers u
    rw [Subsequence.column_pin, a.located, b.located, atPos]
  cover v := by
    obtain ⟨i, j, rfl⟩ := a.covers v
    rw [a.located]
    intro hi
    obtain ⟨i, rfl⟩ := live i hi

    obtain ⟨j, rfl⟩ := p.slotEquiv_surjective i j
    exact ⟨b.index i j, p.column_pin ..⟩

def emptyPattern (d : (DiskWords.nil h).Tag) (l : (DiskWords.nil h).Pos → V) :
    (DiskWords.nil h).PlacedWordPattern d l .empty where
  index i := Fin.elim0 i
  strict i := Fin.elim0 i
  before {i} := Fin.elim0 i
  covers t := Fin.elim0 t
  signs i := Fin.elim0 i
  located i := Fin.elim0 i

def singletonPattern (b : nonemptyWord h) (l : (one b).Pos → V) :
    (one b).PlacedWordPattern (one b).direct l (.point b.val (l (0 : Fin 1))) where
  index _ := id
  strict _ := strictMono_id
  before h := (h.ne (Subsingleton.elim (α := Fin 1) ..)).elim
  covers i := ⟨(0 : Fin 1), i, rfl⟩
  signs _ _ := (Bool.false_xor _).symm
  located _ _ := congrArg l (Subsingleton.elim (α := Fin 1) ..)

end DiskWords

namespace DiskWords

variable {h : PhaseMode} {s t u : DiskWords h} {p : Subsequence u s} {q : Subsequence u t}
variable {m n k : ℕ} (a : OrderedBlocks s.shape m) (b : OrderedBlocks t.shape n)
  (c : OrderedBlocks u.shape k)

include a b in
lemma Partition.bijective (f : Partition p q) :
    Bijective (Fin.append (p.column c a) (q.column c b)) := by
  have lt_or_gt (i j) : p.index i < q.index j ∨ q.index j < p.index i :=
    lt_or_gt_of_ne (fun e => by
      have hz : q.index j ∈ Set.range q.index := ⟨_, rfl⟩
      rw [f.compl] at hz
      exact hz ⟨i, e⟩)

  have diff (x y) : p.column c a x ≠ q.column c b y := by
    obtain ⟨i, x, rfl⟩ := a.covers x
    obtain ⟨j, y, rfl⟩ := b.covers y
    rw [Subsequence.column_pin, Subsequence.column_pin]
    exact (lt_or_gt i j).elim (fun h => (c.before h ..).ne)
      (fun h => (c.before h ..).ne')
  constructor
  · intro x y
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro h
    · rw [(p.increasing c a).injective h]
    · exact (diff _ _ h).elim
    · exact (diff _ _ h.symm).elim
    · rw [(q.increasing c b).injective h]
  · intro z
    obtain ⟨i, j, rfl⟩ := c.covers z
    by_cases hi : i ∈ Set.range p.index
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := p.slotEquiv_surjective i j
      exact ⟨Fin.castAdd n (a.index i j), by rw [Fin.append_left, Subsequence.column_pin]⟩
    · obtain ⟨i,rfl⟩ : i ∈ Set.range q.index := by rw [f.compl]; exact hi
      obtain ⟨j, rfl⟩ := q.slotEquiv_surjective i j
      exact ⟨Fin.natAdd m (b.index i j), by rw [Fin.append_right, Subsequence.column_pin]⟩

def Partition.index (f : Partition p q) : Fin (m+n) ≃ Fin k :=
  Equiv.ofBijective _ (f.bijective a b c)

lemma Partition.index_left (f : Partition p q) (i) :
    f.index a b c (Fin.castAdd n i) = p.column c a i :=
  Fin.append_left _ _ _

lemma Partition.index_right (f : Partition p q) (i) :
    f.index a b c (Fin.natAdd m i) = q.column c b i :=
  Fin.append_right _ _ _

def ribs : OrderedBlocks (s.append t).shape (m+n) :=
  have e := (partition s t).index a b (s.append t).orderedBlocks
  have k : m+n = (s.append t).width := by simpa using Fintype.card_congr e
  k.symm ▸ (s.append t).orderedBlocks

lemma index_append (r : OrderedBlocks (s.append t).shape (m+n)) (z) :
    (partition s t).index a b r z = z := by
  let e := (partition s t).index a b r
  have hr (i : Fin s.n) (j : Fin t.n) :
      (inclLeft s t).index i < (DiskWords.inclRight s t).index j :=
    show i.val < s.n+j.val by omega
  have mono : StrictMono e := by
    intro x y
    unfold e
    induction x using Fin.addCases <;> induction y using Fin.addCases <;> intro h <;>
      simp only [Partition.index_left, Partition.index_right]
    · exact Subsequence.increasing _ r a h
    · rename_i x y
      obtain ⟨i, x, rfl⟩ := a.covers x
      obtain ⟨j, y, rfl⟩ := b.covers y
      rw [Subsequence.column_pin, Subsequence.column_pin]
      exact r.before (hr i j) ..
    · rename_i x y
      change m+x.1 < y.1 at h
      omega
    · exact Subsequence.increasing _ r b (Nat.lt_of_add_lt_add_left h)
  have inv : StrictMono e.symm := fun _ _ h => mono.lt_iff_lt.mp (by simpa)
  exact le_antisymm (by simpa using inv.id_le (e z)) (mono.id_le z)

include b in
lemma pin_l (c : OrderedBlocks (s.append t).shape (m+n)) (i j) :
    c.index ((inclLeft s t).index i) ((inclLeft s t).slotEquiv i j) = Fin.castAdd n (a.index i j) :=
  (Subsequence.column_pin ..).symm.trans
    (((partition s t).index_left a b c _).symm.trans (index_append ..))

include a in
lemma pin_r (c : OrderedBlocks (s.append t).shape (m+n)) (i j) :
    c.index ((inclRight s t).index i) ((inclRight s t).slotEquiv i j) =
      Fin.natAdd m (b.index i j) :=
  (Subsequence.column_pin ..).symm.trans
    (((partition s t).index_right a b c _).symm.trans (index_append ..))

@[elab_as_elim]
lemma induction_on_append
    {P : ∀ (i : (s.append t).Pos), Fin ((s.append t).shape i) → Prop}
    (left : ∀ i j, P ((inclLeft s t).index i) ((inclLeft s t).slotEquiv i j))
    (right : ∀ i j, P ((inclRight s t).index i) ((inclRight s t).slotEquiv i j)) :
    ∀ i j, P i j :=
  Fin.addCases
    (fun i j => by obtain ⟨j, rfl⟩ := (inclLeft s t).slotEquiv_surjective i j; exact left i j)
    (fun i j => by obtain ⟨j, rfl⟩ := (inclRight s t).slotEquiv_surjective i j; exact right i j)

variable {V : Type}

def appendPattern {x y : LabelledWord h V} {d : (s.append t).Tag} {loc : (s.append t).Pos → V}
    (a : s.PlacedWordPattern (d ∘ (inclLeft s t).index) (loc ∘ (inclLeft s t).index) x)
    (b : t.PlacedWordPattern (d ∘ (inclRight s t).index) (loc ∘ (inclRight s t).index) y) :
    (s.append t).PlacedWordPattern d loc (x.append y) where
  toOrderedBlocks := ribs a.toOrderedBlocks b.toOrderedBlocks
  signs := induction_on_append
    (fun i j => by
      rw [pin_l a.toOrderedBlocks b.toOrderedBlocks]
      exact (Fin.append_left x.w.sign y.w.sign _).trans
        ((a.signs i j).trans (congrArg _ ((inclLeft s t).bit i j).symm)))
    (fun i j => by
      rw [pin_r a.toOrderedBlocks b.toOrderedBlocks]
      exact (Fin.append_right x.w.sign y.w.sign _).trans
        ((b.signs i j).trans (congrArg _ ((inclRight s t).bit i j).symm)))
  located := induction_on_append
    (fun i j => by
      rw [pin_l a.toOrderedBlocks b.toOrderedBlocks]
      exact (Fin.append_left x.label y.label _).trans (a.located i j))
    (fun i j => by
      rw [pin_r a.toOrderedBlocks b.toOrderedBlocks]
      exact (Fin.append_right x.label y.label _).trans (b.located i j))

end DiskWords

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000
set_option genInjectivity false

attribute [local instance] DGCat.relativeDK
variable {h : PhaseMode}

namespace DiskWords

abbrev clear (s : DiskWords h) {V : Type} := s.fiber s.direct (V := V)

abbrev centroid (s : DiskWords h) (i : s.Pos) :
    SurfaceContexts.slotGroupoids.SumGroupoid (diskTuple h s) :=
  ⟨i, (MappingGroupoid.constantFunctor Topology.Prism.unit disk.surface.X).obj ⟨(0, 0)⟩⟩

abbrev centeredLabels (s : DiskWords h) := s.clear s.centroid

abbrev indexedLabels (s : DiskWords h) := s.clear id

lemma centeredLabels_indexedLabels (s : DiskWords h) :
    s.centeredLabels.push (SurfaceContexts.forgetPaths.app (diskTuple h s)).obj = s.indexedLabels :=
  ((s.placedWordPattern s.direct s.centroid).push (SurfaceContexts.forgetPaths.app _).obj).agree
    (s.placedWordPattern ..)

variable {s t : DiskWords h}

lemma map_centroid (p : Subsequence s t) (i) :
    SurfaceContexts.slotGroupoids.partialTransport p.underlyingMap (s.centroid (p.index i)) =
      some (t.centroid i) :=
  SurfaceContexts.slotGroupoids.partialTransport_some ((p.hits_wire _ _).mpr rfl) _

lemma centeredLabels_subsequence (p : Subsequence s t) :
    s.centeredLabels.part (SurfaceContexts.slotGroupoids.partialTransport p.underlyingMap) =
      t.centeredLabels :=
  ((s.placedWordPattern ..).piece (t.placedWordPattern ..) p (fun _ => rfl)
    _ (map_centroid p) (by
      intro j h
      rw [Ne, SurfaceContexts.slotGroupoids.partialTransport_diskLabel, not_not, p.live_drop] at h
      exact h)).eq

lemma indexedLabels_subsequence (p : Subsequence s t) :
    s.indexedLabels.part (slotMap p.arrow) = t.indexedLabels :=
  ((s.placedWordPattern ..).piece (t.placedWordPattern ..) p (fun _ => rfl)
    _ (fun i => (p.hits_wire _ _).mpr rfl)
    (fun j h' => by
      rw [← p.live_drop]
      cases e : slotMap p.underlyingMap j
      · exact (h' e).elim
      · exact ⟨_, e⟩)).eq

end DiskWords

abbrev markedFramePaths (h : PhaseMode) : MarkedDiagram (diskTuple h) :=
  MarkedDiagram.mk (SurfaceContexts.framePaths h) DiskWords.centeredLabels

abbrev markedDiskSlots (h : PhaseMode) : MarkedDiagram (diskWordContext h) :=
  MarkedDiagram.mk (frameSlots diskAtlas h) DiskWords.indexedLabels

abbrev markedDiskPaths (h : PhaseMode) : MarkedDiagram (diskWordContext h) :=
  (MarkedDiagram.pull (diskWordContext h) (atlasInclusion diskAtlas_decomposable)).obj (markedFramePaths h)

abbrev diskCospan (h : PhaseMode) : ComparisonCospan (markedDiskPaths h) (markedDiskSlots h) where
  apex := MarkedDiagram.mk (frameCospan diskAtlas_decomposable h).apex DiskWords.indexedLabels
  left := MarkedDiagram.arrow (frameCospan diskAtlas_decomposable h).left DiskWords.centeredLabels_indexedLabels
  right := MarkedDiagram.arrow (frameCospan diskAtlas_decomposable h).right (fun _ => rfl)
  right_we := (frameCospan diskAtlas_decomposable h).right_we

def SplitsLabels (M : MarkedDiagram (diskWordContext h)) : Prop :=
  ∀ {s t u : DiskWords h} {p : DiskWords.Subsequence s t} {q : DiskWords.Subsequence s u}
    (c : DiskWords.Partition p q),
    (M.base.split c.arrow).obj (M.label s) = (M.label t, M.label u)

theorem splitsLabels_markedDiskPaths (h) : SplitsLabels (markedDiskPaths h) :=
  fun _ => Prod.ext (DiskWords.centeredLabels_subsequence _)
    (DiskWords.centeredLabels_subsequence _)

theorem splitsLabels_markedDiskSlots (h) : SplitsLabels (markedDiskSlots h) :=
  fun _ => Prod.ext (DiskWords.indexedLabels_subsequence _) (DiskWords.indexedLabels_subsequence _)

section
universe u v
variable {I : Type}
variable {J : Type u} [Category.{v} J] [HasProjections J]

def PreservesVacuum (r : I → J) (i : I) (e : IsEmpty (Slot (r i)))
    {X Y : MarkedDiagram r} (a : DerivedHom X Y) : Prop :=
  (MarkedDiagram.watch r (r i)).TransportsId (MarkedDiagram.projectLabel r i)
    (MarkedDiagram.emptyMark r e) a

variable {r : I → J} {X Y Z : MarkedDiagram r} {i : I} {e : IsEmpty (Slot (r i))}
variable {a : DerivedHom X Y}

lemma preservesVacuum_plain {f : X ⟶ Y} (hf : MarkedDiagram.Plain f) :
    PreservesVacuum r i e (ho f) := by
  apply Evaluation.transportsId_ho _ _ _ f _ (hf i)
  have k := (X.base.unit e).hom_inv_id
  exact congrArg (fun z => z.obj (X.label i)) k.symm

lemma PreservesVacuum.comp {b : DerivedHom Y Z} (h : PreservesVacuum r i e a)
    (k : PreservesVacuum r i e b) :
    PreservesVacuum r i e (a ≫ b) :=
  Evaluation.TransportsId.comp h k

lemma PreservesVacuum.inv [IsIso a] (h : PreservesVacuum r i e a) : PreservesVacuum r i e (inv a) :=
  Evaluation.TransportsId.rev h (IsIso.hom_inv_id _)

end

theorem diskWordContext_nil (h) : IsEmpty (Slot (diskWordContext h (.nil h))) :=
  inferInstanceAs (IsEmpty (Fin 0))

variable {M N T : MarkedDiagram (diskWordContext h)}

structure RespectsSplits (a : DerivedHom M N) : Prop where
  preserves_empty : PreservesVacuum (diskWordContext h) (.nil h) (diskWordContext_nil h) a
  preserves_joins {s t u : DiskWords h} {p : DiskWords.Subsequence s t} {q : DiskWords.Subsequence s u}
    (c : DiskWords.Partition p q) :
    MarkedDiagram.Joined (diskWordContext h) c.arrow (MarkedDiagram.projectLabel _ s) (MarkedDiagram.projectLabel _ t)
      (MarkedDiagram.projectLabel _ u) a

lemma respectsSplits_plain {f : M ⟶ N} (h : SplitsLabels M) (hf : MarkedDiagram.Plain f) :
    RespectsSplits (ho f) where
  preserves_empty := preservesVacuum_plain hf
  preserves_joins c := MarkedDiagram.joined_ho _ c.arrow _ _ _ _ (h c) (hf _) (hf _) (hf _)

variable {a : DerivedHom M N}

lemma RespectsSplits.comp {b : DerivedHom N T} (h : RespectsSplits a) (k : RespectsSplits b) :
    RespectsSplits (a ≫ b) :=
  ⟨h.preserves_empty.comp k.preserves_empty, fun c => (h.preserves_joins c).comp
      (k.preserves_joins c)⟩

lemma RespectsSplits.inv [IsIso a] (h : RespectsSplits a) : RespectsSplits (inv a) :=
  ⟨h.preserves_empty.inv, fun c => (h.preserves_joins c).rev (IsIso.hom_inv_id _)⟩

lemma respectsSplits_diskCospan (h) : RespectsSplits (diskCospan h).send :=
  have := (diskCospan h).right_we.isIso
  (respectsSplits_plain (f := (diskCospan h).left) (splitsLabels_markedDiskPaths h)
      (fun _ => rfl)).comp
    (respectsSplits_plain (f := (diskCospan h).right) (splitsLabels_markedDiskSlots h)
        (fun _ => rfl)).inv

lemma diskCospan_send (h) :
    (MarkedDiagram.derives_forget _).map (diskCospan h).send =
      (frameCospan diskAtlas_decomposable h).send :=
  (ComparisonCospan.send_map ..).symm

end Holonomy

end

end OAI.Geometry.ExoticSphere
