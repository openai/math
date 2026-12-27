module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Echo.Resize

/-!
Grid product lemma: from sums to principal readings and back.
-/

@[expose] public noncomputable section

/-!
Products of finite downsets.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

open scoped Classical
variable {Y : Yard} {A : Pack Y} {s : Finset ℝ} {z w : Tile Y}
variable {D G : Set (Tile Y)} {i : ℝ} {f : ℝ}

/-- Default away from the leaves of this grid. -/
def Here (s : Finset ℝ) (A : Pack Y) (z : Tile Y) : Prop :=
  ∀ i, i ∉ s.erase A.r → z i = Y.last

lemma Prev.refl (s : Finset ℝ) (A : Pack Y) (z : Tile Y) : Prev s A z z :=
  ⟨fun _ => le_rfl, fun _ _ => rfl⟩

lemma Prev.trans {u} (p : Prev s A z w) (q : Prev s A w u) : Prev s A z u :=
  ⟨fun i => (p.le i).trans (q.le i), fun i hi => (p.off i hi).trans (q.off i hi)⟩

lemma Here.prev (h : Here s A z) (p : Prev s A w z) : Here s A w :=
  fun i hi => (p.off i hi).trans (h i hi)

lemma Here.off (h : Here s A z) (h' : Here s A w)
    (hi : i ∉ s.erase A.r) : z i = w i :=
  (h i hi).trans (h' i hi).symm

lemma Here.toPrev (h : Here s A z) (h' : Here s A w)
    (le : ∀ i ∈ s.erase A.r, z i ≤ w i) : Prev s A z w where
  off _ := h.off h'
  le i := if hi : _ then le i hi else (h.off h' hi).le

/-- A finite downset of tuples. -/
structure Low (s : Finset ℝ) (A : Pack Y) (D : Set (Tile Y)) : Prop where
  here : ∀ z ∈ D, Here s A z
  down : ∀ z ∈ D, ∀ w, Prev s A w z → w ∈ D
  fin : D.Finite

/-- For product downsets, specify a finite set of stamps per leaf. -/
abbrev Box (Y : Yard) := ℝ → Finset (Stamp Y)
variable {P Q : Box Y}

/-- The tuples in such a product. -/
def points (s : Finset ℝ) (A : Pack Y) (P : Box Y) : Set (Tile Y) :=
  {z | Here s A z ∧ ∀ i ∈ s.erase A.r, z i ∈ P i}

lemma points_mono (h : P ≤ Q) : points s A P ⊆ points s A Q :=
  fun _ hz => ⟨hz.1, fun i hi => h i (hz.2 i hi)⟩

lemma points_fin : (points s A P).Finite := by
  let f (z : Tile Y) (i : s.erase A.r) := z i
  apply Set.Finite.of_finite_image (f := f)
  · apply (Set.Finite.pi' (fun i : s.erase A.r => (P i).finite_toSet)).subset
    rintro _ ⟨z, hz, rfl⟩ i
    exact hz.2 i i.property
  · intro z hz w hw eq
    apply Tile.ext
    funext i
    by_cases hi : i ∈ s.erase A.r
    · exact congrFun eq ⟨i, hi⟩
    · exact hz.1.off hw.1 hi

/-- Downward closed in each coordinate. -/
def ClosedBox (P : Box Y) := ∀ i, ∀ x ∈ P i, ∀ y, y ≤ x → y ∈ P i

lemma ClosedBox.low (h : ClosedBox P) : Low s A (points s A P) where
  here _ hz := hz.1
  down _ hz _ p := ⟨hz.1.prev p, fun i hi => h i _ (hz.2 i hi) _ (p.le i)⟩
  fin := points_fin

/-- Any finite set of tuples fits in a finite product downset. -/
lemma points_bound (fin : D.Finite) (here : ∀ z ∈ D, Here s A z) :
    ∃ P, ClosedBox P ∧ D ⊆ points s A P := by
  let P i := fin.toFinset.biUnion fun z => Stamp.down (z i)
  refine ⟨P, fun i x hx y le => ?_, fun z hz => ⟨here z hz, fun i _ => ?_⟩⟩
  · obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨z, hz, Stamp.mem_down.mpr (le.trans (Stamp.mem_down.mp h))⟩
  · exact Finset.mem_biUnion.mpr ⟨z, fin.mem_toFinset.mpr hz, Stamp.mem_down.mpr le_rfl⟩

/-!
### Two-maxima reduction
-/

lemma split_options {P : Finset (Stamp Y)}
    (h : ∀ x ∈ P, ∀ y, y ≤ x → y ∈ P) :
    P = ∅ ∨ (∃ x, P = Stamp.down x) ∨
      (∃ x y, Maximal (· ∈ P) x ∧ Maximal (· ∈ P) y ∧ x ≠ y) := by
  obtain hem | hne := P.eq_empty_or_nonempty
  · exact .inl hem
  right
  obtain ⟨x, mx⟩ := Finset.exists_maximal hne
  by_cases le : ∀ y ∈ P, y ≤ x
  · left
    exact ⟨x, Finset.ext fun _ => ⟨fun g => Stamp.mem_down.mpr (le _ g),
      fun g => h x mx.1 _ (Stamp.mem_down.mp g)⟩⟩
  push Not at le
  let Q := P.filter (¬· ≤ x)
  have q : Q.Nonempty := by simpa [Q, Finset.filter_nonempty_iff] using le
  obtain ⟨y, my⟩ := Finset.exists_maximal q
  obtain ⟨hy, ny⟩ := Finset.mem_filter.mp my.1
  exact .inr ⟨x, y, mx, ⟨hy, fun z hz g =>
    my.2 (Finset.mem_filter.mpr ⟨hz, fun h => ny (g.trans h)⟩) g⟩, fun e => ny e.ge⟩

/-- For a product: empty coordinate, all principal, or can split
using two different maxima. -/
lemma ClosedBox.options (h : ClosedBox P) :
    (∃ i ∈ s.erase A.r, P i = ∅) ∨
    (∃ z ∈ points s A P, ∀ i ∈ s.erase A.r, P i = Stamp.down (z i)) ∨
    (∃ i ∈ s.erase A.r,
      ∃ x y, Maximal (· ∈ P i) x ∧ Maximal (· ∈ P i) y ∧ x ≠ y) := by
  by_cases all : ∀ i ∈ s.erase A.r, ∃ x, P i = Stamp.down x
  · let z : Tile Y := ⟨fun i => if hi : _ then (all i hi).choose else Y.last⟩
    have eq i (hi : i ∈ s.erase A.r) : P i = Stamp.down (z i) := by
      simpa [z, hi] using (all i hi).choose_spec
    refine .inr (.inl ⟨z, ⟨fun _ hi => _root_.dite_eq_right hi, fun i hi => ?_⟩, eq⟩)
    rw [eq i hi]
    exact Stamp.mem_down.mpr le_rfl
  push Not at all
  obtain ⟨i, hi, n⟩ := all
  rcases split_options (h i) with g | ⟨x, g⟩ | g
  · exact .inl ⟨i, hi, g⟩
  · exact (n x g).elim
  · exact .inr (.inr ⟨i, hi, g⟩)

/-- Delete one stamp. -/
def trimBox (P : Box Y) (i : ℝ) (x : Stamp Y) : Box Y :=
  Function.update P i ((P i).erase x)

variable {x y : Stamp Y}

lemma trimBox_le : trimBox P i x ≤ P := by
  intro j
  obtain rfl | ne := eq_or_ne j i
  · simpa [trimBox] using Finset.erase_subset x (P j)
  · simp [trimBox, ne]

lemma points_trimBox (hi : i ∈ s.erase A.r) :
    z ∈ points s A (trimBox P i x) ↔ z ∈ points s A P ∧ z i ≠ x := by
  constructor
  · intro h
    refine ⟨points_mono trimBox_le h, ((Finset.mem_erase (s := P i)).mp ?_).1⟩
    simpa [trimBox] using h.2 i hi
  · rintro ⟨h, n⟩
    refine ⟨h.1, fun j hj => ?_⟩
    obtain rfl | ne := eq_or_ne j i
    · simp [trimBox, n, h.2 j hj]
    · simpa [trimBox, ne] using h.2 j hj

lemma ClosedBox.trimBox (h : ClosedBox P) (mx : Maximal (· ∈ P i) x) :
    ClosedBox (trimBox P i x) := by
  intro j
  obtain rfl | ne := eq_or_ne j i
  · simp only [Echo.trimBox, Function.update_self, Finset.mem_erase]
    exact fun z hz y le =>
      ⟨fun eq => hz.1 (mx.eq_of_ge hz.2 (eq.ge.trans le)), h _ z hz.2 y le⟩
  · simpa [Echo.trimBox, ne] using h j

lemma trimBox_max (my : Maximal (· ∈ P i) y) (ne : x ≠ y) :
    Maximal (· ∈ trimBox P i x i) y where
  left := by simp [trimBox, ne.symm, my.1]
  right _ h := my.2 (trimBox_le _ h)

lemma trimBox_comm :
    trimBox (trimBox P i x) i y = trimBox (trimBox P i y) i x := by
  simp [trimBox, Finset.erase_right_comm]

/-- Induction measure to analyze products. -/
def boxSize (s : Finset ℝ) (A : Pack Y) (P : Box Y) :=
  ∑ i ∈ s.erase A.r, (P i).card

lemma trimBox_size (hi : i ∈ s.erase A.r) (hx : x ∈ P i) :
    boxSize s A (trimBox P i x) < boxSize s A P :=
  Finset.sum_lt_sum (fun j _ => Finset.card_le_card (trimBox_le j))
    ⟨i, hi, Finset.card_lt_card (by simpa [trimBox] using Finset.erase_ssubset hx)⟩

/-- A principal window in each coordinate. -/
def pointBox (z : Tile Y) : Box Y :=
  fun i => Stamp.down (z i)

lemma pointBox_closed : ClosedBox (pointBox z) :=
  fun _ _ h _ le => Stamp.mem_down.mpr (le.trans (Stamp.mem_down.mp h))

lemma points_pointBox (h : Here s A z) :
    w ∈ points s A (pointBox z) ↔ Prev s A w z :=
  ⟨fun hw => hw.1.toPrev h (fun i hi => Stamp.mem_down.mp (hw.2 i hi)),
   fun p => ⟨h.prev p, fun i _ => Stamp.mem_down.mpr (p.le i)⟩⟩

end Echo
end BSD.P3.Pocket

/-!
On product downsets, reading all principals is equivalent to reading the sum.
-/

namespace BSD.P3.Pocket
open Stars Real Set Filter
open scoped Topology

open _root_.CategoryTheory CategoryTheory BSD.SharedCat FM
namespace Echo

open scoped Classical
variable {Y : Yard} {A : Pack Y} {s : Finset ℝ} {z w : Tile Y}
variable {D G : Set (Tile Y)} {i : ℝ} {f : ℝ}

/-- Arbitrary increments indexed by the stamp poset. -/
abbrev Dyes (Y : Yard) := ℝ → Stamp Y → Window

/-- The reading shape for a product: windows are sums of increments. -/
def paint (A : Pack Y) (s : Finset ℝ) (c : Dyes Y) (P : Box Y) : Shape :=
  ⟨s, A.r, fun i => ∑ x ∈ P i, c i x⟩

/-- Hypotheses to work with grids of increments. -/
structure Silk (Y : Yard) (f : ℝ) (s : Finset ℝ) (A : Pack Y) (c : Dyes Y) : Prop where
  face : s ⊆ Y.V
  root : A.r ∈ s
  sep : ∀ i ∈ s.erase A.r, ∀ x y, ¬ x ≤ y → ¬ y ≤ x →
    Disjoint (tsupport (c i x)) (tsupport (c i y))
  short : ∀ i ∈ s.erase A.r, ∀ x,
    Shape.Narrow (∑ y ∈ Stamp.down x, c i y) (Y.fielding f).L

variable {P Q : Box Y} {x y : Stamp Y} {c : Dyes Y}

lemma paint_over (le : ∀ i ∈ s.erase A.r, Q i ⊆ P i) :
    (paint A s c P).Over (paint A s c Q).w :=
  fun i hi => Finset.sum_le_sum_of_subset_of_nonneg (le i hi)
    (fun _ _ _ => Window.zero_le _)

lemma trimBox_sum (c : Dyes Y) (hx : x ∈ P i) :
    (∑ z ∈ trimBox P i x i, c i z) + c i x = ∑ z ∈ P i, c i z := by
  simpa [trimBox] using Finset.sum_erase_add _ _ hx

namespace Silk

variable (g : Silk Y f s A c)
include g

lemma live : (Y.fielding f).Live (paint A s c P) := ⟨g.face, g.root⟩

/-- The two-maxima decomposition gives a subdivision square. -/
lemma slit (hi : i ∈ s.erase A.r) (mx : Maximal (· ∈ P i) x)
    (my : Maximal (· ∈ P i) y) (ne : x ≠ y) :
    ∃ r : (paint A s c P).Slit,
      r.L = (paint A s c (trimBox P i x)).w ∧
      r.R = (paint A s c (trimBox P i y)).w ∧
      r.M = (paint A s c (trimBox (trimBox P i x) i y)).w := by
  let b := ∑ z ∈ trimBox (trimBox P i x) i y i, c i z
  have l : b + c i y = ∑ z ∈ trimBox P i x i, c i z :=
    trimBox_sum c (trimBox_max my ne).1
  have r : b + c i x = ∑ z ∈ trimBox P i y i, c i z := by
    unfold b
    rw [trimBox_comm, trimBox_sum c (trimBox_max mx ne.symm).1]
  refine ⟨⟨i, hi, b, c i y, c i x, by rw [l, trimBox_sum c mx.1]; rfl,
    g.sep i hi y x (fun h => ne (my.eq_of_ge mx.1 h))
      (fun h => ne.symm (mx.eq_of_ge my.1 h))⟩, ?_, ?_, ?_⟩
  · funext j
    obtain rfl | ne := eq_or_ne j i
    · simpa [Shape.Slit.L, paint] using l
    · simp [Shape.Slit.L, paint, trimBox, ne]
  · funext j
    obtain rfl | ne := eq_or_ne j i
    · simpa [Shape.Slit.R, paint] using r
    · simp [Shape.Slit.R, paint, trimBox, ne]
  · funext j
    obtain rfl | ne := eq_or_ne j i
    · simp [Shape.Slit.M, paint, b]
    · simp [Shape.Slit.M, paint, trimBox, ne]

end Silk

variable {C : Type*} [Category* C] [Abelian C] [PartialLength C]
variable {a : Arena C (Y.fielding f)}

variable {u v : a.E s}

/-!
### Assignments
-/

/-- Agree at full depth on reading this product. -/
def matchBox (a : Arena C (Y.fielding f)) (A : Pack Y) (c : Dyes Y)
    (P : Box Y) (u v : a.E s) : Prop :=
  a.read (paint A s c P) ⊤ u = a.read (paint A s c P) ⊤ v

/-- A family of representatives giving compatible principal readings. -/
def Coherent (a : Arena C (Y.fielding f)) (A : Pack Y) (c : Dyes Y)
    (D : Set (Tile Y)) (p : Tile Y → a.E s) : Prop :=
  ∀ z ∈ D, ∀ w, Prev s A w z → matchBox a A c (pointBox w) (p z) (p w)

/-- A representative for the whole family. -/
def Matches (a : Arena C (Y.fielding f)) (A : Pack Y) (c : Dyes Y)
    (D : Set (Tile Y)) (u : a.E s) (p : Tile Y → a.E s) : Prop :=
  ∀ z ∈ D, matchBox a A c (pointBox z) u (p z)

variable {p : Tile Y → a.E s}

lemma Coherent.mono (h : Coherent a A c D p) (le : G ⊆ D) : Coherent a A c G p :=
  fun _ hz => h _ (le hz)

lemma Matches.mono (h : Matches a A c D u p) (le : G ⊆ D) : Matches a A c G u p :=
  fun _ hz => h _ (le hz)

lemma matchBox.trans {w} (h : matchBox a A c P u v) (j : matchBox a A c P v w) :
    matchBox a A c P u w := Eq.trans h j

lemma matchBox.symm (h : matchBox a A c P u v) : matchBox a A c P v u := Eq.symm h

variable (g : Silk Y f s A c)
include g

lemma matchBox.mono (h : matchBox a A c P u v)
    (le : ∀ i ∈ s.erase A.r, Q i ⊆ P i) :
    matchBox a A c Q u v :=
  Arena.read_over g.live (paint_over le) h

lemma matchBox.point (h : matchBox a A c P u v)
    (cl : ClosedBox P) (hz : z ∈ points s A P) :
    matchBox a A c (pointBox z) u v :=
  h.mono g (fun i hi _ hm => cl i _ (hz.2 i hi) _ (Stamp.mem_down.mp hm))

lemma matchBox.prev (h : matchBox a A c (pointBox z) u v) (pr : Prev s A w z) :
    matchBox a A c (pointBox w) u v :=
  h.mono g (fun i _ _ hm => Stamp.mem_down.mpr ((Stamp.mem_down.mp hm).trans (pr.le i)))

namespace Silk

/-- Principals detect on a product. -/
lemma detect (cl : ClosedBox P)
    (h : ∀ z ∈ points s A P, matchBox a A c (pointBox z) u v) :
    matchBox a A c P u v := by
  induction n : boxSize s A P using Nat.strong_induction_on generalizing P with
  | h n ih =>
    rcases cl.options (s := s) (A := A) with ⟨i, hi, e⟩ | ⟨z, hz, eq⟩ | ⟨i, hi, x, y, mx, my, ne⟩
    · apply Arena.read_empty g.live
      exact fun _ t => by simpa [paint, e] using t i hi
    · exact (h z hz).mono g (fun i hi => (eq i hi).le)
    · obtain ⟨r, l, b, -⟩ := g.slit hi mx my ne
      have go (k) (m : Maximal (· ∈ P i) k) : matchBox a A c (trimBox P i k) u v :=
        ih _ (n ▸ trimBox_size hi m.1) (cl.trimBox m)
          (fun _ hw => h _ (points_mono trimBox_le hw)) rfl
      exact Arena.read_split g.live r (by rw [l]; exact go x mx) (by rw [b]; exact go y my)

/-- Any compatible assignment of principal readings on a product comes
from a single reading (with ambient lift). -/
lemma product (cl : ClosedBox P) (q : Coherent a A c (points s A P) p) :
    ∃ u, Matches a A c (points s A P) u p := by
  induction e : boxSize s A P using Nat.strong_induction_on generalizing P with
  | h n ih =>
    rcases cl.options (s := s) (A := A) with ⟨i, hi, en⟩ | ⟨z, hz, eq⟩ | ⟨i, hi, x, y, mx, my, ne⟩
    · exact ⟨0, fun _ hz => by simpa [en] using hz.2 i hi⟩
    · refine ⟨p z, fun w hw => q z hz w (hw.1.toPrev hz.1 (fun i hi => ?_))⟩
      simpa [eq i hi, Stamp.mem_down] using hw.2 i hi
    · have go (k) (m : Maximal (· ∈ P i) k) :
          ∃ u, Matches a A c (points s A (trimBox P i k)) u p :=
        ih _ (e ▸ trimBox_size hi m.1) (cl.trimBox m)
          (q.mono (points_mono trimBox_le)) rfl
      obtain ⟨u, hu⟩ := go x mx
      obtain ⟨v, hv⟩ := go y my
      have eq : matchBox a A c (trimBox (trimBox P i x) i y) u v := by
        refine g.detect ((cl.trimBox mx).trimBox (trimBox_max my ne))
          (fun z hz => (hu z (points_mono trimBox_le hz)).trans (hv z ?_).symm)
        rw [trimBox_comm] at hz
        exact points_mono trimBox_le hz
      obtain ⟨r, l, b, m⟩ := g.slit hi mx my ne
      obtain ⟨w, hl, hb⟩ := Arena.paste_split g.live r (x := u) (y := v)
        (by rw [m]; exact eq)
      rw [l] at hl
      rw [b] at hb
      refine ⟨w, fun z hz => ?_⟩
      by_cases n : z i ≠ x
      · have h := (points_trimBox hi).mpr ⟨hz, n⟩
        exact (matchBox.point g hl (cl.trimBox mx) h).trans (hu z h)
      · have h := (points_trimBox hi).mpr ⟨hz, (not_not.mp n).trans_ne ne⟩
        exact (matchBox.point g hb (cl.trimBox my) h).trans (hv z h)

end Silk
end Echo
end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
