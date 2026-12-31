module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StationAPI
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# P1 stabilization:slots
Elementary inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary

open MeasureTheory.Langlands Langlands

open Set Filter _root_.MeasureTheory Langlands.TimeGroup Multiplicative
open scoped Topology NNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Bounded interval (including empty and singleton). -/
@[ext]
structure Arc where
  set : Set ℝ
  interval : OrdConnected set
  bounded : IsCompact (closure set)

variable (G) in
/-- Borel Jordan label patch. -/
@[ext]
structure Patch where
  set : Set G
  jordan : JordanSet (haarProb G) set

instance : Top (Patch G) := ⟨⟨univ, .univ⟩⟩
instance : Compl (Patch G) := ⟨fun C =>
  ⟨C.setᶜ, by simpa [sdiff_eq] using JordanSet.univ.sdiff C.jordan⟩⟩

def rect (J : Arc) (C : Patch G) : Set (TimeGroup G) :=
  (toAdd ⁻¹' J.set) ×ˢ C.set

def strip (J : Arc) (C : Patch G) (a : ℝ≥0) : Profile G :=
  Profile.strip (s := rect J C)
    (MeasurableSet.prod J.interval.measurableSet C.jordan.measurableSet)
    (by rw [rect, closure_prod_eq]; exact J.bounded.prod C.jordan.isCompact_closure) a

def Narrow (δ : ℝ) (J : Arc) : Prop :=
  ∀ x ∈ J.set, ∀ y ∈ J.set, y - x < δ

variable (G) in
/-- View a scalar profile on all labels. -/
def inflate (f : MP Unit ι) : MP G ι :=
  f.mapRange (fun g => g.pull 1) rfl

variable (G ι) in
/-- Elementary slot hypotheses on one wire: scalar MDS, and prescriptions
on Jordan label patches over sufficiently narrow bounded intervals.
-/
structure Wire (S : RankPP Mat) (d : ℝ) where
  scalar : MP Unit ι → S.pred Mat.one
  scalar_sup (f g) : scalar (f ⊔ g) = scalar f ⊔ scalar g
  scalar_len (f) : d * S.len (scalar f) = min d f.mass
  allows : ι → Arc → ℝ≥0 → Prop
  narrow (A : ℝ≥0) : ∃ δ : ℝ, 0 < δ ∧ ∀ i J, Narrow δ J → ∀ a ≤ A, allows i J a
  /-- Only used when allowed. -/
  X : ι → Arc → Patch G → ℝ≥0 → S.pred Mat.one
  full {i J a} (h : allows i J a) :
    X i J ⊤ a = scalar (.single i (strip J ⊤ a))
  len {i J a} (h : allows i J a) (C) : d * S.len (X i J C a) = (strip J C a).mass
  nest_arc {i J K a} (h : allows i J a) (k : allows i K a)
    (sub : J.set ⊆ K.set) (C) : X i J C a ≤ X i K C a
  nest_patch {i J a} (h : allows i J a) {C D : Patch G}
    (sub : C.set ⊆ D.set) : X i J C a ≤ X i J D a
  nest_age {i J a b} (h : allows i J a) (k : allows i J b)
    (le : a ≤ b) (C) : X i J C a ≤ X i J C b
  cover {i J a} (h : allows i J a) (C) : X i J C a ⊔ X i J Cᶜ a = X i J ⊤ a

theorem coords (c : Cell G) : ∃ J : Arc, ∃ C : Patch G, c.set = rect J C := by
  obtain ⟨a, b, s, _, hs, e⟩ := c.rect
  exact ⟨⟨Ioo a b, ordConnected_Ioo, jordanSet_Ioo.isCompact_closure⟩, ⟨s, hs⟩, e⟩

def arc (c : Cell G) := (coords c).choose
def patch (c : Cell G) := (coords c).choose_spec.choose
theorem rect_eq (c : Cell G) : rect (arc c) (patch c) = c.set :=
  (coords c).choose_spec.choose_spec.symm

/-- Abbreviation: elementary slot on an open cell (only used when allowed). -/
def Wire.cell {S : RankPP Mat} {d : ℝ} (W : Wire G ι S d) (i : ι) (c : Cell G) (a : ℝ) :=
  W.X i (arc c) (patch c) a.toNNReal

variable [LinearOrder ι]

variable (G ι) in
/-- Elementary stabilization input. -/
structure Input (K : WordKit) extends StationBase G ι K where
  wire (n : ℕ) : Wire G ι (K.sys (stationWord n)) (stationSize n)
  complete (n) : CompleteSpace ((K.sys (stationWord n)).pred Mat.one)
  semicontinuous (j n) : LowerSemicontinuous
    (fun p : (K.sys (stationWord n)).pred Mat.one => gauge j (stationWord n) p)
  available {n A c} (g : good n A c) (i : ι) {a : ℝ≥0} (h : ↑a ≤ A) :
    (wire n).allows i (arc c) a
  fresh (n) {i j : ι} (h : i < j) {J a} (ha : (wire n).allows i J a) (C) :
    gauge j (stationWord n) ((wire n).X i J C a) = 0
  early {i j : ι} (h : i < j) (n : ℕ) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : good n a s.cell) (gt : good n a t.cell)
      (c : Cell G) {d : ℝ} (hd : 0 < d) (hm : MatchEarly s t c d) :
    (horizon j i c d (stationWord n)).sp ((wire n).cell i s.cell s.age) ≤
      (horizon j i c d (stationWord n)).sp ((wire n).cell j t.cell t.age)
  late {i j : ι} (h : i < j) (n : ℕ) (s t : Strip G) {a : ℝ}
      (hs : s.age ≤ a) (ht : t.age ≤ a) (gs : good n a s.cell) (gt : good n a t.cell)
      (c : Cell G) {d : ℝ} (hd : 0 < d) (hm : MatchLate s t c d) :
    (horizon j i c d (stationWord n)).sp ((wire n).cell j s.cell s.age) ≤
      (horizon j i c d (stationWord n)).sp ((wire n).cell i t.cell t.age)
  weak (n : ℕ) (c : Cell G) (hc : good n 1 c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ p, stationSize n * dist ((wire n).cell j c a) p ≤ a * ε ∧
        gauge j (stationWord n) p ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)

/-- Station faithfully extending the input data. -/
structure Expansion {K : WordKit} (I : Input G ι K) (A : Station G ι K) : Prop where
  raw : A.toStationBase = I.toStationBase
  scalar (n) (f) : A.slot n (inflate G f) = (I.wire n).scalar f
  strip (n) {i J a} (h : (I.wire n).allows i J a) (C) :
    A.slot n (.single i (strip J C a)) = (I.wire n).X i J C a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary

