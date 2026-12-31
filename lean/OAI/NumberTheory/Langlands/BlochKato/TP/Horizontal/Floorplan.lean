module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Tube
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Defect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Arithmetic

/-!
# Laying out the rooms
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Filter Y

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {I : ℕ → Type}

/-- Rectangle represented by costs. -/
def Tiles (d : HD I K) (f : ∀ n, I n → Costs K) : Prop :=
  Draw d (fun n i => rect (f n i).1)

/-- Floorplan for a horizontal interpolation.
The phantom parameter is K. -/
structure Floorplan (_K : Type) (I : ℕ → Type) where
  S : Finset (Place ℚ)
  x : ℕ
  y : ℕ
  H : HB I
  A : HB I
  B : HB I
  M : ℝ

def postage (S : Finset (Place ℚ)) (r : ℝ) : Pole K :=
  Pole.pin K (∑ v ∈ S, r • Pin.base v)

lemma postage_width (S : Finset (Place ℚ)) (r : ℝ) :
    Pole.width (postage (K := K) S r) = S.card * r := by simp [postage]

lemma postage_nonneg (S : Finset (Place ℚ)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ postage (K := K) S r := by
  unfold postage
  rw [Pole.pin_nonneg]
  refine Finset.sum_nonneg ?_
  intro v _ x
  exact mul_nonneg hr (Pin.base_nonneg v x)

namespace Tiles

variable {d e : HD I K} {f g : ∀ n, I n → Costs K}

lemma add (h : Tiles d f) (k : Tiles e g) : Tiles (d + e) (fun n i => f n i + g n i) := by
  unfold Tiles at *
  simp only [Prod.fst_add, map_add]
  exact h.add k

lemma sub (h : Tiles d f) (k : Tiles e g) : Tiles (d - e) (fun n i => f n i - g n i) := by
  unfold Tiles at *
  simp only [Prod.fst_sub, map_sub]
  exact h.sub k

lemma le (h : Tiles d f) (k : Tiles e g)
    (le : ∀ᶠ n in uf.f, ∀ i, f n i ≤ g n i) : d ≤ e :=
  (Draw.le h k).mpr (le.mono fun _ hn i => ⟨(hn i).1,le_rfl⟩)

variable {h : HB I} {r : RowSeq I ℝ}

lemma sealant (S : Finset (Place ℚ)) (x : ℕ) (u : Draw h r) :
    Tiles (K := K) (Horizontal.badge S x h) (fun n i => Pad.poi x (postage S (r n i))) :=
  (u.stamp S).mark x

lemma thumb (x : ℕ) (v : Place ℚ) (u : Draw h r) :
    Tiles (pun x v h) (fun n i => r n i • tack K x v) := by
  simp only [← Y.poi_badge, Y.badge, ← map_smul]
  exact (u.tag (fun _ _ => v)).mark x

end Tiles

namespace Floorplan

variable (p : Floorplan K I)

abbrev base : HD I K := bank p.S p.x p.y p.H

def room (v : Place ℚ) : HD I K :=
  p.base + pun p.x (berth v) (4*p.A) + pun p.y (berth v) (p.B + 4*HB.const I p.M)

abbrev markAt (v : Place ℚ) : HD I K := pun p.x v p.A

abbrev fee : HD I K := Horizontal.badge p.S p.x (HB.natScale^4)

def row (n) (i : I n) : Tube K where
  x := p.x
  y := p.y
  P := postage p.S (reps p.H n i)
  α := reps p.A n i
  β := reps p.B n i
  M := p.M
  fee := Pad.poi p.x (postage p.S ((n:ℝ)^4))

lemma base_tiles : Tiles p.base (fun n i => (p.row n i).bank) :=
  (Tiles.sealant p.S p.x (draw p.H)).add (Tiles.sealant p.S p.y (draw p.H))

lemma fee_tiles : Tiles p.fee (fun n i => (p.row n i).fee) :=
  Tiles.sealant p.S p.x (HB.draw_natScale.pow 4)

lemma mark_tiles (v) : Tiles (p.markAt v) (fun n i => (p.row n i).pin v) :=
  Tiles.thumb p.x v (draw p.A)

lemma room_tiles (v) : Tiles (p.room v) (fun n i => (p.row n i).branch v) := by
  have four : Draw (4:HB I) (fun _ _ => 4) := HB.draw_natCast 4
  exact (p.base_tiles.add (Tiles.thumb _ _ (four.mul (draw _)))).add
    (Tiles.thumb _ _ ((draw _).add (four.mul (HB.draw_const _))))

structure Safe : Prop where
  A : 1 ≤ p.A
  B : 1 ≤ p.B
  H : 1 ≤ p.H
  M : 0 ≤ p.M
  ne : p.x ≠ p.y

variable {p}

lemma Safe.row (h : p.Safe) : ∀ᶠ n in uf.f, ∀ i, (p.row n i).Adequate := by
  filter_upwards [(HB.draw_one.le (draw _)).mp h.H,
    (HB.draw_one.le (draw _)).mp h.A, (HB.draw_one.le (draw _)).mp h.B]
    with n ht ha hb i
  exact ⟨h.ne, postage_nonneg p.S (zero_le_one.trans (ht i)),
    Pad.poi_nonneg.mpr (postage_nonneg p.S (by positivity)), ha i, hb i, h.M⟩

open scoped Slices in
lemma Safe.branch (h : p.Safe) (v) :
    Branch berth p.x p.y p.A p.B p.base v (p.room v) := by
  refine ⟨_, _, ?_, ?_, rfl⟩
  · ultra [h.A] with n hn i; linarith [hn i]
  · ultra with n i; linarith [h.M]

lemma Safe.perch_x (h : p.Safe) (v) : perch p.x berth v p.A ≤ p.room v :=
  (Tiles.thumb p.x (berth v) ((draw _).sub HB.draw_one)).le (p.room_tiles v)
    (h.row.mono fun _ hn i => (hn i).x_le v)

lemma Safe.perch_y (h : p.Safe) (v) : perch p.y berth v p.B ≤ p.room v :=
  (Tiles.thumb p.y (berth v) ((draw _).sub HB.draw_one)).le (p.room_tiles v)
    (h.row.mono fun _ hn i => (hn i).y_le v)

end Floorplan

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
