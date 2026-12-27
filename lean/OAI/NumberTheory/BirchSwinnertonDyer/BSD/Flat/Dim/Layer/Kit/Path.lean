module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Material

/-!
## Path network

Here we describe the objects for a single tile and a single path.
Proof files use them for:
* Batch (tile then path) — the path *cuts* the direction wires
  at every tile, routing them instead through demands of stage two.
* Pricing — whole path kernel.
* Hardware — endpoint computations in that kernel.

State bits of path are independent and unrestricted. State consists
of supply lanes (both stages), plus one more set of lanes on directions
for the extra words when we cut. Each state word has an owning column.
-/

set_option synthInstance.maxSize 4096

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
noncomputable section

open Motif BSD.H
open Fintype (card)

variable (s : Kit)

/-- Slot set for catalyst cable of one stage, endpoint and axis. -/
abbrev Pin := Fin (s.r*s.p)

/-- Endpoint pins: data, catalyst rails (both stages). -/
abbrev Endpoint := BitVec s.p × (Bool → Rail s.k s.Pin)

/-- Pins for a tile. -/
abbrev Pair := Bool → s.Endpoint

/-- Pins for a path. -/
abbrev Boundary := s.Phase → s.Pair

/-- Catalyst match condition in a stage. -/
def SameCat (h : Bool) (x : s.Pair) : Prop :=
  ∀ b i, (x b).2 h i false = (x b).2 h i true

def DataOk (x : s.Pair) : Prop :=
  (x false).1 = (x true).1

/-- Tile matches data and catalysts. -/
def ideal (x : s.Pair) :=
  test (s.DataOk x ∧ ∀ h, s.SameCat h x)

def endpointFmt : Format (Plane s.k) s.Endpoint :=
  (Format.leg 0 _).prod (Format.pi fun _ ↦ railFmt _ _ s.M)

def boundaryFmt : Format (Plane s.k) s.Boundary :=
  Format.pi fun _ ↦ Format.pi fun _ ↦ s.endpointFmt

theorem endpointFmt_agrees (p) (x y : s.Endpoint) :
    s.endpointFmt.agrees p x y ↔
      (0 = p → x.1 = y.1) ∧
      ∀ h i b, ray s.M i b = p → x.2 h i b = y.2 h i b := by simp [endpointFmt]

theorem boundaryFmt_agrees (p) (x y : s.Boundary) :
    s.boundaryFmt.agrees p x y ↔
      ∀ j b, s.endpointFmt.agrees p (x j b) (y j b) := by simp [boundaryFmt]

/-! Padding to cables -/

theorem data_length : pop (s.band s.e) = s.p :=
  (s.pop_band (by lane_cost s)).trans s.reps_eq

theorem cat_length : pop (s.band (s.F.r*s.e)) = s.r*s.p := by
  rw [s.pop_band (by lane_cost s), mul_left_comm, s.reps_eq,s.copies_eq]

def place {m : s.Word} {n} (h : pop m = n) : Fin n ↪ s.Z :=
  (Fintype.equivFinOfCardEq ((card_active m).trans h)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

theorem scatter_canon {m : s.Word} {n} (h : pop m = n) (x) :
    Canon m (scatter (s.place h) x) := by
  intro z hz
  by_cases mem : z ∈ Set.range (s.place h)
  · obtain ⟨i,rfl⟩ := mem
    exact ((Fintype.equivFinOfCardEq ((card_active m).trans h)).symm i).property
  · rw [scatter_out _ _ mem] at hz
    cases hz

def putData (w) := scatter (s.place s.data_length) (vecBits s.p w)
def putCat (w) := scatter (s.place s.cat_length) w

theorem wiredData : Wired s.putData := (wired_scatter _).comp (wired_vecBits _)
theorem wiredCat : Wired s.putCat := wired_scatter _

theorem tied_data (x : Bool → BitVec s.p) :
    Tied (s.band s.e) (fun b ↦ s.putData (x b)) ↔ x false = x true :=
  ⟨fun h ↦ (vecBits _).injective (scatter_injective _ h.1),
   fun h ↦ ⟨congrArg s.putData h, s.scatter_canon _ _⟩⟩

theorem tied_cat (x : Bool → s.Pin → Bool) :
    Tied (s.band (s.F.r*s.e)) (fun b ↦ s.putCat (x b)) ↔ x false = x true :=
  ⟨fun h ↦ scatter_injective _ h.1,
   fun h ↦ ⟨congrArg s.putCat h, s.scatter_canon _ _⟩⟩

/-- Demand catalyst. -/
def catPort (h : Bool) (x : s.Pair) (c : CatIdx s.k) (b : Bool) : s.Word :=
  s.putCat ((x c.1).2 h c.2 b)

theorem cat_ties (h) (x : s.Pair) :
    (∀ c, Tied (s.band (s.F.r*s.e)) (s.catPort h x c)) ↔ s.SameCat h x := by
  rw [Prod.forall]
  exact forall_congr' fun b ↦ forall_congr' fun i ↦ s.tied_cat ((x b).2 h i)

/-- Tile demand ports. -/
def tilePins (x : s.Pair) : s.Pins₁
  | .inl c => s.catPort false x c
  | .inr _ => fun b ↦ s.putData (x b).1

/-! State -/

/-- Cut wires carry independent words at both ends. Store left word
in stage one supply slots, right word in extra slots. -/
abbrev FirstIx := Supply₁ s.k ⊕ Dir s.k

/-- Other state: words for stage two supply. -/
abbrev SecondIx := Link s.k ⊕ Level s.k

abbrev CellIx := s.FirstIx ⊕ s.SecondIx

abbrev Early := s.FirstIx → s.Word

abbrev State := s.Phase → s.CellIx → s.Word

def early (z : s.State) (j : s.Phase) : s.Early := fun i ↦ z j (.inl i)

def dirIndex (d : Dir s.k) : Bool → s.FirstIx
  | false => .inl (.inr d)
  | true => .inr d

/-- Stage one supply pins. -/
def cut (u : s.Early) : Ports s.Z (Supply₁ s.k)
  | .inl e, _ => u (.inl (.inl e))
  | .inr d, b => u (s.dirIndex d b)

/-- Stage two supply pins use these words. -/
def other (z : s.State) (i : Supply₂ s.k s.F.L) := z i.1 (.inr i.2)

/-- State word location, at its own phase. -/
def owner : s.CellIx → Party₁ s.k
  | .inl (.inl e) => sup₁ e false
  | .inl (.inr d) => dirLoc d true
  | .inr (.inl e) => linkLoc e false
  | .inr (.inr x) => (true, x)

theorem owner_dir (d b) : s.owner (.inl (s.dirIndex d b)) = dirLoc d b := by cases b <;> rfl

theorem owner_second (i : Supply₂ s.k s.F.L) :
    sup₂ i false = (i.1, s.owner (.inr i.2)) := by rcases i with ⟨_,_|_⟩ <;> rfl

/-! Exchanges along tiles and joins -/

def along (x : Level s.k) : Bool → s.CellIx
  | false => .inl (.inl (.inl (.inr x)))
  | true => .inr (.inl (.inr x))

def next (x : Level s.k) : s.CellIx :=
  .inr (.inr x)

theorem owner_along (x b) : s.owner (s.along x b) = (false,x) := by cases b <;> rfl

theorem owner_next (x) : s.owner (s.next x) = (true,x) := rfl

abbrev JoinIx := Level s.k × s.Z
abbrev TileIx := Bool × s.JoinIx

def tileSend (z : s.State) (j) (i : s.TileIx) :=
  z j (s.along i.2.1 i.1) i.2.2

def joinSend (z : s.State) (j) (i : s.JoinIx) :=
  z j (s.next i.1) i.2

theorem joinCap : card s.JoinIx ≤ s.lanes*s.v := by
  unfold JoinIx; rw [Fintype.card_prod]; lane_cost s

theorem tileCap : card s.TileIx ≤ s.lanes*s.v := by
  unfold TileIx JoinIx; rw [Fintype.card_prod,Fintype.card_prod]; lane_cost s

theorem firstCount : card s.FirstIx ≤ s.B^10 := by
  unfold FirstIx
  rw [Fintype.card_sum]
  lane_cost s

theorem cellCount : card s.CellIx ≤ s.B^12 := by
  simp [CellIx,FirstIx,SecondIx,Supply₁,Link,Vert,Dir]
  kit_bounds s

theorem earlyThin : Thin (s.B^20*s.p) s.Early :=
  (thinArr _ s.thinWord).mono (by lane_cost s [s.firstCount])

theorem endpointThin : Thin s.wide s.Endpoint := by
  have c : card s.Pin = s.r*s.p := Fintype.card_fin _
  exact ((Thin.bitVec _).prod (thinArr Bool (thin_rail _ _))).mono (by lane_cost s [c])

abbrev Labels := s.Phase → s.Label

namespace Material

variable {s : Kit} (m : s.Material)

/-- Tile term, without scaling; includes stage two fresh catalyst wires. -/
def stem (l : s.Label) (x : s.Pair) :=
  test (s.SameCat true x) * (m.one l).eval (s.tilePins x)

/-- Admissible path: uniform profile covers all tiles. -/
def FitsPath (c : s.Color) (μ : s.Labels) : Prop :=
  ∀ j, c = none ∨ c = some (m.key (μ j))

/-- The cable carrying a cut direction: change padding from
stage one supply to stage two demand. -/
def carry (c) (j) (l) (d : Dir s.k) (w : s.Word) :=
  shift ((m.one l).mask (.inr d)) (s.m₂ c (j,.inr d)) w

/-- Stage two demands. -/
def pathPins (c : s.Color) (μ : s.Labels) (x : s.Boundary) (u : s.Phase → s.Early) :
    s.Pins₂
  | (j,.inl k) => s.catPort true (x j) k
  | (j,.inr d) => fun b ↦ m.carry c j (μ j) d (u j (s.dirIndex d b))

/-- Combined gate at each phase/endpoint/level. -/
def node (c) (μ : s.Labels) (ν) (x : s.Boundary) (z : s.State) (j) (p) :=
  (m.one (μ j)).gate p (s.tilePins (x j)) (s.cut (s.early z j)) *
  (m.two c ν).gate (j,p) (m.pathPins c μ x (s.early z)) (both (s.other z))

theorem nodeDig (c μ ν x z j p) : Dig (m.node c μ ν x z j p) :=
  ((m.one _).dig ..).mul ((m.two _ _).dig ..)

def run (c μ ν x z) := ∏ j, ∏ p, m.node c μ ν x z j p

theorem runDig (c μ ν x z) : Dig (m.run c μ ν x z) :=
  Dig.prod fun _ ↦ Dig.prod fun _ ↦ m.nodeDig ..

/-- Path kernel. -/
def kernel (c μ ν x) := ∑ z, m.run c μ ν x z

/-- Masks for both stages' horizontal cables at one tile. -/
def tileMask (c : s.Color) (l ν : s.Label) (j : s.Phase) : s.TileIx → Bool
  | (false,x,i) => (m.one l).mask (.inl (.inr x)) i
  | (true,x,i) => (m.two c ν).mask (j,.inl (.inr x)) i

/-- Join cable masks. -/
def joinMask (c : s.Color) (ν : s.Label) (j : s.Phase) (i : s.JoinIx) :=
  (m.two c ν).mask (j,.inr i.1) i.2

def traffic (c) (μ : s.Labels) (ν) :=
  (∑ j, pop (m.tileMask c (μ j) ν j)) + pop (m.joinMask c ν s.last)


/-! Path obligations (used separately, proved in subsequent files). -/

/-- Instance for second-stage batching. -/
structure Item where
  c : s.Color
  μ : s.Labels
  fits : m.FitsPath c μ
  x : s.Boundary

/-- Stage one batch, and stage two batch. -/
structure Batches : Prop where
  first : Accurate s.D s.A s.p (s.B^1010)
    s.ideal
    (fun x ↦ ∑ l, (m.one l).stamp.term * sc (m.stem l x))
  second : Accurate s.D s.A (s.F.L*s.p) (late s.B s.R₁)
    (fun t : m.Item ↦ ∏ j, m.stem (t.μ j) (t.x j))
    (fun t ↦ ∑ ν, (m.two t.c ν).stamp.term * sc (m.kernel t.c t.μ ν t.x))

def cost (c : s.Color) (μ : s.Labels) (ν : s.Label) : ℝ :=
  (8*s.k*s.M*s.r*s.p + s.v) * s.F.L - m.traffic c μ ν +
  s.B * ((∑ j, ((m.one (μ j)).stamp.charge : ℝ)) + (m.two c ν).stamp.charge) +
  (if c = none then (s.B : ℝ) * s.p else 0)

/-- Price with path overhead and traffic discount. -/
def Priced : Prop :=
  ∀ c μ ν, Cheap s.boundaryFmt (m.cost c μ ν) (m.kernel c μ ν)

/-- Endpoint computation uses only tile label and path color/label,
pins at this endpoint, state words owned by this column, and (depending
on side) masked incoming tile or join payload. -/
structure Hardware : Prop where
  tile {Ω : Type} {Γ : Info Ω} (j) {c l ν} :
    Pay Γ 0 c → Pay Γ 0 l → Pay Γ 0 ν →
    Pay Γ (2*s.work) (fun ω ↦ m.tileMask (c ω) (l ω) (ν ω) j)
  join {Ω : Type} {Γ : Info Ω} (j) {c ν} :
    Pay Γ 0 c → Pay Γ 0 ν →
    Pay Γ s.work (fun ω ↦ m.joinMask (c ω) (ν ω) j)
  digit {Ω : Type} {Γ : Info Ω} (j b t)
      {c : Ω → s.Color} {μ : Ω → s.Labels} {ν : Ω → s.Label}
      {x : Ω → s.Boundary} {z : Ω → s.State}
      (color : Pay Γ 0 c) (first : Pay Γ 0 (fun ω ↦ μ ω j)) (second : Pay Γ 0 ν)
      (pins : Pay Γ 0 (fun ω ↦ x ω j b))
      (own : ∀ i, (s.owner i).1 = b → Pay Γ 0 (fun ω ↦ z ω j i))
      (recv : b = true → Pay Γ 0 (fun ω ↦
        restrict (m.tileMask (c ω) (μ ω j) (ν ω) j) (s.tileSend (z ω) j)))
      (prev : b = false → Pay Γ 0 (fun ω ↦
        restrict (m.joinMask (c ω) (ν ω) (j-1)) (s.joinSend (z ω) (j-1)))) :
    Pay Γ (s.n^80*s.p) (fun ω ↦
      signBits (m.node (c ω) (μ ω) (ν ω) (x ω) (z ω) j (b,t)))

end Material
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
