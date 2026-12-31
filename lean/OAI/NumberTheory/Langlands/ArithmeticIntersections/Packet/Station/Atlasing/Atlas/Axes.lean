module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Realm.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Semantics

/-!
# Physical axes for a Book
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Atlas

open Imprint

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (B : Book G)

/-- Each tag is read at a genuine packet. Left tags have station sizes;
all right tags are more duplicates of the smallest width. -/
def index : Tag → ℕ
  | .inl n => n - 2
  | .inr _ => 0

def layout : Layout where
  single t := bundle (index t + 1)
  ne _ := ⟨.inl ()⟩

theorem card_bundle (n : ℕ) : Fintype.card (Idx (bundle n)) = n+1 := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (Unit ⊕ Idx (bundle n)) = _
    rw [Fintype.card_sum, Fintype.card_unit, ih]
    omega

def seat (X : Word) : X.pos ↪ Copy :=
  let h := exists_injective_nat X.pos
  Function.Embedding.trans ⟨h.choose, h.choose_spec⟩ (Infinite.natEmbedding _)

def name (X : Word) (i : X.pos) : PacketName :=
  ⟨index (X.lab i), seat X i⟩

def axis (X : Word) (i : X.pos) : Wire := (name X i).wire

theorem axis_inj (X : Word) : Function.Injective (axis X) :=
  fun _ _ h => (seat X).injective (congrArg Wire.copy h)

variable {X Y : Word}

theorem exists_perm (f : X.Ar Y) :
    ∃ g : Sym, {w : Wire | g • w ≠ w}.Finite ∧ ∀ i, g • axis X i = axis Y (f i) :=
  Imprint.rename (axis_inj X) ((axis_inj Y).comp f.injective)
    (fun i => congrArg (fun t => Sum.inl (index t + 2)) (f.lab i).symm)

/-- Physical convention for reading all words on the Book.
Maps assign one physical axis to each position of the word.
Thus supported predicates in that word are `Raw`. -/
def realm : Realm where
  L := layout
  S := B.carrier
  axis := axis
  inj := axis_inj
  perm f := (exists_perm f).choose
  perm_axis f := (exists_perm f).choose_spec.2

theorem finite (f : X.Ar Y) : {w : Wire | (realm B).perm f • w ≠ w}.Finite :=
  (exists_perm f).choose_spec.1

theorem raw {a} (p : ((realm B).sys X).pred a) :
    Raw B.carrier ((realm B).view p) :=
  ⟨_, finite_range _, by rintro _ ⟨i, rfl⟩; exact mem_range_self (name X i), (realm B).supp p⟩

def packet (n : ℕ) : PacketName := name (stationWord n) ()

theorem size_packet (n : ℕ) : (realm B).L.size (stationWord n) = (packet n).width := by
  change (Fintype.card (Idx (bundle ((packet n).n+1))) : ℝ) = (packet n).n + 2
  rw [card_bundle]; push_cast; ring

theorem width (n : ℕ) : (packet n).width = stationSize n := by
  have h : max 2 n = (packet n).n + 2 :=
    show max 2 n = n - 2 + 2 by omega
  rw [stationSize, h, Nat.cast_add, Nat.cast_ofNat]; rfl

theorem size (n : ℕ) : (realm B).L.size (stationWord n) = stationSize n := by
  rw [size_packet, width]

theorem one_le (n : ℕ) : 1 ≤ (realm B).L.size (stationWord n) := by
  rw [size, stationSize]
  exact_mod_cast (by omega : 1 ≤ max 2 n)

theorem range (n : ℕ) : Set.range ((realm B).axis (stationWord n)) = {(packet n).wire} := by
  apply Subset.antisymm
  · rintro _ ⟨_, rfl⟩; rfl
  · exact singleton_subset_iff.mpr ⟨(), rfl⟩

theorem orbit (p : PacketName) :
    ∃ (n : ℕ) (g : Sym), 2 ≤ n ∧ g • packet n = p := by
  let n := p.n+2
  have h : (packet n).n = p.n := Nat.add_sub_cancel ..
  classical
  exact ⟨n, fun _ => Equiv.swap (packet n).copy p.copy, Nat.le_add_left ..,
    PacketName.ext h (Equiv.swap_apply_left ..)⟩

end Atlas
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
