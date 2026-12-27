module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gyre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Soundings.Raft

/-!
# Choosing rolls via cabins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Shore Rope Splice

namespace Basin
open P3.Raw
variable (B : Basin)

/-- A cabin for every star: in addition to the places on that
face, reserve axes 0 and 1 as well. No compatibility required
between the choices. -/
structure Gravel where
  cabin : B.Coast → Cabin B.toContext
  seats (a) : (cabin a).Seats a
  west (a) : B.axis 0 ∈ (cabin a).range
  east (a) : B.axis 1 ∈ (cabin a).range

instance : Nonempty B.Gravel := by
  have ex (a : B.Coast) :=
    Cabin.exists_cabin (((show B.Block (a.val.face : Set ℝ) from
      ⟨a.val.face.finite_toSet, a.property.1⟩).union (.singleton (B.live 0))).union
      (.singleton (B.live 1)))
  choose r h using ex
  exact ⟨⟨r,
    fun a _ hx => h a (.inl (.inl hx)),
    fun a => h a (.inl (.inr rfl)),
    fun a => h a (.inr rfl)⟩⟩

namespace Gravel

variable {B} (g : B.Gravel) (Y : Primary) (p : Nat.Primes)

/-- Mobile witness for a star. -/
def star (a : B.Coast) : (B.buoy Y a).Mobile p where
  buoyant := B.lights Y p a
  roll := (g.seats a).roll Y p

lemma sat {a b : B.Coast} (h : a ≤ b) :
    (g.cabin b).Seats a :=
  fun _ hx => g.seats b (h.1 hx)

variable (D : Design) {n : ℤ}

abbrev spur (k : ℕ) (i : Center n) : (B.spur D Y k i).Mobile p :=
  g.star Y p (B.land (D.P.cell k n i))

lemma spur_height (k : ℕ) (i : Center n) : (g.spur Y p D k i).roll.height = Y.height :=
  (g.seats _).roll_height Y p

def harbor (k : ℕ) (n : ℤ) : (B.harbor D Y k n).Mobile p :=
  Calm.procession _ (g.spur Y p D k) (g.spur_height Y p D k)

lemma harbor_plays (k : ℕ) (n : ℤ) (β : ℝ) :
    ((Calm.squad (B.spur D Y k)).image (Calm.swollen _ p)).Plays
      (fun i => (g.spur Y p D k i).slot β)
      ((g.harbor Y p D k n).slot β) :=
  Calm.fleet_plays _ _ (g.spur_height Y p D k) _

lemma wake (n : ℤ) : B.Wake D Y n (g.spur Y p D 0) := by
  refine ⟨g.spur_height Y p D 0, ?_⟩
  intro k i a j h
  have e := B.graft D h
  exact ⟨_, inferInstanceAs (IsIso (((g.sat e.le).roll Y p).x k)),
    (g.sat e.le).roll_cArr Y p (g.seats _) e.le e.center.symm k⟩

def hub (n : ℤ) : (B.hub D Y n).Mobile p :=
  (g.wake Y p D n).spiral (B.lights Y p)

lemma hub_plays (n : ℤ) (β : ℝ) :
    ((B.squad D Y n).image (Calm.swollen _ p)).Plays
      (fun i => (g.spur Y p D 0 i).slot β)
      ((g.hub Y p D n).slot β) :=
  (g.wake Y p D n).plays (B.lights Y p) β

lemma hub_roll (i : Center n) (k : ℕ) :
    (g.spur Y p D 0 i).roll.x k ≫ (B.give D Y i).carry.mapWave p (.finite p) =
      (B.give D Y i).carry.mapWave p (.finite p) ≫ (g.hub Y p D n).roll.x k :=
  (g.wake Y p D n).roll_give (B.lights Y p) i k

open Soundings

abbrev lane (n : ℤ) : (B.lane Y n).Mobile p :=
  g.hub Y p D₀ n

abbrev pier (k : ℕ) (n : ℤ) : (B.pier Y k n).Mobile p :=
  g.harbor Y p D₀ k n

abbrev raft (d : ℤ → ℝ) : Raft (B.pair Y) p :=
  ⟨g.lane Y p, d⟩

lemma lane_roll (i : Center n) (k : ℕ) :
    ((g.seats (B.land (P₀.cell 0 n i))).roll Y p).x k ≫
      (B.give D₀ Y i).carry.mapWave p (.finite p) =
    (B.give D₀ Y i).carry.mapWave p (.finite p) ≫ (g.lane Y p n).roll.x k :=
  g.hub_roll Y p D₀ i k

lemma give_x (d : ℤ → ℝ) (i : Center n) (k : ℕ) :
    ((g.spur Y p D₀ 0 i).slot (d n)).x k ≫ (Calm.swollen _ p).map (B.give D₀ Y i) =
      (Calm.swollen _ p).map (B.give D₀ Y i) ≫ ((g.raft Y p d).slot.lane n).x k :=
  (g.hub_plays Y p D₀ n (d n)).sync i k

end Gravel
end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
