module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Tack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.DrapeVeil

/-!
# Assigning the bridge pieces

One color per track and one slot per color.

* On the lamp side: pass from choices of lights and paint to decks.
  `Checked`: the rows in both roles are set accordingly.
  `Single`: the paint criteria hold.
* On the sleeve side: valuations and panels. `Wired`: both roles
  use our sleeves.

`ListMaker`: making these assignments for assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Silo

def Part (r : Role) : Prop := r = .bridge ∨ r = .mate

lemma part_role (i : Track) : Part (role i) := by
  unfold role
  split
  · exact .inl rfl
  · exact .inr rfl

variable [Request] [Design] [Forecast]

class Sleeves where
  raw : Print → Ledger ℝ → Track → Sleeve ℝ
  k [Zoom] : Hy Print → Ledger K → Track → Sleeve K

class Wired [PiecerAll] [Sleeves] : Prop where
  raw (i : Track) (p l) :
    (Piecer.piece (role i)).sleeveRaw p l i.val = Sleeves.raw p l i
  k [Zoom] (i : Track) (p l) :
    (Piecer.piece (role i)).sleeveK p l i.val = Sleeves.k p l i

variable [Block] [Grain] [Tube] [Screen]

class Checked [PiecerAll] : Prop where
  colors {r} : Part r → ∀ c, c ∈ (Piecer.piece r).colors ↔ ∃ i, r = role i ∧ c = col i
  slots {r} : Part r → ∀ n, n ∈ (Piecer.piece r).slots ↔ ∃ i, r = role i ∧ n = i.val
  slot (i e) : (Piecer.piece (role i)).slot (col i) e = i.val
  raw (i p l) : (Piecer.piece (role i)).deckRaw p l (col i) = buildRaw i (stick i) p l
  k [Zoom] (i p l) : (Piecer.piece (role i)).deckK p l (col i) = buildK i (stick i) p l

section
variable [PiecerAll] [Checked] [Zoom]

lemma findPlays {a : Take} (h : Part a.role) (hp : a.plays) : ∃ i, Plays i a :=
  let ⟨i, r, c⟩ := (Checked.colors h a.color).mp hp
  ⟨i, r, c⟩

namespace Plays

variable {i : Track} {a : Take} (m : Plays i a)

include m

lemma plays : a.plays :=
  (Checked.colors (show Part a.role by rw [m.role]; exact part_role _) _).mpr ⟨i, m.role, m.col⟩

omit [Block] [Tube] [Screen] [PiecerAll] [Checked] in
lemma cell : a.cell = (stick i).cell := by
  rw [Take.cell, m.role, m.col]
  rfl

lemma decks_eq (p l) :
    (Piecer.piece a.role).deckK p l a.color = buildK i (stick i) p l := by
  rw [m.role, m.col, Checked.k]

lemma raw (p l) :
    (Piecer.piece a.role).deckRaw p l a.color = buildRaw i (stick i) p l := by
  rw [m.role, m.col, Checked.raw]

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
  {p : Province} {s : Stagebill}

lemma half (hs : s.OK p) (hb : a.b = s.b) (e v) :
    a.half e v = dress s.b.hall.s e (veil i s.b e v) (lamp i s.b e v) := by
  rw [Take.half, hb, m.decks_eq, buildK, hs.card, ← hs.hall]
  rfl

lemma band (hs : s.OK p) (hb : a.b = s.b) (v) :
    a.band v = fun _ => s.b.hall.d ^ Block.s 630 := by
  rw [Take.band, hb, m.decks_eq, buildK, hs.card, ← hs.hall]
  rfl

end Plays

end

structure Patch [Zoom] (i : Track) (e : Bool) (x : Q K) : Prop where
  radius : x 2 ∈ Set.Icc 0.021 0.241
  latitude : |x 3| ≤ 0.93
  mate : i ≠ 0 → 0.469 ≤ Wing.sign e * x 3 ∧ x 2 ≤ 0.213

class Single [Aperture] [Vista] [Bell] [Rider] : Prop where
  tests [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → ∀ i, Veil.Tests p i (stick i)
  patch [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → ∀ {s : Stagebill}, s.OK p → ∀ {i e v q},
      0 < (veil i s.b e v).P 41 q → Patch i e (run i s.b e v q)

/-! ## Making the pieces -/
namespace ListMaker

def num (c : Year.Color) : Track := Function.invFun col c

omit [Forecast] [Block] [Grain] [Tube] [Screen] in
lemma num_ok (i : Track) : num (col i) = i :=
  Function.leftInverse_invFun col_injective i

variable [Sleeves]

def players (r : Role) : Finset Track := Finset.univ.filter (fun i => r = role i)

def present (r : Role) : Piecework where
  colors := (players r).image col
  slots := (players r).image Fin.val
  slot c _ := (num c).val
  deckRaw p l c := buildRaw (num c) (stick (num c)) p l
  deckK p l c := buildK (num c) (stick (num c)) p l
  sleeveRaw p l n := Sleeves.raw p l (track n)
  sleeveK p l n := Sleeves.k p l (track n)

@[instance_reducible]
def turn : Show :=
  ⟨present .bridge, present .mate⟩

class Vouched [Show] : Prop where
  bridge : Show.bridge = present .bridge
  mate : Show.mate = present .mate

theorem voucher : @Vouched _ _ _ _ _ _ _ _ turn :=
  letI := turn
  ⟨rfl, rfl⟩

variable [Show] [PiecerAll] [Fit] [Vouched]

lemma scripted {r} (hr : Part r) : Piecer.piece r = present r := by
  rcases hr with rfl|rfl
  · exact Fit.bridge.trans Vouched.bridge
  · exact Fit.mate.trans Vouched.mate

theorem verify : Checked := by
  constructor
  · intro r hr c
    rw [scripted hr]
    simp [present, players, eq_comm]
  · intro r hr n
    rw [scripted hr]
    simp [present, players, eq_comm]
  · intro i e
    rw [scripted (part_role i)]
    simp [present, num_ok]
  · intro i p l
    rw [scripted (part_role i)]
    simp [present, num_ok]
  · intro _ i p l
    rw [scripted (part_role i)]
    simp [present, num_ok]

theorem mountSleeves : Wired := by
  constructor
  · intro i p l
    rw [scripted (part_role i)]
    simp [present]
  · intro _ i p l
    rw [scripted (part_role i)]
    simp [present]

end ListMaker

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.ListMaker.turn
  SmoothBranching.ADS.Ext.Relay.Bridge.ListMaker.voucher
  SmoothBranching.ADS.Ext.Relay.Bridge.ListMaker.verify
  SmoothBranching.ADS.Ext.Relay.Bridge.ListMaker.mountSleeves

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
