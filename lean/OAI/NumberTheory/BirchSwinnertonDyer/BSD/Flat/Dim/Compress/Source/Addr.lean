module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Providers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierOps
public import Mathlib.Basic.Finite.Sum

/-!
# Addresses at tier cost

An array of addresses with lane component is encoded as pairs
of registers: the row index (size typically ≤`b.W 16400`) and
lane (typically ≤`b.K`). They need not jointly have register-size
alphabet, hence pair coding.

Main lemma `Adr.via`: given an equivariant map varying with the state,
readable on row reps (`rows`), apply it to an address array.

Also convenience operations projecting row/lane or adding components
to an address (`tag`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

namespace Source

open Rows RowAPI

variable {b : Board} {Ω L I X : Type}

def Adr (s : Source b Ω) (L : Type) [Rows L X] (t : ℕ) (x : Ω → I → X) : Prop :=
  s.Got t (fun ω i => addr L (x ω i))

variable {J α Y : Type} {s : Source b Ω} {t u v : ℕ}
variable [Rows L X] [Rows L Y] {x : Ω → I → X}

lemma Adr.got (hx : s.Adr L t x) : s.Got t (fun ω i => addr L (x ω i)) := hx

lemma Got.adr (hx : s.Got t (fun ω i => addr L (x ω i))) : s.Adr L t x := hx

lemma Got.reps [Zero L] {f : Ω → X → Y} (hf : s.Got t (fun ω => rows L (f ω))) :
    s.Adr L t (fun ω r => f ω (Rows.pair r (0 : L))) := hf

lemma Adr.up (hx : s.Adr L t x) (bound : t ≤ u := by tier_le) : s.Adr L u x :=
  hx.got.up bound

lemma Adr.cong (hx : s.Adr L t x) {y : Ω → I → X} (h : ∀ ω i, x ω i = y ω i) : s.Adr L t y :=
  (funext fun ω => funext (h ω)) ▸ hx

lemma Adr.rows (hx : s.Adr L t x) : s.Reg t (fun ω i => row L (x ω i)) :=
  hx.got.zip_fst.reg

lemma Adr.lanes (hx : s.Adr L t x) : s.Reg t (fun ω i => lane L (x ω i)) :=
  hx.got.zip_snd.reg

lemma Adr.mk (hr : s.Reg t (fun ω i => row L (x ω i)))
    (hl : s.Reg u (fun ω i => lane L (x ω i))) : s.Adr L (max t u + 1) x :=
  hr.got.zip hl.got

lemma Reg.addrPair {r : Ω → I → Row L X} {l : Ω → I → L}
    (hr : s.Reg t r) (hl : s.Reg u l) :
    s.Adr L (max t u + 1) (fun ω i => Rows.pair (r ω i) (l ω i)) :=
  Adr.mk (hr.cong fun _ _ => (row_pair ..).symm)
    (hl.cong fun _ _ => (lane_pair ..).symm)

lemma Reg.addrEnd {a : Ω → I → α} {l : Ω → I → L}
    (ha : s.Reg t a) (hl : s.Reg u l) :
    s.Adr L (max t u + 1) (fun ω i => (a ω i, l ω i)) :=
  ha.got.zip hl.got

lemma address (s : Source b Ω) (L : Type) {Z : Type} [Rows L Z] (f : I → Z) :
    s.Adr L 0 (fun _ => f) :=
  s.const _

namespace Adr
lemma reindex (hx : s.Adr L t x) (p : J → I) : s.Adr L t (fun ω j => x ω (p j)) :=
  hx.got.reindex p


lemma split {z : Ω → I ⊕ J → X}
    (hi : s.Adr L t (fun ω i => z ω (.inl i))) (hj : s.Adr L u (fun ω j => z ω (.inr j))) :
    s.Adr L (max t u + 1) z :=
  Got.split hi.got hj.got

lemma pi [Finite J] {z : Ω → J × I → X}
    (h : ∀ j, s.Adr L t (fun ω i => z ω (j,i)))
    (size : Nat.card J ≤ b.W 127 := by board_size) : s.Adr L (t+1) z :=
  (Got.pi (fun j => (h j).got) size).uncurry

variable [AddGroup L] [Finite L] [Finite I] [Finite X]

omit [Finite X] in
lemma shiftBy (hx : s.Adr L t x) {l : Ω → I → L}
    (hl : s.Reg u l)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Adr L (max t u + 6) (fun ω i => shift (x ω i) (l ω i)) :=
  (hx.rows.addrPair ((hx.lanes.pair hl).map (fun p => p.1 + p.2))).up

lemma gather [Finite J] (hx : s.Adr L t x) {j : Ω → J → I}
    (hj : s.Reg u j)
    (hI : Nat.card I ≤ b.L := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Adr L (max t u + 3) (fun ω i => x ω (j ω i)) :=
  (Adr.mk (hx.rows.gather hj) (hx.lanes.gather hj)).up


lemma via [Finite Y] (hx : s.Adr L t x) {f : Ω → X → Y}
    (hf : s.Got u (fun ω => RowAPI.rows L (f ω)))
    (sh : ∀ ω, ShiftEq L (f ω))
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Adr L (max t u + 9) (fun ω i => f ω (x ω i)) := by
  have h := hf.reps.gather hx.rows
  refine ((h.shiftBy hx.lanes).cong (fun ω i => ?_)).up
  exact (Rows.apply_eq (sh ω) (x ω i)).symm

lemma map [Finite Y] (hx : s.Adr L t x) (f : X → Y) (hf : ShiftEq L f)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Adr L (t+9) (fun ω i => f (x ω i)) :=
  (hx.via (f := fun _ => f) (s.const _) (fun _ => hf)).up

lemma branch (hx : s.Adr L t x) {y : Ω → I → X}
    (hy : s.Adr L u y) {p : Ω → I → Bool} (hp : s.Got v p)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Adr L (max v (max t u) + 4) (fun ω i => if p ω i then x ω i else y ω i) := by
  refine (Adr.mk ((hx.rows.branch hy.rows hp).cong ?_) ((hx.lanes.branch hy.lanes hp).cong ?_)).up
  all_goals intro ω i; cases p ω i <;> rfl


lemma compare [DecidableEq X] (hx : s.Adr L t x) {y : Ω → I → X}
    (hy : s.Adr L u y)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Got (max t u + 4) (fun ω i => decide (x ω i = y ω i)) := by
  classical
  refine (((hx.rows.compare hy.rows).binary (hx.lanes.compare hy.lanes) (· && ·)).cong ?_).up
  intro ω; funext i
  apply Bool.eq_iff_iff.mpr
  simp
  exact ⟨fun ⟨r,l⟩ => Rows.ext L r l, fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩

variable [Finite α]
omit [Finite L] in
lemma tag (hx : s.Adr L t x) {z : Ω → I → α}
    (hz : s.Reg u z)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size)
    (sprod : Nat.card (α × Row L X) ≤ b.L := by board_size) :
    s.Adr L (max t u + 4) (fun ω i => (z ω i, x ω i)) :=
  (Adr.mk (x := fun ω i => (z ω i, x ω i)) (hz.pair hx.rows) hx.lanes).up

variable {z : Ω → I → α × X}
omit [Finite L] in
lemma fst (hz : s.Adr L t z)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size)
    (sprod : Nat.card (α × Row L X) ≤ b.L := by board_size) :
    s.Reg (t+2) (fun ω i => (z ω i).1) :=
  hz.rows.map Prod.fst


omit [Finite L] in
lemma snd (hz : s.Adr L t z)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sprod : Nat.card (α × Row L X) ≤ b.L := by board_size) :
    s.Adr L (t+3) (fun ω i => (z ω i).2) :=
  (Adr.mk (x := fun ω i => (z ω i).2) (hz.rows.map Prod.snd) hz.lanes).up

omit [Finite L] in
lemma inl [Finite Y] (hx : s.Adr L t x)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (splus : Nat.card (Row L X ⊕ Row L Y) ≤ b.L := by board_size) :
    s.Adr L (t+3) (fun ω i => (Sum.inl (x ω i) : X ⊕ Y)) :=
  (Adr.mk (x := fun ω i => (Sum.inl (x ω i) : X ⊕ Y))
    (hx.rows.map (Sum.inl (β := Row L Y))) hx.lanes).up

omit [Finite L] in
lemma inr [Finite Y] {y : Ω → I → Y} (hy : s.Adr L t y)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.L := by board_size)
    (splus : Nat.card (Row L X ⊕ Row L Y) ≤ b.L := by board_size) :
    s.Adr L (t+3) (fun ω i => (Sum.inr (y ω i) : X ⊕ Y)) :=
  (Adr.mk (x := fun ω i => (Sum.inr (y ω i) : X ⊕ Y))
    (hy.rows.map (Sum.inr (α := Row L X))) hy.lanes).up
end Adr


/-! A sample application in layouts: read demand-to-incidence
on a single demand index sub-array at shifted positions,
and extract e.g. the arc address component. -/

open Binary
example {q : ℕ} {m : Motif} {S : Shape q} {f : Frame m S} {g : Ω → Grid S}
    (l : ∀ ω, Layout f (g ω))
    (s : Source b Ω)
    (hl : s.Got t (fun ω => layoutCode (l ω)))
    {x : Ω → I → f.Occ} (hx : s.Adr (Binary q) u x) (d : m.D)
    [Finite I] (hI : Nat.card I ≤ b.L)
    (sm : Small b S) (sd : Nat.card m.D ≤ b.H) (so : Nat.card f.O ≤ b.W 16390) :
    s.Adr (Binary q) (max t u + 20) (fun ω i => ((l ω).which (d,x ω i)).2) := by
  rcases sm with ⟨_,_,_,_⟩
  have hdem := hx.tag (s.static (fun _ => d))
  have hinc := hdem.via hl.fst (fun ω => (l ω).which_shift)
  exact hinc.snd.up

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source
