module

public import OAI.Geometry.PlaneColoring.Angular.GapCodes
public import OAI.Geometry.PlaneColoring.Book.Atlas.Coverage

/-!
# Static tune catalog

At endpoints of crown type, we can restrict parallel sweeps to a fixed
list of tunes (modulo cyclic rotation) from the book pair table. This
can be done once for all contexts. Here is the catalog rule, reducing
to one RelationalAlgebra-checkable constraint on the dictionary.

Neither computation of the catalog nor uniqueness of codes or choices
of representative needs to be verified. For efficient indexing we
normalize by a four-pipe key, then scramble the tune bits with XOR
and bucket lookup (constants/tables chosen for these specific data).
Only coverage is needed, including that the specific computed index
decodes correctly.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Book Pipes SIMD

abbrev TuneId := BitVec 20

structure Catalog where
  tunes : Table Tune
  buckets : Table (BitVec 10)
  slots : Table TuneId

namespace Catalog

def key (t : Tune) : BitVec 40 :=
  t.a0.idx ++ (t.a1.idx ++ t.a2.idx ++ t.a3.idx)

abbrev Candidate := Tune × SlotId

def better (x y : Candidate) : Candidate :=
  if key y.1 < key x.1 then y else x

/-- Prefer earlier rotation on ties. The second output says how to
rotate back. -/
def pick (t : Tune) : Candidate :=
  let a := fun j : SlotId => (t.rot j, j.flip)
  better (better (a 0) (a 1)) (better (better (a 2) (a 3)) (better (a 4) (a 5)))

def size : TuneId := 277047
def typ (i : TuneId) : Ty := if i.ult 168237 then 0 else 1

def get (r : Catalog) (i : TuneId) : Tune :=
  r.tunes.row i.toNat

def index (r : Catalog) (t : Tune) : TuneId :=
  let x : BitVec 72 := Codec.encode t
  let part := fun i => (x ++ x).extractLsb' i 35
  let h := part 48 ^^^ part 64 ^^^ part 30 ^^^ part 7 ^^^ part 35
  let d := r.buckets.row (h.extractLsb' 19 16).toNat
  r.slots.row ((h.extractLsb' 0 19) ^^^ d.setWidth 19).toNat

def gid (r : Catalog) (t : Tune) : TuneId := r.index (pick t).1
def rot (t : Tune) : SlotId := (pick t).2

def each (f : SlotId → Prop) : Prop :=
  f 0 ∧ f 1 ∧ f 2 ∧ f 3 ∧ f 4 ∧ f 5

def diag (A : Atlas) (p : Q) : Prop :=
  p.ty.crown ∧ A.pairOk ⟨p, 0, p⟩

def edge (A : Atlas) (p q : Q) (k : SlotId) : Prop :=
  A.pairOk ⟨p, exactGap k, q⟩

def leFirst (p q : Q) : Prop := p.idx ≤ q.idx

def least (t : Tune) : Prop :=
  each fun i => key t ≤ key (t.rot i)

/-- Positive conditions for a key-minimal tune at a crown endpoint. -/
def Input (A : Atlas) (t : Tune) : Prop :=
  (each fun i => diag A (t.get i)) ∧
  (each fun i => each fun j => i.ult j → edge A (t.get i) (t.get j) (j-i)) ∧
  (each fun j => leFirst t.a0 (t.get j)) ∧
  least t

def Listed (r : Catalog) (t : Tune) : Prop :=
  let i := r.index t
  i.ult size ∧ typ i = t.a0.ty ∧ r.get i = t

/-- Single RelationalAlgebra obligation on the dictionary. -/
def Good (A : Atlas) (r : Catalog) : Prop :=
  ∀ t, Input A t → r.Listed t

/-- Conclusion form convenient for positive joins. -/
def Covers (r : Catalog) (t : Tune) (ty : Ty) : Prop :=
  let i := r.gid t
  let j := rot t
  i.ult size ∧ j.valid ∧
  typ i = ty ∧
  (r.get i).rot j = t ∧
  (i ++ j).ult (size ++ 0#3)

private theorem better_mem (P : Candidate → Prop) {x y : Candidate}
    (hx : P x) (hy : P y) : P (better x y) := by
  unfold better
  split <;> assumption

private theorem better_left (x y : Candidate) : (key (better x y).1).toNat ≤ (key x.1).toNat := by
  unfold better; simp only [BitVec.lt_def]
  split
  · exact le_of_lt (by assumption)
  · exact le_rfl

private theorem better_right (x y : Candidate) : (key (better x y).1).toNat ≤ (key y.1).toNat := by
  unfold better; simp only [BitVec.lt_def]
  split
  · exact le_rfl
  · exact le_of_not_gt (by assumption)

private theorem pick_mem (t : Tune) :
    ∃ j : SlotId, j.valid ∧ pick t = (t.rot j, j.flip) := by
  let P := fun c : Candidate => ∃ j : SlotId, j.valid ∧ c = (t.rot j, j.flip)
  unfold pick
  repeat' apply better_mem P
  all_goals exact ⟨_, by decide, rfl⟩

private theorem pick_le (t : Tune) (i : SlotId) (hi : i.valid) :
    (key (pick t).1).toNat ≤ (key (t.rot i)).toNat := by
  dsimp only [pick]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · refine (better_left _ _).trans (better_left _ _)
  · refine (better_left _ _).trans (better_right _ _)
  · refine (better_right _ _).trans ((better_left _ _).trans (better_left _ _))
  · refine (better_right _ _).trans ((better_left _ _).trans (better_right _ _))
  · refine (better_right _ _).trans ((better_right _ _).trans (better_left _ _))
  · refine (better_right _ _).trans ((better_right _ _).trans (better_right _ _))

private theorem toNat_app {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

private theorem le_of_app (a c : BitVec 10) (b d : BitVec 30)
    (h : a ++ b ≤ c ++ d) : a ≤ c := by
  simp only [BitVec.le_def, toNat_app] at *
  omega

private theorem le_of_key {t : Tune} {i : SlotId} (hi : i.valid) (h : key t ≤ key (t.rot i)) :
    leFirst t.a0 (t.get i) := by
  have hz : i.plus 0 = i := by clear h; revert i; decide
  unfold key at h
  simpa only [leFirst, show (t.rot i).a0 = t.get i by
    change t.get (i.plus 0) = _
    rw [hz]] using le_of_app _ _ _ _ h

private theorem ult_app {i n : TuneId} (h : i.ult n) (j : SlotId) :
    (i ++ j).ult (n ++ 0#3) := by
  simp only [BitVec.ult, toNat_app, BitVec.toNat_ofNat, decide_eq_true_eq] at *
  omega

private theorem mkEach {f : SlotId → Prop} (h : ∀ i, i.valid → f i) : each f :=
  ⟨h 0 rfl, h 1 rfl, h 2 rfl, h 3 rfl, h 4 rfl, h 5 rfl⟩

private theorem slot_sub {i j : SlotId} :
    i.valid → j.valid → i.ult j → (SlotId.valid (j-i) ∧ i.plus (j-i) = j) := by
  revert i j; decide

variable {H : Cover} {s : Score H} [Sound] [Census s]
variable (A : Atlas) [A.Good s]

private theorem input (v : View s) (a : Ang) (hc : v.ty.crown)
    (hl : ∀ i, i.valid → key (tune v a) ≤ key ((tune v a).rot i)) :
    Input A (tune v a) := by
  refine ⟨mkEach ?_, mkEach ?_, mkEach (fun i hi => le_of_key hi (hl i hi)), mkEach hl⟩
  · intro i hi
    rw [tune_get v a hi]
    exact ⟨by simpa using hc, by
      simpa [View.pair, View.gap_self] using A.pair v (shift v.f a i) (shift v.f a i)⟩
  intro i hi
  apply mkEach
  intro j hj hij
  rw [tune_get v a hi, tune_get v a hj]
  obtain ⟨hv, hs⟩ := slot_sub hi hj hij
  have hd : v.gap (shift v.f a i) (shift v.f a j) = exactGap (j-i) := by
    apply (diff_exact _ _ _ hv).mpr
    rw [shift_shift _ _ hi hv, hs]
  simpa [edge, View.pair, hd] using A.pair v (shift v.f a i) (shift v.f a j)

theorem covers (r : Catalog) (hr : Good A r) (v : View s) (a : Ang) (hc : v.ty.crown) :
    r.Covers (tune v a) v.ty := by
  obtain ⟨j,hj,hp⟩ := pick_mem (tune v a)
  rw [tune_rot _ _ hj] at hp
  have hin : Input A (tune v (shift v.f a j)) := by
    apply input A v _ hc
    intro i hi
    rw [tune_rot _ _ hi, shift_shift _ _ hj hi]
    simpa only [BitVec.le_def, hp, tune_rot _ _ (SlotId.plus_valid hj hi)] using
      pick_le (tune v a) (j.plus i) (SlotId.plus_valid hj hi)
  obtain ⟨h0,ht,hg⟩ := hr _ hin
  dsimp only [Covers, rot, gid]
  rw [hp]
  have hj' := SlotId.flip_valid hj
  refine ⟨h0,hj',ht.trans ?_,?_,ult_app h0 _⟩
  · change ((tune v _).get 0).ty = _
    rw [tune_get_zero, View.pipe_ty]
  · change (r.get (r.index (tune v (shift v.f a j)))).rot j.flip = _
    rw [hg, tune_rot _ _ hj', shift_shift _ _ hj hj',
      show j.plus j.flip = 0 by clear * - hj; revert j; decide, shift_zero]

/-- Catalog projection rule. -/
theorem rule {K X M : Type} (r : Catalog) (hr : Good A r) (w : Setup s K X M)
    (k : K) (i : EndId) (t : Tune) (z : Zone) :
    w.Beat k i t z →
      (w.ty k i).crown → r.Covers t (w.ty k i) := by
  rintro ⟨hu,c,a,rfl,rfl,_⟩
  rw [w.ty_ok c i hu]
  exact covers A r hr _ _

end Catalog

end OAI.Geometry.PlaneColoring.Angular
