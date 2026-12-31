module

public import OAI.Geometry.PlaneColoring.Band.PruningInvariants
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import Mathlib.Tactic.IntervalCases
public import OAI.Geometry.PlaneColoring.Book.Atlas.Coverage
import OAI.Geometry.PlaneColoring.Book.View.PaletteReadings
import OAI.Geometry.PlaneColoring.PipesToken

/-!
# The charge invariant

A hit of a charging mask singles out a pivot edge. At the neighboring end, every
complementary hit angle must spend at least one of the two tokens specified by the
dictionary. Since a token can pay for only one angle, at most two such angles can
occur.

A hit here means membership in a mask, so the argument applies to arbitrary mask
tables. `Start` asserts coverage and a legal change of view. `Sweep` specifies when
a token must be spent.
-/

open OAI.Tactic

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes SIMD
open Band.Tree (MaskId charging complement)

@[expose] section

namespace Charge

abbrev Id := BitVec 10

/-- Certificate row for hitting `k` by `p`. `g` maps to the near-side
coordinates on spine `sp`; token indices are in far-side coordinates. -/
structure Row where
  k : MaskId
  p : Q
  g : GI
  sp : Spine
  u : Mask
  v : Mask
deriving Inhabited, Codec

end Charge

structure Charge where
  n : Charge.Id
  rows : Table Charge.Row
  ids : Table Charge.Id
  sides : Table Bool

namespace Charge

variable (z : Charge)

def get (i : Id) : Row := z.rows.row i.toNat

def id (k : MaskId) (p : Q) : Id := z.ids.row (k ++ p.idx).toNat

def side (sp : Spine) : Bool := z.sides.row sp.toNat

def Uses (p : Q) (u v : Mask) : Prop :=
  p.spent.getLsbD u.toNat ∨ p.spent.getLsbD v.toNat

/-- First finite obligation: the row found by lookup has all the right
fields to exhibit an edge. -/
def Start (d : Tree) (k : MaskId) (p : Q) : Prop :=
  k.ult 14 → charging p.ty k → d.covers k p →
    let i := z.id k p
    let r := z.get i
    i.ult z.n ∧ r.k = k ∧ r.p = p ∧
    r.g.stab p.ty ∧ r.sp.valid ∧ r.g.q p = r.sp.pivot (z.side r.sp)

/-- Second finite obligation: transport a complementary pipe into the
near-side view. If it occurs as the near end of any ray with this
spine, check expenditure at the far end. -/
def Sweep (A : Atlas) (i j : Id) (y : RayId) : Prop :=
  i.ult z.n → j.ult z.n → y.ult A.nr →
    let r := z.get i
    let s := z.get j
    let t := A.ray y
    s.k = complement r.k → t.sp = r.sp → t.q (z.side t.sp) = r.g.q s.p →
    Uses (t.q (!z.side t.sp)) r.u r.v

end Charge
end

namespace Charge

private theorem small {t : Ty} {k} (h : charging t k) : k.ult 14 := by
  unfold charging at h
  split at h
  · simp [BitVec.ult_iff_lt, BitVec.lt_def] at *
    omega
  · exact (Bool.and_eq_true _ _ ▸ h).1

private theorem flip {t : Ty} {k} (h : charging t k) : charging t (complement k) := by
  have hk : k.toNat ≤ 13 := by
    have := small h; simp [BitVec.ult_iff_lt, BitVec.lt_def] at this; omega
  have hx : k = BitVec.ofNat 24 k.toNat := by simp
  rw [hx] at h ⊢
  revert h
  interval_cases k.toNat <;> exact fun h => h

variable {H : Cover} {s : Score H} [H.Good] [H.HasParity] [Sound] [Census s]

private theorem exclusive (w : View s) (u : Mask) {a b : Ang}
    (ha : (w.pipe a).spent.getLsbD u.toNat)
    (hb : (w.pipe b).spent.getLsbD u.toNat) : a = b := by
  obtain ⟨_, hx, hx'⟩ := (w.pipe_spent _ _).mp ha
  obtain ⟨_, hy, hy'⟩ := (w.pipe_spent _ _).mp hb
  exact dir_injective (add_left_cancel (Cover.pay_unique hx hy (by simp) hx' hy'))

private theorem no_three (w : View s) (u v : Mask) {a b c : Ang}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Uses (w.pipe a) u v) (hb : Uses (w.pipe b) u v)
    (hc : Uses (w.pipe c) u v) : False := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hab (exclusive w u ha hb)
  · exact Or.elim hc (fun h => hac (exclusive w u ha h)) (fun h => hbc (exclusive w v hb h))
  · exact Or.elim hc (fun h => hbc (exclusive w u hb h)) (fun h => hac (exclusive w v ha h))
  · exact hab (exclusive w v ha hb)

theorem capacity {d : Tree} {A : Atlas} [A.Correct] [A.Good s] {z : Charge}
    (start : ∀ k p, z.Start d k p) (sweep : ∀ i j y, z.Sweep A i j y) :
    d.Capacity s := by
  constructor
  intro v k p a b c hk hp ha hb hc hab hac hbc
  let i := z.id k (v.pipe p)
  let r := z.get i
  let near := z.side r.sp
  obtain ⟨hi, hkey, _, hg, hsp, he⟩ := start _ _ (small hk) (by simpa) hp
  have hg' : r.g.stab v.ty := by simpa using hg

  -- Realize the pivot; keep both views fixed.
  obtain ⟨e, hesp, hv, _⟩ := Edge.through (sp := r.sp) hsp near
    (v.turn r.g hg') p ((v.pipe_turn _ _ _).trans he)

  have key (x : Ang) (hx : d.covers (complement k) (v.pipe x)) :
      Uses ((e.v (!near)).pipe x) r.u r.v := by
    let j := z.id (complement k) (v.pipe x)
    obtain ⟨hj,hkey',hq,_⟩ :=
      start _ _ (small (flip hk)) (by simpa using flip hk) hx
    obtain ⟨y, hy, hr⟩ := A.has_ray e x
    have hs : (A.ray y).sp = r.sp := by rw [hr]; exact hesp
    have ts := sweep i j y hi hj hy (by rw [hkey',hkey]) hs
    rw [hs,hr,Edge.q_ray,Edge.q_ray] at ts
    apply ts
    rw [hv,View.pipe_turn,hq]
  exact no_three _ _ _ hab hac hbc (key a ha) (key b hb) (key c hc)

end Charge
end OAI.Geometry.PlaneColoring.Band
