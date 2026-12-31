module

public import OAI.Geometry.PlaneColoring.Band.Projections

/-!
# Port leases

A whitelist of ports at each epoch. Coverage is certified by induction
over epochs: a port on the new frontier projects to one on the old
frontier, canonically renormalized. A small directory records immediate
transitions and groups them by symmetry type, to avoid a Cartesian-product
search.

-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular SIMD

namespace Lease

abbrev Kind := BitVec 16
abbrev GroupId := BitVec 10
abbrev Groups := GroupId × GroupId × Ty
abbrev Info := Ctx × Kind

structure Directory where
  info : Table Info
  kinds : Table Groups
  bound : BitVec 27

namespace Directory
variable (D : Directory)

def prev (i : Ctx) : Ctx := (D.info.row i.toNat).1
def kind (i : Ctx) : Kind := (D.info.row i.toNat).2
def groups (k : Kind) : Groups := D.kinds.row k.toNat

/-- For a context born in a positive epoch `e`, `prev` points to an
ancestor from the previous epoch which has now split. -/
def Ok (d : Tree) (i : Ctx) : Prop :=
  d.valid i →
    (d.birth i = 0 → i = d.root (d.ty i)) ∧
    (d.birth i ≠ 0 →
      d.anc (D.prev i) i ∧
      d.front (d.birth i - 1) (D.prev i) ∧
      ¬d.front (d.birth i) (D.prev i) ∧
      D.groups (D.kind i) = ((d.get (D.prev i)).grp, (d.get i).grp, d.ty i) ∧
      D.kind i ++ (2047 : GI) < D.bound)

def Good (d : Tree) : Prop := ∀ i, D.Ok d i

def code (b : Port) : BitVec 27 := D.kind b.i ++ b.g

end Directory

variable {H : Cover} {s : Score H} {d : Tree}

variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (c : CanonicalCosets)

/-- The given port is canonically normalized, on the frontier, and used
by some edge of this spine at this end. -/
def Station (e : Epoch) (sp : Spine) (r : Bool) (b : Port) : Prop :=
  d.front e b.i ∧ canon d c b = b ∧ ∃ x : Edge s, x.sp = sp ∧ p.docks (x.v r) b

variable [d.Good] [Sound] [CanonicalCosets.Good d c] [Census s] [A.Correct] [A.Good s]

lemma arrive (k : Link) (e : Epoch) (r : Bool) :
    (edgeSetup A p w).Has k →
    d.front e (k.port r).i →
    Station p c e k.sp r (canon d c (k.port r)) := by
  rw [edge_has_iff]
  rintro ⟨x, h⟩ hf
  exact ⟨hf, (h.docks r).idem c, x, h.sp, (h.docks r).normalized c⟩

omit [CanonicalCosets.Good d c] in
lemma half (e : Epoch) (sp : Spine) (r : Bool) (b : Port) :
    Station p c e sp r b →
    (edgeSetup A p w).Has (Projections.half d sp r b) := by
  rintro ⟨_, _, x, rfl, hd⟩
  exact Linked.has (e := x) ⟨rfl, fun j => by
    have hj := p.docks_root (x.v j)
    rw [Edge.ty] at hj
    cases j <;> cases r <;> assumption, meets_any ..⟩

omit [CanonicalCosets.Good d c] in
lemma node (e : Epoch) (sp : Spine) (r : Bool) (b : Port) :
    Station p c e sp r b →
    p.node.Has b.i ∧
    p.node.Sym b.i (b.g.q (sp.pivot r)) := by
  rintro ⟨_, _, x, rfl, hd⟩
  refine ⟨?_, PreferredFrames.node_sym.mpr ⟨_, x.angle r, hd.fit, ?_⟩⟩
  · exact PreferredFrames.node_has.mpr ⟨_, hd.fit⟩
  rw [PreferredFrames.docks.dst, View.pipe_turn, Edge.pipe]

variable (d) in
def Step (D : Directory) (e : Epoch) (sp : Spine) (r : Bool) (b a : Port) : Prop :=
  (e = 0 → b = canon d c (.root d (sp.ty r))) ∧
  (e ≠ 0 →
    (d.front e a.i → b = a) ∧
    (¬d.front e a.i →
      d.front (d.birth b.i) b.i ∧
      d.birth b.i = e ∧
      D.prev b.i = a.i ∧
      D.code b < D.bound ∧
      b.g.stab (D.groups (D.kind b.i)).2.2 ∧
      c.row ((D.groups (D.kind b.i)).1 ++ b.g).toNat = a.g ∧
      c.row ((D.groups (D.kind b.i)).2.1 ++ b.g).toNat = b.g))

omit [Sound] in
private lemma code_le (k : Kind) (g : GI) :
    k ++ g ≤ k ++ (2047 : GI) := by
  simp only [BitVec.le_def, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  rw [show (2047 : GI).toNat = 2047 from rfl]
  omega

omit [d.Good] [Sound] in
private lemma front_iff {i : Ctx} {e} :
    d.front e i ↔ (d.valid i ∧ d.birth i ≤ e) ∧ (d.leaf i ∨ e < (d.get i).split) := by
  simp only [Tree.front, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.or_eq_true, BitVec.ult_iff_toNat_lt, BitVec.lt_def, BitVec.le_def, not_lt]

omit [d.Good] [Sound] in
private lemma pred_front {i : Ctx} {e} (hf : d.front e i) (hb : d.birth i ≠ e) :
    d.front (e - 1) i := by
  obtain ⟨⟨hi, h⟩, hl⟩ := front_iff.mp hf
  exact front_iff.mpr ⟨⟨hi, by bv_omega⟩, hl.imp id (by intro; bv_omega)⟩

lemma step (D : Directory) (hD : D.Good d)
    (e : Epoch) (sp : Spine) (r : Bool) (b : Port) :
    Station p c e sp r b →
    ∃ a, Step d c D e sp r b a ∧
      (e ≠ 0 → Station p c (e - 1) sp r a) := by
  rintro ⟨hf, hc, x, rfl, hd⟩
  obtain ⟨h0, h1⟩ := hD b.i hd.valid
  by_cases he : e = 0
  · subst e
    refine ⟨b, ⟨fun _ => ?_, fun h => (h rfl).elim⟩, fun h => (h rfl).elim⟩
    have hb := (front_iff.mp hf).1.2
    rw [← x.ty]
    exact hc.symm.trans (hd.unique c (p.docks_root _) (by rw [← hd.ty]; exact h0 (by bv_omega)))
  by_cases hb : d.birth b.i = e
  swap
  · exact ⟨b, ⟨fun h => (he h).elim, fun _ => ⟨fun _ => rfl, fun h => (h hf).elim⟩⟩,
      fun _ => ⟨pred_front hf hb, hc, _, rfl, hd⟩⟩
  subst e
  obtain ⟨ha, hp, hs, hk, hl⟩ := h1 he
  let a : Port := ⟨D.prev b.i, b.g⟩
  have hd' : p.docks (x.v r) a := by
    obtain ⟨u, hx, hu, heq⟩ := hd
    exact ⟨u, hx, hu.ancestor ha, heq⟩
  refine ⟨canon d c a, ⟨fun h => (he h).elim, fun _ => ⟨fun h => (hs h).elim, fun _ => ?_⟩⟩,
    fun _ => ⟨hp, hd'.idem c, x, rfl, hd'.normalized c⟩⟩
  rw [hk, hd.ty]
  exact ⟨hf, rfl, rfl, Nat.lt_of_le_of_lt (code_le (D.kind b.i) b.g) hl,
    hd.stab, rfl, congrArg Port.g hc⟩

end Lease

end OAI.Geometry.PlaneColoring.Band
