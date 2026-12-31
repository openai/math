module
public import OAI.Geometry.PlaneColoring.Band.Link

/-!
# Interval directory

Give ports inclusive intervals in an address space (initial segment of the
24-bit integers, for each type). Certify every view has some address: it
docks every indicated port whose interval contains this address.

Construction: a forest on canonical ports; leaves cover a frontier.
Intervals of siblings are disjoint. We check by storing ports in
breadth-first order with parent pointers: any intervals overlapping then
come from ports on a common chain. A successor table on coset representatives
helps certify leaf coverage.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.SupportIntersection

open Book Pipes SIMD

abbrev Idx := BitVec 24
abbrev GroupId := BitVec 10

structure Slot where
  port : Port
  lo : Idx
  hi : Idx
  ty : Ty
  parent : Idx
  next : Idx
deriving Inhabited, Codec

structure Info where
  front : Bool
  first : Idx
  ty : Ty
  grp : GroupId
  prev : Ctx
  pg : GroupId
deriving Inhabited, Codec

structure Directory where
  epoch : Epoch
  count : Idx
  slots : Table Slot
  bounds : Table Idx
  info : Table Info
  steps : Table (GI × GI)

variable {H : Cover} {s : Score H} {d : Tree}

namespace Directory

variable (D : Directory)

def atSlot (i : Idx) := D.slots.row i.toNat
def upper (t : Ty) := D.bounds.row t.toNat
def atCtx (i : Ctx) := D.info.row i.toNat

def pred (k : GroupId) (g : GI) := (D.steps.row (k ++ g).toNat).1
def succ (k : GroupId) (g : GI) := (D.steps.row (k ++ g).toNat).2
def rep (c : CanonicalCosets) (k : GroupId) (g : GI) := c.row (k ++ g).toNat

def Address (p : PreferredFrames d s) (v : View s) (k : Idx) : Prop :=
  k ≤ D.upper v.ty ∧ ∀ i, i < D.count → (D.atSlot i).ty = v.ty →
    (D.atSlot i).lo ≤ k → k ≤ (D.atSlot i).hi → p.docks v (D.atSlot i).port

def Complete (p : PreferredFrames d s) : Prop :=
  ∀ v, ∃ k, D.Address p v k

/-! ## Local checks -/

def StepCheck (c : CanonicalCosets) (k : GroupId) (g : GI) : Prop :=
  g ≠ 0 → rep c k g = g →
  D.pred k g < g ∧ rep c k (D.pred k g) = D.pred k g ∧ D.succ k (D.pred k g) = g

def Start (i : Ctx) (a : Info) : Prop :=
  a.front →
    a.first < D.count ∧ (D.atSlot a.first).port = ⟨i, 0⟩

def CtxCheck (d : Tree) (i : Ctx) : Prop :=
  let a := D.atCtx i
  d.valid i →
    a.front = d.front D.epoch i ∧ a.ty = d.ty i ∧ a.grp = (d.get i).grp ∧
    d.anc a.prev i ∧ a.pg = (d.get a.prev).grp ∧ D.Start i a

def Before (a b : Slot) : Prop :=
  a.parent < b.parent ∨ (a.parent = b.parent ∧ a.hi < b.lo)

def StepSlot (a : Slot) (f : Info) : Prop :=
  f.front →
    a.next < D.count ∧
    (D.atSlot a.next).port = ⟨a.port.i, D.succ f.grp a.port.g⟩ ∧
    a.lo = a.hi ∧ a.ty = f.ty ∧ a.hi ≤ D.upper a.ty

def Refines (c : CanonicalCosets) (a b : Slot) (f : Info) : Prop :=
  b.ty = a.ty ∧ b.lo ≤ a.lo ∧ a.hi ≤ b.hi ∧ b.lo < b.hi ∧
  b.port = ⟨f.prev, rep c f.pg a.port.g⟩

def SlotCheck (c : CanonicalCosets) (i : Idx) : Prop :=
  let a := D.atSlot i
  let f := D.atCtx a.port.i
  i < D.count →
    a.lo ≤ a.hi ∧
    (i < 4 → i = a.ty.setWidth 24) ∧
    (4 ≤ i → a.parent < i ∧ Refines c a (D.atSlot a.parent) f) ∧
    (4 < i → Before (D.atSlot (i-1)) a) ∧
    D.StepSlot a f

variable {c : CanonicalCosets}

/-! ## Leaf coverage -/

section
variable (he : ∀ k g, D.StepCheck c k g)
         (hc : ∀ i, D.CtxCheck d i)
         (hs : ∀ i, D.SlotCheck c i)
include he hc hs

private lemma covers (i : Ctx) (hv : d.valid i) (hf : d.front D.epoch i) (g : GI)
    (hg : rep c (d.get i).grp g = g) :
    ∃ j, j < D.count ∧ (D.atSlot j).port = ⟨i, g⟩ := by
  obtain ⟨hk, _, heq, _, _, hstart⟩ := hc i hv
  have hi : (D.atCtx i).front := hk.trans hf
  induction g using (measure (@BitVec.toNat 11)).wf.induction with
  | h g ih =>
    by_cases hz : g = 0
    · subst g
      exact ⟨_, hstart hi⟩
    obtain ⟨hlt, hp, hsuc⟩ := he _ _ hz hg
    obtain ⟨j, hj, hb⟩ := ih _ hlt hp
    have hstep := (hs j hj).2.2.2.2
    simp only [StepSlot, hb, heq, hsuc] at hstep
    exact ⟨_, (hstep hi).1, (hstep hi).2.1⟩
end

/-! ## Chain property -/

local instance : LinearOrder Idx :=
  LinearOrder.lift' BitVec.toNat (@BitVec.eq_of_toNat_eq 24)

private lemma Before.trans {a b e : Slot} (h : Before a b) (k : Before b e)
    (hb : b.lo ≤ b.hi) : Before a e := by
  unfold Before at *
  rcases h with h | ⟨h₁,h₂⟩
  · exact Or.inl (lt_of_lt_of_le h (k.elim le_of_lt fun u => le_of_eq u.1))
  rcases k with k | ⟨k₁,k₂⟩
  · exact Or.inl (lt_of_eq_of_lt h₁ k)
  exact Or.inr ⟨h₁.trans k₁, lt_trans h₂ (lt_of_le_of_lt hb k₂)⟩

private lemma ordered (hs : ∀ i, D.SlotCheck c i) (i j : Idx)
    (hi : 4 ≤ i) (hij : i < j) (hj : j < D.count) :
    Before (D.atSlot i) (D.atSlot j) := by
  induction j using (measure (@BitVec.toNat 24)).wf.induction with
  | h j ih =>
    have a := (hs j hj).2.2.2.1 (lt_of_le_of_lt hi hij)
    rcases lt_or_eq_of_le (show i ≤ j-1 by bv_omega) with l | e
    · have p : j-1 < j := by bv_omega
      exact (ih _ p l (lt_trans p hj)).trans a (hs _ (lt_trans p hj)).1
    · rwa [e]

variable (hc : ∀ i, D.CtxCheck d i) (hs : ∀ i, D.SlotCheck c i)
variable [Sound] [d.Good] [CanonicalCosets.Good d c] (p : PreferredFrames d s) (v : View s)

include hc in
private lemma toParent {a b : Slot}
    (hr : Refines c a b (D.atCtx a.port.i)) (ha : p.docks v a.port) :
    p.docks v b.port := by
  obtain ⟨_, _, _, hanc, heq, _⟩ := hc _ ha.valid
  have hb : p.docks v ⟨(D.atCtx a.port.i).prev, a.port.g⟩ := by
    obtain ⟨u,hx,hf,hg⟩ := ha
    exact ⟨u,hx,hf.ancestor hanc,hg⟩
  rw [hr.2.2.2.2, heq]
  exact hb.normalized c

include hc hs in
private lemma chain (k : Idx) (i j : Idx)
    (hij : i < j) (hj : j < D.count)
    (ht : (D.atSlot i).ty = (D.atSlot j).ty)
    (li : (D.atSlot i).lo ≤ k) (ri : k ≤ (D.atSlot i).hi)
    (lj : (D.atSlot j).lo ≤ k) (rj : k ≤ (D.atSlot j).hi) :
    4 ≤ j ∧ i ≤ (D.atSlot j).parent ∧
      (D.atSlot i).lo < (D.atSlot i).hi ∧
      (p.docks v (D.atSlot j).port → p.docks v (D.atSlot i).port) := by
  induction j using (measure (@BitVec.toNat 24)).wf.induction generalizing i with
  | h j ih =>
    have hi := lt_trans hij hj
    have hj4 : 4 ≤ j := by
      by_contra! h
      have u := (hs i hi).2.1 (lt_trans hij h)
      rw [ht] at u
      exact ne_of_lt hij (u.trans ((hs j hj).2.1 h).symm)
    refine ⟨hj4, ?_⟩
    obtain ⟨hp, hr⟩ := (hs j hj).2.2.1 hj4
    have up := D.toParent hc p v hr
    obtain ⟨t, l, r, lt, _⟩ := hr
    have lp := le_trans l lj
    have rp := le_trans rj r
    rcases lt_trichotomy i (D.atSlot j).parent with h | h | h
    · obtain ⟨_, _, a, b⟩ := ih _ hp i h (lt_trans hp hj) (ht.trans t.symm) li ri lp rp
      exact ⟨h.le, a, fun d => b (up d)⟩
    · subst i; exact ⟨le_rfl, lt, up⟩
    · obtain ⟨hi4, le, _⟩ := ih i hij _ h hi (t.trans ht.symm) lp rp li ri
      exfalso
      rcases D.ordered hs i j hi4 hij hj with h | h
      · exact (not_lt_of_ge le) h
      · exact (not_lt_of_ge (le_trans lj ri)) h.2

/-! ## Completeness -/

-- explicit binder order for final specialization
omit hc hs in
theorem complete (he : ∀ k g, D.StepCheck c k g)
    (hc : ∀ i, D.CtxCheck d i) (hs : ∀ i, D.SlotCheck c i) :
    D.Complete p := by
  intro v
  obtain ⟨b, hd, hf, heq⟩ := p.normal_front c v D.epoch
  obtain ⟨j,hj,hb⟩ := D.covers he hc hs b.i hd.valid hf b.g (congrArg Port.g heq)
  change (D.atSlot j).port = b at hb
  subst b
  obtain ⟨hf', ht, _⟩ := hc _ hd.valid
  obtain ⟨_, _, h, ht', hu⟩ := (hs j hj).2.2.2.2 (hf'.trans hf)
  have ty := ht'.trans (ht.trans hd.ty)
  rw [ty] at hu
  refine ⟨_, hu, ?_⟩
  intro i hi ti li ri
  rcases lt_trichotomy i j with l | e | l
  · exact (D.chain hc hs p v _ i j l hj (ti.trans ty.symm) li ri h.le le_rfl).2.2.2 hd
  · subst i; exact hd
  · have a := (D.chain hc hs p v _ j i l hi (ty.trans ti.symm) h.le le_rfl li ri).2.2.1
    exact False.elim (ne_of_lt a h)

end Directory

end OAI.Geometry.PlaneColoring.Band.SupportIntersection
