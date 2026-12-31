module

public import OAI.Geometry.PlaneColoring.Band.SupportIntersection.Directory
public import OAI.Geometry.PlaneColoring.Band.Projections

/-!
# Voting by support intersection

At a given end of a given spine, consider the set of possible interval
addresses of a physical edge displaying some ray. Two rays on one edge
require their support sets to intersect.

Certificate: build a DAG of exclusions by address interval. At leaves,
project to ports via the interval directory. Internal steps join adjacent
or overlapping intervals. To share subproofs, weaken "two rays" to "two
selectors" (partial descriptions of rays). In particular we can forget
either ray and can project a ray to its label as seen from this end.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.SupportIntersection

open Book Pipes SIMD

structure Selector where
  label : Bool
  q : Q
  δ : GapI
  ray : Bool
  id : RayId
deriving Codec

/-- If a constraint is enabled in the second selector, it must be present
and the same in the first. -/
def Selector.to (a b : Selector) : Prop :=
  (b.label → a.label ∧ a.q = b.q ∧ a.δ = b.δ) ∧
  (b.ray → a.ray ∧ a.id = b.id)

theorem Selector.to.trans {a b c : Selector}
    (h : a.to b) (k : b.to c) : a.to c := by
  constructor
  · intro hc
    obtain ⟨hb,hq,hg⟩ := k.1 hc
    obtain ⟨ha,x,y⟩ := h.1 hb
    exact ⟨ha,x.trans hq,y.trans hg⟩
  · intro hc
    obtain ⟨hb,hid⟩ := k.2 hc
    obtain ⟨ha,x⟩ := h.2 hb
    exact ⟨ha,x.trans hid⟩

/-- Selectors need not match in order. -/
def weak (a b x y : Selector) : Prop :=
  (a.to x ∨ b.to x) ∧ (a.to y ∨ b.to y)

structure Key where
  sp : Spine
  r : Bool
  lo : Idx
  hi : Idx
  left : Selector
  right : Selector
deriving Codec

def agrees (k a : Key) : Prop :=
  k.sp = a.sp ∧ k.r = a.r ∧ weak k.left k.right a.left a.right

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants) (D : Directory)

def exactSelector (r : Bool) (x : RayId) : Selector :=
  ⟨true, (A.ray x).q r, (A.ray x).gap r, true, x⟩

def Shows (e : Edge s) (r : Bool) (a : Selector) : Prop :=
  ∃ θ, (exactSelector A r (A.rid e θ)).to a

variable {A p D} in
theorem shows_weak {e : Edge s} {r : Bool} {a b x y : Selector}
    (ha : Shows A e r a) (hb : Shows A e r b)
    (h : weak a b x y) : Shows A e r x ∧ Shows A e r y := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  constructor
  · exact h.1.elim (fun h => ⟨i,hi.trans h⟩) (fun h => ⟨j,hj.trans h⟩)
  · exact h.2.elim (fun h => ⟨i,hi.trans h⟩) (fun h => ⟨j,hj.trans h⟩)

/-! ## Predicates -/

def Cross (sp : Spine) (x y : RayId) : Prop :=
  ∃ e : Edge s, ∃ θ φ, e.sp = sp ∧ A.rid e θ = x ∧ A.rid e φ = y

def Seen (k : Key) : Prop :=
  ∃ e : Edge s, ∃ i, e.sp = k.sp ∧
    Shows A e k.r k.left ∧ Shows A e k.r k.right ∧
    D.Address p (e.v k.r) i ∧ k.lo ≤ i ∧ i ≤ k.hi

def width (k : Key) : Nat := k.hi.toNat - k.lo.toNat

/-! ## Rules -/

variable [Sound] [Census s]

variable [A.Correct] [A.Good s] in
theorem pair (l : Link) (x : RayId) (δ : GapI) (y : RayId) :
    (edgeSetup A p w).Pair l x δ y →
    Cross (s := s) A l.sp (if x < y then x else y) (if x < y then y else x) := by
  rw [edge_pair_iff]
  rintro ⟨e,θ,φ,h,rfl,_,rfl⟩
  split
  · exact ⟨e,θ,φ,h.sp,rfl,rfl⟩
  · exact ⟨e,φ,θ,h.sp,rfl,rfl⟩

theorem seen (hc : D.Complete p) (sp : Spine) (x y : RayId) (k : Key) :
    Cross (s := s) A sp x y →
    (k.sp = sp ∧ k.lo = 0 ∧ k.hi = D.upper (sp.ty k.r) ∧
     weak (exactSelector A k.r x) (exactSelector A k.r y) k.left k.right) →
    Seen A p D k := by
  rintro ⟨e,θ,φ,rfl,rfl,rfl⟩ ⟨hs,hl,hr,hw⟩
  obtain ⟨i,hi⟩ := hc (e.v k.r)
  have hb (θ : Ang) : Shows A e k.r (exactSelector A k.r (A.rid e θ)) :=
    ⟨θ, (fun h => ⟨h,rfl,rfl⟩), (fun h => ⟨h,rfl⟩)⟩
  obtain ⟨h₀,h₁⟩ := shows_weak (hb θ) (hb φ) hw
  refine ⟨e,i,hs.symm,h₀,h₁,hi,?_,?_⟩
  · rw [hl]; exact Nat.zero_le _
  · rw [hr, ← Edge.ty]; exact hi.1

def combine (k a b : Key) : Prop :=
  agrees k a ∧ agrees k b ∧
  k.lo = a.lo ∧ k.hi = b.hi ∧
  a.hi < b.hi ∧ a.lo < b.lo ∧ b.lo ≤ a.hi + 1

omit [Sound] [Census s] in
theorem join (k a b : Key) :
    Seen A p D k →
    ∃ right : Bool, combine k a b →
      (right = false → width a < width k ∧ Seen A p D a) ∧
      (right = true → width b < width k ∧ Seen A p D b) := by
  rintro ⟨e,i,hs,h₀,h₁,hi,hl,hr⟩
  have one (a : Key) (ha : agrees k a) (hal : a.lo ≤ i) (har : i ≤ a.hi) :
      Seen A p D a := by
    obtain ⟨es,er,hw⟩ := ha
    obtain ⟨x,y⟩ := shows_weak h₀ h₁ hw
    rw [er] at x y hi
    exact ⟨e,i,hs.trans es,x,y,hi,hal,har⟩
  by_cases hai : i ≤ a.hi
  · refine ⟨false, ?_⟩
    rintro ⟨ha,hb,kl,kr,ll,lr,lc⟩
    refine ⟨fun _ => ⟨?_, one a ha (kl ▸ hl) hai⟩, by simp⟩
    unfold width
    bv_omega
  · refine ⟨true, ?_⟩
    rintro ⟨ha,hb,kl,kr,ll,lr,lc⟩
    refine ⟨by simp, fun _ => ⟨?_, one b hb (by bv_omega) (kr ▸ hr)⟩⟩
    unfold width
    bv_omega

def via (k : Key) (j : Idx) : Prop :=
  j < D.count ∧ (D.atSlot j).ty = k.sp.ty k.r ∧
  (D.atSlot j).lo ≤ k.lo ∧ k.hi ≤ (D.atSlot j).hi

variable {A p D} in
private theorem dock {k : Key} {j : Idx}
    (h : Seen A p D k) (hv : via D k j) :
    ∃ e : Edge s, e.sp = k.sp ∧ Shows A e k.r k.left ∧
      p.docks (e.v k.r) (D.atSlot j).port := by
  obtain ⟨e,i,hs,h₀,_,hi,hl,hr⟩ := h
  obtain ⟨hj,ht,l,r⟩ := hv
  rw [← hs, ← Edge.ty] at ht
  exact ⟨e,hs,h₀,hi.2 j hj ht (Nat.le_trans l hl) (Nat.le_trans hr r)⟩

variable {A p D} in
variable [d.Good] in
private theorem via_link {k : Key} {j : Idx}
    (h : Seen A p D k) (hv : via D k j) :
    ∃ e : Edge s, Shows A e k.r k.left ∧
      Linked A p w e (Projections.half d k.sp k.r (D.atSlot j).port) := by
  obtain ⟨e,hs,h₀,hd⟩ := dock h hv
  refine ⟨e,h₀,hs,fun r => ?_,meets_any ..⟩
  have hr := p.docks_root (e.v r)
  rw [Edge.ty,hs] at hr
  generalize k.r = b at hd ⊢
  cases b <;> cases r <;> assumption

variable [d.Good] [A.Correct] [A.Good s]

theorem has (k : Key) (j : Idx) :
    Seen A p D k → via D k j →
    (edgeSetup A p w).Has (Projections.half d k.sp k.r (D.atSlot j).port) := by
  intro h hv
  obtain ⟨_,_,hl⟩ := via_link w h hv
  exact hl.has

theorem ray (k : Key) (j : Idx) :
    Seen A p D k → via D k j ∧ k.left.ray →
    (edgeSetup A p w).Sym (Projections.half d k.sp k.r (D.atSlot j).port) k.left.id := by
  rintro h ⟨hv,hr⟩
  obtain ⟨e,⟨θ,hθ⟩,hl⟩ := via_link w h hv
  have he : A.rid e θ = k.left.id := (hθ.2 hr).2
  rw [← he]
  exact hl.sym θ

theorem label (k : Key) (j : Idx) :
    Seen A p D k → via D k j ∧ k.left.label →
    p.node.Pair (D.atSlot j).port.i
      ((D.atSlot j).port.g.q (k.sp.pivot k.r))
      ((D.atSlot j).port.g.gap k.left.δ)
      ((D.atSlot j).port.g.q k.left.q) := by
  rintro h ⟨hv,hl⟩
  obtain ⟨e,hs,⟨θ,hθ⟩,hd⟩ := dock h hv
  obtain ⟨_,hq,hg⟩ := hθ.1 hl
  refine PreferredFrames.node_pair.mpr ⟨_, e.angle k.r, θ, hd.fit, ?_⟩
  rw [PreferredFrames.docks.dst, View.pipe_turn, Edge.pipe, View.gap_turn, View.pipe_turn,
      hs, ← hq, ← hg, exactSelector, Atlas.ray_rid]
  simp only [Edge.gap_ray, Edge.q_ray, and_self]

end OAI.Geometry.PlaneColoring.Band.SupportIntersection
