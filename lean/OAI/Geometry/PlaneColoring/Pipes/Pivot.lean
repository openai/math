module
public import OAI.Geometry.PlaneColoring.Book.Place
public import OAI.Geometry.PlaneColoring.Book.Edge
public import OAI.Geometry.PlaneColoring.Pipes.Ticket

/-!
# Pivoting

Coverage reduces to quiet tickets with a small gap and active tickets meeting a
priority condition. Give priority to an active edge whose two neighbors are active,
breaking ties by spine number.

Moving the root across an active edge preserves failure of coverage. If coverage
fails, we can therefore choose a counterexample of highest priority.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes

open Book Sound

def Ticket.leg (t : Ticket) (r : Bool) : Q := if r then t.b else t.a
def Ticket.top (t : Ticket) (r : Bool) : Q := if r then t.e else t.c

structure Quiet (t : Ticket) : Prop where
  sp : t.sp = quietTag t.a.ty
  gap : t.d ≤ 6
  a : ¬ t.a.on
  b : ¬ t.b.on
  c : t.c = 0
  e : t.e = 0

/-- Note reach in a Match implies: if a leg and its top are on,
so is the other leg. -/
structure Active (t : Ticket) : Prop where
  valid : t.sp.valid
  zero (r : Bool) : ¬ (t.leg r).on → t.top r = 0
  lower (r : Bool) : (t.leg r).on → (t.leg r).sp < t.sp →
    (t.leg (!r)).on ∧ ¬ (t.top r).on

variable {H : Cover} {s : Score H}

namespace Pivot

def Seen (s : Score H) (p : Square → Prop) (x : ℂ) (a b : Ang) : Prop :=
  ∃ sq, p sq ∧ ∃ z i j,
    Match s z sq ∧ (sq.corner i).reached ∧
    z.pos i = x ∧ z.dir i j = a ∧ z.dir i (!j) = b

variable {p : Square → Prop}

lemma Seen.swap {x a b} (h : Seen s p x a b) : Seen s p x b a := by
  obtain ⟨sq, hp, z, i, j, m, hi, hx, ha, hb⟩ := h
  exact ⟨sq, hp, z, i, !j, m, hi, hx, hb, by simpa⟩

lemma Seen.step [Census s] {x a b} (h : Seen s p x a b) (ha : s.active x a) :
    Seen s p (x + dir a) (a + 3) b := by
  obtain ⟨sq, hp, z, i, j, m, hi, rfl, rfl, rfl⟩ := h
  rw [← m.x i hi, ← View.pipe_on, m.pipe] at ha
  exact ⟨sq, hp, z, otherIx i j, j, m, m.reach hi ha, z.pos_other i j,
         z.dir_other i j, z.dir_parallel i j⟩

def Sufficient (s : Score H) (p : Square → Prop) : Prop :=
  ∀ z t, Quiet t ∨ Active t → Match s z t.square → p t.square

def lo (r : Bool) : Ix := if r then 1 else 0
def hi (r : Bool) : Ix := otherIx (lo r) true

lemma cases_ix (i : Ix) : ∃ r, i = lo r ∨ i = hi r := by revert i; decide
lemma other_lo (r : Bool) : otherIx (lo r) false = lo (!r) := by cases r <;> rfl
lemma other_hi (r : Bool) : otherIx (hi r) false = hi (!r) := by cases r <;> rfl

variable [Sound] [Census s]

lemma quiet_aux (hp : Sufficient s p)
    (v : View s) (a b : Ang) (ha : ¬ s.active v.x a) (hb : ¬ s.active v.x b)
    (hg : v.gap a b ≤ 6) : Seen s p v.x a b := by
  rw [← v.pipe_on] at ha hb
  let z : Place := ⟨v.x, a, b, v.f⟩
  let t : Ticket := ⟨v.gap a b, quietTag v.ty, v.pipe a, v.pipe b, 0, 0⟩
  have q : Quiet t := ⟨by simp [t], hg, ha, hb, rfl, rfl⟩
  let c0 : Corner := ⟨true, 0, v.pipe a, v.pipe b⟩
  have e : t.square = ⟨z.gap, c0, Ticket.absent, Ticket.absent, Ticket.absent⟩ := by
    have : ∀ t, ¬ (quietTag t).valid := by decide
    rw [Ticket.square, ite_eq_right (this v.ty)]
    rfl
  have c (i : Ix) : t.square.corner i = if i = 0 then c0 else Ticket.absent := by
    rw [e, Square.corner]; simp
  have iz {i} (h : (t.square.corner i).reached) : i = 0 := by
    rw [c] at h; split at h <;> simp_all only [Ticket.absent, Bool.false_eq_true]
  have cz : t.square.corner 0 = c0 := (c 0).trans (ite_eq_left rfl)
  have x : z.pos 0 = v.x := by change v.x + 0 + 0 = _; simp
  have m : Match s z t.square := by
    refine ⟨v.valid, by rw [e], ?_, ?_⟩
    · intro i h
      obtain rfl := iz h
      rw [cz]
      refine ⟨GI.valid_zero, rfl, v, x.symm, ?_, by intro j; cases j <;> rfl⟩
      apply frame_inj v.valid (valid_comp ..)
      rw [frame_comp, frame_inv, show c0.g = 0 from rfl, frame_zero, inv_one, one_mul]
    · intro i j h hj
      obtain rfl := iz h
      rw [cz] at hj
      cases j
      · exact (ha hj).elim
      · exact (hb hj).elim
  exact ⟨_, hp _ _ (.inl q) m, z, 0, false, m, by rw [cz], x, rfl, rfl⟩

lemma quiet (hp : Sufficient s p)
    (v : View s) (a b : Ang) (ha : ¬ s.active v.x a) (hb : ¬ s.active v.x b) :
    Seen s p v.x a b := by
  have : ∀ d : GapI, d.valid → d ≤ 6 ∨ d.flip ≤ 6 := by decide
  rcases this _ (v.valid_gap a b) with h | h
  · exact quiet_aux hp v a b ha hb h
  · rw [← v.gap_swap] at h
    exact (quiet_aux hp v b a hb ha h).swap

/-- Orient an active edge as pivot. -/
lemma through (v : View s) (a : Ang) (ha : (v.pipe a).on) :
    ∃ (e : Edge s) (r : Bool), e.sp = (v.pipe a).sp ∧ (e.v r).x = v.x ∧ e.angle r = a := by
  obtain ⟨r, g, hg, hq⟩ := pivot_exists ha
  rw [View.pipe_ty] at hg
  rw [← v.pipe_turn g hg] at hq
  obtain ⟨e, hsp, hv, ha'⟩ := Edge.through (valid_sp _) _ _ _ hq
  exact ⟨e, r, hsp, by rw [hv, View.x_turn], ha'⟩

lemma square_lo (t : Ticket) (h : t.sp.valid) (r : Bool) :
    t.square.corner (lo r) = ⟨true, t.sp.g r, t.sp.pivot r, t.leg r⟩ := by
  rw [Ticket.square, ite_eq_left h]
  cases r
  · rfl
  · rw [(pivot_true h).1, (pivot_true h).2]; rfl

lemma square_hi (t : Ticket) (h : t.sp.valid) (r : Bool) :
    t.square.corner (hi r) =
      if (t.leg r).on then
        ⟨true, (t.sp.g r).comp (t.leg r).g, t.top r, (t.leg r).back⟩
      else Ticket.absent := by
  rw [Ticket.square, ite_eq_left h]
  cases r
  · have : (t.sp.g false).comp (t.leg false).g = (t.leg false).g :=
      frame_inj (valid_comp ..) (valid_g _) (by rw [frame_comp, Spine.g_false, frame_zero, one_mul])
    rw [this]; rfl
  · rw [(pivot_true h).2]; rfl

variable (e : Edge s) (b : Ang)

def leg (r : Bool) : Q := (e.v r).pipe b

def Both : Prop := ∀ r, (leg e b r).on

open scoped Classical in
def rank : ℕ := e.sp.toNat + if Both e b then 0 else 128

def Good : Prop := ∀ r, Seen s p (e.v r).x (e.angle r) b

lemma good (r : Bool) (h : Seen s p (e.v r).x (e.angle r) b) : Good (p := p) e b := by
  intro t
  rcases show t = r ∨ t = !r by cases t <;> cases r <;> decide with rfl | rfl
  · exact h
  · rw [e.x_not, e.angle_not]
    exact h.step ((View.pipe_on ..).mp (e.on r))

def top (r : Bool) : Q :=
  if h : (leg e b r).on then ((e.v r).next b h).pipe (e.angle r) else 0

def Best : Prop := ∀ r, (leg e b r).on →
   ((top e b r).on → Both e b) ∧
   ((leg e b r).sp < e.sp → Both e b ∧ ¬ (top e b r).on)

lemma best
    (ih : ∀ e' : Edge s, ∀ b', rank e' b' < rank e b → Good (p := p) e' b')
    (h : ¬ Good (p := p) e b) : Best e b := by
  intro r hr
  obtain ⟨f, t, hsp, hx, ha⟩ := through (e.v r) b hr
  have hi : rank e b ≤ rank f (e.angle r) := by
    by_contra! hi
    have := ih _ _ hi t
    rw [hx, ha] at this
    exact h (good _ _ r this.swap)
  have ht (he : (top e b r).on) : Both f (e.angle r) := by
    intro u
    rw [leg, View.pipe_on]
    rcases show u = t ∨ u = !t by cases u <;> cases t <;> decide with rfl | rfl
    · rw [hx, ← View.pipe_on]
      exact e.on _
    · rw [f.x_not, hx, ha]
      rw [top, dite_eq_left hr, View.pipe_on] at he
      exact he
  change f.sp = (leg e b r).sp at hsp
  rw [← hsp]
  have u : f.sp.toNat < 128 := BitVec.isLt _
  rw [rank, rank] at hi
  constructor
  · intro he; rw [ite_eq_left (ht he)] at hi
    split at hi <;> omega
  · intro l
    change f.sp.toNat < e.sp.toNat at l
    constructor
    · split at hi
      · assumption
      · split at hi <;> omega
    · intro he
      rw [ite_eq_left (ht he)] at hi
      omega

def place : Place := ⟨(e.v false).x, e.a, b, e.f⟩

def ticket : Ticket :=
  ⟨(place e b).gap, e.sp, leg e b false, leg e b true, top e b false, top e b true⟩

lemma active (h : Best e b) : Active (ticket e b) := by
  have el (r) : (ticket e b).leg r = leg e b r := by cases r <;> rfl
  have et (r) : (ticket e b).top r = top e b r := by cases r <;> rfl
  refine ⟨e.valid, ?_, ?_⟩
  · intro r; rw [el, et]; intro hr; rw [top, dite_eq_right hr]
  · intro r; rw [el, el, et]
    intro hr l
    obtain ⟨ha, hb⟩ := (h r hr).2 l
    exact ⟨ha _, hb⟩

lemma corner_lo (r : Bool) :
    (ticket e b).square.corner (lo r) = ⟨true, e.sp.g r, e.sp.pivot r, leg e b r⟩ := by
  rw [square_lo _ e.valid]
  cases r <;> rfl

lemma corner_hi (r : Bool) :
    (ticket e b).square.corner (hi r) =
      if (leg e b r).on then
        ⟨true, (e.sp.g r).comp (leg e b r).g, top e b r, (leg e b r).back⟩
      else Ticket.absent := by
  rw [square_hi _ e.valid]
  cases r <;> rfl

lemma reach_hi (r : Bool) :
    ((ticket e b).square.corner (hi r)).reached ↔ (leg e b r).on := by
  rw [corner_hi]
  split <;> simp_all [Ticket.absent]

omit [Sound] [Census s] in
lemma x_lo (r : Bool) : (place e b).pos (lo r) = (e.v r).x := by
  have h : (place e b).pos (lo false) = (e.v false).x := by
    change (e.v false).x + 0 + 0 = _; simp
  cases r
  · exact h
  · rw [show lo true = otherIx (lo false) false from rfl, Place.pos_other, h, e.dest]; rfl

omit [Sound] [Census s] in
lemma angle_lo (r : Bool) : (place e b).dir (lo r) false = e.angle r := by cases r <;> rfl

omit [Sound] [Census s] in
lemma dir_lo (r : Bool) : (place e b).dir (lo r) true = b := by cases r <;> rfl

lemma realization (h : Best e b) : Match s (place e b) (ticket e b).square where
  valid := (e.v false).valid
  gap := by unfold ticket; rw [Ticket.square, ite_eq_left e.valid]
  corner := by
    intro i hi
    obtain ⟨r, rfl | rfl⟩ := cases_ix i
    · rw [corner_lo]
      refine ⟨Spine.g_valid e.valid _, Spine.g_rev e.valid _, e.v r,
              (x_lo ..).symm, ?_, ?_⟩
      · apply frame_inj (e.v r).valid (valid_comp ..)
        rw [frame_comp, frame_inv]; exact e.frame_eq r
      · intro j
        cases j
        · rw [angle_lo]; exact e.pipe r
        · rw [dir_lo]; rfl
    · rw [reach_hi] at hi
      rw [corner_hi, ite_eq_left hi]
      refine ⟨valid_comp .., ?_, (e.v r).next b hi, ?_, ?_, ?_⟩
      · change ((e.sp.g r).comp _).frame.rev = _
        rw [frame_comp]
        simp [Spine.g_rev e.valid]
      · rw [Pivot.hi, Place.pos_other, x_lo, dir_lo, View.x_next (e.v r) b hi]
      · apply frame_inj (View.valid _) (valid_comp ..)
        change _ = ((((e.sp.g r).comp (leg e b r).g).inv).comp e.f).frame
        rw [View.f_next (e.v r) b hi, frame_comp, frame_inv, e.frame_eq r,
            frame_comp, frame_inv, frame_comp, mul_inv_rev, mul_assoc]
        rfl
      · intro j
        cases j
        · rw [show (place e b).dir (Pivot.hi r) false = e.angle r from by cases r <;> rfl,
              top, dite_eq_left hi]
          rfl
        · rw [Pivot.hi, Place.dir_other, dir_lo, View.next_pipe (e.v r) b hi]
          rfl
  reach := by
    intro i j hi hj
    obtain ⟨r, rfl | rfl⟩ := cases_ix i
    · cases j
      · rw [other_lo, corner_lo]
      · rw [corner_lo] at hj
        exact (reach_hi ..).mpr hj
    · cases j
      · rw [reach_hi] at hi
        rw [corner_hi, ite_eq_left hi] at hj
        rw [other_hi, reach_hi]
        exact (h r hi).1 hj _
      · rw [Pivot.hi, otherIx_otherIx, corner_lo]

theorem all_good (hp : Sufficient s p) : Good (p := p) e b := by
  induction hn : rank e b using Nat.strong_induction_on generalizing e b with
  | h n ih =>
    by_contra hb
    have h : Best e b := best _ _ (fun _ _ l => ih _ (hn ▸ l) _ _ rfl) hb
    have m := realization e b h
    have ok := hp _ _ (.inr (active e b h)) m
    exact hb fun r => ⟨_, ok, _, lo r, false, m, by rw [corner_lo],
      x_lo .., angle_lo .., dir_lo ..⟩

lemma seen_active (hp : Sufficient s p) (v : View s) (a b : Ang) (h : s.active v.x a) :
    Seen s p v.x a b := by
  obtain ⟨e, r, _, hx, ha⟩ := through v a ((v.pipe_on _).mpr h)
  rw [← hx, ← ha]; exact all_good e b hp r

theorem coverage (hp : Sufficient s p) : Coverage s p := by
  intro x hx a b
  obtain ⟨v, rfl⟩ := Census.has_view (s := s) hx
  by_cases ha : s.active v.x a
  · exact seen_active hp v a b ha
  by_cases hb : s.active v.x b
  · exact (seen_active hp v b a hb).swap
  exact quiet hp v a b ha hb

end Pivot
end OAI.Geometry.PlaneColoring.Pipes
