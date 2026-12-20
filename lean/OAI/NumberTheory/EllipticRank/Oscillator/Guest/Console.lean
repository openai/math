module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Stay
public import OAI.NumberTheory.EllipticRank.Oscillator.Body.Glowing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open Menu

/-- Quarry with a spectator recipe (the `score` up to beat count `n`).
The intended construction touches only the first `n` guest rooms —
`fix` captures invariance under suitable permutations fixing those rooms.
No stabilization condition yet (see `Tuned`). -/
structure Console (E : EC.Env) (V : A.Obj) extends Quarry E V where
  score : Score E
  n : ℕˢ
  next : n < Radio.rooms
  last : n < breaths
  warm : toQuarry.Warm (annex E) (toHorn.run score n)
  fix {p} : Broad p → ChecksIn p n →
    toHorn.act p (toHorn.run score n) = toHorn.run score n

/-- Spectator point. -/
def Console.center (c : Console E V) := c.run c.score c.n

variable {m : Menu E}

namespace Quarry

variable (q : Quarry E V)

theorem pos_route {p : HPerm (Source E)} (b : Broad p)
    {X : Source E ⟶ᵢ B} (x : WideArrow X) {Z : Source E ⟶ᵢ B}
    (e : ∀ u, X (p u) = Z u) :
    q.act p (q.pos Z) = q.pos X := by
  rw [show Z = opack (fun u => X (p u)) by standardize with e; exact (funext e).symm]
  exact (q.gold.transport p x b).1

@[internal] def book (s : m.Stay) : Score E :=
  (opack fun t : m.Stay => opack fun i => opack fun j => q.emit (visit i (strip t i j))) s

def home (s : m.Stay) := q.run (q.book s) (len s)

@[legal] theorem legal_home : Legal (fun s : m.Stay => q.home s) := by
  unfold home; legal

theorem booking (s : m.Stay) {i} (hi : i < len s) (j) :
    WideArrow (visit i (strip s i j)) ∧
      q.chip (q.book s i j) = q.pos (visit i (strip s i j)) := by
  have u := hi.trans_le ((length s).trans limit_rooms)
  have b := broad_room u
  have x := m.name (mem s i j)
  have v : WideArrow (visit i (strip s i j)) := by
    generalize strip s i j = X at x ⊢
    brief
  refine ⟨v,?_⟩
  rw [show q.book s i j = q.emit (visit i (strip s i j)) by standardize; rfl]
  exact q.gold.flash v (by rw [visit_h u]; trop [m.small (mem s i j)])

variable [Oven V]

theorem warm_home (s : m.Stay) : q.Warm (annex E) (q.home s) := by
  refine warm_run ((length s).trans limit_breaths.le) _ (fun i hi j _ => ?_)
  rw [(q.booking s hi j).2]
  exact (q.warm_pos _ (q.booking s hi j).1).mono (visit_annex
    (hi.trans_le ((length s).trans limit_rooms)) _)

def console (s : m.Stay) (p : len s < Stove.limit) : Console E V where
  toQuarry := q
  score := q.book s
  n := len s
  next := p.trans_le limit_rooms
  last := p.trans limit_breaths
  warm := q.warm_home s
  fix b hp := by
    refine q.run_act _ _ (p.trans limit_breaths).le _ (fun i hi j _ => ?_)
    rw [(q.booking s hi j).2]
    apply q.pos_route b (q.booking s hi j).1
    have k := hp i hi
    standardize with k
    exact fun x => congrArg _ (k x)

theorem home_extend (s : m.Stay) (p : len s < Stove.limit) {u : Session E}
    (g : Swift full u) :
    ∃ t : m.Stay, len t = len s + 1 ∧
      q.home t = update full (fun j => q.pos (visit (len s) (u j))) (q.home s) := by
  obtain ⟨t,l,a,b⟩ := extend s p g
  refine ⟨t,l,?_⟩
  have bl := p.trans limit_breaths
  have tl : len s < len t := by rw [l]; standardize; omega
  have r : q.run (q.book t) (len s) = q.home s := by
    refine q.run_congr _ _ bl.le (fun i hi j _ => ?_)
    rw [(q.booking t (hi.trans tl) j).2,(q.booking s hi j).2,a i hi]
  rw [home,l,(q.runs _).2 _ bl,r]
  refine update_congr (by legal) (by legal) (fun j hj => ?_) _
  rw [(q.booking _ tl j).2,b j hj]
