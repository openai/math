module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Carousel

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

namespace Console

variable (c : Console E V)

def turn (p : HPerm (Feed E)) := c.act (steerLobby p)

theorem turn_center {p : HPerm (Feed E)} (b : Broad p) :
    c.turn p c.center = c.center :=
  c.fix (by brief) (lobby_checks p c.next.le)

theorem turn_note {X Z : Read E B} (x : WideArrow X)
    {p : HPerm (Feed E)} (b : Broad p) (e : ∀ u, X (p u) = Z u) :
    c.turn p (c.note Z) = c.note X :=
  c.pos_route (by brief) (primary_wide x) (by
    standardize with e; exact fun _ => e _)

def line (s : Draw E B) :=
  node spool (fun j => c.center + c.note (coupons s j))

def width (s : Draw E B) (k : ℕˢ) := (c.line s k 0).d (c.line s k 1)

variable [Oven V] {s t : Draw E B} {k a b : ℕˢ}

theorem line_binary : Binary spool (c.line s) := node_binary spool_full (by legal)

@[legal] theorem legal_line : Legal (c.line (B:=B)) := by unfold line; legal
@[legal] theorem legal_width : Legal (c.width (B:=B)) := by unfold width; legal

theorem turn_line (hk : k ≤ spool) (ha : a < 2^k) (x : WideArrow s)
    {p : HPerm (Feed E)} (bp : Broad p)
    (e : ∀ i < 2^(spool-k), ∀ u,
      coupons s (a+2^k*i) (p u) = coupons t (b+2^k*i) u) :
    c.turn p (c.line t k b) = c.line s k a := by
  unfold line node
  rw [spin_bake _ (by legal)]
  refine bake_congr (by legal) (by legal) (fun i hi => ?_)
  have n := join_lt ha hi
  rw [show k+(spool-k)=spool by standardize with hk; omega] at n
  rw [(c.turn p).map_add,c.turn_center bp,c.turn_note (coupon_wide x n) bp (e i hi)]

theorem across (hk : k ≤ spool) (ha : a < 2^k) (hb : b < 2^k) (ne : a ≠ b)
    (x : WideArrow s) (y : WideArrow t) (z : Twin s t) :
    (c.line s k a).d (c.line t k b) = c.width s k := by
  have h : (1:ℕˢ) < 2^k := by standardize with ha hb ne; omega
  have o : (0:ℕˢ) < 2^k := by standardize with h; omega
  obtain ⟨p,bp,e⟩ := hAlign hk h ha hb ne z x y
  rw [← (c.turn p).d,c.turn_line hk o x bp (fun i hi u => (e i hi u).1),
    c.turn_line hk h x bp (fun i hi u => (e i hi u).2)]
  rfl

open Arena.Pt

omit [Oven V] in
private theorem contraction (x y z w : V.Pt) {d : topS.R}
    (a : x.d y = d) (b : x.d z = d) (c : x.d w = d)
    (e : y.d z = d) (f : y.d w = d) (h : z.d w = d) :
    (x.seg y (1/2)).d (z.seg w (1/2)) ^ 2 * 2 ≤ d^2 := by
  have l : (0:topS.R) ≤ 1/2 := by norm_num
  have r : (1:topS.R)/2 ≤ 1 := by norm_num
  have k := z.d_seg_sq w (x.seg y (1/2)) l r
  rw [d_comm,d_comm z,d_comm w,h] at k
  have i := x.d_seg_sq y z l r
  have j := x.d_seg_sq y w l r
  rw [a,b,e] at i
  rw [a,c,f] at j
  linarith

theorem shrink (x : WideArrow s) (hk : k < spool) (h : (1:ℕˢ) < 2^k) :
    (c.width s k)^2 * 2 ≤ (c.width s (k+1))^2 := by
  have o : (0:ℕˢ) < 2^k := by standardize with h; omega
  obtain ⟨l,r⟩ := both_lt h
  obtain ⟨m,n⟩ := both_lt o
  have p : k+1 ≤ spool := by standardize with hk; omega
  rw [width,c.line_binary.step hk o,c.line_binary.step hk h]
  apply contraction
  all_goals
    refine c.across p (by assumption) (by assumption) ?_ x x (.refl _)
    standardize with h; omega
