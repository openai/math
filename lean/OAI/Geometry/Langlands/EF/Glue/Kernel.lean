module

public import OAI.Geometry.Langlands.EF.Glue.Shapes
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.XorOps

/-!
# Shrink input tensor
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

variable (s : Scale) (k : ℕ) (β : Type)

abbrev YLane := s.Core → Assembly.In s k β
abbrev Pins := Assembly.Workers s → Assembly.In s k β
abbrev Body := (s.Lane → SLane s × YLane s k β) → ℤ

variable {s k β}

def evalBody (t : Body s k β) (τ : Label s) (y : Pins s k β) : ℚ :=
  t (fun l => (τ l, fun i => y (l,i)))

namespace Kernel

variable (s k β)

-- Joint pins to be contracted
abbrev Joint := (Exterior s k × PLane s) × YLane s k β

variable {s k β}

def link (x : Joint s k β) : ALane s × Exterior s k × YLane s k β :=
  let (((r,d,_,a,_),p),y) := x
  (a,(r,d,p),y)

def body (x : Joint s k β) : SLane s × YLane s k β :=
  let (((_,_,_,_,τ),_),y) := x
  (τ,y)

def side (x : Joint s k β) : ULane s × DLane s :=
  let (((_,d,q,_,_),p),_) := x
  ((q,p),d)

end Kernel
open Kernel

variable [Bits β]

def T (w : Shell s k β) (t : Body s k β) (r : Frame s k) (d : Code s)
    (a : Dial s) (p : State s) (τ : Label s) : ℚ :=
  ∑ᶠ y, w.link a (port r d p) y * evalBody t τ y

variable (w : Shell s k β) (t : Body s k β) (u : Board s)

def joined (x : s.Lane → Joint s k β) : ℤ :=
  w.link (fun l => (link (x l)).1) (fun l => (link (x l)).2.1)
      (fun i => (link (x i.1)).2.2 i.2)
    * t (fun l => body (x l))
    * u (fun l => side (x l))

/-- Trivalent replicated tensor to which we'll apply shrink. -/
def N (x : s.Lane → Exterior s k) : ℤ :=
  ∑ᶠ p : s.Lane → PLane s, ∑ᶠ y : s.Lane → YLane s k β,
    joined w t u (fun l => ((x l, p l), y l))

theorem con (r d q a τ) :
    (N w t u (port r d (q,a,τ)) : ℚ) = ∑ᶠ p, T w t r d a p τ * U u d q p := by
  symm
  rw [N, FS.intCast_sum]
  refine FS.sum_equiv lanes fun p => ?_
  rw [T, FS.sum_mul, FS.intCast_sum]
  refine FS.sum_equiv (Equiv.curry ..) fun y => ?_
  rw [joined, Int.cast_mul, Int.cast_mul]
  rfl

def inputVol (s : Scale) (k : ℕ) : ℕ :=
  s.e*s.t^8 / s.H + s.e*s.t^16 / s.H + s.e / s.H +
    s.T / s.H * (k*2*s.r + s.r*s.t) + width (PLane s)

theorem xv_N (ht : XV (s.e*s.t^16 / s.H) t) (hu : XV (s.e / s.H) u) :
    XV (inputVol s k) (N w t u) := by
  -- wire access to exterior frame, code, state, hidden state
  have ex : Rewire (fun x : Joint s k β => x.1.1) := .comp .fst .fst
  have d := Rewire.comp .fst (.comp .snd ex)
  have st := Rewire.comp .snd (.comp .snd ex)
  have p : Rewire (fun x : Joint s k β => x.1.2) := .comp .snd .fst
  have rl : Rewire (@link s k β) :=
    .pair (.comp .fst (.comp .snd st))
      (.pair (.pair (.comp .fst ex) (.pair d p)) .snd)
  have rb : Rewire (@body s k β) := .pair (.comp .snd (.comp .snd st)) .snd
  have rs : Rewire (@side s k β) := .pair (.pair (.comp .fst st) p) d
  have j := ((w.xv.rewire rl).mul (ht.rewire rb)).mul (hu.rewire rs)
  refine j.trace.trace.mono ?_
  unfold inputVol
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  simp
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left w.small _)

end OAI.Geometry.Langlands.EF.Glue
