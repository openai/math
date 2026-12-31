module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stretch

/-!
# Tight plays in both systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open Arith PF PF.Skin
open scoped PrimeCentral
open Tensor (Format)

section
variable {B : Base} {N L : Type} [B.R.BsClosed]

/-- Play with memory also bounded (before specialization). -/
def Trim (x : Play B N L) : Prop :=
  ∀ l j, Tight (generic B.ground) x.A x.B (x.f l j)

theorem trim_dilated {x : Play B N L} (hx : Trim x) {t : ℝ} (ht : 0 ≤ t) :
    Trim (x.dilated ht) := by
  intro l j
  exact ⟨_, _, (hx l j).small.mapTime (fun _ _ h => mul_le_mul_of_nonneg_left h ht)⟩
end

variable {B : Base} {N L : Type}
  [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [B.R.BsClosed]
  [Nontrivial N] [Literal.BridgeTheorem]
  {X : Roster B N} (T : Station X)

set_option backward.isDefEq.respectTransparency.types false in
omit [Nontrivial N] [Literal.BridgeTheorem] in
def smallTrial {x : Play B N L} (hx : Trim x) (p : Nat.Primes) :
    Trial (RayStar N) (allGood (prime B p)) L :=
  ⟨_, _, _, _, _, legal_small (prime B p) x.legal.source x.legal.target x.F x.s
    (fun l j => atPlace (post B p) (x.f l j)) x.legal.scores
    (fun l j => (hx l j).spec (post B p))⟩

variable [Finite L]

set_option backward.isDefEq.respectTransparency.types false in
def render (x : Play B N L) : (stage T).samples.Pack L :=
  fun p i => token (data T p i) x.legal.source x.legal.target x.F x.s
    (fun l j => atPlace (post B p) (x.f l j))

set_option backward.isDefEq.respectTransparency.types false in
def play (x : Play B N L) (t : ℝ) : (stage T).samples.Pack L :=
  fun p i => token (data T p i) (A := x.A.mapTime (t * ·)) (D := x.B.mapTime (t * ·))
    x.legal.source x.legal.target (x.F.map (Book.dilate t)) (fun j => t * x.s j)
    (fun l j => atPlace (post B p) (x.f l j))

variable {x : Play B N L}

set_option backward.isDefEq.respectTransparency.types false in
theorem linked_render (hx : Trim x) : (stage T).Linked (render T x) (T.render x) :=
  fun p i => match_token (data T p i) _ _ _ _ _ x.legal.scores
    (fun l j => (hx l j).spec (post B p))

theorem played (hx : Trim x) {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes) (i : X.world p) :
    play T x t p i = (data T p i).D.ofTrial ((smallTrial hx p).dilated ht) :=
  (data T p i).D.token_eq ((smallTrial hx p).dilated ht).legal

theorem play_one (x : Play B N L) : play T x 1 = render T x :=
  congrArg (render T) x.dilated_one

theorem tracks (hx : Trim x) : (stage T).Tracks (play T x) (T.play x) := by
  refine ⟨?_, fun t ht => linked_render T (trim_dilated hx ht)⟩
  intro ι _ w s hs p i
  have ht := (w.bary_const (0 : ℝ)).ge.trans (w.bary_mono hs)
  rw [played T hx ht, show (fun j => play T x (s j) p i) =
    (fun j => (data T p i).D.ofTrial ((smallTrial hx p).dilated (hs j))) from funext fun j => played T hx (hs j) p i]
  exact (data T p i).D.blend_dilated _ w s hs ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
