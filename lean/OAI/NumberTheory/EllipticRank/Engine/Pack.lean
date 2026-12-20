module
public import OAI.NumberTheory.EllipticRank.Engine.Signals
public import OAI.NumberTheory.EllipticRank.Engine.LiveMany

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

variable {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}

namespace Motor
open Knobs
variable (H)

def rods (x : ∀ j, H.Signal (W j)) : J ⟶ᵢ exprs (H.port (pi W)) :=
  opack fun j => H.send (single W j) (x j)

/-- Tuple of expressions as expression (for legal input). -/
def pack (x : ∀ j, H.Signal (W j)) : H.Signal (pi W) :=
  haveI := G.small_hFinite J
  Expr.sum (HFinset.univ J) (H.rods x)

@[legal] theorem legal_pack : Legal (@pack _ _ _ _ H) := by unfold pack rods; legal

variable (hw : Legal W)
include hw

theorem pack_ext (x y : H.Signal (pi W))
    (e : ∀ j, H.send (eval W j) x = H.send (eval W j) y) :
    x = y := by
  apply sub_eq_zero.mp
  ext k t i
  rw [Expr.row_zero]
  apply H.route_faithful hw
  intro j
  have l : H.send (eval W j) (x-y) = 0 := by rw [send_sub,e,sub_self]
  simpa only [send,Expr.row_map,Expr.row_zero] using congrArg (fun z => Expr.row z k t i) l

variable {x : ∀ j, H.Signal (W j)} (hx : Legal x)
include hx

theorem rod (j) : H.rods x j = H.send (single W j) (x j) :=
  opack_apply (by legal) j

theorem pack_eval (j) : H.send (eval W j) (H.pack x) = x j := by
  have := G.small_hFinite J
  unfold pack send
  have l : Legal (fun i => (H.route (eval W j)).map (H.rods x i)) := by unfold rods; legal
  rw [Expr.map_sum,Expr.sum_single _ _ j (HFinset.mem_univ _)]
  · rw [opack_apply l,H.rod hw hx]
    change H.send _ _ = _
    rw [← send_comp,Coherent.eval_single_self hw,H.send_id]
  · intro i n
    rw [opack_apply l,H.rod hw hx]
    change H.send _ _ = _
    rw [← send_comp,Coherent.eval_single_of_ne (Ne.symm n) hw,H.zero_send]

theorem pack_good (p : ∀ j, b.Good (x j)) : b.Good (H.pack x) :=
  b.good_sum _ _ (fun j => by rw [H.rod hw hx]; exact (p j).send _)

variable [o.q.Small J]

theorem pack_live (p : ∀ j, H.Live o (x j)) : H.Live o (H.pack x) :=
  Live.sum _ _ (fun j => by rw [H.rod hw hx]; exact (p j).send _)

theorem pack_silent (p : ∀ j, H.Live o (x j))
    (h : ∀ j, H.Silent o {see (H.eye (W j)) 0 (x j)}) :
    H.Silent o {see (H.eye (pi W)) 0 (H.pack x)} :=
  Silent.sum _ _
    (fun j => by rw [H.rod hw hx]; exact (p j).send _)
    (H.sense_eye _) (by trop)
    (fun j => by rw [H.rod hw hx]; exact (h j).send _)
