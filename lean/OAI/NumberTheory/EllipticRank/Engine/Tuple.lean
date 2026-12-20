module
public import OAI.NumberTheory.EllipticRank.Engine.Point
public import OAI.NumberTheory.EllipticRank.Engine.Pack
public import OAI.NumberTheory.RankCircuits.NSA.Select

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

namespace Motor.Point
open Knobs

variable {J : NSA.Obj.{0}} [o.q.Small J] {W : J → K.Wire}

theorem tuple_ext (h : Legal W) (p q : H.Point o (pi W))
    (e : ∀ j, H.act (eval W j) p = H.act (eval W j) q) :
    p = q := by
  have := o.small J
  obtain ⟨x,hx,rfl⟩ := p.rep
  obtain ⟨y,hy,rfl⟩ := q.rep
  rw [hx.snap_eq hy]
  let z j := H.send (eval W j) (x-y)
  have l : Legal z := by unfold z; legal
  rw [show x-y = H.pack z from (H.pack_ext h _ _ (H.pack_eval h l)).symm]
  refine H.pack_silent h l (fun j => (hx.sub hy).send _) (fun j => ?_)
  unfold z
  rw [send_sub,← (hx.send _).snap_eq (hy.send _),← hx.act,← hy.act,e]

open Classical in
def tuple {J : NSA.Obj.{0}} [o.q.Small J] {W : J → K.Wire}
    (a : ∀ j, H.Point o (W j)) : H.Point o (pi W) :=
  if h : ∃ p, ∀ j, H.act (eval W j) p = a j then h.choose else 0

theorem tuple_eval (h : Legal W) {a : ∀ j, H.Point o (W j)} (ha : Legal a) (j : J) :
    H.act (eval W j) (tuple a) = a j := by
  have := o.small J
  have ex : ∃ p, ∀ j, H.act (eval W j) p = a j := by
    obtain ⟨x,l,hx,rfl⟩ := rep_point ha
    exact ⟨H.snap o (H.pack x),fun i => by rw [(H.pack_live h l hx).act,H.pack_eval h l]⟩
  rw [tuple,dite_eq_left ex]; exact ex.choose_spec j

@[legal] theorem legal_tuple : Legal (@Motor.Point.tuple _ _ _ _ H o) := by
  legal_intro I J hJ sm hsm W hW a ha
  have : ∀ i, G.Small (J i) := fun _ => o.small _
  obtain ⟨z,hz,h⟩ := select2 hJ.asLegal (fun i j w => Depicts w (a i j)) (by
    intro _ _ i hi j hj
    exact (legal_family_present_iff (fun _ => Depicts) (fun k => a (i k) (j k))).mp (by legal))
  have l (i) : Legal (z i) := by legal
  have g i := H.pack_live (hW.legal i) (l i) (fun j => (h i j).1)
  have eq i : tuple (a i) = H.snap o (H.pack (z i)) := by
    refine tuple_ext (hW.legal i) _ _ (fun j => ?_)
    rw [tuple_eval (hW.legal i) (ha.legal i),(g i).act,H.pack_eval (hW.legal i) (l i),(h i j).2]
  simp only [eq,plot_iff_legal]
  exact legal_snap g
