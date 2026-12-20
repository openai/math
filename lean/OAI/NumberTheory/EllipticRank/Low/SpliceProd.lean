module
public import OAI.NumberTheory.EllipticRank.Low.SplicePi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

namespace Cable
variable {r : Reel}

def send (a : Cable r) {w} (f : r.K.Arr a.w w) : Cable r :=
  ⟨_,_,f.comp a.plug⟩

@[legal] theorem legal_send : Legal (@send r) := by unfold send; legal

theorem send_edge (a : Cable r) {w} (f : r.K.Arr a.w w) (Z) :
    (send a f).edge Z = (a.edge Z).image f := by
  dsimp only [send,edge]
  ext
  simp [Zone.mem_image,HX.act_comp]

abbrev Two := fixed Bool
abbrev west : Two := std false
abbrev east : Two := std true
theorem west_ne_east : west ≠ east := by standardize; decide
theorem cases_two (i : Two) : i = west ∨ i = east := by standardize; cases i <;> simp

def both (c : Two → Cable r) : Cable r :=
  (pi c).send
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east))

@[legal] theorem legal_both : Legal (@both r) := by unfold both; legal

theorem both_edge {c : Two → Cable r} (hc : Legal c) (Z) :
    (both c).edge Z = ((c west).edge Z).prod ((c east).edge Z) := by
  apply (send_edge (pi c)
    ((Knobs.eval (fun i => (c i).w) west).pair (Knobs.eval _ east)) Z).trans
  simp only [pi_edge _ hc]
  change (Zone.pi (fun i => (c i).edge Z)).image
    ((Knobs.eval _ west).pair (Knobs.eval _ east)) = _
  ext y
  simp (disch := licit) [Zone.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩; simp [hx]
  · rintro ⟨h,k⟩
    refine ⟨r.C.act (Knobs.single _ west) y.fst + r.C.act (Knobs.single _ east) y.snd,
      fun i => ?_,?_⟩
    · rcases cases_two i with rfl|rfl
      <;> simp (disch := first | exact west_ne_east | exact west_ne_east.symm | licit) [h,k]
    · simp (disch := first | exact west_ne_east | exact west_ne_east.symm | licit)

open Classical

def laid (a b : Cable r) (i : Two) : Cable r := if i = west then a else b
@[legal] theorem legal_laid : Legal (@laid r) := by unfold laid; legal

theorem laid_w (a b : Cable r) : laid a b west = a := by simp [laid]
theorem laid_e (a b : Cable r) : laid a b east = b := by simp [laid,Ne.symm west_ne_east]

def prod (a b : Cable r) : Cable r :=
  (both (laid a b)).force (Knobs.prod a.w b.w) (by
    change Knobs.prod (laid a b west).w (laid a b east).w = _
    rw [laid_w,laid_e])

@[legal] theorem legal_prod : Legal (@prod r) := by unfold prod; legal

theorem prod_edge (a b : Cable r) (Z) :
    (prod a b).edge Z = (a.edge Z).prod (b.edge Z) := by
  refine eq_of_heq ((edge_congr _ (both <| laid a b) (force_eq ..) Z).trans ?_)
  refine (heq_of_eq (both_edge (c := laid a b) (by legal) Z)).trans ?_
  suffices ∀ a' b' : Cable r, a' = a → b' = b →
      HEq ((a'.edge Z).prod (b'.edge Z)) ((a.edge Z).prod (b.edge Z)) from
    this _ _ (laid_w a b) (laid_e a b)
  rintro _ _ rfl rfl; rfl

end Cable
