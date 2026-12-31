module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PersistenceSky
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenJoin
import OAI.NumberTheory.Langlands.RailBasic

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith EN Persistence

variable {K : LabelKit} {A : RateAtlas K}

private lemma pairs {R : Arith} {S : LMS R.B} {G : Geo K} {F : Regs K.groupoid R}
    (P : Print G S F.toSGFun 1) {a b w : PosReal} (e : a + b = w)
    {L : Lab finiteKit} (x : ∀ v, State G (A v L))
    (h : push (A.join e L) (x a ⊗ₑ x b) = x w) :
    Pairs (F.physical A) e L S (fun v => P (x v)) := by
  have h' := congrArg P.app h
  rw [P.map_push, P.map_tens, ← S.act_trans] at h'
  exact h'

namespace Sky.Screen.Valid

variable [HaveSys] {B : Base} [LengthComplete B.R.G] {N : Sky K B.R} [N.Good]
  {T : Meters.Script finiteKit} {M : Screen B N (T.multi A)}
  {r m} (h : M.Valid Set.univ r m) (G : GLift N)
include h

lemma coherent : (M.system G).Coherent where
  line e _ := (G.gen 1).rail.push (PhysSG.map A e) _
  regular p a b X Y e x hx := by
    obtain ⟨y,hy,rfl⟩ := hx
    let y' : State (N.loc (B.prime p)) (A a X) := y
    let e' : (A a X).Gate (A b Y) := PhysSG.map A e
    let z := push e' y'
    exact ⟨z, (N.evalGood _).reg_push e' (x := y') hy, (G.loc 1 _).map_push e' y'⟩
  joined e := {
    line L t := pairs (G.gen 1) e (fun _ => anchor N.gen _ t)
      (by rw [← anchor_prod, push_anchor])
    shot i := pairs (G.gen 1) e _ (h.join_shot Set.univ_nonempty i e)
    sample {p} i := pairs (G.loc 1 (B.prime p)) e _ (h.join_sample trivial i e)
  }

end Sky.Screen.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections

