module
public import OAI.NumberTheory.EllipticRank.Engine.Entail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

variable {r : Sensor a} {x y : Expr a} {d : ℝˢ}

theorem Budget.Ok.split (h : B.Ok {see r d x}) :
    B.sense r ∧ G.Mod d ∧ B.Good x := by simpa using h

namespace Market.Knows

theorem good (p : M.Knows o g {see r d x}) : B.Good x := p.right.split.2.2
theorem sense (p : M.Knows o g {see r d x}) : B.sense r := p.right.split.1
theorem offset (p : M.Knows o g {see r d x}) : G.Mod d := p.right.split.2.1

theorem null (hg : B.Ok g) (hr : B.sense r) (md : G.Mod d) :
    M.Knows o g {see r d 0} :=
  free hg (Budget.see_ok hr md B.good_zero) (M.null hg hr md)

theorem sub (p : M.Knows o g {see r d x}) (q : M.Knows o g {see r d y}) :
    M.Knows o g {see r d (x-y)} :=
  (p.both q).trans (.free (p.right.sup q.right)
    (Budget.see_ok p.sense p.offset (p.good.sub q.good))
    (M.diff (p.right.sup q.right) (by simp) (by simp)))

theorem neg (p : M.Knows o g {see r d x}) : M.Knows o g {see r d (-x)} := by
  simpa using (null p.left p.sense p.offset).sub p

theorem add (p : M.Knows o g {see r d x}) (q : M.Knows o g {see r d y}) :
    M.Knows o g {see r d (x+y)} := by simpa using p.sub q.neg

theorem earlier (p : M.Knows o g {see r d x}) {e} (me : G.Mod e) (l : e ≤ d) :
    M.Knows o g {see r e x} :=
  p.trans (.free p.right (Budget.see_ok p.sense me p.good) (M.earlier p.right (by simp) me l))

theorem unshift (hk : B.Ok k) (md : G.Mod d) (l : 0 ≤ d) :
    M.Knows o (k.shift d) k := by
  apply batchTop (hk.shift md) hk
  intro c m
  obtain ⟨_,r,e,x,rfl⟩ := Claim.form c
  have i : see r (e+d) x ∈ k.shift d := (k.mem_shift d).mpr ⟨_,m,by simp⟩
  exact (of_le (hk.shift md) (only_iff.mpr i)).earlier
    ((hk.down (only_iff.mpr m)).split.2.1) (by simpa)

end Market.Knows

/-- Operation respects budgets. -/
def Stable (B : Budget G s) (u : Op s) :=
  ∀ ⦃a : Target s⦄ ⦃x : Expr a⦄, B.Good x → B.Good (u ⋆ₑ x)

namespace Stable

variable {u v : Op s}

theorem load (su : Stable B u) (hg : B.Ok g) : B.Ok (u ▷ g) :=
  hg.load _ fun _ _ hx => su hx

theorem zero : Stable B 0 := by intro _ _ _; rw [Op.zero_act]; exact B.good_zero

theorem sub (su : Stable B u) (sv : Stable B v) : Stable B (u-v) := by
  intro _ _ hx; rw [Op.sub_act]; exact (su hx).sub (sv hx)

theorem add (su : Stable B u) (sv : Stable B v) : Stable B (u+v) := by
  intro _ _ hx; rw [Op.add_act]; exact (su hx).add (sv hx)

theorem one : Stable B 1 := by intro _ _ hx; rw [Op.one_act]; exact hx

theorem mul (su : Stable B u) (sv : Stable B v) : Stable B (u*v) := by
  intro _ _ hx; rw [Op.mul_act]; exact su (sv hx)

theorem post (f) (md : G.Mod d) : Stable B (post f d) := fun _ _ hx => hx.post _ md
theorem plug (f) : Stable B (plug f) := fun _ _ hx => hx.inPlug _
theorem peek (f) : Stable B (peek f) := fun _ _ hx => hx.peek _

end Stable

namespace Market.Knows

variable {u v : Op s}

theorem load_zero (hg : B.Ok g) (hh : B.Ok h) :
    M.Knows o g ((0 : Op s) ▷ h) := by
  apply batchTop hg (Stable.zero.load hh)
  intro _ i
  obtain ⟨c,m,rfl⟩ := Op.mem_load _ |>.mp i
  obtain ⟨_,_,_,_,rfl⟩ := Claim.form c
  obtain ⟨r,d,_⟩ := (hh.down (only_iff.mpr m)).split
  rw [Op.run_see,Op.zero_act]
  exact null hg r d

/-- Subtraction of two substitutions on a whole guard. May have more than
`o`-small arity; use that the two resulting guards jointly entail the difference
guard even at top precision. -/
theorem load_sub (p : M.Knows o g (u ▷ h)) (q : M.Knows o g (v ▷ h))
    (hh : B.Ok h) (su : Stable B u) (sv : Stable B v) :
    M.Knows o g ((u-v) ▷ h) := by
  apply (p.both q).trans
  have ok := p.right.sup q.right
  apply batchTop ok ((su.sub sv).load hh)
  intro _ i
  obtain ⟨c,m,rfl⟩ := Op.mem_load _ |>.mp i
  obtain ⟨_,_,_,_,rfl⟩ := Claim.form c
  have m₁ := u.run_mem m
  have m₂ := v.run_mem m
  rw [Op.run_see] at m₁ m₂ ⊢
  rw [Op.sub_act]
  exact (of_le ok ((only_iff.mpr m₁).trans le_sup_left)).sub
    (of_le ok ((only_iff.mpr m₂).trans le_sup_right))

theorem load_add (p : M.Knows o g (u ▷ h)) (q : M.Knows o g (v ▷ h))
    (hh : B.Ok h) (su : Stable B u) (sv : Stable B v) :
    M.Knows o g ((u+v) ▷ h) := by
  simpa using p.load_sub ((load_zero p.left hh).load_sub q hh .zero sv) hh su (.sub .zero sv)

theorem close (p : M.Knows o g {see r d x}) (hd : G.Tiny d) :
    M.Knows o g {see r 0 x} := by
  rcases le_total 0 d with l|l
  · exact p.earlier (by trop) l
  apply p.trans
  have ok := Budget.see_ok p.sense (d := 0) (by trop) p.good
  refine free p.right ok ?_
  rw [sup_comm,((refl (M := M) ok).earlier p.offset l).exactTop]
  exact M.close p.sense hd p.good
