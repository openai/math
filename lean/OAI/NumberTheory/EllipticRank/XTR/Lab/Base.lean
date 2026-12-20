module
public import OAI.NumberTheory.EllipticRank.XTR.Stage
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ}

register_simp_attr labEval

/-- Legal family of objects over a testable uniform sample. -/
structure Lab (C : HX G κ) where
  Ω : NSA.Obj.{0}
  [fin : HFinite Ω]
  [test : Testable Ω]
  [ne : Nonempty Ω]
  V : Ω → C.Obj
  legal_V : Legal V
  pos : 0 < ravg (fun w => (V w).dim)

attribute [instance] Lab.fin Lab.test Lab.ne
attribute [legal] Lab.legal_V

namespace Lab
variable (E : Lab C)

def mass := ravg (fun w => (E.V w).dim)
/-- Normalized to make average dimension statistic equal one. -/
def mean (f : E.Ω → G.R) := ravg f / E.mass

theorem mass_pos : 0 < E.mass := E.pos

@[legal] theorem legal_mean : Legal E.mean := by
  unfold mean
  -- division not legal, fixed inverse
  simp only [div_eq_mul_inv]
  legal

/-- Linearity certificate, tactic backend. -/
structure Stat (a : G.R) (f : E.Ω → G.R) : Prop where
  leg : Legal f
  eq : a = E.mean f

theorem stat_mean (f) (l : Legal f := by legal) :
    E.Stat (E.mean f) f := ⟨l,rfl⟩

@[xderive] theorem stat_const (a : G.R) :
    E.Stat a (fun w => a * (E.V w).dim) :=
  ⟨by legal, by
    rw [mean,ravg_mul _ (by legal)]
    change a = a * E.mass / _
    rw [mul_div_cancel_right₀ _ E.mass_pos.ne']⟩

@[xderive] theorem stat_zero : E.Stat 0 (fun _ => 0) := by
  simpa using E.stat_const 0

@[xderive] theorem stat_one : E.Stat 1 (fun w => (E.V w).dim) := by simpa using E.stat_const 1

def Goal (_E : Lab C) (p : Prop) (q : _E.Ω → Prop) := (∀ w, q w) → p

variable {E} {a b : G.R} {f g : E.Ω → G.R}
@[xderive] theorem Stat.add (h : E.Stat a f) (k : E.Stat b g) :
    E.Stat (a+b) (fun w => f w + g w) := by
  rcases h with ⟨l,rfl⟩
  rcases k with ⟨m,rfl⟩
  exact ⟨by legal, by unfold mean; rw [ravg_add l m,add_div]⟩

@[xderive] theorem Stat.sub (h : E.Stat a f) (k : E.Stat b g) :
    E.Stat (a-b) (fun w => f w - g w) := by
  rcases h with ⟨l,rfl⟩
  rcases k with ⟨m,rfl⟩
  exact ⟨by legal, by unfold mean; rw [ravg_sub l m,sub_div]⟩

@[xderive] theorem Stat.mul (h : E.Stat a f) (x : G.R) :
    E.Stat (x*a) (fun w => x * f w) := by
  rcases h with ⟨l,rfl⟩
  exact ⟨by legal, by unfold mean; rw [ravg_mul x l,mul_div_assoc]⟩

@[xderive] theorem Stat.neg (h : E.Stat a f) : E.Stat (-a) (fun w => -f w) := by
  simpa using h.mul (-1)

@[xderive] theorem Stat.div (h : E.Stat a f) (x : G.R) :
    E.Stat (a/x) (fun w => f w / x) := by
  simpa only [div_eq_inv_mul] using h.mul x⁻¹

@[xderive] theorem Stat.le (h : E.Stat a f) (k : E.Stat b g) :
    E.Goal (a ≤ b) (fun w => f w ≤ g w) := by
  intro e
  rw [h.eq,k.eq]
  exact div_le_div_of_nonneg_right (ravg_mono h.leg k.leg e) E.mass_pos.le

@[xderive] theorem Stat.same (h : E.Stat a f) (k : E.Stat b g) :
    E.Goal (a = b) (fun w => f w = g w) :=
  fun e => by rw [h.eq,k.eq,funext e]

@[xderive_first] theorem Stat.abs (h : E.Stat a f) (k : E.Stat b g) :
    E.Goal (|a| ≤ b) (fun w => |f w| ≤ g w) :=
  fun e => abs_le.mpr ⟨k.neg.le h (fun w => (abs_le.mp (e w)).1),
    h.le k (fun w => (abs_le.mp (e w)).2)⟩

/-- A marker for expressions to be evaluated as means. -/
def stat (E : Lab C) (f : E.Ω → G.R) (_ : Legal f := by legal) : G.R :=
  E.mean f

@[xderive] theorem eval_stat (l : Legal f) : E.Stat (E.stat f l) f := E.stat_mean f l

end Lab
end OAI.NumberTheory.RankCircuits.XTR

meta section
namespace OAI.NumberTheory.RankCircuits
open Lean Meta Elab Tactic XTR

/-- Reduce a linear goal between ensemble statistics to a
pointwise goal; constants multiplied by dimension. In `a * b`
put scalar on left. See rules Stat and Goal for extending. -/
scoped syntax &"pilot" ppSpace term:max : tactic

elab_rules : tactic
 | `(tactic| pilot $E) => do
    withMainContext do
      let e ← elabTerm E none
      let pf ← OAI.NumberTheory.EllipticRank.XDerive.solve (← mkAppM ``Lab.Goal #[e, ← getMainTarget])
      let dom ← whnf (← inferType pf)
      let g ← mkFreshExprSyntheticOpaqueMVar dom.bindingDomain!
      (← getMainGoal).assign (mkApp pf g)
      replaceMainGoal [g.mvarId!]
    evalTactic (← `(tactic| try dsimp only [labEval]))

end OAI.NumberTheory.RankCircuits
