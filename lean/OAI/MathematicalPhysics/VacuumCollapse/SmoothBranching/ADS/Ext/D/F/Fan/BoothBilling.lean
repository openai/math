module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunCore

/-!
# Rebates at the final splitting

Contract separating the full slate solve and the ladder argument.
A supplier runs the slate for *any* prescribed admissible launches,
reporting just the nonzero axial source and its few rules. In particular:

* strictly causal as regards launches
* on leaf pages the source is exactly **bare density** (self term
  excised), projected to nonzero axial frequencies, at reading sites
* lower nonempty pages of that metric just use the nonzero axial solver

Then one can find launch choices so as to pay the seals. See the
receipts and normalizations in `Run.Core`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

namespace SetUp

variable (p : SetUp)

abbrev Order := p.Deg → p.Launch

abbrev Bills := (p.slate (fun _ _ => False)).Bills

abbrev rateAt (d : p.Deg) := p.cost d + 1.5*p.s.fee

structure Well (a : p.Order) : Prop where
  launched {d} : d.size ≤ p.s.cap → p.Launched (a d)
  badge {d c} : d.size ≤ p.s.cap → Stage.Letter.ink c ∉ p.badge d → p.Quiet (a d) c
  price {d} : d.size ≤ p.s.cap → Price (p.rateAt d) (a d)
  flip {d} : d.size ≤ p.s.cap → a (p.s.flip d) = a d
  null {d} : d.size ≤ p.s.cap → ¬ p.Bills d → a d = 0

abbrev Supply := p.Order → p.Deg → Braid

def meter (F : p.Deg → Braid) (k : Key Feed) : Logic.Meter p.Var p.s.tune.key :=
  ⟨fun d => inert (F d k)⟩

def densOf (F : p.Deg → Braid) (d : p.Deg) : Braid :=
  fun k => freeze (Logic.dens p.s.Λ (p.meter F k) d) 0

structure Sales (x : p.Ax) (s : p.Supply) : Prop where
  hard {a d} : p.Well a → d.size ≤ p.s.cap → p.AxHard (s a d)
  badge {a d} : p.Well a → d.size ≤ p.s.cap → p.Targets (p.badge d) (p.codeF (s a d))
  price {a d} : p.Well a → d.size ≤ p.s.cap → Price (p.rateAt d) (s a d)
  pair {a d} : p.Well a → d.size ≤ p.s.cap → Pict.Pair (s a d) (s a (p.s.flip d))
  causal {a b d} : p.Well a → p.Well b → d.size ≤ p.s.cap →
    (∀ e < d, a e = b e) → s a d = s b d
  single {a} : p.Well a → ∀ k i, s a (p.page k {i}) = 0
  sale {a} : p.Well a → ∀ k, ∀ {I}, I.Nonempty →
    ∃ F, F 0 = Pict.venue p.s ∧ F (p.page k I) = 0 ∧
      (∀ J, J.Nonempty → J ⊂ I →
        F (p.page k J) = x.solve (s a (p.page k J)) (a (p.page k J))) ∧
      (∀ d, Symm (F d) ∧ Width p.t.F75 (F d)) ∧
      ∀ {c ξ η z}, p.Site c ξ η z → ∀ {j}, IntK j → j ≠ 0 → ∀ τ v r,
        orbit (s a (p.page k I)) τ v r j ((p.stagePlate c).chart z) =
          orbit (p.densOf F (p.page k I)) τ v r j ((p.stagePlate c).chart z)

def totalSeal (x : p.Ax) (s : p.Supply) (a : p.Order) : p.Seal :=
  ∑ d ∈ MI.cap p.s.cap, x.seal (s a d) (a d)

end SetUp

class Paid [Request] [Design] [Forecast] [Block] : Prop where
  pay [Zoom] {p : SetUp} {x : p.Ax} {s} :
    p.OK → x.Good → p.Sales x s →
    ∃ a, p.Well a ∧ Price (p.goal p.steps) (p.totalSeal x s a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
