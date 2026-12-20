module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Split
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Resets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable (s)

/-- One-token reference bundle. -/
@[implicit_reducible] def port (t : P.C.Tok) : Bundle P.W t.shape :=
  .single P.W (s.mask.port t)

/-- Identity instruction for leftover cargo. -/
@[implicit_reducible] def carry (t : P.C.Tok) : P.Op :=
  .stub (s.port t) (s.port t)

/-- Reference split of fork. -/
@[implicit_reducible] def fork (f : P.C.Fork) : P.Op :=
  ⟨_,_,s.mask.portfolio f.input,s.port f.k,s.port f.i⟩

variable {fast : Bool}

/-- Job as reference instruction. -/
@[implicit_reducible] def job : B.Job fast → P.Op
  | .reset a b _ => .stub (s.mask.portfolio a) (s.mask.portfolio b)
  | .split f _ => s.fork f

theorem port_rep (t) : s.mask.Represents (s.port t) {t} :=
  (SlotList.bag_single _).trans (s.mask.load_singleton t).symm

theorem carry_act (t) : (s.carry t).Action s.mask {t} {t} :=
  Op.action_stub (s.port_rep _) (s.port_rep _)

theorem job_act (j : B.Job fast) :
    (s.job j).Action s.mask j.trade.input.bag j.trade.output.bag := by
  cases j with
  | reset a b => exact Op.action_stub (s.mask.represents a) (s.mask.represents b)
  | split f =>
    refine ⟨s.mask.represents f.input,?_⟩
    change ((s.port f.k).prod (s.port f.i)).l.bag =
      s.mask.load ((SlotList.single f.k).prod (.single f.i)).bag
    simp only [port,slot_simp,map_add,Mask.load_singleton]

variable {t : P.C.Tok}

theorem wr_port (t) : wr (s.port t) = (s.mask.tag t).rate := wr_single _
theorem we_port (t) : we (s.port t) = (s.mask.tag t).err := we_single _

variable {s} in
theorem Near.diag (n : s.Near x) (h : B.Visible t) :
    x.w.delta (s.port t) (s.port t) ≤
      t.shape.vol / (P.s.G : ℝ)^59 + 1 / (P.s.T : ℝ)^350 := by
  have d := n.ready.diag h
  change x.w.q.diff (s.port t) (s.port t) ≤ _ at d
  rw [delta,s.wr_port,s.we_port]
  pay [d,n.ready.err h,t.shape.vol_nonneg]

/-- Reset net risk bounded above by discrepancy (projection free). -/
theorem priced_stub {α : Shape P.g} (a b : Bundle P.W α) (f : ℝ)
    (ha : ∀ {x : State W}, Ready B.toCabinet s.mask x ((P.s.T : ℝ)^300) → x.w.Has a.slots)
    (hf : ∀ {x}, s.Near x → x.w.delta a b ≤
      f + α.vol / (P.s.G : ℝ)^58 + 1 / (P.s.T : ℝ)^300) :
    s.Priced (.stub a b) f := by
  intro x y n r
  change x.w.risk a.stub b (.nil _) - 2 * y.w.q.proj a.stub ≤
    f + (α.prod (.empty _)).vol / _ + _
  rw [y.sound.proj_empty a.stub (ha r),mul_zero,sub_zero,Shape.vol_prod,Shape.vol_empty,add_zero]
  exact (x.sound.risk_stub a b (ha n.ready)).trans (hf n)

/-- Carry essentially free by diagonal absorption. -/
theorem priced_carry (h : B.Visible t) : s.Priced (s.carry t) 0 :=
  s.priced_stub _ _ _ (fun r => r.port h)
    (fun n => by pay [n.diag h,t.shape.vol_nonneg])

/-- Fork essentially free in net-risk terms:
risk bounded above (up to fees) by twice image rate by mixed bounds
and rate balance;
twice-projection credit roughly twice image rate. -/
theorem priced_fork {f} (h : B.Knows f) : s.Priced (s.fork f) 0 := by
  intro x y n r
  change x.w.risk (s.mask.portfolio f.input) (s.port f.k) (s.port f.i) -
    2 * y.w.q.proj (s.mask.portfolio f.input) ≤
    0 + (f.K.shape.prod f.I.shape).vol / _ + _
  have k := (n.ready.witness h false).kernel rfl
  have i := (n.ready.witness h true).wire rfl
  change x.w.q.minusK _ (s.port f.k) ≤ _ at k
  change x.w.wire _ (s.port f.i) ≤ _ at i
  have a := (r.witness h false).rate
  have b := (r.witness h true).rate
  rw [ite_eq_right Bool.false_ne_true] at a
  rw [ite_eq_left rfl] at b
  rw [risk,s.wr_port,s.wr_port]
  pay [k,i,a,b,(f.K.shape.prod f.I.shape).vol_nonneg]

/-- Job net-risk bound with frozen fee, by the above and reset calmness. -/
theorem priced_job (j : B.Job fast) : s.Priced (s.job j) (s.jobFee j) := by
  cases j with
  | @reset α a b _ _ m =>
    have g := (B.small_reset m).sub (m := a.slots) (by rw [SlotList.bag_prod]; exact le_self_add)
    exact s.priced_stub (s.mask.portfolio a) (s.mask.portfolio b) (s.charge a b)
      (fun r => r.has g.fits (by pay [g.size])) (fun n => by pay [n.charge m,α.vol_nonneg])
  | split f m => exact s.priced_fork (B.split m)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
