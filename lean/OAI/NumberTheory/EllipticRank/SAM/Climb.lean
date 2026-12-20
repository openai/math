module
public import OAI.NumberTheory.EllipticRank.SAM.Tower

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Zig
open scoped Clock
variable {U J : NSA.Obj.{0}} {k h : ℕˢ}
variable {c : Net U J} {g : U ⟶ᵢ Ticket k J}

abbrev Book (U J : NSA.Obj.{0}) (k h : ℕˢ) := Deck (h*(k+1)) (Dice U J k h)
abbrev Gates (a : Clock G) (c : Net U J) (g : U ⟶ᵢ Ticket k J)
    (X : State U → V.Flag) (Y : Book U J k h → State U → V.Flag) :=
  DAG a (priority U k h) (link c g h (std false)) (link c g h (std true)) X Y

variable {a : Clock G} {X : State U → V.Flag} {Y : Book U J k h → State U → V.Flag}

private theorem index {i : ℕˢ} (ih : i < h) :
    (h-(i+1))*(k+1)+k+1 = (h-i)*(k+1) ∧
    (h-(i+1))*(k+1)+k < h*(k+1) := by
  standardize with ih
  have r : h-(i+1)+1=h-i := by omega
  have s : (h-i)*(k+1) ≤ h*(k+1) := by gcongr; omega
  rw [←r,add_mul] at s ⊢
  omega

theorem block [HFinite U] (q : Gates a c g X Y) {i} (ih : i < h) :
    Block (net c g i) c k
      (fun t x w => Y x (slot i t w))
      (fun x w => Y x (cell i 0 w)) := by
  have lY : Legal Y := q.lic
  obtain ⟨e,b⟩ := index (k:=k) ih
  refine ⟨by unfold slot; legal, by legal, fun _ _ _ => q.within .., ?_, ?_⟩
  · intro t tk
    refine ⟨(h-(i+1))*(k+1)+t,key,key_balanced,?_⟩
    have b' := lt_trans (add_lt_add_right tk _) b
    intro x d; constructor
    · funext w; apply q.fresh _ _ _ _ b'
      unfold slot; rw [priority_cell]
      standardize; omega
    funext w
    have s := q.step x _ d (slot i (t+1) w) b'
    rw [kick_left,kick_right] at s
    apply s
    all_goals unfold slot; rw [priority_cell]
    rw [add_assoc]
  · refine ⟨(h-(i+1))*(k+1)+k,select i,select_balanced ih.le,?_⟩
    intro x d; funext w
    have s := q.step x _ d (cell i 0 w) b (by rw [priority_cell,e,add_zero])
    rw [pick,pick,mid_self] at s
    apply s
    all_goals
      unfold slot; rw [priority_cell]
      apply add_le_add le_rfl
      generalize ifst _ = z; standardize; exact z.isLt.le

variable [Testable U] [Nonempty U] [Testable J] [Nonempty J]
variable [G.Small (HFin k)] [Nonempty (HFin k)] [Testable (Trail k (Key J))]

omit [Testable J] in
theorem price_tile (bal : Balanced g) (i : ℕˢ)
    [Testable (Window U i)] [Testable (Window U (i+1))]
    (F : Window U (i+1) → V.Flag) (l : Legal F) :
    price (net c g (i+1)) F =
      price (stroll k (move (net c g i) c)) (fun w => F (tile U i w)) := by
  unfold price; rw [variance_equiv (tile U i) F]
  congr 2
  unfold edge; symm; rw [←bal.reindex _]
  congr; funext u; symm; rw [←ravg_equiv (tile U i) _]
  simp only [net_step]

variable [Testable (Window U h)] [Testable (Book U J k h)]

/-- Mean defect at one level in the DAG execution. -/
def alarm (c : Net U J) (g : U ⟶ᵢ Ticket k J)
    (Y : Book U J k h → State U → V.Flag)
    (i : ℕˢ) [Testable (Window U i)] :=
  ravg fun x => price (net c g i) (fun w => Y x (cell i 0 w))

theorem decline (bal : Balanced g) (q : Gates a c g X Y) (ex : Expands a.d V c)
    (large : 32000000 ≤ G.res k)
    {i} (ih : i < h) [Testable (Window U i)] [Testable (Window U (i+1))] :
    (1/48) * alarm c g Y (i+1) ≤ₐ[a.d] alarm c g Y i := by
  have ly : Legal Y := q.lic
  have eq x := price_tile (c:=c) bal i (fun w => Y x (cell (i+1) 0 w)) (by legal)
  unfold alarm; simp_rw [eq]
  have bd := block_discount ex large (block q ih)
  exact bd

/-- Defect bound by telescope, using triviality at bottom singleton
and logarithmic height (so step costs amplify by at most polynomial). -/
theorem silent (bal : Balanced g) (q : Gates a c g X Y) (ex : Expands a.d V c)
    (large : 32000000 ≤ G.res k)
    (small : (h : ℝˢ) ≼ a.L)
    (test : ∀ i ≤ h, Testable (Window U i)) :
    alarm c g Y h ≤ₐ[a.d] 0 := by
  have ly : Legal Y := q.lic
  have sub t : h-t ≤ h := by standardize; omega
  let : ∀ t, Testable (Window U (h-t)) := fun t => test _ (sub t)
  let f t := alarm c g Y (h-t)
  have lf : Legal f := by unfold f alarm; legal
  have fe (t j) (e : j = h-t) [Testable (Window U j)] : f t = alarm c g Y j := by subst j; rfl
  have step t (th : t < h) : G.res (1/48) * f t ≤ₐ[a.d] f (t+1) := by
    have u : (h-(t+1))+1=h-t := by standardize with th; omega
    have := test _ (u.trans_le (sub t))
    rw [fe _ _ u, show G.res (1/48) = 1/48 by rtrop]
    exact decline bal q ex large (by standardize with th; omega)
  have d := ascend_decay a f (1/48) (by norm_num) (by norm_num) (by trop) step
  have := test 0 (by standardize; omega)
  rw [fe 0 h (by standardize; simp),fe h 0 (by standardize; simp)] at d
  have zero : alarm c g Y 0 ≤ 0 := by
    unfold alarm price; focus_sum; intro x
    let F w := Y x (cell 0 0 w)
    have v : variance F = 0 := by
      unfold variance; focus_sum; intro i; focus_sum; intro j
      have : i = j := by standardize; exact Unit.ext _ _
      simp [this]
    have ee := edge_nonneg (net c g 0) F
    change variance F - 100 * edge _ F ≤ 0
    linarith only [ee,v]
  have gap := decay_mod a (a:=1/48) (by norm_num) (by trop) (by norm_num) (by trop) small
  trop only [d,gap,zero]

/-- Expansion at tower top: execute DAG from any would-be witness
(with initial perturbation). -/
theorem expands [a.Fast] (bal : Balanced g) (ex : Expands a.d V c)
    (vol : V.dim ≼ₐ[a.d] 1)
    (large : 32000000 ≤ G.res k)
    (kb : (k:ℝˢ) ≼ 1)
    (small : (h : ℝˢ) ≼ a.L)
    (test : ∀ i ≤ h, Testable (Window U i)) :
    Expands a.d V (net c g h) := by
  intro F lF vF
  let z : Window U h := Classical.ofNonempty
  obtain ⟨Y,q⟩ := DAG.run a (n:=h*(k+1)) (by xrtrop +cash)
    (priority U k h) (link c g h (std false)) (link c g h (std true))
    (fun i => F (project z i)) (by legal) (fun _ => vF _) vol
  have ly : Legal Y := q.lic
  have eq : alarm c g Y h =ₐ[a.d] price (net c g h) F := by
    unfold alarm; focus_sum; intro x
    refine price_near _ _ _ (fun w => ?_) (fun _ => q.within ..) vol
    have u := q.zero x (cell h 0 w) (by rw [priority_cell]; standardize; simp)
    rwa [project_cell] at u
  unfold price at eq
  trop only [eq,silent bal q ex large small test]

end Zig
end OAI.NumberTheory.EllipticRank.SAM
