module

public import OAI.NumberTheory.EllipticRank.Geo.Engine
public import OAI.NumberTheory.EllipticRank.Geo.Occupancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

abbrev Pass := Fin r.bypass
abbrev RID (p : Stage) := Pad p.e.d p.K
abbrev YID := Pad p.e.d r.T

def reg (a : r.Pass) (j : RID p) : ℕ → ℕ × ℕ
  | 0 => (0,a.val)
  | i+1 => r.step i (reg a j i) (if h : i < p.e.d then j ⟨i,h⟩ else 0)

def state (a : r.Pass) (j : RID p) (i : ℕ) := (r.reg a j i).1

/-- y tile assignment as a function of bypass and z tile. -/
def assign (a : r.Pass) (j : RID p) : r.YID :=
  fun i => r.send i (r.state a j i) (j i)

def advance (i s : ℕ) (k : Fin p.K) (bit : Fin 2) :=
  (r.mode i).mainNext (r.digit i s k) bit.val

/-- The extra bit a streaming recognizer might need. Depends only on bypass. -/
def probe (a : r.Pass) (i : ℕ) : Fin 2 :=
  ⟨(r.reg a 0 i).2 % 2, Nat.mod_lt _ (by decide)⟩

theorem reg_live (a j i) : r.live i (r.reg a j i) := by
  induction i with
  | zero => simpa [reg,live,depth] using And.intro (NeZero.pos (r.width 0)) a.isLt
  | succ i ih => rw [reg]; exact r.step_live ih _

theorem reg_succ (a j) (i : Fin p.e.d) :
    r.reg a j (i.val+1) = r.step i (r.reg a j i) (j i) := by
  rw [reg,dite_eq_left i.isLt]

theorem state_ok (a j i) : r.state a j i < r.width i := (r.reg_live a j i).1

@[simp] theorem state_zero (a j) : r.state a j 0 = 0 := by simp [state, reg]

private theorem addr_eq (h : r.rate ≤ 1) (a j i) :
    (r.reg a j i).2 = (r.reg a 0 i).2 := by
  induction i with
  | zero => simp [reg]
  | succ i ih =>
    simp only [reg]
    simp only [step,Turn.pair]
    rw [ih]
    cases e : r.mode i with
    | take => rfl
    | keep => rfl
    | emit => cases r.no_emit h i e

/-- Streaming update needs only z index, main state, probe. -/
theorem state_succ (a j) (i : Fin p.e.d) :
    r.state a j (i.val+1) = r.advance i (r.state a j i) (j i) (r.probe a i) := by
  unfold state advance probe
  rw [reg_succ,step,Turn.pair]
  dsimp only
  rcases le_total r.rate 1 with h|h
  · rw [r.addr_eq h]
  · cases e : r.mode i.val with
    | take => cases r.no_take h i e
    | emit => rfl
    | keep => rfl

theorem advance_ok (i s k b) : r.advance i s k b < r.width (i+1) := by
  rw [width_succ,advance]
  have := r.digit_ok i s k
  have := b.isLt
  cases r.mode i <;> dsimp [Turn.mainNext,Turn.main] <;> omega

variable {j j' : RID p}

theorem state_prefix (a : r.Pass) {i : ℕ} (h : i ≤ p.e.d)
    (g : ∀ k : Fin p.e.d, k.val < i → j k = j' k) :
    r.state a j i = r.state a j' i := by
  induction i with
  | zero => simp
  | succ i ih =>
    let k : Fin p.e.d := ⟨i,h⟩
    change r.state a j (k.val+1) = r.state a j' (k.val+1)
    rw [state_succ,state_succ,g k (Nat.lt_succ_self _)]
    have e : r.state a j k.val = r.state a j' k.val :=
      ih (by omega) (fun l lt => g l (by omega))
    rw [e]

theorem assign_mono (a : r.Pass) {i : Fin p.e.d}
    (g : ∀ k, k < i → j k = j' k) (le : j i ≤ j' i) :
    r.assign a j i ≤ r.assign a j' i := by
  unfold assign
  rw [r.state_prefix a i.isLt.le g]
  exact r.send_mono _ _ le

theorem assign_inj {a b : r.Pass} (e : r.assign a j = r.assign b j')
    (g : r.reg a j p.e.d = r.reg b j' p.e.d) : a = b ∧ j = j' := by
  have step (n : ℕ) (le : n ≤ p.e.d) (e' : r.reg a j n = r.reg b j' n) :
      a = b ∧ ∀ i : Fin p.e.d, i.val < n → j i = j' i := by
    induction n with
    | zero =>
      simp [reg] at e'
      simp [Fin.ext e']
    | succ n ih =>
      let i : Fin p.e.d := ⟨n,le⟩
      change r.reg a j (i.val+1) = r.reg b j' (i.val+1) at e'
      rw [reg_succ,reg_succ] at e'
      obtain ⟨pr,cur⟩ := r.step_inj (r.reg_live ..) (r.reg_live ..) (congrFun e i) e'
      obtain ⟨ab,jj⟩ := ih (by omega) pr
      refine ⟨ab, fun k h => ?_⟩
      rcases (show k.val ≤ n by omega).eq_or_lt with eq|lt
      · rw [show k = i from Fin.ext eq]; exact cur
      · exact jj k lt
  obtain ⟨ab,jj⟩ := step _ le_rfl g
  exact ⟨ab,funext fun i => jj i i.isLt⟩

abbrev Tail := Fin (r.width p.e.d) × Fin (r.depth p.e.d)

def tail (a : r.Pass) (j : RID p) : r.Tail :=
  (⟨_,(r.reg_live a j p.e.d).1⟩,⟨_,(r.reg_live a j p.e.d).2⟩)

/-- Within an assignment fiber, final registers specify inputs. -/
theorem tail_inj {a b : r.Pass} (e : r.assign a j = r.assign b j')
    (g : r.tail a j = r.tail b j') : a = b ∧ j = j' :=
  r.assign_inj e (Prod.ext (congrArg (fun t : r.Tail => t.1.val) g)
    (congrArg (fun t : r.Tail => t.2.val) g))

theorem card_tail : (Fintype.card r.Tail : ℝ) ≤ p.e.s^80000 * r.I := by
  simpa [Tail,capacity] using r.load_bound

end Rise
end OAI.NumberTheory.EllipticRank.Geo
