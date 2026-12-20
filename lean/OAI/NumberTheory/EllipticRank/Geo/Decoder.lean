module

public import OAI.NumberTheory.EllipticRank.Geo.Clarity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

def code (a : r.Pass) (j : RID p) (m : ℕ) : StateSpace p :=
  ⟨r.state a j m,(r.state_ok a j m).trans_le (r.width_range m).2⟩

def Partial (σ : Design p) (a : r.Pass) (x : Fin p.e.d → ℝ) (m : ℕ) (j : RID p) :=
  ∀ i : Fin p.e.d, i.val < m → |x i - r.cx σ a j i| ≤ r.side/2

/-- Streaming state: if x prefix is still within a tile prefix,
record the corresponding main register; else none. -/
def scan (σ : Design p) (m : ℕ) (a : r.Pass) (x : Fin p.e.d → ℝ) : Stamp p :=
  if h : ∃ j, r.Partial σ a x m j then some (r.code a h.choose m) else none

variable {a b : r.Pass} {x y : Fin p.e.d → ℝ} {S : Suite p} {σ : Design p}
  {m : ℕ} {j l : RID p} {s : StateSpace p} {i : Fin p.e.d}

theorem partial_unique (hj : r.Partial σ a x m j) (hl : r.Partial σ a x m l) :
    ∀ i : Fin p.e.d, i.val < m → j i = l i := by
  intro i h
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine r.xmid_unique (hj i h) ?_
    rw [r.state_prefix a i.isLt.le (fun k g => ih k g (lt_trans g h))]
    exact hl i h

theorem scan_code (hm : m ≤ p.e.d) (hj : r.Partial σ a x m j) :
    r.scan σ m a x = some (r.code a j m) := by
  have h : ∃ l, r.Partial σ a x m l := ⟨j,hj⟩
  rw [scan,dite_eq_left h]
  exact congrArg some (Fin.ext (r.state_prefix a hm (r.partial_unique h.choose_spec hj)))

theorem of_scan (h : r.scan σ m a x = some s) :
    ∃ j, r.Partial σ a x m j ∧ r.code a j m = s := by
  unfold scan at h
  split at h
  · rename_i e
    exact ⟨_,e.choose_spec,Option.some.inj h⟩
  · contradiction

theorem scan_start (σ a x b y) : r.scan σ 0 a x = r.scan σ 0 b y := by
  rw [r.scan_code (j := 0) (Nat.zero_le _) (by simp [Partial]),
    r.scan_code (j := 0) (Nat.zero_le _) (by simp [Partial])]
  simp [code]

theorem scan_final : r.keepX σ a x ↔ r.scan σ p.e.d a x ≠ none := by
  constructor
  · rintro ⟨j,h⟩
    rw [r.scan_code (j:=j) le_rfl (fun i _ => h i)]
    simp
  · unfold scan
    split
    · rename_i e
      obtain ⟨j,h⟩ := e
      exact fun _ => ⟨j, fun i => h i i.isLt⟩
    · simp

theorem extend (h : r.Partial σ b y i l) {k}
    (g : |y i - r.xmid σ i (r.state b l i) k| ≤ r.side/2) :
    ∃ l', r.Partial σ b y (i.val+1) l' ∧ l' i = k ∧ r.state b l' i = r.state b l i := by
  let l' := Function.update l i k
  have same (m : Fin p.e.d) (lt : m < i) : l' m = l m :=
    Function.update_of_ne lt.ne _ _
  have prev := r.state_prefix b i.isLt.le same
  have now : l' i = k := Function.update_self ..
  refine ⟨l', fun m lt => ?_, now, prev⟩
  rcases (show m ≤ i from Nat.le_of_lt_succ lt).eq_or_lt with eq|le
  · rw [eq,cx,prev,now]
    exact g
  · rw [cx,r.state_prefix b m.isLt.le (fun n hn => same n (lt_trans (show n < m from hn) le)),
      same m le]
    exact h m le

variable {t : Fin p.tests}

private theorem scan_some (hx : r.Good S a x) (hy : r.Good S b y)
    (e : r.scan (S t) i a x = r.scan (S t) i b y)
    (h : |r.boosted a x i - r.boosted b y i| ≤ p.precision⁻¹)
    (f : r.scan (S t) (i.val+1) a x = some s) :
    r.scan (S t) (i.val+1) b y = some s := by
  obtain ⟨probe,near⟩ := r.boosted_probe hx hy h
  obtain ⟨j,hj,rfl⟩ := r.of_scan f
  have hj' : r.Partial (S t) a x i j := fun m lt => hj m (by omega)
  obtain ⟨l,hl,c⟩ := r.of_scan (e.symm.trans (r.scan_code i.isLt.le hj'))
  have cs : r.state b l i = r.state a j i := congrArg Fin.val c
  obtain ⟨l',hl',k,prev⟩ := r.extend (i := i) (k := j i) hl (by
    rw [cs]
    exact r.robust hx.2.1 (r.code a j i).isLt near (hj i (Nat.lt_succ_self _)))
  rw [r.scan_code i.isLt hl']
  refine congrArg some (Fin.ext ?_)
  unfold code
  dsimp only
  rw [state_succ,state_succ,probe,k,prev,cs]

/-- Robust finite-state transition criterion. -/
theorem scan_next (hx : r.Good S a x) (hy : r.Good S b y)
    (e : r.scan (S t) i a x = r.scan (S t) i b y)
    (h : |r.boosted a x i - r.boosted b y i| ≤ p.precision⁻¹) :
    r.scan (S t) (i.val+1) a x = r.scan (S t) (i.val+1) b y := by
  cases fx : r.scan (S t) (i.val+1) a x with
  | some s => exact (r.scan_some hx hy e h fx).symm
  | none =>
    cases fy : r.scan (S t) (i.val+1) b y with
    | none => rfl
    | some s => exact fx.symm.trans (r.scan_some hy hx e.symm (by rwa [abs_sub_comm]) fy)

end Rise
end OAI.NumberTheory.EllipticRank.Geo
