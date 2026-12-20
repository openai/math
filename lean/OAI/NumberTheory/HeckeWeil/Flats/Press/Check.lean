module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Scan

/-! A standard metadata verification job: all local tests, and sums must match a report. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable (c : Scale)

/-- Report digit bound. -/
@[oom_hint] def rad := c.H ^ 8

/-- Claimed sums. -/
@[oom_inline] abbrev Report (K : Type) := K → Fin (rad c)

/-- Per lap: test result and statistics. -/
@[oom_inline] abbrev Mark (K : Type) := Prop × (K → ℕ)

variable {c : Scale} {I K : Type}

/-- The statistics pass and match the claimed sums. -/
def Claims [Fintype I] (f : I → Mark K) (r : Report c K) : Prop :=
  (∀ i, (f i).1) ∧ ∀ k, (r k).val = ∑ i, (f i).2 k

/-- Success indicator. -/
def bitSign (P : Prop) : SignType := if P then 1 else 0

namespace Check

/-- Lap statistics with failure indicator. -/
def data (m : Mark K) : Option K → ℕ
  | none => if m.1 then 0 else 1
  | some k => m.2 k

/-- Cap at overflow value. -/
def clip (c : Scale) (a : Option K → ℕ) (k : Option K) : Fin (rad c + 1) :=
  ⟨min (a k) (rad c), by omega⟩

/-- Accumulate clipped sums. -/
def step (b : Option K → Fin (rad c + 1)) (a : Option K → ℕ) :=
  clip c fun k => (b k).val + a k

lemma step_eq (a a' : Option K → ℕ) : step (clip c a) a' = clip c (a + a') := by
  funext k
  exact Fin.ext (by simp [step, clip]; omega)

/-- Test all sums (no overflow can pass). -/
def finish (r : Report c K) (b : Option K → Fin (rad c + 1)) :=
  bitSign ((b none).val = 0 ∧ ∀ k, (r k).val = (b (some k)).val)

lemma finish_clip [Fintype I] (r : Report c K) (f : I → Mark K) :
    finish r (clip c (∑ i, data (f i))) = bitSign (Claims f r) := by
  have pos : 0 < rad c := by oom
  simp only [finish, clip, Finset.sum_apply, data, Claims]
  congr 1
  apply propext
  apply and_congr
  · rw [show ∀ x, min x (rad c) = 0 ↔ x = 0 by omega]
    simp
  · exact forall_congr' fun k => by omega

end Check

open Check

/-- Lap query budget in terminal evaluation. -/
@[oom_hint] def maxLap (c : Scale) := c.p ^ ⌜3000⌝

/-- Query budget per verification lap. -/
@[oom_hint] def probe (c : Scale) := c.p ^ ⌜256⌝

/-- Verify by scanning, counting failures and adding statistics (all clipped). -/
lemma scan_check [Fintype I] [Finite K]
    (r : Report c K) (f : I → Inbox c → Mark K)
    (hf : ∀ i, Read (f i) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ ⌜300⌝)
    (hk : Nat.card K ≤ c.p ^ ⌜32⌝) :
    ∃ p : c.Processor, ∀ ar x, 1 ≤ ar →
      p.eval ar x = bitSign (Claims (fun i => f i x) r) := by
  obtain ⟨p, hp⟩ := scan (clip c) step step_eq (finish r) _ _
    (fun i => (hf i).map data) (probe c) (by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      oom)
  refine ⟨p, fun ar x ha => ?_⟩
  rw [hp ar x (fun _ => le_rfl) (by oom)]
  exact finish_clip _ _

/-- Scan for terminal job returning product of signs. -/
lemma scan_sign [Fintype I] (f : I → Inbox c → SignType) (time : I → Inbox c → ℕ)
    (h : ∀ i, Read (f i) (time i)) (hi : Nat.card I ≤ c.q) :
    ∃ p : c.Processor, ∀ ar x, (∀ i, time i x ≤ maxLap c) →
      (∑ i, time i x) ≤ 8 * ar * c.q →
      p.eval ar x = ∏ i, f i x := by
  obtain ⟨p, hp⟩ := scan Additive.toMul (fun a x => a * Additive.toMul x)
    (fun _ _ => rfl) id _ _ (fun i => (h i).map Additive.ofMul)
    (maxLap c) (by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      oom)
  exact ⟨p, fun ar x h1 h2 => by rw [hp _ _ h1 h2]; simp⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press
