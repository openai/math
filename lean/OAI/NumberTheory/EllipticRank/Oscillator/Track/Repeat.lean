module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.String

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

/-- Distinct wires for `num` copies. -/
@[internal] def lane (j : Marker) : ℕˢ ⟶ᵢ Pin :=
  ★[n := num](fun t =>
    if t = 0 then .inl j else if h : t-1<n then .inr (.inr ⟨_,h⟩) else .inl j)

variable (j : Marker)

theorem lane_zero : lane j 0 = lead j := by standardize; simp

/-- After `n` copies we can use all but future wires. -/
@[internal] def range (n : ℕˢ) : Ports := ★[w := lane j, N := num](
  fun i => ∀ k, n ≤ k → k < N → i ≠ w k)

theorem stays_aux (k : Marker) : aux k ∈ range j 0 := by
  standardize
  intro _ _ _
  beta_reduce
  split_ifs <;> simp

theorem stays_lead (k : Marker) (ne : k ≠ j) : lead k ∈ range j 0 := by
  standardize with ne
  intro _ _ _
  beta_reduce
  split_ifs <;> simp [ne]

theorem range_up (n : ℕˢ) : ∀ k ∈ range j n, k ∈ range j (n+1) := by
  standardize
  exact fun _ h _ a b => h _ (by omega) b

private theorem lane_ne {n k} (a : n < k) (b : k < num) : lane j n ≠ lane j k := by
  standardize with a b
  beta_reduce
  split_ifs <;> first | omega | (simp; try omega)

theorem range_iff (n) (i) :
    i ∈ range j n ↔ ∀ k, n ≤ k → k < num → i ≠ lane j k := by standardize; rfl

theorem lane_range (n) : lane j n ∈ range j (n+1) :=
  (range_iff ..).mpr fun _ e => lane_ne _ (by standardize with e; omega)

theorem lane_diff {n} (h : n+1 < num) : lane j (n+1) ≠ lane j n :=
  (lane_ne _ (by standardize; omega) h).symm

theorem range_one {n} (h : n < num) : ∀ i ∈ range j n, i ∈ rest (port (lane j n)) := by
  intro i e
  simp [(range_iff ..).mp e n le_rfl h]

theorem range_two {n} (h : n+1 < num) :
    ∀ i ∈ range j n, i ∈ rest (fork (lane j (n+1)) (lane j n)) := by
  intro i e
  rw [range_iff] at e
  simp [e _ (by standardize; omega) h, e _ le_rfl (by standardize with h; omega)]

variable (p : Pass)

/-- Add `n` voices to `u`. -/
@[internal] def copies (u : Keys E) : ℕˢ ⟶ᵢ Keys E :=
  ★[a := opack fun (n : ℕˢ) => opack fun k => voice (E:=E) (lane j n) p ⋈ k](Nat.rec u a)

variable {u : Keys E}

theorem copies_zero : copies j p u 0 = u := by standardize; rfl
theorem copies_succ (n) : copies j p u (n+1) = voice (lane j n) p ⋈ copies j p u n := by
  standardize; rfl

theorem copies_zone (h : Uses (range j 0) u) (n) : Uses (range j n) (copies j p u n) := by
  have z : Uses (range j 0) (copies j p u 0) := by rwa [copies_zero]
  have s (k) (h : Uses (range j k) (copies j p u k)) :
      Uses (range j (k+1)) (copies j p u (k+1)) := by
    rw [copies_succ]
    exact (voice_zone (lane_range _ _) _).joint (h.extend (range_up _ _))
  standardize with z s
  induction n with
  | zero => exact z
  | succ k h => exact s k h

theorem copies_rate (n m : ℕˢ) :
    rate (copies j p u n) m = (n:ℝˢ) * info (Tone E) + rate u m := by
  have z : rate (copies j p u 0) m = (0:ℕˢ) * info (Tone E) + rate u m := by
    rw [copies_zero]
    standardize; simp
  have s (k : ℕˢ) (h : rate (copies j p u k) m = k * info (Tone E) + rate u m) :
      rate (copies j p u (k+1)) m = (k+1:ℕˢ) * info (Tone E) + rate u m := by
    rw [copies_succ,joint_rate,voice_rate,h]
    standardize; push_cast; ring
  standardize with z s
  induction n with
  | zero => exact z
  | succ k h => exact s k h

theorem copies_small (a : Cheap u) {n} (h : n ≤ num) (m) :
    rate (copies j p u n) m ≤ (num:ℝˢ) * Q 705 := by
  rw [copies_rate]
  have t : (n:ℝˢ) ≤ num := by cash
  trop [tone_info E,info_nonneg (Tone E),a.small m,show (0:ℝˢ) ≤ n by cash]

theorem copies_ok (a : Cheap u) {n} (h : n ≤ num) :
    Playable (copies j p u n) := by
  have t : (n:ℝˢ) ≤ num := by cash
  have k : Terse n := terse_small_nat (by trop)
  exact fits (by brief [a.name]) (fun m => by trop [copies_small j p a h m])
