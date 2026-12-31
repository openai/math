module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.Live
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Orders and the null quotient

Orders are read off from mark levels with closure. For the power law with
scalars present, compare the tails of powers using telescoping and improve
any purported highest order that is too low.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World

open Tap NNReal

variable {ι A Row : Type} [Ring A] [Algebra ℚ A] (W : World ι A Row)
  {c : ℝ≥0} {h k : ℝ} {x y : W.raw}

/-- Raw order. -/
def high (c : ℝ≥0) (h : ℝ) : AddSubgroup W.raw where
  carrier := {x | ∀ k < h, x ∈ W.mark c k}
  zero_mem' _ _ := zero_mem _
  add_mem' m n k l := add_mem (m k l) (n k l)
  neg_mem' m k l := neg_mem (m k l)

lemma high_iff : x ∈ W.high c h ↔ ∀ k < h, x ∈ W.mark c k := Iff.rfl

lemma mark_le : W.mark c h ≤ W.high c h :=
  fun _ m _ l => W.mark_mono c l.le m

lemma high_mono (c : ℝ≥0) : Antitone (W.high c) :=
  fun _ _ le _ m _ l => m _ (l.trans_le le)

lemma high_all (c) (x) : ∃ h, x ∈ W.high c h :=
  (W.mark_all c x).imp (fun _ m => W.mark_le m)

lemma high_closed (m : ∀ k < h, x ∈ W.high c k) : x ∈ W.high c h := by
  intro k l
  obtain ⟨t, l, l'⟩ := exists_between l
  exact m t l' k l

private lemma best (bad : x ∉ W.high c h) :
    ∃ l < h, x ∈ W.high c l ∧ ∀ z, x ∈ W.high c z → z ≤ l := by
  let S := {l | x ∈ W.high c l}
  have bound (z) (m : z ∈ S) : z < h :=
    lt_of_not_ge fun le => bad (W.high_mono c le m)
  have bdd : BddAbove S := ⟨h, fun z m => (bound z m).le⟩
  have ok : x ∈ W.high c (sSup S) := by
    intro k l
    obtain ⟨t, m, t'⟩ := exists_lt_of_lt_csSup (show S.Nonempty from W.high_all c x) l
    exact m k t'
  exact ⟨_, bound _ ok, ok, fun _ => le_csSup bdd⟩

lemma high_mul (m : x ∈ W.high c h) (n : y ∈ W.high c k) : x * y ∈ W.high c (h + k) := by
  intro z l
  obtain ⟨t, t', t''⟩ := exists_between (sub_lt_iff_lt_add.mpr l)
  rw [show z = t + (z - t) by ring]
  exact W.mark_mul (m t t'') (n (z - t) (by linarith))

private lemma high_pow (m : x ∈ W.high c h) (n : ℕ) : x ^ n ∈ W.high c (n * h) := by
  induction n with
  | zero => simpa using W.mark_le (W.mark_one c)
  | succ n ih => simpa [pow_succ, add_mul] using W.high_mul ih m

private lemma pow_gap (mx : x ∈ W.high c h) (my : y ∈ W.high c h) (d : x - y ∈ W.high c 0) (n : ℕ) :
    x ^ n - y ^ n ∈ W.high c (((n:ℝ) - 1) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y by ring]
    push_cast
    rw [add_sub_cancel_right]
    apply add_mem
    · simpa only [add_zero] using W.high_mul (W.high_pow mx n) d
    · simpa only [sub_mul, one_mul, sub_add_cancel] using W.high_mul ih my

private lemma pure_root (e : apex x.val = 0) {n : ℕ} (hn : 0 < n)
    (m : x ^ n ∈ W.high c (n * h)) : x ∈ W.high c h := by
  have en : apex (x ^ n).val = 0 := by
    change apex (x.val ^ n) = 0
    rw [map_pow, e, zero_pow hn.ne']
  intro t l
  have p := m (n * t) (mul_lt_mul_of_pos_left l (by positivity))
  exact (W.tap_iff x e).mpr (W.tap_root hn (based_of_apex x e) ((W.tap_iff _ en).mp p))

lemma high_nonpos (m : x ∈ W.high c h) (nz : apex x.val ≠ 0) : h ≤ 0 :=
  le_of_forall_lt_imp_le_of_dense (fun t l => (m t l).2 nz)

lemma high_root {n : ℕ} (hn : 0 < n) (m : x ^ n ∈ W.high c (n * h)) : x ∈ W.high c h := by
  by_cases nz : apex x.val = 0
  · exact W.pure_root nz hn m
  obtain ⟨q, hq⟩ := W.scalar x
  have hn' : 0 < (n:ℝ) := by positivity
  have power : apex (x ^ n).val ≠ 0 := by
    change apex (x.val ^ n) ≠ 0
    have : Nontrivial (Signal A Row) := ⟨_, _, nz⟩
    rw [map_pow, ← hq, ← map_pow]
    exact ((map_ne_zero _).mpr (pow_ne_zero _ (fun e => nz (by rw [← hq, e, map_zero]))))
  have hh : h ≤ 0 := nonpos_of_mul_nonpos_right (W.high_nonpos m power) hn'
  let z := algebraMap ℚ W.raw q
  have base := W.mark_le (W.mark_scalar c q)
  have e : apex (x - z).val = 0 := by
    change apex (x.val - algebraMap ℚ _ q) = _
    rw [map_sub, apex_scalar, hq, sub_self]
  by_contra bad
  obtain ⟨l, lt, ml, top⟩ := W.best bad
  let w := ((n:ℝ) - 1) * l
  have md : x - z ∈ W.high c l := sub_mem ml (W.high_mono _ (lt.le.trans hh) base)
  have gap : x ^ n - (x - z) ^ n ∈ W.high c w :=
    W.pow_gap ml md (by rw [sub_sub_cancel]; exact base) n
  have lw : l < w/n := by
    apply (lt_div_iff₀ hn').mpr
    unfold w
    linarith
  apply (lt_min lt lw).not_ge
  apply top
  rw [← sub_add_cancel x z]
  refine add_mem (W.pure_root e hn ?_) (W.high_mono _ ((min_le_left ..).trans hh) base)
  rw [← sub_sub_cancel (x ^ n) ((x - z) ^ n)]
  exact sub_mem (W.high_mono c (by gcongr; exact min_le_left ..) m)
    (W.high_mono c ((le_div_iff₀' hn').mp (min_le_right ..)) gap)

/-- Null ideal = arbitrarily high base marks. -/
def null : Ideal W.raw where
  carrier := {x | ∀ h, x ∈ W.mark 0 h}
  zero_mem' _ := zero_mem _
  add_mem' m n h := add_mem (m h) (n h)
  smul_mem' x _ m h := by
    obtain ⟨k, mx⟩ := W.mark_all 0 x
    rw [show h = k + (h - k) by ring]
    exact W.mark_mul mx (m _)

abbrev R := W.raw ⧸ W.null

def Q : W.raw →+* W.R := Ideal.Quotient.mk W.null

lemma onto : Function.Surjective W.Q := Ideal.Quotient.mk_surjective

lemma Q_scalar (q : ℚ) : W.Q (algebraMap ℚ W.raw q) = algebraMap ℚ W.R q := rfl

lemma null_iff : W.Q x = 0 ↔ ∀ h, x ∈ W.mark 0 h := Ideal.Quotient.eq_zero_iff_mem

lemma mark_of_null (e : W.Q x = 0) (c h) : x ∈ W.mark c h :=
  W.mark_raise c (W.null_iff.mp e h)

lemma mark_of_eq (m : x ∈ W.mark c h) (e : W.Q x = W.Q y) : y ∈ W.mark c h := by
  have z : W.Q (y - x) = 0 := by rw [map_sub, e, sub_self]
  simpa only [sub_add_cancel] using add_mem (W.mark_of_null z c h) m

lemma apex_of_eq (e : W.Q x = W.Q y) : apex x.val = apex y.val := by
  have z : W.Q (x - y) = 0 := by rw [map_sub, e, sub_self]
  by_contra ne
  exact not_le_of_gt (zero_lt_one' ℝ) ((W.mark_of_null z 0 1).2
    (show apex (x.val - y.val) ≠ 0 from by rw [map_sub]; exact sub_ne_zero.mpr ne))

/-- Order on the quotient. -/
def layer (c : ℝ≥0) (h : ℝ) : AddSubgroup W.R := (W.high c h).map W.Q

lemma layer_iff : W.Q x ∈ W.layer c h ↔ x ∈ W.high c h := by
  refine ⟨?_, fun m => ⟨_, m, rfl⟩⟩
  rintro ⟨y, m, e⟩ k l
  exact W.mark_of_eq (m k l) e

lemma Q_layer (m : x ∈ W.mark c h) : W.Q x ∈ W.layer c h :=
  W.layer_iff.mpr (W.mark_le m)

lemma layer_mono (c) : Antitone (W.layer c) := by
  rintro h k le _ ⟨x, m, rfl⟩
  exact W.layer_iff.mpr (W.high_mono _ le m)

lemma layer_closed (c h x) (m : ∀ k < h, x ∈ W.layer c k) : x ∈ W.layer c h := by
  obtain ⟨_, rfl⟩ := W.onto x
  exact W.layer_iff.mpr (W.high_closed (fun k l => W.layer_iff.mp (m k l)))

lemma layer_all (c x) : ∃ h, x ∈ W.layer c h := by
  obtain ⟨x, rfl⟩ := W.onto x
  exact (W.high_all c x).imp (fun _ => W.layer_iff.mpr)

lemma layer_scalar (c q) : algebraMap ℚ W.R q ∈ W.layer c 0 :=
  W.Q_layer (W.mark_scalar c q)

lemma layer_mul {c h k x y} (m : x ∈ W.layer c h) (n : y ∈ W.layer c k) :
    x * y ∈ W.layer c (h + k) := by
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨y, n, rfl⟩ := n
  exact ⟨_, W.high_mul m n, map_mul W.Q x y⟩

lemma layer_root {c h x} {n : ℕ} (hn : 0 < n) (m : x ^ n ∈ W.layer c (n * h)) :
    x ∈ W.layer c h := by
  obtain ⟨x, rfl⟩ := W.onto x
  rw [← map_pow] at m
  exact W.layer_iff.mpr (W.high_root hn (W.layer_iff.mp m))

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Contact.World
