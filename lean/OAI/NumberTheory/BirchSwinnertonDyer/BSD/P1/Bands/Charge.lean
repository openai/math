module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places

/-!
# Observing the differences

Tally the reveals in increasing depth, and in coordinate order within
each depth (jointly across lanes). This gives the digit estimate:
at *each* place over p the gain in deficit is at least

  lanes × local score − α × entropy shortfall (across all lanes).

Each increment contributes to the total deficit, which we track to use the
global height inequality in Stream. The same shortfall aids entropy accounting.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open NumberField H Prefix
open Real (log)

variable {K : Type} [Field K] [NumberField K] [Places K] {e : Axis}
  {A B : Type}

variable {X Y : Stock K A} {c : ℝ}

lemma step_gain (e : Axis) (X : Stock K A) (v : FPlace K) (hc : 0 ≤ c)
    (f : A → B) {t : ℝ}
    (fee : X.through (some (.full v)) {Obs.record (c • e.val).place f} ≤ t) :
    c * (X.map f).entropy e.val - t ≤ deficit (reveal e X f) v - deficit X v := by
  let W : Config K A := {Obs.record e.val.place f}
  have wd : W.dilate ⟨c, hc⟩ = {Obs.record (c • e.val).place f} := by
    simp [W, Config.dilate, Obs.dilate, Pose.dilate, Obs.record, Base.place]
    rfl
  have h := X.le_gap_adjoin (.full v) W ⟨c, hc⟩
  rw [wd, X.through_record, Stock.entropy_smul _ hc] at h
  exact (sub_le_sub le_rfl fee).trans h

namespace Round

open Common

variable {I J : Type} [Fintype I] [Fintype J]

def count (n : I → J → ℕ) : ℝ := ∑ i, ∑ j, n i j

lemma change_one {f g : I → ℝ} {i}
    (h : ∀ l, l ≠ i → g l = f l) :
    ∑ l, g l - ∑ l, f l = g i - f i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun _ _ ne => sub_eq_zero.mpr (h _ ne))

lemma count_next {n n' : I → J → ℕ} {i j}
    (step : Step (n i) j (n' i)) (same : ∀ l, l ≠ i → n' l = n l) :
    count n' = count n + 1 := by
  rw [← sub_eq_iff_eq_add', count, count,
    change_one (fun l h => by rw [same l h]),
    change_one (fun l h => by rw [step.2 l h]), step.1]
  push_cast; ring

variable [IsGalois ℚ K] (r : Round K) (p : Nat.Primes) (e)
  (b : Module.Basis J ℤ (𝓞 K)) (X)
  (x y : I → A → 𝓞 K)
  (φ : AbovePrime K p → (J → ℕ) → ℝ)

/-- Tally through a given prefix (x incoming, y earlier). -/
def Tally (n : I → J → ℕ) : Prop :=
  ∃ Y R, Path e X Y R ∧
    (∀ i, Opened p b e Y (y i - x i) (n i)) ∧
    R ≤ count n * log p ∧
    ∀ v, (∑ i, (r.point v.val - φ v (n i))) - r.α p * (count n * log p - R) ≤
      deficit Y v.val - deficit X v.val

variable {r p e b X x y φ}
  (cert : ∀ v, r.Certificate p v.val e b (φ v))
  (pair : ∀ i, r.Pair e X (x i) (y i))

include cert in
lemma zero : Tally e X r p b x y φ 0 :=
  ⟨X, 0, .nil _, fun _ _ k hk => (Nat.not_lt_zero k hk).elim, by simp [count],
    fun v => by simp [count, (cert v).start]⟩

include cert pair in
lemma Tally.next {n n'} (h : Tally e X r p b x y φ n) {i j}
    (step : Step (n i) j (n' i)) (same : ∀ l, l ≠ i → n' l = n l) :
    Tally e X r p b x y φ n' := by
  obtain ⟨Y, R, path, opened, le, gain⟩ := h
  let f := letter p b (y i - x i) j (n i j)
  refine ⟨_, _, path.join (.one Y f), ?_, ?_, fun v => ?_⟩
  · intro l
    rcases eq_or_ne l i with rfl|ne
    · exact (opened l).next step
    rw [same _ ne]
    exact (opened l).persist _
  · rw [count_next step same, add_mul, one_mul]
    exact add_le_add le (entropy_letter ..)
  · have g := step_gain e Y v.val (r.α_pos p).le f
      ((cert v).fee ((pair i).continues path.continues) (opened i) step)
    have s := change_one (g := fun l => r.point v.val - φ v (n' l))
      (f := fun l => r.point v.val - φ v (n l)) (fun _ ne => by rw [same _ ne])
    rw [count_next step same]
    linear_combination gain v + g + s

open Classical in
def layer (d : ℕ) (s : Finset (I × J)) :=
  fun (i : I) (j : J) => if (i, j) ∈ s then d+1 else d

include cert pair in
lemma tally [LinearOrder (I × J)] (d : ℕ) :
    Tally e X r p b x y φ (fun _ _ => d) := by
  induction d with
  | zero => exact zero cert
  | succ d ih =>
    suffices ∀ s, Tally e X r p b x y φ (layer d s) by
      convert this Finset.univ using 1; ext; simp [layer]
    intro s
    induction s using Finset.induction_on_max with
    | empty => convert ih using 1; ext; simp [layer]
    | insert a s lt prev =>
      obtain ⟨i, j⟩ := a
      have ni : (i, j) ∉ s := fun m => (lt _ m).false
      refine prev.next cert pair (i := i) (j := j) ⟨by simp [layer, ni], ?_⟩ ?_
      · exact fun _ ne => by simp [layer, ne]
      · exact fun _ ne => funext fun _ => by simp [layer, ne]

lemma wf_total (K : Type) [Field K] [NumberField K] [Places K] [IsGalois ℚ K]
    (p : Nat.Primes) :
    ∑ v : AbovePrime K p, wf v.val = 1 := by
  change ∑ v : AbovePrime K p, degWeight v.val = 1
  simp only [degWeight_above, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

variable {R : ℝ}

lemma aggregate (h : Path e X Y R) {n z : ℝ}
    (g : ∀ v : AbovePrime K p,
      n * r.point v.val - z ≤ deficit Y v.val - deficit X v.val) :
    n * r.gain p - z ≤ total Y - total X := by
  let val : AbovePrime K p ↪ FPlace K := ⟨Subtype.val, Subtype.val_injective⟩
  apply le_trans _ (h.link.gain (Finset.univ.map val))
  rw [gain, Finset.sum_map, Finset.mul_sum, ← one_mul z, ← wf_total K p, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (g v) (degWeight_pos _).le

variable (b)

include pair in
/-- Reveal through all k layers for this p, with the predicted
gain less α times entropy shortfall. -/
public theorem digits (h : r.Valid) (mem : p ∈ r.pool) :
    ∃ Y R, Path e X Y R ∧
      (∀ i, (Y.map (Front.residue b (p.val^r.k) ∘ (y i - x i))).entropy e.val = 0) ∧
      let δ := Fintype.card I * dg K * (r.k * log p) - R
      0 ≤ δ ∧ Fintype.card I * r.gain p - r.α p * δ ≤ total Y - total X := by
  let order := Fintype.equivFin (I × J)
  let := LinearOrder.lift' order order.injective
  choose φ cert using show ∀ v : AbovePrime K p, ∃ φ, r.Certificate p v.val e b φ from by
    intro v
    have hv := certificate ((r.mem_pool.mp mem).1 _ (place_above v)) h e b
    rwa [place_above v] at hv
  obtain ⟨Y, R, path, opened, le, gain⟩ := tally cert pair r.k
  have cnt : count (I := I) (J := J) (fun _ _ => r.k) * log p =
      Fintype.card I * dg K * (r.k * log p) := by
    simp [count, dg, ← RingOfIntegers.rank, Module.finrank_eq_card_basis b, mul_assoc]
  rw [cnt] at le gain
  refine ⟨Y, R, path, fun i => (opened i).free, sub_nonneg.mpr le,
    aggregate path (fun v => ?_)⟩
  simpa [(cert v).stop] using gain v

end Round

/-! ## Completing a round -/

namespace Round

variable {I J : Type} {r : Round K} {M N Q : ℕ}
  (b : Module.Basis J ℤ (𝓞 K))

section
variable {x y : A → 𝓞 K}

lemma remainder (e : Axis)
    (size : M+N ≤ r.modulus * Q)
    (xb : ∀ a ∈ X.values, InCube b M (x a))
    (yb : ∀ a ∈ X.values, InCube b N (y a))
    (free : ∀ p ∈ r.pool, (X.map (Front.residue b (p.val^r.k) ∘ (x-y))).entropy e.val = 0) :
    (X.map (x-y)).entropy e.val ≤ dg K * log Q := by
  have := Module.Finite.finite_basis b
  let R a i := b.repr ((x-y) a) i + N
  let z a := b.equivFun.symm (fun i => R a i / r.modulus)
  have small : (X.map z).values ⊆ {a | InCube b Q a} := by
    rw [Stock.values_map]
    rintro _ ⟨a, m, rfl⟩ i
    have rr : R a i ∈ Set.Ico 0 ((Q:ℤ) * r.modulus) := by
      rcases xb a m i with ⟨lo, hi⟩
      rcases yb a m i with ⟨lo', hi'⟩
      simp only [R, Pi.sub_apply, map_sub, Finsupp.sub_apply]
      rw [mul_comm, ← Nat.cast_mul]
      constructor <;> omega
    rw [← b.equivFun_apply]
    simp only [z, LinearEquiv.apply_symm_apply]
    have pos : 0 < (r.modulus:ℤ) := Int.natCast_pos.mpr r.modulus_pos
    exact ⟨Int.ediv_nonneg rr.1 pos.le, Int.ediv_lt_of_lt_mul pos rr.2⟩
  have budget := (X.map z).entropy_le_of_values (InCube.finite ..) small e.val
  have card : Nat.card {x | InCube b Q x} = _ := InCube.card b Q
  rw [card, e.2, one_mul, Nat.cast_pow, Real.log_pow] at budget
  let w a (p : r.pool) := Front.residue b (p.val.val^r.k) ((x-y) a)
  have pair := X.entropy_pair z w e.val
  rw [X.free_tuple w _ (fun p => free p.val p.2), add_zero] at pair
  refine (X.entropy_mono ?_ e.val).trans (pair.trans budget)
  intro a _ a' _ eq
  obtain ⟨ze, we⟩ := Prod.mk.inj eq
  apply b.repr.injective
  ext i
  have qeq : R a i / r.modulus = R a' i / r.modulus :=
    congrFun (b.equivFun.symm.injective ze) i
  have req : R a i ≡ R a' i [ZMOD r.modulus] := by
    apply Int.modEq_iff_dvd.mpr
    rw [modulus, Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p _ q _ ne
      have hp : p.val.Coprime q.val := (Nat.coprime_primes p.2 q.2).mpr (mt Subtype.ext ne)
      exact Nat.Coprime.isCoprime (hp.pow _ _)
    · intro p m
      unfold R
      rw [add_sub_add_right_eq_sub, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact congrFun (congrFun we ⟨p, m⟩) i
  apply add_right_cancel (b := (N:ℤ))
  exact (Int.emod_add_mul_ediv ..).symm.trans
    ((congrArg₂ (· + _ * ·) (show _ = _ from req) qeq).trans (Int.emod_add_mul_ediv ..))

end

lemma log_modulus :
    log r.modulus = ∑ p ∈ r.pool, r.k * log p := by
  rw [modulus, Nat.cast_prod, Real.log_prod (fun p _ => by have := p.2.pos; positivity)]
  simp [Real.log_pow]

variable [IsGalois ℚ K] [Fintype I] {x y : I → A → 𝓞 K}
  (h : r.Valid) (pay : ∀ p ∈ r.pool, r.α p ≤ c)
  (pair : ∀ i, r.Pair e X (x i) (y i))
include h pay pair

lemma digits_pool (P : Finset Nat.Primes) (sub : P ⊆ r.pool) :
    ∃ Y R, Path e X Y R ∧
      (∀ i, ∀ p ∈ P, (Y.map (Front.residue b (p.val^r.k) ∘ (y i - x i))).entropy e.val = 0) ∧
      let δ := Fintype.card I * dg K * (∑ p ∈ P, r.k * log p) - R
      0 ≤ δ ∧ Fintype.card I * (∑ p ∈ P, r.gain p) - c * δ ≤ total Y - total X := by
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite J
  induction P using Finset.induction_on with
  | empty => exact ⟨_, _, .nil X, by simp, by simp⟩
  | @insert p P hp ih =>
    obtain ⟨Y, _, path, free, nn, gain⟩ := ih ((Finset.subset_insert ..).trans sub)
    have m := sub (Finset.mem_insert_self ..)
    obtain ⟨_, _, path', free', nn', gain'⟩ :=
      digits b (fun i => (pair i).continues path.continues) h m
    refine ⟨_, _, path.join path', fun i q mem => ?_, ?_⟩
    · rcases Finset.mem_insert.mp mem with rfl|mem
      · exact free' i
      · exact (path'.continues.map _).free (free i _ mem)
    rw [Finset.sum_insert hp, Finset.sum_insert hp]
    constructor
    · linear_combination nn + nn'
    · linear_combination gain + gain' + (mul_le_mul_of_nonneg_right (pay p m) nn')

/-- One round: digits then full difference.
The score moves to total deficit, and the tag moves to y (earlier signal). -/
public theorem charge
    (xb : ∀ i, ∀ a ∈ X.values, InCube b N (x i a))
    (yb : ∀ i, ∀ a ∈ X.values, InCube b M (y i a)) :
    ∃ Y R δ, Path e X Y R ∧
      (Y.map (fun a i => y i a - x i a)).entropy e.val = 0 ∧
      (∀ i, r.u.Tag Y e (y i)) ∧
      0 ≤ δ ∧
      R + δ ≤ Fintype.card I * dg K * log (M + N + (r.modulus:ℝ)) ∧
      Fintype.card I * dg K * pSum K (cut K) (r.L.test r.s) r.u.test - c * δ ≤
        total Y - total X := by
  obtain ⟨Z, R, path, free, nn, gain⟩ :=
    digits_pool b h pay pair _ (Finset.Subset.refl _)
  let w a i := y i a - x i a
  let Y := reveal e Z w
  have also : (Y.map w).Also e.val := Z.also_record ..
  have last := Path.one (e := e) Z w
  have all := path.join last
  refine ⟨Y, _, _, all, Stock.entropy_zero_of_also _ also, fun i => ?_, nn, ?_, ?_⟩
  · have lane : (Y.map (y i - x i)).Also e.val := by
      have lane := also.map (fun t => t i)
      rw [Stock.map_map] at lane
      exact lane
    rw [← sub_add_cancel (y i) (x i)]
    exact lane.tagged.add ((pair i).incoming.continues all.continues)
  · let Q := (M+N)/r.modulus + 1
    have lo : M+N ≤ r.modulus * Q := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul r.modulus_pos |>.mp (Nat.lt_succ_self _)).le
    have hi : r.modulus * Q ≤ M+N+r.modulus := by
      simpa [Q, mul_add] using Nat.mul_div_le (M+N) r.modulus
    have rem := (Z.entropy_tuple w e.val).trans (Finset.sum_le_sum (fun i _ =>
      remainder b e lo
        (by rw [path.continues.values]; exact yb i)
        (by rw [path.continues.values]; exact xb i) (free i)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at rem
    have mp : (0:ℝ) < r.modulus := Nat.cast_pos.mpr r.modulus_pos
    apply le_trans (b := Fintype.card I * dg K * log (r.modulus * (Q:ℝ))) _
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hi))
        (mul_nonneg (by positivity) dg_pos.le))
    rw [Real.log_mul mp.ne' (by positivity), log_modulus]
    linear_combination rem
  · rw [mul_assoc, ← r.gain_total]
    exact gain.trans (by gcongr; exact last.link.mono)

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
