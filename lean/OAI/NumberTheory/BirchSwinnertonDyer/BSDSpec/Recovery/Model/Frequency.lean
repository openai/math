module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Stream

/-! # Streams: threshold fit, and alternating ambiguity -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model

open Filter Topology
open scoped Classical

private def upto (n : ℕ) := {p : Nat.Primes | p.val ≤ n}
private def below (n : ℕ) := {p : Nat.Primes | p.val < n}

private theorem finite_upto (n : ℕ) : (upto n).Finite :=
  (Set.finite_Iic n).preimage (Subtype.val_injective.injOn)

private theorem tendsto_upto : Tendsto (fun n => (upto n).ncard) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  obtain ⟨s,-,hs,rfl⟩ := (Set.infinite_univ (α := Nat.Primes)).exists_subset_ncard_eq k
  obtain ⟨m,hm⟩ := (hs.image Subtype.val).bddAbove
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Set.ncard_le_ncard (fun p hp => (hm ⟨p,hp,rfl⟩).trans hn) (finite_upto n)

private def seen (S : Set Nat.Primes) (n : ℕ) := (S ∩ below n).ncard

private theorem seen_next (S : Set Nat.Primes) (n : ℕ) :
    seen S (n+1) = seen S n + if ∃ p ∈ S, p.val = n then 1 else 0 := by
  unfold seen
  split
  · rename_i h
    obtain ⟨p,hp,rfl⟩ := h
    have : below (p.val+1) = insert p (below p.val) := by
      ext q
      rw [Set.mem_insert_iff]
      change q.val < _ ↔ _
      rw [Nat.lt_succ_iff]
      rw [le_iff_eq_or_lt, Subtype.val_inj]; rfl
    rw [this, Set.inter_insert_of_mem hp]
    exact Set.ncard_insert_of_notMem (by simp [below])
      ((finite_upto p.val).subset fun _ ht => Nat.le_of_lt ht.2)
  · rename_i h
    have : S ∩ below (n+1) = S ∩ below n := by
      ext q
      constructor
      · exact fun ⟨hq,hn⟩ => ⟨hq, (Nat.le_of_lt_succ hn).lt_of_ne fun e => h ⟨_,hq,e⟩⟩
      · exact fun ⟨hq,hn⟩ => ⟨hq, Nat.lt_succ_of_lt hn⟩
    rw [this,add_zero]

private def turns (S : Set Nat.Primes) (i : ℕ) :=
  {p ∈ S | seen S p % 2 = i}

private theorem count_turns (S : Set Nat.Primes) (n i : ℕ) (hi : i < 2) :
    seen (turns S i) n = (seen S n + (1-i)) / 2 := by
  induction n with
  | zero =>
    have : below 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p => Nat.not_lt_zero p
    rw [seen, seen, this, Set.inter_empty, Set.inter_empty, Set.ncard_empty]
    omega
  | succ n ih =>
    have e : (∃ p ∈ turns S i, p.val = n) ↔ (∃ p ∈ S, p.val = n) ∧ seen S n % 2 = i := by
      constructor
      · rintro ⟨p,⟨h,k⟩,rfl⟩; exact ⟨⟨_,h,rfl⟩,k⟩
      · rintro ⟨⟨p,h,rfl⟩,k⟩; exact ⟨_,⟨h,k⟩,rfl⟩
    rw [seen_next, seen_next, ih, if_congr e rfl rfl]
    clear e ih
    generalize (∃ p ∈ S, p.val = n) = P
    by_cases hp : P
    · simp only [hp,true_and,_root_.ite_true]
      split <;> omega
    · simp [hp]

private theorem density_turns {S d} (h : HasPrimeDensity S (2*d)) (i) (hi : i < 2) :
    HasPrimeDensity (turns S i) d := by
  have hhalf : Tendsto (fun n => freq S n / 2) atTop (𝓝 d) := by
    have H := (show Tendsto (freq S) _ _ from h).div_const 2
    rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at H
  refine hhalf.congr_dist (f₂ := freq (turns S i)) ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_upto)
  rw [freq, freq, div_right_comm, Real.dist_eq, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) {p : Nat.Primes | p.val ≤ n}.ncard)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have a := count_turns S (n+1) i hi
  unfold seen at a
  rw [show below (n+1) = {p : Nat.Primes | p.val ≤ n} from Set.ext fun _ => Nat.lt_succ_iff] at a
  generalize (S ∩ _).ncard = x, (turns S i ∩ _).ncard = y at a ⊢
  have hx : x ≤ 2*y + 1 := by omega
  have hy : 2*y ≤ x + 1 := by omega
  have hx' : (x:ℝ) ≤ 2*y+1 := by exact_mod_cast hx
  have hy' : 2*(y:ℝ) ≤ x+1 := by exact_mod_cast hy
  rw [abs_le]
  constructor <;> linarith

/-- Alternating the wrong raw reading gives error density exactly d
on either side. -/
theorem ambiguous_of_density (T U : Target) (d)
    (h : HasPrimeDensity {p | T.raw p ≠ U.raw p} (2*d)) :
    Ambiguous T U d := by
  let S := {p : Nat.Primes | T.raw p ≠ U.raw p}
  let stream (p) := if seen S p % 2 = 0 then U.raw p else T.raw p
  refine ⟨stream, fun p => ?_, ?_, ?_⟩
  · unfold stream
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have e : {p : Nat.Primes | stream p ≠ T.raw p} = turns S 0 := by
      ext p
      change stream p ≠ _ ↔ (_ ≠ _ ∧ _)
      unfold stream
      split
      · simp only [*, and_true]; exact ne_comm
      · simp [*]
    rw [e]; exact density_turns h _ (by decide)
  · have e : {p : Nat.Primes | stream p ≠ U.raw p} = turns S 1 := by
      ext p
      change stream p ≠ _ ↔ (_ ≠ _ ∧ _)
      unfold stream
      split <;> simp [*]
      omega
    rw [e]; exact density_turns h _ (by decide)

private theorem card_where (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ({p : Nat.Primes | P p} ∩ {p | p.val ≤ n}).ncard =
      ((Finset.range (n+1)).filter fun p => p.Prime ∧ P p).card := by
  have inj : Function.Injective (fun p : Nat.Primes => p.val) := Subtype.val_injective
  rw [← inj.injOn.ncard_image, ← Set.ncard_coe_finset]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_inter_iff, _root_.Set.mem_ofPred_eq,
    Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨q,⟨a,b⟩,rfl⟩; exact ⟨b,q.prop,a⟩
  · rintro ⟨a,b,c⟩; exact ⟨⟨p,b⟩,⟨c,a⟩,rfl⟩

theorem freq_eq (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    freq {p | P p} n =
      (((Finset.range (n+1)).filter fun p => p.Prime ∧ P p).card : ℝ) /
        ((Finset.range (n+1)).filter Nat.Prime).card := by
  have a := card_where n (fun _ => True)
  simp only [and_true, _root_.Set.ofPred_true, Set.univ_inter] at a
  rw [freq, card_where, a]

/-! ## Comparing mismatch fractions -/

private theorem freq_mono {S T : Set Nat.Primes} (h : S ⊆ T) (n) :
    freq S n ≤ freq T n :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ h) ((finite_upto n).inter_of_right _))) (by positivity)

private theorem freq_add {S A B : Set Nat.Primes} (h : S ⊆ A ∪ B) (n) :
    freq S n ≤ freq A n + freq B n := by
  apply (freq_mono h n).trans
  rw [freq,freq,freq, ← add_div, Set.union_inter_distrib_right]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_union_le _ _

private theorem freq_vanish {S : Set Nat.Primes} (h : S.Finite) :
    Tendsto (freq S) atTop (𝓝 0) := by
  have upper : Tendsto (fun n => S.ncard / ((upto n).ncard : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_upto)
  exact squeeze_zero (fun _ => by unfold freq; positivity)
    (fun n => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left h)) (by positivity)) upper

def away (N : ℕ) : Set Nat.Primes := {p | ¬ (p:ℕ) ∣ N}

private theorem freq_away_inter {S : Set Nat.Primes} {d : ℝ}
    (hd : Tendsto (freq S) atTop (𝓝 d)) {N : ℕ} (hN : 0 < N) :
    Tendsto (freq (away N ∩ S)) atTop (𝓝 d) := by
  have hfin : ((away N)ᶜ).Finite :=
    (finite_upto N).subset fun _ hp => Nat.le_of_dvd hN (not_not.mp hp)
  have lo := hd.sub (freq_vanish hfin)
  rw [sub_zero] at lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hd
    (fun n => sub_le_iff_le_add.mpr (freq_add (by grind) n))
    (freq_mono Set.inter_subset_right)

private theorem freq_away {N : ℕ} (hN : 0 < N) :
    Tendsto (freq (away N)) atTop (𝓝 1) := by
  rw [← Set.inter_univ (away N)]
  refine freq_away_inter (tendsto_const_nhds.congr' ?_) hN
  filter_upwards [tendsto_upto.eventually (eventually_gt_atTop 0)] with n hn
  rw [freq,Set.univ_inter,div_self (Nat.cast_ne_zero.mpr hn.ne')]

def misses (T : Target) (s : ℕ → ℚ) : Set Nat.Primes :=
  {p | ¬ accepts T p (s p)}

def fraction (T : Target) (s : ℕ → ℚ) (N n : ℕ) : ℝ :=
  freq (away N ∩ misses T s) n / freq (away N) n

private theorem Reads.limit_bound {T : Target} {s : ℕ → ℚ}
    (h : Reads T s) {N : ℕ} (hN : 0 < N) :
    ∃ e < delta T.g, ∀ᶠ n in atTop, fraction T s N n ≤ e := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,he'⟩ := exists_between hd
  refine ⟨e,he',?_⟩
  have up := (freq_away hN).const_mul e
  rw [mul_one] at up
  filter_upwards [h, (freq_away hN).eventually (lt_mem_nhds zero_lt_one),
    up.eventually (lt_mem_nhds he)] with n hn hp hdn
  exact (div_le_iff₀ hp).mpr (le_trans (freq_mono Set.inter_subset_right n)
    (le_trans hn hdn.le))

theorem Reads.agree {T : Target} {s : ℕ → ℚ} (h : Reads T s)
    {N : ℕ} (hN : 0 < N) :
    ∀ᶠ n in atTop, fraction T s N n < delta T.g :=
  let ⟨_,he,ev⟩ := h.limit_bound hN
  ev.mono fun _ hx => hx.trans_lt he

/-- For a wrong class the lower density of mismatches exceeds threshold. -/
theorem Reads.lower {T U : Target} {s : ℕ → ℚ} (h : Reads T s) (sep : Separation)
    {N : ℕ} (hN : 0 < N) (hnot : ¬ T.A.Isogenous U.A) :
    ∃ e > delta U.g, ∀ᶠ n in atTop, e < fraction U s N n := by
  obtain ⟨e,he,hev⟩ := h.limit_bound hN
  obtain ⟨d,hd,hd₀,hd₁⟩ := sep _ _ hnot
  have small (g) : delta g ≤ 1 / 8 := by
    unfold delta
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [le_max_left (1:ℝ) (g:ℝ)]
  have gap : delta U.g < d - e := by
    by_cases hTU : T.g = U.g
    · rw [← hTU]; linarith
    · rw [hd₁ hTU]; linarith [small T.g, small U.g]
  obtain ⟨c,hc,hc'⟩ := exists_between gap
  refine ⟨c,hc,?_⟩
  have den := (freq_away_inter hd hN).div (freq_away hN) one_ne_zero
  rw [div_one] at den
  have cover : disagreement T U ⊆ misses U s ∪ misses T s := by
    intro p hp
    by_cases x : accepts T p (s p)
    · exact Or.inl fun y => hp ⟨_,x,y⟩
    · exact Or.inr x
  filter_upwards [hev, den.eventually (lt_mem_nhds (lt_sub_iff_add_lt.mp hc'))] with n hn hden
  apply lt_of_add_lt_add_right
  refine (lt_of_le_of_lt (add_le_add le_rfl hn) hden).trans_le ?_
  unfold fraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold freq; positivity)
  apply freq_add
  rw [← Set.inter_union_distrib_left]
  exact Set.inter_subset_inter_right _ cover

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model
