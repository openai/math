module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BJetBasic

/-!
# Paying with waves

The degree holes of bchirp (ADS reference) are conditions on degrees
at which a compiled coefficient can be nonzero.

Here, formulate a version for paying:
* `Settled`: how the counts of wave stamps and marker stamps of
  a pen must balance.
* `billHead`: candidate minimal degrees responding to a marker.
* `Ledger`: select multiple such marker pairs and count the minimum
  number of waves that a response must use.

That these restrictions actually hold on effective outputs (and the
precise circumstances to use them within the compiled score) is
another matter. In particular a balance between **signed** counts,
txn by txn, alone would not tell us that *any* waves are spent at
a degree with two markers of opposite signs. We use another variation
of the inputs to demand more than balance: the `present` condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {n : ℕ}

/-- Condition on a transaction bill.

Signed wave counts, for each species, must equal the signed marker count.
Moreover if *any* marker is used, all species have to be present, even
when markers balance.
-/
structure SettledTxn (bill : Coin n → ℕ) (b : Fin n) : Prop where
  balanced (i) :
    bill (.wave b i false) + bill (.mark b true) =
    bill (.wave b i true) + bill (.mark b false)
  present (i) {neg} : bill (.mark b neg) ≠ 0 →
    bill (.wave b i false) + bill (.wave b i true) ≠ 0

/-- Condition on a solo bill. The waves must come in pairs.
Each positive marker needs one positive wave, likewise for negative.
If muted, that's all of them. -/
structure SettledSolo (bill : Coin n → ℕ) (b : Fin n) : Prop where
  balanced : bill (.solo b false) = bill (.solo b true)
  tends (neg) : bill (.drive b neg) ≤ bill (.solo b neg)
  muted : Pen.muted (true, b) = true → ∀ neg, bill (.drive b neg) = bill (.solo b neg)

/-- Degree-hole condition for a pen. -/
structure Settled (bill : Coin n → ℕ) : Prop where
  txn (b) : SettledTxn bill b
  solo (b) : SettledSolo bill b

theorem Settled.zero : Settled (n := n) 0 :=
  ⟨fun _ => ⟨fun _ => rfl, fun _ _ h => False.elim (h rfl)⟩,
   fun _ => ⟨rfl, fun _ => le_rfl, fun _ _ => rfl⟩⟩

theorem Settled.add {x y : Coin n → ℕ} (hx : Settled x) (hy : Settled y) :
    Settled (x + y) where
  txn b := by
    constructor
    · intro i
      simp only [Pi.add_apply]
      have := (hx.txn b).balanced i
      have := (hy.txn b).balanced i
      omega
    · intro i neg
      simp only [Pi.add_apply]
      have := (hx.txn b).present i (neg := neg)
      have := (hy.txn b).present i (neg := neg)
      omega
  solo b := {
    balanced := congrArg₂ (· + ·) (hx.solo b).balanced (hy.solo b).balanced
    tends := fun neg => Nat.add_le_add ((hx.solo b).tends neg) ((hy.solo b).tends neg)
    muted := fun h neg => congrArg₂ (· + ·) ((hx.solo b).muted h neg) ((hy.solo b).muted h neg)
  }

/-! ## Heads -/

variable {σ : Type*} (stamp : Coin n → σ)

/-- The head degree for a signed transaction marker. -/
def txnHead (b : Fin n) (neg : Bool) : MI σ :=
  (∑ i, MI.basis (stamp (.wave b i neg))) + MI.basis (stamp (.mark b neg))

/-- The head degree for a signed solo marker, in an unmuted batch.
In a muted batch still useful as a lower bound. -/
def soloHead (b : Fin n) (neg : Bool) : MI σ :=
  MI.basis (stamp (.solo b false)) + MI.basis (stamp (.solo b true)) +
    MI.basis (stamp (.drive b neg))

/-- Both types of head. -/
def billHead (b : Bool × Fin n) (neg : Bool) : MI σ :=
  match b with
  | (false, i) => txnHead stamp i neg
  | (true, i) => soloHead stamp i neg

theorem txnHead_off (b : Fin n) (neg : Bool) {x} (h : x ∉ Set.range stamp) :
    txnHead stamp b neg x = 0 := by
  have h' (c) : x ≠ stamp c := fun he => h ⟨c, he.symm⟩
  simp [txnHead, Finset.sum_apply, MI.basis_ne (h' _)]

theorem soloHead_off (b : Fin n) (neg : Bool) {x} (h : x ∉ Set.range stamp) :
    soloHead stamp b neg x = 0 := by
  have h' (c) : x ≠ stamp c := fun he => h ⟨c, he.symm⟩
  simp [soloHead, MI.basis_ne (h' _)]

section Weight

variable [Finite σ]

theorem weight_txnHead {R : Type*} [AddCommMonoid R] (w : σ → R) (b : Fin n) (neg : Bool) :
    MI.weight w (txnHead stamp b neg) =
    (∑ i, w (stamp (.wave b i neg))) + w (stamp (.mark b neg)) := by
  let wt : MI σ →+ R := ⟨⟨MI.weight w, MI.weight_zero w⟩, MI.weight_add w⟩
  have ww (x) : wt (MI.basis x) = w x := MI.weight_basis ..
  change wt _ = _
  simp [txnHead, ww]

theorem weight_soloHead {R : Type*} [AddCommMonoid R] (w : σ → R) (b : Fin n) (neg : Bool) :
    MI.weight w (soloHead stamp b neg) =
    w (stamp (.solo b false)) + w (stamp (.solo b true)) + w (stamp (.drive b neg)) := by
  simp [soloHead]

theorem size_txnHead (b : Fin n) (neg : Bool) : MI.size (txnHead stamp b neg) = 25 := by
  let len : MI σ →+ ℕ := ⟨⟨MI.size, MI.size_zero⟩, MI.size_add⟩
  have ll (x) : len (MI.basis x) = 1 := MI.size_basis ..
  change len _ = _
  simp [txnHead, ll]

theorem size_soloHead (b : Fin n) (neg : Bool) : MI.size (soloHead stamp b neg) = 3 := by
  simp [soloHead]

end Weight

variable {stamp}

section
variable (hs : Function.Injective stamp)
include hs

theorem txnHead_stamp (b : Fin n) (neg : Bool) (c : Coin n) :
    txnHead stamp b neg (stamp c) = if c.batch = (false, b) ∧ c.neg = neg then 1 else 0 := by
  classical
  cases c with
  | wave b' j s =>
    rw [txnHead, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [MI.basis, hs.eq_iff, Coin.batch, Coin.neg]
    · intro i _ hij
      simp [MI.basis, hs.eq_iff, hij.symm]
    · simp
  | _ => simp [txnHead, Finset.sum_apply, MI.basis, hs.eq_iff, Coin.batch, Coin.neg]

theorem soloHead_stamp (b : Fin n) (neg : Bool) (c : Coin n) :
    soloHead stamp b neg (stamp c) =
    if c.batch = (true, b) ∧ (c.Wave = true ∨ c.neg = neg) then 1 else 0 := by
  cases c with
  | solo b' s => cases s <;> simp [soloHead, MI.basis, hs.eq_iff, Coin.batch, Coin.Wave]
  | _ => simp [soloHead, MI.basis, hs.eq_iff, Coin.batch, Coin.Wave, Coin.neg]

theorem billHead_marker (b b' : Bool × Fin n) (neg s : Bool) :
    billHead stamp b neg (stamp (.marker b' s)) =
    if b' = b ∧ s = neg then 1 else 0 := by
  rcases b with ⟨_ | _, b⟩ <;> rcases b' with ⟨_ | _, b'⟩ <;>
    simp [billHead, txnHead_stamp hs, soloHead_stamp hs, Coin.marker, Coin.batch,
      Coin.Wave, Coin.neg]

theorem billHead_ne_zero (b : Bool × Fin n) (neg : Bool) : billHead stamp b neg ≠ 0 := by
  intro h
  simpa [billHead_marker hs] using congrFun h (stamp (.marker b neg))

theorem billHead_le_iff {b b' : Bool × Fin n} {neg s : Bool} :
    billHead stamp b neg ≤ billHead stamp b' s ↔ b = b' ∧ neg = s := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; exact le_rfl⟩
  by_contra hn
  simpa [billHead_marker hs, hn] using h (stamp (.marker b neg))

theorem billHead_eq_iff {b b' : Bool × Fin n} {neg s : Bool} :
    billHead stamp b neg = billHead stamp b' s ↔ b = b' ∧ neg = s :=
  ⟨fun h => (billHead_le_iff hs).mp h.le, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem settled_txnHead (b : Fin n) (neg : Bool) :
    Settled (txnHead stamp b neg ∘ stamp) where
  txn a := by
    constructor
    · intro i
      simp [txnHead_stamp hs, Coin.batch, Coin.neg, add_comm]
    · intro i s
      by_cases h : a = b
      · subst a
        cases neg <;> simp [txnHead_stamp hs, Coin.batch, Coin.neg]
      · simp [txnHead_stamp hs, Coin.batch, h]
  solo a := by constructor <;> simp [txnHead_stamp hs, Coin.batch]

theorem settled_soloHead (b : Fin n) (neg : Bool) (h : muted (true, b) ≠ true) :
    Settled (soloHead stamp b neg ∘ stamp) where
  txn a := by constructor <;> simp [soloHead_stamp hs, Coin.batch]
  solo a := by
    constructor
    · simp [soloHead_stamp hs, Coin.batch, Coin.Wave]
    · intro s
      simp [soloHead_stamp hs, Coin.batch, Coin.Wave, Coin.neg]
      split_ifs <;> simp_all
    · intro ha s
      have : a ≠ b := fun he => h (he ▸ ha)
      simp [soloHead_stamp hs, Coin.batch, this]

end

/-! ## Paying for the markers -/

namespace Settled

variable {b : Fin n} {neg : Bool}

section
variable {d : MI σ} (h : Settled (d ∘ stamp)) (hs : Function.Injective stamp)
include h hs

theorem soloHead_le (hm : d (stamp (.drive b neg)) ≠ 0) : soloHead stamp b neg ≤ d := by
  intro x
  by_cases hx : x ∈ Set.range stamp
  · obtain ⟨c, rfl⟩ := hx
    rw [soloHead_stamp hs]
    split
    case isFalse => exact Nat.zero_le _
    rename_i hc
    cases c with
    | solo a s =>
      have hab : a = b := congrArg Prod.snd hc.1
      subst a
      have ht := (h.solo b).tends neg
      have hb := (h.solo b).balanced
      simp only [Function.comp_apply] at ht hb
      change 1 ≤ d (stamp (.solo b s))
      cases neg <;> cases s <;> omega
    | drive a s =>
      simp [Coin.batch, Coin.neg, Coin.Wave] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact Nat.pos_of_ne_zero hm
    | _ => simp [Coin.batch] at hc
  · rw [soloHead_off stamp b neg hx]
    exact Nat.zero_le _

theorem txnHead_le (hm : d (stamp (.mark b neg)) ≠ 0)
    (hc : d (stamp (.mark b (!neg))) ≤ d (stamp (.mark b neg))) :
    txnHead stamp b neg ≤ d := by
  intro x
  by_cases hx : x ∈ Set.range stamp
  · obtain ⟨c, rfl⟩ := hx
    rw [txnHead_stamp hs]
    split
    case isFalse => exact Nat.zero_le _
    rename_i ha
    cases c with
    | wave a i s =>
      have hab : a = b := congrArg Prod.snd ha.1
      have hsn : s = neg := ha.2
      subst a; subst s
      have he := (h.txn b).balanced i
      have hp := (h.txn b).present i (neg := neg) hm
      simp only [Function.comp_apply] at he hp
      change 1 ≤ d (stamp (.wave b i neg))
      cases neg <;> simp only [Bool.not_true, Bool.not_false] at hc <;> omega
    | mark a s =>
      simp [Coin.batch, Coin.neg] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact Nat.pos_of_ne_zero hm
    | _ => simp [Coin.batch] at ha
  · rw [txnHead_off stamp b neg hx]
    exact Nat.zero_le _

theorem txnHead_le_of_two (hm : d (stamp (.mark b neg)) ≠ 0)
    (hc : d (stamp (.mark b false)) + d (stamp (.mark b true)) ≤ 2) :
    txnHead stamp b neg ≤ d := by
  apply h.txnHead_le hs hm
  cases neg <;> simp only [Bool.not_true, Bool.not_false] <;> omega

theorem some_txnHead_le (hm : d (stamp (.mark b neg)) ≠ 0) :
    ∃ e, txnHead stamp b e ≤ d := by
  rcases le_total (d (stamp (.mark b (!neg)))) (d (stamp (.mark b neg))) with hc | hc
  · exact ⟨_, h.txnHead_le hs hm hc⟩
  · exact ⟨!neg, h.txnHead_le hs (by omega) (by simpa using hc)⟩

theorem txn_split (hm : d (stamp (.mark b neg)) ≠ 0)
    (hc : d (stamp (.mark b false)) + d (stamp (.mark b true)) ≤ 2) :
    ∃ r : MI σ, txnHead stamp b neg + r = d ∧ Settled (r ∘ stamp) := by
  obtain ⟨r, rfl⟩ := exists_add_of_le (h.txnHead_le_of_two hs hm hc)
  refine ⟨r, rfl, ?_, ?_⟩
  · intro a
    have balance (i) :
        r (stamp (.wave a i false)) + r (stamp (.mark a true)) =
        r (stamp (.wave a i true)) + r (stamp (.mark a false)) := by
      have hh := ((settled_txnHead hs b neg).txn a).balanced i
      have hd := (h.txn a).balanced i
      simp only [Function.comp_apply, Pi.add_apply] at hh hd
      omega
    refine ⟨balance, ?_⟩
    intro i s hm
    by_cases ha : a = b
    · subst a
      have ht : r (stamp (.mark b false)) + r (stamp (.mark b true)) ≤ 1 := by
        cases neg <;> simp [txnHead_stamp hs, Coin.batch, Coin.neg] at hc <;> omega
      have := balance i
      cases s <;> simp only [Function.comp_apply] at hm ⊢ <;> omega
    · have := (h.txn a).present i (neg := s)
      simp [txnHead_stamp hs, Coin.batch, ha] at this
      simpa using this hm
  · intro a
    constructor
    · simpa [txnHead_stamp hs, Coin.batch] using (h.solo a).balanced
    · intro s
      simpa [txnHead_stamp hs, Coin.batch] using (h.solo a).tends s
    · intro ha s
      simpa [txnHead_stamp hs, Coin.batch] using (h.solo a).muted ha s

theorem txnHead_two_le
    (hc : d (stamp (.mark b false)) + d (stamp (.mark b true)) = 2) :
    ∃ e f, txnHead stamp b e + txnHead stamp b f ≤ d := by
  obtain ⟨e, he⟩ : ∃ e, d (stamp (.mark b e)) ≠ 0 := by
    by_contra! hn
    simp [hn] at hc
  obtain ⟨r, rfl, hr⟩ := h.txn_split hs he hc.le
  obtain ⟨s, hs'⟩ : ∃ s, r (stamp (.mark b s)) ≠ 0 := by
    by_contra! hn
    cases e <;> simp [txnHead_stamp hs, hn, Coin.batch, Coin.neg] at hc
  obtain ⟨f, hf⟩ := hr.some_txnHead_le hs hs'
  exact ⟨_, f, add_le_add le_rfl hf⟩

theorem billHead_le_of_two {a : Bool × Fin n}
    (hm : d (stamp (.marker a neg)) ≠ 0)
    (hc : d (stamp (.marker a false)) + d (stamp (.marker a true)) ≤ 2) :
    billHead stamp a neg ≤ d := by
  rcases a with ⟨_ | _, a⟩
  · exact h.txnHead_le_of_two hs hm hc
  · exact h.soloHead_le hs hm

end

/-! ## Splits of leading degrees -/

variable {i j : MI σ} (hi : Settled (i ∘ stamp)) (hj : Settled (j ∘ stamp))
  (hs : Function.Injective stamp)
include hi hj hs

/-- If two settled degrees sum to a head degree, one is zero. -/
theorem decomp {a : Bool × Fin n} (h : i + j = billHead stamp a neg) :
    i = 0 ∨ j = 0 := by
  have he := congrFun h (stamp (.marker a neg))
  simp [billHead_marker hs] at he
  have hc : (i + j) (stamp (.marker a false)) + (i + j) (stamp (.marker a true)) ≤ 2 := by
    rw [h]
    cases neg <;> simp [billHead_marker hs]
  simp only [Pi.add_apply] at hc
  by_cases hm : i (stamp (.marker a neg)) ≠ 0
  · have := hi.billHead_le_of_two hs hm (by omega)
    right
    rw [← h] at this
    exact add_left_cancel (le_antisymm this le_self_add |>.trans (add_zero i).symm)
  · have hm' : j (stamp (.marker a neg)) ≠ 0 := by omega
    have := hj.billHead_le_of_two hs hm' (by omega)
    left
    rw [← h] at this
    exact add_right_cancel (le_antisymm this le_add_self |>.trans (zero_add j).symm)

private theorem decomp_left {a : Bool × Fin n} {s : Bool}
    (h : i + j = txnHead stamp b neg + billHead stamp a s)
    (hm : i (stamp (.mark b neg)) ≠ 0) (hn : j ≠ 0) :
    i = txnHead stamp b neg ∧ j = billHead stamp a s := by
  have one (a' : Bool × Fin n) (s') :
      billHead stamp a' s' (stamp (.marker (false, b) false)) +
        billHead stamp a' s' (stamp (.marker (false, b) true)) ≤ 1 := by
    by_cases he : (false, b) = a' <;> cases s' <;> simp [billHead_marker hs, he]
  have hc : (i + j) (stamp (.mark b false)) + (i + j) (stamp (.mark b true)) ≤ 2 := by
    rw [h, Pi.add_apply, Pi.add_apply, add_add_add_comm]
    exact Nat.add_le_add (one (false, b) _) (one _ _)
  simp only [Pi.add_apply] at hc
  obtain ⟨r, rfl, hr⟩ := hi.txn_split hs hm (by omega)
  rw [add_assoc] at h
  have hr0 := (hr.decomp hj hs (add_left_cancel h)).resolve_right hn
  simpa [hr0] using add_left_cancel h

/-- If two **nonzero** settled degrees sum to a transaction head plus
a second head, it was just these heads in some order. -/
theorem decomp_two {a : Bool × Fin n} {s : Bool}
    (h : i + j = txnHead stamp b neg + billHead stamp a s)
    (hi' : i ≠ 0) (hj' : j ≠ 0) :
    (i = txnHead stamp b neg ∧ j = billHead stamp a s) ∨
    (j = txnHead stamp b neg ∧ i = billHead stamp a s) := by
  by_cases hm : i (stamp (.mark b neg)) ≠ 0
  · exact .inl (hi.decomp_left hj hs h hm hj')
  · right
    apply hj.decomp_left hi hs (by rw [add_comm, h]) _ hi'
    have := congrFun h (stamp (.mark b neg))
    simp [txnHead_stamp hs, Coin.batch, Coin.neg] at this
    omega

end Settled

/-! ## Counting across pens -/

/-- Family of pen stamps. -/
structure Ledger (σ ι : Type*) where
  size : ι → ℕ
  stamp (i) : Coin (size i) → σ
  inj (i) : Function.Injective (stamp i)
  disjoint {i j c c'} : i ≠ j → stamp i c ≠ stamp j c'

namespace Ledger

variable {ι : Type*} (L : Ledger σ ι)

/-- Degree settled for every pen. -/
def Settled (d : MI σ) : Prop := ∀ i, Pen.Settled (d ∘ L.stamp i)

/-- Two weights selecting transaction markers and covering the corresponding waves. -/
structure Select (m w : σ → ℕ) : Prop where
  capture {x} : m x ≠ 0 → ∃ i b neg, x = L.stamp i (.mark b neg)
  marks {i b neg} : m (L.stamp i (.mark b neg)) ≠ 0 →
    ∀ s, m (L.stamp i (.mark b s)) = 1
  waves {i b neg} : m (L.stamp i (.mark b neg)) ≠ 0 →
    ∀ j s, 0 < w (L.stamp i (.wave b j s))

variable {L} {d : MI σ}

theorem Settled.txn_split {i} {b : Fin (L.size i)} {neg : Bool} (hd : L.Settled d)
    (hm : d (L.stamp i (.mark b neg)) ≠ 0)
    (hc : d (L.stamp i (.mark b false)) + d (L.stamp i (.mark b true)) ≤ 2) :
    ∃ r : MI σ, txnHead (L.stamp i) b neg + r = d ∧ L.Settled r := by
  obtain ⟨r, rfl, hr⟩ := (hd i).txn_split (L.inj i) hm hc
  refine ⟨r, rfl, fun j => ?_⟩
  by_cases e : i = j
  · subst j; exact hr
  · have he : r ∘ L.stamp j = (txnHead (L.stamp i) b neg + r) ∘ L.stamp j := by
      funext c
      have hx : L.stamp j c ∉ Set.range (L.stamp i) := by
        rintro ⟨_, h⟩
        exact L.disjoint e h
      simp [txnHead_off _ _ _ hx]
    rw [he]
    exact hd j

variable {m w : σ → ℕ}

theorem Select.wave_eq_zero (sel : L.Select m w) (i b k neg) :
    m (L.stamp i (.wave b k neg)) = 0 := by
  by_contra hn
  obtain ⟨j, _, _, h⟩ := sel.capture hn
  by_cases he : i = j
  · subst j
    cases L.inj _ h
  · exact L.disjoint he h

variable [Finite σ]

theorem Select.count (sel : L.Select m w) {i b neg}
    (hm : m (L.stamp i (.mark b neg)) ≠ 0) (s) :
    MI.weight m (txnHead (L.stamp i) b s) = 1 ∧
    24 ≤ MI.weight w (txnHead (L.stamp i) b s) := by
  constructor
  · simp [weight_txnHead, sel.wave_eq_zero, sel.marks hm]
  · rw [weight_txnHead]
    calc
      24 = ∑ _ : Fin 24, (1 : ℕ) := by simp
      _ ≤ _ := le_trans (Finset.sum_le_sum fun j _ => sel.waves hm j s) le_self_add

theorem Select.find (sel : L.Select m w) (hp : 0 < MI.weight m d) :
    ∃ i b neg, m (L.stamp i (.mark b neg)) ≠ 0 ∧ d (L.stamp i (.mark b neg)) ≠ 0 := by
  by_contra! hn
  apply hp.ne'
  apply Finset.sum_eq_zero
  intro x _
  by_cases hm : m x = 0
  · rw [hm, smul_zero]
  · obtain ⟨i, b, neg, rfl⟩ := sel.capture hm
    rw [hn _ _ _ hm, zero_smul]

theorem Select.pair_le (sel : L.Select m w) {i b neg}
    (hm : m (L.stamp i (.mark b neg)) ≠ 0) :
    d (L.stamp i (.mark b false)) + d (L.stamp i (.mark b true)) ≤ MI.weight m d := by
  classical
  let x := L.stamp i (.mark b false)
  let y := L.stamp i (.mark b true)
  have hxy : x ≠ y := fun h => by cases L.inj i h
  have hs : ({x, y} : Finset σ) ⊆ MI.letters σ := fun _ _ => MI.mem_letters _
  have : ∑ z ∈ ({x, y} : Finset σ), d z • m z ≤ MI.weight m d :=
    Finset.sum_le_sum_of_subset hs
  rw [Finset.sum_pair hxy] at this
  simpa [x, y, sel.marks hm] using this

/-- Any use of a selected marker costs at least 24 waves. -/
theorem Settled.one (hd : L.Settled d) (sel : L.Select m w)
    (hp : 0 < MI.weight m d) : 24 ≤ MI.weight w d := by
  obtain ⟨i, b, neg, hm, hn⟩ := sel.find hp
  obtain ⟨e, he⟩ := (hd i).some_txnHead_le (L.inj i) hn
  obtain ⟨_, rfl⟩ := exists_add_of_le he
  rw [MI.weight_add]
  exact (sel.count hm e).2.trans le_self_add

/-- Use of exactly two selected markers (counting multiplicity) costs at least 48 waves. -/
theorem Settled.two (hd : L.Settled d) (sel : L.Select m w)
    (hp : MI.weight m d = 2) : 48 ≤ MI.weight w d := by
  obtain ⟨i, b, neg, hm, hn⟩ := sel.find (d := d) (by omega)
  obtain ⟨r, rfl, hr⟩ := hd.txn_split hn ((sel.pair_le hm).trans hp.le)
  obtain ⟨he, hf⟩ := sel.count hm neg
  rw [MI.weight_add, he] at hp
  rw [MI.weight_add]
  exact Nat.add_le_add hf (hr.one sel (by omega))

end Ledger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
