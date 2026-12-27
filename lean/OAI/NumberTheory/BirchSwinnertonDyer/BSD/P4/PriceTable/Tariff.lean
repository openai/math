module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SharpPays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PriceTable.PriceTable


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

namespace PriceTable

open Common P2 Real

def Still (X : Coeff) (q p : Nat.Primes) : Prop :=
  ∀ g ∈ localInertia ℚ_[q], (X.atPrime q p).act g = 1

open Classical in
/-- Exact price, per sensor p, at each finite place q. -/
def fare (X : Coeff) (p : Nat.Primes) (E : Seam) (q : Nat.Primes) : ℝ :=
  if p = q then diskCharge p (winding E p) (X.localRep p).fee (bulk E)
  else if SingleWinding E q ∧ Still X q p then 0
  else bulk E * (winding E q + X.stopFee q p) * log q

def tariff (X : Coeff) (p : Nat.Primes) : Rate := standard (fare X p)

variable {E : Seam} {X : Coeff} {p q : Nat.Primes} {b c : ℝ} {m : ℕ}

lemma log_nn (q : Nat.Primes) : 0 ≤ log q := log_nonneg (by exact_mod_cast q.property.one_le)

lemma nonneg (X : Coeff) (p : Nat.Primes) (E : Seam) (q) : 0 ≤ fare X p E q := by
  have b := bulk_nonneg E
  unfold fare
  split
  · exact diskCharge_nonneg _ _ (X.localRep p).fee_nonneg b
  · have := X.stopFee_nonneg q p
    have := log_nn q
    split <;> positivity

lemma fare_free (h : X.GoodAt q) (sw : SingleWinding E q) (p) :
    fare X p E q = 0 := by
  unfold fare
  split
  · subst q
    have m := winding_le (winding_one_iff.mpr sw)
    simp [diskCharge, m, h.isCris.fee_eq_zero]
  · rename_i ne
    exact _root_.ite_eq_left ⟨sw, fun _ hg => h.unram ne hg⟩

lemma fare_disk (hm : Winding E p m) (hc : (X.localRep p).fee ≤ c)
    (hb : bulk E ≤ b) : fare X p E p ≤ diskCharge p m c b := by
  rw [fare, _root_.ite_eq_left rfl]
  have nn := (X.localRep p).fee_nonneg
  have := log_nn p
  have := (bulk_nonneg E).trans hb
  unfold diskCharge
  have mw := winding_le hm
  split <;> split
  · gcongr
  · gcongr; exact Nat.cast_nonneg _
  · omega
  · gcongr

lemma fare_away (ne : p ≠ q) (hm : Winding E q m) (hc : 0 ≤ c) (hs : X.Stops q p c)
    (hb : bulk E ≤ b) : fare X p E q ≤ b * (m + c) * log q := by
  have := log_nn q
  have := (bulk_nonneg E).trans hb
  have := X.stopFee_nonneg q p
  rw [fare, _root_.ite_eq_right ne]
  split
  · positivity
  · gcongr
    · exact winding_le hm
    · exact hs.stopFee_le hc

lemma fare_le (h : X.BudgetAt q c) (hE : E.Compact) (p) :
    fare X p E q ≤ bulk E * (winding E q + c) * log q := by
  have hm := hasWinding hE q
  by_cases e : p = q
  · subst p
    exact (fare_disk hm h.disk le_rfl).trans (diskCharge_le_basic _ _ _ (bulk_nonneg E))
  · exact fare_away e hm h.nonneg (h.stops e) le_rfl

lemma fare_le_span (h : X.BudgetAt q c) (hE : E.Compact) (p) :
    fare X p E q ≤ bulk E * (span E + (1+c) * log q) :=
  (fare_le h hE p).trans (priced_le_span _ (span_nonneg E) (bulk_nonneg E)
    (finite_rounds hE q) le_rfl)

variable {F : Set Primary}

/-- Uniform control budget for an entire finite alphabet, all sensors. -/
lemma uniform_tariff (hF : F.Finite) :
    ∃ k, ∀ {L} {w : WW L}, w.OverAlphabet F → ∀ p, Limited (tariff w.coeff p) k := by
  obtain ⟨C,r⟩ := WW.reserves hF
  obtain ⟨k,hk,bad⟩ := exists_reserve r.eventual (fun q => 1 + C q)
  exact ⟨_, fun hw p => capped (nonneg _ _)
    (fun hE q => fare_le_span (r.covers hw q) hE p)
    (fun _ _ g sw => fare_free (hw.goodAt g) sw p)
    (fun q => le_add_of_nonneg_right (r.nonneg q))
    (fun q g => by rw [r.ordinary g]; norm_num) hk bad⟩

variable {L : Type}

/-- Least expense meeting each sensor's price, if using the same
choice of paying endpoint at each sensor. -/
def blanket (w : WW L) : Rate := common (tariff w.coeff)

lemma bounded_tariff (w : WW L) : ∃ k, ∀ p, Limited (tariff w.coeff p) k := by
  obtain ⟨_,f,g⟩ := w.over_finite
  obtain ⟨k,h⟩ := uniform_tariff f
  exact ⟨k,h g⟩

lemma uniform_blanket (hF : F.Finite) :
    ∃ k, ∀ {L} {w : WW L}, w.OverAlphabet F → Limited (blanket w) k := by
  obtain ⟨k,h⟩ := uniform_tariff hF
  exact ⟨k, fun hw => limited_common (h hw)⟩

lemma tariff_le_blanket (hE : E.Compact) (w : WW L) (p) (v) :
    tariff w.coeff p E v ≤ blanket w E v := by
  obtain ⟨_,h⟩ := bounded_tariff w
  exact le_common h p hE v

variable {w : WW L}

lemma blanket_le_finite {c} (h : ∀ p, fare w.coeff p E q ≤ c) :
    blanket w E (.finite (ratPlace q)) ≤ c :=
  ciSup_le h

open Classical in
lemma blanket_arch (w : WW L) (E) (v) :
    blanket w E (.infinite v) = if GaussConstant E then 0 else bulk E * span E :=
  ciSup_const

lemma blanket_free (h : w.coeff.GoodAt q) (sw : SingleWinding E q) :
    blanket w E (.finite (ratPlace q)) = 0 := by
  change ⨆ p, fare w.coeff p E q = 0
  simp only [fare_free h sw, ciSup_const]

lemma blanket_le (h : w.coeff.BudgetAt q c) (hE : E.Compact) :
    blanket w E (.finite (ratPlace q)) ≤ bulk E * (winding E q + c) * log q :=
  blanket_le_finite (fare_le h hE)

lemma blanket_le_span (h : w.coeff.BudgetAt q c) (hE : E.Compact) :
    blanket w E (.finite (ratPlace q)) ≤ bulk E * (span E + (1+c)*log q) :=
  blanket_le_finite (fare_le_span h hE)

lemma stops_fee (w : WW L) (ne : p ≠ q) :
    w.coeff.Stops q p (w.coeff.stopFee q p) := by
  obtain ⟨_,f,g⟩ := w.over_finite
  obtain ⟨_,r⟩ := WW.reserves f
  exact ((r.covers g q).stops ne).stopFee

end PriceTable

/-! ## Covering the prices -/

namespace PriceTable
open Common P2 Real

variable {L : Type} {E : Seam} {p q : Nat.Primes}
variable (w : WW L) {P Q : Pole}

private lemma arch_iff (p : Nat.Primes) (hE : E.Compact) (hp : 0 ≤ P) :
    ArchPays E P ↔ tariff w.coeff p E (.infinite ratInf) • Pole.H ≤ P := by
  simp only [tariff, standard]
  split
  · exact iff_of_true (.inl ‹_›) (by rwa [zero_smul])
  rename_i ng
  constructor
  · rintro (g | ⟨_,_,hs,hb,sp,u,h⟩)
    · exact (ng g).elim
    exact le_trans (smul_le_smul_of_nonneg_right
      (mul_le_mul (bulk_le hb u) (span_le hs sp) (span_nonneg _) hb) Pole.H_nonneg) h
  · exact fun h => .inr ⟨_,_,span_nonneg _,bulk_nonneg _,hasSpan hE,le_bulk _,h⟩

private lemma disk_iff (hE : E.Compact) :
    DiskPays p w.coeff E P ↔
      tariff w.coeff p E (.finite (ratPlace p)) • Pole.atBase (.finite (ratPlace p)) ≤ P := by
  change _ ↔ fare w.coeff p E p • _ ≤ _
  constructor
  · rintro ⟨_,_,b,m,u,h⟩
    exact le_trans (smul_le_smul_of_nonneg_right
      (fare_disk m le_rfl (bulk_le b u)) (Pole.atBase_nonneg _)) h
  · rw [fare, _root_.ite_eq_left rfl]
    exact fun h => ⟨_,_,bulk_nonneg _,hasWinding hE _,le_bulk _,h⟩

private lemma away_iff (hE : E.Compact) (ne : p ≠ q) (hp : 0 ≤ P) :
    AwayPays p q w.coeff E P ↔
      tariff w.coeff p E (.finite (ratPlace q)) • Pole.atBase (.finite (ratPlace q)) ≤ P := by
  change _ ↔ fare w.coeff p E q • _ ≤ _
  constructor
  · rintro (h | ⟨_,_,_,b,m,u,c,S,h⟩)
    · change _ ∧ Still w.coeff q p at h
      rwa [fare, _root_.ite_eq_right ne, _root_.ite_eq_left h, zero_smul]
    exact le_trans (smul_le_smul_of_nonneg_right
      (fare_away ne m c S (bulk_le b u)) (Pole.atBase_nonneg _)) h
  · rw [fare, _root_.ite_eq_right ne]
    split
    · exact fun _ => .inl ‹_›
    exact fun h => .inr ⟨_,_,_,bulk_nonneg _,hasWinding hE _,le_bulk _,
      w.coeff.stopFee_nonneg q p,stops_fee w ne,h⟩

theorem sharp_iff (hE : E.Compact) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (ipp : P.IsPin) (ipq : Q.IsPin) :
    SharpPays p w.coeff E P Q ↔ ∀ v,
      tariff w.coeff p E v • Pole.atBase v ≤ P ∨
      tariff w.coeff p E.transpose v • Pole.atBase v ≤ Q := by
  have ct := compact_transpose hE
  constructor
  · rintro h (q | a)
    · change Nat.Primes at q
      by_cases e : p = q
      · subst q; exact h.disk.imp (disk_iff w hE).mp (disk_iff w ct).mp
      exact (h.away q e).imp (away_iff w hE e hp).mp (away_iff w ct e hq).mp
    · rw [Subsingleton.elim a ratInf]
      exact h.arch.imp (arch_iff w p hE hp).mp (arch_iff w p ct hq).mp
  · intro h
    exact ⟨hp,hq,ipp,ipq,
      (h _).imp (arch_iff w p hE hp).mpr (arch_iff w p ct hq).mpr,
      (h _).imp (disk_iff w hE).mpr (disk_iff w ct).mpr,
      fun q ne => (h _).imp (away_iff w hE ne hp).mpr (away_iff w ct ne hq).mpr⟩

def first (r : Rate) (mask) (E) := pin (restrict r mask) E
def second (r : Rate) (mask : Place ℚ → Bool) (E : Seam) :=
  first r (fun v => !mask v) E.transpose

lemma pay {r : Rate} {k : ℝ} (lr : Limited r k)
    (le : ∀ {E : Seam}, E.Compact → ∀ v, tariff w.coeff p E v ≤ r E v)
    (hE : E.Compact) (mask) :
    SharpPays p w.coeff E (first r mask E) (second r mask E) := by
  have ct := compact_transpose hE
  refine (sharp_iff w hE ((lr.restrict _).pin_nonneg hE) ((lr.restrict _).pin_nonneg ct)
    (isPin _ _) (isPin _ _)).mpr fun v => ?_
  cases h : mask v
  · exact .inr ((lr.restrict _).le_pin ct (by simpa [restrict,h] using le ct v))
  exact .inl ((lr.restrict _).le_pin hE (by simpa [restrict,h] using le hE v))

lemma pay_tariff (p) (hE : E.Compact) (mask) :
    SharpPays p w.coeff E (first (tariff w.coeff p) mask E) (second (tariff w.coeff p) mask E) :=
  let ⟨_,lr⟩ := bounded_tariff w
  pay w (lr _) (fun _ _ => le_rfl) hE mask

lemma pay_blanket (p) (hE : E.Compact) (mask) :
    SharpPays p w.coeff E (first (blanket w) mask E) (second (blanket w) mask E) :=
  let ⟨_,lr⟩ := bounded_tariff w
  pay w (limited_common lr) (fun h => tariff_le_blanket h _ _) hE mask

variable {I : Type} {u : I → ℝ} {e : I → Seam}

lemma controlled_pair {r : I → Rate} {k} (lr : ∀ i, Limited (r i) k)
    (hc : Controlled u e) (hs : Seam.Short u e) (mask : I → Place ℚ → Bool) :
    Controlled u (fun i => first (r i) (mask i) (e i)) ∧
    Controlled u (fun i => second (r i) (mask i) (e i)) :=
  ⟨controlled_pin (fun i => (lr i).restrict _) hc hs,
   controlled_pin (fun i => (lr i).restrict _) hc.seam_transpose hs.transpose⟩

theorem controlled_blanket (hc : Controlled u e) (hs : Seam.Short u e)
    (mask : I → Place ℚ → Bool) :
    Controlled u (fun i => first (blanket w) (mask i) (e i)) ∧
    Controlled u (fun i => second (blanket w) (mask i) (e i)) :=
  let ⟨_,lr⟩ := bounded_tariff w
  controlled_pair (fun _ => limited_common lr) hc hs mask

end PriceTable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
