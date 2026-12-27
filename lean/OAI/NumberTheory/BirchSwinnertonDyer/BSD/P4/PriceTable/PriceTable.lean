module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Winding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
namespace PriceTable

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real

/-! ## Dimensions -/

variable (E : Seam)

/-- Nonnegative upper bound on thickness in first-axis units. -/
def bulk : ℝ := sInf {b | 0 ≤ b ∧ ∀ t, E t ≤ b}

/-- Time span of positive support. -/
def span : ℝ := sInf {s | 0 ≤ s ∧ HasSpan E s}

/-- Winding over a rational prime. -/
def winding (q : Nat.Primes) : ℕ := sInf {m | Winding E q m}

lemma bulk_nonneg : 0 ≤ bulk E := Real.sInf_nonneg fun _ h => h.1

lemma span_nonneg : 0 ≤ span E := Real.sInf_nonneg fun _ h => h.1

variable {E} {s b : ℝ} {m : ℕ} {q : Nat.Primes}

lemma bulk_le (hb : 0 ≤ b) (h : ∀ t, E t ≤ b) : bulk E ≤ b :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hb, h⟩

lemma span_le (hs : 0 ≤ s) (h : HasSpan E s) : span E ≤ s :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hs, h⟩

lemma winding_le (h : Winding E q m) : winding E q ≤ m := Nat.sInf_le h

private lemma thick_le (E : Seam) (t) : E t ≤ E.decayNorm (1/2) 0 := by
  refine (le_abs_self _).trans ?_
  obtain ⟨_,ha,h⟩ := E.smooth
  refine le_trans ?_ (Profile.Bound.iff'.mp (h.mono ha.le).bound t)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (by linarith [neg_le_abs t.t]))

lemma le_bulk (E : Seam) (t) : E t ≤ bulk E :=
  le_csInf ⟨_, E.decayNorm_nonneg .., thick_le E⟩ fun _ h => h.2 t

private lemma wide {r : ℝ} (h : ∀ t, E t ≠ 0 → |t.t| ≤ r) : HasSpan E (2 * |r|) := by
  rw [show 2 * |r| = |r|-(-|r|) by ring]
  exact .of_Icc fun t ht => abs_le.mp ((h t ht.ne').trans (le_abs_self _))

lemma hasSpan (hc : E.Compact) : HasSpan E (span E) := by
  obtain ⟨_, h⟩ := hc
  exact .of_le fun t u ht hu =>
    le_csInf ⟨_, by positivity, wide h⟩ fun _ hs => (hs.2 t u ht hu).le

lemma compact_transpose (hc : E.Compact) : E.transpose.Compact :=
  (Seam.Short.const (fun _ : Unit => 0) hc).transpose.compact ()

lemma hasWinding (hc : E.Compact) (q) : Winding E q (winding E q) :=
  Nat.sInf_mem (s := {m | Winding E q m}) ⟨_, (hasSpan hc).winding _⟩

lemma span_transpose (hc : E.Compact) : span E.transpose = span E :=
  le_antisymm (span_le (span_nonneg _) (hasSpan hc).transpose)
    (span_le (span_nonneg _) (by
      simpa only [Seam.transpose_transpose] using (hasSpan (compact_transpose hc)).transpose))

lemma winding_transpose (hc : E.Compact) (q) : winding E.transpose q = winding E q :=
  le_antisymm (winding_le (hasWinding hc _).transpose)
    (winding_le (by
      simpa only [Seam.transpose_transpose] using (hasWinding (compact_transpose hc) q).transpose))

lemma finite_rounds (hc : E.Compact) (q) :
    winding E q ≤ ⌈span E / log q⌉₊ :=
  winding_le ((hasSpan hc).winding q)

lemma winding_le_one (hc : E.Compact) (hs : span E ≤ log q) : winding E q ≤ 1 :=
  winding_le (winding_one_iff.mpr ((hasSpan hc).singleWinding hs))

lemma single (hc : E.Compact) (hm : winding E q ≤ 1) : SingleWinding E q :=
  winding_one_iff.mp ((hasWinding hc q).mono hm)

variable {I : Type} {u : I → ℝ} {e : I → Seam}

lemma lin_span (hs : Seam.Short u e) : Lin u (fun i => span (e i)) := by
  obtain ⟨_, hl, h⟩ := hs
  refine (hl.abs.const_mul 2).of_le' fun i => ?_
  rw [abs_of_nonneg (span_nonneg _)]
  exact span_le (by positivity) (wide (h i))

lemma expLin_bulk (hc : Controlled u e) : ExpLin u (fun i => bulk (e i)) := by
  refine ((hc.seam_decay_of_le le_rfl).norm 0).of_le' fun i => ?_
  rw [abs_of_nonneg (bulk_nonneg _)]
  exact bulk_le ((e i).decayNorm_nonneg ..) (thick_le _)

/-! ## Bounds on rates

A rate policy gives the duration, in first-axis units,
for an oriented edge at a rational place. Evaluate on the
transpose when charging the other endpoint.
-/

abbrev Rate := Seam → Place ℚ → ℝ

/-- Uniform control with linear allowance for time span plus
exceptional-prime budget k. -/
structure Limited (r : Rate) (k : ℝ) : Prop where
  nonneg {E : Seam} (hc : E.Compact) (v) : 0 ≤ r E v
  cap {E : Seam} (hc : E.Compact) (v) : r E v ≤ bulk E * (3 * span E + k)
  finite {E : Seam} (hc : E.Compact) (v) (h : span E + k < log v.sizeR) : r E v = 0

variable {k : ℝ} {r : Rate}

/-- Pointwise sup over a uniformly bounded family. -/
def common {ι : Type*} (rs : ι → Rate) : Rate := fun E v => ⨆ i, rs i E v

section

variable {ι : Type*} [Nonempty ι] {rs : ι → Rate} (hl : ∀ i, Limited (rs i) k)
include hl

omit [Nonempty ι] in
lemma le_common (i : ι) (hc : E.Compact) (v) : rs i E v ≤ common rs E v :=
  le_ciSup ⟨_, Set.forall_mem_range.mpr fun j => (hl j).cap hc v⟩ i

lemma limited_common : Limited (common rs) k where
  nonneg hc v := ((hl (Classical.arbitrary _)).nonneg hc v).trans (le_common hl _ hc v)
  cap hc v := ciSup_le fun i => (hl i).cap hc v
  finite hc v hv := by simp only [common, fun i => (hl i).finite hc v hv, ciSup_const]

end

/-! ## Collecting a bill -/

def restrict (r : Rate) (mask : Place ℚ → Bool) : Rate :=
  fun E v => if mask v then r E v else 0

lemma Limited.restrict (h : Limited r k) (mask) : Limited (restrict r mask) k where
  nonneg hc v := by unfold PriceTable.restrict; split; exact h.nonneg hc v; exact le_rfl
  cap hc v := by
    refine le_trans ?_ (h.cap hc v)
    unfold PriceTable.restrict
    split
    · exact le_rfl
    exact h.nonneg hc v
  finite hc v hv := by simp [PriceTable.restrict, h.finite hc v hv]

open Classical in
/-- Actual bill as a finitely supported duration vector on rational places. -/
def bill (r : Rate) (E : Seam) : Place ℚ →₀ ℝ :=
  if h : (Function.support (r E)).Finite then Finsupp.ofSupportFinite (r E) h else 0

/-- Pin of these durations at one charging endpoint. -/
def pin (r : Rate) (E : Seam) := Pole.uniform (bill r E)

lemma isPin (r : Rate) (E : Seam) : (pin r E).IsPin := Pole.isPin_uniform _

namespace Limited

variable (h : Limited r k) (hc : E.Compact)
include h hc

lemma small {v} (hne : r E v ≠ 0) : v.sizeR ≤ exp (span E + k) :=
  (log_le_iff_le_exp (by exact_mod_cast v.size_pos)).mp
    (not_lt.mp fun hv => hne (h.finite hc v hv))

lemma bill_apply (v) : bill r E v = r E v := by
  have : (Function.support (r E)).Finite :=
    (Place.finite_size_le _).subset fun _ => h.small hc
  rw [bill, _root_.dite_eq_left this]
  rfl

lemma pin_nonneg : 0 ≤ pin r E := by
  rw [pin, ← Pole.uniform_zero, Pole.uniform_le]
  intro v
  rw [h.bill_apply hc]
  exact h.nonneg hc v

lemma le_pin {v} {a : ℝ} (hv : a ≤ r E v) : a • Pole.atBase v ≤ pin r E := by
  rw [pin, ← Pole.uniform_single, Pole.uniform_le]
  intro w
  rw [h.bill_apply hc]
  by_cases he : v = w
  · subst w; rwa [Finsupp.single_eq_same]
  rw [Finsupp.single_eq_of_ne (Ne.symm he)]
  exact h.nonneg hc w

end Limited

/-- Uniform bound on a possibly varying rate gives controlled bills
on controlled families with the short-support condition. -/
lemma poleCtrl_bill {rs : I → Rate} (h : ∀ i, Limited (rs i) k)
    (hc : Controlled u e) (hs : Seam.Short u e) :
    Wide.PoleCtrl u (fun i => bill (rs i) (e i)) := by
  have h1 := ((lin_span hs).add (Lin.const _ k)).exp
  have h2 := (expLin_bulk hc).mul ((((lin_span hs).const_mul 3).add (Lin.const _ k)).expLin)
  refine Wide.PoleCtrl.of_bound (h1.max h2) ?_ ?_
  · intro i v
    rw [(h i).bill_apply (hs.compact i), abs_of_nonneg ((h i).nonneg (hs.compact i) v)]
    exact le_max_of_le_right ((h i).cap (hs.compact i) v)
  · intro i v
    rw [(h i).bill_apply (hs.compact i)]
    exact fun hv => le_max_of_le_left ((h i).small (hs.compact i) hv)

lemma controlled_pin {rs : I → Rate} (h : ∀ i, Limited (rs i) k)
    (hc : Controlled u e) (hs : Seam.Short u e) :
    Controlled u (fun i => pin (rs i) (e i)) :=
  (poleCtrl_bill h hc hs).uniform

/-! ## A sufficient estimate for uniform control

Budget k covers fixed exceptional finite places. Elsewhere, price by
span plus ≤ 2 log(prime), waived for single winding.
-/

open Classical in
def standard (finite : Seam → Nat.Primes → ℝ) : Rate :=
  fun E v => match v with
    | .infinite _ => if GaussConstant E then 0 else bulk E * span E
    | .finite q => finite E q

lemma capped {f : Seam → Nat.Primes → ℝ}
    {good : Nat.Primes → Prop} {C : Nat.Primes → ℝ}
    (nn : ∀ E q, 0 ≤ f E q)
    (price : ∀ {E : Seam}, E.Compact → ∀ q,
      f E q ≤ bulk E * (span E + C q * log q))
    (waive : ∀ {E : Seam}, E.Compact → ∀ q,
      good q → SingleWinding E q → f E q = 0)
    (lo : ∀ q, 1 ≤ C q) (hi : ∀ q, good q → C q ≤ 2)
    (hk : 0 ≤ k) (bad : ∀ q, ¬good q → C q * log q ≤ k) :
    Limited (standard f) k where
  nonneg {E} _ v := by
    cases v with
    | infinite =>
      simp only [standard]
      split
      · exact le_rfl
      exact mul_nonneg (bulk_nonneg _) (span_nonneg _)
    | finite => exact nn ..
  cap {E} hc v := by
    have h := span_nonneg E
    have b := bulk_nonneg E
    have nn' : 0 ≤ bulk E * (3 * span E + k) := by positivity
    cases v with
    | infinite =>
      simp only [standard]
      split
      · exact nn'
      exact mul_le_mul_of_nonneg_left (by linarith) b
    | finite q =>
      change f E q ≤ _
      change Nat.Primes at q
      by_cases g : good q
      · rcases le_total (span E) (log q) with le | le
        · rw [waive hc _ g ((hasSpan hc).singleWinding le)]
          exact nn'
        refine (price hc q).trans (mul_le_mul_of_nonneg_left ?_ b)
        have : 0 ≤ log q := log_nonneg (by exact_mod_cast q.property.one_le)
        linarith [mul_le_mul_of_nonneg_right (hi q g) this]
      · exact (price hc q).trans (mul_le_mul_of_nonneg_left (by linarith [bad q g]) b)
  finite {E} hc v hv := by
    have h := span_nonneg E
    cases v with
    | infinite =>
      simp [Place.sizeR] at hv
      linarith
    | finite q =>
      change Nat.Primes at q
      change span E + k < log q at hv
      refine waive hc _ ?_ ((hasSpan hc).singleWinding (by linarith))
      by_contra g
      have : log q ≤ C q * log q := le_mul_of_one_le_left (by linarith) (lo q)
      linarith [bad q g]

lemma exists_reserve {good : Nat.Primes → Prop} (h : ∀ᶠ q in Filter.cofinite, good q)
    (C : Nat.Primes → ℝ) :
    ∃ k, 0 ≤ k ∧ ∀ q, ¬good q → C q * log q ≤ k := by
  change {q | ¬good q}.Finite at h
  obtain ⟨k,hk⟩ := (h.image (fun q => C q * log q)).bddAbove
  exact ⟨max 0 k, le_max_left .., fun q hq => le_max_of_le_right (hk ⟨q,hq,rfl⟩)⟩

/-! ## Application with coarse rates

Needed for the coarse fees in the proof first lifting letters
individually. Here it suffices to pay at the first endpoint.
Like Spoke.cost, without needing an actual spoke.
-/

open Classical in
private def baseFare (A : Primary) (E : Seam) (q : Nat.Primes) : ℝ :=
  if A.obj.GoodAt q ∧ SingleWinding E q then 0 else
    bulk E * (span E + A.edgeC q * log q)

private lemma coarse_limit (A : Primary) :
    ∃ k, Limited (standard (baseFare A)) k := by
  have lo (q) : 1 ≤ A.edgeC q := le_trans (by norm_num) (A.two_le_edgeC q)
  have nn (E : Seam) (q : Nat.Primes) : 0 ≤ bulk E * (span E + A.edgeC q * log q) :=
    mul_nonneg (bulk_nonneg E) (add_nonneg (span_nonneg E)
      (mul_nonneg (zero_le_one.trans (lo q)) (log_nonneg (by exact_mod_cast q.property.one_le))))
  obtain ⟨k,hk,bad⟩ := exists_reserve A.eventually_goodAt A.edgeC
  refine ⟨k,capped ?_ ?_ ?_ lo (fun _ h => (Primary.edgeC_good h).le) hk bad⟩
  · intro E q
    unfold baseFare
    split
    · exact le_rfl
    · exact nn E q
  · intro E _ q
    unfold baseFare
    split
    · exact nn E q
    · exact le_rfl
  · intro _ _ _ g w
    rw [baseFare, _root_.ite_eq_left ⟨g,w⟩]

theorem pays_control (A : Primary)
    (hc : Controlled u e) (hs : Seam.Short u e) :
    ∃ P : I → Pole, Controlled u P ∧ ∀ i, Pays A (e i) true (P i) := by
  obtain ⟨_,h⟩ := coarse_limit A
  refine ⟨_,controlled_pin (fun _ => h) hc hs, ?_⟩
  intro i
  have ce := hs.compact i
  refine ⟨_,bulk (e i),h.pin_nonneg ce, isPin _ _, span_nonneg _, bulk_nonneg _, hasSpan ce,
    le_bulk _, ?_, ?_⟩
  · refine or_iff_not_imp_left.mpr (fun hn => h.le_pin ce ?_)
    simp [standard, hn]
  · intro q
    refine or_iff_not_imp_left.mpr (fun hn => h.le_pin ce ?_)
    change _ ≤ baseFare A (e i) q
    rw [baseFare, _root_.ite_eq_right hn]

end PriceTable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
