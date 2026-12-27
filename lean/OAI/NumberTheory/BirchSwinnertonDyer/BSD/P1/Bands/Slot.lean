module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.PrimeCorr
public import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open MeasureTheory Filter
open Real (exp log)

structure Slot (K : Type) [Field K] [NumberField K] where
  band : H.Band
  m : ℕ
  color : Gal(K/ℚ)
  start : 1 ≤ band.a
  width : band.b ≤ 2 * band.a
  pos : 0 < m

variable {K : Type} [Field K] [NumberField K]

def dg (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K

lemma one_le_dg : 1 ≤ dg K := Nat.one_le_cast.mpr Module.finrank_pos
lemma dg_pos : 0 < dg K := zero_lt_one.trans_le one_le_dg

namespace Slot
variable (u : Slot K)

def ell : ℝ := u.m * u.band.len
def μ : ℝ := u.m * u.band.mass

lemma mpos : 0 < (u.m:ℝ) := Nat.cast_pos.mpr u.pos
lemma ell_pos : 0 < u.ell := mul_pos u.mpos u.band.len_pos
lemma μ_pos : 0 < u.μ := mul_pos u.mpos u.band.mass_pos

open Classical in
/-- Multiplicity at a given color and frequency. -/
def part (g : Gal(K/ℚ)) (r : ℝ) : ℕ :=
  if g = u.color ∧ r ∈ u.band.range then u.m else 0

@[fun_prop] lemma measurable_part (g) : Measurable (u.part g) :=
  .ite ((MeasurableSet.const _).inter measurableSet_Ioo) measurable_const measurable_const

/-- Corresponding test for the Weil form. -/
def test (g : Gal(K/ℚ)) (x : ℝ) : ℝ :=
  u.part g (exp x) * exp (-x / 2)

lemma nonneg : 0 ≤ u.test :=
  fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

lemma loc {g x} (nz : u.test g x ≠ 0) :
    g = u.color ∧ exp x ∈ u.band.range := by
  by_contra h; exact nz (by rw [test, part, _root_.ite_eq_right h, Nat.cast_zero, zero_mul])

private lemma box :
    u.test = (u.m : ℝ) • Cheb.box u.color (-1/2) (log u.band.a) (log u.band.b) := by
  funext g x
  have mem : x ∈ Set.Ioo (log u.band.a) (log u.band.b) ↔ exp x ∈ u.band.range :=
    and_congr (Real.log_lt_iff_lt_exp u.band.pos) (Real.lt_log_iff_exp_lt u.band.pos_b)
  simp only [test, part, Pi.smul_apply, smul_eq_mul, Cheb.box]
  split_ifs with h he
  · rw [Set.indicator_of_mem (mem.mpr h.2), show -x/2=-1/2*x by ring]
  · exact (he h.1).elim
  · rw [Set.indicator_of_notMem (fun m => h ⟨by assumption, mem.mp m⟩)]; simp
  · simp

lemma bv : BVTest u.test := by
  rw [box]; exact (Cheb.box_BV ..).smul _

variable [IsGalois ℚ K]

lemma mass_plus : mass u.test (1/2) = u.ell / dg K := by
  rw [box, mass_smul, Cheb.mass_box (Real.log_lt_log u.band.pos u.band.lt).le,
    IsGalois.card_aut_eq_finrank, ell, dg, H.Band.len,
    Real.log_div u.band.pos_b.ne' u.band.pos.ne']
  norm_num; ring

lemma mass_minus : mass u.test (-1/2) = u.μ / dg K := by
  rw [box, mass_smul, Cheb.mass_box (Real.log_lt_log u.band.pos u.band.lt).le,
    IsGalois.card_aut_eq_finrank, μ, dg, H.Band.mass]
  simp only [show (-1/2:ℝ) + (-1/2) = -1 by norm_num, neg_one_mul]
  rw [intervalIntegral.integral_comp_neg, integral_exp, Real.exp_neg, Real.exp_neg,
    Real.exp_log u.band.pos, Real.exp_log u.band.pos_b]
  ring

lemma l2 : l2Sq u.test = u.m * (u.μ / dg K) := by
  rw [← u.mass_minus, l2Sq_def_real, mass_def, mul_left_comm (u.m:ℝ)]
  apply congrArg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [test, part, show (-1/2:ℝ)*x = -x/2 by ring]
  split <;> push_cast <;> ring

end Slot

section

variable {G : Type*} [Finite G] {f h : G → ℝ → ℝ}

lemma l2_add (f' : BVTest f) (h' : BVTest h) (d : ∀ g x, f g x ≠ 0 → h g x = 0) :
    l2Sq (f+h) = l2Sq f + l2Sq h := by
  let : Fintype G := Fintype.ofFinite _
  rw [l2Sq_def, l2Sq_def, l2Sq_def, ← mul_add, ← Finset.sum_add_distrib]
  apply congrArg
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← integral_add (f'.integrable_norm_sq g) (h'.integrable_norm_sq g)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rcases eq_or_ne (f g x) 0 with e|e
  · simp [e]
  · simp [d g x e]

end

abbrev Plan (K : Type) [Field K] [NumberField K] := ℝ → Slot K

namespace Plan

variable (L : Plan K) (s : Finset ℝ)

def part (g : Gal(K/ℚ)) (r : ℝ) := ∑ t ∈ s, (L t).part g r

def test := ∑ t ∈ s, (L t).test

@[fun_prop] lemma measurable_part (g) : Measurable (L.part s g) := by
  unfold part; fun_prop

lemma apply (g x) : L.test s g x = L.part s g (exp x) * exp (-x/2) := by
  simp [test, part, Slot.test, Finset.sum_mul]

lemma bv : BVTest (L.test s) := .sum (fun _ _ => Slot.bv _)

variable {L s}

lemma test_singleton (L : Plan K) (t) : L.test {t} = (L t).test := Finset.sum_singleton ..

lemma test_insert (L : Plan K) {t} (h : t ∉ s) :
    L.test (insert t s) = (L t).test + L.test s := Finset.sum_insert h

/-- Disjoint plan bands. -/
def Spaced (L : Plan K) (s : Finset ℝ) : Prop :=
  (s : Set ℝ).PairwiseDisjoint (fun t => (L t).band.range)

lemma Spaced.subset (sp : L.Spaced s) {s'} (le : s' ⊆ s) : L.Spaced s' :=
  fun _ i _ j => sp (le i) (le j)

lemma part_eq (sp : L.Spaced s) {t r} (ht : t ∈ s) (hr : r ∈ (L t).band.range)
    (g) :
    L.part s g r = (L t).part g r := by
  refine Finset.sum_eq_single_of_mem t ht (fun j hj ne => ?_)
  rw [Slot.part, _root_.ite_eq_right (fun m => Set.disjoint_left.mp (sp hj ht ne) m.2 hr)]

lemma locate {g r} (hn : L.part s g r ≠ 0) :
    ∃ t ∈ s, g = (L t).color ∧ r ∈ (L t).band.range := by
  by_contra! h
  exact hn (Finset.sum_eq_zero fun t ht => by rw [Slot.part, _root_.ite_eq_right (fun m => h t ht m.1 m.2)])

lemma unique (sp : L.Spaced s) {g r} (hn : L.part s g r ≠ 0) :
    ∃ t ∈ s, g = (L t).color ∧ r ∈ (L t).band.range ∧ L.part s g r = (L t).m := by
  obtain ⟨t, ht, e, m⟩ := locate hn
  exact ⟨t, ht, e, m, by rw [part_eq sp ht m, Slot.part, _root_.ite_eq_left ⟨e, m⟩]⟩

lemma loc {g x} (hn : L.test s g x ≠ 0) :
    ∃ t ∈ s, g = (L t).color ∧ exp x ∈ (L t).band.range :=
  locate (fun e => hn (by rw [apply, e, Nat.cast_zero, zero_mul]))

variable (L s) [IsGalois ℚ K]

lemma mass_plus : mass (L.test s) (1/2) = (∑ t ∈ s, (L t).ell) / dg K := by
  rw [test, BVTest.mass_sum (fun _ _ => Slot.bv _)]
  simp_rw [Slot.mass_plus, ← Finset.sum_div]

lemma mass_minus : mass (L.test s) (-1/2) = (∑ t ∈ s, (L t).μ) / dg K := by
  rw [test, BVTest.mass_sum (fun _ _ => Slot.bv _)]
  simp_rw [Slot.mass_minus, ← Finset.sum_div]

variable {L s}

lemma l2 (sp : L.Spaced s) :
    l2Sq (L.test s) = ∑ t ∈ s, (L t).m * ((L t).μ / dg K) := by
  induction s using Finset.induction_on with
  | empty => simp [test, l2Sq_def]
  | @insert t s hs ih =>
    rw [test_insert L hs, l2_add (Slot.bv _) (bv ..),
      ih (sp.subset (Finset.subset_insert ..)), Slot.l2, Finset.sum_insert hs]
    intro g x nz
    by_contra nz'
    obtain ⟨j, hj, _, xj⟩ := loc nz'
    exact Set.disjoint_left.mp (sp (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem hj) (fun e => hs (e ▸ hj)))
      ((L t).loc nz).2 xj

end Plan

variable [Places K] [IsGalois ℚ K]

lemma Slot.prime_down (S : Set PrimeIndex) (u w : Slot K)
    (h : w.band.a ≤ u.band.a) : pSum K S u.test w.test = 0 := by
  apply pSum_zero
  intro j _ g g' x nz
  by_contra nz'
  have gap : 2 ≤ exp (primeTime j) := by
    simpa only [Real.exp_log (show (0:ℝ) < 2 by norm_num)] using
      Real.exp_le_exp.mpr (log_two_le_primeTime j)
  have lt := (w.loc nz').2.2
  rw [Real.exp_add, mul_comm] at lt
  exact lt.not_ge (w.width.trans (mul_le_mul gap (h.trans (u.loc nz).2.1.le)
    w.band.pos.le (Real.exp_pos _).le))

lemma Plan.prime_insert (S : Set PrimeIndex) (L : Plan K) {s : Finset ℝ} {t}
    (hs : t ∉ s) (h : ∀ j ∈ s, (L j).band.a ≤ (L t).band.a) :
    pSum K S (L.test (insert t s)) (L.test (insert t s)) =
      pSum K S (L.test s) (L t).test + pSum K S (L.test s) (L.test s) := by
  rw [test_insert L hs]
  have a := (L t).bv
  have b := L.bv s
  rw [a.pSum_add_left b (a.add b), b.pSum_add_right a b,
    a.pSum_add_right a b, Slot.prime_down _ _ _ le_rfl, zero_add]
  have e : pSum K S (L t).test (L.test s) = 0 := by
    rw [test, a.pSum_sum_right (fun _ _ => Slot.bv _)]
    exact Finset.sum_eq_zero fun j m => Slot.prime_down _ _ _ (h j m)
  rw [e, zero_add]

namespace Slot
variable {u w : Slot K} (sep : u.band.b ≤ w.band.a)
include sep

omit [Places K] [IsGalois ℚ K] in
lemma l2_two : l2Sq (u.test + w.test) = l2Sq u.test + l2Sq w.test := by
  apply l2_add u.bv w.bv
  intro g x hz
  by_contra nz
  exact ((u.loc hz).2.2.trans_le sep).not_ge (w.loc nz).2.1.le

lemma prime_two (S : Set PrimeIndex) :
    pSum K S (u.test + w.test) (u.test + w.test) = pSum K S u.test w.test := by
  rw [u.bv.pSum_add_left w.bv (u.bv.add w.bv),
    u.bv.pSum_add_right u.bv w.bv, w.bv.pSum_add_right u.bv w.bv,
    prime_down _ u u le_rfl, prime_down _ w w le_rfl,
    prime_down _ _ _ (u.band.lt.le.trans sep)]
  simp

end Slot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
