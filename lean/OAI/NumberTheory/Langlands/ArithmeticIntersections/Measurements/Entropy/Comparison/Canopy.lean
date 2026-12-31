module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Aperture

/-!
# Canopy clauses and apertures for physical readings

As in realization:F, with centers relative to the short seam end.
Here c is the guard parameter, d the lower guard threshold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

open Set

structure Canopy where
  r : Job
  c : ℝ
  g : Show
  s : ℕ
  u : Rise

namespace Canopy

variable (k : Canopy)

structure Valid : Prop where
  job : k.r.Valid
  pos : 0 < k.c
  lower : 1 - k.r.a/k.r.b ≤ k.c
  upper : k.c ≤ 1/2
  steep : k.g.e ≤ k.c ^ 2

def d := (1-k.c) * k.r.a

/-- Substitute y=mx+b in tilt, return slope and intercept. -/
def clause (m b : ℝ) : Plane × ℝ :=
  (⟨k.r.M + k.g.e*k.r.T*m, -k.g.d k.s⟩, k.g.e*k.r.T*b)

def cap := k.clause k.c⁻¹ (-(k.d/k.c))

def receiver : Receiver Unit (Fin 3) where
  w := k.r.sites k.g k.s
  point := k.cap.1
  root := ()
  h _ := k.cap.2
  side _ i :=
    if i = 0 then k.clause 1 0 else
    if i = 1 then k.clause k.u.val (-(k.u.val*k.r.a)) else
    k.clause (-k.u.val) (k.u.val*k.r.b)

def wing (x : ℝ) := (x-k.d)/k.c

def tariff : Tariff (Fin 3) := ⟨k.c ^ 2, true, 2⟩

def width := k.r.width k.g / scale k.s
def A := k.width / k.r.a / k.c

lemma head (q : Plane) : k.receiver.head () q =
    k.r.tilt k.g k.s q (k.wing q.re) := by
  change (q * starRingEnd ℂ k.cap.1).re + k.cap.2 = _
  simp [cap, clause, Job.tilt, wing]
  ring

lemma first (q : Plane) : k.receiver.clause () 0 q = k.r.tilt k.g k.s q q.re := by
  unfold Receiver.clause
  change (q * starRingEnd ℂ _).re + _ = _
  simp [receiver, clause, Job.tilt]
  ring

lemma second (q : Plane) :
    k.receiver.clause () 1 q = k.r.tilt k.g k.s q (k.u.val*(q.re-k.r.a)) := by
  unfold Receiver.clause
  change (q * starRingEnd ℂ _).re + _ = _
  simp [receiver, clause, Job.tilt]
  ring

lemma third (q : Plane) : k.receiver.clause () 2 q = k.r.tilt k.g k.s q (k.u.val*(k.r.b-q.re)) := by
  unfold Receiver.clause
  change (q * starRingEnd ℂ _).re + _ = _
  simp [receiver, clause, Job.tilt]
  ring

lemma clause_inf (q : Plane) : (⨅ j, k.receiver.clause () j q) =
    min (k.receiver.clause () 0 q)
      (min (k.receiver.clause () 1 q) (k.receiver.clause () 2 q)) := by
  apply le_antisymm
  · exact le_min (ciInf_le (finite_range _).bddBelow _) <| le_min
      (ciInf_le (finite_range _).bddBelow _) (ciInf_le (finite_range _).bddBelow _)
  · apply le_ciInf
    intro i
    fin_cases i <;> simp

namespace Valid
variable {k}

lemma roof (h : k.Valid) : k.receiver.g = k.r.roofLine k.g k.s :=
  h.job.roof_sites ..

lemma d_ge (h : k.Valid) : k.r.a/2 ≤ k.d := by
  unfold d; nlinarith [h.job.a_pos, h.upper]

lemma d_pos (h : k.Valid) : 0 < k.d :=
  (half_pos h.job.a_pos).trans_le h.d_ge

lemma d_lt (h : k.Valid) : k.d < k.r.b := calc
  _ ≤ k.r.a := mul_le_of_le_one_left h.job.a_pos.le (sub_le_self _ h.pos.le)
  _ < _ := h.job.lt

lemma d_close (h : k.Valid) : 1 - k.d * k.r.b⁻¹ ≤ 2*k.c := by
  have hm : k.r.a * k.r.b⁻¹ ≤ 1 :=
    (div_le_one h.job.b_pos).mpr h.job.lt.le
  unfold d
  linarith [(show 1-k.r.a*k.r.b⁻¹ ≤ k.c from h.lower), mul_le_of_le_one_right h.pos.le hm]

lemma width_pos (h : k.Valid) : 0 < k.width :=
  div_pos (h.job.width_pos _) (scale_pos _)

lemma A_pos (h : k.Valid) : 0 < k.A :=
  div_pos (div_pos h.width_pos h.job.a_pos) h.pos

lemma wing_ge (h : k.Valid) {x} (hx : k.r.a ≤ x) : x ≤ k.wing x := by
  unfold wing d
  apply (le_div_iff₀ h.pos).mpr
  nlinarith [h.upper]


lemma canopy (h : k.Valid) (q : Plane) :
    max (k.r.roofLine k.g k.s q) (k.receiver.f () q) =
      max (k.r.roofLine k.g k.s q) (k.r.tilt k.g k.s q (tent k.u k.r.a k.r.b q.re)) := by
  have hf : Monotone (k.r.tilt k.g k.s q) := (h.job.tilt_inc ..).monotone
  rw [Receiver.f, head, clause_inf, first, second, third]
  unfold tent
  rw [hf.map_max, ← max_assoc, max_eq_left
      ((h.job.tilt_low ..).trans (le_max_left _ _)),
    hf.map_min, hf.map_min]
  rcases le_total k.r.a q.re with hi|hi
  · rw [min_eq_right ((min_le_left _ _).trans (hf (h.wing_ge hi)))]
  · have ht : k.r.tilt k.g k.s q (k.u.val*(q.re-k.r.a)) ≤ k.r.roofLine k.g k.s q :=
      (hf (mul_nonpos_of_nonneg_of_nonpos k.u.pos.le (sub_nonpos.mpr hi))).trans
        (h.job.tilt_low ..)
    rw [max_eq_left, max_eq_left]
    · exact min_le_of_right_le (min_le_of_left_le ht)
    · exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le ht))

lemma contact (h : k.Valid) {q : Plane} (hq : q ∈ k.receiver.contactSet ()) :
    q.re ∈ Icc k.r.a k.r.b ∧ k.r.Span k.g k.s q q.re := by
  change k.receiver.g q ≤ k.receiver.f () q at hq
  rw [h.roof, Receiver.f, clause_inf, first, second, third, le_min_iff,
    le_min_iff, le_min_iff] at hq
  have strip {v} (hx : k.r.roofLine k.g k.s q ≤ k.r.tilt k.g k.s q (k.u.val*v)) :
      0 ≤ v := nonneg_of_mul_nonneg_right (h.job.span hx).1 k.u.pos
  exact ⟨⟨sub_nonneg.mp (strip hq.2.2.1), sub_nonneg.mp (strip hq.2.2.2)⟩,
    h.job.span hq.2.1⟩

lemma mass_contact (h : k.Valid) :
    Λ Plane (k.receiver.contactSet ()) ≤ ENNReal.ofReal (k.width * (k.r.a⁻¹ - k.r.b⁻¹)) := by
  rw [width, ← Job.aperture_width]
  exact aperture_box (add_nonneg (h.job.minus_pos ..).le (h.job.plus_pos ..).le)
    h.job.a_pos h.job.lt.le (fun _ hq => ⟨(h.contact hq).1, (h.contact hq).2.2⟩)

lemma exposure (h : k.Valid) :
    k.receiver.exposure () ≤ k.width * (k.r.a⁻¹ - k.r.b⁻¹) :=
  ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg h.width_pos.le (sub_nonneg.mpr (inv_anti₀ h.job.a_pos h.job.lt.le)))
    h.mass_contact

lemma head_span (h : k.Valid) {q} (hq : q ∈ k.receiver.headSet ()) :
    k.d ≤ q.re ∧ q.im ∈ Icc (-(k.r.minus k.g k.s/k.c)*(q.re-k.d))
      ((k.r.plus k.g k.s/k.c)*(q.re-k.d)) := by
  change k.receiver.g q ≤ k.receiver.head () q at hq
  rw [h.roof, head] at hq
  obtain ⟨h1,h2,h3⟩ := h.job.span hq
  rw [wing, le_div_iff₀ h.pos, zero_mul, sub_nonneg] at h1
  unfold wing at h2 h3
  exact ⟨h1, le_trans (by ring_nf; exact le_rfl) h2,
    h3.trans (by ring_nf; exact le_rfl)⟩

lemma cap_fee (h : k.Valid) :
    ((k.r.minus k.g k.s / k.c + k.r.plus k.g k.s / k.c)/2) / (2*k.d) ≤ k.A := by
  rw [A, width, ← Job.aperture_width, ← add_div, div_right_comm _ k.c,
    div_right_comm _ k.c]
  have hn := add_nonneg (h.job.minus_pos k.g k.s).le (h.job.plus_pos k.g k.s).le
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) h.job.a_pos (by linarith [h.d_ge]))
    h.pos.le

lemma mass_head (h : k.Valid) {S : Set Plane} {l} (hl : l ≤ k.d⁻¹)
    (hc : S ⊆ k.receiver.headSet ()) (hq : ∀ q ∈ S, l ≤ q.re⁻¹) :
    Λ Plane S ≤ ENNReal.ofReal (k.A * (1-k.d*l)^2) :=
  (aperture_cut (add_nonneg
    (div_nonneg (h.job.minus_pos ..).le h.pos.le)
    (div_nonneg (h.job.plus_pos ..).le h.pos.le)) h.d_pos hl fun q hs => by
      obtain ⟨h1,h2⟩ := h.head_span (hc hs)
      exact ⟨h1,hq q hs,h2⟩).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h.cap_fee (sq_nonneg _)))

lemma aperture (h : k.Valid) : k.receiver.aperture () ≤ k.A := by
  apply ENNReal.toReal_le_of_le_ofReal h.A_pos.le
  simpa using h.mass_head (inv_nonneg.mpr h.d_pos.le) Set.Subset.rfl
    (fun _ hq => inv_nonneg.mpr (h.d_pos.le.trans (h.head_span hq).1))

lemma mass_neg (h : k.Valid) {S : Set Plane}
    (hc : S ⊆ k.receiver.headSet ()) (hq : ∀ q ∈ S, q.im ≤ 0) :
    Λ Plane S ≤ ENNReal.ofReal (k.g.e * k.A) := by
  apply (aperture_cut (add_nonneg (div_nonneg (h.job.minus_pos ..).le h.pos.le) le_rfl)
    h.d_pos (inv_nonneg.mpr h.d_pos.le) fun q hs => by
      obtain ⟨h1,h2⟩ := h.head_span (hc hs)
      rw [zero_mul]
      exact ⟨h1, inv_nonneg.mpr (h.d_pos.le.trans h1), h2.1, hq q hs⟩).trans
  rw [add_zero, mul_zero, sub_zero, one_pow, mul_one, k.r.minus_eq,
    mul_div_assoc, mul_div_assoc, mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ k.g.epos.le
  apply le_trans _ h.cap_fee
  have := h.d_pos
  gcongr
  exact le_add_of_nonneg_left (div_nonneg (h.job.minus_pos ..).le h.pos.le)

open MeasureTheory

lemma leakage (h : k.Valid) : k.tariff.leakage k.receiver () ≤ k.A * (5*k.c^2) := by
  let S := k.receiver.headSet () ∩ {q | q.im ≤ 0}
  let T := k.receiver.headSet () ∩ {q | q.re ≤ k.r.b}
  have cover : k.tariff.leakSet k.receiver () ⊆ S ∪ T := by
    rintro q ⟨h1,h2|⟨_,h2⟩⟩
    · exact Or.inl ⟨h1,(show q.im < 0 from h2).le⟩
    · change k.receiver.g q ≤ k.receiver.clause () 2 q at h2
      rw [h.roof, third] at h2
      exact Or.inr ⟨h1,sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.job.span h2).1 k.u.pos)⟩
  have := h.A_pos
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  apply (measure_mono cover).trans
  apply (measure_union_le ..).trans
  apply (add_le_add (h.mass_neg inter_subset_left fun _ hq => hq.2)
    (h.mass_head (inv_anti₀ h.d_pos h.d_lt.le) inter_subset_left
      fun _ hq => inv_anti₀ (h.d_pos.trans_le (h.head_span hq.1).1) hq.2)).trans
  rw [← ENNReal.ofReal_add (mul_nonneg k.g.epos.le this.le) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm k.g.e, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ this.le
  have lo : 0 ≤ 1 - k.d * k.r.b⁻¹ :=
    sub_nonneg.mpr ((div_le_one h.job.b_pos).mpr h.d_lt.le)
  linarith [h.steep, pow_le_pow_left₀ lo h.d_close 2]

lemma valid_receiver (h : k.Valid) : k.receiver.Valid where
  zero_mem := k.r.zero_mem_sites ..
  h_neg _ :=
    mul_neg_of_pos_of_neg (h.job.eT _) (neg_neg_of_pos (div_pos h.d_pos h.pos))
  excess_lt := by
    rintro ⟨⟩
    apply lt_of_le_of_lt _ (lt_of_le_of_lt
      (lintegral_indicator_const_le (μ := Λ Plane) (k.receiver.contactSet ())
        (ENNReal.ofReal (k.g.e*k.r.T*k.r.b)))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (h.mass_contact.trans_lt ENNReal.ofReal_lt_top)))
    refine lintegral_mono fun q => ?_
    by_cases hc : q ∈ k.receiver.contactSet ()
    · rw [indicator_of_mem hc, h.roof]
      apply ENNReal.ofReal_le_ofReal
      have h1 : k.receiver.f () q ≤ k.r.tilt k.g k.s q q.re := by
        rw [Receiver.f, clause_inf, first]
        exact min_le_of_right_le (min_le_left ..)
      apply (sub_le_sub h1 (h.job.tilt_low ..)).trans
      rw [Job.tilt_diff, sub_zero]
      exact mul_le_mul_of_nonneg_left (h.contact hc).1.2 (h.job.eT k.g).le
    · rw [indicator_of_notMem hc, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      exact sub_nonpos.mpr (lt_of_not_ge hc).le

lemma valid_tariff (h : k.Valid) : k.tariff.Valid k.receiver () where
  range := ⟨sq_nonneg _,pow_le_one₀ h.pos.le (h.upper.trans (by norm_num))⟩
  null_of_zero he := (sq_pos_of_pos h.pos).ne' he |>.elim

lemma charge (h : k.Valid) :
    k.tariff.charge k.receiver () ≤ k.width/k.r.a * (10*k.c*log (1/k.c)) := by
  have ht : -log k.tariff.τ = 2*log (1/k.c) := by
    change -log (k.c^2) = _
    rw [Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  rw [Tariff.charge, ht]
  have nn : 0 ≤ log (1/k.c) :=
    Real.log_nonneg ((one_le_div h.pos).mpr (h.upper.trans (by norm_num)))
  apply (mul_le_mul_of_nonneg_left h.leakage (by positivity)).trans_eq
  have := h.pos
  unfold A; field_simp; ring

end Valid

lemma factor : k.tariff.factor = 1 + 5*k.c^2 := by
  rw [Tariff.factor, Nat.card_fin]
  norm_num [tariff]

end Canopy

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
