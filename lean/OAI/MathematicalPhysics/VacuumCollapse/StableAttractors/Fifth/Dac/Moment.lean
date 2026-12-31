module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Grating
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# The one-dimensional moment problem

One row of the ternary DAC code, abstracted from any machine. Encode complex scalars by a row of sites
with signs or zeros. The phase rotates slowly (`root`, period `4*J`),
and we want multiplication at zero against any test function on the
row that plots. `Oracle` specifies reproduction on monomials; we show
`exists_oracle` and extend to plots in `Oracle.test`.

As in the manuscript use successive differencing, but instead of convex
moment corrections use triangular ones. If a signed packet of sites can
realize moment `n` while zeroing lower moments exactly, a difference pair
with displacement a multiple of the phase period can realize moment
`n+1` with the same guarantee. To refine the precision at degree zero
use difference pairs offset instead by one phase step modulo the period.
Throughout, control packet size to keep higher moments under control.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

open scoped Dominance Price Sat.Tactic VDom
open Ep (K)
open Scale

@[expose] public section

variable [Epoch]

/-- Sites per one-dimensional coding block. -/
def slots : ℋ ℕ := J ^ 5

theorem slots_mag : K.Mag (5 * Ep.ε / 8) (slots : ℋ ℝ) := by
  simp only [slots, Nat.cast_pow]
  vdom +npow [J_mag]

theorem slots_pos [Cur] : 0 < slots := pow_pos J_pos _

/-- Slot position rescaled by the row length. -/
def posn [Cur] (j : ℕ) : ℝ := j / (slots : ℝ)

/-- Slot phase factor. -/
def root [Cur] (j : ℕ) : ℂ :=
  Complex.exp ((Real.pi * j / (2 * J) : ℝ) * Complex.I)

def Ternary (z : ℂ) : Prop := z = 0 ∨ z = 1 ∨ z = -1

/-- A choice of signs for every complex input. -/
abbrev Coder := ℂ → ℕ → ℂ

/-- Moment error: want to mimic a mass `z` at zero on testing against
the monomial of degree `k` by summing against signed `root` factors. -/
def error [Cur] (v : ℕ → ℂ) (z : ℂ) (k : ℕ) : ℂ :=
  (∑ j ∈ Finset.range slots, v j * root j * (posn j : ℂ) ^ k) - z * 0 ^ k

/-- Reproduce multiplication at zero by a ternary sum in `slots` positions:
negligible error to all (standard) orders of moments. -/
structure Oracle (code : ℋ Coder) : Prop where
  signs : Ev (∀ z j, Ternary (code z j))
  negl {z : ℋ ℂ} (hz : K.Bd 0 z) (k : ℕ) : K.Negl (error (code z) z k)

end

/-! ## Scales and slot calculus -/

theorem Ternary.neg {z : ℂ} (h : Ternary z) : Ternary (-z) := by
  rcases h with rfl | rfl | rfl <;> simp [Ternary]

theorem Ternary.bound {z : ℂ} (h : Ternary z) : ‖z‖ ≤ 1 := by
  rcases h with rfl | rfl | rfl <;> simp

public theorem Ternary.bd {z : ℋ ℂ} (h : Ev (Ternary z)) : K.Bd 0 z :=
  (K.const_bd (1 : ℝ)).mono_left (by evt [h]; rw [norm_one]; exact h.bound)

variable [Epoch]

-- Exponents of J and of slots respectively.

local notation "u" => Ep.ε / 8
local notation "span" => 5 * Ep.ε / 8

theorem u_pos : 0 < u := div_pos (Epoch.tiny_pos _) (by norm_num)

section
variable [Cur]

theorem posn_add (i j : ℕ) : posn (i + j) = posn i + posn j := by
  rw [posn, Nat.cast_add, add_div]
  rfl

theorem root_add (i j : ℕ) : root (i + j) = root i * root j := by
  rw [root, Nat.cast_add, mul_add, add_div, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem root_norm (i : ℕ) : ‖root i‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem root_zero : root 0 = 1 := by simp [root]

theorem root_J : root J = Complex.I := by
  have h : 0 < (J : ℝ) := Nat.cast_pos.mpr J_pos
  rw [root, show Real.pi * J / (2 * J) = Real.pi / 2 by field_simp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem root_stride (n : ℕ) : root (4 * J * n) = 1 := by
  induction n with
  | zero => rw [mul_zero, root_zero]
  | succ n ih =>
    rw [mul_add, mul_one, root_add, ih, one_mul,
      show 4 * J = (J + J) + (J + J) by omega,
      root_add, root_add, root_J, Complex.I_mul_I, neg_mul_neg, mul_one]

end

theorem root_bd (i : ℋ ℕ) : K.Bd 0 (root i) :=
  (K.const_bd (1 : ℝ)).mono_left (by evt []; rw [root_norm, norm_one])

theorem root_step : K.Mag (-u) (root 1 - 1) := by
  let x : ℋ ℂ := ((Real.pi * (1 : ℕ) / (2 * J) : ℝ) : ℂ) * Complex.I
  have hx : K.Mag (-u) x := by
    unfold x
    simp only [Nat.cast_one, mul_one]
    dominance only [J_mag, K.const_mag Real.pi_pos.ne', K.const_mag Complex.I_ne_zero]
  have hs : Ev (‖x‖ ≤ 1) := by dominance only [hx, u_pos]
  have he : Ev (‖root 1 - 1 - x‖ ≤ ‖x‖ ^ 2) := hs.mono (fun h =>
    Complex.norm_exp_sub_one_sub_id_le h)
  dominance only [hx, u_pos, he]

/-- Available width comparable in powers to the whole row. The
rescaled displacement `posn w` will be a unit. -/
abbrev Width (w : ℋ ℕ) : Prop := K.Mag span (w : ℋ ℝ)

variable {w : ℋ ℕ}

theorem posn_mag (hw : Width w) : K.Mag 0 (Complex.ofReal (posn w)) := by
  unfold posn
  dominance only [hw, slots_mag]

theorem posn_bd_of_lt (hw : Width w) {j : ℋ ℕ} (hj : Ev (j < w)) : K.Bd 0 (posn j) := by
  have hj' : Ev ((j : ℝ) < w) := hj.mono (fun h => Nat.cast_lt.mpr h)
  have hj'' : K.Bd span (j : ℋ ℝ) := by vdom [hj', hw]
  simpa only [posn, sub_self] using hj''.div slots_mag.lo

public theorem posn_bd {j : ℋ ℕ} (hj : Ev (j ∈ Finset.range slots)) : K.Bd 0 (posn j) :=
  posn_bd_of_lt slots_mag (hj.mono (fun h => Finset.mem_range.mp h))

/-- Subdivide a packet slot range: fit two packets of equal available
width `h`, with prescribed phase offset. Choose `h` near `w / 4`. -/
theorem halve (hw : Width w) {i : ℋ ℕ} (hi : K.Bd u (i : ℋ ℝ)) :
    ∃ h : ℋ ℕ, Width h ∧ Ev (2 * h ≤ w) ∧ Ev (root h = root i) := by
  let n : ℋ ℕ := w / (16 * J)
  let h : ℋ ℕ := 4 * J * n + i
  have he : Ev (4 * (h : ℝ) - 4 * (i : ℝ) ≤ w ∧ (w : ℝ) < 4 * h - 4 * i + 16 * J) := by
    evt []
    rw [show 4 * (h : ℝ) - 4 * (i : ℝ) = n * (16 * J) by unfold h; push_cast; ring]
    exact_mod_cast And.intro (Nat.div_mul_le_self w _) (Nat.lt_div_mul_add
      (mul_pos (by decide) J_pos : 0 < 16 * J))
  refine ⟨h, ?_, ?_, by evt []; unfold h; rw [root_add, root_stride, one_mul]⟩
  · vdom [he, hw, hi, J_mag, u_pos]
  · have : Ev (2 * (h : ℝ) ≤ w) := by
      vdom [he, hw, hi, u_pos]
    exact this.mono (fun he => by exact_mod_cast he)

theorem halve_one (hw : Width w) :
    ∃ h : ℋ ℕ, Width h ∧ Ev (2 * h ≤ w) ∧ Ev (root h = 1) := by
  have hz := (K.const_bd (Nat.cast (R := ℝ) 0)).mono u_pos.le
  simpa only [root_zero] using halve hw hz

/-! ## Packets

A packet carries finitely many signs. Its mass is the sum weighted by phase
(the zeroth moment). We will only need about `J` active sites per packet even
when matching several moments. -/

abbrev Packet := ℕ →₀ ℂ

namespace Packet

def Valid (w : ℕ) (p : Packet) : Prop :=
  ∀ j, Ternary (p j) ∧ (w ≤ j → p j = 0)

structure Good (w : ℋ ℕ) (p : ℋ Packet) : Prop where
  valid : Ev (p.Valid w)
  card : K.Bd u (Nat.cast (R := ℝ) p.support.card)

def mom [Cur] (p : Packet) (n : ℕ) : ℂ :=
  p.sum fun j a => a * root j * (posn j : ℂ) ^ n

variable {p q : ℋ Packet}

theorem Good.bd (hp : Good w p) (hw : Width w) (n : ℕ) : K.Bd u (p.mom n) := by
  rw [← add_zero u]
  apply hp.card.hsum
  intro j hj
  have hv := Ternary.bd (hp.valid.mono (fun h => (h j).1))
  have hjw : Ev (j < w) := by
    evt [hj, hp.valid] with hj hp
    exact lt_of_not_ge (mt (hp j).2 (Finsupp.mem_support_iff.mp hj))
  have hb : K.Bd 0 (Complex.ofReal (posn j)) := by dominance only [posn_bd_of_lt hw hjw]
  simpa only [zero_mul, add_zero] using (hv.mul (root_bd j)).mul (hb.pow n)

theorem Good.neg (hp : Good w p) : Good w (-p) := by
  refine ⟨hp.valid.mono ?_, by simpa only [Finsupp.support_neg] using hp.card⟩
  intro _ h j
  rw [Finsupp.neg_apply]
  exact ⟨(h j).1.neg, fun hj => neg_eq_zero.mpr ((h j).2 hj)⟩

theorem mom_neg [Cur] (p : Packet) (n : ℕ) : (-p).mom n = -p.mom n := by
  simp [mom, Finsupp.sum]

/-- Splice a copy of the second packet at position `h`. -/
def chain (p : Packet) (h : ℕ) (q : Packet) : Packet :=
  p + q.embDomain ⟨(h + ·), add_right_injective h⟩

theorem Good.chain {h : ℋ ℕ} (hp : Good h p) (hq : Good h q) (hh : Ev (2 * h ≤ w)) :
    Good w (p.chain h q) := by
  constructor
  · evt [hp.valid, hq.valid, hh] with hp hq hh
    intro j
    rw [Packet.chain, Finsupp.add_apply]
    rcases lt_or_ge j h with hj | hj
    · rw [Finsupp.embDomain_of_notMem_range, add_zero]
      · exact ⟨(hp j).1, by omega⟩
      · rintro ⟨i, rfl⟩
        exact hj.not_ge (Nat.le_add_right ..)
    · rw [(hp j).2 hj, zero_add]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      erw [Finsupp.embDomain_apply_self _ q i]
      exact ⟨(hq i).1, fun hi => (hq i).2 (by omega)⟩
  · apply (hp.card.add hq.card).mono_left
    evt []
    rw [← Nat.cast_add, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le]
    refine (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le ..).trans ?_)
    rw [Finsupp.support_embDomain, Finset.card_map]

section
variable [Cur] {p q : Packet} {h n : ℕ}

theorem mom_chain :
    (p.chain h q).mom n = p.mom n +
      ∑ k ∈ Finset.range (n + 1),
        root h * (posn h : ℂ) ^ (n - k) * n.choose k * q.mom k := by
  rw [mom, chain, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_embDomain]
  unfold mom
  congr 1
  simp only [Finsupp.sum, Function.Embedding.coeFn_mk, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [root_add, posn_add, add_comm (posn h),
    Complex.ofReal_add, add_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Top moment update when lower ones vanished. -/
theorem mom_chain_top (hq : ∀ k < n, q.mom k = 0) :
    (p.chain h q).mom n = p.mom n + root h * q.mom n := by
  rw [mom_chain, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
  intro k hk
  rw [hq _ (Finset.mem_range.mp hk), mul_zero]

theorem mass_chain :
    (p.chain h q).mom 0 = p.mom 0 + root h * q.mom 0 :=
  mom_chain_top (by simp)

/-- Differencing with phase one raises the moment order. -/
theorem mom_raise (hh : root h = 1) (hq : ∀ k < n, q.mom k = 0) :
    (∀ k < n + 1, ((-q).chain h q).mom k = 0) ∧
      ((-q).chain h q).mom (n + 1) = (n + 1) * (posn h : ℂ) * q.mom n := by
  constructor
  · intro k hk
    rw [mom_chain_top (fun j hj => hq j (by omega)), hh, one_mul, mom_neg,
      neg_add_cancel]
  · rw [mom_chain, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [mom_neg, hh, Nat.choose_succ_self_right, Nat.choose_self, Nat.add_sub_cancel_left,
        Nat.sub_self]
      push_cast
      ring
    · intro k hk
      rw [hq _ (Finset.mem_range.mp hk), mul_zero]

end

/-! ## Mass refinement

Achieve integer mass with runs (`run`). Put two runs (signed) in series
with a phase adjustment of `I` for the second to achieve any target to
order 0 (`coarse`). Then refine precision recursively. -/

/-- Use `n` ones in the first `n` periods for integer mass. -/
theorem run [Cur] {w n : ℕ} (h : 4 * J * n < w) :
    ∃ p : Packet, p.Valid w ∧ p.support.card = n ∧ p.mom 0 = n := by
  have hj : 4 * J ≠ 0 := mul_ne_zero (by decide) J_pos.ne'
  let s := (Finset.range n).map ⟨(4 * J * ·), mul_right_injective₀ hj⟩
  let p : Packet := ⟨s, fun j => if j ∈ s then 1 else 0, by simp⟩
  have hc : p.support.card = n := show s.card = n by simp [s]
  refine ⟨p, fun j => ?_, hc, ?_⟩
  · rw [show p j = if j ∈ s then 1 else 0 from rfl]
    split
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ‹j ∈ s›
      have hj := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.mem_range.mp hi).le) h
      exact ⟨.inr (.inl rfl), fun hw => (hj.not_ge hw).elim⟩
    · exact ⟨.inl rfl, fun _ => rfl⟩
  · rw [mom, Finsupp.sum, Finset.sum_eq_card_nsmul (b := 1), hc, nsmul_one]
    intro j hj
    have hr : root j = 1 := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact root_stride i
    rw [show p j = 1 from ite_eq_left hj, hr, pow_zero, one_mul, one_mul]

theorem coarse_real (hw : Width w) {x : ℋ ℝ} (hx : K.Bd u x) :
    ∃ p : ℋ Packet, Good w p ∧ K.Bd 0 (p.mom 0 - x) := by
  wlog h : Ev (0 ≤ x) generalizing x
  · obtain ⟨p, hp, hp'⟩ := this hx.neg (by vdom [h])
    refine ⟨_, hp.neg, ?_⟩
    simpa only [mom_neg, Complex.ofReal_neg, sub_eq_add_neg, neg_neg, neg_add] using hp'.neg
  let n : ℋ ℕ := ⌊x⌋₊
  have he : Ev ((n : ℝ) ≤ x ∧ x < n + 1) :=
    h.mono (fun hx => ⟨Nat.floor_le hx, Nat.lt_floor_add_one _⟩)
  have hn : K.Bd u (n : ℋ ℝ) := by vdom [he, hx]
  have hlt : Ev (4 * (J : ℝ) * n < w) := by vdom [hn, hw, J_mag, u_pos]
  have hlt : Ev (4 * J * n < w) := hlt.mono (fun h => by exact_mod_cast h)
  obtain ⟨p, hp⟩ := Ev.exists_iff.mp (hlt.mono (fun h => run h))
  simp only [Ev.and_iff] at hp
  refine ⟨p, ⟨hp.1, hn.congr (by evt [hp.2.1] with hh; rw [hh])⟩, ?_⟩
  have he' : K.Bd 0 ((n : ℝ) - x) := by vdom [he]
  apply he'.mono_left
  evt [hp.2.2] with hm
  rw [hm, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real]

variable {z : ℋ ℂ}

theorem coarse (hw : Width w) (hz : K.Bd u z) :
    ∃ p : ℋ Packet, Good w p ∧ K.Bd 0 (p.mom 0 - z) := by
  obtain ⟨h, hw', hh, hr⟩ := halve hw J_mag.bd
  obtain ⟨p, hp, hp'⟩ := coarse_real hw' (x := z.re) (by vdom [hz])
  obtain ⟨q, hq, hq'⟩ := coarse_real hw' (x := z.im) (by vdom [hz])
  have hq'' : K.Bd 0 (Complex.I * (q.mom 0 - z.im)) := by
    simpa only [add_zero] using (K.const_bd Complex.I).mul hq'
  refine ⟨_, hp.chain hq hh, (hp'.add hq'').congr ?_⟩
  evt [hr]
  rw [mass_chain, hr, root_J]
  linear_combination -(Complex.re_add_im z)

/-- Coarse plus a correction pair. The two correction packets are opposite
and displaced by one phase step, so the combined mass is scaled down by
`root 1 - 1`, about `1/J`. So target the residual divided by this factor
with precision `J⁻ʳ` in order to get `J^(-r-1)` in total. -/
theorem refine_mass (hw : Width w) (hz : K.Bd u z) (r : ℕ) :
    ∃ p : ℋ Packet, Good w p ∧ K.Bd (-(r * u)) (p.mom 0 - z) := by
  induction r generalizing w z with
  | zero => simpa only [Nat.cast_zero, zero_mul, neg_zero] using coarse hw hz
  | succ r ih =>
    obtain ⟨h, wh, hh, rh⟩ := halve_one hw
    obtain ⟨p, hp, hp'⟩ := coarse wh hz
    obtain ⟨k, wk, hk, rk⟩ := halve wh (i := 1) ((K.const_bd _).mono u_pos.le)
    have ht : K.Bd u ((z - p.mom 0) / (root 1 - 1)) := by simpa using hp'.neg.div root_step.lo
    obtain ⟨q, hq, hq'⟩ := ih wk ht
    rw [show -((r + 1 : ℕ) * u) = -u + -(r * u) by push_cast; ring]
    refine ⟨_, hp.chain (hq.neg.chain hq hk) hh, (root_step.bd.mul hq').congr ?_⟩
    evt [rh, rk, root_step.lo.ne_zero] with rh rk hne
    rw [mass_chain, mass_chain, mom_neg, rh, rk, mul_sub, mul_div_cancel₀ _ hne]
    ring

/-! ## Higher moment corrections -/

/-- Prescribe a moment to any precision with lower ones exactly zero. -/
theorem correction (hw : Width w) (hz : K.Bd u z) (n : ℕ) (b : ℝ) :
    ∃ p : ℋ Packet, Good w p ∧ Ev (∀ k < n, p.mom k = 0) ∧ K.Bd b (p.mom n - z) := by
  induction n generalizing w z with
  | zero =>
    obtain ⟨r, hr⟩ := exists_nat_gt (-b / u)
    obtain ⟨p, hp, hp'⟩ := refine_mass hw hz r
    exact ⟨p, hp, Ev.all (by simp), hp'.mono (by price only [hr, u_pos])⟩
  | succ n ih =>
    obtain ⟨h, wh, hh, rh⟩ := halve_one hw
    let f : ℋ ℂ := (n + 1) * (posn h : ℂ)
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : K.Mag 0 f := by simpa using (K.const_mag hn).mul (posn_mag wh)
    obtain ⟨q, hq, hq', herr⟩ := ih wh ((hz.div hf.lo).mono (sub_zero _).le)
    refine ⟨_, hq.neg.chain hq hh, ?_, ((hf.bd.mul herr).mono (zero_add _).le).congr ?_⟩
    · evt [rh, hq']
      exact (mom_raise rh hq').1
    · evt [rh, hq', hf.lo.ne_zero] with rh hq' hne
      rw [mul_sub, mul_div_cancel₀ _ hne, (mom_raise rh hq').2]

/-- Match moments through degree `d` to any given precision by successively
repairing the top moment with a correction packet. -/
theorem finite (hw : Width w) (hz : K.Bd u z) (d : ℕ) (b : ℝ) :
    ∃ p : ℋ Packet, Good w p ∧ ∀ k ≤ d, K.Bd b (p.mom k - z * 0 ^ k) := by
  induction d generalizing w with
  | zero =>
    obtain ⟨p, hp, _, herr⟩ := correction hw hz 0 b
    refine ⟨p, hp, fun k hk => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk, pow_zero]
    simpa using herr
  | succ d ih =>
    obtain ⟨h, wh, hh, rh⟩ := halve_one hw
    obtain ⟨p, hp, hp'⟩ := ih wh
    obtain ⟨q, hq, hq', herr⟩ := correction wh (hp.bd wh (d + 1)).neg (d + 1) b
    refine ⟨_, hp.chain hq hh, fun k hk => ?_⟩
    rcases hk.eq_or_lt with rfl | hk
    · refine herr.congr ?_
      evt [rh, hq']
      rw [mom_chain_top hq', rh, one_mul, zero_pow (Nat.succ_ne_zero d),
        mul_zero, sub_zero, sub_neg_eq_add, add_comm]
    · refine (hp' k (by omega)).congr ?_
      evt [hq']
      rw [mom_chain_top (fun j hj => hq' j (by omega)), hq' k hk, mul_zero, add_zero]

end Packet

/-! ## Saturation -/

open Classical in
def Packet.sign (p : Packet) (j : ℕ) : ℂ :=
  if Ternary (p j) then p j else 0

theorem error_packet [Cur] {p : Packet} (hp : p.Valid slots) (z : ℂ) (k : ℕ) :
    error p.sign z k = p.mom k - z * 0 ^ k := by
  have hs : p.support ⊆ Finset.range slots := fun j hj => Finset.mem_range.mpr
    (lt_of_not_ge (mt (hp j).2 (Finsupp.mem_support_iff.mp hj)))
  rw [Packet.mom, Finsupp.sum_of_support_subset _ hs _ (by simp)]
  simp [error, Packet.sign, fun j => (hp j).1]

/-- Solve the one-dimensional coding problem. Use saturation: take a
packet working through *all* standard degrees and precisions, and make
the choice internally as a function of the input. Outside the intended
subpower input range only the ternary constraint need hold. -/
public theorem exists_oracle : ∃ code : ℋ Coder, Oracle code := by
  let test (z : ℋ ℂ) (n : ℕ) (p : ℋ Packet) :=
    ∀ k ≤ n, K.Bd (-(n : ℝ)) (error p.sign z k)
  obtain ⟨f, hf⟩ := Sat.selector (R := fun z p => ∀ n, test z n p) (by sati)
  refine ⟨fun z => (f z).sign, ?_, ?_⟩
  · evt []
    intro z j
    unfold Packet.sign
    split
    · assumption
    · exact .inl rfl
  intro z hz
  have hall : ∀ n, test z n (f z) := by
    apply hf
    apply Sat.compact_nat (by intro n; unfold test; sati)
    intro n
    obtain ⟨p, hp, hp'⟩ := Packet.finite slots_mag (hz.mono u_pos.le) n (-(n : ℝ))
    refine ⟨p, fun i hi k hk => ((hp' k (hk.trans hi)).mono (by gcongr)).congr ?_⟩
    evt [hp.valid] with hv
    exact (error_packet hv _ _).symm
  intro k b
  obtain ⟨n, hn⟩ := exists_nat_gt (max (k : ℝ) (-b))
  exact (hall n k (by exact_mod_cast (max_lt_iff.mp hn).1.le)).mono (by price only [hn])

/-! ## Testing against plots

A plot has polynomial approximations to arbitrary precision with moderate
coefficients; error against it will thus still be negligible. -/

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

open PlotKind

def diff [Cur] (code : Coder) (z : ℂ) (p : ℝ → E) : E :=
  (∑ j ∈ Finset.range slots, (code z j * root j) • p (posn j)) - z • p 0

theorem diff_part [Cur] (code : Coder) (z : ℂ) (n : ℕ) (c : ℤ → E) :
    diff code z (arc.part n c) =
      ∑ i ∈ arc.range n, error (code z) z i.toNat • c i := by
  have hc (i : ℤ) (hi : i ∈ arc.range n) (t : ℝ) :
      arc.mono i t • c i = (t : ℂ) ^ i.toNat • c i := by
    simp only [PlotKind.range, ite_true, Finset.mem_Icc] at hi
    rw [← Complex.ofReal_pow, Complex.coe_smul, ← zpow_natCast, Int.toNat_of_nonneg hi.1]
    rfl
  simp only [diff, part, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  simp only [hc i hi, Complex.ofReal_zero, error, sub_smul, Finset.sum_smul, mul_smul]

variable {code : ℋ Coder} {z : ℋ ℂ}

theorem Oracle.bound (h : Oracle code) (hz : K.Bd 0 z) {p : ℋ (ℝ → E)} (b : ℝ)
    (hp : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd (b - span) (p t)) :
    K.Bd b (diff code z p) := by
  unfold diff
  apply Bd.sub
  · have hs : K.Bd span (Nat.cast (R := ℝ) (Finset.range slots).card) := by
      simpa only [Finset.card_range] using slots_mag.bd
    rw [show b = span + (b - span) by ring]
    apply hs.hsum
    intro j hj
    have hv : Ev (Ternary (code z j)) := h.signs.mono (fun h => h ..)
    vdom [Ternary.bd hv, root_bd j, hp _ (posn_bd hj)]
  · exact (hz.smul (hp _ (K.const_bd _))).mono (by price only [u_pos])

/-- Reproduce the point mass on all plots. -/
public theorem Oracle.test (h : Oracle code) (hz : K.Bd 0 z) {p : ℋ (ℝ → E)} (hp : K.Plot .arc p) :
    K.Negl (∑ j ∈ Finset.range slots, (code z j * root j) • p (posn j) - z • p 0) := by
  intro b
  change K.Bd b (diff code z p)
  obtain ⟨a, ha⟩ := hp.bound
  obtain ⟨n, hn⟩ := hp.series (b - span)
  let q : ℋ (ℝ → E) := arc.part n (K.pcoeff .arc p)
  have hq : K.Bd b (diff code z q) := by
    simp only [q, diff_part]
    refine Bd.sum _ (fun i _ => ?_)
    exact ((h.negl hz _ (b - a)).smul (pcoeff_bd ha i)).mono (by price only)
  refine ((h.bound hz b (p := fun t => p t - q t) (hn n le_rfl)).add hq).congr ?_
  evt []
  simp only [diff, smul_sub, Finset.sum_sub_distrib]
  abel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
