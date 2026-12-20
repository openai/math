module

public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C11.D.Joint.Lattice
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

variable {P : Paint} {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]

variable (D : MatrixDegree P L) (e : P.Euler) (U : ι → L) (i : P.I)

/-- Mixed lower bound (Y may include slack). -/
def due (x y : P.axis i → ℝ) (Y : P.Swatch) (a b c : ι → ℝ) : ℝ :=
  D.pay e (bid (P.probe i x) U a) (bid Y U b) - P.k i * D.tax (bid (P.mix i x y) U c)

def Pass (x : P.axis i → ℝ) : Prop :=
  ∀ y Y, P.probe i y ≤ Y →
    ∀ a b (c : ι → ℝ), 0 ≤ a → 0 ≤ b → (∀ j, c j ^ 2 ≤ a j * b j) →
    D.energy (bid (P.probe i x) U a) + D.due e U i x y Y a b c ≤
      D.energy (bid (P.probe i x) U a + bid Y U b)

theorem due_add (x y Y Z a b c d) :
    D.due e U i x y (Y + Z) a (b + d) c =
      D.due e U i x y Y a b c + D.pay e (bid (P.probe i x) U a) (bid Z U d) := by
  rw [due, due, bid_add, pay_add_right, add_sub_right_comm]

theorem due_zero_c (x y Y a b) :
    D.due e U i x y Y a b 0 =
      D.pay e (bid (P.probe i x) U a) (bid Y U b) := by
  rw [due, bid_zero, tax_bare, mul_zero, sub_zero]

theorem continuous_due {T : Type*} [TopologicalSpace T]
    {x y : T → P.axis i → ℝ} {Y : T → P.Swatch}
    {a b c : T → ι → ℝ} (hx : Continuous x) (hy : Continuous y) (hY : Continuous Y)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun t => D.due e U i (x t) (y t) (Y t) (a t) (b t) (c t)) := by
  simp only [due, pay_bid, tax_bid]
  fun_prop

variable {D e U i}
variable {x y : P.axis i → ℝ} {Y : P.Swatch} {a b c : ι → ℝ}

theorem Pass.dec (h : D.Pass e U i x) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    D.energy (bid (P.probe i x) U a) + D.pay e (bid (P.probe i x) U a) (bid Y U b) ≤
      D.energy (bid (P.probe i x) U a + bid Y U b) := by
  rw [← D.due_zero_c e U i x 0]
  refine h _ _ (by simpa) _ _ _ ha hb (fun j => ?_)
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact mul_nonneg (ha j) (hb j)

private theorem pass_closure_pd (hf : D.Finite) (hx : x ∈ closure {x | D.Pass e U i x})
    (hY : P.PD (Y - P.probe i y)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ j, c j ^ 2 ≤ a j * b j) :
    D.energy (bid (P.probe i x) U a) + D.due e U i x y Y a b c ≤
      D.energy (bid (P.probe i x) U a + bid Y U b) := by
  rw [← bid_add]
  rw [← le_sub_iff_add_le]
  refine D.energy_le (bid_nonneg U (P.probe_nonneg _ _) ha) fun F hF => ?_
  let W := P.probe i x + Y
  let Y' (x' : P.axis i → ℝ) := W - P.probe i x'
  have hY' : Continuous Y' := continuous_const.sub (P.continuous_probe _)
  have he : Y' x = Y := add_sub_cancel_left ..
  have cls : IsClosed {x' | P.PD (Y' x' - P.probe i y) →
      D.obj (bid (P.probe i x') U a) F + D.due e U i x' y (Y' x') a b c ≤
        D.energy (bid W U (a+b))} := by
    refine isClosed_imp (P.isOpen_pd.preimage (hY'.sub continuous_const)) ?_
    refine isClosed_le (Continuous.add ?_ (D.continuous_due e U i continuous_id continuous_const
      hY' continuous_const continuous_const continuous_const)) continuous_const
    simp only [obj, eval_bid]
    fun_prop
  have hlast := closure_minimal (s := {x | D.Pass e U i x}) ?_ cls hx (he.symm ▸ hY)
  · rw [he] at hlast
    exact le_sub_iff_add_le.mpr hlast
  · intro x' hx' hs
    have hz : P.probe i y ≤ Y' x' := sub_nonneg.mp hs.nonneg
    have hz' : P.probe i x' + Y' x' = W := add_sub_cancel ..
    have hpass := hx' y (Y' x') hz a b c ha hb hc
    rw [← bid_add, hz'] at hpass
    exact le_trans (add_le_add
      ((hf.ok (bid_nonneg U (P.probe_nonneg _ _) ha)).obj_le hF.regular) le_rfl) hpass

theorem isClosed_pass (hf : D.Finite) : IsClosed {x | D.Pass e U i x} := by
  refine isClosed_of_closure_subset ?_
  intro x hx y Y hY a b c ha hb hc
  let q := bid (P.probe i x) U a
  let s := q + bid Y U b
  let f (t : ℝ) := D.energy q + D.due e U i x y (Y + t • 1) a b c
  let g (t : ℝ) := (1-t)*D.energy s + t*D.energy (s + bare 1)
  have hs : D.OK s :=
    hf.ok (add_nonneg (bid_nonneg U (P.probe_nonneg _ _) ha)
      (bid_nonneg U ((P.probe_nonneg _ _).trans hY) hb))
  have ff : Continuous f :=
    continuous_const.add (D.continuous_due e U i continuous_const continuous_const
      (by fun_prop) continuous_const continuous_const continuous_const)
  have gg : Continuous g := by unfold g; fun_prop
  suffices f 0 ≤ g 0 by
    simpa only [f, g, zero_smul, add_zero, sub_zero, one_mul, zero_mul] using this
  refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0:ℝ))
    ff.continuousWithinAt gg.continuousWithinAt ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  refine le_trans ?_ (hs.energy_segment
    (hs.add (hf.ok (bare_nonneg P.pd_one.nonneg))) ht.1.le ht.2)
  unfold s
  rw [add_assoc, ← bare_smul, bid_add_bare]
  refine pass_closure_pd hf hx ?_ ha hb hc
  rw [add_sub_right_comm]
  exact P.pd_add_smul_one (sub_nonneg.mpr hY) ht.1

theorem due_smul (t : ℝ) :
    D.due e U i (t • x) (t • y) (t^2 • Y) (t^2 • a) (t^2 • b) (t^2 • c) =
      (t^2)^2 * D.due e U i x y Y a b c := by
  rw [due, due, Paint.probe_smul, Paint.mix_smul_left, Paint.mix_smul_right,
    smul_smul, ← sq, bid_smul, bid_smul, bid_smul, pay_smul_left, pay_smul_right, tax_smul,
    ← mul_assoc (t^2), ← sq, mul_left_comm (P.k i), ← mul_sub]

theorem Pass.of_smul (hf : D.Finite) {t : ℝ} (ht : t ≠ 0) (h : D.Pass e U i (t • x)) :
    D.Pass e U i x := by
  intro y Y hY a b c ha hb hc
  have hz : P.probe i (t • y) ≤ t^2 • Y := by
    rw [Paint.probe_smul, ← sub_nonneg, ← smul_sub]
    exact P.smul_nonneg (sq_nonneg _) (sub_nonneg.mpr hY)
  have hc' (j) : ((t^2 • c) j)^2 ≤ (t^2 • a) j * (t^2 • b) j := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [mul_mul_mul_comm (t^2) (a j), ← sq]
    exact mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _)
  have hh := h _ _ hz _ _ _
    (smul_nonneg (sq_nonneg _) ha) (smul_nonneg (sq_nonneg _) hb) hc'
  have hq := hf.ok (bid_nonneg U (P.probe_nonneg i x) ha)
  have hr := hf.ok (bid_nonneg U ((P.probe_nonneg _ _).trans hY) hb)
  rw [due_smul, Paint.probe_smul, bid_smul, bid_smul, ← smul_add,
    hq.energy_smul (sq_nonneg _), (hq.add hr).energy_smul (sq_nonneg _), ← mul_add] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem Pass.smul (hf : D.Finite) (h : D.Pass e U i x) {t : ℝ} (ht : t ≠ 0) :
    D.Pass e U i (t • x) := by
  refine Pass.of_smul hf (inv_ne_zero ht) ?_
  rw [inv_smul_smul₀ ht]
  exact h

/-! ## Concluding via optimizers -/

variable (D e U i x a)

/-- Payment against one probe-bid, testing other colors on probes
and same color in the mixed inequality. -/
structure PaidProbe : Prop where
  attains : D.Attains (bid (P.probe i x) U a)
  cross (j : P.I) (hj : i ≠ j) (y : P.axis j → ℝ) :
    D.pay e (bid (P.probe i x) U a) (bare (P.probe j y)) ≤
      D.eval (bare (P.probe j y)) (D.opt (bid (P.probe i x) U a))
  mix (y : P.axis i → ℝ) {b c : ι → ℝ}
    (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j) :
    D.due e U i x y (P.probe i y) a b c ≤
      D.eval (bid (P.probe i y) U b) (D.opt (bid (P.probe i x) U a))

variable {D e U i x a}

theorem PaidProbe.bare (h : D.PaidProbe e U i x a) (hY : 0 ≤ Y) :
    D.pay e (bid (P.probe i x) U a) (bare Y) ≤
      D.eval (bare Y) (D.opt (bid (P.probe i x) U a)) := by
  induction Y, hY using P.test_induction with
  | add Y Z _ _ hY hZ =>
    rw [bare_add, pay_add_right, eval_add]
    exact add_le_add hY hZ
  | probe j y =>
    by_cases e : i = j
    · subst j
      simpa only [due_zero_c, bid_zero] using h.mix y (b := 0) (c := 0)
        le_rfl (by simp)
    exact h.cross j e y

theorem pass_of_paid (hf : D.Finite)
    (h : ∀ a, 0 ≤ a → D.PaidProbe e U i x a) : D.Pass e U i x := by
  intro y Y hY a b c ha hb hc
  have k := h a ha
  have hr := hf.ok (bid_nonneg U ((P.probe_nonneg _ _).trans hY) hb)
  refine le_trans ?_ ((k.attains.ok.add hr).obj_le k.attains.regular)
  rw [obj_add, k.attains.obj_eq, add_le_add_iff_left]
  have hl := add_le_add (k.mix y hb hc) (k.bare (sub_nonneg.mpr hY))
  rw [← eval_add, ← bid_zero (U := U) (X := Y - _), ← due_add, ← bid_add,
    add_sub_cancel, add_zero] at hl
  exact hl

/-- Support against pure indicator charges. -/
theorem OK.pay_charges {q} (h : D.OK q) (e) (hU : ∀ j, D.reg (U j)) (hb : 0 ≤ b) :
    D.pay e q (bid 0 U b) ≤ D.eval (bid 0 U b) (D.opt q) := by
  simp only [bid, ask_eq, bare_zero, zero_add, pay_sum_right, pay_atom_right, eval_sum, eval_atom]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hb j)
  rw [pair_comm]
  exact h.eval_le_pair (D.regular_indic (hU j))

private theorem split_psd {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 ≤ a*b) : ∃ r, -(a*r) = c ∧ a*r^2 ≤ b := by
  rcases ha.eq_or_lt with h | h
  · subst a; exact ⟨0, by cash, by simpa⟩
  obtain ⟨r,he⟩ : ∃ r, -(a*r) = c := ⟨-(c/a), by cash⟩
  refine ⟨r, he, le_of_mul_le_mul_left ?_ h⟩
  rw [← mul_assoc, ← sq, ← mul_pow, ← neg_sq, he]
  exact hc

/-- It suffices to use rank-one coefficient matrices parametrized
by the first weight and a real slope r. -/
theorem OK.mix_of_slopes (h : D.OK (bid (P.probe i x) U a))
    (hU : ∀ j, D.reg (U j)) (ha : 0 ≤ a)
    (hr : ∀ r : ι → ℝ,
      D.due e U i x y (P.probe i y) a (fun j => a j * r j ^ 2) (fun j => -(a j * r j)) ≤
        D.eval (bid (P.probe i y) U (fun j => a j * r j ^ 2))
          (D.opt (bid (P.probe i x) U a)))
    (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j) :
    D.due e U i x y (P.probe i y) a b c ≤
      D.eval (bid (P.probe i y) U b) (D.opt (bid (P.probe i x) U a)) := by
  choose r hrc hrb using fun j => split_psd (ha j) (hb j) (hc j)
  have hrb' : (fun j => a j * r j ^ 2) ≤ b := hrb
  have hl := add_le_add (hr r) (h.pay_charges e hU (sub_nonneg.mpr hrb'))
  rw [← due_add, ← eval_add, ← bid_add, add_zero, add_sub_cancel, funext hrc] at hl
  exact hl

/-! ## Lattice sufficiency -/

variable (D e U i x a)

/-- Required inequality on y at slopes r. -/
def PaysSlopes (F : ShaFiniteness.F L) (y : P.axis i → ℝ) (r : ι → ℝ) : Prop :=
  D.due e U i x y (P.probe i y) a (fun j => a j * r j ^ 2) (fun j => -(a j * r j)) ≤
    D.eval (bid (P.probe i y) U (fun j => a j * r j ^ 2)) F

theorem isClosed_paysSlopes (F) :
    IsClosed {p : (P.axis i → ℝ) × (ι → ℝ) | D.PaysSlopes e U i x a F p.1 p.2} := by
  unfold PaysSlopes
  refine isClosed_le (D.continuous_due e U i continuous_const continuous_fst (by fun_prop)
    continuous_const (by fun_prop) (by fun_prop)) ?_
  simp only [eval_bid]
  fun_prop

variable {D e U i x a} {F : ShaFiniteness.F L}

theorem due_smul_right (t : ℝ) :
    D.due e U i x (t • y) (t^2 • Y) a (t^2 • b) (t • c) =
      t^2 * D.due e U i x y Y a b c := by
  rw [due, due, Paint.mix_smul_right, bid_smul, bid_smul,
    pay_smul_right, tax_smul, mul_left_comm (P.k i), ← mul_sub]

theorem PaysSlopes.smul {r} (h : D.PaysSlopes e U i x a F y r) (t : ℝ) :
    D.PaysSlopes e U i x a F (t • y) (t • r) := by
  have hb : (fun j => a j * ((t • r) j)^2) = t^2 • (fun j => a j * r j ^ 2) :=
    funext fun j => by simp only [Pi.smul_apply, smul_eq_mul, mul_pow]; exact mul_left_comm ..
  have hc : (fun j => -(a j * (t • r) j)) = t • (fun j => -(a j * r j)) :=
    funext fun j => by simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_neg, mul_left_comm]
  rw [PaysSlopes, hb, hc, Paint.probe_smul, due_smul_right, bid_smul, eval_smul]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

open C11

theorem paysSlopes_of_int
    (h : ∀ y r, D.PaysSlopes e U i x a F (rvec y) (rvec r)) (y r) :
    D.PaysSlopes e U i x a F y r :=
  rvecScaleInduction₂ y r (D.isClosed_paysSlopes ..) fun y r _ _ => (h y r).smul _

theorem pass_of_int (hf : D.Finite)
    (h : ∀ x, D.Pass e U i (rvec x)) (x) : D.Pass e U i x :=
  rvecInduction x (isClosed_pass hf) h fun _ ht _ h => h.smul hf ht.ne'

/-! ## Expansion of due (parameter one) -/

private theorem cross (U : ι → L) (a r : ι → ℝ) :
    (∑ i, ∑ j, a i * (a j * r j ^ 2) * len (U i ⊓ U j)) -
      (∑ i, ∑ j, (-(a i * r i)) * (-(a j * r j)) * len (U i ⊓ U j)) =
    (∑ i, ∑ j, a i * a j * (r i - r j)^2 * len (U i ⊓ U j)) / 2 := by
  rw [eq_div_iff two_ne_zero, sub_mul, mul_two]
  conv => lhs; lhs; lhs; rw [Finset.sum_comm]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inf_comm (U j)]
  cash

variable (D e U i x y a)

theorem due_slopes (hi : P.k i = 1) (r : ι → ℝ) :
    D.due e U i x y (P.probe i y) a (fun j => a j * r j ^ 2) (fun j => -(a j * r j)) =
      e (P.probe i x) (P.probe i y) +
      (∑ j, a j * (P.probe i (y + r j • x) ⬝ₘ D.d (U j))) +
      (∑ j, ∑ k, a j * a k * (r j - r k)^2 * len (U j ⊓ U k)) / 2 := by
  rw [due, pay_bid, hi, one_mul, tax_bid, add_sub_add_comm, cross]
  congr 1
  rw [add_assoc, add_sub_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Paint.probe_add, Paint.probe_smul, Paint.mix_smul_right, P.mix_comm i y x]
  simp only [Paint.dot_add_left, Paint.dot_smul_left]
  cash

/-- Full probe checks. -/
structure ProbeChecks : Prop where
  finite : D.Finite
  symm : ∀ X Y, e X Y = e Y X
  pass {ι : Type} [Fintype ι] {U : ι → L} (hU : ∀ j, D.reg (U j))
    (i : P.I) (x) : D.Pass e U i x

end OAI.NumberTheory.BSD.Paints.MatrixDegree
