module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Tools

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Frame

variable {k : ℕ} {f : Frame k} {S : Type} {p : Price ℚ S}

lemma Fits.loss {r : f.Row S} (h : f.Fits p r) (i : Fin k) :
    p.d (r (f.plus i)) (r (f.minus i)) ≤ 2 * f.M := by
  apply (h _ _).trans
  rw [f.cap_cost]
  norm_cast

lemma Fits.credit {r : f.Row S} (h : f.Fits p r) :
    f.catalyst p r ≤ f.credit := by
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h.loss i)).trans
  simp [Frame.credit]

lemma Fits.defect {r : f.Row S} (h : f.Fits p r) (i : Fin k) :
    2 * f.M - p.d (r (f.plus i)) (r (f.minus i)) ≤
      f.credit - f.catalyst p r := by
  have q := Finset.single_le_sum (fun j _ => sub_nonneg.mpr (h.loss j)) (Finset.mem_univ i)
  simpa [Finset.sum_sub_distrib, Frame.credit, catalyst] using q

lemma Pair.credit {r s} (h : f.Pair p r s) :
    f.catalyst p r + f.catalyst p s ≤ 2 * f.credit := by
  linarith [h.source.credit, h.target.credit]

variable [Laws] {r s : Fin f.m → f.Row S} (h : f.Chain p r s)

/-- Numerical conditions for chain control. -/
structure Costs (f : Frame k) (η : ℝ) : Prop where
  lamp (a) : (f.cap f.center (f.diode a) : ℝ) ≤ f.L
  splice : f.m * (f.splice : ℝ) ≤ 1
  length : 4 * (f.m : ℝ) ^ 3 ≤ f.L
  budget : 3 * (k : ℝ) ≤ η * f.m

omit [Laws] in
lemma Costs.splice_le {η} (c : Costs f η) : (f.splice : ℝ) ≤ 1 := by
  nlinarith [c.splice, show (1 : ℝ) ≤ f.m by exact_mod_cast f.m_pos]

omit [Laws] in
lemma prev {n : ℕ} (i : Fin n) :
    let j := (finRotate n).symm i
    (i.val = 0 ∧ j.val + 1 = n) ∨ j.val + 1 = i.val := by
  obtain _ | n := n
  · exact Fin.elim0 i
  intro j
  have t : j + 1 = i := by rw [← finRotate_apply]; exact (finRotate _).apply_symm_apply i
  rw [← t, Fin.val_add_one]
  split
  next e => rw [e]; exact .inl ⟨rfl, rfl⟩
  next => exact .inr rfl

include h

lemma Chain.short {η} (c : Costs f η) (a : f.Site) (i : Fin f.m) :
    p.d (r ⟨0, f.m_pos⟩ a) (s i a) ≤ 2 * f.m := by
  have step (n : ℕ) (hn : n < f.m) :
      p.d (r ⟨0, f.m_pos⟩ a) (s ⟨n, hn⟩ a) ≤ 2 * n + 1 := by
    induction n with
    | zero => simpa using (h.pair ⟨0, f.m_pos⟩).link a
    | succ n ih =>
      apply (d_rect p _ (s ⟨n, by omega⟩ a) (r ⟨n + 1, hn⟩ a) _).trans
      apply (add_le_add (add_le_add (ih _) ((h.step _ _ rfl a).trans c.splice_le))
        ((h.pair _).link a)).trans
      push_cast
      linarith
  exact (step i.val i.isLt).trans (by
    linarith [show (i.val : ℝ) + 1 ≤ f.m by exact_mod_cast i.isLt])

lemma Chain.prev_link {η} (c : Costs f η) (a : f.Site) (i : Fin f.m) :
    p.d (s ((finRotate _).symm i) a) (r i a) ≤ 1 ∧
    p.d (s ((finRotate _).symm i) a) (r i a) ≤
      (f.splice : ℝ) + (if i = ⟨0, f.m_pos⟩ then 1 else 0) := by
  rcases prev i with ⟨z, last⟩ | t
  · rw [ite_eq_left (Fin.ext z), d_comm]
    exact ⟨h.closing _ _ z last a, (h.closing _ _ z last a).trans
      (le_add_of_nonneg_left (by exact_mod_cast f.splice_pos.le))⟩
  · exact ⟨(h.step _ _ t a).trans c.splice_le,
      (h.step _ _ t a).trans (le_add_of_nonneg_right (by split <;> norm_num))⟩

/-- Average probe in a direction is only slightly above nominal (or below). Estimate each probe
via CAT quadruple inequality with the lamp in the first row as reference; the potential `V`
telescopes leaving an error small since `L` is large against `m`. -/
lemma Chain.probes {η} (c : Costs f η) (a : Axis k) :
    ∑ i, f.probe p (r i) (s i) a ≤ f.m * (f.L : ℝ) + 3 := by
  let ref := r ⟨0, f.m_pos⟩ (f.diode a)
  let X (i) := s i f.center
  let V i := p.d (X i) ref ^ 2
  let Y i := s i (f.diode a)
  let e := (finRotate f.m).symm
  let t i := p.d (X (e i)) (Y i)
  have m : (1 : ℝ) ≤ f.m := by exact_mod_cast f.m_pos
  have step (i) :
      2 * f.L * (t i - f.L) ≤ V (e i) - V i + 8 * (f.m : ℝ) ^ 2 := by
    have one : p.d (X (e i)) (X i) ≤ 2 := by
      apply (d_tri p _ (r i f.center) _).trans
      exact (add_le_add (h.prev_link c _ _).1 ((h.pair i).link _)).trans (by norm_num)
    have two : p.d (Y i) (X i) ≤ f.L := by
      rw [d_comm]; exact ((h.pair i).target _ _).trans (c.lamp a)
    have three : p.d (Y i) ref ≤ 2 * f.m := by rw [d_comm]; exact h.short c _ i
    unfold V t
    linear_combination d_quad p (X (e i)) (Y i) (X i) ref
      + pow_le_pow_left₀ (d_nn ..) one 2
      + pow_le_pow_left₀ (d_nn ..) two 2
      + pow_le_pow_left₀ (d_nn ..) three 2
      + sq_nonneg (p.d (X (e i)) (Y i) - f.L)
      + 4 * pow_le_pow_left₀ zero_le_one m 2
  have sum : ∑ i, t i ≤ f.m * (f.L : ℝ) + 1 := by
    have q := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, e.sum_comp, sub_self, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at q
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (f.L : ℝ) by have := f.L_pos; positivity)
    linear_combination q + 2 * c.length
  have path (i) :
      f.probe p (r i) (s i) a ≤
        ((f.splice : ℝ) + if i = ⟨0, f.m_pos⟩ then 1 else 0) + t i := by
    apply (d_tri p _ (X (e i)) _).trans
    rw [d_comm]; exact add_le_add (h.prev_link c _ i).2 le_rfl
  apply (Finset.sum_le_sum (fun i _ => path i)).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)]
  linarith [c.splice]

omit h

lemma Costs.valid {η} (c : Costs f η)
    (edge : ∀ {S : Type} (p : Price ℚ S) (r s : f.Row S), f.Pair p r s →
      ∃ a : Axis k,
        p.d (r f.center) (s f.center) + f.h * (f.catalyst p r + f.catalyst p s) ≤
          f.h * (2 * f.credit) - k * (f.L : ℝ) + k * f.probe p r s a + η) :
    f.Valid η where
  edge := edge
  chain p r s h a := by
    apply (add_le_add (mul_le_mul_of_nonneg_left (h.probes c a) (by positivity))
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_card_nsmul _ _ _ (fun i _ => (h.pair i).credit)) (by positivity))).trans
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have mp := f.m_pos
    field_simp
    linarith [c.budget]

end Frame
end OAI.NumberTheory.HeckeWeil.Flats.Euc
