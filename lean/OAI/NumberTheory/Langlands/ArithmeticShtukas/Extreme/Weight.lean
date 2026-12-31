module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Assignment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Station
import Mathlib.Analysis.Complex.Circle

/-!
# Real weights and character products

Classification of character product limits along strong returns
by the reverse lex sign of the sum of the two real weights.
Sets of determinant weights and symmetry.
See Paper 5 `detec:weights`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

variable {I : Type*}

/-- Real weight of an assignment. -/
def weight (p : ℕ) (a : I → ℂˣ) : Weight I :=
  Weight.of fun i => Real.log ‖(a i : ℂ)‖ / Real.log p

section Rate

variable [Fintype I] (a b : I → ℂˣ)

/-- Rate for transport (a at q, b at p). -/
def rate (s : Station I) : ℂ :=
  char a (-s.l) * char b (-s.k)

lemma rate_ne_zero (s : Station I) : rate a b s ≠ 0 :=
  mul_ne_zero (char_ne_zero _ _) (char_ne_zero _ _)

private lemma log_char_neg {p : ℕ} (hp : 1 < p) (k : I → ℤ) :
    Real.log ‖char a (-k)‖ = -((weight p a).wt k * Real.log p) := by
  have hp' : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  unfold char Weight.wt
  rw [norm_prod, Real.log_prod, Finset.sum_mul, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_zpow, Real.log_zpow, Pi.neg_apply, Int.cast_neg, weight, Weight.get_of]
    field_simp
  · exact fun _ _ => norm_ne_zero_iff.mpr (zpow_ne_zero _ (Units.ne_zero _))

private lemma log_rate {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (s : Station I) :
    Real.log ‖rate a b s‖ =
      -((weight q a + weight p b).wt s.k * Real.log p)
        + ∑ i, (weight q a).get i * s.δ p q i := by
  rw [rate, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (char_ne_zero _ _))
    (norm_ne_zero_iff.mpr (char_ne_zero _ _)), log_char_neg a hq, log_char_neg b hp]
  simp only [Weight.wt, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Station.δ, Station.time, Weight.get_add]
  ring

variable [LinearOrder I] {X : Type*} {L : Filter X}

private lemma Rising.char_phase {k : X → I → ℤ} (h : Rising L k) :
    Tendsto (fun x => char a (-k x) / ‖char a (-k x)‖) L (𝓝 1) := by
  simp only [char, norm_prod, Complex.ofReal_prod, norm_zpow, Complex.ofReal_zpow,
    ← Finset.prod_div_distrib, ← div_zpow, Pi.neg_apply]
  have ht i : Tendsto (fun x => ((a i : ℂ) / ‖(a i : ℂ)‖) ^ (-k x i)) L (𝓝 1) := by
    let z : Circle := ⟨(a i : ℂ) / ‖(a i : ℂ)‖, by
      change dist _ (0 : ℂ) = 1
      simp⟩
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    have hp : Tendsto (fun x => z ^ (-k x i)) L (𝓝 1) := by
      simpa [zpow_neg] using ((h.echo i).power z).inv
    simpa only [Function.comp_def, Circle.coe_zpow, Circle.coe_one] using (hc.tendsto _).comp hp
  simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ fun i _ => ht i

namespace Returns

variable {a b : I → ℂˣ} {p q : ℕ} {s : X → Station I} (h : Returns p q L s)

include h

private lemma err (a : I → ℂˣ) :
    Tendsto (fun x => ∑ i, (weight q a).get i * (s x).δ p q i) L (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h.gap i).const_mul ((weight q a).get i)

lemma small (hw : 0 < weight q a + weight p b) :
    Tendsto (fun x => rate a b (s x)) L (𝓝 0) := by
  have H : Tendsto (fun x => Real.log ‖rate a b (s x)‖) L atBot := by
    have P : 0 < Real.log p := Real.log_pos (by exact_mod_cast h.lt_p)
    simp_rw [log_rate a b h.lt_p h.lt_q]
    exact (tendsto_neg_atTop_atBot.comp ((h.k.tall hw).atTop_mul_const P)).atBot_add (h.err a)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    ((Real.tendsto_exp_atBot.comp H).congr fun _ =>
      Real.exp_log (norm_pos_iff.mpr (rate_ne_zero _ _ _)))

lemma large (hw : weight q a + weight p b < 0) :
    Tendsto (fun x => (rate a b (s x))⁻¹) L (𝓝 0) := by
  have H : Tendsto (fun x => Real.log ‖rate a b (s x)‖) L atTop := by
    have P : 0 < Real.log p := Real.log_pos (by exact_mod_cast h.lt_p)
    simp_rw [log_rate a b h.lt_p h.lt_q]
    refine (((h.k.tall (neg_pos.mpr hw)).atTop_mul_const P).congr ?_).atTop_add (h.err a)
    intro x
    simp only [Weight.wt, Weight.get_neg, neg_mul, Finset.sum_neg_distrib]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  exact Tendsto.inv_tendsto_atTop ((Real.tendsto_exp_atTop.comp H).congr fun _ =>
    Real.exp_log (norm_pos_iff.mpr (rate_ne_zero _ _ _)))

lemma one (hw : weight q a + weight p b = 0) :
    Tendsto (fun x => rate a b (s x)) L (𝓝 1) := by
  have H : Tendsto (fun x => Real.log ‖rate a b (s x)‖) L (𝓝 0) := by
    simp_rw [log_rate a b h.lt_p h.lt_q, hw]
    simpa [Weight.wt] using h.err a
  have hn : Tendsto (fun x => ‖rate a b (s x)‖) L (𝓝 1) := by
    rw [← Real.exp_zero]
    exact H.rexp.congr fun _ => Real.exp_log (norm_pos_iff.mpr (rate_ne_zero _ _ _))
  have hp : Tendsto (fun x => rate a b (s x) / ‖rate a b (s x)‖) L (𝓝 1) := by
    simp only [rate, norm_mul, Complex.ofReal_mul, ← div_mul_div_comm]
    simpa using (h.l.char_phase a).mul (h.k.char_phase b)
  have := hp.mul (Complex.continuous_ofReal.tendsto _ |>.comp hn)
  rw [Complex.ofReal_one, one_mul] at this
  exact this.congr fun _ => div_mul_cancel₀ _ (by simp [rate_ne_zero])

end Returns
end Rate

section Determinant

variable {n : ℕ} {Emb : Type} (d : Lists n Emb) (rt : Emb → Fin n → ℂˣ) (p : ℕ)

/-- Greatest weight among all assignments. -/
def peak : Weight d.High := (pool d rt).sup' (pool_nonempty d rt) (weight p)

/-- Least weight among all assignments. -/
def pit : Weight d.High := (pool d rt).inf' (pool_nonempty d rt) (weight p)

variable {d rt p}

lemma peak_ge {a} (ha : a ∈ pool d rt) : weight p a ≤ peak d rt p :=
  Finset.le_sup' _ ha

lemma pit_le {a} (ha : a ∈ pool d rt) : pit d rt p ≤ weight p a :=
  Finset.inf'_le _ ha

lemma peak_attained : ∃ a ∈ pool d rt, peak d rt p = weight p a :=
  Finset.exists_mem_eq_sup' _ _

lemma pit_attained : ∃ a ∈ pool d rt, pit d rt p = weight p a :=
  Finset.exists_mem_eq_inf' _ _

/-- Opposite lists up to permutation in absolute values.
Applies to a form and its contragredient. -/
def Opposite (rt rt' : Emb → Fin n → ℂˣ) : Prop :=
  ∀ e, ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖(rt' e (σ i) : ℂ)‖ = ‖(rt e i : ℂ)‖⁻¹

variable {rt' : Emb → Fin n → ℂˣ}

lemma Opposite.symm (h : Opposite rt rt') : Opposite rt' rt := by
  intro e
  obtain ⟨σ, hσ⟩ := h e
  exact ⟨σ.symm, fun i => by simpa using congrArg Inv.inv (hσ (σ.symm i)).symm⟩

lemma Opposite.neg_weight (h : Opposite rt rt') {a} (ha : a ∈ pool d rt) :
    ∃ b ∈ pool d rt', weight p b = -weight p a := by
  obtain ⟨τ, rfl⟩ := (mem_pool ..).mp ha
  choose σ hσ using h
  let τ' j := σ (d.blocks.get j).factor * τ j
  refine ⟨d.assignment rt' τ', (mem_pool ..).mpr ⟨_, rfl⟩, Weight.ext _ _ fun i => ?_⟩
  simp only [Weight.get_neg, weight, Weight.get_of, Lists.assignment, τ',
    Equiv.Perm.mul_apply, Lists.root, Letter.root]
  split <;> simp [hσ, neg_div]

lemma Opposite.peak_eq (h : Opposite rt rt') : peak d rt' p = -pit d rt p := by
  apply le_antisymm
  · obtain ⟨a, ha, e⟩ := peak_attained (d := d) (rt := rt') (p := p)
    obtain ⟨b, hb, f⟩ := h.symm.neg_weight (p := p) ha
    rw [e]
    simpa [f] using neg_le_neg (pit_le (p := p) hb)
  · obtain ⟨a, ha, e⟩ := pit_attained (d := d) (rt := rt) (p := p)
    obtain ⟨b, hb, f⟩ := h.neg_weight (p := p) ha
    rw [e, ← f]
    exact peak_ge hb

end Determinant

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
