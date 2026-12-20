module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Gauges

/-!
# Local tuning for binary domination

For a unary test near a value, choose a large multiplier and a second
setting with reciprocal quaternion scale. This gives small weighted
pair gauge errors. Unary gauge is estimated directly from `Score`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C12.Gauges
open scoped Quaternion
open Set Topology Filter

variable {a : ℕ} {I : Type} [Fintype I] {Z : Type*} {s : Z → ℍ}
  {S : FrameSet a I} {g : Gauges S Z} {R : ℝ}

lemma Score.local_unary {σ} (h : g.Score s R σ)
    (ρ : Setting Z) (x : I → ℝ) (p : S.Fine) (k : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 p, ∀ J ⊆ U, g.Thick J →
      |k * g.unary ρ J x ^ 2 - k * σ (S.read (ρ.val s) p x) ^ 2| ≤ ε := by
  let v := S.read (ρ.val s) p x
  obtain ⟨δ,hδ,d⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun t : ℝ => k * t ^ 2) (σ v) from by fun_prop) ε hε
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, 0 < c ∧ R * c < δ := by
    refine ⟨δ / (|R| + 1), by positivity, ?_⟩
    rw [mul_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (lt_add_one _)) hδ
  have cont : Continuous (fun l => S.read (ρ.val s) l x) :=
    S.continuous_read continuous_const continuous_id continuous_const
  refine ⟨_, cont.continuousAt (Metric.closedBall_mem_nhds v hc), fun J sub hJ => ?_⟩
  have a := h.approx ρ hJ x v hc.le (fun l hl => by
    rw [← dist_eq_norm]
    exact sub hl)
  rw [← Real.dist_eq] at a ⊢
  exact (d (a.trans_lt hc')).le

private lemma large (R C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ 6 * (2 * n + 1) * (R * ((n:ℝ)⁻¹ * C)) ^ 2 ≤ ε := by
  let f (t : ℝ) := 6 * (2+t) * t * (R*C)^2
  have t : Tendsto (fun n : ℕ => f ((n:ℝ)⁻¹)) atTop (𝓝 0) := by
    have h : Continuous f := by unfold f; fun_prop
    have e := h.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [show f 0 = 0 by simp [f]] at e
    exact e
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop 2).and (t.eventually (ge_mem_nhds hε))).exists
  have : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  refine ⟨n,hn, le_trans (le_of_eq ?_) h⟩
  unfold f
  field_simp

private lemma local_pair_aux {X : Type*} [TopologicalSpace X]
    {f : X × X → ℝ} (hf : Continuous f) {p : X} {c : ℝ}
    (h : f (p,p) < c) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, f (x,y) ≤ c := by
  have m := hf.continuousAt (ge_mem_nhds h)
  rw [nhds_prod_eq] at m
  obtain ⟨U,hU,V,hV,d⟩ := mem_prod_iff.mp m
  exact ⟨U ∩ V, inter_mem hU hV, fun x hx y hy =>
    d (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩)⟩

private lemma FineBound.local_pair (h : g.FineBound s R)
    (ρ τ : Setting Z) (p : S.Fine) (x y : I → ℝ) {c : ℝ}
    (hc : ‖S.read (ρ.val s) p x + S.read (τ.val s) p y‖ < c) :
    ∃ U ∈ 𝓝 p, ∀ J ⊆ U, g.Thick J →
      g.pair ρ τ (J ×ˢ J) (x,y) ≤ R * c := by
  have cont : Continuous (fun u : S.Fine × S.Fine =>
      ‖S.read (ρ.val s) u.1 x + S.read (τ.val s) u.2 y‖) :=
    ((S.continuous_read continuous_const continuous_fst continuous_const).add
      (S.continuous_read continuous_const continuous_snd continuous_const)).norm
  obtain ⟨U,hU,d⟩ := local_pair_aux cont (p := p) hc
  exact ⟨U, hU, fun J sub hJ => h.bound ρ τ hJ hJ x y
    ((norm_nonneg _).trans hc.le) fun l hl k hk => d l (sub hl) k (sub hk)⟩

lemma FineBound.tune (h : g.FineBound s R) (hs : ∀ z, s z ≠ 0)
    (ρ : Setting Z) (x : I → ℝ) (p : S.Fine) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (τ : Setting Z) (b : ℝ), 2 ≤ n ∧ 6 * (2 * n + 1) * b ^ 2 ≤ ε ∧
      ∃ U ∈ 𝓝 p, ∀ J ⊆ U, g.Thick J →
        g.pair ρ τ (J ×ˢ J) (x, (-(n:ℝ)) • x) ≤ b ∧
        g.pair ρ τ (J ×ˢ J) (x, (-((n:ℝ)+1)) • x) ≤ b := by
  let v := S.read (ρ.val s) p x
  obtain ⟨n,hn,b⟩ := large R (‖v‖ + 1) hε
  have hp : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
  obtain ⟨τ,e⟩ : ∃ τ : Setting Z, τ.val s = (n:ℝ)⁻¹ • ρ.val s :=
    ⟨.hor (Units.mk0 _ (smul_ne_zero (inv_ne_zero hp.ne') (ρ.val_ne hs))), rfl⟩
  let c := (n:ℝ)⁻¹ * (‖v‖ + 1)
  have q : S.read (τ.val s) p ((-(n:ℝ)) • x) = -v := by
    rw [map_smul, e, S.read_smul, neg_smul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  obtain ⟨U,hU,u⟩ := h.local_pair ρ τ p x ((-(n:ℝ)) • x) (c := c) (by
    rw [q, show S.read (ρ.val s) p x = v from rfl, add_neg_cancel, norm_zero]
    unfold c; positivity)
  obtain ⟨V,hV,w⟩ := h.local_pair ρ τ p x ((-((n:ℝ)+1)) • x) (c := c) (by
    rw [show -((n:ℝ)+1) = -(n:ℝ)-1 by ring, sub_smul, map_sub, q, show S.read (ρ.val s) p x = v from rfl,
      ← add_sub_assoc, add_neg_cancel, zero_sub, one_smul, e, S.read_smul, norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) (inv_pos.mpr hp))
  exact ⟨n,τ,_,hn,b,U ∩ V, inter_mem hU hV, fun J sub hJ =>
    ⟨u J (sub.trans inter_subset_left) hJ, w J (sub.trans inter_subset_right) hJ⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C12.Gauges
