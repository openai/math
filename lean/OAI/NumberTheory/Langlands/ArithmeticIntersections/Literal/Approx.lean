module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Existence
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial

/-!
# Approximation of sharpened scalar functions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open ArithmeticGeometry.Langlands

open Filter Topology

open Polynomial Study

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

private lemma shrink {x y : Cp p} (hy : ‖y‖ ≤ 1) (hd : dist x y ≤ 3/4) (k : ℕ) :
    dist (x ^ p ^ k) (y ^ p ^ k) ≤ (3/4) ^ (k+1) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, dist_eq_norm]
    let s : ℝ := (3/4) ^ (k+1)
    have sp : 0 ≤ s := by unfold s; positivity
    have ss : s ≤ 3/4 := by
      unfold s
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have so := ss.trans (show (3:ℝ)/4 ≤ 1 by norm_num)
    refine (PadicAlg.norm_pow_sub_le_max p (R := 1) sp so
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy)
      (by rwa [← dist_eq_norm, mul_one])).trans ?_
    rw [one_pow, mul_one, pow_succ']
    have hp := (Fact.out : p.Prime).two_le
    refine max_le ((pow_le_pow_of_le_one sp so hp).trans ?_)
      (mul_le_mul_of_nonneg_right ?_ sp)
    · rw [sq]; exact mul_le_mul_of_nonneg_right ss sp
    · exact (inv_anti₀ (by norm_num) (show (2 : ℝ) ≤ p by exact_mod_cast hp)).trans
        (by norm_num)

private def pe (P : Polynomial K[X]) (x : SheetDom A) := (baseEval P (A.z x)).eval (A.u x)

private lemma pe_bound {P : Polynomial K[X]} (h : PolyBound₂ P 1) (x : SheetDom A) :
    ‖pe P x‖ ≤ 1 := h.eval (star_z x) (star_u x)

private def Can (g : SheetDom A → Cp p) (ε : ℝ) :=
  ∀ᶠ N in atTop, ∀ L : Sheet A, L.N = N →
    ∃ f, L.Reg f ∧ (∀ᶠ E in stages p, L.Over E f) ∧ ∀ x, dist (f x) (g x) ≤ ε

private lemma can_pe {P : Polynomial K[X]} (h : PolyBound₂ P 1)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) : Can (A := A) (fun x => (pe P x).val n) ε := by
  have ht : Tendsto (fun k : ℕ => ((3:ℝ)/4)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  unfold Can
  filter_upwards [eventually_ge_atTop (n+m)] with N hn L he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ N by omega)
  obtain ⟨Q,hq,-⟩ := Bridge₂.lift L.N h
  refine ⟨fun x => (baseEval Q (L.z x)).eval (L.u x) ^ p ^ k,
    L.arena.pow (L.arena.reg_eval₂ Q L.reg_z L.reg_u) _, ?_, ?_⟩
  · filter_upwards [stages_poly₂ hq.alg] with E hE x hx
    exact E.pow_mem (eval_mem (coeff_baseEval_mem hE hx.1) hx.2) _
  · intro x
    rw [← Tilt.val_pow_p_pow _ k n, ← he]
    refine (shrink (val_one.mpr (pe_bound h x)) ?_ k).trans (hm _ (by omega)).le
    have bz : Bridge L.N (A.z x) (L.z x) := by rw [L.z_eq]; exact .val (star_z x)
    have be := (Bridge.val (star_u x)).eval (hq.base bz)
    refine Ultra.trans ?_ (be.dist.trans (by norm_num))
    have hb : PolyBound (baseEval Q (L.z x)) 1 := fun i => (hq.base bz i).norm'
    exact (hb.dist_eval (L.norm_u x) (val_one.mpr (star_u x))).trans
      (by rw [one_mul]; exact L.u_le x)

private def Rat (g : SheetDom A → K) : Prop :=
  ∃ (m : ℕ) (P Q : Polynomial K[X]), PolyBound₂ P 1 ∧ PolyBound₂ Q 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ ‖pe Q x‖ ∧ g x ^ p ^ m * pe Q x = pe P x

variable {a : Tilt p (Cp p) → Tilt p (Cp p)} {g : SheetDom A → Tilt p (Cp p)}

private lemma rat (h : A.Approx a) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SheetDom A → K, Rat g ∧ ∀ x : SheetDom A, dist (a x) (g x) ≤ ε := by
  obtain ⟨m,P,Q,g,c,hc,hg⟩ := h ε hε
  rw [ringExpChar.eq K p] at hg
  obtain ⟨b,hb,hp,hq⟩ := normalize_pair P Q
  refine ⟨fun x => g x, ⟨m, _, _, hp,hq, ‖b‖*c, by positivity, fun x => ?_⟩,
    fun x => (hg _ x.2).1⟩
  obtain ⟨-,he,hc⟩ := hg _ x.2
  rw [pe, pe, baseEval_scale, baseEval_scale, norm_mul, ← he]
  exact ⟨mul_le_mul_of_nonneg_left hc (norm_nonneg _), mul_left_comm ..⟩

private lemma rat_bound (h : Rat g) : ∃ M, 1 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨m,P,Q,hp,-,c,hc,hg⟩ := h
  refine ⟨max 1 (1/c), le_max_left .., fun x => ?_⟩
  rcases le_total ‖g x‖ 1 with hx|hx
  · exact hx.trans (le_max_left ..)
  obtain ⟨hb,he⟩ := hg x
  refine le_trans ?_ (le_max_right ..)
  rw [le_div_iff₀ hc]
  refine (mul_le_mul (le_self_pow₀ hx (pow_ne_zero m (Fact.out : p.Prime).ne_zero))
    hb hc.le (by positivity)).trans ?_
  rw [← norm_pow, ← norm_mul, he]
  exact pe_bound hp x

lemma approx_bound (h : A.Approx a) : ∃ M, 1 ≤ M ∧ ∀ x : SheetDom A, ‖a x‖ ≤ M := by
  obtain ⟨g,hg,hd⟩ := rat h zero_lt_one
  obtain ⟨M,hM,b⟩ := rat_bound hg
  exact ⟨M,hM,fun x => Ultra.via ((hd x).trans hM) (b x)⟩

private lemma can_rat (h : Rat g)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) : Can (fun x => (g x).val n) ε := by
  obtain ⟨B,hB,b⟩ := rat_bound h
  obtain ⟨m,P,Q,hp,hq,c,hc,hg⟩ := h
  let M := sheetScale p n B
  have hM : 1 ≤ M := by
    simpa using (scale_le (p := p) (N := n) zero_le_one (zero_le_one.trans hB)).mpr hB
  have pm := zero_lt_one.trans_le hM
  let d := sheetScale p (n+m) c
  have pd : 0 < d := Real.rpow_pos_of_pos hc _
  let δ := min (d/2) (ε*d/M)
  have pδ : 0 < δ := by unfold δ; positivity
  have sd : δ < d := (min_le_left ..).trans_lt (half_lt_self pd)
  have sm : M * δ ≤ ε * d := (le_div_iff₀' pm).mp (min_le_right ..)
  have hp' := can_pe (A := A) hp (n+m) pδ
  have hq' := can_pe (A := A) hq (n+m) pδ
  unfold Can at *
  filter_upwards [hp',hq'] with N hp₁ hq₁ L hL
  obtain ⟨f,hf,ef,df⟩ := hp₁ L hL
  obtain ⟨q,hq,eq,dq⟩ := hq₁ L hL
  have bq x : d ≤ ‖q x‖ := by
    have bd : d ≤ ‖(pe Q x).val (n+m)‖ := by
      rw [← sheetScale_val]
      exact (scale_le hc.le (norm_nonneg _)).mpr (hg x).1
    rwa [Ultra.norm_eq ((dq x).trans_lt (sd.trans_le bd))]
  refine ⟨_, L.arena.div hf hq pd bq, ?_, fun x => ?_⟩
  · filter_upwards [ef,eq] with E h1 h2 x hx
    exact E.div_mem (h1 hx) (h2 hx)
  · have bx : ‖(g x).val n‖ ≤ M := by
      rw [← sheetScale_val]
      exact (scale_le (norm_nonneg _) (zero_le_one.trans hB)).mpr (b x)
    have px := pd.trans_le (bq x)
    rw [dist_eq_norm, div_sub' (norm_pos_iff.mp px), norm_div, div_le_iff₀ px]
    refine le_trans ?_ (sm.trans (mul_le_mul_of_nonneg_left (bq x) hε.le))
    rw [mul_comm (q x), ← dist_eq_norm]
    refine Ultra.trans ((df x).trans (le_mul_of_one_le_left pδ.le hM)) ?_
    rw [← (hg x).2, Tilt.val_mul]
    simp only [Tilt.val_pow, Tilt.val_pow_p_pow]
    rw [dist_comm, dist_eq_norm, ← mul_sub]
    exact Ultra.mul bx (by simpa [dist_eq_norm] using dq x)

lemma sheet_approx (h : A.Approx a) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ L : Sheet A, L.N = N →
      ∃ f, L.Reg f ∧ (∀ᶠ E in stages p, L.Over E f) ∧ ∀ x, dist (f x) ((a x).val n) ≤ ε := by
  obtain ⟨M,hM,b⟩ := approx_bound h
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (Tilt.uniformContinuousOn_val (p := p) (A := Cp p) M n) ε hε
  obtain ⟨g,hg,dg⟩ := rat h (show 0 < min (δ/2) 1 by positivity)
  have := can_rat hg n hε
  unfold Can at this
  filter_upwards [this] with N hn L hL
  obtain ⟨f,hf,ef,df⟩ := hn L hL
  refine ⟨f,hf,ef,fun x => Ultra.trans (df x) ?_⟩
  have hx := (dist_comm ..).trans_le (dg x)
  have bg := Ultra.via (hx.trans ((min_le_right ..).trans hM)) (b x)
  exact (hd _ bg _ (b x) ((hx.trans (min_le_left ..)).trans_lt (half_lt_self hδ))).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
