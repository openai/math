module

public import OAI.ArithmeticGeometry.Langlands.Adic.AxTransport
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.Sen.AxAPI
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors
import OAI.ArithmeticGeometry.Langlands.Adic.AxMove

/-!
# Ax-annulus theorem

We compare tilt motions on annular functions approximately invariant
under a small-index Galois subgroup.

Here we discharge `AxTransport` from the following foundation API:

* FF `Theory` and `Theta`;
* FF `Estimates` (only the Teichmüller defect estimate);
* FF `Divisors` (only the θ-divisor and its Gauss norm);
* `Sen.AxAPI` (Ax approximation in Cp).
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

open FF FF.B

variable [Theory] {p : ℕ} [Fact p.Prime] {I : Region}
local notation "B₀" => Bt p (Cp p) I
local notation "C♭" => Tilt p (Cp p)

namespace Transport

variable [Theta] {M : IntermediateField ℚ_[p] (QpBar p)}
variable {δ : ℝ} {x : Bt p (Cp p) I}

def evalSharp (h : Edges I δ) : B₀ →ₐ[ℚ_[p]] Cp p :=
  (theta p _).comp (res p _ (Region.unit_le h.center))

variable (h : Edges I δ)

lemma eval_teich (a : C♭) (ha : ‖a‖ ≤ 1) :
    evalSharp h (teich p I a) = a.sharp := by
  rw [evalSharp, AlgHom.comp_apply, res_teich _ (fun _ => ha), theta_teich]

lemma eval_high {d} (hx : High 1 x d) : Deep p (evalSharp h x) d :=
  (norm_theta_le _).trans ((deep_circle_iff h.center).mpr hx)

lemma eval_galois (i : Gp p) (x : B₀) : evalSharp h (i • x) = i • evalSharp h x := by
  rw [evalSharp, AlgHom.comp_apply, res_smul, theta_smul]
  rfl

include h in
/-- One step via Ax: at the central point pick an approximate descent and lift
it Teichmüller-wise. Lift the (small) error separately. Then divide out ξ. -/
lemma split_center [Sen.AxAPI] [Divisors] {d k : ℝ} (hd : 0 ≤ d) (hk : d ≤ k - 2)
    (hx : High 1 x d) (hi : Quiet M x k) :
    ∃ (a c : C♭) (z : B₀), Defined M a.sharp ∧ Deep p a d ∧ Deep p c (k - 2) ∧
      x = xiP p _ I * z + (teich p I a + teich p I c) := by
  have hy := eval_high h hx
  have hy' (g : M.fixingSubgroup) : ‖g • evalSharp h x - evalSharp h x‖ ≤ pRad p k := by
    have := eval_high h (hi g.1 g.2)
    rw [map_sub, eval_galois] at this
    exact this
  obtain ⟨y, hy''⟩ := Sen.AxAPI.cp M (pRad_pos ..) hy'
  obtain ⟨a, ha⟩ := exists_sharp (algebraMap _ (Cp p) y)
  rw [← ha] at hy''
  have he : Deep p (evalSharp h x - a.sharp) (k - 2) := by
    rw [Deep, sub_eq_neg_add k, pRad_add, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      pRad_neg, pRad_nat, inv_pow, inv_inv]
    exact hy''
  have ha' : Deep p a d := by simpa [Deep] using hy.sub (he.mono hk)
  obtain ⟨c, hc⟩ := exists_sharp (evalSharp h x - a.sharp)
  have hc' : Deep p c (k - 2) := by rw [Deep, ← Tilt.norm_sharp, hc]; exact he
  have h0 : evalSharp h (x - (teich p I a + teich p I c)) = 0 := by
    rw [map_sub, map_add, eval_teich h _ (deep_zero_iff.mp (ha'.mono hd)),
      eval_teich h _ (deep_zero_iff.mp (hc'.mono (hd.trans hk))),
      hc, add_sub_cancel, sub_self]
  obtain ⟨z, hz⟩ := (xiP_dvd_iff h.center _).mpr h0
  exact ⟨a, c, z, ⟨y, ha.symm⟩, ha', hc', sub_eq_iff_eq_add.mp hz⟩

lemma xi_level [Divisors] {s : ℝ} (hs : s ∈ I) :
    Level s (xiP p (Cp p) I) (min s 1) := by
  rw [Level, gauss_xiP hs, ← pRad_one, ← pRad_mul, mul_one]
  exact ((pRad_strictAnti p).antitone.map_min).symm

omit [Theta] in
lemma xi_formula :
    xiP p (Cp p) I = teich p I (Tilt.pFlat p).val - p := by
  unfold xiP FF.pFlat
  congr 2

lemma split_bound [Divisors] {a c : C♭} {z : B₀} {d e s : ℝ} (hd : 0 ≤ d)
    (ha : Deep p a d) (hc : Deep p c d)
    (hz : x = xiP p _ I * z + (teich p I a + teich p I c))
    (hs : s ∈ I) (hx : High s x e) (hle : e ≤ s * d) :
    High s z (e - min s 1) := by
  have h1 := high_teich hs (fun _ => deep_zero_iff.mp (ha.mono hd)) ha
  have h2 := high_teich hs (fun _ => deep_zero_iff.mp (hc.mono hd)) hc
  rw [hz] at hx
  rw [← (xi_level hs).high_mul_iff]
  simpa using hx.sub ((h1.add h2).mono hle)

variable {ε : ℝ} {w : Tilt p (Cp p)}

def adjust (b : Bool) (w : C♭) : B₀ :=
  if b then teich p I w else p

include h in
/-- Estimates at edges (also for the next step, with adjusted normalization)
and center. -/
lemma split_bounds [Divisors] {a c : C♭} {z : B₀} {b : Bool}
    (ha : Deep p a (bump b δ / 2)) (hc : Deep p c (bump b δ / 2))
    (hz : x = xiP p _ I * z + (teich p I a + teich p I c))
    (hx : Bounds δ b x)
    (hw : Depth p w (1 - 2 * ε)) (he : 0 < ε) (he' : 4 * ε ≤ δ) :
    High 1 z (-1) ∧ Level 1 (adjust b w : B₀) (1 - bump b (2 * ε)) ∧
      Bounds δ (!b) (adjust b w * z) := by
  have hp := h.pos
  have hl := h.lt
  have hd0 : 0 ≤ bump b δ := by unfold bump; split <;> linarith
  have hd : 0 ≤ bump b δ / 2 := by positivity
  constructor
  · simpa using split_bound hd ha hc hz h.center ((hx.center h).mono hd)
      (by simpa using hd)
  have hL := split_bound hd ha hc hz h.lo
    (hx.lo.mono (show (1 - δ) * (bump b δ / 2) ≤ _ from
      (mul_le_of_le_one_left hd (by linarith)).trans (by linarith))) le_rfl
  have hR := split_bound hd ha hc hz h.hi hx.hi (by positivity)
  rw [min_eq_left (by linarith)] at hL
  rw [min_eq_right (by linarith)] at hR
  have hw0 : ‖w‖ ≤ 1 := deep_zero_iff.mp (hw.deep.mono (by linarith))
  cases b
  · refine ⟨by simpa [adjust, bump] using (level_p (s := 1) (p := p) (I := I)),
      (level_p.high.mul hL).mono ?_, (level_p.high.mul hR).mono (by norm_num)⟩
    simp [bump]
  · have lw (s : ℝ) (hs : s ∈ I) := level_teich hs (fun _ => hw0) hw
    refine ⟨by simpa [adjust, bump] using lw 1 h.center,
      ((lw _ h.lo).high.mul hL).mono ?_, ((lw _ h.hi).high.mul hR).mono ?_⟩
    · simp [bump]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - δ) (sub_nonneg.mpr he')]
    · linarith [mul_nonneg (by linarith : 0 ≤ 1 - δ) he.le]

include h in
lemma split_agree [Divisors] [Estimates] {a c : C♭} {z : B₀} {b : Bool}
    (he : 0 < ε) {k : ℕ}
    (hc0 : ‖c‖ ≤ 1) (hc : Deep p c ((k : ℝ) - 2))
    (hz : x = xiP p _ I * z + (teich p I a + teich p I c))
    (hz' : High 1 z (-1))
    (hw' : Level 1 (adjust b w : B₀) (1 - bump b (2 * ε)))
    (ha : Early M k a) (hp : Early M k (Tilt.pFlat p).val) (hw : Early M k w)
    {P : Duo p} (ht : P.Tracks M) {d : ℝ} (hd : d ≤ k - 2) :
    P.Agree x d ↔ P.Agree (adjust b w * z) (d - bump b (2 * ε)) := by
  have h1 := h.center
  have hr := ((ht.agree_teich h1 ha).mono (by linarith : d ≤ k)).add
    (Duo.agree_trivial h1 ((high_teich h1 (fun _ => hc0) hc).mono (by linarith)))
  have hξ : P.Agree (xiP p _ I) k := by
    rw [xi_formula]
    exact (ht.agree_teich h1 hp).sub Duo.agree_p
  have hm : P.Agree (adjust b w : B₀) k := by
    unfold adjust; split
    · exact ht.agree_teich h1 hw
    · exact Duo.agree_p
  rw [hz, hr.add_iff, hξ.mul_iff h1 (xi_level h1) hz' (by linarith),
    hm.mul_iff h1 hw' hz' (by unfold bump; split <;> linarith),
    min_self, sub_sub_sub_cancel_right]

omit [Theory] [Theta] in
private lemma exists_adjust (p : ℕ) [Fact p.Prime] (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 4 * ε ≤ δ ∧ ∃ (k : ℕ) (w : Tilt p (Cp p)),
      Depth p w (1 - 2 * ε) ∧
      ∀ M : IntermediateField ℚ_[p] (QpBar p), Defined M (w.sharp ^ p ^ k) := by
  have hp : 1 < (p : ℝ) := FF.one_lt_p p
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / δ) hp
  have hk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hk0 : (0 : ℝ) < p ^ k := pow_pos (by linarith) _
  obtain ⟨a, _, ha⟩ := tilt_root k (Tilt.pFlat p).2
  refine ⟨1 / (p : ℝ) ^ k / 2, by positivity, ?_, k, a ^ (p ^ k - 1), ?_, ?_⟩
  · rw [show 4 * (1 / (p : ℝ) ^ k / 2) = 2 / (p : ℝ) ^ k by ring, div_le_iff₀ hk0, mul_comm]
    exact ((div_lt_iff₀ hδ).mp hk).le
  · have h1 : Depth p (a ^ p ^ k) 1 := by
      rw [ha, Depth, pRad_one]
      exact Tilt.norm_pFlat p
    obtain ⟨d, hd⟩ := exists_depth p (show a ≠ 0 by
      intro h
      exact h1.ne_zero (by rw [h, zero_pow (by omega)]))
    rw [(hd.pow _).depth_iff, Nat.cast_sub hk1]
    have he := (hd.pow _).unique h1
    rw [Nat.cast_pow] at he ⊢
    have hd' : d = 1 / (p : ℝ) ^ k := (eq_div_iff hk0.ne').mpr (by rwa [mul_comm])
    rw [Nat.cast_one, sub_mul, he, hd']
    ring
  · intro M
    refine ⟨(p : M) ^ (p ^ k - 1), ?_⟩
    rw [map_pow, map_natCast, ← map_pow, pow_right_comm, ha, map_pow, Tilt.sharp_pFlat]

lemma steps [Sen.AxAPI] [Estimates] [Divisors] (p : ℕ) [Fact p.Prime] (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ ε cost, 0 < ε ∧ 2 * ε ≤ δ ∧ Steps p δ ε cost := by
  obtain ⟨ε, he, he', j, w, hw, hd⟩ := exists_adjust p hδ
  refine ⟨ε, j + 12, he, by linarith, ?_⟩
  intro I h n hn M m hM b x hx hi
  have hl := h.lt
  have hd0 : 0 ≤ bump b δ / 2 := by unfold bump; split <;> positivity
  have hd1 : bump b δ / 2 ≤ (4 : ℝ) * n - 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold bump
    split <;> linarith
  obtain ⟨a, c, z, ha0, ha, hc, hz⟩ := split_center h hd0 hd1 (hx.center h) hi
  obtain ⟨hz', hw', hbounds⟩ := split_bounds h ha (hc.mono hd1) hz hx hw he he'
  obtain ⟨M1, hl1, h1, he1⟩ := hM.early (deep_zero_iff.mp (ha.mono hd0)) ha0 (4 * n)
  obtain ⟨M2, hl2, h2, he2⟩ := h1.early (Tilt.pFlat p).2
    ⟨p, by rw [map_natCast, Tilt.sharp_pFlat]⟩ (4 * n)
  obtain ⟨M3, hl3, h3, hw3⟩ := h2.pull j (hd M2)
  obtain ⟨N, hl4, h4, he4⟩ := h3.early (deep_zero_iff.mp (hw.deep.mono (by linarith))) hw3 (4 * n)
  have hl2' := hl3.trans hl4
  have hl1' := hl2.trans hl2'
  refine ⟨N, _, hl1.trans hl1', h4.mono ?_, hbounds, ?_⟩
  · linarith [show j ≤ j * n from Nat.le_mul_of_pos_right _ hn]
  intro P ht d hle
  exact split_agree h he (deep_zero_iff.mp (hc.mono (hd0.trans hd1))) (by simpa)
    hz hz' hw' (he1.mono hl1') (he2.mono hl2') he4 ht (by simpa)

end Transport

public theorem axTransport [Theta] [Sen.AxAPI] [Estimates] [Divisors] : AxTransport :=
  Transport.of_steps Transport.steps

end OAI.ArithmeticGeometry.Langlands.Adic
