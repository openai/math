module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Jacobians

/-!
# Geometric expenses

Estimates for all flight factors needed for the certificate.
Moving-endpoint geometry comes as `Trip`.
Each factor is allowed cost 8 in lab air units.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
open Cal Glide H.Row Filter _root_.Topology Topology Common.TruncPath
open scoped Classical

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
    {b : Batch B t a} {T : Tile} (W : Lab b T)
    {Z : Slot}

abbrev far := W.rad⁻¹

lemma far_two : 2 ≤ W.far := by
  simp only [far,rad,Real.exp_neg,inv_inv]
  linarith [Real.add_one_le_exp W.heat,W.heat_one]

lemma far_one : 1 ≤ W.far := le_trans (by norm_num) W.far_two
lemma far_pos : 0 < W.far := zero_lt_one.trans_le W.far_one

private lemma cap_rate (j : ℕ) :
    Rate (fun i => W.far ^ (8 * T.q j i)) (8 * W.air j) := by
  have hl : Real.log W.far = W.heat := by simp [far,rad]
  have h := Rate.pow T j (pow_pos W.far_pos 8)
  rw [Real.log_pow,hl,mul_left_comm,mul_comm (T.d j),W.heat_d] at h
  simpa [pow_mul] using h

@[expose] def Light (d : ℕ → ℂ) : Prop := ∀ᶠ i in spine.u, ‖d i‖ ≤ 4*W.far

@[expose] def Clear (x : ℕ → Univ t.base) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in spine.u, W.S.Fans W.S.dyes W.rad C (x i)

structure Trip (x y : ℕ → Univ t.base) : Prop where
  left : W.Clear x
  right : W.Clear y
  sep : ∀ᶠ i in spine.u, 2*W.rad ≤ ‖distance x y i‖

variable {W} {x y : ℕ → Univ t.base} {u v : Univ t.base}

lemma Trip.ne (h : W.Trip x y) : ∀ᶠ i in spine.u, distance x y i ≠ 0 :=
  h.sep.mono fun _ he => norm_pos_iff.mp ((mul_pos (by norm_num) W.rad_pos).trans_le he)

lemma clear_of_tendsto (h : Dock W.rad u) (hx : Tendsto x spine.u (𝓝 u)) : W.Clear x := by
  obtain ⟨C,hC,h⟩ := ((eventually_ge_atTop 0).and
    (W.S.fans W.rad_pos h W.S.dyes_finite)).exists
  exact ⟨C,hC,hx.eventually h⟩

lemma trip_of_tendsto (h : Gap W.rad u v) (hx : Tendsto x spine.u (𝓝 u))
    (hy : Tendsto y spine.u (𝓝 v)) : W.Trip x y := by
  refine ⟨clear_of_tendsto h.src hx, clear_of_tendsto h.tgt hy, ?_⟩
  have h₁ : 2*W.rad < ‖spanY u v‖ := by linarith [h.sep,W.rad_pos]
  exact ((RS.Line.continuous_z.continuousAt.tendsto.comp hy).sub
    (RS.Line.continuous_z.continuousAt.tendsto.comp hx)).norm.eventually_const_le h₁

lemma Clear.coord (h : W.Clear x) :
    ∀ᶠ i in spine.u, ‖RS.Line.z (x i)‖ ≤ 2*W.far := by
  obtain ⟨_,_,h⟩ := h
  exact h.mono fun _ h => h.coord

lemma Clear.distance (h : W.Clear x) (k : W.Clear y) : W.Light (distance x y) := by
  filter_upwards [h.coord,k.coord] with i hi hj
  exact (norm_sub_le ..).trans (by linarith)

variable {j : ℕ} {M N : ℕ → ℕ}

private lemma cost_inflate (Z : Slot) {A E : Slot} {f : Op A E} {c : ℝ}
    (h : spine.Cost f c) : spine.Cost (f ⍟ (1 : Op Z Z)) c := by
  simpa using h.kron (Place.Cost.one (A:=Z))

lemma Light.shift {d} (h : W.Light d) (hm : Fits T j M) (hn : Fits T j N) :
    spine.Cost (shift M N d) (8 * W.air j) := by
  apply solo_cost hm hn (W.cap_rate _)
  have h4 : 4*W.far ≤ W.far^3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [W.far_two]) W.far_pos.le
  filter_upwards [h] with i hi
  intro (r : Fin (M i)) (s : Fin (N i))
  rw [Glide.shift,lane,Matrix.of_apply,norm_mul,Complex.norm_natCast,norm_pow]
  have hc : (s.val.choose r.val : ℝ) ≤ W.far ^ s.val :=
    (show (s.val.choose r.val : ℝ) ≤ 2 ^ s.val by exact_mod_cast Nat.choose_le_two_pow ..).trans
      (pow_le_pow_left₀ (by norm_num) W.far_two _)
  refine (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) (hi.trans h4) _)
    (by positivity) (pow_nonneg W.far_pos.le _)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ W.far_one (by have := hn i; omega)

lemma Light.slide (Z : Slot) {d} (h : W.Light d) (hm : Fits T j M) (hn : Fits T j N) :
    spine.Cost (slide Z M N d) (8 * W.air j) :=
  cost_inflate Z (h.shift hm hn)

variable {ρ : Castline W.S Z} (u : Tray ρ)

lemma Clear.enamel {F : Panel W.S Z} (h : W.Clear x) (hm : Fits T j M)
    (ht : ∀ i, Tint (ρ i) (F i)) :
    spine.Cost (enamel M F x) (8 * W.air j) := by
  obtain ⟨C,hC,h⟩ := h
  have hr := (Rate.const hC).free (W.cap_rate j)
  apply sparse_cost ρ hm hm hr
  filter_upwards [h] with i hi
  refine ⟨(ht i).sparse _ _, ?_⟩
  intro r s
  rw [Glide.enamel,glaze_apply]
  split
  · refine (hi.jet _ ((ht i).mem ..) _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ W.far_one ?_) hC)
    have hi := hm i
    have : r.1.val < M i := r.1.isLt
    omega
  rw [norm_zero]
  exact hr.nn _

private lemma cost_core (hm : Fits T j M) (hn : Fits T j N)
    (hx : W.Clear x) (hy : W.Clear y) :
    spine.Cost (u.core M N x y) (24 * W.air j) :=
  ((hy.enamel hm (F:=u.F) (ρ:=ρ) (fun i => tintF (u.clean i))).mm
    (((hx.distance hy).slide Z hm hn).mm (hx.enamel hn (F:=u.H) (ρ:=ρ)
      (fun i => tintH (u.clean i))))).mono (by linarith)

lemma Trip.hot (h : W.Trip x y) (j : ℕ) :
    spine.Cost (u.flight (T.q j) (T.q j) x y) (32 * W.air j) ∧
    spine.Cost (u.rewind (T.q j) x y) (32 * W.air j) := by
  have hn := fits_q T j
  exact ⟨(((h.right.distance h.left).slide Z hn hn).mm
    (cost_core u hn hn h.left h.right)).mono (by linarith),
    ((cost_core u hn hn h.right h.left).mm
      ((h.left.distance h.right).slide Z hn hn)).mono (by linarith)⟩

/-! ### Certificate factors -/

abbrev scale (W : Lab b T) := ((W.rad * W.rad : ℝ) : ℂ)

lemma scale_ne (W : Lab b T) : W.scale ≠ 0 := by
  unfold scale
  exact_mod_cast mul_ne_zero W.rad_pos.ne' W.rad_pos.ne'

private lemma zpow_norm {c : ℝ} {z : ℂ} (hc : 1 ≤ c)
    (hz : ‖z‖ ≤ c) (hz' : ‖z‖⁻¹ ≤ c)
    {m : ℤ} {q : ℕ} (hm : m.natAbs ≤ q) :
    ‖z ^ m‖ ≤ c ^ q := by
  apply le_trans _ (pow_le_pow_right₀ hc hm)
  rw [norm_zpow]
  cases m with
  | ofNat n => exact pow_le_pow_left₀ (norm_nonneg _) hz _
  | negSucc n =>
    rw [zpow_negSucc,← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hz' _

private def spin (M K : ℕ → ℕ) (s : ℂ) : Op (TrackSlot M) (TrackSlot M) :=
  fun i => wheel (M i) (K i) s

private lemma cost_spin {K} (hm : Fits T j M) (hk : Fits T j K) {s : ℂ}
    (hs : s = W.scale ∨ s = W.scale⁻¹) :
    spine.Cost (spin M K s) (8 * W.air j) := by
  have h2 := one_le_pow₀ W.far_one (n:=2)
  have he : ‖W.scale‖ = W.rad^2 := by
    rw [scale,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg W.rad_pos.le W.rad_pos.le),
      pow_two]
  have h1 : ‖W.scale‖ ≤ W.far^2 :=
    le_trans (he.trans_le (pow_le_one₀ W.rad_pos.le W.rad_le_one)) h2
  have h0 : ‖W.scale‖⁻¹ ≤ W.far^2 := by rw [he,← inv_pow]
  have h : ‖s‖ ≤ W.far^2 ∧ ‖s‖⁻¹ ≤ W.far^2 := by
    rcases hs with rfl|rfl
    · exact ⟨h1,h0⟩
    rw [norm_inv,inv_inv]; exact ⟨h0,h1⟩
  apply solo_cost hm hm (W.cap_rate j)
  apply Eventually.of_forall
  intro i (r : Fin (M i)) (t : Fin (M i))
  rw [spin,wheel,Matrix.diagonal_apply]
  split
  · apply le_trans (zpow_norm h2 h.1 h.2 (q:=2*T.q j i) (by
      unfold exponent; have hm := hm i; have hk := hk i; omega))
    rw [← pow_mul]; exact pow_le_pow_right₀ W.far_one (by omega)
  rw [norm_zero]; exact pow_nonneg W.far_pos.le _

private lemma breath_weight {d : ℂ} (hi : 2 * W.rad ≤ ‖d‖) (hj : ‖d‖ ≤ 4 * W.far)
    {e : ℤ} {q : ℕ} (he : e.natAbs ≤ q) :
    Breath W.rad ((W.far ^ 4)^q) (weight e d) := by
  have hf := W.far_one
  have hb : 5 * W.far ≤ W.far ^ 4 := by
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ W.far_pos.le
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) W.far_two 3)
  have hn (z) (hz : ‖z‖ ≤ W.rad) : W.rad ≤ ‖d+z‖ := by
    have h := norm_sub_le (d+z) z
    rw [add_sub_cancel_right] at h
    linarith
  refine ⟨fun z hz => (analyticAt_const.add analyticAt_id).zpow
    (norm_pos_iff.mp (W.rad_pos.trans_le (hn z hz))), fun z hz => ?_⟩
  refine zpow_norm (one_le_pow₀ hf) ((norm_add_le ..).trans ?_) ?_ he
  · linarith [W.rad_le_one]
  · exact (show ‖d+z‖⁻¹ ≤ W.far from inv_anti₀ W.rad_pos (hn z hz)).trans
      (by linarith)

private def pull (M : ℕ → ℕ) (e : ℕ → ℤ) (d : ℕ → ℂ) :
    Op (TrackSlot M) (TrackSlot M) :=
  fun i => toe (M i) (weight (e i) (d i))

private lemma cost_pull (hm : Fits T j M) (h : W.Trip x y)
    {e : ℕ → ℤ} (he : ∀ i, (e i).natAbs ≤ T.q j i) :
    spine.Cost (pull M e (distance x y)) (8 * W.air j) := by
  apply solo_cost hm hm (W.cap_rate j)
  filter_upwards [h.sep,h.left.distance h.right] with i hi hj
  intro (r : Fin (M i)) (s : Fin (M i))
  have hb := breath_weight hi hj (he i)
  rw [pull,toe,Matrix.of_apply,exponent,exponent]
  rcases le_or_gt s.val r.val with hrs | hrs
  · rw [← Nat.cast_sub hrs]
    refine (hb.cauchy W.rad_pos _).trans ?_
    change (W.far^4)^_ * W.far^_ ≤ _
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ W.far_one (by have := hm i; omega)
  · rw [Laurent.coeff_negative (hb.analytic 0 (by simpa using W.rad_pos.le)) (by omega),norm_zero]
    exact pow_nonneg W.far_pos.le _

lemma Trip.factors (h : W.Trip x y) (hm : Fits T j M) :
    ∃ (A : Op (T.Mode j) (T.Mode j))
      (B : Op (Cage Z M) (Cage Z (T.q j)))
      (C : Op (T.Mode j) (TrackSlot M)),
      spine.Cost A (24 * W.air j) ∧ spine.Tame B ∧ spine.Cost C (24 * W.air j) ∧
      (∀ i, B i = mid (u.P i) (M i) (T.q j i) (x i) (y i) W.scale) ∧
      (∀ᶠ i in spine.u,
        u.flight M (T.q j) x y i = ((C ⍟ 1) ◆ B ◆ (A ⍟ 1)) i) := by
  let N := T.q j
  let e i := (N i : ℤ)
  have hn : Fits T j N := fits_q T j
  have hz : Fits T j 0 := fun _ => Nat.zero_le _
  refine ⟨spin N N W.scale,
    ((spin M 0 W.scale ◆ pull M (-e) (distance x y)) ⍟ 1) ◆
      u.core M N x y ◆ (spin N N W.scale⁻¹ ⍟ 1),
    shift N M (distance y x) ◆ pull M e (distance x y) ◆ spin M 0 W.scale⁻¹,
    ?_,?_,?_, fun _ => rfl, ?_⟩
  · exact (cost_spin (W:=W) hn hn (.inl rfl)).mono (by linarith [W.air_pos j])
  · have a := cost_inflate Z ((cost_spin (W:=W) hm hz (.inl rfl)).mm
      (cost_pull hm h (e:=-e) (by simp [e,N])))
    have b := cost_inflate Z (cost_spin (W:=W) hn hn (.inr rfl))
    exact (a.mm ((cost_core u hm hn h.left h.right).mm b)).tame
  · exact (((h.right.distance h.left).shift hn hm).mm
      ((cost_pull hm h (e:=e) (by simp [e,N])).mm
        (cost_spin (W:=W) hm hz (.inr rfl)))).mono (by linarith)
  · exact h.ne.mono fun i hi => step_factor (u.P i) (M i) (N i) _ _ W.scale_ne hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
