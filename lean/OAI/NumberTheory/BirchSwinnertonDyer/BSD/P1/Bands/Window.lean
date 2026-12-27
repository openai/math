module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Stream
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BandsDefs

/-!
# The calibrated windows

Scalar estimates for the two sorts of slots:
anchor (t=0, exact band, order 1);
moving (t large, tiny widening, amplitude at most 2).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open H
open Real (exp log)

structure Window where
  t : ℝ
  m : ℕ
  θ : ℝ
  small : θ ∈ Set.Icc (0:ℝ) (1/100)
  tiny : θ < exp (-5*t)
  pos : 0 < m
  size : m * exp (-t/2) ≤ 2
  profile : (t = 0 ∧ m = 1 ∧ θ = 0) ∨ 3 ≤ t

variable {K : Type} [Field K] [NumberField K]

namespace Window

def anchor : Window :=
  ⟨0, 1, 0, ⟨le_rfl, by norm_num⟩, Real.exp_pos _, Nat.one_pos, by norm_num,
    .inl ⟨rfl, rfl, rfl⟩⟩

variable (w : Window)

def amp := w.m * exp (-w.t/2)

lemma anchor_amp : anchor.amp = 1 := by simp [anchor, amp]

lemma nn : 0 ≤ w.t := by
  rcases w.profile with h|h
  · exact le_of_eq h.1.symm
  · linarith

lemma moving (ht : 0 < w.t) : 3 ≤ w.t :=
  w.profile.resolve_left (fun h => ht.ne' h.1)

lemma mpos : 0 < (w.m:ℝ) := Nat.cast_pos.mpr w.pos
lemma amp_pos : 0 < w.amp := mul_pos w.mpos (Real.exp_pos _)

lemma amp_le : w.amp ≤ 2 := w.size

def loss := if w.t = 0 then 0 else exp (-w.t)

def cost := max 1 w.t * w.amp^2

lemma cost_nn : 0 ≤ w.cost := mul_nonneg (by positivity) (sq_nonneg _)

lemma anchor_cost : anchor.cost = 1 := by norm_num [cost, anchor_amp, show anchor.t = 0 from rfl]

lemma later_cost (ht : 0 < w.t) : w.cost = w.t * w.amp^2 := by
  rw [cost, max_eq_right (by linarith only [w.moving ht])]

lemma m_eq : (w.m : ℝ) = w.amp * exp (w.t/2) := by
  rw [amp, mul_assoc, ← Real.exp_add]; simp [neg_div]

lemma sq_cost : w.amp^2 ≤ w.cost :=
  le_mul_of_one_le_left (sq_nonneg _) (le_max_left ..)

lemma pos_a : 0 < 1 - w.θ := by linarith only [w.small.2]
lemma pos_b : 0 < 3/2 + w.θ := by linarith only [w.small.1]

def band : Band :=
  ⟨exp w.t * (1-w.θ), exp w.t * (3/2+w.θ),
    mul_pos (Real.exp_pos _) w.pos_a,
    mul_lt_mul_of_pos_left (by linarith only [w.small.1]) (Real.exp_pos _)⟩

lemma a : exp w.t * (1/2) ≤ w.band.a :=
  mul_le_mul_of_nonneg_left (by linarith only [w.small.2]) (Real.exp_pos _).le

lemma b : w.band.b ≤ exp w.t * 2 :=
  mul_le_mul_of_nonneg_left (by linarith only [w.small.2]) (Real.exp_pos _).le

lemma anchor_a : anchor.band.a = 1 := by simp [anchor, band]
lemma anchor_b : anchor.band.b = 3/2 := by simp [anchor, band]

lemma sep (w' : Window) (h : w.t + 3 ≤ w'.t) : w.band.b ≤ w'.band.a := by
  calc
    _ ≤ exp w.t * 2 := w.b
    _ ≤ exp (w.t + 3) * (1/2) := by
      rw [Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    _ ≤ _ := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (by norm_num)).trans w'.a

variable (g : Gal(K/ℚ))

def slot : Slot K where
  band := w.band
  m := w.m
  color := g
  start := by
    rcases w.profile with h|h
    · simp [band, h.1, h.2.2]
    exact (by linarith only [h, Real.add_one_le_exp w.t] : 1 ≤ exp w.t * (1/2)).trans w.a
  width := by
    dsimp [band]
    rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [w.small.2]) (Real.exp_pos _).le
  pos := w.pos

lemma test : (w.slot g).test = w.amp • unitBand w.θ w.t g := by
  funext g' x
  have mem : exp x ∈ w.band.range ↔ x-w.t ∈ bandSet w.θ := by
    rw [bandSet, Set.mem_Ioo, Real.log_lt_iff_lt_exp w.pos_a, Real.lt_log_iff_exp_lt w.pos_b,
      Real.exp_sub, lt_div_iff₀' (Real.exp_pos _), div_lt_iff₀' (Real.exp_pos _)]
    rfl
  simp only [Slot.test, Slot.part, slot, unitBand, Pi.smul_apply, smul_eq_mul]
  by_cases e : g' = g
  · subst g'
    rw [Set.indicator_of_mem (Set.mem_singleton _)]
    by_cases m : x-w.t ∈ bandSet w.θ
    · rw [Set.indicator_of_mem m, _root_.ite_eq_left ⟨rfl, mem.mpr m⟩, amp, mul_assoc, ← Real.exp_add]
      ring_nf
    · rw [Set.indicator_of_notMem m, _root_.ite_eq_right (fun h => m (mem.mp h.2))]; simp
  · simp [e]

lemma anchor_μ : (anchor.slot g).μ = 1/3 := by
  simp only [Slot.μ, slot, Band.mass, anchor_a, anchor_b]
  norm_num [anchor]

lemma ell : (w.slot g).ell ≤ w.m := by
  apply mul_le_of_le_one_right w.mpos.le
  refine (Real.log_le_sub_one_of_pos (div_pos w.band.pos_b w.band.pos)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ w.band.pos, one_add_one_eq_two]
  exact (w.slot g).width

lemma μ : (w.slot g).μ ≤ 2 * w.amp * exp (-w.t/2) := calc
  _ ≤ w.m * (1 / w.band.a) :=
    mul_le_mul_of_nonneg_left (by
      dsimp [slot, Band.mass]
      linarith only [one_div_pos.mpr w.band.pos_b]) w.mpos.le
  _ ≤ w.m * (exp w.t * (1/2))⁻¹ :=
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) w.a |>.trans_eq
      (one_div _)) w.mpos.le
  _ = _ := by
    rw [amp, mul_assoc 2, mul_assoc (w.m:ℝ) (exp _), ← Real.exp_add,
      show -w.t/2 + -w.t/2 = -w.t by ring, Real.exp_neg]
    ring

lemma mμ_sq : w.m * (w.slot g).μ ≤ 2 * w.amp^2 :=
  (mul_le_mul_of_nonneg_left (w.μ g) w.mpos.le).trans (le_of_eq (by rw [amp]; ring))

lemma l2 : w.m * ((w.slot g).μ / dg K) ≤ 2 * w.cost := by
  rw [← mul_div_assoc]
  exact (div_le_self (mul_pos w.mpos (w.slot g).μ_pos).le one_le_dg).trans
    ((w.mμ_sq g).trans (mul_le_mul_of_nonneg_left w.sq_cost (by norm_num)))

lemma μ_decay : (w.slot g).μ ≤ 4 * exp (-w.t/2) :=
  (w.μ g).trans (mul_le_mul_of_nonneg_right (by linarith only [w.amp_le]) (Real.exp_pos _).le)

private lemma extra {z t} (hz : 0 < z) (h : z ≤ exp t * 2) : log z ≤ t + 1 := by
  refine (Real.log_le_log hz h).trans ?_
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_exp]
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma error {c : ℝ} (hc : c * dg K ≤ 8) (ht : 0 < w.t) :
    (w.slot g).error w.t c w.loss ≤ 80 * exp (-w.t/3) := by
  have le : c ≤ 8 := (mul_le_mul_iff_left₀ (dg_pos (K := K))).mp
    (hc.trans (le_mul_of_one_le_right (by norm_num) one_le_dg))
  have le' : c - (w.slot g).μ / dg K ≤ 8 :=
    (sub_le_self _ (div_nonneg (w.slot g).μ_pos.le dg_pos.le)).trans le
  have stretch : (w.slot g).μ * (2*w.t) ≤ 48 * exp (-w.t/3) := by
    calc
      _ ≤ (4 * exp (-w.t/2)) * (12 * exp (w.t/6)) :=
        mul_le_mul (w.μ_decay g) (by linarith only [Real.add_one_le_exp (w.t/6)])
          (by positivity) (by positivity)
      _ = _ := by rw [show -w.t/3 = -w.t/2 + w.t/6 by ring, Real.exp_add]; ring
  have loss' : exp (-w.t) ≤ exp (-w.t/3) := by gcongr; linarith
  have f : 3 * exp (-2*w.t) ≤ 3 * exp (-w.t/3) := by gcongr; linarith
  rw [Slot.error, friction, loss, _root_.ite_eq_right ht.ne', _root_.ite_eq_right ht.ne']
  linear_combination (mul_le_mul le' loss' (by positivity) (by norm_num))
    + stretch + (mul_le_mul hc f (by positivity) (by norm_num))

private lemma log_b (ht : 0 < w.t) : log (w.slot g).band.b ≤ 2 * w.t :=
  (extra w.band.pos_b w.b).trans (by linarith only [w.moving ht])

lemma pay (ht : 1536 * dg K ≤ w.t) :
    2 * w.m * exp (-w.t) * log (w.slot g).band.b ≤ (1/3) / dg K := by
  have d : 0 < dg K := dg_pos
  have tp : 0 < w.t := by linarith only [d, ht]
  calc
    _ ≤ 2 * w.m * exp (-w.t) * (2 * w.t) := by
      gcongr; exact w.log_b g tp
    _ = (2 * w.amp) * exp (-w.t/2) * (2 * w.t) := by
      rw [amp, show exp (-w.t) = exp (-w.t/2) * exp (-w.t/2) by
        rw [← Real.exp_add, add_halves]]
      ring
    _ ≤ (2 * 2) * exp (-w.t/2) * (2 * w.t) := by gcongr; exact w.amp_le
    _ ≤ _ := by
      rw [neg_div, Real.exp_neg]
      field_simp
      rw [show w.t/2 = w.t/4 + w.t/4 by ring, Real.exp_add]
      apply le_trans _ (mul_self_le_mul_self (by positivity) (Real.add_one_le_exp (w.t/4)))
      nlinarith only [tp, ht]

/-- Exact shape. -/
def narrow : Window where
  t := w.t
  m := w.m
  θ := 0
  small := ⟨le_rfl, by norm_num⟩
  tiny := Real.exp_pos _
  pos := w.pos
  size := w.size
  profile := w.profile.imp_left (fun h => ⟨h.1, h.2.1, rfl⟩)

lemma narrow_amp : w.narrow.amp = w.amp := rfl

lemma narrow_test : (w.narrow.slot g).test ≤ (w.slot g).test := by
  have a : w.band.a ≤ w.narrow.band.a :=
    mul_le_mul_of_nonneg_left (sub_le_sub le_rfl w.small.1) (Real.exp_pos _).le
  have b : w.narrow.band.b ≤ w.band.b :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl w.small.1) (Real.exp_pos _).le
  intro g' x
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Nat.cast_le, Slot.part]
  split
  next h =>
    rw [Slot.part, _root_.ite_eq_left ⟨h.1, a.trans_lt h.2.1, h.2.2.trans_le b⟩]
    exact le_rfl
  exact Nat.zero_le _

lemma len : w.band.len = log ((3/2+w.θ)/(1-w.θ)) := by
  unfold Band.len; dsimp [band]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

lemma narrow_ell :
    (w.slot g).ell - (w.narrow.slot g).ell ≤ w.m * (2 * w.θ) := by
  have h : w.band.len - w.narrow.band.len ≤ 2*w.θ := by
    have a := w.pos_a
    have b := w.pos_b
    rw [len, len, show w.narrow.θ = 0 from rfl, add_zero, sub_zero, div_one,
      ← Real.log_div (by positivity) (by norm_num)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    nlinarith only [w.small.1, mul_nonneg w.small.1 (sub_nonneg.mpr w.small.2)]
  simpa only [mul_sub] using! mul_le_mul_of_nonneg_left h w.mpos.le

private lemma shrink {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    1/a - 1/b ≤ log b - log a := by
  have ap := zero_lt_one.trans_le ha
  have bp := ap.trans_le hb
  calc
    _ = (1 - a/b)/a := by field_simp
    _ ≤ 1 - a/b := div_le_self (sub_nonneg.mpr ((div_le_one bp).mpr hb)) ha
    _ ≤ _ := by
      have := Real.log_le_sub_one_of_pos (div_pos ap bp)
      rw [Real.log_div ap.ne' bp.ne'] at this
      linarith only [this]

lemma narrow_μ : (w.slot g).μ - (w.narrow.slot g).μ ≤ w.m * (2 * w.θ) := by
  refine le_trans ?_ (w.narrow_ell g)
  have ha : w.band.a ≤ w.narrow.band.a :=
    mul_le_mul_of_nonneg_left (sub_le_sub le_rfl w.small.1) (Real.exp_pos _).le
  have hb : w.narrow.band.b ≤ w.band.b :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl w.small.1) (Real.exp_pos _).le
  suffices h : w.band.mass - w.narrow.band.mass ≤ w.band.len - w.narrow.band.len by
    simpa only [mul_sub] using! mul_le_mul_of_nonneg_left h w.mpos.le
  unfold Band.mass Band.len
  have h : 1 ≤ w.band.a := (w.slot g).start
  rw [Real.log_div w.band.pos_b.ne' w.band.pos.ne',
    Real.log_div w.narrow.band.pos_b.ne' w.narrow.band.pos.ne']
  linarith only [shrink h ha, shrink ((h.trans ha).trans w.narrow.band.lt.le) hb]

end Window
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
