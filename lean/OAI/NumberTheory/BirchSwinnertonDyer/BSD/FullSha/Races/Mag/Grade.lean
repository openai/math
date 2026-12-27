module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

/-!
Magnitude = a positive constant times a power-log monomial.

Math layer for the `races` tactic. Operations on magnitudes, and
"gates" (facts holding eventually) for comparing magnitudes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

@[expose] public section
noncomputable section

open Filter Real
namespace Mag

abbrev Grade := Lex (ℝ × ℝ)
def pair (f l : ℝ) : Grade := toLex (f, l)
def fast (g : Grade) : ℝ := (ofLex g).1
def slow (g : Grade) : ℝ := (ofLex g).2


def plus (g h : Grade) := pair (fast g + fast h) (slow g + slow h)
def scale (g : Grade) (x : ℝ) := pair (fast g * x) (slow g * x)

structure Amp where
  val : ℝ
  pos : 0 < val

namespace Amp

def exactOf (x : ℝ) : Amp := ⟨if 0 < x then x else 1, by split <;> simp_all⟩

def one : Amp := ⟨1, one_pos⟩
def double (a : Amp) : Amp := ⟨a.val + a.val, add_pos a.pos a.pos⟩
def half (a : Amp) : Amp := ⟨a.val / 2, half_pos a.pos⟩
def mul (a b : Amp) : Amp := ⟨a.val * b.val, mul_pos a.pos b.pos⟩
def pow (a : Amp) (x : ℝ) : Amp := ⟨a.val ^ x, rpow_pos_of_pos a.pos x⟩

def leChoice (g : Grade) (a : Amp) (h : Grade) (b : Amp) :=
  g < h ∨ g = h ∧ a.val ≤ b.val

open Classical in
def lower (g : Grade) (a : Amp) (h : Grade) (b : Amp) :=
  if leChoice g a h b then a else b

open Classical in
def upper (g : Grade) (a : Amp) (h : Grade) (b : Amp) :=
  if leChoice g a h b then b else a

end Amp


variable {k : Knob}

def mag (s : Stage k) (g : Grade) (a : Amp) :=
  a.val * s.P ^ fast g * log s.P ^ slow g

lemma pos (s : Stage k) (g : Grade) (a : Amp) : 0 < mag s g a :=
  mul_pos (mul_pos a.pos (rpow_pos_of_pos s.P_pos _)) (rpow_pos_of_pos s.log_P_pos _)

/-! Exact formulas and primitives. -/

private lemma mag_const (s : Stage k) (a : Amp) :
    mag s (pair 0 0) a = a.val := by
  simp [mag, pair, fast, slow]

lemma const_hi (s : Stage k) (x : ℝ) :
    x ≤ mag s (pair 0 0) (Amp.exactOf x) := by
  rw [mag_const, Amp.exactOf]
  dsimp
  split
  · exact le_rfl
  · exact (not_lt.mp ‹_›).trans zero_le_one

lemma const_lo (s : Stage k) (x : ℝ) (hx : 0 < x) :
    -x ≤ -mag s (pair 0 0) (Amp.exactOf x) := by
  simp [mag_const, Amp.exactOf, hx]

lemma exact_one (s : Stage k) :
    (1:ℝ) = mag s (pair 0 0) Amp.one := by rw [mag_const]; rfl

lemma exact_P (s : Stage k) :
    s.P = mag s (pair 1 0) Amp.one := by
  simp [mag, pair, fast, slow, Amp.one]

lemma mag_log (s : Stage k) (a : Amp) :
    mag s (pair 0 1) a = a.val * log s.P := by
  simp [mag, pair, fast, slow]

lemma exact_log (s : Stage k) :
    log s.P = mag s (pair 0 1) Amp.one := by
  simp [mag_log, Amp.one]


lemma double_mag (s : Stage k) (g : Grade) (a : Amp) :
    mag s g a + mag s g a = mag s g a.double := by
  simp only [mag, Amp.double]
  ring

lemma half_mag (s : Stage k) (g : Grade) (a : Amp) :
    mag s g a / 2 = mag s g a.half := by
  simp only [mag, Amp.half]
  ring

lemma mul_mag (s : Stage k) (g : Grade) (a : Amp) (h : Grade) (b : Amp)
    (i : Grade) (e : plus g h = i) :
    mag s g a * mag s h b = mag s i (a.mul b) := by
  subst i
  simp only [mag, plus, fast, slow, Amp.mul, pair, ofLex_toLex,
    rpow_add s.P_pos, rpow_add s.log_P_pos]
  ring

lemma pow_mag (s : Stage k) (g : Grade) (a : Amp) (x : ℝ)
    (i : Grade) (e : scale g x = i) :
    mag s g a ^ x = mag s i (a.pow x) := by
  subst i
  rw [mag, mul_rpow (mul_nonneg a.pos.le (rpow_nonneg s.P_pos.le _))
    (rpow_nonneg s.log_P_pos.le _), mul_rpow a.pos.le (rpow_nonneg s.P_pos.le _),
    ← rpow_mul s.P_pos.le, ← rpow_mul s.log_P_pos.le]
  rfl

lemma logarithm (s : Stage k) (g : Grade) (a : Amp) :
    log (mag s g a) =
      log a.val + fast g * log s.P + slow g * log (log s.P) := by
  have p := rpow_pos_of_pos s.P_pos (fast g)
  rw [mag, log_mul (mul_pos a.pos p).ne' (rpow_pos_of_pos s.log_P_pos _).ne',
    log_mul a.pos.ne' p.ne', log_rpow s.P_pos, log_rpow s.log_P_pos]


/-! Asymptotics. -/

lemma fast_limit (k : Knob) (g : Grade) (a : Amp) :
    Tendsto (fun s => log (mag s g a) / log s.P) k.life (nhds (fast g)) := by
  have l₁ := k.tendsto_log_P.const_div_atTop (log a.val)
  have l₂ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    k.tendsto_log_P).const_mul (slow g)
  have l := (l₁.add_const (fast g)).add l₂
  rw [zero_add, mul_zero, add_zero] at l
  refine l.congr fun s => ?_
  dsimp
  rw [logarithm, add_div, add_div, mul_div_cancel_right₀ _ s.log_P_pos.ne', mul_div_assoc]

lemma dominates (k : Knob) (g : Grade) (a : Amp) (h : Grade) (b : Amp)
    (lt : g < h) : ∀ᶠ s in k.life, mag s g a < mag s h b := by
  rcases Prod.Lex.lt_iff.mp lt with t | ⟨t,w⟩
  · filter_upwards [(fast_limit k g a).eventually_lt (fast_limit k h b) t] with s hs
    exact (log_lt_log_iff (pos ..) (pos ..)).mp
      ((div_lt_div_iff_of_pos_right s.log_P_pos).mp hs)
  · change fast g = fast h at t
    change slow g < slow h at w
    filter_upwards [(tendsto_log_atTop.comp k.tendsto_log_P).eventually
      (eventually_gt_atTop ((log a.val - log b.val)/(slow h - slow g)))] with s hs
    have := (div_lt_iff₀ (sub_pos.mpr w)).mp hs
    dsimp at this
    rw [← log_lt_log_iff (pos ..) (pos ..), logarithm, logarithm, t]
    linarith only [this]


/-! Gates. These can be bundled by conjunction for a single `abig` request. -/

structure Gate (k : Knob) where
  ok : Stage k → Prop
  valid : ∀ᶠ s in k.life, ok s

namespace Gate

def both (x y : Gate k) : Gate k :=
  ⟨fun s => x.ok s ∧ y.ok s, x.valid.and y.valid⟩

lemma left (s : Stage k) (x y : Gate k) (h : (both x y).ok s) : x.ok s := h.1

lemma right (s : Stage k) (x y : Gate k) (h : (both x y).ok s) : y.ok s := h.2

def strict (k : Knob) (g : Grade) (a : Amp) (h : Grade) (b : Amp) : Gate k where
  ok s := g < h → mag s g a < mag s h b
  valid := by
    by_cases t : g < h
    · exact (dominates k g a h b t).mono fun _ w _ => w
    · exact .of_forall fun _ w => (t w).elim

def cmp (k : Knob) (g : Grade) (a : Amp) (h : Grade) (b : Amp) :=
  both (strict k g a h b) (strict k h b g a)

end Gate

lemma strict (s : Stage k) (g : Grade) (a : Amp) (h : Grade) (b : Amp)
    (gate : (Gate.cmp k g a h b).ok s) (t : g < h) :
    mag s g a < mag s h b := gate.1 t


private lemma le_choice (s : Stage k) (g : Grade) (a : Amp) (h : Grade) (b : Amp)
    (gate : (Gate.strict k g a h b).ok s) (t : Amp.leChoice g a h b) :
    g ≤ h ∧ mag s g a ≤ mag s h b := by
  rcases t with lt | ⟨rfl,w⟩
  · exact ⟨lt.le, (gate lt).le⟩
  · exact ⟨le_rfl, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right w (rpow_nonneg s.P_pos.le _))
      (rpow_nonneg s.log_P_pos.le _)⟩

private lemma min_max_mag (s : Stage k) (g : Grade) (a : Amp) (h : Grade) (b : Amp)
    (gate : (Gate.cmp k g a h b).ok s) :
    min (mag s g a) (mag s h b) = mag s (min g h) (Amp.lower g a h b) ∧
    max (mag s g a) (mag s h b) = mag s (max g h) (Amp.upper g a h b) := by
  unfold Amp.lower Amp.upper
  split
  · obtain ⟨t,w⟩ := le_choice _ _ _ _ _ gate.1 ‹_›
    rw [min_eq_left w, min_eq_left t, max_eq_right w, max_eq_right t]
    exact ⟨rfl,rfl⟩
  · rename_i hn
    have hy : Amp.leChoice h b g a := by
      rcases lt_trichotomy h g with l | rfl | l
      · exact .inl l
      · exact .inr ⟨rfl, (lt_of_not_ge fun f => hn (.inr ⟨rfl,f⟩)).le⟩
      · exact (hn (.inl l)).elim
    obtain ⟨t,w⟩ := le_choice _ _ _ _ _ gate.2 hy
    simp [t,w]


lemma min_mag (s : Stage k) (g : Grade) (a : Amp) (h : Grade) (b : Amp)
    (gate : (Gate.cmp k g a h b).ok s) (i : Grade) (e : min g h = i) :
    min (mag s g a) (mag s h b) = mag s i (Amp.lower g a h b) := by
  subst i; exact (min_max_mag _ _ _ _ _ gate).1

lemma max_mag (s : Stage k) (g : Grade) (a : Amp) (h : Grade) (b : Amp)
    (gate : (Gate.cmp k g a h b).ok s) (i : Grade) (e : max g h = i) :
    max (mag s g a) (mag s h b) = mag s i (Amp.upper g a h b) := by
  subst i; exact (min_max_mag _ _ _ _ _ gate).2

def soft (g : Grade) : Amp :=
  ⟨|fast g| + 1, by positivity⟩

def sharp (g : Grade) : Amp :=
  Amp.exactOf (|fast g| / 2)

-- Log upper/lower formulas; single event.
def Gate.logs (k : Knob) (g : Grade) (a : Amp) : Gate k where
  ok s :=
    log (mag s g a) ≤ mag s (pair 0 1) (soft g) ∧
    -log (mag s g a) ≤ mag s (pair 0 1) (soft g) ∧
    (fast g < 0 → log (mag s g a) ≤ -mag s (pair 0 1) (sharp g)) ∧
    (0 < fast g → -log (mag s g a) ≤ -mag s (pair 0 1) (sharp g))
  valid := by
    simp only [mag_log, ← neg_mul]
    have lim := fast_limit k g a
    rw [eventually_and, eventually_and, eventually_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : fast g < (soft g).val := (le_abs_self _).trans_lt (lt_add_one _)
      filter_upwards [lim.eventually (gt_mem_nhds h)] with s hs
      exact ((div_lt_iff₀ s.log_P_pos).mp hs).le
    · have h : -fast g < (soft g).val := (neg_le_abs _).trans_lt (lt_add_one _)
      filter_upwards [lim.neg.eventually (gt_mem_nhds h)] with s hs
      refine ((div_lt_iff₀ s.log_P_pos).mp ?_).le
      rw [neg_div]; exact hs
    · by_cases t : fast g < 0
      · have h : fast g < -(sharp g).val := by
          have p := half_pos (neg_pos.mpr t)
          simp [sharp, Amp.exactOf, abs_of_neg t, p]
          linarith
        filter_upwards [lim.eventually (gt_mem_nhds h)] with s hs _
        exact ((div_lt_iff₀ s.log_P_pos).mp hs).le
      · exact .of_forall fun _ w => (t w).elim
    · by_cases t : 0 < fast g
      · have h : -fast g < -(sharp g).val := by
          have p := half_pos t
          simp [sharp, Amp.exactOf, abs_of_pos t, p]
          linarith
        filter_upwards [lim.neg.eventually (gt_mem_nhds h)] with s hs _
        refine ((div_lt_iff₀ s.log_P_pos).mp ?_).le
        rw [neg_div]; exact hs
      · exact .of_forall fun _ w => (t w).elim

lemma log_upper (s : Stage k) (g : Grade) (a : Amp) (gate : (Gate.logs k g a).ok s)
    (x : ℝ) (nn : 0 ≤ x) (h : x ≤ mag s g a) :
    log x ≤ mag s (pair 0 1) (soft g) := by
  rcases nn.eq_or_lt with rfl | p
  · rw [log_zero]; exact (pos ..).le
  · exact (log_le_log p h).trans gate.1

lemma log_upper_sharp (s : Stage k) (g : Grade) (a : Amp) (gate : (Gate.logs k g a).ok s)
    (t : fast g < 0) (x : ℝ) (p : 0 < x) (h : x ≤ mag s g a) :
    log x ≤ -mag s (pair 0 1) (sharp g) :=
  (log_le_log p h).trans (gate.2.2.1 t)

lemma log_lower (s : Stage k) (g : Grade) (a : Amp) (gate : (Gate.logs k g a).ok s)
    (x : ℝ) (h : -x ≤ -mag s g a) :
    -log x ≤ mag s (pair 0 1) (soft g) :=
  (neg_le_neg (log_le_log (pos ..) (neg_le_neg_iff.mp h))).trans gate.2.1

lemma log_lower_sharp (s : Stage k) (g : Grade) (a : Amp) (gate : (Gate.logs k g a).ok s)
    (t : 0 < fast g) (x : ℝ) (h : -x ≤ -mag s g a) :
    -log x ≤ -mag s (pair 0 1) (sharp g) :=
  (neg_le_neg (log_le_log (pos ..) (neg_le_neg_iff.mp h))).trans (gate.2.2.2 t)

end Mag
end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
