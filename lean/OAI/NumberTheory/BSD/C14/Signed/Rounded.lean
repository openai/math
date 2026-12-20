module

public import OAI.NumberTheory.BSD.C14.Signed.Gauge
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Base
import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
import OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

/-!
# Rounded readings

Centered, split finite flags. With common clipping range and rounding
table. Includes exponential clipping bound for Gaussian-law flags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Gauge
open HeckeWeil.AR ShaFiniteness ProbabilityTheory MeasureTheory
open scoped NNReal
universe u

variable {σ : Type u} {B : Bank σ} (m : Gauge B)
variable {I : Finset ℕ} {α : Type*} {r : TapeBits → α}

lemma read_compl (h : Balanced r) (d : DependsOn r I) (t : ℝ) :
    ∃ V : B.L, B.Here (bits I) V ∧ V ∈ B.neutral ∧ IsCompl (cut (m.read r) t) V := by
  obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, s, rfl⟩, c⟩ := ((m.ch_read h d).level t).exists_compl
  have e := m.eval_over hz
  rw [← coe_bits] at e
  exact ⟨_, e s, m.eval_neutral z s, c⟩

lemma split_round_read (h : Balanced r) (d : DependsOn r I) (g : Levels) :
    B.Split (bits I) (g.round (m.read r)) := by
  obtain ⟨simp', hs⟩ := (m.ch_read h d).level_round g
  have here {V} (l : m.Level I V) : B.Here (bits I) V ∧ V ∈ B.neutral := by
    obtain ⟨_, ⟨z, hz, rfl⟩, t, rfl⟩ := l
    have e := m.eval_over hz
    rw [← coe_bits] at e
    exact ⟨e t, m.eval_neutral z t⟩
  refine ⟨⟨fun t => (here (hs t)).1, fun t => (here (hs t)).2, simp'⟩, fun t => ?_⟩
  obtain ⟨V, l, c⟩ := Meter.Level.exists_compl (hs t)
  exact ⟨V, (here l).1, (here l).2, c⟩


lemma gaussian_exp_clip {X : Type*} [Flags X] (x : X) (v : ℝ≥0)
    (law : displ 0 x = gaussianReal 0 v) {a : ℝ} (ha : 0 ≤ a) :
    dist x (clip x (-a) a) ^ 2 ≤ 4 * Real.exp (v / 2 - a) := by
  have tail {t : ℝ} (ht : a ≤ t) :
      (t - a) ^ 2 ≤ 2 * (Real.exp t * Real.exp (-a)) := by
    rw [← Real.exp_add, ← sub_eq_add_neg]
    have := Real.pow_div_factorial_le_exp (t - a) (sub_nonneg.mpr ht) 2
    norm_num [Nat.factorial] at this
    linarith
  have moment (r : ℝ) :
      (∫ t, Real.exp (r*t) ∂gaussianReal 0 v) = Real.exp (0*r + v*r^2/2) :=
    congrFun mgf_fun_id_gaussianReal r
  rw [dist_sq_clip, law]
  calc
    _ ≤ ∫ t, 2 * ((Real.exp (1*t) + Real.exp (-1*t)) * Real.exp (-a)) ∂gaussianReal 0 v := by
      apply integral_mono_of_nonneg
      · exact .of_forall fun _ => sq_nonneg _
      · exact (((integrable_exp_mul_gaussianReal _).add
          (integrable_exp_mul_gaussianReal _)).mul_const _).const_mul _
      refine .of_forall fun t => ?_
      simp only [one_mul, neg_one_mul]
      rcases le_total a t with ht | ht
      · rw [min_eq_right ht, max_eq_left (by linarith), show (a-t)^2 = (t-a)^2 by ring]
        apply le_trans (tail ht)
        gcongr; exact le_add_of_nonneg_right (by positivity)
      rw [min_eq_left ht]
      rcases le_total t (-a) with ht' | ht'
      · rw [max_eq_right ht', show -a - t = -t - a by ring]
        apply le_trans (tail (by linarith : a ≤ -t))
        gcongr; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left ht', sub_self, zero_pow (by decide)]
        positivity
    _ = _ := by
      rw [integral_const_mul, integral_mul_const,
        integral_add (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _),
        moment, moment, sub_eq_add_neg, Real.exp_add ((v:ℝ)/2)]
      ring_nf


variable (p : Param)

lemma grid_exists : ∃ g : Levels,
    g.lo = -(p.L ^ 2 / 2) ∧ g.hi = p.L ^ 2 / 2 ∧ g.mesh ≤ p.P ^ (-200000 : ℝ) :=
  Levels.exists_fine (by nlinarith) (Real.rpow_pos_of_pos p.P_pos _)

def grid : Levels := (grid_exists p).choose

/-- Centered rounding on the fixed clipping grid. -/
def round (x : B.X) : B.X :=
  let y := (grid p).round x
  shift y (-len y)

@[simp] lemma len_round (x : B.X) : len (round p x) = 0 := by
  simp [round, len_shift, B.rate_eq]

lemma cap_round (x : B.X) : InCap (-(p.L ^ 2)) (p.L ^ 2) (round p x) := by
  obtain ⟨l, h, _⟩ :
      (grid p).lo = _ ∧ (grid p).hi = _ ∧ (grid p).mesh ≤ _ :=
    (grid_exists p).choose_spec
  have c := ((grid p).supports_round x).cap
  rw [l, h] at c
  have a := len_mono c.1
  have b := len_mono c.2
  rw [len_anchor, B.rate_eq] at a b
  exact (c.shift _).mono (by linarith) (by linarith)

lemma act_round (x : B.X) (g : Gate) :
    B.act g (round p x) = round p (B.act g x) := by
  have e : B.act g ((grid p).round x) = (grid p).round (B.act g x) :=
    (B.gate g).embed.toPush.push_round (Y := B.X) _ x
  simp only [round, B.act_shift, ← e, B.len_act]

lemma move_round (x : B.X) (g : Rename σ) :
    B.move g (round p x) = round p (B.move g x) := by
  have e : B.move g ((grid p).round x) = (grid p).round (B.move g x) :=
    (B.rename g).embed.toPush.push_round (Y := B.X) _ x
  simp only [round, B.move_shift, ← e, B.len_move]

lemma round_read_split (h : Balanced r) (d : DependsOn r I) :
    B.Split (bits I) (round p (m.read r)) :=
  (m.split_round_read h d _).shift _

lemma dist_round_read (h : Balanced r)
    (l : Real.log (Nat.card α) ≤ p.L ^ (1.5 : ℝ)) :
    dist (round p (m.read r)) (m.read r) ≤ p.P ^ (-100000 : ℝ) := by
  let x := m.read r
  let y := (grid p).round x
  have c : dist x (clip x (-(p.L ^ 2 / 2)) (p.L ^ 2 / 2)) ≤ p.P ^ (-200000 : ℝ) := by
    have law : displ 0 x = gaussianReal 0 (Real.log (Nat.card α)).toNNReal := by
      simpa [B.rate_eq] using m.law_read h
    apply le_of_sq_le_sq _ (Real.rpow_pos_of_pos p.P_pos _).le
    refine le_trans (gaussian_exp_clip _ _ law (by positivity)) ?_
    refine le_trans (b := 4 * Real.exp (p.L ^ (1.5 : ℝ)/2 - p.L ^ 2/2)) ?_ ?_
    · gcongr
      rw [Real.coe_toNNReal']
      exact max_le l (Real.rpow_nonneg p.L_pos.le _)
    money
  have d : dist y x ≤ p.P ^ (-200000 : ℝ) + p.P ^ (-200000 : ℝ) := by
    obtain ⟨lo, hi, mesh⟩ :
        (grid p).lo = _ ∧ (grid p).hi = _ ∧ (grid p).mesh ≤ _ :=
      (grid_exists p).choose_spec
    have a := (grid p).dist_round_clip x
    rw [lo, hi, B.rate_eq, Real.sqrt_one, one_mul] at a
    exact le_trans (dist_triangle_right ..) (add_le_add (a.trans mesh) c)
  have a : dist (round p x) y ≤ dist y x := by
    change dist (shift y (-len y)) y ≤ _
    rw [dist_to_shift, B.rate_eq, Real.sqrt_one, one_mul, abs_neg]
    have hx : len x = 0 := m.len_read r
    simpa [hx, B.rate_eq] using abs_len_sub y x
  exact (dist_triangle ..).trans ((add_le_add (a.trans d) d).trans (by money))

end OAI.NumberTheory.BSD.C14.Gauge
