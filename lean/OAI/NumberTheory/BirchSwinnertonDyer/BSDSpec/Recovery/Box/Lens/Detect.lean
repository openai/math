module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Interpolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget

/-!
# Detecting one trace by a matrix test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Kernel
open Complex (I)

namespace Lens

variable (l : Lens)

def dim : ℕ := slots l.b l.N

def phase : ℂ := Complex.exp (I*l.y*l.t)

def panel : Panel (Fin l.dim) where
  Y := l.y
  b := l.b
  d := l.d
  θ := 0
  a := 1/2
  h := l.h
  lo := l.lo
  w := l.w
  J := J l.b l.n l.N
  u i := l.t + shift l.b i
  v i := -shift l.b i
  f _ := l.phase
  g _ := 1

def readout (o : Observation) : ℝ :=
  -(l.n : ℝ)/max (1/2) (log l.p) * median (Kernel.measure o l.panel.sample)

theorem nil : l.readout [] = 0 := by simp [readout,Kernel.measure,median_zero]

namespace Sharp

variable {l} {s : Scene} {j : ℕ} (q : Sharp l s j)
include q

theorem shift1 (i : Fin l.dim) : shift l.b i ≤ 1 :=
  (shift_le q.Np i.isLt).trans ((div_le_one (by linarith [q.N1])).mpr (by linarith [q.N1]))

theorem form : l.panel.Form where
  b1 := q.b1
  depth := q.dp
  shift := le_rfl
  right := show 0 ≤ (1:ℝ)/2 by norm_num
  cap := show (1:ℝ)/2 + 0 ≤ 1 by norm_num
  h1 := q.h1'
  low := q.low
  ok := l.lw
  clock i r := by
    dsimp [Panel.t,panel,lo,w]
    constructor
    · linarith [shift_nonneg l.b i, q.shift1 r]
    · linarith [shift_nonneg l.b r, q.shift1 i]
  level i r := by simp [Panel.gain,panel,phase,Complex.norm_exp]
  click := by
    change Click l.b (J _ _ _)
    obtain ⟨h1,h2⟩ := integral_J q.bpos l.n l.N
    exact ⟨⟨_,enhance ..⟩, h1,
      h2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩

private theorem span : l.panel.Span s.M s.L where
  toForm := q.form
  L1 := by linarith [q.L4]
  short := q.small
  window := by
    refine le_trans ?_ q.wide
    change _ * (s.L + log l.b) ≤ _
    grw [q.logb]
    unfold bulk
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ s.M by positivity]) q.Lp.le
  room := le_trans (mul_le_mul_of_nonneg_right
    (by unfold bulk; linarith [show (0:ℝ) ≤ s.M by positivity]) q.Lp.le) q.deep

theorem region : l.panel.region ⊆ box s.Y s.R s.D := by
  intro z ⟨hx,hy⟩
  dsimp [panel] at hx hy
  refine ⟨by linarith [q.left], le_trans ?_ q.cover⟩
  exact (abs_sub_le z.im l.y s.Y).trans (by gcongr)

private theorem weight : l.panel.Weight s.M s.L (fun z => (1 + ‖z - I*s.Y‖)^s.M) := by
  have tri z : 1 + ‖z - I*s.Y‖ ≤ 2 + ‖l.panel.offset z‖ := by
    change _ ≤ 2 + ‖z - I*l.y‖
    have h := norm_sub_le_norm_sub_add_norm_sub z (I*l.y) (I*s.Y)
    rw [← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at h
    linarith [q.center]
  refine ⟨fun z => by positivity, fun z => pow_le_pow_left₀ (by positivity) (tri z) _, ?_⟩
  intro z hz hx
  grw [tri, hz]
  have h : 2 + l.panel.b / 2 ≤ exp s.L := by
    change 2 + (l.b : ℝ) / 2 ≤ _
    linarith [add_one_le_exp s.L, q.L4,q.height]
  have hb := q.form.bpos
  grw [h, ← exp_nat_mul]
  exact exp_le_exp.mpr (by
    linarith [mul_nonpos_of_nonneg_of_nonpos q.form.lp.le hx,q.Lp,
      mul_nonneg (show (0:ℝ) ≤ s.M by positivity) q.Lp.le])

theorem dimPos : 0 < l.dim := slots_pos q.Np (by
  have h : 2^14 * l.N ≤ l.b := by exact_mod_cast q.size
  omega)

theorem rank : 2*s.k ≤ l.dim / (4:ℝ) := by
  have d : 1 ≤ (l.dim:ℝ) := by exact_mod_cast (show 1 ≤ l.dim from q.dimPos)
  have h : (l.b:ℝ) < (l.dim + 1) * (8192 * l.N) := by exact_mod_cast slots_lower (b:=l.b) q.Np
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < l.N by linarith [q.N1])
  linarith [q.sparse, mul_nonneg (sub_nonneg.mpr d) (show (0:ℝ) ≤ l.N by positivity),q.N1]

/-- Exact diagonalization on the Euler side. -/
private theorem scalar (T : Target) :
    l.panel.arithmetic T l.N = (T.flux l.n : ℂ) • 1 := by
  ext i r : 2
  simp only [Panel.arithmetic, Matrix.of_apply, Panel.t, panel, wave, pulse, Panel.gain,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_one, ← sub_eq_add_neg, t]
  rw [Finset.sum_eq_single l.n]
  · rw [J_pos q.np q.np q.included i.isLt r.isLt]
    simp only [true_and, Fin.val_inj]
    split_ifs with h
    · subst r
      rw [add_sub_cancel_right,sub_self,veil_one q.hp (by rw [abs_zero]; exact div_nonneg q.hp.le (by norm_num)),
        mul_one,mul_one,mul_one,mul_left_comm,phase,t,← Complex.exp_add,
        neg_mul,neg_mul,add_neg_cancel,Complex.exp_zero,mul_one]
    · simp
  · intro m hm hm'
    obtain ⟨h₀,h₁⟩ := Finset.mem_Icc.mp hm
    rw [J_pos q.np h₀ h₁ i.isLt r.isLt, ite_eq_right (fun h : m = l.n ∧ _ => hm' h.1)]
    simp
  · exact fun h => (h (Finset.mem_Icc.mpr ⟨q.np,q.included⟩)).elim

private theorem estimate {T : Target} {o : Observation}
    (prior : Prior T.m s.M s.Y s.L) (fits : Fits T.m (box s.Y s.R s.D) (2*s.k) (2*s.β) o) :
    |median (Kernel.measure o l.panel.sample) - T.flux l.n| ≤
      4 * (exp (-5*s.L) + 2*s.β * l.panel.cost) := by
  rw [← add_zero (Kernel.measure o _)]
  refine median_read (fits.narrow q.region) q.dimPos q.rank _ _
    (fun z => ⟨_, l.panel.sample_kill z⟩) ?_ ?_ ?_
  · unfold Panel.cost
    have wp : 0 < l.panel.w := zero_lt_one.trans_le q.form.w1
    have bp := q.form.bpos
    positivity
  · intro P; simpa using q.span.test P (by simp : ‖(1:ℂ)‖ ≤ 1)
  intro P
  obtain ⟨v,hv,hv'⟩ := prior
  rw [zero_sub,map_neg,← q.scalar]
  have num : ⌊exp l.panel.w⌋₊ ≤ l.N := Nat.floor_le_of_le q.cut
  simpa only [Fintype.card_fin, sub_eq_add_neg] using
    q.span.sense P T.m _ T.radio.weak_left q.weight
      ⟨v,hv.trans (le_mul_of_one_le_left (exp_pos _).le q.form.b1),hv'⟩
      (q.span.play T.radio num)

private theorem budget :
    (l.n:ℝ) * (exp (-5*s.L) + 2*s.β * l.panel.cost) ≤ 1/64 := by
  have h₁ : (l.n:ℝ) * exp (-5*s.L) ≤ 1/512 := by
    rw [← q.et, ← exp_add]
    calc
      _ ≤ exp (-((9:ℕ) * 1)) :=
        exp_le_exp.mpr (by norm_num; linarith [l.tw,q.small,q.logb,q.L4])
      _ ≤ _ := by
        rw [exp_neg, exp_nat_mul, one_div]
        grw [← exp_one_gt_two]
        norm_num
  have h₂ : (l.n:ℝ) * (2*s.β * l.panel.cost) ≤ 1/80 := by
    simp only [Panel.cost,panel,add_zero,mul_one,← mul_div_assoc]
    rw [div_le_iff₀ q.bp]
    have h := q.error
    rw [exp_add,q.et] at h
    linarith [q.bp]
  linarith

theorem read {T : Target} {o : Observation}
    (prior : Prior T.m s.M s.Y s.L) (fits : Fits T.m (box s.Y s.R s.D) (2*s.k) (2*s.β) o) :
    |l.readout o - T.t l.p j| ≤ 1/8 := by
  have hn := q.np'
  have hp : 0 < log l.p := by linarith [q.logp]
  have id : -(l.n:ℝ) / log l.p * T.flux l.n = T.t l.p j := by
    rw [q.power, T.flux_primePow q.prime q.jp, ← q.power]
    field_simp
  rw [readout,max_eq_right q.logp,← id,← mul_sub,abs_mul,abs_div,abs_neg,abs_of_pos hn,
    abs_of_pos hp,div_mul_eq_mul_div,div_le_iff₀ hp]
  grw [q.estimate prior fits]
  linarith [q.budget,q.logp]

theorem rounded {T : Target} {o : Observation} (h : s.Holds T o) {r : ℝ}
    (hr : |r - l.readout o| ≤ 1/4) : round r = T.t l.p j := by
  have e := abs_le.mp (q.read h.1 (h.2.mono (by linarith [q.nonneg]) le_rfl))
  rw [abs_le] at hr
  rw [round_eq_iff]
  constructor <;> linarith

theorem exact_read {T : Target} {o : Observation} (h : s.Holds T o) :
    round (l.readout o) = T.t l.p j :=
  q.rounded h (by rw [sub_self,abs_zero]; norm_num)

theorem short {T : Target} {o : Observation} (h : s.Holds T o) (len : o.length ≤ s.k) :
    T.t l.p j = 0 := by
  have e := q.read h.1 (h.2.forget.mono (by linarith) le_rfl)
  rw [l.nil,zero_sub,abs_neg] at e
  have i : |T.t l.p j| < 1 := by exact_mod_cast e.trans_lt (show (1:ℝ)/8 < 1 by norm_num)
  rw [abs_lt] at i
  omega

end Sharp
end Lens

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
