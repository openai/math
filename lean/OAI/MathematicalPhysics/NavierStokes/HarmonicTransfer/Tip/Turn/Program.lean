module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plates
import OAI.Analysis.AsymptoticField.Exhaust
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline

/-!
# The segment program

## Budgeting costs of the stretching motions

On a range with ratio `F/E`, we have global Jacobian norm bounds
with a modest power loss. To budget products over a hyperfinite
number of steps we will first isolate the **residual** factor in
these bounds, uniformly of sharp norm ≤ 1. For this we use
`SigmaK.linear` (near internality and exhaustion by K sets).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Turn
open Analysis.AsymptoticField Set Stretch
variable [Scale]

open scoped FastCol Matrix.Norms.Elementwise

namespace Good

variable [Params] [FarApart] {T : Turn} (h : T.Good) (v : Bool)
include h

lemma budget :
    ∃ w : 𝓡, 1 ≤ w ∧ ‖w‖ = 1 ∧
    ∀ ⦃E F⦄, 1 ≤ E → E ≤ F → ∀ x,
      cmag (jacobianWithin univ (T.fw v E F) x) ≤ w * (F / E) ^ 8 ∧
      cmag (jacobianWithin univ (T.bw v E F) x) ≤ w * (F / E) ^ 8 := by
  let motion (b : Bool) := if b then T.fw v else T.bw v
  let f (b) (p : (𝓡 × 𝓡) × AsymptoticVector3) :=
    cmag (jacobianWithin univ (motion b (pe p.1) (pf p.1)) p.2)
  let g (p : (𝓡 × 𝓡) × AsymptoticVector3) := (pf p.1 / pe p.1) ^ 8
  have nf b : NearlyInternal (f b) := by
    have r : Family (motion b) := by
      cases b
      · exact h.family_bw v
      · exact h.family_fw v
    exact ni_cmag.after (r.jacobianWithin_slice isOpen_univ).ni
  have ng : NearlyInternal g :=
    (((regular_pf.div regular_pe fun x _ => (zero_lt_one.trans_le (ge_pe x)).ne').pow 8).after
      RegularOn.id.fst).ni
  have nn p : 0 ≤ g p := (by decide : Even 8).pow_nonneg _
  have cost b p : ‖f b p‖ ≤ ‖g p‖ := by
    have r := h.norm_jac (ge_pe p.1) (ge_pf p.1) v p.2
    unfold f g
    rw [norm_cmag, ← inv_div, norm_pow, norm_inv, inv_pow]
    cases b
    · exact r.2
    · exact r.1
  obtain ⟨w, hw, wn, high⟩ :=
    SigmaK.ambient.linear nf (fun _ => ng) (fun _ => nn) (fun b p _ => cost b p)
  refine ⟨w, hw, wn, fun E F he hf x => ?_⟩
  have c b : cmag (jacobianWithin univ (motion b E F) x) ≤ w * (F / E) ^ 8 := by
    simpa only [f, g, (unpack he hf).1, (unpack he hf).2] using high b (pack E F, x) trivial
  exact ⟨c true, c false⟩

end Good

/-!
## Scheduling a stretch

The residual weight suggests an expansion factor for each step:
take at least 100 times that weight, allowing up to its square
in order to hit the target exactly. Sharp norm of
all step factors is one, so we get the synthesis requests from
`draft`. We can charge all single-step Jacobian costs to a fixed
power of the step factor. Thus a product through many steps doesn't
cost worse than a fixed power of the total expansion.

We use a logarithmic grid to implement this. The grid is constant
after its last step. Only the steps up to that point are charged.
-/

open Hyper (hsucc_le lt_hsucc zero_le_nat)

/-- Uniform subdivision of [0,y] with steps of order x. -/
private lemma subdivision {x y : 𝓡} (xp : 0 < x) (xy : x ≤ y) (l : ‖y‖ ≤ ‖x‖) :
    ∃ g : Timeline, g.start = 0 ∧ g.stop = y ∧ g.n.Small ∧
      ∀ i, i < g.n → g.dur i ∈ Icc x (x + x) := by
  have one := (le_cfloor cInt.one_mem).mpr ((one_le_div xp).mpr xy)
  obtain ⟨n, p, eq⟩ := Hyper.exists_colNat (cfloor_mem _) (zero_le_one.trans one)
  have low : n.colNat ≤ y / x := eq.le.trans (cfloor_le _)
  have high : y / x ≤ n.colNat + n.colNat := by
    rw [eq]
    exact (lt_cfloor_add_one _).le.trans (by gcongr)
  have cp := zero_lt_one.trans_le (one.trans_eq eq.symm)
  have nz : 0 < n := (Hyper.zero_le_nat n).lt_of_ne (by rintro rfl; simp at cp)
  let g : Timeline.Grid := ⟨n, p, nz, 0, y, xp.trans_le xy⟩
  refine ⟨g.line, g.start, g.stop, p.represents.slow_iff.mpr ?_, fun i hi => ?_⟩
  · refine (norm_mono cp.le low).trans ?_
    rw [norm_div]
    exact div_le_one_of_le₀ l (norm_nonneg _)
  · rw [g.duration hi]
    change (y - 0) / n.colNat ∈ _
    rw [sub_zero, mem_Icc, le_div_iff₀' cp, div_le_iff₀' cp, mul_add, ← add_mul]
    exact ⟨(le_div_iff₀ xp).mp low, (div_le_iff₀ xp).mp high⟩

variable [Params]

/-- Expansion factors for a positive (but not too costly) number
of steps, extended constantly after the last step. -/
structure Schedule where
  n : Hyper ℕ
  e : Hyper ℕ → 𝓡
  length : 0 < n
  small : n.Small
  start : e 0 = 1
  stop {i} : n ≤ i → e i = maxExp
  mono : Monotone e
  ni : NearlyInternal e

namespace Schedule
variable (s : Schedule)

lemma last : s.e s.n = maxExp := s.stop le_rfl
lemma one (i) : 1 ≤ s.e i := s.start.ge.trans (s.mono (Hyper.zero_le_nat _))
lemma pos (i) : 0 < s.e i := zero_lt_one.trans_le (s.one _)
lemma le (i) : s.e i ≤ maxExp := by
  rcases le_total i s.n with h | h
  · exact (s.mono h).trans_eq s.last
  · exact (s.stop h).le

lemma succ (i) : s.e i ≤ s.e (i + 1) := s.mono (Hyper.lt_hsucc i).le

private lemma build {R : 𝓡} (hr : 100 ≤ R) (ha : R ≤ maxExp) :
    ∃ s : Schedule, ∀ i, i < s.n → s.e (i + 1) / s.e i ∈ Icc R (R ^ 2) := by
  have rp := lt_of_lt_of_le (by norm_num : (1 : 𝓡) < 100) hr
  have p := zero_lt_one.trans rp
  have l := norm_mono (clog_pos (by norm_num)).le (clog_le_clog (by norm_num) hr)
  rw [← fixed_ofNat, clog_fixed, norm_fixed (Real.log_pos (by norm_num)).ne'] at l
  obtain ⟨g, start, stop, small, dur⟩ :=
    subdivision (clog_pos rp) (clog_le_clog p ha) ((norm_clog_le _).trans l)
  have ok {i} (h : i ≤ g.n) : ExpOK (g.t i) :=
    (expOK_clog _).mono ((g.mono h le_rfl).trans_eq stop)
  refine ⟨⟨g.n, (fun i => cexp (g.t (min i g.n))), g.pos, small, ?_, fun hi => ?_,
    fun i j ij => cexp_le_cexp (ok (min_le_right ..))
      (g.mono (min_le_min_right _ ij) (min_le_right ..)), ?_⟩, ?_⟩
  · rw [min_eq_left g.pos.le]
    exact (congrArg cexp start).trans cexp_zero
  · rw [min_eq_right hi]
    exact (congrArg cexp stop).trans (cexp_clog maxExp_pos)
  · exact (g.ni.comp (by ni_hyper) fun i _ => min_le_right i g.n).cexp
      fun _ _ => ok (min_le_right ..)
  · intro i hi
    change i < g.n at hi
    change cexp (g.t (min _ _)) / cexp (g.t (min _ _)) ∈ _
    have nn := start.ge.trans (g.mono (Hyper.zero_le_nat _) hi.le)
    rw [min_eq_left (Hyper.hsucc_le hi), min_eq_left hi.le,
      ← cexp_sub (ok (Hyper.hsucc_le hi)) (ok hi.le) (.of_nonpos (neg_nonpos.mpr nn))]
    obtain ⟨lo, high⟩ := dur i hi
    have r := expOK_clog R
    refine ⟨(cexp_clog p).symm.le.trans (cexp_le_cexp ((r.add r).mono high) lo),
      (cexp_le_cexp (r.add r) high).trans_eq ?_⟩
    rw [cexp_add r r, cexp_clog p, sq]

def weight (i) := s.e i ^ 9

structure Fits (s : Schedule) (T : Turn) (v : Bool) : Prop where
  cheap : ∀ i, ‖s.e i / s.e (i + 1)‖ = 1
  grows : ∀ i, i < s.n → 100 * s.e i ≤ s.e (i + 1)
  cost : ∀ i, i < s.n → ∀ x,
    cmag (jacobianWithin univ (T.fw v (s.e i) (s.e (i + 1))) x) ≤
      s.weight (i + 1) / s.weight i / 100 ∧
    cmag (jacobianWithin univ (T.bw v (s.e i) (s.e (i + 1))) x) ≤ s.weight (i + 1) / s.weight i / 100

lemma Fits.geo {s T v} (g : Fits s T v) {i j} (ij : i < j) (hj : j ≤ s.n) :
    100 * s.weight i ≤ s.weight j := by
  have l := (le_div_iff₀ (s.pos i)).mpr
    ((g.grows i (ij.trans_le hj)).trans (s.mono (Hyper.hsucc_le ij)))
  unfold weight
  rw [← le_div_iff₀ (pow_pos (s.pos _) _), ← div_pow]
  exact l.trans (le_self_pow₀ ((by norm_num : (1 : 𝓡) ≤ 100).trans l) (by decide))

lemma weight_max [FarApart] (i) : ‖s.weight i‖ ≤ de 10000 := by
  have l := norm_mono (s.pos i).le (s.le i)
  unfold weight
  trop

lemma exists_fits [FarApart] {T : Turn} (h : T.Good) (v : Bool) : ∃ s, Fits s T v := by
  obtain ⟨w, w1, wn, b⟩ := h.budget v
  have r : 100 ≤ 100 * w := le_mul_of_one_le_right (by norm_num) w1
  obtain ⟨s, ratio⟩ := build r (by ctrop (mode := fine) [maxExp_large, maxExp_pos, wn])
  refine ⟨s, fun i => ?_, fun i hi => (le_div_iff₀ (s.pos i)).mp (r.trans (ratio i hi).1),
    fun i hi x => ?_⟩
  · rcases lt_or_ge i s.n with hi | hi
    · ctrop (mode := fine) [s.pos i, s.succ i, (ratio i hi).2, wn]
    · rw [s.stop hi, s.stop (hi.trans (Hyper.lt_hsucc i).le), div_self maxExp_pos.ne', norm_one]
  · obtain ⟨a, b⟩ := b (s.one i) (s.succ i) x
    have c := (ratio i hi).1
    have ok : w * (s.e (i + 1) / s.e i) ^ 8 ≤ s.weight (i + 1) / s.weight i / 100 := by
      unfold weight
      rw [← div_pow, le_div_iff₀' (by norm_num), ← mul_assoc, pow_succ' _ 8]
      exact mul_le_mul_of_nonneg_right c ((by decide : Even 8).pow_nonneg _)
    exact ⟨a.trans ok, b.trans ok⟩

end Schedule

/-!
## The nominal stretch segments

These depend only on the scalar parameters of a Turn, not on which
material or tangent plane field is subsequently fed through them.
They include programming of the guides. We put together the motion,
guides, and costs.
-/

open AsymptoticSynthesis

def program (T : Turn) (v : Bool) (s : Schedule) : Seg where
  radius := T.radius
  n := s.n
  m i := rim v (s.e i)
  f i j := T.fw v (s.e i) (s.e (max i j))
  back i j := T.bw v (s.e i) (s.e (max i j))
  p i j := T.slide v (s.e i) (s.e (max i j))
  q i j := T.hit v (s.e i) (s.e (max i j))
  travel i := plan (T.fly v (s.e i) (s.e (i + 1))) (T.unfly v (s.e i) (s.e (i + 1)))
  work := T.work
  weight := s.weight

lemma program_back (T : Turn) (v s) {i j} (ij : i ≤ j) :
    (T.program v s).back i j = T.bw v (s.e i) (s.e j) := by
  simp only [program, max_eq_right ij]

namespace Schedule

variable (s : Schedule)

lemma table {X Y : Type} {X₀ Y₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : 𝓡 → 𝓡 → X → Y} (r : Family f) :
    NearlyInternal (fun p : Hyper ℕ × Hyper ℕ × X => f (s.e p.1) (s.e (max p.1 p.2.1)) p.2.2) := by
  refine r.params (s.ni.after NearlyInternalOn.id.fst) (s.ni.after ?_) (fun _ => s.one _)
    (fun _ => s.mono (le_max_left ..)) NearlyInternalOn.id.snd.snd
  ni_hyper <;> fun_prop

lemma ni_rim (v) : NearlyInternal (fun i => rim v (s.e i)) := by
  cases v
  · exact .const _
  · exact (s.ni.inv fun i _ => (s.pos i).ne').csqrt

end Schedule

namespace Good

variable [FarApart] {T : Turn} {v : Bool} {s : Schedule} (h : T.Good)
include h

lemma program_maps {i j} (ij : i ≤ j) :
    (T.program v s).Maps i j := by
  have he := s.one i
  have hf := s.mono ij
  have jt := h.jet_slide_hit he hf v
  constructor
  all_goals simp only [Seg.guide, program, max_eq_right ij]
  · exact h.regular_fw he hf v
  · exact h.regular_bw he hf v
  · exact h.bw_fw he hf v
  · exact h.fw_bw he hf v
  · exact T.fw_act v _ _
  · exact h.det_fw he hf v
  · exact h.fw_slide he hf v
  · exact fun b x => h.guide_fw he hf v x b
  · exact h.fw_normal he hf v
  · exact h.slide_bij he hf v
  · exact h.slide_id he hf v
  · exact fun b k y => T.slide_act v _ _ b y k
  · exact fun b k y => T.hit_act v _ _ b y k
  · exact fun b => (h.family_guide v b).1.slice he hf
  · exact fun b => (h.family_guide v b).2.slice he hf
  · exact fun b y => (jt b y).1
  · exact fun b y => (jt b y).2
  · exact norm_mono (rim_pos (s.one j) v).le (rim_anti he hf v)

lemma program_step (g : s.Fits T v) {i} (hi : i < s.n) :
    (T.program v s).Step i := by
  have d := h.draft (s.one i) (s.succ i) v (g.cheap i)
  have l := (Hyper.lt_hsucc i).le
  refine ⟨d.request, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [program, max_eq_right l]
  · rfl
  · exact d.displacement 1
  · exact d.symm.displacement 1
  · exact fun x => (g.cost i hi x).1
  · exact fun x => (g.cost i hi x).2
  · cases v
    · rfl
    · rw [rim, rim]
      simp only [↓reduceIte]
      rw [norm_csqrt (inv_pos.mpr (s.pos _)).le, norm_csqrt (inv_pos.mpr (s.pos _)).le]
      trop [g.cheap i]

lemma program_ni_v (g : s.Fits T v) :
    NearlyInternal (fun t : Hyper ℕ × 𝓡 ×
      AsymptoticVector3 => ((T.program v s).travel t.1).v t.2.1 t.2.2) := by
  have ne : NearlyInternal (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => s.e p.1) :=
    s.ni.after NearlyInternalOn.id.fst
  have nf : NearlyInternal (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => s.e (p.1 + 1)) :=
    s.ni.after (by ni_hyper; fun_prop)
  have df := Draft.family_ni_v (S := univ)
    (F := fun i => T.fly v (s.e i) (s.e (i + 1)))
    (B := fun i => T.unfly v (s.e i) (s.e (i + 1)))
    (fun i _ => h.draft (s.one i) (s.succ i) v (g.cheap i))
    (((h.families v).1.params ne nf (fun _ => s.one _) (fun _ => s.succ _)
      NearlyInternalOn.id.snd).mono (subset_univ _))
    (((h.families v).2.params ne nf (fun _ => s.one _) (fun _ => s.succ _)
      NearlyInternalOn.id.snd).mono (subset_univ _))
  rw [univ_prod_univ] at df
  exact df

lemma program_good (g : s.Fits T v) : (T.program v s).Good where
  radius_one := h.radius_one
  radius_arch := h.radius_arch
  length := s.length
  small := s.small
  start := by simp [program, s.start, rim_one]
  m_pos {_} _ := rim_pos (s.one _) v
  m_ge {_} _ := rim_ge (s.one _) (s.le _) v
  weight_zero := by simp [program, Schedule.weight, s.start]
  weight_geo _ _ := g.geo
  weight_max {_} _ := s.weight_max _
  work_one := h.work_ge
  work_max := h.work_n.le
  maps _ _ ij _ := h.program_maps ij
  step _ := h.program_step g
  f_refl {i} _ := by simp only [program, max_self]; exact funext (h.fw_self (s.one i) v)
  p_refl {i} _ b := by
    simp only [program, max_self]; exact funext (h.slide_self (s.one i) v b)
  q_refl {i} _ := by simp only [program, max_self]; exact h.hit_self (s.one i) v
  p_trans _ _ _ ij jk _ := by
    simp only [program, max_eq_right ij, max_eq_right jk, max_eq_right (ij.trans jk)]
    exact h.slide_trans (s.one _) (s.mono ij) (s.mono jk) v
  q_trans _ _ _ ij jk _ := by
    simp only [program, max_eq_right ij, max_eq_right jk, max_eq_right (ij.trans jk)]
    exact h.hit_trans (s.one _) (s.mono ij) (s.mono jk) v
  ni_m := s.ni_rim v
  ni_weight := s.ni.pow 9
  ni_f := s.table (h.family_fw v)
  ni_back := s.table (h.family_bw v)
  ni_p b := s.table (h.family_guide v b).1
  ni_q b := s.table (h.family_guide v b).2
  ni_v := h.program_ni_v g

lemma program_h (g : s.Fits T false) : (T.program false s).Horizontal :=
  ⟨h.program_good g, fun _ _ => rfl⟩

lemma program_v (g : s.Fits T true) : (T.program true s).Vertical where
  toGood := h.program_good g
  p_id _ _ _ _ _ := rfl
  q_ratio {i j} ij _ b x := by
    simp only [program, max_eq_right ij, rim_ratio (s.one i) (s.one j)]
    rfl

end Good
end HarmonicTransfer.Tip.Turn

end

end OAI.MathematicalPhysics.NavierStokes
