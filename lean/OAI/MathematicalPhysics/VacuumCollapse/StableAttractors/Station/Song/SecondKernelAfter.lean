module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.SecondKernelRehearsal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.SecondKernelTerminal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelMemoryCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Host
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth

/-!
# Ringing after the passage

Application of terminal estimates to WKB near the source, in [V] I2.
We launch an impulse, compare its retarded response with the rehearsal on
a deck, and conclude:

* the future unstable coefficient is negligible (use restriction);
* in the wedge interior the Eulerian variation agrees up to negligible with
  the WKB field (time cut as in the terminal estimate); this holds through
  logarithmic durations.

We use a seam *after* the passage; in particular, straddling a seam during
the passage is allowed. Use `terminal_long` for the negligible seam
state. Propagate forward (error grows at worst exponentially), and
read out the unstable coefficient at that seam.

See `radius` for the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song

set_option autoImplicit false

noncomputable section

open scoped Dominance

open scoped Accelerate FastAdditive

open Wedge Pinned Aug Set Kernel ER Veil Weak

variable {c : Source.Config}

@[expose] public section
/-! ## The outcome -/

def real (u : Pinned.Field) : TenF := fun x i => (u x i).re
def imag (u : Pinned.Field) : TenF := fun x i => (u x i).im

/-- Complex aligned impulse, launched in a fixed time span
`(a,b)`, normalized for bounded force cost in the high-order memory
space. Estimate the real part. -/
structure Impulse (s : Station c) (K : Scale) (a b : ℝ) (g : ℋ Pinned.Field) : Prop where
  pay : Payable c K.g true (s.labForce (real g))
  time : Ev (∀ x, x 0 ∉ Ioo a b → g x = 0)

def complexLab (s : Station c) (g : Pinned.Field) : Pinned.Field := fun x i =>
  ⟨s.labForce (real g) x i, s.labForce (imag g) x i⟩

/-- Eulerian field: no variation of charts here. -/
def signal (s : Station c) (f : TenF) : TenF :=
  pullTen s.orbit.phi (s.orbit.ret (s.labForce f)).g

/-- Favorable outcome: negligible bass, and signal approximated
through logarithmic times by the proposed u inside the wedge, with
a suitable time cutoff. -/
structure Ring (s : Station c) (D : Drum) (K : Scale) (a b : ℝ)
    (g u : ℋ Pinned.Field) : Prop extends Impulse s K a b g where
  bass : K.Negl (s.bass (real g))
  cut : ∃ χ : ℝ → ℝ, Test (Ioo a b) χ ∧
    ∀ z : ℋ Pt, Ev (z ∈ interior D.wedge) → Ev (a ≤ z 0) → K.Modt (Real.exp (z 0)) →
      K.Negl (signal s (real g) z - χ (z 0) • real u z)

def Radius (s : Station c) (D : Drum) (r : ℝ) : Prop :=
  ∀ {K a b} {g u : ℋ Pinned.Field}, Impulse s K a b g → a < b →
    Rehearsal D K a b (s.deckPlay D) (complexLab s g) u →
    Ev (∀ z ∈ interior D.wedge, z 0 ∈ Icc a b → r ≤ ‖D.rel z‖ → u z = 0) →
    Ring s D K a b g u

end

variable {D : Drum} {K : Scale} {a b : ℝ} {s : Station c} {g : ℋ Pinned.Field}

/-! ## One-sided echo propagation

`lid` bounds the run up through a chosen seam. `silent` turns a
negligible seam state into negligible tail (through logarithmic
times) and negligible unstable coefficient.
-/

open Aug.Play Real

variable {q : Play c}

lemma lid [c.Ready] (hq : q.Host)
    {F : ℋ TenF} (hf : Payable c K.g true F) (hfa : Ev (During (Ici a) F)) (B : ℝ) :
    ∃ V : ℋ ℝ, K.Modt V ∧ Ev (∀ t ≤ B, Moment q (workHi c) (q.ret F) t V) := by
  obtain ⟨M, hM, hb⟩ := hf.bd
  obtain ⟨C, hC⟩ := hq.ret_moments true a B
  refine ⟨C*M, by dominance only [hM], ?_⟩
  evt [hfa, hb]
  exact hC hb hfa

public lemma exp_mul_modt {x : ℋ ℝ} (hx : K.Modt (exp x)) {A : ℝ} (ha : 0 ≤ A) :
    K.Modt (exp (A * x)) := by
  have e : Ev (exp (A*x) = exp x ^ A) := by evt []; rw [mul_comm, exp_mul]
  dominance only [hx, e, ha]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {y : ℋ E} {z : ℋ F}

lemma negl_equiv (L : E ≃L[ℝ] F) (hz : K.Negl z) (h : Ev (L y = z)) :
    K.Negl y := by
  refine (hz.fixL L.symm.toContinuousLinearMap).congr ?_
  evt [h]
  rw [← h]
  exact L.symm_apply_apply _

end

lemma silent [c.Ready] (hq : q.Host)
    {F : ℋ TenF} (hf : Ev (Retarded c F)) (i : ℤ) (he : Ev (During (Iio (i*q.L)) F))
    (hv : Ev ((q.seamState (q.ret F) i).Has (workHi c)))
    (hn : K.Negl ((q.seamState (q.ret F) i).norm (workHi c - 1))) :
    K.Negl (q.retU F) ∧
      ∀ y : ℋ Pt, Ev (y ∈ q.lab (Ici (i*q.L))) → K.Modt (exp (y 0)) →
        K.Negl ((q.ret F).g y) := by
  let v : ℋ ℝ := (q.seamState (q.ret F) i).norm (workHi c - 1)
  change K.Negl v at hn
  have hv' : Ev ((q.seamState (q.ret F) i).Bd (work c) v) := by
    evt [hv]
    have le : work c ≤ workHi c - 1 := by unfold work workHi; omega
    exact (hv.lower (Nat.cast_le.mpr (Nat.sub_le _ 1))).bd.lower (Nat.cast_le.mpr le)
  constructor
  · have hs : Ev (‖q.seamU (q.ret F) i‖ ≤ ‖q.take‖ * v) :=
      hv'.mono (fun h => hq.part_bound h)
    have h := ((Scale.const_m ‖q.take‖).mul_negl hn).mono_norm hs
    exact negl_equiv (q.act^i) h ((hf.and he).mono fun ⟨hf, he⟩ =>
      (hq.seam_late hf (he.mono Iio_subset_Iic_self)).symm)
  intro y hy hy'
  obtain ⟨C, A, ha, h⟩ := hq.silent_cost false
  have hs : Ev (‖(q.ret F).g y‖ ≤ C * (exp (A*(y 0-i*q.L)) * v)) := by
    evt [hv', hf, hy, he]
    obtain ⟨M, hM⟩ := hf.bounded
    exact h (hq.ret_seed hf hM) _ _ hv' he y hy
  simp only [sub_eq_add_neg, mul_add, exp_add] at hs
  dominance only [exp_mul_modt hy' ha, hn, hs]

variable [c.Ready]

lemma pull_bound (hs : s.Good) :
    ∃ C : ℝ, ∀ y ∈ Cyl.tube 1, ∀ v : TenF, ‖pullTen s.orbit.phi v y‖ ≤ C * ‖v (s.orbit.phi y)‖ := by
  have hc := Stock.jac_compact (hs.chart_full.lower le_top) hs.pos
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn smooth_pullSym.continuous.continuousOn
  refine ⟨C, fun y hy v => ?_⟩
  rw [pullTen_eq]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hC _ (mem_image_of_mem _ hy)) _

/-! ## From terminal estimate to ring -/

omit [c.Ready] in
public lemma Impulse.active (hg : Impulse s K a b g) :
    Ev (During (Icc a b) (s.labForce (real g))) := by
  evt [hg.time] with ht
  apply lab_during
  intro x hx
  funext i
  rw [real, ht x (fun ht => hx (Ioo_subset_Icc_self ht))]
  rfl

public lemma pull_complex (hs : s.Good) (q : Pinned.Field) :
    Pinned.pull (s.deckPlay D) (complexLab s q) = q := by
  funext x i
  change Complex.mk (pullTen s.orbit.phi (s.labForce (real q)) x i)
    (pullTen s.orbit.phi (s.labForce (imag q)) x i) = _
  rw [hs.pull_lab, hs.pull_lab]
  rfl

/-- For some fixed radius, all bounded-cost impulses with a
rehearsal supported that near the axis on the passage interval
have a favorable outcome. -/
public theorem radius (hd : s.Deck D) : ∃ r > 0, Radius s D r := by
  obtain ⟨r, hr, ht⟩ := Pinned.terminal_long hd
  refine ⟨r, hr, ?_⟩
  intro K a b g u hg hab h hz
  let p := s.deckPlay D
  obtain ⟨i, hi⟩ := exists_int_gt (b/p.L)
  have hB := (div_lt_iff₀ hd.host.stage.pos).mp hi
  let B := i*p.L
  let F : ℋ TenF := s.labForce (real g)
  let x : ℋ (Run c ℝ) := p.ret F
  have hf : Ev (Retarded c F) := hg.pay.ret
  have ha : Ev (During (Ici a) F) :=
    hg.active.mono (fun h => h.mono Icc_subset_Ici_self)
  obtain ⟨M, hM, hm⟩ := lid hd.host hg.pay ha B
  have hend := hm.mono fun h => h B le_rfl
  have hstop : Ev (∀ z, z 0 ∈ Ico b B → Pinned.pull p (complexLab s g) z = 0) := by
    evt [hg.time] with hg
    rw [pull_complex hd.good]
    exact fun z hz => hg z (fun h => not_lt_of_ge hz.1 h.2)
  -- Terminal estimate at the seam
  obtain ⟨hn, χ, hχ, -, hc⟩ := ht (x := x) h (hab.trans hB) hB.le hz hstop
    ((hf.and ha).mono fun ⟨hf, ha⟩ => ⟨(hd.host.ret_run hf).lin, hd.host.ret_start hf ha⟩)
    (fun y hy w hw => hM.mono_norm <| by
      evt [hm, hy]
      have h := (Charts.lab _).mp hy
      exact (hm _ h.2.2).g y h.1 rfl _ hw)
    ⟨M, hM, hend.mono fun h => ⟨h.reads, h.state.norm_le⟩⟩
  -- Thus silent
  obtain ⟨hbass, hpost⟩ := silent hd.host hf i
    (hg.active.mono fun h => h.mono (fun _ hy => hy.2.trans_lt hB))
    (hend.mono fun h => h.state.has) hn
  -- Use restriction to reach the conclusions stated on the full play
  refine ⟨hg, negl_equiv hd.resU hbass ?_, χ, hχ, ?_⟩
  · evt [hf, hg.active] with hf ha
    exact hd.resU_retU ⟨hf, b, ha.mono Icc_subset_Iic_self⟩
  intro z hz ha htime
  have he : Ev (pullTen p.phi x.g z = signal s (real g) z) := by
    evt [hz, hf]
    exact pull_eval ((hd.restrict_ret hf).g ⟨_, ⟨interior_subset hz, trivial⟩, rfl⟩)
  by_cases hb : Ev (z 0 ≤ B)
  · exact (hc z (hz.and (ha.and hb))).congr (he.mono fun he => congrArg (· - _) he)
  have hn := Ev.not_iff.mpr hb
  let y : ℋ Pt := p.phi z
  have hy : Ev (y ∈ p.lab (Ici B)) := by
    evt [hn, hz]
    exact ⟨_, ⟨interior_subset hz, (not_le.mp hn).le⟩, rfl⟩
  have h := hpost y hy (by simpa [y] using htime)
  obtain ⟨C, hC⟩ := pull_bound hd.good
  refine ((Scale.const_m C).mul_negl h.norm).mono_norm ?_
  evt [he, hn, hz]
  have hz' : χ (z 0) = 0 := not_not.mp (fun h => hn (le_of_lt ((hχ.mem h).2.trans hB)))
  rw [← he, hz', zero_smul, sub_zero]
  exact hC _ (interior_subset hz).1.1 _

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Song
