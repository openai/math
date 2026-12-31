module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Rates.Specs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Defs

import OAI.MathematicalPhysics.NewtonianGravity.One.Miss.Readout
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Volume
open Rates Miss Set Filter MeasureTheory

variable {N d : ℕ}
variable {m : Mass (Fin N)} {G : Set ℝ} {P : ℝ → ℝ → Phase (Fin N) d → Prop}

open scoped RealInnerProductSpace

/-! ## A common regular compact region after the time shift

At bounded energy and with angular momentum away from zero, the
positions and velocities need only be bounded, with kinetic energy
large. Collisions are excluded in the closure by energy, and regularity
follows from the virial scaling test.
-/

lemma compact_box [Nontrivial (Fin N)] (hm : m.Pos) (hd : d = 2 ∨ d = 3) (R B : ℝ) :
    ∃ K, IsCompact K ∧ K ⊆ m.goodCenter d ∧
      ∀ E (J : Biv d), ‖(E, J)‖ ≤ B → 1 ≤ |E| * ‖J‖ ^ 2 →
        ∀ᵐ x ∂m.vol (.joint E J), ‖x‖ ≤ R → B + 1 ≤ m.K x.2 → x ∈ K := by
  let S : Set (Phase (Fin N) d) :=
    {x | ‖x‖ ≤ R ∧ B + 1 ≤ m.K x.2 ∧ x ∈ ordinary ∧ m.com x = 0 ∧
      |m.H x| ≤ B ∧ 1 ≤ |m.H x| * ‖m.J x‖ ^ 2}
  refine ⟨closure S, ?_, ?_, ?_⟩
  · exact (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hx => mem_closedBall_zero_iff.mpr hx.1) Metric.isClosed_closedBall)
  case refine_3 =>
    intro E J hB hJ
    filter_upwards [m.ae_mem_locus (.joint E J)] with x hx
    obtain ⟨ho, hc, rfl, rfl, _⟩ := m.mem_locus_joint.mp hx
    exact fun hr hk => subset_closure ⟨hr, hk, ho, hc, (le_max_left ..).trans hB, hJ⟩
  intro x hx
  obtain ⟨z, hz, lim⟩ := mem_closure_iff_seq_limit.mp hx
  have kin := (m.contDiff_K (n := 0)).continuous.continuousAt.tendsto.comp lim.snd_nhds
  have sep : m.minMass ^ 2 ≤ (m.K x.2 + B) * minSep x.1 := by
    refine ge_of_tendsto ((kin.add_const B).mul
      (continuous_minSep.continuousAt.tendsto.comp lim.fst_nhds))
      (Eventually.of_forall fun n => ?_)
    refine (div_le_iff₀ (minSep_pos_iff.mpr (hz n).2.2.1)).mp (hm.le_U_minSep.trans ?_)
    have hb := (hz n).2.2.2.2.1
    change _ ≤ m.K (z n).2 + B
    unfold Mass.H at hb
    est [hb]
  have ho : x ∈ ordinary := by
    apply minSep_pos_iff.mp
    refine (minSep_nonneg x.1).lt_of_ne' fun h => ?_
    rw [h, mul_zero] at sep
    exact (pow_pos hm.minMass_pos 2).not_ge sep
  have en := (m.contDiffAt_H (n := 0) ho).continuousAt.tendsto.comp lim
  have k := ge_of_tendsto kin (Eventually.of_forall fun n => (hz n).2.1)
  have b := le_of_tendsto en.abs (Eventually.of_forall fun n => (hz n).2.2.2.2.1)
  refine hm.goodCenter_of_mem hd ho ?_ (.inl ?_) ?_
  · exact (isClosed_eq m.com.continuous continuous_const).mem_of_tendsto lim
      (Eventually.of_forall fun n => (hz n).2.2.2.1)
  · unfold Mass.H at *
    est [k, b]
  · have angular := (m.contDiff_J (n := 0)).continuous.continuousAt.tendsto.comp lim
    have one := ge_of_tendsto (en.abs.mul (angular.norm.pow 2))
      (Eventually.of_forall fun n => (hz n).2.2.2.2.2)
    intro h
    norm_num [h] at one

/-! ## Selecting scales inside the observation bands -/

def Fits (p : Probe d) (D s : ℝ) : Prop :=
  ∀ e ∈ p.dirs, ∀ x : V d, ‖x‖ ≤ D * s → s / D ≤ |⟪e, x⟫| →
    ∀ b : ℝ, |b| ≤ p.bound → ⟪e, x⟫ + b ∈ p.band

/-- A geometric sequence fits arbitrarily late. Use a sufficiently wide
band, then pick a term within a fixed factor of a multiple of its bottom. -/
lemma fits_pow (p : Probe d) {g D : ℝ} (hg : 1 < g) (hD : 0 < D) :
    ∃ᶠ n : ℕ in atTop, Fits p D (g ^ n) := by
  obtain ⟨u, hu⟩ := Finite.exists_le (fun e : p.dirs => ‖e.1‖)
  let U := max u 1
  have pos : 1 ≤ U := le_max_right ..
  rw [frequently_atTop]
  intro k
  obtain ⟨H, wide, hb, hi⟩ := ((p.wide (1 + U * D * (2 * D) * g)
    (by est [pos, hD, hg])).and_eventually ((eventually_ge_atTop p.bound).and
      (eventually_ge_atTop (g ^ k / (2 * D))))).exists
  have pow := one_le_pow₀ hg.le (n := k)
  have bound : g ^ k ≤ (2 * D) * H := by est [hi, hD]
  obtain ⟨n, lo, up⟩ := exists_nat_pow_near (pow.trans bound) hg
  refine ⟨n+1, (pow_lt_pow_iff_right₀ hg |>.mp (bound.trans_lt up)).le,
    fun e he x hx low b h => wide _ ⟨?_, ?_⟩⟩
  · est [up, low, hb, h, hD]
  · have dir : ‖e‖ ≤ U := (hu ⟨e, he⟩).trans (le_max_left ..)
    have proj := (abs_real_inner_le_norm ..).trans
      (mul_le_mul dir hx (norm_nonneg x) (zero_le_one.trans pos))
    rw [pow_succ] at proj
    est [proj, hb, h, lo, pos, hD, hg]

lemma fits_time (p : Probe d) {D v : ℝ} (hD : 0 < D) (hv : 0 < v) (A : ℝ) :
    ∃ M ≥ A, Fits p D (M * v) := by
  obtain ⟨n, fits, hi⟩ := ((fits_pow p one_lt_two hD).and_eventually
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (eventually_ge_atTop (A * v)))).exists
  refine ⟨_, (le_div_iff₀ hv).mpr hi, ?_⟩
  rwa [div_mul_cancel₀ _ hv.ne']

lemma directions (p : Probe d) :
    ∃ l > 0, ∃ u, ∀ e : p.dirs, ‖e.1‖ ∈ Icc l u := by
  obtain ⟨u, hu⟩ := Finite.exists_le (fun e : p.dirs => ‖e.1‖)
  have small : ∀ᶠ l in nhds 0, ∀ e : p.dirs, l ≤ ‖e.1‖ :=
    eventually_all.mpr fun e => ge_mem_nhds (norm_pos_iff.mpr (p.nonzero _ e.2))
  obtain ⟨l, hl, h⟩ := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) |>.and
    (eventually_nhdsWithin_of_eventually_nhds small)).exists
  exact ⟨l, hl, u, fun e => ⟨h e, hu e⟩⟩

/-! ## Observations -/

lemma hits_of_lit {p : Probe d} {x : Phase (Fin N) d} {D M v : ℝ}
    (hn : m.Normal .past x) (ht : Icc (-p.bound) p.bound ⊆ (m.vf d).times x)
    (fv : Fits p D v) (fq : Fits p D (M * v))
    (lit : ∀ t ∈ p.times,
      Lit D M v ((m.vf d).flow t x) (range (fun e : p.dirs => e.1))) :
    p.Hits m x := by
  refine ⟨hn, ht, ?_⟩
  intro t h e he i b hb
  obtain ⟨q, w, low⟩ := lit t h
  obtain ⟨fq', fv'⟩ := low i e ⟨⟨e, he⟩, rfl⟩
  exact ⟨fq e he _ ((norm_le_pi_norm _ i).trans q) fq' b hb,
    fv e he _ ((norm_le_pi_norm _ i).trans w) fv' b hb⟩

/-- From central past signals swept with the future clocks to
compact uniform volume with readings on good centered joints (`CompactVolume`). -/
public theorem compactVolume (hN : 5 ≤ N) (hd : d = 2 ∨ d = 3) (hm : m.Pos)
    (rot : ∀ z c x, P z c x → ∀ R, IsRot R → P z c (rotatePhase R x))
    (shift : ∀ z c x, P z c x → ∀ t ∈ (m.vf d).times x, t ≤ 0 → P z c ((m.vf d).flow t x))
    {g C h : ℝ} (hg : 1 < g) (hC : 0 < C) (hh : 0 < h)
    (sweep : ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∃ c T w : ℝ, 0 < c ∧ 0 < T ∧ 0 < w ∧
      ∀ (E : ℝ) (J : Biv d), ‖(E, J)‖ ≤ B → centeredInput E J ∈ G →
        ∀ A, (∀ x, Icc 0 h ⊆ (m.vf d).times x →
          Signal m .past C T (g ^ n) x → P (centeredInput E J) c x →
          ENNReal.ofReal (h / 2) ≤ volume {u ∈ Icc 0 h | (m.vf d).flow u x ∈ A}) →
        ENNReal.ofReal w ≤ m.vol (.joint E J) A) :
    CompactVolume m G P := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let i : Fin N := ⟨0, by omega⟩
  intro p B

  -- Reading constants independent of both scales.
  let slots := insert (0 : ℝ) p.times
  obtain ⟨K, hK, read⟩ := readout hd hm slots hC (half_pos zero_lt_one) 2
  have kp := hC.trans_le hK
  obtain ⟨l, hl, u, dirs⟩ := directions p
  obtain ⟨D, hD, L, hL, gate⟩ := Miss.azimuth m hd slots p.dirs kp hl u

  -- Fix the central index / speed to fit velocity readings.
  have grow := tendsto_pow_atTop_atTop_of_one_lt hg
  have err := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp grow).inv_tendsto_atTop
  have fast := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (grow.atTop_div_const kp)
    |>.const_mul_atTop (hm i)).atTop_div_const zero_lt_two
  obtain ⟨n, fv, binary, large, c, T, w, hc, hT, hw, source⟩ :=
    ((fits_pow p hg (kp.trans_le hD)).and_eventually ((err.eventually_le_const hh).and
      ((fast.eventually (eventually_ge_atTop (B+1))).and (sweep B)))).exists
  let v := g ^ n
  have hv : 0 < v := pow_pos (zero_lt_one.trans hg) n

  -- Only now fix the translation length, fitting position readings.
  obtain ⟨M, big, fq⟩ := fits_time p (kp.trans_le hD) hv
    (max (2 * p.bound + h) ((h + C * T) * K))
  obtain ⟨late, enough⟩ := max_le_iff.mp big
  have hp := p.bound_pos
  have pos : 0 < M := by est [hp, hh, late]
  have slots_time (s : slots) : M - s.val ∈ Icc (1/2 * M) (2*M) := by
    have short : |s.val| ≤ p.bound := (Finset.mem_insert.mp s.2).elim
      (fun e => by rw [e, abs_zero]; exact hp.le) (p.short _)
    constructor <;> est [short, late, hp, hh]

  -- A common compact set and volume bound.
  let R := max (K * (M * v)) (K * v)
  obtain ⟨Q, com, sub, capture⟩ := compact_box hm hd R B
  refine ⟨c, w / L, hc, div_pos hw hL, Q, com, sub, ?_⟩
  intro E J hb level good
  let target : Set (Phase (Fin N) d) := {x | ‖x‖ ≤ R ∧ B+1 ≤ m.K x.2 ∧
    p.Hits m x ∧ P (centeredInput E J) c x}
  suffices ENNReal.ofReal (w / L) ≤ m.vol (.joint E J) target by
    exact this.trans (measure_mono_ae ((capture E J hb level).mono
      (fun _ cap hx => ⟨cap hx.1 hx.2.1, hx.2.2⟩)))

  -- Pay for rotations and use time-translation invariance.
  obtain ⟨J₀, h₀, A, charge, enter⟩ := gate E J target
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hL).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hL.le, mul_div_cancel₀ _ hL.ne']
  specialize source E J₀ (by rwa [Prod.norm_def, h₀])
  rw [show centeredInput E J₀ = centeredInput E J by simp only [centeredInput, h₀]] at source
  apply le_trans _ charge
  have flow := (hm.carries_flow (.joint E J₀) (-M)).measure_preimage A
  apply le_trans _ (flow.trans_le (measure_mono inter_subset_right))
  apply source good

  -- Half the sweep times give readings on the past tail.
  intro x times sig hx
  refine (read M h T pos hh.le hT.le ((le_div_iff₀ kp).mpr enough) x
    (fun _ => .past) (fun _ => v) (fun j => M - j.val) slots_time
    (fun _ => ⟨hv, binary, sig⟩)).trans (measure_mono ?_)
  rintro t ⟨ht, eye⟩

  -- Sweeping t then shifting launch back M is the same as
  -- shifting by t−M; rewrite the readings relative to this launch.
  have past {r} (hr : r ≤ 0) : r ∈ (m.vf d).times x := by
    simpa using sig.time (neg_nonneg.mpr hr)
  have ok : -M + t ≤ 0 := by est [late, hp, ht.2]
  have mem := past ok
  refine ⟨ht, ((m.vf d).mem_times_flow (times ht)).mpr mem, ?_⟩
  rw [mem_preimage, ← (m.vf d).flow_add (times ht) mem]
  let y := (m.vf d).flow (-M+t) x
  have slab (r : ℝ) (hr : r ≤ p.bound) : r ∈ (m.vf d).times y :=
    ((m.vf d).mem_times_flow mem).mpr (past (by est [late, hp, ht.2, hr]))
  have lit (j : slots) : Lit K M v ((m.vf d).flow j y) (Miss.Azimuth.eyes d) := by
    specialize eye j
    have short : j.val ≤ p.bound := (Finset.mem_insert.mp j.2).elim
      (fun e => by rw [e]; exact hp.le) (fun h => (abs_le.mp (p.short _ h)).2)
    rw [show Side.past.time (M - j.val) + t = j.val + (-M+t) by simp; ring,
      (m.vf d).flow_add mem (((m.vf d).mem_times_flow mem).mp (slab _ short))] at eye
    exact eye
  apply enter y M (fun _ => v) (fun j => (m.vf d).flow j y) pos
    (fun _ => hv) lit Subtype.val dirs

  -- The reading at zero ensures regular-box bounds,
  -- including a high speed. Now rotate; if that lights all
  -- requested directions, then we have the target.
  have here : Lit K M v y (Miss.Azimuth.eyes d) := by
    simpa only [(m.vf d).flow_zero] using lit ⟨0, Finset.mem_insert_self ..⟩
  intro R hR lit'
  refine ⟨?_, ?_, ?_, rot _ _ _ (shift _ _ _ hx _ mem ok) _ hR⟩
  · rw [norm_rotatePhase hR.norm_map]
    exact max_le_max here.q here.speed
  · rw [rotatePhase_snd, m.K_rotateConfig hR.norm_map]
    apply large.trans
    apply div_le_div_of_nonneg_right _ zero_le_two
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos hv kp).le
      (here.le_speed hd i) 2) (hm i).le) (hm.le_inertia _ i)
  · apply hits_of_lit _ _ fv fq
    · intro t ht
      rw [m.flow_rotatePhase hR.norm_map]
      exact lit' ⟨t, Finset.mem_insert_of_mem ht⟩
    · exact (Mass.normal_rotatePhase hR).mpr ((Mass.normal_flow mem).mpr sig.normal)
    · rw [m.times_rotatePhase hR.norm_map]
      exact fun _ hr => slab _ hr.2

end OAI.MathematicalPhysics.NewtonianGravity.One.Volume
