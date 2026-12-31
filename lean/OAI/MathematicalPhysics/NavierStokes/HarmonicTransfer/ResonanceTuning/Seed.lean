module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Projection
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.MixingEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RectificationPlate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Slab
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Attested
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Division
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField Binding Time ElasticDrive
open scoped FastPack

variable [Scale] {w : Width}

/-! ## Trial data -/

def budget := ‖As‖ * radius

def budgetD := ‖A‖ * Real.exp (-0.145)

section

private lemma isClosed_beam (w) : IsClosed {p | Beam w p} := by
  rw [show {p | Beam w p} = {p | Packet.Good w p} ∩ {p | Packet.kp p = p} by
    exact Set.ext fun _ => ⟨fun h => ⟨h.good, h.kp⟩, fun h => ⟨h.1, h.2⟩⟩]
  exact Packet.isClosed_good.inter (isClosed_eq Packet.kp.continuous continuous_id)

variable [Frozen.Data]

/-- Box constraints. -/
structure Box (w : Width) (y : Skt) : Prop where
  beam : Beam w y
  fee : Fee y budget
  fee_disp : Fee (Frozen.disp y) budgetD

lemma Box.zero : Box w 0 where
  beam := ⟨.zero, Packet.kp.map_zero⟩
  fee := loosen Packet.WOver.zero (by tfast)
  fee_disp := by rw [Frozen.disp.map_zero]; exact loosen Packet.WOver.zero (by tfast)

open Frozen (disp) in
lemma isBox (w) : IsBox {p | Box w p} where
  zero := Box.zero
  add {_ _} hp hq := by
    refine ⟨hp.beam.add hq.beam, hp.fee.add_same hq.fee, ?_⟩
    rw [disp.map_add]
    exact hp.fee_disp.add_same hq.fee_disp
  smul {a _} ha hp := by
    refine ⟨hp.beam.smul a, scale_fee hp.fee (mul_le_of_le_one_left (by tfast) ha), ?_⟩
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact scale_fee hp.fee_disp (mul_le_of_le_one_left (by tfast) ha)
  isClosed := by
    have cl (m) : IsClosed {p | Fee p m} := Packet.isClosed_wOver ..
    rw [show {p | Box w p} =
        {p | Beam w p} ∩ ({p | Fee p budget} ∩ disp ⁻¹' {p | Fee p budgetD}) by
      exact Set.ext fun _ =>
        ⟨fun h => ⟨h.beam, h.fee, h.fee_disp⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩]
    exact (isClosed_beam w).inter ((cl _).inter ((cl _).preimage disp.continuous))
  isBounded := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨budget, fun _ hp => mem_closedBall_zero_iff.mpr hp.fee.norm_const⟩

variable [Capacity] [Data]

/-- Score and error pressure (already gauge projected). -/
structure Plan where
  score : Score trios
  Y : Skt

namespace Plan

/-- Admissible trial plan. -/
structure Ready (w : Width) (r : Plan) : Prop where
  valid : r.score.Valid w
  box : Box w r.Y
  tunable : Tunable r.Y

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Analytic family of admissible plans. -/
structure Family (w : Width) (f : E → Plan) (s : Set E) : Prop where
  ready : ∀ a ∈ s, Ready w (f a)
  main (i) : RigOn (fun a => (f a).score.1 i) s
  aux (i) : RigOn (fun a => (f a).score.2 i) s
  rig_Y : RigOn (fun a => (f a).Y) s

/-! ## Emission, seed and engine prescriptions -/

open Classical in
/-- Feedback samples in spinning amplitude units. -/
def x (r : Plan) : Mix.Source trios :=
  fun i n => if h : trios.Spin i ∧ |n| = |trios.m i.1| then
    As⁻¹ • sample r.Y ⟨i, n, h.1, h.2⟩ 0 else 0

variable [Division]

/-- Prescribed resonant amplitudes (in pressure units), zero-shift only. -/
def table (r : Plan) : Table :=
  fun a => Pack.single 0 (As • Mix.emit r.x a.i a.n)

/-- Emitted pressure component. -/
def impulse (r : Plan) : Skt := sing r.table

/-- Controller wave required on the edge (for both orientations); this
is its axial envelope at the bent frequency. -/
def control (r : Plan) (i j : trios.Idx) : TrigonometricField slab :=
  pref i j • (TrigonometricField.fst (Mix.edge r.x i j) * θ i)

/-- Intended envelope. -/
def script (r : Plan) : trios.Seed → TrigonometricField slab
  | .prim i => A • (TrigonometricField.fst alpha * r.score.1 i)
  | .mate i => A • (TrigonometricField.fst alpha * r.score.2 i)
  | .edge e => r.control (trios.root e) (trios.leaf e)

def half (r : Plan) : Skt :=
  ∑ a, Pack.single (trios.seed a) (demod (-(trios.seedFreq a)) (r.script a))

/-- The seed packet (positive side and conjugate). -/
def seed (r : Plan) : Skt := Rectification.both r.half

/-!
### The trial engine input

The pressure combines seeded waves, impulse waves and error. Choose
the K-part of the grating to compensate the dispersion of the seeded
waves. It has special spectral properties, even in the wide solve
(see `Programmed`).
-/

/-- Non-seed part. -/
def surge (r : Plan) := r.impulse + r.Y

/-- Trial K-pressure. -/
def p (r : Plan) := r.seed + r.surge

/-- K grating. -/
def b (r : Plan) := (-K⁻¹) • Frozen.disp r.seed

/-- Total grating including plate. -/
def gr [Plate] (r : Plan) := r.b + -Plate.data

/-- Engine input. -/
def input [Plate] (r : Plan) (d : Feed) : Input := (d, r.p, r.gr)

lemma cancel (r : Plan) : K • r.b = -Frozen.disp r.seed := by
  rw [b, neg_smul, smul_neg, smul_inv_smul₀ (by tfast)]

/-! ## Feedback conditions -/

omit [Division]
variable {r : Plan}

lemma Ready.sample_Y (hr : Ready w r) (a : Slot) (σ : ℚ) :
    sample r.Y a σ = if σ = 0 then As • r.x a.i a.n else 0 := by
  split
  · subst σ
    rw [x, dite_eq_left ⟨a.spin, a.angle⟩, smul_inv_smul₀ As_ne]
  · exact hr.tunable _ _ ‹_›

/-- Sampled feedback is admissible in the finite-dimensional mixing problem. -/
lemma Ready.mix [Binding.Law] (hr : Ready w r) : Mix.Input w r.x := by
  have hs := sample_voices hr.box.beam hr.box.fee
  constructor
  · intro i n
    rw [x]
    split
    · rename_i h
      have hc := hs.charged ⟨i, n, h.1, h.2⟩ 0
      exact (hc.smul_real _).mono (by tfast)
    · exact Charged.zero.mono (by tfast)
  · intro hw i n hn
    rw [x]
    split
    · rw [hs.narrow hw, smul_zero]
      exact fun e => hn (congrArg Label.m e)
    · rfl

end Plan

variable [Binding.Law] [Frozen.Moves] [Inverse]

lemma Box.gauge {p} (hp : Box w p) : Box w (gauge p) :=
  let h := spillover_voices hp.beam hp.fee
  ⟨h.beam, h.fee, loosen h.fee_disp (by tfast)⟩

lemma Box.project {p} (hp : Box w p) : Box w (project p) :=
  (isBox w).sub hp hp.gauge

/-- Making a plan from boxed input. -/
lemma Plan.ready {p} (hp : Box w p) {s : Score trios} (hs : s.Valid w) :
    Ready w ⟨s, project p⟩ := ⟨hs, hp.project, project_tunable p⟩

end

/-!
## Seeded waves

Plan axisymmetric waves in addition to the impulses. These include
the controller adjustments for resonance. The axial tuning for a
cross-controller need not coincide with the controller frequency:
hence we check pulse conditions at two frequencies (the narrow
axial rate holds at only one of them). In the narrow solve
cross-controllers are absent.
-/

def seedBudget := ‖A‖ * ‖J‖

/-- Admissible coefficient on a seed line, centered at a (possibly
different) prescribed frequency. -/
structure Motif (w : Width) (l k : Label) (u : TrigonometricField slab) (r : ℝ) : Prop where
  timeRate : Rectification.TR w (demod k u)
  fine : Rectification.ZR ‖rho‖ (demod k u)
  short {t z} : t ∈ timeTile.dom → ‖X‖ < ‖z‖ → u (t, z) = 0
  wait {t} : t ∈ timeTile.dom → t ≤ -(3 * emissionTimescale) → ∀ z, u (t, z) = 0
  fair {t} : t ∈ timeTile.dom → Fair l t u r

namespace Motif

variable {l k : Label} {u : TrigonometricField slab} {r : ℝ}

lemma mono (h : Motif w l k u r) {r'} (hr : r ≤ r') : Motif w l k u r' :=
  {h with fair := fun ht => (h.fair ht).mono hr}

lemma pulse (h : Motif w l k u r) : Pulse w (demod k u) :=
  ⟨h.timeRate, h.fine.relax (norm_nonneg _) w.rho_le_zMax,
    fun ht hz => (demod_eq_zero ..).mpr (h.short ht (lt_of_le_of_lt (by tfast) hz))⟩

lemma zenv (h : Motif w l k u r) : Rectification.ZR ‖rho‖ (TrigonometricField.zenv .narrow k u) :=
  (demod_z_iff ..).mp h.fine

lemma push [Capacity] [Data] [Law] (h : Motif w l k u r) :
    Motif w l k (push l u) r where
  timeRate := (Law.moves_push.pulse _ h.pulse).t
  fine := (demod_z_iff ..).mpr (Law.moves_push.zrate _ h.zenv)
  short {t z} ht hz := Law.moves_push.localizes _ ht (fun y hy => h.short ht (by
    by_contra! le
    exact hz.not_ge (um_pass (um_symm hy) le)))
  wait ht he z := Law.moves_push.localizes _ ht (fun _ _ => h.wait ht he _)
  fair ht z := (Law.bounds ht (h.fair ht) z).saturated _ h.pulse h.zenv

end Motif

lemma Motif.scale {l k u r} (h : Motif w l k u r) {a : 𝓡} (ha : ‖a‖ ≤ 1) :
    Motif w l k (a • u) r where
  timeRate := by
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact Rectification.rate_smul h.timeRate _
  fine := by
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact Rectification.rate_smul h.fine _
  short ht hz := by rw [TrigonometricField.smul_apply, h.short ht hz, smul_zero]
  wait ht he z := by rw [TrigonometricField.smul_apply, h.wait ht he, smul_zero]
  fair ht z := by
    rw [TrigonometricField.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (h.fair ht z)

private lemma motif {l k : Label} {a : 𝓡} {u v : TrigonometricField slab}
    {c : TrigonometricField timeTile} {r : ℝ}
    (he : demod k u = a • (TrigonometricField.fst c * v))
    (vt : Rectification.TR w v)
    (vz : Rectification.ZR ‖rho‖ v)
    (short : ∀ t ∈ timeTile.dom, ∀ z, ‖X‖ < ‖z‖ → v (t, z) = 0)
    (ct : Cap.Slow w c)
    (wait : ∀ t ∈ timeTile.dom, t ≤ -(3 * emissionTimescale) → c t = 0)
    (bound : ∀ t ∈ timeTile.dom, ‖c t‖ ≤ (rampWeight t).eval l)
    (size : ‖a‖ * ‖v‖ ≤ r) : Motif w l k u r where
  timeRate := by
    rw [he]
    exact Rectification.rate_smul ((Rectification.rate_t_fst ct).mul vt) _
  fine := by
    rw [he]
    exact Rectification.rate_smul ((Rectification.ZR.fst c (norm_nonneg _)).mul vz) a
  short ht hz := by
    rw [← demod_eq_zero k, he, TrigonometricField.smul_apply, TrigonometricField.mul_apply,
      short _ ht _ hz, mul_zero, smul_zero]
  wait ht he' z := by
    rw [← demod_eq_zero k, he, TrigonometricField.smul_apply, TrigonometricField.mul_apply,
      time_value ht, wait _ ht he', zero_mul, smul_zero]
  fair ht z := by
    rw [← norm_demod_apply k, he, TrigonometricField.smul_apply,
      TrigonometricField.mul_apply, time_value ht,
      norm_smul, norm_mul, mul_left_comm]
    exact mul_le_mul (bound _ ht)
      ((mul_le_mul_of_nonneg_left (TrigonometricField.norm_apply_le ..) (norm_nonneg _)).trans size)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Wt.nonneg_eval ..)

private lemma motif_note {l} {u v : TrigonometricField slab}
    (he : demod l u = A • (TrigonometricField.fst alpha * v))
    (hv : Note w v) : Motif w l l u seedBudget := by
  refine motif he hv.t hv.z ?_ (slow_alpha w) (fun _ => alpha_wait) ?_
    ((mul_le_mul_of_nonneg_left hv.size (norm_nonneg _)).trans (by tfast))
  · intro t ht z hz
    by_contra hn
    exact hz.not_ge ((hv.short _ ⟨ht, trivial⟩ hn).trans (by tfast))
  · intro t ht
    rw [norm_alpha_eq ht]
    exact Wt.le_eval ..

variable [Capacity]

/-- Purely seeded wave. -/
structure Script (w : Width) (q : Skt) : Prop extends Foot trios.seed q where
  motif (a) : Motif w (trios.seed a) (trios.seedFreq a) (q (trios.seed a)) seedBudget
  narrow : w = .narrow → ∀ a, trios.seedFreq a ≠ trios.seed a → q (trios.seed a) = 0

namespace Script

variable {q : Skt} (h : Script w q)
include h

lemma beam : Beam w q := by
  refine h.toFoot.beam (fun a => (trios.active_seed a).isK) ?_
    (fun a _ => (h.motif a).wait)
  intro a
  exact retune (h.motif a).pulse (trios.tl_seedFreq a) (fun hw e => h.narrow hw a e.symm)

lemma fee : Fee q seedBudget :=
  h.toFoot.fee (by tfast) (fun a _ => (h.motif a).fair)

lemma short {t z} (ht : t ∈ timeTile.dom) (hz : ‖X‖ < ‖z‖) :
    ∀ l, q l (t, z) = 0 :=
  h.toFoot.at_zero (fun a => (h.motif a).short ht hz)

lemma wait {t} (ht : t ∈ timeTile.dom) (he : t ≤ -(3 * emissionTimescale)) (z) :
    ∀ l, q l (t, z) = 0 :=
  h.toFoot.at_zero (fun a => (h.motif a).wait ht he z)

lemma disp [Data] [Law] [Frozen.Data] [Frozen.Moves] [Inverse] :
    Script w (Frozen.disp q) where
  toFoot := h.toFoot.dispersed h.beam
  motif a := by
    rw [h.beam.disp_coeff]
    exact (h.motif a).push
  narrow hw a hne := by rw [h.beam.disp_coeff, h.narrow hw a hne, ContinuousLinearMap.map_zero]

variable {l : Label}

lemma scale {a : 𝓡} (ha : ‖a‖ ≤ 1) : Script w (a • q) where
  toFoot := h.toFoot.smul a
  motif i := (h.motif i).scale ha
  narrow hw i he := by rw [Pack.smul_apply, h.narrow hw i he, smul_zero]

lemma cases (hl : q l ≠ 0) : ∃ i, l = trios.seed i ∨ l = -(trios.seed i) := by
  by_contra! hn
  exact hl (h.off hn)

lemma axis (hl : q l ≠ 0) : Label.m l = 0 := by
  obtain ⟨i, rfl | rfl⟩ := h.cases hl <;> simp

lemma pureWave (hl : q l ≠ 0) : trios.PureWave l := .inr (h.cases hl)

lemma active (hl : q l ≠ 0) : trios.Active l := (h.pureWave hl).active

lemma dark (hl : trios.Selected l) : q l = 0 := by
  by_contra hn
  exact hl.m_ne (h.axis hn)

lemma pedigree (hw : w = .narrow) (hl : q l ≠ 0) :
    ∃ i, l = trios.aux i ∨ l = -(trios.aux i) := by
  have pos (i) (hi : q (trios.seed i) ≠ 0) : trios.seedFreq i = trios.seed i :=
    by_contra fun hn => hi (h.narrow hw i hn)
  obtain ⟨i, rfl | rfl⟩ := h.cases hl
  · exact ⟨⟨i, pos i hl⟩, .inl rfl⟩
  · rw [mirror h.real, star_ne_zero] at hl
    exact ⟨⟨i, pos i hl⟩, .inr rfl⟩

lemma program {b : Skt} (hb : Packet.kp b = q) : Programmed w b := by
  classical
  have e (i) (hi : Label.isK i) : b i = q i := by
    rw [← hb, Packet.kp_apply, ite_eq_left hi]
  constructor
  · intro i hi
    rw [e i hi]
    intro hn
    obtain ⟨a, rfl | rfl⟩ := h.cases hn
    · exact ⟨_, trios.tl_seedFreq a, trios.shift_seedFreq a, (h.motif a).zenv⟩
    · refine ⟨-(trios.seedFreq a), by simp [trios.tl_seedFreq],
        by simp [trios.shift_seedFreq], (demod_z_iff ..).mp ?_⟩
      rw [mirror h.real, demod_star, neg_neg]
      exact (h.motif a).fine.star
  · rintro i hi ⟨t, z⟩ ht
    rw [e i hi]
    intro hn
    by_contra! he
    exact hn (h.short ht.1 (lt_of_le_of_lt (by tfast) he) i)
  · intro hw i hi
    rw [e i hi]
    exact h.pedigree hw

lemma grating (hf : Fee q ‖A * J / K‖) : Grating w q where
  toGrateShape := .of_K h.beam.good.macro (fun _ hl => (h.active hl).isK)
  silent := h.beam.good.silent
  window := by
    rintro l ⟨t, z⟩ ht hn
    by_contra! he
    exact hn (h.wait ht.1 (he.le.trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (by norm_num) (by tfast)))) z l)
  axis _ := h.axis
  size x hx hs i := by
    by_cases hi : q i = 0
    · rw [hi]
      exact (Grating.zero (w := w)).size x hx hs i
    rw [Cost.eval_k _ (h.active hi).isK]
    have v := hf x hx hs i
    rw [Cost.eval_const] at v
    exact v

end Script

variable [Data] [Division]

namespace Plan

/-! ## Reading out the exact seed -/

lemma foot (r : Plan) : Foot Slot.key r.impulse := foot_sing _

lemma table_slot (r : Plan) (a : Slot) (σ : ℚ) :
    r.table a σ = if σ = 0 then As • Mix.emit r.x a.i a.n else 0 := by
  simp only [table, Pack.single_apply, eq_comm]

variable (r : Plan)

lemma half_off (l) (h : ∀ a, l ≠ trios.seed a) : r.half l = 0 := by
  classical
  rw [half, Pack.sum_apply]
  exact Finset.sum_eq_zero fun a _ => by rw [Pack.single_apply, ite_eq_right (h a).symm]

lemma seed_foot : Foot trios.seed r.seed :=
  foot_both r.half_off

lemma seed_eq (a) :
    demod (trios.seedFreq a) (r.seed (trios.seed a)) = r.script a := by
  classical
  rw [seed, both_eq (r.half_off _ (fun a' => (trios.seed_ne_neg a' a).symm)),
      half, Pack.sum_apply, Finset.sum_eq_single a]
  · rw [Pack.single_self, demod_neg']
  · intro b _ h
    rw [Pack.single_apply, ite_eq_right (fun e => h (trios.seed_injective e))]
  · exact fun h => (h (Finset.mem_univ _)).elim

variable {i j : trios.Idx}

lemma primary_eq (hi : ¬trios.Spin i) :
    demod (trios.primary i) (r.seed (trios.primary i)) =
      A • (TrigonometricField.fst alpha * r.score.1 i) := by
  simpa only [FrequencyGraph.seed, FrequencyGraph.seedFreq, script] using r.seed_eq (.prim ⟨i, hi⟩)

lemma partner_eq (i : trios.Idx) :
    demod (trios.partner i) (r.seed (trios.partner i)) =
      A • (TrigonometricField.fst alpha * r.score.2 i) := by
  simpa only [FrequencyGraph.seed, FrequencyGraph.seedFreq, script] using r.seed_eq (.mate i)

variable [Law]

lemma control_symm (h : trios.Adj i j) : star (r.control i j) = r.control j i := by
  rw [control, star_smul, star_trivial, pref_symm, star_mul', Law.star_θ h,
    Rectification.star_fst, Mix.edge_star h, control]

lemma ctrl_eq (h : trios.Adj i j) :
    demod (trios.bent i j) (r.seed (trios.ctrl i j)) = r.control i j := by
  have pos (e) : demod (trios.bent (trios.root e) (trios.leaf e))
      (r.seed (trios.ctrl (trios.root e) (trios.leaf e))) =
        r.control (trios.root e) (trios.leaf e) := by
    simpa only [FrequencyGraph.seed, FrequencyGraph.seedFreq, script] using r.seed_eq (.edge e)
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.edge
  · exact pos e
  · rw [← trios.neg_ctrl, mirror r.seed_foot.real, demod_star, FrequencyGraph.bent, neg_sub,
      ← r.control_symm h.symm]
    exact congrArg star (pos e)

/-! ## Families: analytic dependence -/

variable [Frozen.Data] [DivisionLaw]

namespace Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {s : Set E} {f : E → Plan} (h : Family w f s)
include h

omit [Division] [Law] [DivisionLaw] in
lemma rig_x (i n) : RigOn (fun a => (f a).x i n) s := by
  by_cases hi : trios.Spin i ∧ |n| = |trios.m i.1|
  · simp only [x, dite_eq_left hi, sample_apply]
    exact (RigOn.const _).smul ((h.rig_Y.cmap (Pack.proj ..)).cmap (readout i))
  · simp only [x, dite_eq_right hi]
    exact RigOn.const _

lemma rig_edge (i j) :
    RigOn (fun a => Mix.edge (f a).x i j) s :=
  Mix.rig_edge (fun _ ha => (h.ready _ ha).mix) h.rig_x ..

lemma rig_impulse : RigOn (fun a => (f a).impulse) s := by
  unfold impulse
  refine rig_sing (fun i => ?_)
  have g := Mix.rig_emit (fun _ ha => (h.ready _ ha).mix) h.rig_x i.i i.n
  unfold table
  exact ((RigOn.const As).smul g).cmap (Pack.singleL 𝓒 (0 : ℚ))

lemma rig_script (a) : RigOn (fun x => (f x).script a) s := by
  rcases a with i | i | e <;> simp only [script, control]
  · exact (RigOn.const _).smul ((RigOn.const _).mul (h.main _))
  · exact (RigOn.const _).smul ((RigOn.const _).mul (h.aux _))
  · have g := (h.rig_edge (trios.root e) (trios.leaf e)).cmap
      (TrigonometricField.fst : TrigonometricField timeTile →L[𝓒] TrigonometricField slab)
    exact (RigOn.const _).smul (g.mul (RigOn.const _))

lemma rig_seed : RigOn (fun x => (f x).seed) s := by
  have g : RigOn (fun x => (f x).half) s := by
    unfold half
    exact RigOn.sum _ (fun a _ =>
      ((h.rig_script a).cmap (demod (-(trios.seedFreq a)))).cmap
        (Pack.singleL 𝓒 (trios.seed a)))
  exact g.add g.star

lemma rig_p : RigOn (fun a => (f a).p) s := by
  unfold p surge
  exact h.rig_seed.add (h.rig_impulse.add h.rig_Y)

lemma rig_b : RigOn (fun a => (f a).b) s := by
  unfold b
  exact (RigOn.const _).smul (h.rig_seed.cmap Frozen.disp)

lemma rig_input [Plate] {d : E → Feed} (hd : RigOn d s) :
    RigOn (fun a => (f a).input (d a)) s := by
  unfold input gr
  exact hd.prodMk (h.rig_p.prodMk (h.rig_b.add (RigOn.const _)))

end Family

/-! ## Trial estimates -/

namespace Ready
variable {r : Plan} (hr : Ready w r)
include hr

/-! ### Impulses -/

lemma voices : Voices w ‖As‖ r.table where
  nonneg := norm_nonneg _
  charged a σ := by
    rw [table_slot]
    split
    · have h : Charged w 1 (Mix.emit r.x a.i a.n) :=
        ⟨hr.mix.emit_slow .., fun t _ => by rw [one_mul]; exact hr.mix.emit_bound ..⟩
      exact (h.smul_real _).mono (mul_one _).le
    · exact Charged.zero.mono (norm_nonneg _)
  narrow hw a σ h := by
    rw [table_slot]
    split
    · subst σ
      have hn : a.n ≠ trios.m a.i.1 := fun e => h (by rw [Slot.key_eq, e]; rfl)
      rw [Mix.emit_narrow (hr.mix.narrow hw) _ _ hn, smul_zero]
    · rfl

lemma beam_impulse : Beam w r.impulse := hr.voices.beam

lemma fee_impulse : Fee r.impulse ‖As‖ := hr.voices.fee

/-- Approximation on an assigned line, relative to current activation. -/
lemma main_impulse {i} (hi : trios.Spin i) {t} (ht : t ∈ timeTile.dom) (z) :
    ‖demod (trios.primary i) (r.impulse (trios.primary i)) (t, z) - amp t • g i (t, z)‖ ≤
      ‖amp t‖ * wobble := by
  let a : Slot := ⟨i, trios.m i.1, hi, rfl⟩
  have he : ‖r.table a 0 t - amp t‖ ≤ ‖amp t‖ * wobble := by
    have hx := hr.mix.emit_near i (trios.m i.1) t
    rw [Mix.wanted, ite_eq_left rfl, TrigonometricField.one_apply, mul_one] at hx
    rw [table_slot, ite_eq_left rfl, TrigonometricField.smul_apply, amp_eq ht, ← smul_sub, norm_smul,
      norm_amp ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  change ‖demod _ (sing r.table (Slot.key (a, 0))) (t, z) - _‖ ≤ _
  rw [sing_key, tone_eq, demod_neg', TrigonometricField.mul_apply, time_value ht,
    Algebra.smul_def, ← sub_mul]
  exact um_mul_right he ((TrigonometricField.norm_apply_le ..).trans (Law.wave hi).bound_g)

/-- Suppression on other lines. -/
lemma off_impulse :
    ∀ l, ¬trios.Resonant l → ‖r.impulse l‖ ≤ ‖As‖ * wobble := by
  refine r.foot.check ?_ ?_ ?_
  · intro l e _
    rw [e, norm_zero]
    tfast
  · intro l e h hl
    rw [e, norm_star]
    exact h (fun h => hl h.neg)
  · rintro ⟨a, σ⟩ h
    rw [impulse, sing_key, table_slot]
    split
    · subst σ
      have hn : a.n ≠ trios.m a.i.1 :=
        fun e => h ((trios.resonant_at ..).mpr ⟨a.spin, e, rfl⟩)
      apply TrigonometricField.norm_le
      rintro ⟨t, z⟩ ht
      apply (norm_tone a.spin _ ht.1 _).trans
      rw [TrigonometricField.smul_apply, norm_smul]
      have hx := hr.mix.emit_near a.i a.n t
      rw [Mix.wanted, ite_eq_right hn, TrigonometricField.zero_apply, mul_zero, sub_zero] at hx
      exact mul_le_mul_of_nonneg_left (hx.trans (mul_le_of_le_one_left (by tfast)
        ((TrigonometricField.norm_apply_le ..).trans norm_alpha))) (norm_nonneg _)
    · rw [ContinuousLinearMap.map_zero, norm_zero]
      tfast

lemma fee_disp_impulse [Frozen.Moves] [Inverse] :
    Fee (Frozen.disp r.impulse) (‖jump‖ * ‖As‖) := hr.voices.fee_disp

/-! ### Seeds -/

/-- Sharper size for the controller. -/
lemma ctrl_motif (h : trios.Adj i j) :
    Motif w (trios.ctrl i j) (trios.bent i j) (r.seed (trios.ctrl i j)) ‖drive‖ := by
  have hw := Law.wave h.spin
  have he := r.ctrl_eq h
  rw [control] at he
  refine motif he (hw.pulse_θ.widen w).t hw.pulse_θ.z ?_ (hr.mix.edge_slow i j)
    (fun _ ht he => Mix.edge_off ht he i j) ?_ ?_
  · intro t ht z hz
    exact hw.θ_short ht (lt_of_le_of_lt (by tfast) hz)
  · intro t ht
    rw [Wt.neutral _ (trios.charge_ctrl i j)]
    exact (TrigonometricField.norm_apply_le ..).trans (hr.mix.edge_norm ..)
  · rw [norm_pref h]
    exact mul_le_of_le_one_right (norm_nonneg _) hw.bound_θ

omit [DivisionLaw] in
lemma cross (hw : w = .narrow) (h : trios.Adj i j) (hne : i.1 ≠ j.1) :
    r.seed (trios.ctrl i j) = 0 := by
  rw [← norm_eq_zero, ← norm_demod (trios.bent i j), r.ctrl_eq h, control,
    Mix.edge_narrow (hr.mix.narrow hw) (mt h.m_eq.mp hne),
    map_zero, zero_mul, smul_zero, norm_zero]

lemma script_seed : Script w r.seed where
  toFoot := r.seed_foot
  motif a := by
    rcases a with i | i | e <;> simp only [FrequencyGraph.seed, FrequencyGraph.seedFreq]
    · exact motif_note (r.primary_eq i.property) (hr.valid.main _)
    · exact motif_note (r.partner_eq _) (hr.valid.aux _)
    · exact (hr.ctrl_motif (trios.arrow e).adj).mono (by tfast)
  narrow hw a h := by
    rcases a with i | i | e
    · exact (h rfl).elim
    · exact (h rfl).elim
    · have he := (trios.arrow e).adj
      rw [FrequencyGraph.seed]
      exact hr.cross hw he (mt he.bent_eq.mpr h)

/-! ### Engine input -/

lemma beam_surge : Beam w r.surge := hr.beam_impulse.add hr.box.beam

lemma fee_surge : Fee r.surge ‖As‖ :=
  hr.fee_impulse.add_same (loosen hr.box.fee (by tfast))

lemma beam_p : Beam w r.p :=
  hr.script_seed.beam.add hr.beam_surge

lemma fee_p : Fee r.p seedBudget :=
  hr.script_seed.fee.add_same (loosen hr.fee_surge (by tfast))

variable [Frozen.Moves] [Inverse]

lemma fee_disp_surge : Fee (Frozen.disp r.surge) budgetD := by
  rw [surge, Frozen.disp.map_add]
  exact (loosen hr.fee_disp_impulse (by tfast)).add_same hr.box.fee_disp

lemma script_b : Script w r.b :=
  hr.script_seed.disp.scale (by rw [norm_neg]; tfast)

lemma fee_Kb : Fee (K • r.b) seedBudget := by
  rw [cancel]
  exact hr.script_seed.disp.fee.neg

lemma grating : Grating w r.b := by
  apply hr.script_b.grating
  exact scale_fee (a := -K⁻¹) hr.script_seed.disp.fee (by rw [norm_neg]; tfast)

variable [Plate] [PlateLaw]

lemma kp : Packet.kp r.gr = r.b := by
  rw [gr, Packet.kp.map_add, hr.script_b.beam.kp]
  suffices Packet.kp (-Plate.data) = 0 by rw [this, add_zero]
  classical
  refine Pack.ext (fun l => ?_)
  rw [Packet.kp_apply, Pack.zero_apply]
  split
  · rename_i hk
    by_contra hn
    exact hk (PlateLaw.legal.isD hn).1
  · rfl

lemma plate : r.gr.part Label.isD = -Plate.data := by
  classical
  refine Pack.ext (fun l => ?_)
  rw [Pack.part_apply]
  split
  · rename_i hd
    rw [gr, Pack.add_apply, Packet.kp_off hr.script_b.beam.kp hd.not_isK, zero_add]
  · rename_i hd
    symm
    by_contra hn
    exact hd (PlateLaw.legal.isD hn)

lemma program : Programmed w r.gr := hr.script_b.program hr.kp

lemma input_ok {d : Feed} (hd : d.OK w tol) : (r.input d).OK w where
  feed := hd
  Pk := hr.beam_p.good
  kp := hr.beam_p.kp
  pk_le := loosen hr.fee_p (by tfast)
  gr := hr.grating.add (PlateLaw.legal.grating.widen _)
  gr_real := by
    change star r.gr = r.gr
    rw [gr, star_add, hr.script_b.real, star_neg, PlateLaw.real]

end Ready

end Plan

end HarmonicTransfer.ResonanceTuning

end

end OAI.MathematicalPhysics.NavierStokes
