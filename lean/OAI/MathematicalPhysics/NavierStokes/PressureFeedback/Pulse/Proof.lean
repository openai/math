module

public import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
public import OAI.Analysis.AsymptoticField.Param
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Scores
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Concert
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.PlaneBooks


open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section EnergyLift

/-!
## Isotropic energy lift (§RO.e)

Ordinary orders lift to energy stresses with the right valuation
for their axial part. For the old spin this axial value is the
work baseline exactly.
-/

variable [Scale] [p : Params]

open Route
open scoped Rates

section
omit [Params]

/-- Integrated strain contraction: required trace budget. -/
def Scene.earn (s : Scene) (Z : StressField) (x : AsymptoticVector3) (t : 𝓡) :=
  intervalIntegral s.run.launch t (fun v => strain (s.grad x v) (Z (v, x)))

/-- Isotropic lift. -/
def Scene.ask (s : Scene) (Z : StressField) (p : 𝓡 × AsymptoticVector3) :=
  Z p + ((s.earn Z p.2 p.1 - (Z p).trace) * (3 : 𝓡)⁻¹) • 1

theorem Scene.ask_trace (s : Scene) (Z : StressField) (x t) :
    (s.ask Z (t, x)).trace = s.earn Z x t := by
  rw [ask, trace_add, trace_smul, smul_eq_mul, show (1 : AsymptoticMatrix3).trace = 3 by simp]
  dsimp
  ring

end

namespace Session

variable [Separated p]
variable {s : Scene} {δ : ℝ} {W : Set AsymptoticVector3} {c : Charge}
variable (h : Session s c δ W)
include h

variable {Z : StressField}

theorem file_ask (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (s.ask Z) := by
  have a := (h.primitive (h.file_strain hz)).loan
  unfold Scene.ask Scene.earn
  exact (hz.loan.add (((a.sub hz.loan.trace).mul (LineExtensionBound.const _ _)).smul
    (LineExtensionBound.const _ _))).filed

theorem sound_ask (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z)
    (hs : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, (Z (t, x)).IsSymm) :
    Sound s (s.ask Z) := by
  intro x hx
  refine ⟨fun t ht => (hs x hx t ht).add (Matrix.isSymm_one.smul _), fun t ht => ?_⟩
  have d := cd_intervalIntegral h.run.openness h.run.ord (h.reg (h.file_strain hz) hx) h.run.launch ht
  simp only [Scene.ask_trace]
  rw [Scene.ask, strain_add, strain_smul, h.good.strain_one hx ht, mul_zero, add_zero]
  exact HasRegularDerivAlongAt.hasDerivAt d

variable {x : AsymptoticVector3} {t : 𝓡} {A : ℝ}

omit [Separated p] h p in
theorem zero_ask (hz : ∀ v ∈ uIcc s.run.launch t, Z (v, x) = 0) :
    s.ask Z (t, x) = 0 := by
  have e : s.earn Z x t = 0 := by
    apply intervalIntegral_eq_zero_of_uIcc
    intro v hv
    simp [hz v hv, strain]
  simp [Scene.ask, e, hz _ right_mem_uIcc]

theorem earn_fee (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z)
    (hb : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, ‖Z (t, x)‖ ≤ A)
    (hx : x ∈ s.run.Ω) {R t u} (ht : s.run.At R t) (hu : s.run.At R u) :
    fee t u (s.earn Z x) ≤ cost 307 * A :=
  h.run.fee_intervalIntegral (h.reg (h.file_strain hz) hx).ni ht hu (fun v hv _ => by
    unfold strain
    trop [hb x hx v hv, (h.good.sizes x hx v hv).grad])

omit [Separated p] in
theorem launch_le : s.run.launch ≤ s.run.axial + s.run.gap :=
  (h.run.left h.run.axial).le.trans (le_add_of_nonneg_right h.run.gap_pos.le)

/-- Common lift argument. A controlled new or old stress, zero through
the axial buffer, goes through provided it also meets the axial valuation.
For the fourth-power decay in the entry fee it is enough to use that the
whole lift (including the primitive) is still zero at deep times. -/
private theorem prepare (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z)
    (hs : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, (Z (t, x)).IsSymm)
    (hq : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, t ≤ s.run.axial + s.run.gap → Z (t, x) = 0)
    (hf : ∀ x ∈ s.run.Ω, ∀ R t u, s.run.At R t → s.run.At R u →
      fee t u (fun v => Z (v, x)) ≤ cost 316.5)
    {m} (track : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U,
      Tracks m (c.baseline s (t, x)) (level s (s.ask Z) (t, x))) :
    Ask s c δ W m (s.ask Z) := by
  have quiet x (hx : x ∈ s.run.Ω) t (ht : t ∈ s.run.U) (he : t ≤ s.run.axial + s.run.gap) :
      s.ask Z (t, x) = 0 :=
    zero_ask (fun v hv => hq x hx v (h.run.ord.uIcc_subset h.run.launch ht hv)
      (hv.2.trans (max_le h.launch_le he)))
  refine ⟨⟨h.file_ask hz, ?_⟩, h.sound_ask hz hs, quiet, track⟩
  intro x R t u hx ht hu
  by_cases hh : R ≤ cost 307
  · have eb := h.earn_fee hz (fun x hx t ht =>
      fee_left (hf x hx _ _ _ (at_depth ht) (at_depth ht))) hx ht hu
    unfold Scene.ask
    trop [hf x hx _ _ _ ht hu, eb, h.run.one_le ht, hh]
  · have q {v} (hv : s.run.At R v) : s.ask Z (v, x) = 0 := by
      have e : v < s.run.axial := lt_of_not_ge (fun ge =>
        hh (hv.eq.ge.trans ((h.run.past h.run.axial hv.mem ge).trans (by tfast))))
      exact quiet x hx v hv.mem (e.le.trans (le_add_of_nonneg_right h.run.gap_pos.le))
    dsimp only [fee]
    rw [q ht, q hu]
    trop [h.run.one_le ht]

/-- New axial value is covered in valuation by the baseline. -/
theorem ask_new (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z) (ho : Ordinary s c Z A) :
    Ask s c δ W (some A) (s.ask Z) := by
  refine h.prepare hz ho.symm (fun x hx t ht he => by
    by_contra z
    exact (ho.support x hx t ht z).2.not_ge (he.trans h.charge.activate)) ?_ ?_
  · intro x hx R t u ht hu
    exact h.run.fee_from_dirDerivWithin (h.reg hz hx) ht hu
      (fun _ hv => (ho.size x hx _ hv.mem).trans (ho.price.2.trans (by tfast)))
      (fun _ hv => ho.deriv x hx _ hv.mem)
  · intro x hx t ht
    change ‖_‖ ≤ _
    by_cases q : ∀ v ∈ uIcc s.run.launch t, Z (v, x) = 0
    · rw [level, zero_ask q, axial, zero_mulVec, dotProduct_zero]
      trop [ho.price.1]
    push Not at q
    obtain ⟨v, hv, z⟩ := q
    obtain ⟨ha, he⟩ := ho.support x hx v (h.run.ord.uIcc_subset h.run.launch ht hv) z
    have htv : c.activate ≤ t := by
      exact le_of_lt (lt_of_lt_of_le he ((le_max_iff.mp hv.2).resolve_left fun hvt =>
        he.not_ge (hvt.trans (h.launch_le.trans h.charge.activate))))
    have b := h.charge.full x hx ha t ht htv
    have e := fee_left (h.earn_fee hz ho.size hx (at_depth ht) (at_depth ht))
    have g := h.good.poise hx (at_depth ht) (at_depth ht)
    simp only [Charge.baseline, ha, level, axial, Scene.ask]
    trop [b, e, ho.price.1, ho.size x hx t ht, fee_left g.hat_d]

omit [Separated p] in
theorem target (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    c.target s (t, x) =
      (c.spin t * c.a x * (s.frame x t).D) • screen (s.frame x t) := by
  simp only [Charge.target, screen_projector (h.good.frame_valid hx ht)]

theorem file_old : MovingDomain.HasLineExtensionBound (s.desk δ W) (c.target s) :=
  (((h.spin.loan.mul (h.base h.charge.a.filed).loan).mul h.plot.D.loan).smul
    h.file_screen.loan).filed.congr (fun ⟨_, _⟩ hp => h.target hp.2 hp.1)

omit [Separated p] in
theorem spin_start : c.spin s.run.launch = 0 :=
  h.charge.start _ h.run.launch h.launch_le

/-- Integration by parts: for the old stress the trace budget is
the trace plus three times the work baseline. -/
theorem earn_old (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    s.earn (c.target s) x t =
      2 * (c.spin t * c.a x * (s.frame x t).D) - 2 * c.a x * c.work s x t := by
  have rd := h.reg h.plot.D hx
  have rs : RegularOn c.spin s.run.U := h.reg h.spin hx
  have rw := h.reg h.file_power hx
  have ri : RegularOn (c.work s x) s.run.U :=
    rw.intervalIntegral_right h.run.openness h.run.ord h.run.launch
  let f u := 2 * (c.spin u * c.a x * (s.frame x u).D) - 2 * c.a x * c.work s x u
  have r : RegularOn f s.run.U := ((RegularOn.const _).mul ((rs.mul (.const _)).mul rd)).sub
    ((RegularOn.const _).mul ri)
  refine (intervalIntegral_eq_sub_of_deriv h.run.ord r.ni (fun u hu => ?_) h.run.launch ht).trans ?_
  · have ds := (rs.regAt (h.run.openness.mem_nhds hu)).cdat 1
    have de : HasRegularDerivAlongAt u 1 (c.work s x) _ :=
      cd_intervalIntegral h.run.openness h.run.ord rw h.run.launch hu
    have dD := (h.good.seat hx).cd_D hu
    simp only [Scene.seat] at dD
    refine HasRegularDerivAlongAt.hasDerivAt
      ((((HasRegularDerivAlongAt.const _).mul ((ds.mul (.const _)).mul dD)).sub
      ((HasRegularDerivAlongAt.const _).mul de)).of_eq ?_)
    rw [h.target hx hu, strain_smul, h.good.strain_screen hx hu, axial]
    ring
  · simp [f, h.spin_start, Charge.work]

/-- Old axial value *equals* the baseline (the old stress has none before lifting). -/
theorem ask_old : Ask s c δ W none (s.ask (c.target s)) := by
  apply h.prepare h.file_old
  · intro x hx t ht
    rw [h.target hx ht]
    exact (screen_symm _).smul _
  · intro x hx t ht he
    rw [h.target hx ht, h.charge.start t ht he, zero_mul, zero_mul, zero_smul]
  · intro x hx R t u ht hu
    have rs : RegularOn c.spin s.run.U := h.reg h.spin hx
    have hb v (hv : s.run.At R v) : ‖c.spin v‖ ≤ cost 307 := by
      have hs := h.run.ord.uIcc_subset hv.mem h.run.launch
      have k := time_lip rs h.run.openness hs (fun _ hw => h.charge.slope _ (hs hw))
      rw [h.spin_start, sub_zero] at k
      trop [k, h.run.dist_le hv.mem h.run.launch]
    have fs := h.run.fee_from_dirDerivWithin rs ht hu hb (fun _ hv => h.charge.slope _ hv.mem)
    have g := h.good.poise hx ht hu
    simp only [fee, h.target hx ht.mem, h.target hx hu.mem, screen]
    trop [fs, h.charge.a.bound hx, g.D, g.hat_d, g.depth]
  · intro x hx t ht
    have g := h.good.frame_valid hx ht
    rw [level, Scene.ask, h.earn_old hx ht, h.target hx ht, trace_smul, screen_trace g,
      axial, add_mulVec, smul_mulVec, screen_hat g, smul_zero, zero_add,
      smul_mulVec, one_mulVec, dotProduct_smul, g.hat_dd]
    simp only [Tracks, Charge.baseline, smul_eq_mul]
    ring

end Session

/-- Full slow clearance at a fixed desk.
This is what the three blocks together need to provide. -/
def Complete (s : Scene) (l : Lattice) (c : Charge) (a : Album) : Prop :=
  ∀ {δ W m Z}, Session s c δ W → Ticket m → Ask s c δ W m Z →
    ∃ Y, Receipt s l c m W a Y ∧
      ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, ‖Y (t, x) - Z (t, x)‖ ≤ (cost 316)⁻¹

namespace Complete

variable {s : Scene} {l : Lattice} {c : Charge} {a : Album}
variable (h : Complete s l c a)
include h

private theorem play {W δ m Z} (d : Session s c δ W)
    (hm : Ticket m) (hz : Ask s c δ W m (s.ask Z)) :
    SlowBook s l c a.book ∧ ∃ v, Paid (s.run.land W) a.book v (cost 365.5) ∧
      Fits s l a.book v Z ∧
      ∀ i ∈ a.book.tags, (a.book.get i).tilt ≠ 0 → ∀ x ∈ s.run.Ω,
        Bond m (a.reserve i x) (v i x) := by
  obtain ⟨_, ⟨sl, v, p, b, e⟩, r⟩ := h d hm hz
  refine ⟨sl, v, p, fun x hx t ht => ?_, b⟩
  rw [e x hx t ht]
  simp only [sub_sub]
  exact ⟨_, r x hx t ht⟩

/-- Clean up the planner output. Get the old weights via a single
session, and for each new stress use a fresh session if necessary.
The bond contracts for these different sessions refer to one reserve
formula (part of the album), so imply the relative control. -/
theorem plan [Separated p] (hs : s.Good) (hc : c.Good s) :
    ∃ v, SlowPlan s l c a.book v := by
  obtain ⟨_, d⟩ := (hc.session hs hs.run.ball_tests).exists
  obtain ⟨sl, v, p, f, b⟩ := h.play d (fun _ he => by cases he) d.ask_old
  refine ⟨v, sl, p, fun i hi k x hx => (b i hi k x hx).2, f, ?_⟩
  intro Z A z
  obtain ⟨_, d', hz⟩ := ((hc.session hs hs.run.tip_tests).and z.filed.file).exists
  have hz' := d'.ask_new (hz.restrict (Venue.sub Subset.rfl (span_le d'.wide.pos) Subset.rfl)) z
  obtain ⟨_, w, p', f', b'⟩ := h.play d' (by rintro _ ⟨⟩; exact z.price.1) hz'
  refine ⟨w, p', f', fun i hi k x hx => ?_⟩
  have low := (b i hi k x hx).1
  have hi' : ‖w i x‖ ≤ _ := b' i hi k x hx
  trop [low, hi', z.price.1]

end Complete

end EnergyLift

section Completion

/-!
## Plane completion (§RO.x)

First turn the residual (after the axial and mixed steps) into a
plane energy stress, allowing a fresh start at the plane gate.
We set the NN correction by the trace ODE, which has a favorable
propagator in the depth weight. Then order a plane column.
-/

variable [Scale] [p : Params]

open Route
open scoped Rates

namespace Pedal

section
omit [Params]

/-- NN unit projector. The energy stress used for completion is `tone • pad`. -/
def pad (m : GramTriple) := vecMulVec m.hat.y m.hat.y

/-- Homogeneous solution. -/
def tone (m : GramTriple) := (m.D * m.q) ^ 2

/-- Remove trace along the projector. -/
def cut (m : GramTriple) (Z : AsymptoticMatrix3) := Z - Z.trace • pad m

theorem pad_symm (m : GramTriple) : (pad m).IsSymm := transpose_vecMulVec ..

variable {m : GramTriple} (h : m.Valid)
include h

theorem nz : tone m ≠ 0 := pow_ne_zero _ (mul_ne_zero h.D_pos.ne' h.q_pos.ne')

theorem pad_trace : (pad m).trace = 1 := by rw [pad, trace_vecMulVec, h.hat_yy]

theorem pad_ax : pad m *ᵥ m.d = 0 := by
  rw [pad, GramTriple.outer_mulVec, h.hat_d, dotProduct_smul, h.hat_yd, smul_zero, zero_smul]

theorem cut_trace (Z) : (cut m Z).trace = 0 := by
  rw [cut, trace_sub, trace_smul, pad_trace h, smul_eq_mul, mul_one, sub_self]

end

section

variable (s : Scene) (Z : StressField)

def clip (p : 𝓡 × AsymptoticVector3) :=
  let P := screen (s.frame p.2 p.1)
  cramp s.run.plane s.run.gap p.1 • (P * Z p * P)

def raw (p : 𝓡 × AsymptoticVector3) :=
  cut (s.frame p.2 p.1) (clip s Z p)

def source (p : 𝓡 × AsymptoticVector3) :=
  strain (s.grad p.2 p.1) (raw s Z p) * (tone (s.frame p.2 p.1))⁻¹

/-- Trace/tone for the completion. -/
def mass (x t) := intervalIntegral s.run.launch t (fun u => source s Z (u, x))

/-- Stress we'll actually order. Clip changes the XX and XN entries
only at deep times; the rest is the NN correction. -/
def score (p : 𝓡 × AsymptoticVector3) :=
  raw s Z p + (tone (s.frame p.2 p.1) * mass s Z p.2 p.1) • pad (s.frame p.2 p.1)

end

variable {s : Scene} {Z : StressField}

theorem onset (hs : s.Good) (x) {t} (he : t ≤ s.run.plane) :
    score s Z (t, x) = 0 := by
  have q u (hu : u ≤ s.run.plane) : raw s Z (u, x) = 0 := by
    simp [raw, clip, cramp.left hs.run.gap_pos hu, cut]
  have m : mass s Z x t = 0 := by
    apply intervalIntegral_eq_zero_of_uIcc
    intro u hu
    simp [source, q u (hu.2.trans (max_le (hs.run.left hs.run.plane).le he)), strain]
  simp [score, q t he, m]

section

variable (hs : s.Good)
  {x : AsymptoticVector3} (hx : x ∈ s.run.Ω) {t : 𝓡} (ht : t ∈ s.run.U)
include hs hx ht

theorem cd_tone : HasRegularDerivAlongAt t 1 (fun t => tone (s.frame x t))
    (strain (s.grad x t) (pad (s.frame x t)) * tone (s.frame x t)) := by
  have e := hs.trace hx ht
  rw [(hs.frame_valid hx ht).hat_trace] at e
  have g := hs.seat hx
  refine (((g.cd_D ht).mul (g.cd_q ht)).pow 2).of_eq ?_
  simp only [Scene.X_hat, Scene.seat]
  rw [pad, strain_outer, tone]
  linear_combination 2 * ((s.frame x t).D * (s.frame x t).q) ^ 2 * e

/-- Reduce the energy equation by dividing out `tone`:
RHS does not depend on the NN coefficient. -/
theorem ratio_deriv {Y : StressField} (hy : Sound s Y) :
    HasDerivAt (fun u => (Y (u, x)).trace / tone (s.frame x u))
      (strain (s.grad x t) (cut (s.frame x t) (Y (t, x))) / tone (s.frame x t)) t := by
  have hn := nz (hs.frame_valid hx ht)
  have e := (hy x hx).trace t ht
  have p := e.div (HasRegularDerivAlongAt.hasDerivAt (cd_tone hs hx ht)) hn
  rw [cut, strain_sub, strain_smul]
  refine p.congr_deriv ?_
  field_simp

theorem score_ax : score s Z (t, x) *ᵥ (s.frame x t).d = 0 := by
  have v := hs.frame_valid hx ht
  simp only [score, raw, cut, clip, add_mulVec, smul_mulVec, pad_ax v, smul_zero, add_zero,
    sub_mulVec, sub_zero]
  rw [← mulVec_mulVec, screen_d v, mulVec_zero, smul_zero]

theorem score_trace : (score s Z (t, x)).trace = tone (s.frame x t) * mass s Z x t := by
  have v := hs.frame_valid hx ht
  simp only [score, trace_add, trace_smul, pad_trace v,
    raw, cut_trace v, zero_add, smul_eq_mul, mul_one]

theorem score_cut : cut (s.frame x t) (Z (t, x) - score s Z (t, x)) =
    cut (s.frame x t) (Z (t, x) - clip s Z (t, x)) := by
  rw [cut, trace_sub, score_trace hs hx ht]
  simp only [score, raw, cut, trace_sub, sub_smul]
  abel

end

variable [Separated p] {c : Charge} {δ : ℝ} {W : Set AsymptoticVector3}
  (h : Session s c δ W)
include h

theorem file_pad : MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => pad (s.frame p.2 p.1)) :=
  (h.plot.hat_y.loan.vecMulVec h.plot.hat_y.loan).filed

theorem file_tone : MovingDomain.HasLineExtensionBound (s.desk δ W)
    (fun p => tone (s.frame p.2 p.1)) :=
  ((h.plot.D.loan.mul h.plot.q.loan).pow _).filed

theorem file_inverse : MovingDomain.HasLineExtensionBound (s.desk δ W)
    (fun p => (tone (s.frame p.2 p.1))⁻¹) := by
  simp only [tone, ← inv_pow, mul_inv]
  exact ((h.plot.iD.loan.mul h.plot.iq.loan).pow _).filed

theorem file_cut {Y : StressField} (hy : MovingDomain.HasLineExtensionBound (s.desk δ W) Y) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => cut (s.frame p.2 p.1) (Y p)) :=
  (hy.loan.sub (hy.loan.trace.smul (file_pad h).loan)).filed

variable (hz : AfterMix s δ W Z)
include hz

theorem file_raw : MovingDomain.HasLineExtensionBound (s.desk δ W) (raw s Z) :=
  let p := h.file_screen.loan
  let k := (h.cue (h.run.gate h.run.plane)).loan
  file_cut h (k.smul ((p.matMul hz.entry.file.loan).matMul p)).filed

theorem file_source : MovingDomain.HasLineExtensionBound (s.desk δ W) (source s Z) :=
  ((h.file_strain (file_raw h hz)).loan.mul (file_inverse h).loan).filed

theorem file_score : MovingDomain.HasLineExtensionBound (s.desk δ W) (score s Z) :=
  let a := (h.primitive (file_source h hz)).loan
  ((file_raw h hz).loan.add (((file_tone h).loan.mul a).smul (file_pad h).loan)).filed

theorem score_sound : Sound s (score s Z) := by
  intro x hx
  constructor
  · intro t ht
    have k : (clip s Z (t, x)).IsSymm := by
      apply IsSymm.smul
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, (screen_symm _).eq,
        ((hz.sound x hx).symm t ht).eq, Matrix.mul_assoc]
    exact (k.sub ((pad_symm _).smul _)).add ((pad_symm _).smul _)
  · intro t ht
    have d : HasRegularDerivAlongAt t 1 (mass s Z x) (source s Z (t, x)) :=
      cd_intervalIntegral h.run.openness h.run.ord (h.reg (file_source h hz) hx) h.run.launch ht
    refine HasDerivAt.congr_of_eventuallyEq
      (HasRegularDerivAlongAt.hasDerivAt (((cd_tone h.good hx ht).mul d).of_eq ?_))
      (Filter.eventually_of_mem (h.run.openness.mem_nhds ht)
        (fun _ hu => score_trace h.good hx hu))
    simp only [source, score, strain_add, strain_smul]
    have v := nz (h.good.frame_valid hx ht)
    field_simp
    ring

section
variable {x : AsymptoticVector3} (hx : x ∈ s.run.Ω) {R : ℝ} {t u : 𝓡}
include hx

omit hz in
theorem tone_fee (ht : s.run.At R t) (hu : s.run.At R u) :
    fee t u (fun v => tone (s.frame x v)) ≤ cost 308 * R ^ 2 := by
  have g := h.good.poise hx ht hu
  unfold tone
  trop [g.D, g.q, g.depth]

omit hz in
theorem tone_low (ht : s.run.At R t) : R ^ 2 / cost 308 ≤ ‖tone (s.frame x t)‖ := by
  have g := (h.good.poise hx ht ht).left
  unfold tone
  trop [g.D_low, g.q_low, g.depth]

theorem raw_fee (ht : s.run.At R t) (hu : s.run.At R u) :
    fee t u (fun v => raw s Z (v, x)) ≤ cost 320.8 / R ^ 4 := by
  have g := h.good.poise hx ht hu
  simp only [raw, clip, cut, pad, screen]
  trop [g.hat_d, g.hat_y, g.depth, h.run.cue_fee s.run.plane t u, hz.entry.through hx ht hu]

theorem mass_fee (ht : s.run.At R t) (hu : s.run.At R u) :
    fee t u (mass s Z x) ≤ cost 320.9 / R ^ 6 :=
  h.run.fee_intervalIntegral (h.reg (file_source h hz) hx).ni ht hu (fun v hv he => by
    have hv' := at_depth hv
    simp only [source, strain]
    trop [tone_low h hx hv', fee_left (raw_fee h hz hx hv' hv'),
      h.run.one_le ht, he, (h.good.sizes x hx v hv).grad])

end

/-- Completed stress still has fourth-power fee decay. -/
theorem entry : Entry s δ W (score s Z) (cost 321) := by
  refine ⟨file_score h hz, ?_⟩
  intro x R t u hx ht hu
  simp only [score, pad]
  trop [raw_fee h hz hx ht hu, tone_fee h hx ht hu, mass_fee h hz hx ht hu,
    (h.good.poise hx ht hu).hat_y, h.run.one_le ht]

variable {x : AsymptoticVector3} (hx : x ∈ s.run.Ω) {t : 𝓡}
include hx

/-- Approximation (I): clipping costs little by depth through the gate,
and by the already-controlled column error afterwards. -/
theorem clip_error (ht : t ∈ s.run.U) :
    ‖Z (t, x) - clip s Z (t, x)‖ ≤ (cost 316.55)⁻¹ := by
  have u := at_depth ht
  have d := fee_left (h.good.poise hx u u).hat_d
  simp only [clip, screen]
  rcases le_total t (s.run.plane + s.run.gap) with he | he
  · trop [h.run.before h.run.plane ht he, hz.entry.value hx u, d,
      fee_left (h.run.cue_fee s.run.plane t t)]
  · rw [cramp.right h.run.gap_pos he, one_smul, sub_mul, one_mul, vecMulVec_mul, sub_mul,
      mul_sub (Z (t, x)), mul_one, mul_vecMulVec, ← mulVec_transpose,
      ((hz.sound x hx).symm t ht).eq, sub_sub, sub_sub_cancel]
    have low := hz.low x hx t ht
    simp only [column] at low
    trop [low, d]

def err (s : Scene) (Z : StressField) : StressField :=
  fun p => Z p - score s Z p

/-- (II): error thus small except possibly in NN (because we adjusted it). -/
theorem cut_small (ht : t ∈ s.run.U) :
    ‖cut (s.frame x t) (err s Z (t, x))‖ ≤ (cost 316.5)⁻¹ := by
  rw [err, score_cut h.good hx ht, cut, pad]
  trop [clip_error h hz hx ht, fee_left (h.good.poise hx (at_depth ht) (at_depth ht)).hat_y]

/-- (III): apply `ratio_deriv` to the error. The key point is the favorable
forward propagation. `tone` at earlier times ≳ (current depth)², and the initial
trace error itself small by depth. -/
theorem ratio_small {R} (ht : s.run.At R t) :
    ‖(err s Z (t, x)).trace / tone (s.frame x t)‖ ≤ (cost 316.4)⁻¹ / R ^ 2 := by
  let Y := err s Z
  let f u := (Y (u, x)).trace / tone (s.frame x u)
  let g u := strain (s.grad x u) (cut (s.frame x u) (Y (u, x))) / tone (s.frame x u)
  have ey : Sound s Y := hz.sound.sub (score_sound h hz)
  have y : MovingDomain.HasLineExtensionBound (s.desk δ W) Y :=
    (hz.entry.file.loan.sub (file_score h hz).loan).filed
  have n u (hu : u ∈ s.run.U) := nz (h.good.frame_valid hx hu)
  have nn := (h.reg (file_tone h) hx).ni
  have nf : NearlyInternalOn f s.run.U := (h.reg y hx).ni.trace.div nn n
  have ng : NearlyInternalOn g s.run.U := (h.reg (h.file_strain (file_cut h y)) hx).ni.div nn n
  have hl := h.run.launch
  have e := intervalIntegral_eq_sub_of_deriv h.run.ord nf (g := g)
    (fun _ hu => ratio_deriv h.good hx hu ey)
    hl ht.mem
  have ci : ‖intervalIntegral s.run.launch t g‖ ≤ (cost 316.4)⁻¹ / R ^ 2 :=
    h.run.intervalIntegral_bound ng hl ht.mem (fun u hu => by
      have hv := h.run.ord.uIcc_subset hl ht.mem hu
      unfold g Y strain
      trop [tone_low h hx (at_depth hv), (h.good.sizes x hx u hv).grad,
        cut_small h hz hx hv, h.run.earlier ht hu, h.run.one_le ht])
  have lo : ‖f s.run.launch‖ ≤ (cost 316.4)⁻¹ / R ^ 2 := by
    have he := (h.run.left h.run.plane).le
    have dep := h.run.before h.run.plane hl
      (he.trans (le_add_of_nonneg_right h.run.gap_pos.le))
    simp only [f, Y, err, onset h.good x he, sub_zero]
    trop [tone_low h hx (at_depth hl), hz.entry.value hx (at_depth hl),
      dep, h.run.earlier ht left_mem_uIcc, h.run.one_le ht]
  rw [e] at ci
  change ‖f t‖ ≤ _
  trop [lo, ci, h.run.one_le ht]

/-- (IV): and `tone` now ≲ (current depth)². Hence the full approximation. -/
theorem small (ht : t ∈ s.run.U) :
    ‖err s Z (t, x)‖ ≤ (cost 316.3)⁻¹ := by
  have u := at_depth ht
  have k := cut_small h hz hx ht
  rw [cut, pad] at k
  trop [tone_low h hx u, fee_left (tone_fee h hx u u), ratio_small h hz hx u,
    fee_left (h.good.poise hx u u).hat_y, h.run.one_le u, k]

end Pedal

open Orr Metronome

variable [Separated p]

/-- Use the column theorem to play the completed stress; its
off-axis and energy-deficit bills are both zero. Causality ensures
agreement (both zero) even before the column clock starts. -/
theorem piano_sale {s : Scene} {l : Lattice}
    {δ W c Z} (h : Session s c δ W) (hl : l.Good) (hz : AfterMix s δ W Z)
    (m) :
    ∃ Y, Receipt s l c m W (s.piano l) Y ∧
      ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, ‖Y (t, x) - Z (t, x)‖ ≤ (cost 316)⁻¹ := by
  let P := Pedal.score s Z
  have e := Pedal.entry h hz
  have sound := Pedal.score_sound h hz
  have nn : 0 ≤ cost 321 := by tfast
  have val : MovingDomain.LineExtensionBound (s.desk δ W) P (cost 321) :=
    h.soft.pay e.file nn (fun _ hp => (e.value hp.2 (at_depth hp.1)).trans
      (by trop [h.run.one_le (at_depth hp.1)]))
  have der : MovingDomain.LineExtensionBound (s.desk δ W)
    (dirDerivWithin univ (1, 0) P) (cost 321) := by
    refine (h.soft.pay (timeDot_hasLineExtensionBound h.ok e.file) nn (fun _ hp => ?_)).congr
      (timeDot_eq h.ok e.file).symm
    exact h.run.dirDerivWithin_from_fee (h.reg e.file hp.2) (at_depth hp.1)
      (fun _ hu => (e.through hp.2 hu (at_depth hp.1)).trans
        (by trop [h.run.one_le hu]))
  have green := h.wide.green h.tests hl
  let k := (s.run.gallery δ W).run s.run
  have off : MovingDomain.LineExtensionBound k.sheet (offAxis s.seat P) 0 :=
    (LineExtensionBound.zero _).congr
      (fun p hp => Seat.plane_read ((h.good.seat hp.2).valid _ hp.1.1)
      (Pedal.score_ax h.good hp.2 hp.1.1))
  have gap : MovingDomain.LineExtensionBound k.sheet (deficit s.seat k P) 0 :=
    (LineExtensionBound.zero _).congr (fun p hp =>
      (sound _ hp.2).bill green.run.time.open_dom hp.1 hp.1.1)
  obtain ⟨f, sale, bill⟩ := buySlow green
    (val.restrict gallery_sub) (der.restrict gallery_sub)
    (fun _ hp => (sound _ hp.2).symm _ hp.1.1)
    (fun x _ _ _ he => Pedal.onset h.good x he)
    off gap
  let c' := s.run.scroll.beats
  have hc : Tempo c' := slow _
  have hp : Pass (s.run.land W) c' f :=
    ⟨sale.volume.ni, fun i hi p => (sale.volume.lanes i hi p).mono (by
      rw [Scroll.price, s.run.rate, s.run.reach]
      tfast)⟩
  let Y := rise s.seat l.mesh (fun _ => c') f
  refine ⟨Y, ⟨piano_slow s hl c, amounts l c' f, (paid hl hc hp).mono (by tfast),
    fun _ _ he => (he rfl).elim, fun _ hx _ ht => deliver hl hc h.good hx ht hp⟩,
    fun x hx t ht => ?_⟩
  have err : ‖Y (t, x) - P (t, x)‖ ≤ (cost 316)⁻¹ := by
    rcases le_total s.run.scroll.a t with he | he
    · exact (bill.bound (x := (t, x)) ⟨green.tail t ht he, hx⟩).trans (by rw [s.run.delay]; tfast)
    · have z : Y (t, x) = 0 :=
        sale.causal x hx t ht (fun v _ hv => by
          have q : P (v, x) = 0 := Pedal.onset h.good x (hv.trans he)
          rw [Orr.column, q, Seat.read_zero])
      have q : P (t, x) = 0 := Pedal.onset h.good x he
      rw [z, q, sub_zero, norm_zero]; tfast
  have small : ‖Z (t, x) - P (t, x)‖ ≤ _ := Pedal.small h hz hx ht
  rw [← sub_sub_sub_cancel_right (Y _) (Z _) (P (t, x))]
  trop [err, small]

end Completion

section Assembly

/-!
## Pulse synthesis (Paper III §RO)
-/

variable [Scale] [p : Params] [Separated p]

public theorem plan_slow {s : Scene} {l : Lattice} {c : Charge}
    (hs : s.Good) (hl : l.Good) (hc : c.Good s) :
    ∃ b w, SlowPlan s l c b w := by
  obtain ⟨a, ha⟩ := Program.axial hs hl hc
  have step := Program.mixed hs hl hc
  obtain ⟨r, hr⟩ := step 0 (.inl rfl)
  obtain ⟨t, ht⟩ := step l.m (.inr rfl)
  let book := (a.join (r.join t)).join (s.piano l)
  suffices h : Complete s l c book from ⟨_, h.plan hs hc⟩
  intro δ W m Z d hm hz
  obtain ⟨X, hx, px⟩ := AxBlock.play d hl ha hm hz
  obtain ⟨Y, hy, py⟩ := MixBlock.play d hl hr ht hm px
  obtain ⟨S, hs', e⟩ := piano_sale d hl py m
  refine ⟨_, Receipt.add hs hl (Receipt.add hs hl hx hy) hs', fun x hx t ht => ?_⟩
  rw [show X (t, x) + Y (t, x) + S (t, x) - Z (t, x) =
    S (t, x) - (Z (t, x) - X (t, x) - Y (t, x)) by abel]
  exact e x hx t ht

end Assembly

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
