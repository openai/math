module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Run.Whirl
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.PhysicalEstimatesForReading
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.MatrixJet


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open LayerGeneration VortexLayer Analysis.AsymptoticField Filter Set Function
open scoped ContDiff Topology FastNormed FastVector FastCol FastVorticity
open scoped Matrix Matrix.Norms.Elementwise

namespace Run

variable [e : Params] [Scale] (r : Run)

/-! ## Launch curls

### Finite-order descent -/

section
variable {r} {g : Flow} {u : RepresentativeSequence ℝ}

lemma Coarse.near (h : r.Coarse 1 g) (hu : r.DeepTime u)
    {X Y} (he : Rapid (Y - X)) :
    Rapid (eval g u Y - eval g u X) := by
  obtain ⟨B, hB, hb⟩ := h
  have b : Ev i, ‖eval g u Y i - eval g u X i‖ ≤ B i * ‖Y i - X i‖ := by
    filter_upwards [hb, hu] with i b t
    exact (b _ t).norm_sub_le_unit le_rfl convex_univ trivial trivial
  growth [b, hB, he]

/-- Pass to a differentiable field in Col, including its curl. A spatial
jet through order 2 suffices by Taylor; no smooth representative needed. -/
lemma Coarse.descend (h : r.Coarse 2 g) (hu : r.DeepTime u) :
    ∃ v : AsymptoticVector3 → AsymptoticVector3, Differentiable 𝓡 v ∧
      ∀ ⦃X x⦄, VRep X x → VRep (eval g u X) (v x) ∧
        VRep (eval (rot g) u X) (ccurl univ v x) := by
  choose Z hZ using (fun x : AsymptoticVector3 => VRep.exists_rep x)
  choose v hv using (fun x => VRep.of_poly (h.tempered hu (Z x)))
  have rep : ∀ ⦃X x⦄, VRep X x → VRep (eval g u X) (v x) :=
    fun _ x hx => VRep.congr_rapid (hv x) (h.order.near hu (hx.rapid_sub (hZ x)))
  obtain ⟨A, hA, b⟩ := h
  have j : Ev i, JetBoundOn 2 1 1 (slice g u i) univ (A i) := by
    filter_upwards [b, hu] with i b t using b _ t
  refine ⟨v, ?_, fun _ _ hx => ⟨rep hx, (vrep_curl_of_jetNorm rep hA j hx).2⟩⟩
  exact fun x => (vrep_curl_of_jetNorm rep hA j (hZ x)).1

end

/-! ### Chart descent -/

variable {u : RepresentativeSequence ℝ} {t : 𝓡}
  {X : RepresentativeSequence R3} {x : AsymptoticVector3}

/-- Tameness of chart via the Gevrey bounds in axes units. -/
lemma sm_chart (h : r.During u t) : SMVOn (r.chart u) (r.S.T t) r.S.D := by
  refine ⟨?_, fun _ _ hx hX => r.seats.chart h hX hx⟩
  intro X x hx hX
  obtain ⟨poly, one⟩ := r.tierBudget_bound 275000
  refine tame one poly (r.tierBudget_bound 111000).1 fun k => ?_
  filter_upwards [r.seats.clear, h.mem, r.seats.dom (x := x.toVc) hX hx,
    r.depth_bound h.mem] with i c m d b
  exact c.ok.chart.from_axis m (c.ok.chart.gev _ m _ d k)
    (by payfund []) (by payfund [b.1, b.2.2])

abbrev frame (t : 𝓡) := jacobianWithin univ (r.S.T t)
abbrev axes (u) (X : RepresentativeSequence R3) := fun i => fderiv ℝ (r.chart u i) (X i)

lemma axes_rep (h : r.During u t) (hX : VRep X x) (hx : x ∈ r.S.D) :
    MRep (r.axes u X) (r.frame t x) :=
  (r.sm_chart h).fderiv r.seats.stove.isOpen hx hX

lemma det (h : r.During u t) (hx : x ∈ r.S.D) : (r.frame t x).det = 1 := by
  obtain ⟨X, hX⟩ := VRep.exists_rep x
  refine (r.axes_rep h hX hx).det.eq (Represents.one.congr ?_)
  filter_upwards [r.seats.clear, h.mem, r.seats.dom hX hx] with i c m d
  exact (c.ok.chart.vol _ m _ d).symm

/-- Every representative of a point in the image chart eventually comes
from that chart. Use the nonsingular derivative on the aperture. -/
lemma cover {Y} (h : r.During u t) (hx : x ∈ r.S.D) (hy : VRep Y (r.S.T t x)) :
    ∃ X, VRep X x ∧ (Ev i, r.chart u i (X i) = Y i) := by
  have hs : Surjective (fderivWithin 𝓡 (r.S.T t) r.S.D x) := by
    rw [fderivWithin_of_isOpen r.seats.stove.isOpen hx, ← fderivWithin_univ]
    exact surjective_dirDerivWithin ((r.det h hx).trans_ne one_ne_zero)
  have hu := r.seats.stove.isOpen.uniqueDiffOn (𝕜 := 𝓡) _ hx
  exact (r.sm_chart h).surj_reps hx hu hs hy

/-! ### Launch identification -/

abbrev T := r.S.T r.S.s
abbrev M := r.frame r.S.s
private abbrev impulse (z : AsymptoticVector3) := r.F.ψ z • (asymptoticUnitVec 2 : AsymptoticVector3)

/-- Piola for a merely differentiable impulse. -/
private lemma piola {v : AsymptoticVector3 → AsymptoticVector3} (hv : Differentiable 𝓡 v)
    (he : EqOn (fun z => (r.M z)ᵀ *ᵥ v (r.T z)) r.impulse r.S.D)
    (hx : x ∈ r.S.D) : r.F.w r.S.s (r.T x) = ccurl univ v (r.T x) := by
  have mem := r.seats.stove.isOpen.mem_nhds hx
  have ht : RegularAt r.T x := (r.sm_chart r.at_start).regMax.regAt mem
  have curl : ccurl univ r.impulse x = (r.M x).adjugate *ᵥ ccurl univ v (r.T x) :=
    (ccurl_congr (he.eventuallyEq_of_mem mem).symm).trans (ccurl_pull_diff ht (hv _))
  have hw : r.F.w r.S.s (r.T x) = r.M x *ᵥ ccurl univ r.impulse x := r.burns.load x hx
  have d : (r.M x).det = 1 := r.det r.at_start hx
  rw [hw, curl, Matrix.mulVec_mulVec, Matrix.mul_adjugate, d, one_smul, Matrix.one_mulVec]

/-- At launch on the aperture, actual vorticity descends to nominal vorticity.
Indeed the descended impulse loads from the same label one-form; use Piola. -/
lemma base_thrust (hx : x ∈ r.S.D) {Y} (hy : VRep Y (r.T x)) :
    VRep (eval r.ω r.start Y) (r.F.w r.S.s (r.T x)) := by
  obtain ⟨v, hv, rep⟩ := r.coarse_m.order.descend r.start_mem
  rw [r.piola hv _ hx]
  · exact (rep hy).2
  intro z hz
  obtain ⟨X, hX⟩ := VRep.exists_rep z
  have world := (rep (r.seats.chart r.at_start hX hz)).1
  have pull := (r.axes_rep r.at_start hX hz).transp.apply world
  have entry := (vrep_unitVec (2 : Fin 3)).smul (r.echo.load hX hz)
  refine pull.eq_of_eq entry ?_
  filter_upwards [r.good, r.seats.dom hX hz] with i g d using g.launch.value _ d

/-- Likewise compare impulses for variations. -/
lemma spark_thrust {a K} (ha : PolyGrowth a) (light : Lights r.S r.F K)
    (solo : Solo r.P r.Λ r.s r.S K a)
    (hx : x ∈ r.S.D) {Y} (hy : VRep Y (r.T x)) :
    VRep (eval (r.sp a) r.start Y) (K.π r.S.s (r.T x)) := by
  obtain ⟨v, _, rep⟩ := (r.coarse_sp ha).descend r.start_mem
  suffices K.π r.S.s (r.T x) = v (r.T x) by rw [this]; exact (rep hy).1
  have hm : IsUnit (r.M x)ᵀ := by
    have d : (r.M x).det = 1 := r.det r.at_start hx
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, d]
    exact isUnit_one
  apply Matrix.mulVec_injective_of_isUnit hm
  refine (light.load x hx).trans (Eq.symm ?_)
  obtain ⟨X, hX⟩ := VRep.exists_rep x
  have world := (rep (r.seats.chart r.at_start hX hx)).1
  have pull := (r.axes_rep r.at_start hX hx).transp.apply world
  have entry := (vrep_unitVec (2 : Fin 3)).smul (solo.load hX hx)
  refine pull.eq_of_eq entry ?_
  filter_upwards [r.good, r.seats.dom hX hx] with i g d
  simp only [mul_smul, eval, sp, Pi.smul_apply, smul_eq_mul, map_smul]
  exact congrArg (a i • ·) (g.start.value _ d)

end Run

/-!
## Warm comparison

Transfer launch curls even through body boundaries; compare by two applications
of impulse feedback (first to the base differences via a prepared specific forcing
solution, then to the canonical variation).
-/

namespace Run

variable [e : Params] [Scale] (r : Run)

abbrev Body (u : RepresentativeSequence ℝ)
    (Y : RepresentativeSequence R3) := Ev i, Y i ∈ (r.P i).body (u i)

variable {u : RepresentativeSequence ℝ} {t : 𝓡}
  {Y Z : RepresentativeSequence R3} {y : AsymptoticVector3}

/-- Over the nominal core, representatives are in the actual placed core (`Body`). -/
lemma hit (h : r.During u t) (hy : VRep Y y) (hs : y ∈ r.S.T t '' r.S.A) :
    r.Body u Y := by
  obtain ⟨x, hx, rfl⟩ := hs
  have hd := r.seats.stove.sub hx
  obtain ⟨X, hX, eq⟩ := r.cover h hd hy
  filter_upwards [eq, r.seats.core hX hx, r.seats.dom hX hd] with i he hc hx
  rw [← he]
  exact ⟨_, hc, Chart.labelAt_self _ _ hx⟩

variable {r} {f : Form} {w : Flow}

lemma Shift.body (hs : r.Shift Y Z) (h : r.Body u Z) : r.Body u Y := by
  filter_upwards [hs, h] with i s b
  obtain ⟨k, hk⟩ := s
  obtain ⟨x, hx, b⟩ := b
  refine ⟨x, hx, ?_⟩
  simpa [hk, perShift_neg] using b.shift (-k)

/-- Sample anywhere on the torus; nonzero descent requires being in the body. -/
lemma Model.global (m : r.Model f w) (h : r.During u t) (Y) :
    ∃ z, VRep (eval (r.tile w) u Y) (f t z) ∧ (f t z ≠ 0 → r.Body u Y) := by
  obtain ⟨Z, s, b⟩ := r.shift_box Y
  obtain ⟨z, hz⟩ := r.box_rep b
  exact ⟨z, (m.mimic h hz b).congr (s.eval_eq (r.tile_per w u)), fun hn =>
    s.body (r.hit h hz (m.supp _ (r.during_mem h) hn))⟩

lemma Model.off (m : r.Model f w) (hu : r.DeepTime u) (hy : ¬ r.Body u Y) :
    Rapid (eval (r.tile w) u Y) := by
  obtain ⟨t, h⟩ := r.time hu
  obtain ⟨z, hr, s⟩ := m.global h Y
  exact (vzero hr).mp (by_contra fun hn => hy (s hn))

lemma Model.thin (m : r.Model r.F.w w) : r.Thin (r.tile w) := by
  refine ⟨?_, fun hu _ hx => m.off hu (holds_not.mp hx)⟩
  intro u hu Y
  obtain ⟨t, h⟩ := r.time hu
  obtain ⟨z, rep, -⟩ := m.global h Y
  have hr : Represents (r.R u) (r.S.R t) := r.seats.depth h
  have lo := (r.depth hu).2
  have pos : 0 < ‖r.S.R t‖ := norm_pos_iff.mpr
    (zero_lt_one.trans_le (Represents.one.le hr lo)).ne'
  let d := Real.log ‖r.S.R t‖
  have hd : r.R u ≼ scalePower d := hr.norm_le_exp_iff.mp (Real.exp_log pos).ge
  have hs : eval (r.tile w) u Y ≼ scalePower (d * (-0.99)) :=
    rep.norm_le_exp_iff.mp (by
      rw [Real.exp_mul, show Real.exp d = _ from Real.exp_log pos]
      exact r.burns.bound _ (r.during_mem h) _)
  growth [lo, hd, hs]

/-! ### Back to body labels -/

omit e [Scale] in
private lemma reduce {p P} (h : Clear p P) {τ : ℝ} (hτ : τ ∈ P.deep)
    {z} (hz : z ∈ P.body τ) :
    ∃ x ∈ P.core, ‖x‖ ≤ 2 * p.loose ∧ ∃ k, z = P.T.F τ x + perShift P.L k := by
  obtain ⟨y, hy, d, k, rfl⟩ := hz
  obtain ⟨x, r, hx⟩ := h.ok.chart.bounded_rep y
  have m := (r.mem_iff h.core_per).mp hy
  refine ⟨x, m, hx.trans ?_, k, ?_⟩
  · rw [two_mul]
    exact add_le_add (h.width y hy) h.chart_per
  · rw [(h.ok.chart.eqv _ hτ _ d _ (h.ok.sub m)).mpr r]

/-- On the body we can shift into the cube and invoke aperture agreement. -/
lemma label (h : r.During u t) (hy : r.Body u Y) :
    ∃ Z, r.Box Z ∧ r.Shift Z Y ∧ ∃ x ∈ r.S.D, VRep Z (r.S.T t x) := by
  have raw : Ev i, ∃ x ∈ (r.P i).core, ‖x‖ ≤ 2 * (r.p i).loose ∧
      ∃ k, Y i = r.chart u i x + perShift (r.L i) k := by
    filter_upwards [r.seats.clear, h.mem, hy] with i c m d using reduce c m d
  obtain ⟨X, hX⟩ := holds_exists.mp raw
  obtain ⟨d, e⟩ := holds_and.mp hX
  obtain ⟨size, s⟩ := holds_and.mp e
  obtain ⟨x, hx⟩ := VRep.of_poly (show PolyGrowth X by growth [size, r.loose_bound.1])
  have mem := r.seats.aperture hx d
  have rep := r.seats.chart h hx mem
  have b := r.sitInner (r.during_mem h) rep (subset_closure ⟨_, mem, rfl⟩)
  exact ⟨_, r.inner_box b, s, x, mem, rep⟩

/-- From agreement at launch in the aperture, get agreement globally. -/
lemma Model.ignition (m : r.Model f w) {p} (hp : r.Cx 2 p)
    (onbody : ∀ ⦃x⦄, x ∈ r.S.D → ∀ ⦃Z⦄, VRep Z (r.T x) →
      VRep (eval p r.start Z) (f r.S.s (r.T x)))
    (off : Ev i, ∀ z ∉ closure ((r.P i).body (r.start i)), p i (r.start i) z = 0) :
    r.TinyStart (p - r.tile w) := by
  let q := p - r.tile w
  have c : r.Cx 2 q := hp.sub m.cx.order
  intro Y
  by_cases hy : Ev i, Y i ∈ closure ((r.P i).body (r.start i))
  · refine rapid_iff_le_scalePower.mpr fun a => ?_
    -- Rapid on body by shifting and agreement; extend over closure by continuity.
    have body : Ev i, ∀ z ∈ (r.P i).body (r.start i), ‖q i (r.start i) z‖ ≤ scalePower a i := by
      nonstandard
      intro Z hz
      obtain ⟨X, b, s, x, hx, hX⟩ := label r.at_start hz
      have ht : Rapid (eval q r.start X) :=
        (onbody hx hX).rapid_sub (m.mimic r.at_start hX b)
      have hz' : Rapid (eval q r.start Z) :=
        ht.congr ((s.eval_eq (c.per r.start_mem)).mono fun _ h => h.symm)
      exact rapid_iff_le_scalePower.mp hz' a
    filter_upwards [body, c.smooth le_rfl, r.start_mem, hy] with i b g t y
    exact closure_minimal b (isClosed_le (g _ t).continuous.norm continuous_const) y
  · have p0 : Rapid (eval p r.start Y) := by
      apply Rapid.zero.congr
      filter_upwards [holds_not.mpr hy, off] with i y o using (o _ y).symm
    exact p0.sub (m.off r.start_mem (fun b => hy (b.mono fun _ h => subset_closure h)))

section
variable [KernelTheory] [NearlyInternal.ColKernelTheory]

lemma Model.approx_vort (m : r.Model r.F.w w) : r.ApproxVort (r.tile w) := by
  refine ⟨m.cx.order, m.tile_coarse _, m.thin, m.div_tiny, m.base_eq,
    m.ignition r.cx_ω.order (fun _ hx _ => r.base_thrust hx) ?_⟩
  filter_upwards [r.good] with i g
  intro z hz
  have sub : support (r.m i (r.start i)) ⊆ (r.P i).body (r.start i) :=
    support_subset_iff'.mpr (fun _ => g.launch.set _)
  exact by_contra fun hn => hz (closure_mono sub (curl_op.tsupport_subset (subset_closure hn)))

lemma Model.approx_spark (m : r.Model r.F.w w) {K : Spark} {b} (p : r.Model K.π b)
    (hk : Lights r.S r.F K) {a} (ha : PolyGrowth a) (solo : Solo r.P r.Λ r.s r.S K a) :
    r.ApproxSpark (r.tile w) a (r.tile b) := by
  refine ⟨p.cx.order, p.tile_coarse _, m.spark_eq p hk,
    p.ignition (r.cx_sp a) (fun _ hx _ => r.spark_thrust ha hk solo hx) ?_⟩
  filter_upwards [r.good] with i g
  intro z hz
  exact smul_eq_zero_of_right (a i) (g.start.set z (fun b => hz (subset_closure b)))

end

/-! ### Result -/

lemma Tiny.mimic {p q} (h : r.Tiny (p - q)) (hm : Mimics r.P f q) :
    Mimics r.P f p :=
  fun _ _ Y _ ht hy b => VRep.congr_rapid (hm ht hy b) (h ht.mem Y)

lemma Tiny.sound [KernelTheory] {p q} (h : r.Tiny (p - q)) {k l}
    (hp : r.Cx k p) (hq : r.Cx l q) (hm : Sounds r.P f q) : Sounds r.P f p := by
  have t := h.bs.of_same (bs_sub_same hp hq)
  exact fun _ _ Y _ ht hy b => VRep.congr_rapid (hm ht hy b) (t ht.mem Y)

/-- Agreement on the entire deep leg. -/
theorem bridge [Separated e] [ImpulseTheory] [Chamber.RealExistCore]
    [NearlyInternal.ColKernelTheory] (r : Run) : Bridge r.P r.Λ r.s r.S r.F r.E := by
  obtain ⟨w, m⟩ := r.model r.burns.toTraces
  have t := r.tight m.approx_vort
  refine ⟨t.mimic m.mimic, t.sound r.cx_ω m.cx m.sound, fun K a light ha solo => ?_⟩
  obtain ⟨b, p⟩ := r.model light.toTraces
  have f := m.approx_spark p light ha solo
  have s := r.tight_spark m.approx_vort solo.zero ha f
  have sc := (s.curl ((r.coarse_sp ha).sub f.coarse)).of_same (r.rot_sub (r.cx_sp a) f.cx)
  have eq : (fun i => a i • (r.E i).tangent) = rot (r.sp a) :=
    funext fun i => funext fun t => (r.rot_sp a i t).symm
  refine ⟨s.mimic p.mimic, ?_, ?_⟩
  · rw [eq]
    exact sc.mimic p.mimic_rot
  · rw [eq]
    exact sc.sound ((r.cx_sp a).curl (k := 1)) (f.cx.curl (k := 1)) p.sound_rot

end Run

theorem warmTheory [ImpulseTheory] [Chamber.RealExistCore]
    [NearlyInternal.ColKernelTheory] : WarmTheory where
  invoke := by
    filter_upwards [eventually_isSeparated] with e h
    intro _ p pin P S seats F burns Λ s echo k hk E good
    exact Run.bridge (e := e) ⟨p, pin, P, S, F, seats, burns, Λ, s, echo, k, hk, E, good⟩

/-!
## Longitude labels for the spectrum ledger

A nominal core path (trajectory in the split chart) has a smooth lift,
moving with actual Euler velocity up to a rapid error (`miss`) after
placement. Read the graph longitude `face` there. Its rate of change
comes from `miss`, with polynomial leverage; thus it has the same
endpoint values up to rapid error. No direct stability estimate for the
trajectories is needed here (we have the passenger stability above).
-/

namespace Run

variable [e : Params] [Scale] (r : Run)

namespace Dial

abbrev pos (P : Plan) (q : ℝ → R3) (t : ℝ) := P.T.F t (q t)
abbrev jac (P : Plan) (q : ℝ → R3) (t : ℝ) := fderiv ℝ (P.T.F t) (q t)
abbrev z : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2

section
variable (E : Deep) (P : Plan) (s : Scan) (q : ℝ → R3) (t : ℝ)

abbrev face := z (q t) + E.ℓ t (pos P q t)

abbrev swell := (E.v P s t - P.H t) (pos P q t)
abbrev miss := jac P q t (deriv q t) - swell E P s q t
abbrev grad := fderiv ℝ (E.ℓ t) (pos P q t)

/-- Rate measured along the trial trajectory: the gradient of longitude
(in world variables) applied to the trajectory velocity error. -/
def rate :=
  z ((jac P q t).inverse (miss E P s q t)) + grad E P q t (miss E P s q t)

end

omit e [Scale] in
lemma tick {p P E Λ k s} (h : Clear p P) (g : Deep.Good E p P Λ k s) {q}
    (hq : Differentiable ℝ q) (hc : MapsTo q P.deep P.core) :
    HasDerivR (face E P q) (rate E P s q) P.deep := by
  let y := pos P q
  let a t := jac P q t (deriv q t)
  have dom t ht := h.ok.sub (@hc t ht)
  have dy t (ht : t ∈ P.deep) :
      HasDerivWithinAt y (P.H t (y t) + a t) P.deep t :=
    (h.ok.chart.smooth.of_le (by decide)).chain ht
      (h.ok.chart.dom_open.mem_nhds (dom _ ht)) self_mem_nhdsWithin
      (hq t).hasDerivAt.hasDerivWithinAt (h.ok.motion _ ht _ (dom _ ht))
  have sm : SpatialContDiffOn 1 E.ℓ (P.deep ×ˢ univ) := g.ℓ_reg.toSpatialContDiffOn.of_le (by decide)
  constructor
  · have cy : ContinuousOn y P.deep := fun t ht => (dy t ht).continuousWithinAt
    exact (z.continuous.comp hq.continuous).continuousOn.add
      (sm.continuousOn.comp (continuousOn_id.prodMk cy) (fun _ ht => ⟨ht, trivial⟩))
  intro t ht
  obtain ⟨f, hf, speed⟩ := g.ℓ_transport
  -- Differentiate face along q, using the passive transport for ℓ.
  have dz := z.hasFDerivAt.comp_hasDerivAt t (hq t).hasDerivAt
  have d := dz.hasDerivWithinAt.add
    (sm.chain ht univ_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
      ((dy t ht).mono inter_subset_left) ((hf (y t)).deriv t ht))
  have hi : (jac P q t).IsInvertible := h.ok.chart.inv_fderiv ht (dom t ht)
  have eq : f t (y t) = -z ((jac P q t).inverse (swell E P s q t)) :=
    speed _ ht _ (hc ht)
  refine d.congr_deriv ?_
  have dpos : P.H t (y t) + a t = E.v P s t (y t) + miss E P s q t := by
    rw [miss, swell, Pi.sub_apply]
    abel
  have split : (jac P q t).inverse (miss E P s q t) =
      deriv q t - (jac P q t).inverse (swell E P s q t) := by
    rw [miss, ContinuousLinearMap.map_sub, hi.inverse_apply_self]
  beta_reduce
  simp only [rate, eq, Pi.zero_apply, zero_smul, dpos, advect_eq_fderiv, split, map_sub, map_add]
  abel

end Dial

abbrev HasBridge := Bridge r.P r.Λ r.s r.S r.F r.E

abbrev WQ := RepresentativeSequence (ℝ → R3)
abbrev Face (Q : WQ) := fun i => Dial.face (r.E i) (r.P i) (Q i)
abbrev Rate (Q : WQ) := fun i => Dial.rate (r.E i) (r.P i) (r.s i) (Q i)

variable {r} {Q : WQ}

/-- Integrate the label error. Needs only the rate (hence right derivative
of longitude) to be small. -/
lemma readout (sm : Ev i, Differentiable ℝ (Q i))
    (path : ∀ ⦃u t⦄, r.During u t →
      (Ev i, Q i (u i) ∈ (r.P i).core) ∧ Rapid (fun i => r.Rate Q i (u i))) :
    Rapid (fun i => r.Face Q i (r.finish i) - Dial.z (Q i (r.start i))) := by
  have core : Ev i, ∀ t ∈ (r.P i).deep, Q i t ∈ (r.P i).core := by
    nonstandard
    intro u hu
    obtain ⟨t, h⟩ := r.time hu
    exact (path h).1
  have tiny : r.Tiny (fun i t _ => r.Rate Q i t) := by
    intro u hu _
    obtain ⟨t, h⟩ := r.time hu
    exact (path h).2
  obtain ⟨B, hB, hb⟩ := tiny.bound
  have bound : Ev i, ‖r.Face Q i (r.finish i) - Dial.z (Q i (r.start i))‖ ≤
      B i * (r.finish i - r.start i) := by
    filter_upwards [hb, r.seats.clear, r.good, sm, core, r.finish_mem] with i b h g s c m
    have start : r.Face Q i (r.start i) = Dial.z (Q i (r.start i)) := by
      change _ + (r.E i).ℓ (r.P i).s _ = _
      rw [g.ℓ_start, Pi.zero_apply, add_zero]
    rw [← start]
    exact (Dial.tick h g s (fun t => c t)).norm_sub_left
      (fun t ht => b t (Ico_subset_Icc_self ht) 0) m
  growth [bound, hB, (r.seats.f.sub r.seats.s).poly]

omit e in
lemma rapidCLM {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : RepresentativeSequence (R3 →L[ℝ] F)} {x} (hl : PolyGrowth L) (hx : Rapid x) :
    Rapid (fun i => L i (x i)) :=
  hl.mul_bound_rapid hx (holds_of_all fun i => (L i).le_opNorm _)

/-- Verification pointwise in time. It's enough to match nominal position (in the core)
and split velocity (mapped into world axes). Indeed the corresponding induced
velocity matches by warm comparison, so the rate formula has a rapid miss. -/
lemma reading (hv : r.HasBridge) {u t x} (h : r.During u t)
    (rep : VRep (fun i => Q i (u i)) x) (hx : x ∈ r.S.A)
    (speed : VRep (fun i => Dial.jac (r.P i) (Q i) (u i) (deriv (Q i) (u i)))
      (NearlyInternal.cBs (r.F.w t) (r.S.T t x))) :
    (Ev i, Q i (u i) ∈ (r.P i).core) ∧ Rapid (fun i => r.Rate Q i (u i)) := by
  have hd := r.seats.stove.sub hx
  have core := r.seats.core rep hx
  refine ⟨core, ?_⟩
  have y := r.seats.chart h rep hd
  have s : VRep (fun i => Dial.swell (r.E i) (r.P i) (r.s i) (Q i) (u i))
      (NearlyInternal.cBs (r.F.w t) (r.S.T t x)) := by
    refine (hv.velocity h y ?_).congr ?_
    · exact r.sitInner (r.during_mem h) y (subset_closure ⟨_, hd, rfl⟩)
    · filter_upwards [r.same_V, h.mem] with i e m
      change _ = (r.V i (u i) - r.H i (u i)) _
      rw [e m]
      exact (add_sub_cancel_left _ _).symm
  have tiny := speed.rapid_sub s
  have p := ((r.axes_rep h rep hd).inverse_adj_of_det_one (r.det h hd)).poly
  have bound : Ev i, ‖Dial.grad (r.E i) (r.P i) (Q i) (u i)‖ ≤ 1 := by
    filter_upwards [r.good, r.seats.clear, h.mem, core] with i g c m x
    have body : Dial.pos (r.P i) (Q i) (u i) ∈ (r.P i).body (u i) :=
      ⟨_, x, Chart.labelAt_self _ _ (c.ok.sub x)⟩
    simpa only [Dial.grad, div_one] using (g.ℓ_small _ m _ body).fderiv_le zero_lt_one le_rfl
  have g : PolyGrowth (fun i => Dial.grad (r.E i) (r.P i) (Q i) (u i)) := by growth [bound]
  exact (rapidCLM (.const Dial.z) (rapidCLM p tiny)).add (rapidCLM g tiny)

variable (r)

/-- After integrating, the label corresponds to final horizontals and initial
longitude, in split coordinates. -/
lemma read_label (hz : Rapid (fun i => r.Face Q i (r.finish i) - Dial.z (Q i (r.start i))))
    {x y} (ha : VRep (fun i => Q i (r.start i)) x)
    (hb : VRep (fun i => Q i (r.finish i)) y) :
    VRep (fun i => (r.E i).label (r.P i) (r.finish i) (Q i (r.finish i))) ![y 0, y 1, x 2] := by
  have e := (ha.comp 2).congr_rapid hz
  intro j
  fin_cases j
  · exact (hb.comp 0).congr (holds_of_all fun i => by simp [Deep.label])
  · exact (hb.comp 1).congr (holds_of_all fun i => by simp [Deep.label])
  · exact e.congr (holds_of_all fun i => by simp [Deep.label])

/-- Each spectral path supplies a point to use in the graph identity:
its sample label is realized by actual graph labels, at representative
points over the intended placement. -/
lemma path_label (hv : r.HasBridge) {y x} (hp : Path r.S r.F y x) :
    ∃ Z : RepresentativeSequence R3, (Ev i, Z i ∈ (r.P i).core) ∧
      VRep (fun i => r.chart r.finish i (Z i)) y ∧
      VRep (fun i => (r.E i).label (r.P i) (r.finish i) (Z i)) x := by
  obtain ⟨-, q, ⟨a, b, sub, reg⟩, maps, speed, rfl, rfl⟩ := hp
  obtain ⟨Q, rq, sm⟩ := RegOn.exists_sMRepOn (CEu.ofVc_smooth.regOn.after reg) (OpenRep.Ioo ..)
  have rep u t (h : r.During u t) : VRep (fun i => Q i (u i)) (q t) :=
    rq.repOn (sub (r.during_mem h)) h.rep
  have ef := rep _ _ r.at_finish
  have hf := maps (r.during_mem r.at_finish)
  refine ⟨_, r.seats.core ef hf,
    r.seats.chart r.at_finish ef (r.seats.stove.sub hf),
    r.read_label ?_ (rep _ _ r.at_start) ef⟩
  refine readout (holds_of_all fun i => (sm i).differentiable (by decide)) ?_
  intro u t h
  have mem := r.during_mem h
  refine reading hv h (rep u t h) (maps mem) ?_
  rw [← speed t mem]
  refine (r.axes_rep h (rep u t h) (r.seats.stove.sub (maps mem))).apply ?_
  rw [← dirDerivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (sub mem))]
  exact rq.fderiv_apply (sub mem) h.rep (isOpen_Ioo.uniqueDiffOn t (sub mem)) Represents.one

end Run

/-! ## Cold support, via a displacement in the Passenger class -/

open Chamber

section

-- Compatibility: wedge two transported vectors (identified with two-forms
-- here, at divergence-free velocity); this gives a one-form.

private lemma wedge {f g v : R3 → R3} {x} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hd : coordDivergence v x = 0) :
    lieOne v (fun z => cross (f z) (g z)) x =
      cross (f x) (lieTwo v g x) + cross (lieTwo v f x) (g x) := by
  have advects := advect_bil v (crossCLM ℝ) hf hg
  simp only [crossCLM_apply] at advects
  have k := cross_trace (jacobian v x) (f x) (g x)
  rw [mtrace_jacobian, hd, zero_smul, add_eq_zero_iff_eq_neg] at k
  rw [lieOne, advects, k, lieTwo_of_coordDivergence_zero hd, lieTwo_of_coordDivergence_zero hd,
    lieBracket, lieBracket, cross_sub_right, cross_sub_left,
      advect_eq_jacobian f, advect_eq_jacobian g]
  abel

private lemma cross_imp {f w v g : ℝ → R3 → R3} {I}
    (hd : ∀ t ∈ I, coordDivergence (v t) = 0)
    (hf : ∀ t ∈ I, ContDiff ℝ 1 (f t)) (hw : ∀ t ∈ I, ContDiff ℝ 1 (w t))
    (he : VorticityEquation 0 v g f I) (h : VorticityEquation 0 v 0 w I) :
    Impulses 0 v (fun t x => cross (g t x) (w t x)) (fun t x => cross (f t x) (w t x)) I := by
  intro x
  refine ((he x).bilin (h x) (crossCLM ℝ)).congr (eqOn_refl ..) (fun t ht => ?_)
  simp only [crossCLM_apply, Pi.zero_apply, zero_smul, zero_sub, add_zero]
  rw [wedge ((hf t ht).differentiable one_ne_zero x) ((hw t ht).differentiable one_ne_zero x)
    (congrFun (hd t ht) x), cross_neg_right, cross_add_left, cross_neg_left]
  abel

end

namespace Run
variable [e : Params] [Scale] (r : Run)

/-- No variation in the launch payload (but ambient variation allowed). -/
def Frost := Ev i, profile (r.Λ i) (r.s i).tan.f = 0

abbrev dV : Flow := fun i => (r.E i).dv (r.P i) (r.s i)

abbrev Blank (f : Flow) := Ev i, f i (r.start i) = 0

lemma frozen (h : r.Frost) : r.Blank r.π := by
  filter_upwards [r.good, r.start_mem, h, r.seats.clear] with i g t z c
  funext y
  by_cases hy : y ∈ (r.P i).body (r.start i)
  · obtain ⟨x, _, d, k, rfl⟩ := hy
    refine ((g.π_reg.per _ t).perShift _ k).trans ?_
    have e := g.start.value x d
    rw [z, Pi.zero_apply, zero_smul] at e
    have det := c.ok.chart.vol _ t _ d
    rw [← det_transp] at det
    exact (mat_isInvertible.mpr (ne_zero_of_eq_one det)).injective (e.trans (map_zero _).symm)
  · exact g.start.set _ hy

section
variable [KernelTheory] [RealExistCore]

private lemma uniq {p q g : Flow} (cp : r.Cx 2 p) (cq : r.Cx 2 q)
    (ip : r.Blank p) (iq : r.Blank q)
    (ep : r.RideOne p g) (eq : r.RideOne q g) (cg : r.CxR 2 g) :
    r.Same p q := by
  filter_upwards [r.L_pos, r.interval, r.cx_V.order (l := 2), cg, cp, ep, ip, cq, eq, iq]
    with i l t v g cp ep ip cq eq iq
  exact (eq_impulse_real l t.1 le_rfl v g cp ep ip).trans
    (eq_impulse_real l t.1 le_rfl v g cq eq iq).symm

/-- When the variation is only in the ambient velocity, actual impulse
variation is a displacement crossed with vorticity. Indeed generate X as
a two-form passenger with the velocity variation as source, and use
uniqueness in the one-form equation. -/
lemma displacement (h : r.Frost) (c : r.CxR 8 r.dV) (b : r.Tempered r.dV) :
    ∃ X, r.Tempered X ∧ r.Same r.π (crossF X r.ω) := by
  let X : Flow := fun i => vorts (r.L i) 0 (r.V i) (r.dV i) (r.start i) 0
  obtain ⟨cx, ex⟩ : r.Cx 2 X ∧ r.RideTwo X r.dV := by
    refine holds_and.mp ?_
    filter_upwards [r.cx_V.order (l := 8), c, r.interval, r.L_pos] with i v c t l
    exact solve_vorts_real (k := 2) (by decide) l t.1 t.2 le_rfl v c .zero
  have zi i : X i (r.start i) = 0 := vorts_initial
  have low x : PolyGrowth (eval X r.start x) :=
    PolyGrowth.zero.congr (holds_of_all fun i => (congrFun (zi i) _).symm)
  have cg : r.CxR 2 (crossF r.dV r.ω) := by
    filter_upwards [c.order (l := 2), (r.cx_ω.order (l := 2)).cxR, r.L_pos] with i v w l
      using v.bil0 w l .cross
  refine ⟨X, r.vort_tempered cx ex low b, r.uniq r.cx_π.order (cx.cross r.cx_ω.order)
    (r.frozen h) ?_ (r.good.mono fun _ g => g.π_imp) ?_ cg⟩
  · exact holds_of_all fun i => funext fun x => by rw [crossF, zi, Pi.zero_apply, cross_zero_left]
  filter_upwards [ex, r.rider_ω, cx.smooth (l := 1), r.cx_ω.smooth (l := 1),
    r.same_V, div_wind r.cx_ω.order] with i dx dw sx sw v d
  exact cross_imp (fun _ ht => by rw [v ht]; exact d _ ht) sx sw dx dw

/-- Euler input bounds at parameter 1, to estimate the ambient variation. -/
def AtOne := Ev i, EulerData (r.p i) (r.P i) (r.Λ i) r.k ((r.s i).pt 1)

omit [RealExistCore] in
lemma breeze (h : r.AtOne) : r.CxR 8 r.dV ∧ r.Tempered r.dV := by
  let w : Flow := fun i => (r.s i).tan.w
  have eq : r.Same w (fun i => ((r.s i).pt 1).w) := by
    filter_upwards [r.echo.zero] with i z
    intro t ht
    change w i t = (_ + (1 : ℝ) • w i) t
    rw [one_smul, Pi.add_apply, z _ ht, zero_add]
  constructor
  · have price : (8 : ℕ∞ω) ≤ high r.k := by
      exact_mod_cast show 8 ≤ high r.k by unfold high; omega
    have c : r.CxR 8 (r.proj r.π) := (Cx.curl (k := 8) r.cx_π.order).bs.cxR
    filter_upwards [eq, h, r.L_pos, c] with i e g l c
    exact ((g.reg.of_le price).congr e).add c l
  intro t ht Y
  refine PolyGrowth.add (show PolyGrowth (eval w t Y) from ?_)
    (r.coarse_π.curl.bs.tempered ht Y)
  have b : Ev i, ‖eval w t Y i‖ ≤ (r.p i).tierBudget 170000 * r.R t i ^ (-1.3 : ℝ) := by
    filter_upwards [eq, h, ht] with i e g m
    rw [eval, e m]
    exact (g.jet _ m 0 _ trivial).norm_le
  growth [b, r.tierBudget_bound 170000, (r.depth ht).2]

/-- In such variations, where vorticity is rapid the impulse is rapid too.
This will allow truncation of the packet symbol. -/
lemma shaded (h : r.Frost) (s : r.AtOne)
    {u} (hu : r.DeepTime u) (Y) (z : Rapid (eval r.ω u Y)) : Rapid (eval r.π u Y) := by
  obtain ⟨X, b, e⟩ := r.displacement h (r.breeze s).1 (r.breeze s).2
  refine (b hu Y).mul_bound_rapid z ?_
  filter_upwards [e, hu] with i e m
  rw [eval, e m]
  exact norm_cross_le ..

end

/-- If also no ambient variation, the impulse is rapid everywhere. Indeed
use feedback just as in comparing against an approximate impulse, here zero. -/
lemma dark [Separated e] [ImpulseTheory] [NearlyInternal.ColKernelTheory] [RealExistCore]
    (h : r.Frost) (s : r.SoloWind) {a} (ha : PolyGrowth a) : r.Tiny (r.sp a) := by
  obtain ⟨w, m⟩ := r.model r.burns.toTraces
  have b := Coarse.curl (k := 1) (r.coarse_sp ha)
  refine (r.feedback ⟨r.cx_sp a, b.tempered, ?_, m.thin, ?_, _, r.spark s a, ?_⟩
    (U := r.proj (r.sp a))).1
  · exact sub_self (r.proj (r.sp a)) ▸ tiny_zero
  · intro Y
    refine Rapid.zero.congr ((r.frozen h).mono fun i z => ?_)
    change 0 = a i • r.π i _ _
    rw [z, Pi.zero_apply, smul_zero]
  · exact (b.bs.tempered.cross (r.tight m.approx_vort)).of_same (holds_of_all fun _ _ _ =>
      funext fun _ => (cross_sub_right ..).symm)

end Run
end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
