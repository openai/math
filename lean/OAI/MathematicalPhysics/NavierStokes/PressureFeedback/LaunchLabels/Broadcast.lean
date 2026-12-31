module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels.LaunchLabelsEstimate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.Episode
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.CommonFilm
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField HarmonicTransfer BufferedCylinder WindingPlacement Cadence Address Set
open Filter Metric
open Deep Asymptotic.Wind LaunchDepth
open scoped Topology FastCol Matrix Matrix.Norms.Elementwise

private def matAct [Scale] (A : AsymptoticMatrix3) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  A.mulVecLin.toContinuousLinearMap

/-!
## Screening one episode

Transfer through its clock, current level's circular labels, and the
Playback chart with its material unknowns. Includes the smallness and
deformation estimates for agreeing through collars.
-/

section

variable [Scale]

lemma thin {x : AsymptoticVector3} {r : 𝓡} (h : x ∈ strip 0.4) (l : 0.4 ≤ r) :
    x ∈ LaunchDepth.tube r := ⟨h.1.trans l, h.2.trans l⟩

lemma chart_same {Y : Bool → AsymptoticVector3 → AsymptoticVector3}
    (c : LaunchDepth.Chart Y) {b : Bool} {p q}
    (hp : p ∈ strip 0.4) (hq : q ∈ strip 0.4)
      (e : Y b p = Y b q) : Same p q := by
  obtain ⟨_, i, h, rfl⟩ := c.inj (thin hp (by norm_num)) (thin hq (by norm_num)) e
  refine ⟨i, h, congrArg (p + ·) ?_⟩
  funext j
  fin_cases j <;> simp [asymptoticUnitVec, mk3]

lemma curl_alg (J A : AsymptoticMatrix3) (n : AsymptoticVector3) (ne : J.det ≠ 0) :
    (J * A) *ᵥ (A.adjugate *ᵥ n) =
      (J * A).det • (J.det⁻¹ • (J *ᵥ n)) := by
  rw [← Matrix.mulVec_mulVec, mulVec_adj, Matrix.mulVec_smul,
    Matrix.det_mul, mul_comm J.det,
    mul_smul, smul_inv_smul₀ ne]

namespace Live

variable {t : 𝓡} {x : AsymptoticVector3}

lemma trace_der {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    {I : Set 𝓡} {X : Set AsymptoticVector3}
    (hf : RegularOn f (I ×ˢ X)) (ht : I ∈ 𝓝 t) (hx : x ∈ X) :
    HasDerivAt (fun s => f (s, x)) (dirDerivWithin univ 1 (fun s => f (s, x)) t) t :=
  hasDerivAt_dirDerivWithin ((hf.holdRight hx).regAt ht).diff

lemma photo_curl {e : LaunchDepth.EvalParams} {r : LaunchDepth.Cassette}
    {Y} (c : Cassette.Photo e r Y)
    {u : AsymptoticVector3 → AsymptoticVector3}
      (ru : RegularAt u x) (ok : u x ∈ LaunchDepth.tube (4/5))
    (rn : RegularAt (r.w.N false) (u x)) :
    let K := jacobianWithin univ (r.motion Y false) (u x) * jacobianWithin univ u x
    K *ᵥ ccurl univ (fun y => (jacobianWithin univ u y)ᵀ *ᵥ r.w.N false (u y)) x =
      K.det • (r.read Y).ω (r.motion Y false (u x)) := by
  have d := c.value false ok
  dsimp only [Raw.ω] at *
  rw [ccurl_pull ru rn, d]
  exact curl_alg _ _ _ (c.sign false ok).ne'

variable [Params]

lemma phase_regular (e : Episode) : Regular e.phase := by
  rw [funext e.phase_eq]
  exact (.add (.const _) ((RegularOn.const _).mul .id))

lemma phase_der (e : Episode) (t) : HasDerivAt e.phase loopScale⁻¹ t := by
  rw [funext e.phase_eq]
  exact (((hasDerivAt_id' t).const_mul _).const_add _).congr_deriv (mul_one _)

variable [Day] [Hall] {e : Episode} {I : Set 𝓡} {σ : 𝓡}

lemma u_tube [Address] [Ready₁] {i} (hi : i ≤ t1.m) {x} (hx : x ∈ disk) {r} (hr : 0.4 ≤ r) :
    U₁ i x ∈ LaunchDepth.tube r :=
  thin (Ready₁.strip hi hx) hr

lemma mono (h : Live e I) {J} (o : IsOpen J) (s : J ⊆ I) : Live e J :=
  ⟨h.law, h.depth, o, h.clock.mono_left s⟩

lemma time_nhd (h : Live e I) (ht : t ∈ I) : e.showtime ∈ 𝓝 (e.phase t) :=
  isOpen_thicken.mem_nhds (h.clock ht)

lemma vel [Address] [HarmCol] (e : Episode) (t σ x) :
    (showpiece e).u (t, σ) x = loopScale⁻¹ • (e.shot σ).vel (e.phase t) x := by
  let f := ((showpiece e).L (t, σ)).b x
  change e.play.prog t x + (1 : 𝓡) • f =
    loopScale⁻¹ • (e.playback.play.prog (e.phase t) x + loopScale • f)
  rw [smul_add, one_smul, e.prog, Pi.smul_apply, inv_smul_smul₀ (cpowN_pos _).ne']

variable [FarApart] [DayOK]

lemma small (h : Live e I) (hs : ‖σ‖ < Slot.tiny) :
    (e.shot σ).Small aperture legWidth (Deep.size e.i) σ := by
  have b := tiny_div_radius hs e.i
  have k := h.law.small b
  rwa [mul_div_cancel₀ _ (radius_ne _)] at k

variable [NearlyInternal.ColKernelTheory]

variable [Address]

lemma small_curl (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) (x) :
    ‖((showpiece e).L (t, σ)).ω x‖ ≤ Deep.delta :=
  ((h.small hs).curl (h.clock ht) x).trans (by
    change (ladder e.i).L⁻¹ ^ 32 * _ ≤ _
    rw [ladder_L]
    exact (mul_le_of_le_one_left (size_pos _).le (by tfast)).trans (size_le _))

section
variable [HarmCol]

/-- Carry the tight chart under the episode's time change. -/
lemma tight (h : Live e I) (hs : ‖σ‖ < Slot.tiny) :
    Raw.Tight I (fun t => (showpiece e).u (t, σ)) (dn 1e-25 ^ 2) := by
  intro a ha
  rw [← ladder_L e.i]
  obtain ⟨r, hr, X, g, b⟩ := (h.small hs).ready.tight _ (h.clock ha)
  refine ⟨r, hr, fun t => X (e.phase t),
    g.comp (((phase_regular e).after RegularOn.id.fst).prod RegularOn.id.snd)
      (fun _ hp => ⟨h.clock hp.1, hp.2⟩), ?_⟩
  intro x hx
  refine ⟨(b x hx).1, ?_⟩
  intro t ht
  obtain ⟨d, q⟩ := (b x hx).2 _ (h.clock ht)
  refine ⟨?_, q⟩
  dsimp only
  rw [vel, ← d]
  exact dirDerivWithin_of_hasDerivAt
    ((trace_der g (h.time_nhd ht) (mem_ball_zero_iff.mpr hx)).scomp t (phase_der e t))

lemma pair (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny)
    (x y : AsymptoticVector3) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(showpiece e).u (t, σ) x - (showpiece e).u (t, σ) y‖ ≤ rate * ‖x-y‖ := by
  rw [vel, vel, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left ((h.small hs).ready.vel_lip (h.clock ht) hx hy)
    (norm_nonneg _)).trans ?_
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _)

end

variable [Ready₁]

lemma inj (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) :
    InjOn (fun x => (showpiece e).Y ((t, σ), x)) disk :=
  fun _ hx _ hy g => (Ready₁.print h.depth).inj hx hy
    (chart_same ((h.small hs).ready.photo (h.clock ht)).chart (b := false)
      (Ready₁.strip h.depth hx) (Ready₁.strip h.depth hy) g)

lemma y_der [HarmCol] (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    HasDerivAt (fun s => (showpiece e).Y ((s, σ), x))
      ((showpiece e).u (t, σ) ((showpiece e).Y ((t, σ), x))) t := by
  rw [vel]
  have tr := (h.small hs).ready.trajectory false (u_tube h.depth hx (by norm_num))
  exact ((tr.deriv _ (h.clock ht)).hasDerivAt (h.time_nhd ht)).scomp t (phase_der e t)

variable [AddressOK]

lemma frame (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    (showpiece e).F (t, σ) x =
      jacobianWithin univ ((e.shot σ).motion (e.phase t) false)
        (U₁ e.i x) * jacobianWithin univ (U₁ e.i) x := by
  have r : Regular ((e.shot σ).motion (e.phase t) false) :=
    ((h.small hs).ready.photo (h.clock ht)).chart.reg false
  exact jacobianWithin_comp (r.regAt univ_mem).diff
    ((Ready₁.print h.depth).reg.regAt (View.disk_nhd hx)).diff

/-- Momentum evolution after pullback by the current fold. -/
lemma n_der (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    HasDerivAt (fun s => (showpiece e).N ((s, σ), x))
      (σ • (((showpiece e).F (t, σ) x)ᵀ *ᵥ
        ((showpiece e).L (t, σ)).force ((showpiece e).Y ((t, σ), x)))) t := by
  have b := (h.small hs).ready
  have a : HasDerivAt (fun s => (e.shot σ).n s false (U₁ e.i x))
      ((loopScale * σ) •
        ((jacobianWithin univ ((e.shot σ).motion (e.phase t) false) (U₁ e.i x))ᵀ *ᵥ
          ((showpiece e).L (t, σ)).force ((showpiece e).Y ((t, σ), x)))) (e.phase t) := by
    exact (trace_der (b.n_reg false) (h.time_nhd ht) trivial).congr_deriv
      (b.n_dot (h.clock ht) false (u_tube h.depth hx (by norm_num)))
  have d := a.scomp t (phase_der e t)
  rw [mul_smul, inv_smul_smul₀ (cpowN_pos _).ne'] at d
  rw [h.frame ht hs hx, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul]
  exact (matAct (jacobianWithin univ (U₁ e.i) x)ᵀ).hasFDerivAt.comp_hasDerivAt t d

lemma curl (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) (hx : x ∈ disk) :
    (showpiece e).F (t, σ) x *ᵥ ccurl univ (fun y => (showpiece e).N ((t, σ), y)) x =
      ((showpiece e).F (t, σ) x).det •
        ((showpiece e).L (t, σ)).ω ((showpiece e).Y ((t, σ), x)) := by
  have b := (h.small hs).ready
  have r : Regular ((e.shot σ).n (e.phase t) false) :=
    (b.n_reg false).holdLeft (h.clock ht)
  rw [h.frame ht hs hx]
  exact photo_curl (b.photo (h.clock ht))
    ((Ready₁.print h.depth).reg.regAt (View.disk_nhd hx))
    (u_tube h.depth hx (by norm_num)) (r.regAt univ_mem)

variable [HarmCol]

lemma snapshot (h : Live e I) (ht : t ∈ I) (hs : ‖σ‖ < Slot.tiny) :
    (showpiece e).Snapshot (t, σ) where
  confined := (h.small hs).ready.confined _ (h.clock ht)
  div := e.play.prog_cdiv t
  inj := h.inj ht hs
  cage _ _ := ((h.small hs).ready.photo (h.clock ht)).pos false _
  speed _ hx := (slice_der h.reg_y (h.open'.mem_nhds ht) hs hx).unique (h.y_der ht hs hx)
  curl _ hx := h.curl ht hs hx
  dot _ hx := (slice_der h.reg_n (h.open'.mem_nhds ht) hs hx).unique (h.n_der ht hs hx)
  pair := h.pair ht hs

/-- Episode playback, with the extra uniqueness data near seams. -/
lemma edge (h : Live e I) : (showpiece e).Edge I := by
  have bound := expense_le e.i
  obtain ⟨ev, p⟩ := (h.law.reel h.open' h.clock).evolving_price bound
  simp only [mul_one] at ev
  refine {
    evolve := ev
    room := ⟨_, one_le_pow₀ e.e.one_lt.le, (h.law.coarse h.clock).shrink (by tfast)⟩
    y := h.reg_y
    n := h.reg_n
    now hz := h.snapshot hz.1 (slot hz)
    small _ hz := h.small_curl hz.1 (slot hz)
    tight hs := h.tight hs
    window _ hz := ev.window hz zero_le_one
      ((p _ hz).weaken bound le_rfl zero_le_one)
  }

end Live
end

/-!
## Launch data

At each virtual launch we have planarity, even to first variation in tension.
-/

section

open ReferenceMotion (line)

variable [Scale]

lemma unscale {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {f : 𝓡 → X} {r : 𝓡} {w} (ne : r ≠ 0) (h : HasDerivAt (fun z => f (r * z)) w 0) :
    HasDerivAt f (r⁻¹ • w) 0 := by
  have d := h.scomp_of_eq 0 ((hasDerivAt_id' _).const_mul r⁻¹) (by simp)
  simpa [Function.comp_def, mul_inv_cancel_left₀ ne] using d

/-- Flat launch data on the play room. -/
structure Still (w : 𝓡 → LaunchDepth.State) : Prop where
  x (p) : (w 0).X false p = p
  n (p) : line ((w 0).N false p)
  δx (p) : ∃ v, HasDerivAt (fun z => (w z).X false p) v 0 ∧ v 2 = 0
  δn (p) : ∃ v, HasDerivAt (fun z => (w z).N false p) v 0 ∧ line v

/-- From launch-correction data: the needed planarity of room momentum
and parcel shift at launch. Convert back from relative disc parameter. -/
lemma still {f : 𝓡 → LaunchDepth.Cassette} {e δ K σ} {r : 𝓡} (ne : r ≠ 0)
    (h : Cassette.Launch e δ K σ (fun z => f (r * z))) :
    Still (fun z => (f z).w) := by
  have s := h.spool.planar
  have x := s.x
  have n := s.zero.2
  rw [mul_zero] at x n
  have d (p) := (h.spool.plot.1 false p).differentiableAt (z := 0) (by simp)
  refine ⟨fun p => by simp [State.X, x], n false, ?_, ?_⟩
  · intro p
    have g := (d p).fst.hasDerivAt
    refine ⟨_, unscale ne (g.const_add p), ?_⟩
    rw [Pi.smul_apply, ← (hasDerivAt_pi.mp g 2).deriv]
    exact (congrArg (r⁻¹ • ·) (s.tangent ⟨false, p, .x, 2⟩ rfl)).trans (smul_zero _)
  · intro p
    have g := (d p).snd.hasDerivAt
    refine ⟨_, unscale ne g, fun i hi => ?_⟩
    rw [Pi.smul_apply, ← (hasDerivAt_pi.mp g i).deriv]
    exact (congrArg (r⁻¹ • ·) (s.tangent ⟨false, p, .n, i⟩ hi)).trans (smul_zero _)

lemma line_pull {A : AsymptoticMatrix3} (h : line (A 2)) {v} (hv : line v) :
    line (Aᵀ *ᵥ v) := by
  intro i hi
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    hv 0 (by decide), hv 1 (by decide), h i hi]

lemma slip_pull {A B : AsymptoticMatrix3} (h : line (A 2)) {v : AsymptoticVector3} (hv : v 2 = 0) :
    ((B * A).adjugate *ᵥ (B *ᵥ v)) 2 = 0 := by
  rw [Matrix.adjugate_mul_distrib, ← Matrix.mulVec_mulVec, adj_mulVec,
    Matrix.mulVec_smul, Pi.smul_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.adjugate_fin_three,
    h 0 (by decide), h 1 (by decide), hv]

lemma axial {U : AsymptoticVector3 → AsymptoticVector3} {x} (r : RegularAt U x) {k d : 𝓡}
    (e : ∀ᶠ p in 𝓝 x, U p 2 = k * (p 2 + d)) : line (jacobianWithin univ U x 2) := by
  intro i hi
  have a := (RegularAt.id (p := x)).apply 2
  rw [jacobianWithin_apply, ← r.cdr.dirDerivWithin_apply, dirDerivWithin_congr_near e,
    (a.add (.const d)).cdr.dirDerivWithin_const_mul, dirDerivWithin_add_const,
      RegularAt.id.cdr.dirDerivWithin_apply, dirDerivWithin_id_univ]
  simp [asymptoticUnitVec, hi.symm]

variable [Params]

variable [Hall] [Address]

/-- Carry launch data through the fold `U`. As it preserves horizontals
(tangent vectors) it also preserves verticals in pullback of covectors. -/
lemma flat_launch [AddressOK] {v : View} {I : Set 𝓡} {t}
    (g : v.Works I) (ht : t ∈ I)
    {w} (s : Still w) {U B : AsymptoticVector3 → AsymptoticVector3} (r : RegularOn U disk)
    {k d : 𝓡} (e : ∀ p ∈ disk, U p 2 = k * (p 2 + d)) (b : Regular B)
    (Y : ∀ σ, ‖σ‖ < Slot.tiny → ∀ x, v.Y ((t, σ), x) = B ((w σ).X false (U x)))
    (N : ∀ σ, ‖σ‖ < Slot.tiny → ∀ x, v.N ((t, σ), x) =
      (jacobianWithin univ U x)ᵀ *ᵥ (w σ).N false (U x)) :
    (∀ x, v.pos (t, x) = B (U x)) ∧ v.Flat t := by
  have y (x) := (Y 0 zero_tiny x).trans (congrArg B (s.x _))
  have L {x} (hx : x ∈ disk) :=
    axial (r.regAt (View.disk_nhd hx)) (eventually_of_mem (View.disk_nhd hx) e)
  have nhd {x} (hx : x ∈ disk) : HyperfiniteJoining.scope I ×ˢ disk ∈ 𝓝 ((t, 0), x) :=
    prod_mem_nhds (scope_nhd (g.open'.mem_nhds ht) zero_tiny) (View.disk_nhd hx)
  refine ⟨y, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    rw [View.impulse, N 0 zero_tiny]
    exact line_pull (L hx) (s.n _)
  · intro x hx
    obtain ⟨a, h, p⟩ := s.δn (U x)
    have u : v.δN (t, x) = (jacobianWithin univ U x)ᵀ *ᵥ a :=
      (stress_dirDerivWithin (g.n.regAt (nhd hx))).hasDerivAt.unique
        (((matAct _).hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq
          (tiny_near.mono fun _ hs => N _ hs x))
    rw [u]; exact line_pull (L hx) p
  · intro x hx
    obtain ⟨a, h, p⟩ := s.δx (U x)
    have F : v.F (t, 0) x = jacobianWithin univ B (U x) * jacobianWithin univ U x :=
      (jacobianWithin_congr (Eventually.of_forall y)).trans
        (jacobianWithin_comp (b.regAt univ_mem).diff (r.regAt (View.disk_nhd hx)).diff)
    have der := hasDerivAt_dirDerivWithin_comp (b.regAt univ_mem).diff h
    rw [← jacobianWithin_mulVec, s.x] at der
    have u : v.δY (t, x) = jacobianWithin univ B (U x) *ᵥ a :=
      (stress_dirDerivWithin (g.y.regAt (nhd hx))).hasDerivAt.unique
        (der.congr_of_eventuallyEq (tiny_near.mono fun _ hs => Y _ hs x))
    rw [View.slip, u, F]; exact slip_pull (L hx) p

end

/-! ## Pieces -/

section

variable [Scale] [Params] [Day] [Hall]

variable {i j : ℕ} {t : 𝓡} {F : Film}

omit [Day] [Hall] in
lemma phase_left (e : Episode) : e.phase e.a = 0 := by
  rw [Episode.phase, elapsed, sub_self, zero_div]

lemma gate_phase (F : Film) (j) :
    (F.entry j).phase (t1.gate j) = (roll.loom.short j).time := enter_date j

lemma start_chart [DayOK] [FarApart] [Play.API] [HallOK] (F : Film) (hi : i ≤ t1.m) :
    (F.entry i).playback.chart ((F.entry i).phase (t1.start i)) = roll.hub i := by
  have h := (track_laws.short_before hi (t := t1.start i)
    (subset_thicken track_laws.pause_pos le_rfl)).f
  rw [Episode.phase_eq]
  exact funext fun b => funext fun x => congrFun h _

section
variable [FarApart]

lemma air {e : Episode} (h : e.Law) (he : e.i ≤ t1.m) :
    Live e (thicken Cadence.collar (Icc e.a e.b)) := by
  refine ⟨h, he, isOpen_thicken, ?_⟩
  rintro t ⟨s, hs, d⟩
  apply mem_thicken_of_close (h.time (subset_thicken (Real.exp_pos _) hs))
  rw [Episode.phase, elapsed, elapsed, ← sub_div, sub_sub_sub_cancel_right, norm_div]
  exact (div_lt_div_of_pos_right d (by tfast)).trans_le (by tfast)

variable [DayOK] [HallOK] [Dates]

lemma pass_regular (hi : i < t1.m) : Regular roll.pass.E := by
  obtain ⟨_, h⟩ := good_roll.law
  have m := ((h.skein good_roll.pos good_roll.norm good_roll.ladder).above hi).ok
  exact (m.law.good m.fits).reg

variable [NearlyInternal.ColKernelTheory] [Play.API]

lemma live_pre (g : F.Runs) (hi : i ≤ t1.m) : Live (F.entry i) (Track.shortBand t1 i) :=
  air (g.ready.entry hi) hi

lemma live_hop (g : F.Runs) (hi : i < t1.m) : Live (F.link i) (Track.joinBand t1 i) :=
  air (g.ready.link hi) hi

end

variable [Address]

/-- Short piece: a launch through its gate. -/
abbrev pre (F : Film) (i : ℕ) := showpiece (F.entry i)
/-- Joining piece from one gate to the next. -/
abbrev hop (F : Film) (i : ℕ) := showpiece (F.link i)

/-- Seamless playback data for a film. -/
structure Seated (F : Film) : Prop where
  first {i : ℕ} : i ≤ t1.m → (pre F i).Works (Track.shortBand t1 i)
  next {i : ℕ} : i < t1.m → (hop F i).Works (Track.joinBand t1 i)
  left {i : ℕ} : i < t1.m → (hop F i).Same (pre F i) (seam i)
  right {i : ℕ} : i < t1.m → (hop F i).Same (pre F (i+1)) (seam (i+1))
  opener : Opener F (pre F t1.m)
  entry {i : ℕ} : i ≤ t1.m → ∀ x ∈ disk, (pre F i).pos (t1.start i, x) = gate₁ i x
  flat {i : ℕ} : i ≤ t1.m → (pre F i).Flat (t1.start i)

section
variable [FarApart] [DayOK] [HallOK] [Dates]
  [NearlyInternal.ColKernelTheory] [Play.API]

/-- Identify playback at launch time with the corresponding cassette. -/
lemma launch (g : F.Runs) (hi : i ≤ t1.m) {σ} (hs : ‖σ‖ < Slot.tiny) :
    let c := roll.node i (F.root σ)
    (pre F i).L (t1.start i, σ) = c.read (roll.hub i) ∧
    (∀ x, (pre F i).Y ((t1.start i, σ), x) = c.motion (roll.hub i) false (U₁ i x)) ∧
    (∀ x, (pre F i).N ((t1.start i, σ), x) =
      (jacobianWithin univ (U₁ i) x)ᵀ *ᵥ c.w.N false (U₁ i x)) := by
  let e := F.entry i
  let s := e.shot σ
  have time : e.phase (t1.start i) = s.p.line.start :=
    (phase_left e).trans (DayOK.law.toFrame.laws.short hi).2.1.runs_start.symm
  have start : s.atTime (e.phase (t1.start i)) = roll.node i (F.root σ) := by
    rw [time]
    exact ((live_pre g hi).small hs).ready.start
  dsimp only
  rw [← start, ← start_chart F hi]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

variable [Ready₁]

lemma opener (g : F.Runs) : Opener F (pre F t1.m) := by
  have n (c) : roll.node t1.m c = c := roll.node_top _
  have y : roll.hub t1.m = Deep.hub := by
    funext b x
    exact congrArg (· • room b x) roll.base_top
  have p {σ} (hs : ‖σ‖ < Slot.tiny) := launch g le_rfl hs
  simp only [n, y, funext Ready₁.U₁_root] at p
  exact ⟨fun hs => (p hs).1, fun hs x _ => (p hs).2.1 x, fun hs x _ => (p hs).2.2 x⟩

variable [Encore] [Act] [GridOK] [AddressOK]
  [HarmCol]

lemma launch_planar (g : F.Runs) (hi : i ≤ t1.m) :
    (∀ x, (pre F i).pos (t1.start i, x) = gate₁ i x) ∧ (pre F i).Flat (t1.start i) :=
  flat_launch (B := roll.hub i false) (live_pre g hi).edge.toWorks (start_short hi)
    (still (f := fun σ => roll.node i (F.root σ)) (radius_ne i) (g.ready.cassette hi))
    (Ready₁.print hi).reg (fun _ => (Ready₁.print hi).axial)
    (.smul (.const _) (room_regular _)) (fun _ hs => (launch g hi hs).2.1)
    (fun _ hs => (launch g hi hs).2.2)

end

/-! ## Seams -/

variable [Encore] [Act]

section
variable [Routes]

lemma ambient_pre (F : Film) (hi : i ≤ t1.m) (ht : t ∈ (Track.shortBand t1) i) :
    (pre F i).H t = (Track.play t1 i).prog t := by
  rw [rt.short hi] at ht
  rw [Play.prog, (rt.play_initial hi ht.2).cmd]; rfl

lemma ambient_seam (F : Film) (hi : i ≤ t1.m) (ht : t ∈ seam i) :
    (pre F i).H t = t1.whole.prog t := by
  rw [ambient_pre _ hi (seam_short hi ht), Play.prog, (rt.play_suffix hi ht.2).cmd]
  rfl

end

variable [FarApart] [GridOK]

omit [Address] in
lemma gate_pause : Cadence.collar ≤ t1.pause :=
  (by tfast : _ ≤ Real.exp (-_)) |>.trans (GridOK.timed₁.wide.le.trans laws.width_le)

lemma ambient_hop (F : Film) (hj : j < t1.m) (ht : t ∈ (Track.joinBand t1) j) :
    (hop F j).H t = t1.whole.prog t := by
  rw [Play.prog, (laws.same_join hj (thicken_radius_mono gate_pause ht)).cmd]
  rfl

variable [Routes] [DayOK] [HallOK] [Dates] [AddressOK] [Ready₁]
  [HarmCol] [Play.API]
  [NearlyInternal.ColKernelTheory]

/-- A joining piece plays seamlessly with both of its neighboring short pieces.
`E` is the room-label change (one fold at the left seam; identity at the right). -/
lemma same_gate (g : F.Runs) (hi : i < t1.m) (hj : j ≤ t1.m)
    (s : seam j ⊆ (Track.joinBand t1) i)
    {E : AsymptoticVector3 → AsymptoticVector3}
      (r : Regular E) (addr : EqOn (U₁ j) (E ∘ U₁ (i+1)) disk)
    (h : ∀ σ : 𝓡, ‖σ‖ < Slot.tiny → Series.Seam
      ((F.link i).shot σ) ((F.link i).phase (t1.gate j))
      ((F.entry j).shot σ) ((F.entry j).phase (t1.gate j)) E) :
    (hop F i).Same (pre F j) (seam j) := by
  have a : EqOn (hop F i).H (pre F j).H (seam j) :=
    fun _ ht => (ambient_hop F hi (s ht)).trans (ambient_seam F hj ht).symm
  have o := (seam_open j).isOpen
  refine ((live_hop g hi).mono o s).edge.same ((live_pre g hj).mono o (seam_short hj)).edge
    ?_ a (fun _ ht => (seam_ord j).uIcc_subset (gate_seam j) ht)
    (fun t => (Routes.routes₁.gate_overlap j t).mp)
  have m {x} (hx : x ∈ disk) : U₁ (i+1) x ∈ LaunchDepth.tube (3/5) := Live.u_tube hi hx (by norm_num)
  refine ⟨a (gate_seam j), fun σ hs => (h σ hs).raw.symm, ?_, ?_⟩
  · intro σ hs x hx
    have k := (h σ hs).motion false (m hx)
    rw [← Function.comp_apply (f := E), ← addr hx] at k
    exact k.symm
  · intro σ hs x hx
    have c : jacobianWithin univ (U₁ j) x = jacobianWithin univ E
      (U₁ (i+1) x) * jacobianWithin univ (U₁ (i+1)) x := by
      have u := View.disk_nhd hx
      exact (jacobianWithin_congr (eventually_of_mem u fun _ hz => addr hz)).trans
        (jacobianWithin_comp (r.regAt univ_mem).diff ((Ready₁.print hi).reg.regAt u).diff)
    have k := (h σ hs).n false (m hx)
    rw [show E (U₁ (i+1) x) = U₁ j x from (addr hx).symm] at k
    have w := congrArg ((jacobianWithin univ (U₁ (i+1)) x)ᵀ *ᵥ ·) k
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← c] at w
    exact w.symm

lemma seated (g : F.Runs) : Seated F where
  first hi := (live_pre g hi).edge.toWorks
  next hi := (live_hop g hi).edge.toWorks
  entry hi x _ := (launch_planar g hi).1 x
  flat hi := (launch_planar g hi).2
  opener := opener g
  left {i} hi := same_gate g hi hi.le (seam_left hi) (pass_regular hi)
    (fun _ => Ready₁.U₁_succ hi) fun _ hs => by
      have d : (F.link i).phase (t1.gate i) = 0 := phase_left (F.link i)
      rw [d, gate_phase]
      exact (good_roll.linked (g.fits hs)).enter hi
  right {i} hi := same_gate g hi hi (seam_right hi) RegularOn.id (fun _ _ => rfl) fun _ hs => by
    have d : (F.link i).phase (t1.gate (i+1)) = (roll.loom.join i).time := leave_date hi
    rw [d, gate_phase]
    exact (good_roll.linked (g.fits hs)).leave hi

end

/-! ## Rolling up the joins -/

section

variable [Scale] [Params] [Day] [Hall]

variable {i j : ℕ} {t : 𝓡} {F : Film}

variable [Encore] [Act] [Address]

/-- Single play traversing all gates from i through parking. -/
structure RollUp (F : Film) (i : ℕ) (v : View) : Prop where
  works : v.Works (span i)
  seam {j : ℕ} : i ≤ j → j ≤ t1.m → v.Same (pre F j) (seam j)
  join {j : ℕ} : i ≤ j → j < t1.m → v.Same (hop F j) (Track.joinBand t1 j)

/-- Piece decomposition on a path reaching parking. -/
structure Playthrough (F : Film) (i : ℕ) (v : View) : Prop where
  works : v.Works (filmHours i)
  entry : v.Same (pre F i) (Track.shortBand t1 i)
  join {j : ℕ} : i ≤ j → j < t1.m → v.Same (hop F j) (Track.joinBand t1 j)

section
variable [Routes] [AddressOK]

/-- Splice the episode on I to the suffix beginning at gate i. -/
lemma splice {u v : View} {I J : Set 𝓡} (hi : i ≤ t1.m)
    (oi : OpenRep I) (gu : u.Works I) (gv : v.Works (span i))
    (left : I = J ∩ (Track.toGate t1) i)
      (right : span i ⊆ J ∩ (Track.early t1))
    (same : u.Same v (seam i)) :
    ∃ w : View, w.Works (J ∩ (Track.early t1)) ∧ w.Same u I ∧ w.Same v (span i) := by
  have early : (Track.toGate t1) i ⊆ (Track.early t1) := rt.to_mono hi le_rfl
  have e : I ∪ span i = J ∩ (Track.early t1) := by
    rw [left]
    exact Subset.antisymm (union_subset (inter_subset_inter_right _ early) right)
      (fun t p => (rt.split i t).imp (⟨p.1, ·⟩) (⟨·, p.2⟩))
  rw [← e]
  apply gu.join gv oi (span_open i) (t := t1.gate i)
  · rw [left]; exact fun _ h => ⟨(right h.1).1, subset_thicken (Real.exp_pos _) h.2⟩
  · rw [left]; exact fun _ h => ⟨subset_thicken (Real.exp_pos _) h.2, early h.1.2⟩
  · rw [left]; exact same.mono (fun _ h => ⟨h.1.2, h.2.1⟩)

lemma Seated.roll (h : Seated F) (hi : i ≤ t1.m) : ∃ v, RollUp F i v := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨_, (h.first le_rfl).mono (span_open _).isOpen
      (fun _ ht => seam_short le_rfl ⟨ht.2, ht.1⟩), ?_, fun u v => (v.not_ge u).elim⟩
    intro j u v
    rw [← le_antisymm u v]
    exact .refl ..
  | @of_succ i hi ih =>
    obtain ⟨v, r⟩ := ih
    obtain ⟨u, w, a, b⟩ := splice hi (Track.open_joinBand t1 i) (h.next hi) r.works
      (rt.join hi) (span_anti (Nat.le_succ i) hi)
      ((h.right hi).trans (r.seam le_rfl hi).symm)
    refine ⟨u, w, ?_, ?_⟩
    · rintro j ij jm
      rcases ij.eq_or_lt with rfl | ij
      · exact (a.mono (seam_left hi)).trans (h.left hi)
      exact (b.mono ((seam_span jm).trans (span_anti ij jm))).trans (r.seam ij jm)
    · rintro j ij jm
      rcases ij.eq_or_lt with rfl | ij
      · exact a
      exact (b.mono ((join_span jm).trans (span_anti ij jm.le))).trans (r.join ij jm)

lemma Seated.playthrough (h : Seated F) {b} (r : RollUp F 0 b) (hi : i ≤ t1.m) :
    ∃ v, Playthrough F i v ∧ v.Same b (span i) := by
  obtain ⟨v, w, a, g⟩ := splice hi (Track.open_shortBand t1 i) (h.first hi)
    (r.works.mono (span_open _).isOpen (span_anti (Nat.zero_le i) hi))
    (rt.short hi) (span_hours hi) (r.seam (Nat.zero_le i) hi).symm
  exact ⟨v, ⟨w, a, fun ij jm =>
    (g.mono ((join_span jm).trans (span_anti ij jm.le))).trans (r.join (Nat.zero_le _) jm)⟩, g⟩

end

variable [GridOK] [FarApart]

lemma Playthrough.layer [Dates] {v} (r : Playthrough F 0 v) (g : F.Runs) :
    EqOn v.L F.layer (HyperfiniteJoining.scope (HyperfiniteJoining.stage Day.launch Day.park)) := by
  have m : Slot.tiny ≤ Cadence.collar := by tfast
  rintro z hz
  rcases cover hz.1 with h | ⟨i, hi, h⟩
  · have a : z.1 ∈ Film.opening 0 := (show z.1 ∈ HyperfiniteJoining.stage (t1.start 0) _ from by
      rw [laws.start_zero]; exact h)
    exact (r.entry.layer ⟨thicken_radius_mono m a, hz.2⟩).trans (g.first ⟨a, hz.2⟩).symm
  · exact ((r.join (Nat.zero_le _) hi).layer ⟨thicken_radius_mono m h, hz.2⟩).trans
      (g.next hi ⟨h, hz.2⟩).symm

variable [Routes]

lemma Playthrough.ambient {v} (r : Playthrough F i v) (hi : i ≤ t1.m) :
    EqOn v.H (Track.play t1 i).prog (filmHours i) := by
  intro t ht
  rcases rt.classify hi ht with ⟨k, _⟩ | ⟨j, ij, hj, k, _⟩
  · exact (r.entry k).H.trans (ambient_pre F hi k)
  rw [(r.join ij hj k).H, ambient_hop F hj k, Play.prog, Play.prog,
    (rt.play_suffix hi (span_anti ij hj.le (join_span hj k)).1).cmd]

variable [DayOK] [HallOK] [Dates] [NearlyInternal.ColKernelTheory] [Play.API]
variable [AddressOK] [Ready₁]

omit [GridOK] in
lemma Playthrough.rates {v} (r : Playthrough F i v) (g : F.Runs) (hi : i ≤ t1.m)
    (ht : t ∈ filmHours i) {x} (hx : x ∈ disk) : v.Focus (d₁ i t) t x := by
  rcases rt.classify hi ht with ⟨k, e⟩ | ⟨j, ij, hj, k, e⟩
  · rw [d₁, e]
    exact r.entry.focus ((Track.open_shortBand t1 i).isOpen.mem_nhds k) hx
      ((live_pre g hi).focus k hx)
  · rw [d₁, e]
    exact (r.join ij hj).focus ((Track.open_joinBand t1 j).isOpen.mem_nhds k) hx
      ((live_hop g hj).focus k hx)

lemma broadcast_of_seated (h : ∀ {F : Film}, F.Runs → Seated F) : Broadcast where
  screen {F} g := by
    have p := h g
    obtain ⟨b, r⟩ := p.roll (Nat.zero_le t1.m)
    have : Nonempty View := ⟨b⟩
    choose! v j s using fun (i) (hi : i ≤ t1.m) => p.playthrough r hi
    have zero := Nat.zero_le t1.m
    refine ⟨v, ?_, ?_, (j _ zero).layer g⟩
    · exact {
        works hi := (j _ hi).works
        ambient hi := (j _ hi).ambient hi
        rates hi _ ht _ hx := (j _ hi).rates g hi ht hx
        replay hi := (s _ hi).trans ((s _ zero).symm.mono (span_anti (Nat.zero_le _) hi))
        entry hi x hx := ((j _ hi).entry (start_short hi) |>.pos hx).trans (p.entry hi x hx)
        flat hi := (j _ hi).entry.flat
          ((Track.open_shortBand t1 _).isOpen.mem_nhds (start_short hi)) (p.flat hi)
      }
    · have e := (j _ le_rfl).entry (start_short le_rfl)
      exact {
        layer hs := (e.L _ hs).trans (p.opener.layer hs)
        y hs x hx := (e.Y _ hs x hx).trans (p.opener.y hs x hx)
        n hs x hx := (e.N _ hs x hx).trans (p.opener.n hs x hx)
      }

end

public theorem broadcast [HarmCol] [Play.API]
    [NearlyInternal.ColKernelTheory] :
    WStep (FarApart DayOK HallOK Dates GridOK Routes Ready₁ AddressOK)
      (: Broadcast) := by
  filter_upwards
  intros
  exact broadcast_of_seated seated

end PressureFeedback.LaunchLabels

end

end OAI.MathematicalPhysics.NavierStokes
