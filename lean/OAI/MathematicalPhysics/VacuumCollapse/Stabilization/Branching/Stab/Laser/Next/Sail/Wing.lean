module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail.Chart
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail

/-!
# The WKB data from the outer lanes

West apron. We need to get the WKB data for the whole input
collar (including secant certificates for the velocity channels).

First, on the part covered by the wedge (`window`). We read off
data (`Suited`) from the filled collar and exterior profile metadata.
The estimates for first variations are needed all around that window.
In particular:

* we make these readings both on positions and tangents
  (actual velocity or either real component of a twisted response);
* on the beam zone we also get negligible differences of representatives
  on negligible changes in pass parameter (for path coherence later).

Second (`Admiral.stitched`): blend using a smooth mask through the
whole beam; off it, continue by the filled data with baseline phase
(no fast part). Where the blend is nontrivial the fields coincide to
negligible error, so don't need any outflow lemmas for patching.
No profile data needed off the window.

Third (`Admiral.primed`): use these estimates to supply secant
certificates; also check the low-norm approach to baseline across
the apron. Now we're in position to use the continuation estimates
and `StageAPI` on this input (`brig`).

-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open scoped SmoothBranching.Ultra.Grow

open Ray.Layout
open Port.Control.Base (show0)
open Wizard Deck Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Filter

variable {x : Hy Sp} {m n : ℕ} {r v : Hy Rep}

/-! ## Leading asymptotics -/

/-- Small compared to guide scales. -/
structure ThinRep (n : ℕ) (r : Hy Rep) (x : Hy Sp) : Prop where
  slow : Thin n pulse.σ r.g x
  amp (θ : Hy ℝ) : Thin n (β pulse) r.amp (x, θ)
  phase : Thin n (β pulse) r.φ x

/-- Much smaller still (used also for close pairs). -/
structure FleckRep (n : ℕ) (r : Hy Rep) (x : Hy Sp) : Prop where
  slow : Fleck n r.g x
  amp (θ : Hy ℝ) : Fleck n r.amp (x, θ)
  phase : Fleck n r.φ x

theorem ThinRep.lower (h : ThinRep n r x) (le : m ≤ n) : ThinRep m r x :=
  ⟨h.slow.lower le, fun θ => (h.amp θ).lower le, h.phase.lower le⟩

theorem FleckRep.lower (h : FleckRep n r x) (le : m ≤ n) : FleckRep m r x :=
  ⟨h.slow.lower le, fun θ => (h.amp θ).lower le, h.phase.lower le⟩

section

variable {P X Y E F : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : Hy (X → E)} {x : Hy X} {A : Hy ℝ}

theorem drift_cost (h : AtCost n A (f-g) x) (k : AtCost n 1 g x) (le : A ≲ 1) :
    AtCost n 1 f x := by
  simpa only [Pi.sub_apply, sub_add_cancel] using! (h.relax le).add k

theorem ThinRep.breezy {x : Hy Sp} (h : ThinRep n (r-v) x) (hv : Breezy n v x) : Breezy n r x :=
  ⟨drift_cost h.slow.jet hv.slow (σ_tiny _).bound,
    fun θ => drift_cost (h.amp θ).jet (hv.amp θ) (β_tiny _).bound,
    drift_cost h.phase.jet hv.phase (β_tiny _).bound⟩

theorem ThinRep.keep_room {x : Hy Sp} (h : ThinRep n (r-v) x) (hv : HasRoom (v.g x)) :
    HasRoom (r.g x) :=
  hv.shift (h.slow.jet.cost.trans_strict (σ_tiny _))

/-! ## Tangent lines -/

def ray (p w : P) (t : ℝ) := p + t • w

theorem ray_zero (p w : P) : ray p w 0 = p := by simp only [ray, zero_smul, add_zero]

theorem ray_d (p w : P) : HasDerivAt (ray p w) w 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p

theorem ray_jet [FiniteDimensional ℝ P] {u : P → E} {du : P → P → E} {T : Set P}
    (h : Jets .ofNorm T u du) {p w : P} (hp : p ∈ T) :
    HasDerivAt (u ∘ ray p w) (du p w) 0 := by
  have hh : HasFDerivAt u (fderiv ℝ u p) (ray p w 0) :=
    by rw [ray_zero]; exact (h.differentiableAt p hp).hasFDerivAt
  rw [← h.fderiv_eq p hp]
  exact hh.comp_hasDerivAt 0 (ray_d p w)

theorem ray_ct (p w : P) : Tendsto (ray p w) (𝓝 0) (𝓝 p) := by
  simpa only [ray_zero] using (ray_d p w).continuousAt.tendsto

variable {p w : Hy P}

theorem Wisp.ray {b : Budget} {f : Hy (P × X → E)}
    (h : Wisp b n A f (p, x)) (hw : ‖w‖ ≲ 1) :
    Wisp b n A (fun z => f (ray p w z.1, z.2)) (0, x) := by
  have hs : Swing .base n (Sail.ray p w) 0 := by
    simp only [Swing, Sail.ray, zero_smul, add_zero, add_sub_cancel_left]
    have hh : AtCost n 1 id (0 : Hy ℝ) :=
      .of_clm (L := .id ℝ ℝ) (.const _) (.const _)
    simpa only [one_mul] using!
      hh.smul (.const (Budget.bound_base.mpr hw)) (.const _)
  have hh : Swing .base n (fun z => (Sail.ray p w z.1, z.2)) ((0 : ℝ), x) :=
    swing_pair (head (z := ((0:ℝ), x))
      (f := fun t => Sail.ray p w t - Sail.ray p w 0) hs) swing_snd
  exact Wisp.follow (by simpa only [ray_zero]) hh

def rate (f : ℝ → X → E) (y : X) := deriv (fun t => f t y) 0

theorem rate_turn {x : X} {f : ℝ → X → E}
    (h : ContDiffAt ℝ 3 (Function.uncurry f) (0, x)) : Turn f (rate f) x where
  cd := h
  runs := by
    filter_upwards [joint_near (n := 3) h] with _ h
    exact (scalar_run (h.differentiableAt (by decide))).differentiableAt.hasDerivAt

omit [NormedSpace ℝ X] in
theorem Runs.sub {x : X} {f g : ℝ → X → E} {u v : X → E}
    (h : Runs f u x) (k : Runs g v x) :
    Runs (fun t => f t - g t) (u-v) x :=
  (Eventually.and h k).mono fun _ ⟨h, k⟩ => h.sub k

theorem Turn.still {x : X} {f : X → E} (hf : ContDiffAt ℝ 3 f x) :
    Turn (fun _ => f) 0 x :=
  ⟨hf.comp _ (f := Prod.snd) contDiffAt_snd, .of_forall fun _ => hasDerivAt_const ..⟩

theorem tether {f g : Hy (P → X → E)} {v : Hy (X → E)} (hn : 3 ≤ n+1)
    (h : Thin (n+1) A (fun z => f z.1 z.2 - g z.1 z.2) (p, x)) (hw : ‖w‖ ≲ 1)
    (hg : Ev (Turn (g ∘ ray p w) v x)) :
    Ev (Turn (f ∘ ray p w) (rate (f ∘ ray p w)) x) ∧
    Thin n A (rate (f ∘ ray p w) - v) x := by
  have hd := h.ray hw
  have hf : Ev (Turn (f ∘ ray p w) (rate (f ∘ ray p w)) x) := by
    filter_upwards [(hd.lower hn).1, hg] with _ h k
    apply rate_turn
    simpa only [Function.uncurry, Function.comp_def, Pi.add_def,
      sub_add_cancel] using! h.add k.cd
  exact ⟨hf, Wisp.velocity (f := fun t => f (ray p w t) - g (ray p w t)) hd
    ((hf.and hg).mono fun ⟨h, k⟩ => h.runs.sub k.runs)⟩

theorem Wisp.ray_velocity {f : Hy (P → X → E)} {v : Hy (X → E)}
    (h : Fleck (n+1) (fun z => f z.1 z.2) (p, x)) (hw : ‖w‖ ≲ 1)
    (hr : Ev (Runs (f ∘ Sail.ray p w) v x)) : Fleck n v x :=
  Wisp.velocity (f := f ∘ Sail.ray p w) (h.ray hw) hr

end

section

variable [Keys] [Album.Base] [Fill.Data] [Wizard] [Port.Control.Base]

variable {e : Cal.Env} {p q : Hy (Cue e)} {s : Sting e}

/-- At zero and first order we're following these fields. -/
def guide (p : Hy (Cue e)) : Hy Rep := (Wrap.guideU e p, 0, (west e).beam.φ)
def signpost (p : Hy (Cue e)) (s : Sting e) : Hy Rep :=
  (((Album.guide e).grad p s).band.u.uncurry, 0, 0)

/-- Costs plus evaluation. -/
structure Clad (n : ℕ) (p : Hy (Cue e)) (s : Sting e) (r v : Hy Rep) (x : Hy Sp) : Prop where
  lead : ThinRep n (r-guide p) x
  arrow : ThinRep n (v-signpost p s) x
  eval : Fleck n ((cargo e).fn p - r.eval pulse.K) x
  velocity : Fleck n ((cargo e).grad p s - dEval pulse.K r v) x

/-- Local profile certificate for the input field and a velocity:
leading profile asymptotics, evaluation and wave/eikonal defects
(also at first order). -/
structure Suited (n : ℕ) (p : Hy (Cue e)) (s : Sting e) (r v : Hy Rep) (x : Hy Sp) : Prop
    extends Clad n p s r v x where
  del (θ : Hy ℝ) : Fleck n (del pulse.K⁻¹ (air e) r) (x, θ)
  dDel (θ : Hy ℝ) : Fleck n (dDel pulse.K⁻¹ (air e) 0 r v) (x, θ)
  core (h : Ev ((west e).beam.ρ x < 6)) : Fleck n (eik r) x ∧ Fleck n (dEik r v) x

omit [Port.Control.Base] in
theorem Clad.lower (h : Clad n p s r v x) (le : m ≤ n) : Clad m p s r v x :=
  ⟨h.lead.lower le, h.arrow.lower le, h.eval.lower le, h.velocity.lower le⟩

theorem Suited.lower (h : Suited n p s r v x) (le : m ≤ n) : Suited m p s r v x :=
  ⟨h.toClad.lower le, fun θ => (h.del θ).lower le, fun θ => (h.dDel θ).lower le,
    fun he => ⟨(h.core he).1.lower le, (h.core he).2.lower le⟩⟩

variable [Ray.Layout] [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Cusp.Engine]

def winglet (p : Hy (Cue e)) : Sting e → Hy Rep
  | .tangent w =>
    (rate (fun t => (Wrap.rep e (ray p w t)).g),
      rate (fun t => (Wrap.rep e (ray p w t)).amp),
      rate (fun t => (Wrap.rep e (ray p w t)).φ))
  | .nil z i b => Wrap.drep e p z i b

namespace Admiral
open SmoothBranching.Ultra.Extensions

variable (h : Admiral e)
include h

/-! ## Guide estimates -/

theorem base_bound : JB univ (fathom e) 1 (show0 e).u.uncurry := by
  obtain ⟨c, hc⟩ := h.on.sound
  exact JB.of_iso ⟨c, .of_forall (Iso_of_le hc h.through_sound), .const _⟩

theorem base_room (hx : Ev (x ∈ (west e).apron)) :
    HasRoom ((show0 e).u.uncurry x) := by
  have hf : Folds (sp ⁻¹' ki) (west e).jump :=
    round_fold { west e with R := 0.133 } h.period
  have hp : Function.Periodic (show0 e).u.uncurry (west e).jump :=
    echo_at (d := west e) (h.shrink.period.symm ▸ h.on.period)
  have hc := h.base_bound.cd.exists
  have hc : ContinuousOn (show0 e).u.uncurry (sp ⁻¹' ki) :=
    fun y _ => (hc.choose_spec y trivial).continuousAt.continuousWithinAt
  obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := (hf.image hp hc).exists_near
    (x := (show0 e).u.uncurry x)
    (hx.mono fun hx => ⟨_, (h.cap_small (h.apron_cap hx)).le, rfl⟩)
  exact ⟨_, hn, h.on.studio.good _ _ hy⟩

theorem guide_eq (p : Hy (Cue e)) [UIdx] :
    (guide p).g = (show0 e).u.uncurry + pulse.σ • (Album.Base.beam e p).band.u.uncurry := by
  rw [← h.base]; rfl

private theorem σ_charge {b : Hy (Band e.θ)} (hb : Fill.Tone (show0 e).toTake b) :
    JB univ (fathom e) pulse.σ (pulse.σ • b.u.uncurry) := by
  have hc : JB univ (fathom e) 1 b.u.uncurry :=
    JB.of_iso (hb.field.map (.of_forall fun _ hc => Iso_of_le hc h.through_tone))
  simpa only [mul_one, one_mul] using hc.const_smul (.refl pulse.σ)

theorem guide_charge (hp : ‖p‖ ≲ 1) :
    JB univ (fathom e) pulse.σ ((guide p).g - (show0 e).u.uncurry) := by
  simp only [guide_eq h, add_sub_cancel_left]
  exact h.σ_charge (h.tone p hp)

theorem signpost_charge (p : Hy (Cue e)) (hs : s.Good) :
    JB univ (fathom e) pulse.σ (signpost p s).g := by
  cases s with
  | tangent w => exact h.σ_charge (h.tone w hs)
  | nil z i b =>
    cases b
    · exact h.σ_charge (h.toneNil z hs i 1 (.const _))
    · exact h.σ_charge (h.toneNil z hs i (-Complex.I) (.const _))

theorem guide_cost (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron)) :
    Breezy (fathom e) (guide p) x where
  slow := drift_cost (h.guide_charge (cue_bound hp) x (.of_forall trivial))
    (h.base_bound x (.of_forall trivial)) (σ_tiny _).bound
  amp _ := .zero
  phase := h.phase x (hx.mono fun h' => h.apron_shelf h')

theorem guide_room (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron)) :
    HasRoom ((guide p).g x) :=
  (h.base_room hx).shift
    (((h.guide_charge (cue_bound hp)).val (.of_forall trivial)).trans_strict (σ_tiny _))

theorem signpost_cost (p : Hy (Cue e)) (hs : s.Good) (x : Hy Sp) :
    Breezy (fathom e) (signpost p s) x :=
  ⟨(h.signpost_charge p hs x (.of_forall trivial)).relax (σ_tiny _).bound,
    fun _ => .zero, .zero⟩

theorem tipping (le : n ≤ fathom e) (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron))
    (hs : s.Good) (hc : Clad n p s r v x) :
    Tipping n r v x :=
  ⟨ThinRep.breezy hc.lead ((h.guide_cost hp hx).lower le),
    ThinRep.breezy hc.arrow ((h.signpost_cost p hs x).lower le),
    hc.lead.keep_room (h.guide_room hp hx)⟩

variable {w : Hy (Cue e)}

omit [Fill.Data] [Port.Control.Base] [Ray.Layout] [Plan] [Aperture.Data]
  [Mount] [Suit] [Wrap.Data] [Fill.Rim] [Cusp.Engine] h in
private theorem ray_guide (p w : Hy (Cue e)) [UIdx] (t : ℝ) :
    Wrap.guideU e (ray p w t) = (guide p).g + t • (signpost p (.tangent w)).g := by
  have he : (Album.guide e).fn (ray p w t) =
      (Album.guide e).fn p + t • (Album.guide e).vel p w := by
    simp only [Album.guide, ray, map_add, map_smul, smul_add, smul_comm pulse.σ t, add_assoc]
  exact congrArg (fun a : Album e.θ => a.band.u.uncurry) he

theorem guide_turn (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron)) (hw : ‖w‖ ≲ 1) :
    Ev (Turn (Wrap.guideU e ∘ ray p w) (signpost p (.tangent w)).g x) := by
  have le : 3 ≤ fathom e := by unfold fathom; omega
  filter_upwards [((h.guide_cost hp hx).lower le).slow.cd,
    ((h.signpost_cost p (s := .tangent w) hw x).lower le).slow.cd] with _ hg hs
  simp only [Function.comp_def, ray_guide]
  exact Turn.linear hg hs

private theorem close_guide (hd : ‖q-p‖ ≺[pulse.poly] 1) (x : Hy Sp) :
    Fleck (fathom e) (Wrap.guideU e q - Wrap.guideU e p) x := by
  let w : Hy (Cue e) := unit (q-p)
  have he [UIdx] : Wrap.guideU e q - Wrap.guideU e p =
      ‖q-p‖ • (signpost p (.tangent w)).g := by
    have hr := ray_guide p w ‖q-p‖
    rw [ray, unit_id, add_sub_cancel] at hr
    exact sub_eq_iff_eq_add'.mpr hr
  simp only [he]
  have hs := h.signpost_cost p (s := .tangent w) (unit_ok _) x
  exact Wisp.pay (hs.slow.const_smul (Budget.bound_base.mpr (.refl _)))
    (by simpa only [mul_one])

end Admiral

/-! ## At a point in the window -/

structure Window (p : Hy (Cue e)) (x : Hy Sp) : Prop extends Admiral e where
  disk : CueIn 6 p
  site : Ev (x ∈ window e p)

namespace Window

variable (hw : Window p x)
include hw

theorem apron : Ev (x ∈ (west e).apron) := hw.site.mono fun h => h.1

theorem away : Wrap.Away e (board e) (west e).beam.φ p x :=
  hw.toAdmiral.away hw.disk hw.site

theorem amp_thin (n : ℕ) (θ : Hy ℝ) :
    Thin n (β pulse)
      (fun z => (Wrap.rep e z.1).amp z.2 - (0 : Carrier) z.2) (p, x, θ) := by
  simp only [Pi.zero_apply, sub_zero]
  exact Wisp.small (hw.away.amp _ _)

theorem over (hc : Ev ((west e).beam.ρ x < 6)) : Ev (Wrap.Z e p x ∈ (board e).rays 9) :=
  (hw.masked hw.disk hw.apron (hc.mono fun h => h.trans (by norm_num))).mono fun h => h.2

theorem cost_rep (n : ℕ) : ThinRep n (Wrap.rep e p - guide p) x where
  slow := (Wisp.small (hw.away.slow n)).freeze
  phase := (Wisp.small (hw.away.phase n)).freeze
  amp θ := (hw.amp_thin n θ).freeze

theorem eik_tiny (hc : Ev ((west e).beam.ρ x < 6)) (n : ℕ) :
    Fleck n (fun z => eik (Wrap.rep e z.1) z.2) (p, x) :=
  hw.away.eik (hw.over hc) n

theorem setting [UIdx] {y} (hy : y ∈ (west e).apron) (q : Cue e) :
    Wrap.param e (board e) q y = air e y :=
  (hw.shelf_quiet (hw.apron_shelf hy)).env orthodox _

theorem del_tiny (n : ℕ) (θ : Hy ℝ) :
    Fleck n (fun z => del pulse.K⁻¹ (air e) (Wrap.rep e z.1) z.2) (p, x, θ) := by
  have hd : Fleck n
      (fun z => del pulse.K⁻¹ (Wrap.param e (board e) z.1) (Wrap.rep e z.1) z.2) (p, x, θ) :=
    hw.away.del θ n
  refine hd.germ ?_
  filter_upwards [hw.apron] with _ ha
  filter_upwards [continuousAt_snd.fst.eventually (hw.open_apron.mem_nhds ha)]
    with z hz
  rw [del, delArgs, hw.setting hz]
  rfl

variable [Wedge.MoldAPI]

theorem sits : Ev (∀ᶠ y in 𝓝 (p, x), ‖y.1‖ < 6 ∧ y.2 ∈ window e y.1) :=
  hw.window_open hw.disk hw.site

theorem around : Ev (∀ᶠ y in 𝓝 x, y ∈ window e p) := by
  filter_upwards [hw.sits] with _ hs
  exact ((continuousAt_const.prodMk continuousAt_id).eventually hs).mono fun y h => h.2

theorem eval_tiny (n : ℕ) :
    Fleck n (fun z => (cargo e).fn z.1 z.2 - (Wrap.rep e z.1).eval pulse.K z.2) (p, x) := by
  refine Wisp.germ (hw.away.eval n) ?_
  have hf : Ev (∀ q, ‖q‖ < 6 → EqOn ((cargo e).fn q) (Wrap.u e q) (window e q)) :=
    ev_forall.mpr fun q => ev_imp.mpr fun hq =>
      (hw.grown.extension q hq).same.mono fun h _ hy => h.u hy.2
  filter_upwards [hf, hw.sits] with _ hf hs
  filter_upwards [hs] with y hy
  rw [hf _ hy.1 hy.2]

/-! ### Twisted columns -/

theorem nil_suited {z : Hy ℂ} (hz : Ev (‖z‖ = 1)) (i : OKey e) (b : Bool) (n : ℕ) :
    Suited n p (.nil z i b) (Wrap.rep e p) (Wrap.drep e p z i b) x := by
  have a := hw.nil_away hw.disk hw.site hz i b
  exact {
    lead := hw.cost_rep n
    arrow := {
      slow := Wisp.small (a.slow n)
      amp := fun θ => by
        change Thin _ _ (_ - (0 : Carrier)) _
        simp only [sub_zero]
        exact Wisp.small (a.amp θ n)
      phase := by
        change Thin _ _ (_ - (0 : Scalar)) _
        simp only [sub_zero]
        exact Wisp.small (a.phase n)
    }
    eval := (hw.eval_tiny n).freeze
    velocity := by
      refine Wisp.germ (a.eval n) ?_
      simp only [cargo, Arc.grad_map]
      filter_upwards [hw.around,
        (hw.grown.extension p hw.disk).same_grad (.nil z i b) hz] with _ ha he
      exact EventuallyEq.sub (ha.mono fun _ hy => (he.u hy.2).symm) (EventuallyEq.refl ..)
    core := fun hc => ⟨(hw.eik_tiny hc n).freeze, a.eik (hw.over hc) n⟩
    del := fun θ => (hw.del_tiny n θ).freeze
    dDel := fun θ => by
      refine Wisp.germ (a.del θ n) ?_
      filter_upwards [hw.apron] with _ ha
      filter_upwards [continuousAt_fst.eventually (hw.open_apron.mem_nhds ha)] with y hy
      have hz : Wrap.dparam e (board e) p z i b y.1 = 0 :=
        (hw.shelf_quiet (hw.apron_shelf hy)).denv orthodox _ _ 0
      simp only [Wrap.ddefect, dDel, delArgs, hw.setting hy, hz, Pi.zero_apply]
  }

/-! ### Reading a tangent -/

variable {w : Hy (Cue e)}

omit [Wedge.MoldAPI] in
theorem bends (hw' : ‖w‖ ≲ 1) (k : ℕ) :
    Bending (Wrap.rep e ∘ ray p w) (Wrap.rep e p) (winglet p (.tangent w)) x ∧
    ThinRep k (winglet p (.tangent w) - signpost p (.tangent w)) x := by
  have hk : 3 ≤ k+2+1 := by omega
  have g := tether (f := fun p => (Wrap.rep e p).g) hk
    (Wisp.small (hw.away.slow _)) hw' (hw.guide_turn hw.disk hw.apron hw')
  have a (θ : Hy ℝ) := tether (f := fun p => (Wrap.rep e p).amp) (g := fun _ => 0) hk
    (hw.amp_thin _ θ) hw' (.of_forall (Turn.still contDiffAt_const))
  have guide := hw.guide_cost hw.disk hw.apron
  have le : 3 ≤ fathom e := by unfold fathom; omega
  have b := tether (f := fun p => (Wrap.rep e p).φ) (g := fun _ => (west e).beam.φ) hk
    (Wisp.small (hw.away.phase _)) hw' ((guide.lower le).phase.cd.mono Turn.still)
  constructor
  · exact {
      center := .of_forall (by intros; rw [Function.comp_apply, ray_zero])
      bend := fun θ => by
        filter_upwards [g.1, (a θ).1, b.1] with _ g a b
        exact ⟨g, a, b⟩
      cost := ThinRep.breezy (hw.cost_rep _) (guide.lower (Nat.zero_le _))
      room := (hw.cost_rep 0).keep_room (hw.guide_room hw.disk hw.apron)
    }
  · exact ThinRep.lower ⟨g.2, fun θ => (a θ).2, b.2⟩ (Nat.le_add_right k 2)

omit [Wedge.MoldAPI] in
theorem cargo_tangent :
    Ev (Runs ((cargo e).fn ∘ ray p w) ((cargo e).grad p (.tangent w)) x) := by
  filter_upwards [in_disc.mpr hw.disk, hw.grown.round.u_jets] with _ hp hj
  exact .of_forall fun y => ray_jet (jets_eval hj y) hp

theorem suited (hs : s.Good) (n : ℕ) :
    Suited n p s (Wrap.rep e p) (winglet p s) x := by
  cases s with
  | nil z i b => exact hw.nil_suited hs i b n
  | tangent w =>
    change ‖w‖ ≲ 1 at hs
    obtain ⟨bend, cost⟩ := hw.bends hs n
    exact {
      lead := hw.cost_rep _
      arrow := cost
      eval := (hw.eval_tiny _).freeze
      del := fun θ => (hw.del_tiny _ θ).freeze
      velocity := Wisp.ray_velocity
        (f := fun p => (cargo e).fn p - (Wrap.rep e p).eval pulse.K)
        (hw.eval_tiny _) hs
        ((hw.cargo_tangent.and bend.eval_step).mono fun ⟨h, k⟩ => h.sub k)
      dDel := fun θ => Wisp.ray_velocity
        (f := fun p => del pulse.K⁻¹ (air e) (Wrap.rep e p))
        (hw.del_tiny _ θ) hs (bend.del_step _ _)
      core := fun hc => ⟨(hw.eik_tiny hc _).freeze,
        Wisp.ray_velocity (f := fun p => eik (Wrap.rep e p))
          (hw.eik_tiny hc _) hs bend.eik_step⟩
    }

end Window

namespace Admiral

variable (h : Admiral e)
include h

theorem winglet_shape [Wedge.MoldAPI] (hp : CueIn 6 p) (hs : s.Good) :
    Ev (Next.Shape (west e).beam (window e p) (winglet p s).amp) := by
  cases s with
  | nil z i b => exact h.nil_shape hp hs i b
  | tangent w =>
    have ha : Ev (∀ q, ‖q‖ < 6 → Next.Shape (west e).beam (window e q) (Wrap.rep e q).amp) :=
      ev_forall.mpr fun q => ev_imp.mpr h.shape
    have hb : Ev (∀ x ∈ window e p, ∀ᶠ t in 𝓝 0,
        ‖ray p w t‖ < 6 ∧ x ∈ window e (ray p w t)) :=
      ev_forall.mpr fun x => ev_imp.mpr fun hx =>
        (h.window_open hp hx).mono fun h => ((ray_ct _ _).prodMk_nhds tendsto_const_nhds).eventually h
    filter_upwards [ha, hb] with _ ha hb
    change Next.Shape _ _ (rate (fun t => (Wrap.rep e (ray p w t)).amp))
    constructor
    · intro x hx θ
      exact EventuallyEq.deriv_eq ((hb x hx).mono fun _ h => (ha _ h.1).periodic x h.2 θ)
    · intro x hx hθ θ
      unfold rate
      rw [← deriv_const (0:ℝ) (0 : Ten ℝ)]
      exact EventuallyEq.deriv_eq ((hb x hx).mono fun _ h => (ha _ h.1).support x h.2 hθ θ)

theorem pane_close (hp : CueIn 6 p) (hq : CueIn 6 q) (hd : ‖q-p‖ ≺[pulse.poly] 1)
    (hx : Ev (x ∈ (west e).apron)) (hr : Ev ((west e).beam.ρ x < 8)) :
    FleckRep (fathom e) (Wrap.rep e q - Wrap.rep e p) x := by
  have away (t : Hy (Cue e)) (ht : Ev (t ∈ segment ℝ q p)) :
      Wrap.Away e (board e) (west e).beam.φ t x := by
    have ht' : CueIn 6 t := by
      apply in_disc.mp
      filter_upwards [in_disc.mpr hq, in_disc.mpr hp, ht] with _ hq hp ht
      exact (convex_ball _ _).segment_subset hq hp ht
    exact h.away ht' (h.under_mask ht' hx hr)
  have le := (σ_tiny pulse).bound
  have le' := (β_tiny pulse).bound
  have hz : ‖q-p‖ ≲[Budget.base] ‖q-p‖ := Budget.bound_base.mpr (.refl _)
  constructor
  · refine Wisp.offset ?_ (h.close_guide hd x)
    have d := span_cost (n := fathom e)
      (fun t ht => (Wisp.small ((away t ht).slow _)).jet.relax le) hz
    refine (Wisp.pay d hd).germ (.of_forall ?_)
    intro
    exact Eventually.of_forall fun y => sub_sub_sub_comm ..
  · intro θ
    exact Wisp.pay (span_cost
      (fun t ht => (Wisp.small ((away t ht).amp θ _)).jet.relax le') hz) hd
  · have d := span_cost (n := fathom e)
      (fun t ht => (Wisp.small ((away t ht).phase _)).jet.relax le') hz
    simpa only [sub_sub_sub_cancel_right] using! Wisp.pay d hd

end Admiral

end

/-! ## Assembly

`mend`: representative blend.
`ClearCost`: local data that we can patch in the amplitude-free region.
`canvas`: mask for the blend from the wing to the filled field.
-/

def mend (m : Scalar) (r : Rep) (u : TenField) (φ : Scalar) : Rep :=
  (u - m • (u-r.g), (m ∘ Prod.fst : Pad → ℝ) • r.amp, m • (r.φ-φ) + φ)

theorem same_mend {m : Scalar} {x} (hm : m =ᶠ[𝓝 x] 1)
    (r : Rep) (u φ) : Same x r (mend m r u φ) := by
  refine ⟨hm.mono fun y h => ?_, hm.mono fun y h θ => ?_, hm.mono fun y h => ?_⟩
  · change _ = u y - m y • (u y - _)
    rw [h, Pi.one_apply, one_smul, sub_sub_cancel]
  · change _ = m y • r.amp (y, θ)
    rw [h, Pi.one_apply, one_smul]
  · change _ = m y • (_ - φ y) + _
    rw [h, Pi.one_apply, one_smul, sub_add_cancel]

theorem ThinRep.germ {q : Hy Rep} (h : ThinRep n (r-q) x) (he : Ev (Same x r v)) :
    ThinRep n (v-q) x where
  slow := h.slow.germ (he.mono fun h => h.1.sub (EventuallyEq.refl ..))
  amp θ := (h.amp θ).germ (he.mono fun h => (h.amp θ).sub (EventuallyEq.refl ..))
  phase := h.phase.germ (he.mono fun h => h.2.2.sub (EventuallyEq.refl ..))

/-- The data used away from the beams: field error negligible
and field matches guide to first order. -/
structure ClearCost (n : ℕ) (r : Hy Rep) (u g : Hy TenField) (φ : Hy Scalar)
    (x : Hy Sp) : Prop where
  lead : Thin n pulse.σ (u-g) x
  diff : Fleck n (u-r.g) x
  phase : Thin n (β pulse) (r.φ-φ) x

namespace ClearCost

variable {u g : Hy TenField} {φ : Hy Scalar}

private theorem join {w : Hy TenField}
    (hd : Fleck n (u-w) x) (h : Thin n pulse.σ (w-g) x) :
    Thin n pulse.σ (u-g) x := by
  simpa only [sub_add_sub_cancel] using (hd.mono pulse.σ_poly.2).thin.add h

theorem from_rep (hd : Fleck n (u-r.g) x)
    (h : ThinRep n (r-(g, 0, φ)) x) : ClearCost n r u g φ x :=
  ⟨join hd h.slow, hd, h.phase⟩

theorem thin (h : ClearCost n r u g φ x) (hd : Ev (Dry x r)) :
    ThinRep n (r-(g, 0, φ)) x where
  slow := join h.diff.reverse h.lead
  phase := h.phase
  amp θ := by
    refine (Wisp.zero ((β_pos pulse).mono fun h => h.ne')).germ ?_
    filter_upwards [hd] with _ h
    change 0 =ᶠ[_] r.amp - 0
    rw [sub_zero]; exact (h.amp θ).symm

theorem mend_cost {m : Hy Scalar} (h : ClearCost n r u g φ x) (hm : AtCost n 1 m x) :
    ClearCost n (mend m r u φ) u g φ x where
  lead := h.lead
  diff := by
    change Fleck n (u-(u-_)) x
    simp only [sub_sub_cancel]
    exact h.diff.mask hm
  phase := by
    change Thin n _ (_ + φ - φ) x
    simp only [add_sub_cancel_right]
    exact h.phase.mask hm

theorem fresh {m : Hy Scalar} (h : Thin n pulse.σ (u-g) x) (hm : Ev (m =ᶠ[𝓝 x] 0)) :
    ClearCost n (mend m r u φ) u g φ x where
  lead := h
  diff := by
    refine (Wisp.zero (.of_forall one_ne_zero)).germ (hm.mono fun h => h.mono fun y h => ?_)
    change 0 = u y - (u y - m y • _)
    rw [h, Pi.zero_apply, sub_sub_cancel, zero_smul]
  phase := by
    refine (Wisp.zero ((β_pos pulse).mono fun h => h.ne')).germ
      (hm.mono fun h => h.mono fun y h => ?_)
    change 0 = m y • (_ : ℝ) + φ y - φ y
    rw [h, Pi.zero_apply, add_sub_cancel_right, zero_smul]

end ClearCost

section

variable {P X Y E F : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Hy (X → E)} {x : Hy X} {z : Hy (X → ℝ)}

private theorem shutter (h : Ev (z =ᶠ[𝓝 x] 0)) : Fleck n (z • f) x :=
  (Wisp.zero (.of_forall one_ne_zero)).germ (h.mono fun h => h.mono fun y h => by
    change 0 = z y • f y
    rw [h, Pi.zero_apply, zero_smul])

end

theorem FleckRep.mends {m φ : Hy Scalar} {u t : Hy TenField}
    (hm : AtCost n 1 m x) (h : Fleck n (u-t) x)
    (hd : FleckRep n (r-v) x ∨ Ev (m =ᶠ[𝓝 x] 0)) :
    FleckRep n (mend m r u φ - mend m v t φ) x where
  slow := by
    change Fleck n ((u-m • _) - (t-m • _)) x
    have d : Fleck n (m • ((u-t)-(r.g-v.g))) x := by
      rcases hd with hd|hz
      · exact (h.sub hd.slow).mask hm
      · exact shutter hz
    exact (h.sub d).germ (.of_forall (by
      intros
      rw [sub_sub_sub_comm u t r.g, smul_sub, sub_sub_sub_comm u t]
    ))
  phase := by
    change Fleck n ((m • (_ - φ) + φ) - (m • (_ - φ) + φ)) x
    simp only [add_sub_add_right_eq_sub, ←smul_sub, sub_sub_sub_cancel_right]
    rcases hd with hd|hz
    · exact hd.phase.mask hm
    · exact shutter hz
  amp θ := by
    let z : Hy (Pad → ℝ) := m ∘ Prod.fst
    change Fleck n (z • _ - z • _) _
    simp only [←smul_sub]
    rcases hd with hd|hz
    · exact (hd.amp θ).mask (head hm)
    · exact shutter (hz.mono fun h => h.comp_tendsto continuousAt_fst)

section

variable {A U : Set Sp} {m : Scalar} {r : Rep}

theorem shape_dry {b : Beam} {x : Sp} (h : Next.Shape b A r.amp)
    (hx : A ∈ 𝓝 x) (he : ∀ᶠ y in 𝓝 x, 1 < b.ρ y) : Dry x r :=
  (he.and hx).mono fun _ hy => h.support _ hy.2 hy.1

theorem shape_mend {b : Beam} (h : Next.Shape b U r.amp) (hu : ∀ x ∈ A, m x ≠ 0 → x ∈ U)
    (u φ) : Next.Shape b A (mend m r u φ).amp where
  periodic x hx θ := by
    by_cases hn : m x = 0
    · change m x • r.amp _ = m x • r.amp _
      rw [hn, zero_smul, zero_smul]
    · exact congrArg (m x • ·) (h.periodic _ (hu x hx hn) θ)
  support x hx he θ := by
    change m x • r.amp (x, θ) = _
    by_cases hn : m x = 0
    · rw [hn, zero_smul]
    · rw [h.support _ (hu x hx hn) he, smul_zero]

theorem periodic_mend {P φ u}
    (h : r.Periodic U P) (hu : ∀ x ∈ A, m x ≠ 0 → x ∈ U)
    (hm : Shifts A (tx P 0) m) (hf : Shifts A (tx P 0) u)
    (hp : Shifts A (tx P 0) φ) : (mend m r u φ).Periodic A P where
  g := by
    refine hf.sub ?_
    intro x hx
    change m (x+_) • (u _ - _) = m x • (u x - _)
    rw [hf x hx, hm x hx]
    by_cases hn : m x = 0
    · rw [hn, zero_smul, zero_smul]
    · rw [h.g _ (hu x hx hn)]
  amp z hz := by
    change m (z.1 + tx P 0) • r.amp _ = m z.1 • r.amp _
    rw [hm _ hz]
    by_cases hn : m z.1 = 0
    · rw [hn, zero_smul, zero_smul]
    · rw [h.amp z (hu _ hz hn)]
  φ := by
    refine Shifts.add ?_ hp
    intro x hx
    change m (x+_) • (_ - φ _) = m x • (_ - φ x)
    rw [hp x hx, hm x hx]
    by_cases hn : m x = 0
    · rw [hn, zero_smul, zero_smul]
    · rw [h.φ _ (hu x hx hn)]

theorem base_mend {x : Sp} {u : TenField} {φ : Scalar}
    (h : m x ≠ 0 → r.g x = u x ∧ r.φ x = φ x ∧ ∀ θ, r.amp (x, θ) = 0) :
    (mend m r u φ).g x = u x ∧ (mend m r u φ).φ x = φ x ∧
      ∀ θ, (mend m r u φ).amp (x, θ) = 0 := by
  change u x - m x • _ = _ ∧ m x • (_ : ℝ) + φ x = _ ∧ ∀ θ, m x • r.amp (x, θ) = _
  by_cases hn : m x = 0
  · simp only [hn, zero_smul, sub_zero, zero_add]
    exact ⟨trivial, trivial, fun _ => trivial⟩
  · obtain ⟨a, b, c⟩ := h hn
    simp only [Pi.sub_apply, a, b, c, sub_self, smul_zero, sub_zero, zero_add]
    exact ⟨trivial, trivial, fun _ => trivial⟩

end

section

variable [Keys] [Album.Base] [Fill.Data] [Wizard] [Port.Control.Base]
variable {e : Cal.Env} {p q : Hy (Cue e)} {s : Sting e} {r' v' : Hy Rep}

theorem Suited.germ (h : Suited n p s r v x)
    (hr : Ev (Same x r r')) (hv : Ev (Same x v v')) :
    Suited n p s r' v' x where
  lead := h.lead.germ hr
  arrow := h.arrow.germ hv
  eval := h.eval.germ (hr.mono fun h => (EventuallyEq.refl ..).sub (h.eval_eq _))
  velocity := h.velocity.germ ((hr.and hv).mono fun ⟨h, k⟩ =>
    (EventuallyEq.refl ..).sub (h.dEval_eq k _))
  del θ := (h.del θ).germ (hr.mono fun h => h.del_eq ..)
  dDel θ := (h.dDel θ).germ ((hr.and hv).mono fun ⟨h, k⟩ => h.dDel_eq k ..)
  core hc := ⟨(h.core hc).1.germ (hr.mono Same.eik_eq),
    (h.core hc).2.germ ((hr.and hv).mono fun ⟨h, k⟩ => h.dEik_eq k)⟩

omit [Port.Control.Base] in
theorem Clad.dry (h : Clad n p s r v x)
    (hr : Ev (Dry x r)) (hv : Ev (Dry x v)) :
    ClearCost n r ((cargo e).fn p) (guide p).g (west e).beam.φ x ∧
    ClearCost n v ((cargo e).grad p s) (signpost p s).g 0 x :=
  ⟨.from_rep (h.eval.germ (hr.mono fun h => (EventuallyEq.refl ..).sub (h.eval_eq _))) h.lead,
   .from_rep (h.velocity.germ ((hr.and hv).mono fun ⟨h, k⟩ =>
     (EventuallyEq.refl ..).sub (h.dEval_eq k _))) h.arrow⟩

variable [Ray.Layout] [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Cusp.Engine]

def canvas (e : Cal.Env) : Scalar :=
  fun x => Real.smoothTransition (7 - (west e).beam.ρ x)

/-- One representative for the whole apron. -/
def foresail (e : Cal.Env) : Hy (Cue e → Rep) :=
  fun p => mend (canvas e) (Wrap.rep e p) ((cargo e).fn p) (west e).beam.φ

def wakelet (p : Hy (Cue e)) (s : Sting e) : Hy Rep :=
  mend (canvas e) (winglet p s) ((cargo e).grad p s) 0

namespace Admiral

variable (h : Admiral e)
include h

theorem apron_mask : JB (west e).apron (fathom e) 1 (west e).beam.ρ :=
  h.mask.restrict h.apron_shelf

theorem canvas_bound : JB (west e).apron (fathom e) 1 (canvas e) := fun x hx =>
  (h.apron_mask x hx).standard_comp_base
    ((Real.smoothTransition.contDiff (n := fathom e)).comp (contDiff_const.sub contDiff_id))

theorem mask_near (hx : Ev (x ∈ (west e).apron)) {U : Set ℝ} (ho : IsOpen U)
    (hu : Ev ((west e).beam.ρ x ∈ U)) :
    Ev (∀ᶠ y in 𝓝 x, (west e).beam.ρ y ∈ U) := by
  filter_upwards [(h.apron_mask x hx).cd, hu] with _ hc hx
  exact hc.continuousAt.eventually (ho.mem_nhds hx)

theorem canvas_off (hx : Ev (x ∈ (west e).apron)) (hr : ¬ Ev ((west e).beam.ρ x < 8)) :
    Ev (canvas e =ᶠ[𝓝 x] 0) := by
  have hl : Ev ((west e).beam.ρ x ∈ Ioi 7) :=
    (ev_not.mpr hr).mono fun hh => (show (7:ℝ) < 8 by norm_num).trans_le (not_lt.mp hh)
  filter_upwards [h.mask_near hx isOpen_Ioi hl] with _ h
  exact h.mono fun _ hy =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (mem_Ioi.mp hy).le)

theorem foot (hp : CueIn 6 p) :
    Ev (∀ x ∈ (west e).apron, canvas e x ≠ 0 → x ∈ window e p) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hn =>
    h.under_mask hp hx (hn.mono fun hn => ?_)
  by_contra! hz
  exact hn (Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((show (7:ℝ) ≤ 8 by norm_num).trans hz)))

theorem foresail_shape (hp : CueIn 6 p) :
    Ev (Next.Shape (west e).beam (west e).apron (foresail e p).amp) :=
  ((h.shape hp).and (h.foot hp)).mono fun ⟨a, b⟩ => shape_mend a b ..

theorem wakelet_shape [Wedge.MoldAPI] (hp : CueIn 6 p) (hs : s.Good) :
    Ev (Next.Shape (west e).beam (west e).apron (wakelet p s).amp) :=
  ((h.winglet_shape hp hs).and (h.foot hp)).mono fun ⟨a, b⟩ => shape_mend a b ..

theorem foresail_periodic (hp : CueIn 6 p) :
    Ev ((foresail e p).Periodic (west e).apron (west e).P) := by
  filter_upwards [h.echo_rep hp, h.foot hp, h.flight.echo p hp] with _ hr hu hf
  refine periodic_mend hr hu ?_ (hf.restrict h.apron_shelf)
    (fun _ _ => (h.firm.west_valid h.shrinking).per_φ _)
  intro y _
  simp only [canvas, (h.firm.west_valid h.shrinking).per_ρ y]

theorem apron_zero : Ev (EqOn ((cargo e).fn 0) (show0 e).u.uncurry (west e).apron) := by
  filter_upwards [h.grown.copy] with _ hh
  rw [← h.base]
  exact hh.u.mono h.apron_cap

theorem foresail_zero :
    Ev ((west e).Rested (west e).collar (foresail e 0)) := by
  filter_upwards [h.apron_zero, h.foot (cue_zero e (by norm_num)), h.origin_rep]
    with _ he hf hr
  have here (x) (hx : x ∈ (west e).collar) :
      (foresail e 0).g x = (west e).u.uncurry x ∧
      (foresail e 0).φ x = (west e).beam.φ x ∧
      ∀ θ, (foresail e 0).amp (x, θ) = 0 := by
    have ha := swathe _ hx
    rw [h.base_zone (h.collar_zone hx), ← he ha]
    refine base_mend fun hn => ?_
    rw [he ha]
    exact hr _ (hf x ha hn)
  exact ⟨fun _ hx => (here _ hx).1, fun z hz => (here _ hz).2.2 z.2,
    fun _ hx => (here _ hx).2.1⟩

section

variable (hp : CueIn 6 p) (hs : s.Good) (hx : Ev (x ∈ (west e).apron))
include hp hs hx

/-- Away from the inner beam, we have a negligible correction to cargo. -/
theorem quiet_off [Wedge.MoldAPI] (ho : Ev (1 < (west e).beam.ρ x)) :
    ClearCost (fathom e) (foresail e p) ((cargo e).fn p) (guide p).g (west e).beam.φ x ∧
    ClearCost (fathom e) (wakelet p s) ((cargo e).grad p s) (signpost p s).g 0 x := by
  by_cases he : Ev (x ∈ window e p)
  · have hw : Window p x := ⟨h, hp, he⟩
    have near := hw.around.and (h.mask_near hx isOpen_Ioi ho)
    obtain ⟨a, b⟩ := (hw.suited hs (fathom e)).dry
      (((h.shape hp).and near).mono fun ⟨h, w, y⟩ => shape_dry h w y)
      (((h.winglet_shape hp hs).and near).mono fun ⟨h, w, y⟩ => shape_dry h w y)
    exact ⟨a.mend_cost (h.canvas_bound _ hx), b.mend_cost (h.canvas_bound _ hx)⟩
  · have hz := h.canvas_off hx (fun hr => he (h.under_mask hp hx hr))
    refine ⟨ClearCost.fresh ?_ hz, ClearCost.fresh ?_ hz⟩
    · have a := (h.grown.extension p hp).leading x
        ((hx.and (ev_not.mpr he)).mono fun ⟨hx, he⟩ =>
          ⟨h.apron_cap hx, fun hy => he ⟨hx, hy⟩⟩)
      exact Wisp.lower ⟨a.cd, Budget.strict_base.mpr a.tiny⟩ h.through_away
    · have a := (h.grown.extension p hp).leading_grad s hs x
        ((hx.and (ev_not.mpr he)).mono fun ⟨hx, he⟩ =>
          ⟨h.apron_cap hx, fun hy => he ⟨hx, hy⟩⟩)
      simp only [cargo, Arc.grad_map]
      exact Wisp.lower ⟨a.cd, Budget.strict_base.mpr a.tiny⟩ h.through_away

theorem stitched [Wedge.MoldAPI] [Reduced.ReducedAPI] (le : n+2 ≤ fathom e) :
    Suited n p s (foresail e p) (wakelet p s) x := by
  by_cases hc : Ev ((west e).beam.ρ x < 6)
  · have hw : Window p x :=
      ⟨h, hp, h.under_mask hp hx (hc.mono fun h => h.trans (by norm_num))⟩
    have hu : Ev (canvas e =ᶠ[𝓝 x] 1) := by
      filter_upwards [h.mask_near hx isOpen_Iio hc] with _ h
      exact h.mono fun _ hy => Real.smoothTransition.one_of_one_le
        (by linarith only [mem_Iio.mp hy])
    exact (hw.suited hs n).germ
      (hu.mono fun h => same_mend h ..) (hu.mono fun h => same_mend h ..)
  · have ho : Ev (1 < (west e).beam.ρ x) :=
      (ev_not.mpr hc).mono fun hh => lt_of_lt_of_le (by norm_num) (not_lt.mp hh)
    have near := hx.and (h.mask_near hx isOpen_Ioi ho)
    have hr : Ev (Dry x (foresail e p)) :=
      ((h.foresail_shape hp).and near).mono fun ⟨hr, hx, y⟩ =>
        shape_dry hr (h.open_apron.mem_nhds hx) y
    have hv : Ev (Dry x (wakelet p s)) :=
      ((h.wakelet_shape hp hs).and near).mono fun ⟨hr, hx, y⟩ =>
        shape_dry hr (h.open_apron.mem_nhds hx) y
    obtain ⟨a, b⟩ := h.quiet_off hp hs hx ho
    have cost : Clad (fathom e) p s (foresail e p) (wakelet p s) x :=
      ⟨a.thin hr, b.thin hv,
        a.diff.germ (hr.mono fun h => (EventuallyEq.refl ..).sub (h.eval_eq _).symm),
        b.diff.germ ((hr.and hv).mono fun ⟨h, k⟩ =>
          (EventuallyEq.refl ..).sub (h.dEval_eq k _).symm)⟩
    have ti := h.tipping le hp hx hs (cost.lower le)
    have le' := (Nat.le_add_right n 2).trans le
    have deltas := dry_region ti
      (h.setting_bound n x (hx.mono fun hx => h.apron_shelf hx))
      (a.diff.lower le) (b.diff.lower le) hr hv
      ((h.quiet_cargo hp).lower le' x hx) ((h.quiet_slope hp hs).lower le' x hx)
      pulse.K⁻¹
    exact ⟨cost.lower le', fun θ => (deltas θ).1, fun θ => (deltas θ).2,
      fun he => (hc he).elim⟩

end

theorem foresail_close (le : n ≤ fathom e) (hp : CueIn 6 p) (hq : CueIn 6 q)
    (hd : ‖q-p‖ ≺[pulse.poly] 1) (hx : Ev (x ∈ (west e).apron))
    (hc : Fleck n ((cargo e).fn q - (cargo e).fn p) x) :
    FleckRep n (foresail e q - foresail e p) x := by
  refine FleckRep.mends ((h.canvas_bound x hx).less le) hc ?_
  by_cases hb : Ev ((west e).beam.ρ x < 8)
  · exact .inl ((h.pane_close hp hq hd hx hb).lower le)
  · exact .inr (h.canvas_off hx hb)

end Admiral

end

/-! ## Boarding -/

section

variable {b : Beam} {δ : Hy ℝ} {c : Hy TenField} {d : Hy Stamp}

/-- A way of assembling an `Accurate` certificate. -/
structure Credit (b : Beam) (n : ℕ) (δ : Hy ℝ)
    (c : Hy TenField) (d : Hy Stamp) (x : Hy Sp) : Prop where
  slow : Thin n (δ*pulse.σ) (d.1.g - (δ*pulse.σ) • c) x
  amp (θ : Hy ℝ) : Thin n (δ*β pulse) d.1.amp (x, θ)
  phase : Thin n (δ*β pulse) d.1.φ x
  del (θ : Hy ℝ) : Wisp pulse.poly n δ d.2.1.1 (x, θ)
  eik (hx : Ev (b.ρ x < 6)) : Wisp pulse.poly n δ d.2.1.2 x
  eval : Wisp pulse.poly n δ d.2.2 x

section

variable {P X Y E F : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Hy (X → E)} {x : Hy X}

private theorem Wisp.out (h : Thin n δ f x) :
    Ev (ContDiffAt ℝ n f x) ∧ jnorm n f x ≺₀ δ := ⟨h.1, h.2.strict.little⟩

private theorem Wisp.shrink (h : Wisp pulse.poly n δ f x) :
    AtCost n (δ * (pulse.K ^ n)⁻¹) f x :=
  (h.mono (by ugrow [pulse.Kpow_poly n])).jet

end

theorem credit {A} (hs : Ev (Next.Shape b A d.1.amp))
    (h : ∀ x : Hy Sp, Ev (x ∈ A) → Credit b n δ c d x) :
    Accurate pulse b A n δ c d where
  leads := ⟨fun x hx => (h x hx).slow.out,
    fun z hz => ((h z.1 hz).amp z.2).out,
    fun x hx => (h x hx).phase.out⟩
  shape := hs
  del z hz := ((h z.1 hz).del z.2).shrink
  eik x hx := ((h x (hx.mono fun h => h.1)).eik (hx.mono fun h => h.2)).shrink
  eval x hx := (h x hx).eval.shrink

end

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
  [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Fill.Data] [Cusp.Engine] [Wizard]

/-- The West experiment. -/
def brig (e : Cal.Env) : Vessel e where
  d := west e
  n := West.target e.θ
  incline := .id
  M := westCol (wand e)
  raw := cargo e
  rep := foresail e

namespace Admiral

variable {e : Cal.Env} (h : Admiral e)
  {p q : Hy (Cue e)} {s : Sting e}
include h

theorem low (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).apron)) (hs : s.Good)
    (hc : Clad 1 p s r v x) :
    AtCost 1 (β pulse) ((cargo e).fn p - (show0 e).u.uncurry) x := by
  have le : 1 ≤ fathom e := by unfold fathom; omega
  have ht := h.tipping le hp hx hs hc
  have amp (θ : Hy ℝ) : AtCost 1 (β pulse) r.amp (x, θ) := by
    have ha : AtCost 1 (β pulse) (r.amp - 0) (x, θ) := (hc.lead.amp θ).jet
    simpa only [sub_zero] using ha
  have fast := (Rep.fast (one_le_K pulse) ht.cost.phase amp).to_jet (one_le_K pulse)
  have ha := fast.relax (b := β pulse) (by ugrow [pulse.K_pos])
  have hb : AtCost 1 pulse.σ (r.g - (show0 e).u.uncurry) x := by
    have hd : AtCost 1 pulse.σ (r.g - (guide p).g) x := hc.lead.slow.jet
    have hg := (h.guide_charge (cue_bound hp)).lower le x (.of_forall trivial)
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using! hd.add hg
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
    (((hc.eval.mono (β_poly pulse).2).jet.add ha).add (hb.relax (σ_β pulse).bound))

theorem intake [Wedge.MoldAPI] [Reduced.ReducedAPI] :
    Intake (west e) (West.reserve e.θ) .west 6 (cargo e) where
  radius := by norm_num
  flight := h.flight.trim (le_trans (by omega) h.through_fill) h.apron_shelf le_rfl
  near := by
    have hh := h.base_bound.lower (m := 1) (by unfold fathom; omega)
    refine ⟨_, hh.restrict (subset_univ _), h.reference, h.apron_zero,
      fun p hp => ⟨_, β_sub pulse, fun x hx => ?_⟩⟩
    have hs : (Sting.tangent (e := e) 0).Good := show ‖(0 : Cue e)‖ ≲ 1 from .const _
    exact h.low hp hx hs (h.stitched hp hs hx (by unfold fathom; omega)).toClad

private theorem label_del (p : Request) (r : Rep) (K : ℝ)
    {x} (hx : x ∈ (west e).collar) (θ) :
    del K⁻¹ (air e) r =ᶠ[𝓝 (x, θ)] ((west e).label K p r).2.1.1 := by
  filter_upwards [continuousAt_fst.eventually (h.firm.open_collar.mem_nhds hx)]
    with z hz
  change _ = del K⁻¹ ((west e).env p.1 (Ground.curry (r.eval K))).uncurry r z
  have he := h.west_quiet p.1 (field_round _ hz.1.1)
  unfold del delArgs Deck.env
  rw [he.env]

theorem slow_reference (p : Hy (Cue e)) [UIdx] :
    EqOn (guide p).g
      ((west e).u.uncurry + pulse.σ • ((brig e).col.fn p).2.uncurry)
      (west e).collar := by
  intro x hx
  have hy := h.collar_zone hx
  rw [h.guide_eq p, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
    h.base_zone hy, ← h.shrink.column _ hy]
  rfl

theorem arrow_reference (p : Hy (Cue e)) (s : Sting e) [UIdx] :
    EqOn (signpost p s).g (pulse.σ • ((brig e).col.grad p s).2.uncurry) (west e).collar := by
  intro x hx
  have he : ((Album.guide e).grad p s) = pulse.σ • (Album.line e).grad p s :=
    by cases s with | tangent => rfl | nil _ _ b => cases b <;> rfl
  unfold signpost
  rw [he]
  change pulse.σ • ((Album.line e).grad p s).band.u.uncurry x = _
  rw [← h.shrink.column _ (h.collar_zone hx)]
  cases s with | tangent => rfl | nil _ _ b => cases b <;> rfl

private theorem baseline (hx : Ev (x ∈ (west e).collar)) (hs : Suited n p s r v x)
    {j : Hy Request} (hj : Ev (j.2.uncurry =ᶠ[𝓝 x] (cargo e).fn p)) :
    Credit (west e).beam n 1 ((brig e).col.fn p).2.uncurry
      ((west e).label pulse.K j r - (west e).blank) x where
  slow := by
    simp only [one_mul]
    refine hs.lead.slow.germ ?_
    filter_upwards [hx] with _ hx
    filter_upwards [h.firm.open_collar.mem_nhds hx] with y hy
    change r.g y - (guide p).g y = r.g y - _ - _
    rw [h.slow_reference p hy, Pi.add_apply, ← sub_sub]
    rfl
  amp θ := by simp only [one_mul]; exact hs.lead.amp θ
  phase := by simp only [one_mul]; exact hs.lead.phase
  del θ := by
    change Wisp _ _ _ (((west e).label pulse.K j r).2.1.1 - 0) _
    simp only [sub_zero]
    exact (hs.del θ).germ (hx.mono fun hx => h.label_del _ _ _ hx θ)
  eik hc := by
    change Wisp _ _ _ (eik r - 0) _
    simp only [sub_zero]
    exact (hs.core hc).1
  eval := by
    change Wisp _ _ _ (j.2.uncurry-r.eval pulse.K-0) _
    simp only [sub_zero]
    exact hs.eval.germ (hj.mono fun h => h.symm.sub (EventuallyEq.refl ..))

private theorem shifted (hp : CueIn 6 p) (hx : Ev (x ∈ (west e).collar))
    (hg : s.Good) (hs : Suited (n+4) p s r v x) (le : n+4 ≤ fathom e)
    (j : Hy Request) {k : Hy Request} (hk : Ev (k.2.uncurry =ᶠ[𝓝 x] (cargo e).grad p s))
    {δ : Hy ℝ} (hd : Hop δ) :
    Credit (west e).beam n δ ((brig e).col.grad p s).2.uncurry
      ((west e).label pulse.K (j+δ • k) (r+δ • v) - (west e).label pulse.K j r) x := by
  have ha := hx.mono fun hx => swathe _ hx
  have ht := h.tipping le hp ha hg hs.toClad
  have hs' := hs.lower (Nat.le_add_right n 4)
  constructor
  · refine (hs'.arrow.slow.scale hd.nz).germ ?_
    filter_upwards [hx] with _ hx
    filter_upwards [h.firm.open_collar.mem_nhds hx] with y hy
    change δ • (v.g y - (signpost p s).g y) =
      (r.g y + δ • v.g y - r.g y) - (δ*pulse.σ) • _
    rw [h.arrow_reference p s hy, Pi.smul_apply, add_sub_cancel_left, smul_sub, smul_smul]
  · intro θ
    refine ((hs'.arrow.amp θ).scale hd.nz).germ (.of_forall ?_)
    intro
    change δ • (v.amp - 0) =ᶠ[_] r.amp + δ • v.amp - r.amp
    rw [sub_zero, add_sub_cancel_left]
  · refine (hs'.arrow.phase.scale hd.nz).germ (.of_forall ?_)
    intro
    change δ • (v.φ - 0) =ᶠ[_] r.φ + δ • v.φ - r.φ
    rw [sub_zero, add_sub_cancel_left]
  · intro θ
    have hm := h.setting_bound (n+2) x (ha.mono fun ha => h.apron_shelf ha)
    refine (ht.tip_del hm hd (hs'.dDel θ)).germ ?_
    filter_upwards [hx] with _ hx
    exact (h.label_del _ _ _ hx θ).sub (h.label_del _ _ _ hx θ)
  · exact fun hc => ht.tip_eik hd (hs'.core hc).2
  · refine (ht.tip_eval hd hs'.velocity).germ ?_
    filter_upwards [hk] with _ hk
    filter_upwards [hk] with y hy
    change δ • (cargo e).grad p s y - (_ - _) =
      (j.2.uncurry y + δ • k.2.uncurry y - _) - (j.2.uncurry y - _)
    rw [hy, sub_sub_sub_comm (j.2.uncurry y + _), add_sub_cancel_left]

private theorem pair_foresail
    (packed : Packed (west e) (West.reserve e.θ) .west 6 (cargo e))
    (hp : CueIn 6 p) (hq : CueIn 6 q) (hd : ‖q-p‖ ≺[pulse.poly] 1) :
    RepNegl pulse (west e).collar (fuel (West.target e.θ)) (foresail e q - foresail e p) := by
  let k := fuel (West.target e.θ)
  let a := pack (west e) (cargo e)
  obtain ⟨B, hb, hb'⟩ := packed.close p q hp hq hd
  have le : k+1 ≤ West.reserve e.θ :=
    le_trans (by have := h.firm.large; unfold k W at *; omega) h.firm.levels
  have hi : JB univ k B (a.fn q - a.fn p).uncurry :=
    JB.of_iso ⟨B, hb.mono fun h => Iso_of_le h le, Budget.bound_base.mpr (.refl _)⟩
  have hf (x : Hy Sp) (hx : Ev (x ∈ (west e).collar)) :
      FleckRep k (foresail e q - foresail e p) x := by
    refine h.foresail_close (Nat.le_add_right _ _) hp hq hd (hx.mono fun h => swathe _ h) ?_
    refine (Wisp.pay (hi x (.of_forall trivial)) (A := 1) (b := pulse.poly) (by ugrow [hb'])).germ ?_
    filter_upwards [hx, packed.trace hp, packed.trace hq] with _ hx hp hq
    exact (near_eq h.firm.open_collar hq hx).sub (near_eq h.firm.open_collar hp hx)
  exact ⟨fun _ hx => (hf _ hx).slow, fun z hz => (hf z.1 hz).amp z.2,
    fun _ hx => (hf _ hx).phase⟩

theorem primed [Wedge.MoldAPI] [Reduced.ReducedAPI]
    [PanelAPI] [RegAPI] [Micro.ParaPhysAPI] :
    (brig e).Primed 6 (West.reserve e.θ) .west := by
  have pack := h.intake.packup h.firm
  have hv : (west e).setup.Valid (west e).P 0 := h.shrink.dial ▸ h.firm.valid
  refine {
    equip := h.shrink.equipped
    incline := ⟨_, Tilt.Good.id le_rfl⟩
    columns := h.wizard.west_col
    zero := h.shrink.dial.symm
    valid := fun _ _ => .of_forall hv
    twist := fun p _ s _ => .of_forall (fun z => by cases s <;> rfl)
    radius := by norm_num
    pack := pack
    echo := fun _ hp => (h.foresail_periodic hp).mono fun h => h.restrict (swathe _)
    zero_rep := h.foresail_zero
    pair := fun _ _ => h.pair_foresail pack
    cert := fun p hp => credit ?_ (fun x hx => ?_)
    twin := fun p hp s hs tol ht => ?_
  }
  · filter_upwards [h.foresail_shape hp] with _ hh
    exact (hh.restrict (swathe _)).sub Shape.zero
  · have hs : (Sting.tangent (e := e) 0).Good := show ‖(0 : Cue e)‖ ≲ 1 from .const _
    let k := fuel (West.target e.θ)
    refine h.baseline hx
      (h.stitched hp hs (hx.mono fun h => swathe _ h) (n := k) (by unfold fathom k; omega)) ?_
    filter_upwards [hx, pack.trace hp] with _ hx hp
    exact near_eq h.firm.open_collar hp hx
  · obtain ⟨δ, hd, ht⟩ := hop_below ht
    refine ⟨δ, foresail e p + δ • wakelet p s, ht, credit ?_ (fun x hx => ?_)⟩
    · filter_upwards [h.wakelet_shape hp hs] with _ hh
      change Next.Shape _ _ ((foresail e p).amp + δ • (wakelet p s).amp - (foresail e p).amp)
      rw [add_sub_cancel_left]
      exact (hh.restrict (swathe _)).mul (fun _ => δ)
    · let k := fuel (West.target e.θ)
      have le : k+4+2 ≤ fathom e := by unfold fathom k; omega
      refine h.shifted hp hx hs (h.stitched hp hs (hx.mono fun h => swathe _ h) le)
        (show k+4 ≤ fathom e by omega) _ ?_ hd
      filter_upwards [hx, pack.trace_lance hp (fair hs).safe] with _ hx hk
      rw [← hit_point, Vessel.input_hit, ← hit_point]
      exact near_eq h.firm.open_collar hk hx

end Admiral

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail
