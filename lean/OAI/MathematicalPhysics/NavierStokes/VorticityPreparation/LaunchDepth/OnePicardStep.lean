module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Tape.Primitive
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalPhysical
import OAI.Analysis.AsymptoticField.Tropical.Matrix

/-!
# One Picard step

Still on raw functions. The path domain with both NI and derivative
constraints is a closed bounded box. We just need:

* The Picard step preserves plots.
* The range (centered at the initial state) is strictly small in
  the box gauge. For physical runs, a Lipschitz estimate in the
  labels (via curl) is key to getting this at larger clocks.

The panel fixed point calculus will do the rest.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Signature
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Set Filter
open scoped FastCol FastMatrix FastNormed Topology Matrix Matrix.Norms.Elementwise

variable [Scale]

section Estimates

/-! ## Sup and Lipschitz bounds -/

structure LipBound {E : Type*} [NormedAddCommGroup E] (f : AsymptoticVector3 → E) (A : ℝ) : Prop where
  bound (p) : ‖f p‖ ≤ A
  lip (p q) : ‖f p - f q‖ ≤ A * ‖p - q‖

namespace LipBound

variable {v : AsymptoticVector3 → AsymptoticVector3} {A B : ℝ}

lemma cutoff {a : AsymptoticVector3 → 𝓡} (ha : Band 1 a 1) (hv : ∀ p, ‖v p‖ ≤ B)
    (hl : ∀ p q, a p ≠ 0 → a q ≠ 0 → ‖v p - v q‖ ≤ B * ‖p - q‖) :
    LipBound (fun p => a p • v p) B where
  bound p := um_smul_left (ha.bound p) (hv p)
  lip p q := by
    have h x : ‖(a p - a q) • v x‖ ≤ B * ‖p - q‖ := by
      trop [ha.norm_sub_le p q, hv x]
    by_cases hp : a p = 0
    · simpa [hp] using h q
    by_cases hq : a q = 0
    · simpa [hq] using h p
    rw [← sub_add_sub_cancel _ (a q • v p), ← sub_smul, ← smul_sub]
    exact um_add (h p) (um_smul_left (ha.bound q) (hl p q hp hq))

lemma weaken (hv : LipBound v A) (h : A ≤ B) : LipBound v B :=
  ⟨fun _ => (hv.bound _).trans h,
    fun p q => (hv.lip p q).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

end LipBound

lemma tube_segment {s} {p q : AsymptoticVector3} (hp : p ∈ tube s) (hq : q ∈ tube s)
    {t : 𝓡} (ht : t ∈ Icc 0 1) : q + t • (p - q) ∈ tube s := by
  have h (x y : 𝓡) (hx : |x| ≤ s) (hy : |y| ≤ s) : |y + t * (x - y)| ≤ s :=
    abs_le.mpr ((convex_Icc (𝕜 := 𝓡) (-s) s).add_smul_sub_mem
      (abs_le.mp hy) (abs_le.mp hx) ht)
  exact ⟨h _ _ hp.1 hq.1, h _ _ hp.2 hq.2⟩

variable {e : EvalParams} {Y : Bool → AsymptoticVector3 → AsymptoticVector3}

lemma Chart.Sized.lip (h : Sized e Y) (b) {p q}
    (hp : p ∈ tube (17 / 20)) (hq : q ∈ tube (17 / 20)) :
    ‖Y b p - Y b q‖ ≤ e.L * ‖p - q‖ := by
  have hr := h.chart.reg b
  simpa using hr.ni.segment_le hr.diff (x := q) (v := p - q) (fun _ _ => mem_univ _) fun _ ht => by
    rw [← jacobianWithin_mulVec]
    exact norm_mulVec_le_of_le (h.jac b _ (tube_segment hp hq ht)) le_rfl

variable {k : Scene} {F : Force} {w : State} {u : 𝓡}

namespace Scene

lemma Realizes.kick_x [NearlyInternal.ColKernelTheory] (h : k.Realizes e Y)
    (hk : k.OK e) (hw : w.OK e) (b) :
    (u • k.rhs w F e : State).x b = fun p =>
      e.χ p • u • (k.B b (w.X b p) *ᵥ Chart.actual Y w b p) := by
  funext p
  change u • (k.gate • (e.χ p • k.drive w b p)) = _
  rw [h.gate, one_smul, smul_comm]
  by_cases hχ : e.χ p = 0
  · simp only [hχ, zero_smul]
  have hp : p ∈ tube (4 / 5) := tube_mono (by norm_num) (e.supp hχ)
  rw [drive, h.velocity_actual hk hw b hp]

namespace Physical

open scoped DiffRules MatRules

variable [NearlyInternal.ColKernelTheory]
variable (h : k.Physical e) (hk : k.OK e) (hw : w.OK e) (hu : ‖u‖ ≤ e.L ^ 2)
include h hk hw hu

lemma kick_x {M} (hN : ∀ b p, ‖w.N b p‖ ≤ M) (b p) :
    ‖State.x (u • k.rhs w F e) b p‖ ≤ e.L ^ 4 * M := by
  obtain ⟨Y, hr⟩ := h
  rw [hr.kick_x hk hw b]
  unfold Chart.actual
  trop [hu, e.one_lt, (hk.bB b).bound (w.X b p), e.band.bound p, hN b p,
    ((hr.sized hk).move hw).vel_bound hw hN (Chart.motion Y w b p)]

lemma kick_lip {K} (hK : ∀ b p, ‖ccurl univ (w.N b) p‖ ≤ K) (b) :
    LipBound (State.x (u • k.rhs w F e) b) (e.L ^ 8 * K) := by
  obtain ⟨Y, hr⟩ := h
  have hK0 := (norm_nonneg _).trans (hK b 0)
  have hs := (hr.sized hk).move hw
  have vel q : ‖Chart.actual Y w b q‖ ≤ e.L ^ 3 * K := hs.vel_bound_curl hw hK _
  rw [hr.kick_x hk hw b]
  refine .cutoff e.band (fun p => ?_) (fun p q hp hq => ?_)
  · trop [vel p, hu, e.one_lt, hK0, (hk.bB b).bound (w.X b p)]
  · have hv : ‖Chart.actual Y w b p - Chart.actual Y w b q‖ ≤
        e.L ^ 3 * K * ‖p - q‖ := by
      refine (lip_of_jacobianWithin (hs.chart.regular_velocity hw) (hs.der_bound hw hK) _ _).trans ?_
      trop [e.one_lt, hK0, hs.lip b (tube34 (e.supp hp)) (tube34 (e.supp hq))]
    rw [← smul_sub]
    trop [vel q, hv, hu, e.one_lt, hK0, (hk.bB b).bound (w.X b p), hw.X_norm b p q,
      (hk.bB b).norm_sub_le (w.X b p) (w.X b q)]

end Physical
end Scene
end Estimates

namespace State.NIFam

variable {ι : Type} {ι₀ : ℕ → Type} [Model ι ι₀] {s : Set ι} {f g : ι → State}

lemma add (hf : NIFam f s) (hg : NIFam g s) : NIFam (fun j => f j + g j) s :=
  fun b => (hf b).add (hg b)

lemma mono (hf : NIFam f s) {t} (ht : t ⊆ s) : NIFam f t :=
  hf.comp NearlyInternalOn.id ht

lemma smul (hf : NIFam f s) {a : ι → 𝓡} (ha : NearlyInternalOn a s) : NIFam (fun j => a j • f j) s :=
  fun b => ha.liftLeft.smul (hf b)

end State.NIFam

namespace Tape

structure ValidPath (e : EvalParams) (big : Bool) (T : Tape) (f : Slot → State) : Prop where
  good {q} : q ∈ T.times → (f q).Good e big
  ni : State.NIFam f T.times

variable {T : Tape} {f g v : Slot → State} {w w' : State} {e : EvalParams} {big : Bool}

lemma ValidPath.slot (hf : T.ValidPath e big f) {q} (hq : q ∈ T.slots) :
    (f q).Good e big :=
  hf.good (T.slots_subset_times hq)

/-! ## Path box -/

open Sig

def panel (T : Tape) : Panel (Slot → State) where
  index := T.times × Bool × AsymptoticVector3
  screen i :=
    { Y := AsymptoticVector3 × AsymptoticVector3
      read :=
        { toFun := fun f => f i.1 i.2.1 i.2.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } }
  limit u q b p := limUnder atTop (fun n => u n q b p)
  spec _ _ := rfl

lemma panel_same : T.panel.same f g ↔ EqOn f g T.times :=
  ⟨fun h _ hq => funext fun b => funext fun p => h (⟨_, hq⟩, b, p),
    fun h i => congrFun (congrFun (h i.1.2) _) _⟩

namespace ValidPath

lemma bound : T.panel.Bound (T.ValidPath e big) e.R :=
  fun _ hf i => (hf.good i.1.2).ok.bound _ _

lemma box : T.panel.Box (T.ValidPath e big) where
  zero := ⟨fun _ => .zero, fun _ => .const _⟩
  add _ _ hf hg := ⟨fun hq => (hf.good hq).add (hg.good hq), hf.ni.add hg.ni⟩
  smul _ _ ha hf := ⟨fun hq => (hf.good hq).smul ha, hf.ni.smul (.const _)⟩
  bound := ⟨_, bound⟩
  closed u f h l := by
    refine ⟨fun hq => .limit (fun n => (h n).good hq) (fun ε he =>
      (l _ he).mono fun n hn b p => um_symm (hn (⟨_, hq⟩, b, p))),
      fun b => niOn_of_tendstoUniformlyOn (fun n => (h n).ni b) ?_⟩
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      (l _ (half_pos he)).mono fun n hn x hx => ?_
    rw [dist_comm, dist_eq_norm]
    exact (hn (⟨_, hx.1⟩, b, x.2)).trans_lt (half_lt_self he)

lemma within {r} (hn : State.NIFam f T.times)
    (hw : ∀ q ∈ T.times, Within (State.Good e big) r (f q)) :
    Within (T.ValidPath e big) r f :=
  ⟨(hw _ T.end_mem).nonneg, fun _ ha =>
    ⟨fun hq => (hw _ hq).scale ha, hn.smul (.const _)⟩⟩

end ValidPath

/-! ## Integrated increments -/

section

variable (hs : T.n.Small) (hn : State.NIFam v T.slots)
variable {q : Slot} (hq : q ∈ T.times) {A : ℝ}
include hs hn hq

lemma rise_x (b p) :
    State.x (T.rise v q) b p = T.integral (fun y => (v y).x b p) q := by
  rw [State.x]
  exact (integral_map hs (hn.at_point b p) (.fst ..) hq).symm

lemma rise_N (b p) :
    State.N (T.rise v q) b p = T.integral (fun y => (v y).N b p) q := by
  rw [State.N]
  exact (integral_map hs (hn.at_point b p) (.snd ..) hq).symm

lemma rise_bound_x {b p} (ha : 0 ≤ A) (hv : ∀ y ∈ T.slots, ‖(v y).x b p‖ ≤ A) :
    ‖State.x (T.rise v q) b p‖ ≤ A := by
  rw [rise_x hs hn hq]
  exact norm_integral_le hs (hn.at_point b p).fst ha hv hq

lemma rise_lip {b} (ha : 0 ≤ A)
    (hv : ∀ y ∈ T.slots, LipBound ((v y).x b) A) :
    LipBound (State.x (T.rise v q) b) A where
  bound p := rise_bound_x hs hn hq ha (fun y hy => (hv y hy).bound p)
  lip p p' := by
    have hd a : NearlyInternalOn (fun y => (v y).x b a) T.slots := (hn.at_point b a).fst
    rw [rise_x hs hn hq, rise_x hs hn hq, ← (functional hs hq).sub (hd p) (hd p')]
    exact norm_integral_le hs ((hd p).sub (hd p')) (mul_nonneg ha (norm_nonneg _))
      (fun y hy => (hv y hy).lip p p') hq

end

/-- Increment in a Picard step. -/
def advance (T : Tape) (e : EvalParams) (F : Force) (u : 𝓡) (f : Slot → State) :=
  T.rise (T.slope e F u f)

variable {F : Force} {u : 𝓡}

lemma step_zero (hs : T.n.Small) {q} (hq : q ∈ T.times) : T.step e F w 0 f q = w := by
  funext b p
  simp [step, rise, slope, integral_zero hs hq]

lemma step_sub :
    T.step e F w u f - (fun _ => w) = T.advance e F u f :=
  funext fun _ => add_sub_cancel_left _ _

namespace Run

section

variable (hr : Run e big T F w u)
include hr

lemma slope_clock {q} (hq : q ∈ T.slots) :
    ‖u * T.gain q.1‖ ≤ ‖u‖ :=
  um_mul_right le_rfl (hr.tape.bound hq.1)

variable (hf : T.ValidPath e big f)
include hf

lemma slope_ni : State.NIFam (T.slope e F u f) T.slots := by
  exact (hr.tape.ni_scene.ni_rhs (hf.ni.mono T.slots_subset_times) (.const hr.force)
    (fun _ hq => ⟨hr.tape.scene hq, (hf.slot hq).ok, hr.force⟩)).smul
    ((NearlyInternalOn.const u).mul hr.tape.ni_gain.liftLeft)

lemma advance_ni : State.NIFam (T.advance e F u f) T.times :=
  fun b => ni_space_integral hr.tape.small ((hr.slope_ni hf) b)

lemma step_ni : State.NIFam (T.step e F w u f) T.times :=
  (State.NIFam.const hr.init.ok).add (hr.advance_ni hf)

lemma step_trace : T.Trace w (T.step e F w u f) (T.slope e F u f) :=
  (trace_iff hr.tape.small (hr.step_ni hf) (hr.slope_ni hf)).mpr (eqOn_refl ..)

lemma trace_iff : T.Trace w f (T.slope e F u f) ↔ EqOn f (T.step e F w u f) T.times :=
  Tape.trace_iff hr.tape.small hf.ni (hr.slope_ni hf)

lemma slope_band {q} (hq : q ∈ T.slots) (b) :
    Band e.R⁻¹ (T.slope e F u f q b) (‖u‖ * (e.L ^ 3 * e.R)) :=
  (Band.const (inv_pos.mpr e.R_pos) (hr.slope_clock hq)).smul
    ((hr.tape.scene hq).bRhs (hf.slot hq).ok hr.force b)

lemma slope_bound {q} (hq : q ∈ T.slots) (b p) :
    ‖T.slope e F u f q b p‖ ≤ e.radius big * (e.L ^ 3 * e.R) :=
  ((hr.slope_band hf hq b).bound p).trans (by eval_bound e hr.clock)

lemma band {q} (hq : q ∈ T.times) (b) :
    Band e.R⁻¹ (T.advance e F u f q b) (‖u‖ * (e.L ^ 3 * e.R)) :=
  band_integral hr.tape.small (inv_pos.mpr e.R_pos) (by eval_bound e)
    (fun _ hy => hr.slope_band hf hy b) ((hr.slope_ni hf) b) hq

omit hf in
lemma supp {q} (hq : q ∈ T.times) (b) : InTube (T.advance e F u f q b) (3 / 4) :=
  supp_integral hr.tape.small (fun _ _ => (Scene.supp_rhs hr.force b).smul _) hq

/-- Gauge bound charging R explicitly; useful at tiny clocks. -/
lemma within :
    Within (T.ValidPath e big) (‖u‖ * e.R ^ 3) (T.advance e F u f) :=
  ValidPath.within (hr.advance_ni hf) (fun _ hq =>
    (State.within_of_band (hr.band hf hq) (hr.supp hq)).mono (by eval_bound e))

end

/-! ## Sharper estimates for the physical evaluation -/

section

variable (hr : Run e true T F w u) (hf : T.ValidPath e true f)
variable {q : Slot} (hq : q ∈ T.times)
include hr hf hq

lemma advance_N (b p) :
    ‖State.N (T.advance e F u f q) b p‖ ≤ e.L ^ 3 * e.R * ‖F.a b p‖ := by
  rw [advance, rise_N hr.tape.small (hr.slope_ni hf) hq]
  refine norm_integral_le hr.tape.small ((hr.slope_ni hf).at_point b p).snd
    (by eval_bound e) (fun y hy => ?_) hq
  have hk := hr.tape.scene hy
  have hu : ‖u * T.gain y.1‖ ≤ e.L ^ 2 := (hr.slope_clock hy).trans hr.clock
  exact (norm_smul_le_of_le hu (norm_smul_le_of_le hk.gate_le
    (norm_smul_le_of_le le_rfl ((hk.bStress (hf.slot hy).ok hr.force b).bound p)))).trans
    (by eval_bound e)

variable [NearlyInternal.ColKernelTheory]

lemma advance_x {M} (h : ∀ y ∈ T.times, ∀ b p, ‖(f y).N b p‖ ≤ M) (b p) :
    ‖State.x (T.advance e F u f q) b p‖ ≤ e.L ^ 4 * M :=
  rise_bound_x hr.tape.small (hr.slope_ni hf) hq (by eval_bound e (h _ hq b p))
    (fun y hy => (hr.physical rfl y hy).kick_x (hr.tape.scene hy)
      (hf.slot hy).ok ((hr.slope_clock hy).trans hr.clock) (h _ (T.slots_subset_times hy)) b p)

lemma advance_lip {K} (h : ∀ y ∈ T.times, ∀ b p, ‖ccurl univ ((f y).N b) p‖ ≤ K) (b) :
    LipBound (State.x (T.advance e F u f q) b) (e.L ^ 8 * K) :=
  rise_lip hr.tape.small (hr.slope_ni hf) hq (by eval_bound e (h _ hq b 0))
    (fun y hy => (hr.physical rfl y hy).kick_lip (hr.tape.scene hy)
      (hf.slot hy).ok ((hr.slope_clock hy).trans hr.clock) (h _ (T.slots_subset_times hy)) b)

lemma within_true :
    Within (State.Good e true) e.L⁻¹ (T.advance e F u f q) := by
  have hl b := (hr.advance_lip hf hq (fun _ hy => (hf.good hy).curl rfl) b).weaken
    (show _ ≤ e.L⁻¹ * e.L⁻¹ ^ 6 by eval_bound e)
  refine State.within e.Linv_pos.le
    (fun b => (hr.band hf hq b).fst.rebind (hl b).bound)
    (fun b => (hr.band hf hq b).snd.rebind fun p => ?_)
    (hr.supp hq)
    (fun b => (hl b).lip)
  exact (hr.advance_N hf hq b p).trans (by eval_bound e ((hr.force.ba b).bound p))

end

end Run

/-! ## Plot preservation

The tape and all input parameters may themselves vary on a disc. -/

/-- Disc inputs for testing analyticity. -/
structure RunPlot (e : EvalParams) (big : Bool) (T : 𝓡 → Tape)
    (F : 𝓡 → Force) (w : 𝓡 → State) (u : 𝓡 → 𝓡) : Prop where
  run {z} : ‖z‖ < 1 → Run e big (T z) (F z) (w z) (u z)
  tape : Tape.Plot e T
  force : Force.Plot F
  init : State.Plot w
  clock : Disc u

namespace RunPlot

variable {T : 𝓡 → Tape} {F : 𝓡 → Force} {w : 𝓡 → State} {u : 𝓡 → 𝓡}

lemma slope_bdisc {f : 𝓡 → Slot → State}
    (hr : ∀ z, ‖z‖ < 1 → Run e big (T z) (F z) (w z) (u z))
    (hv : ∀ z, ‖z‖ < 1 → (T z).ValidPath e big (f z))
    {q : 𝓡 → Slot} (hq : ∀ z, ‖z‖ < 1 → q z ∈ (T z).slots)
    (hk : Scene.Plot e (fun z => (T z).scene (q z))) (hF : Force.Plot F)
    (hp : State.Plot (fun z => f z (q z)))
    (hu : Disc (fun z => u z * (T z).gain (q z).1)) (b p) :
    BDisc (fun z => (T z).slope e (F z) (u z) (f z) (q z) b p)
      (e.radius big * (e.L ^ 3 * e.R)) := by
  have hl : Scene.LabPlot e _ _ :=
    ⟨hk, ⟨fun hz => ((hv _ hz).slot (hq _ hz)).ok, hp⟩,
      fun hz => (hr _ hz).tape.scene (hq _ hz)⟩
  exact ((hl.rhs_plot ⟨fun hz => (hr _ hz).force, hF⟩).smul hu b p).bdisc
    (fun z hz => (hr z hz).slope_bound (hv z hz) (hq z hz) b p)

variable (hr : RunPlot e big T F w u)
include hr

lemma slots_eq {z} (hz : ‖z‖ < 1) : (T z).slots = (T 0).slots := by
  rw [slots, slots, hr.tape.n hz]

lemma times_in {z} (hz : ‖z‖ < 1) :
    (T 0).times ⊆ (T z).times := by rw [times, times, hr.tape.n hz]

lemma step_plot {f : 𝓡 → Slot → State}
    (hv : ∀ z, ‖z‖ < 1 → (T z).ValidPath e big (f z))
    (hp : ∀ q ∈ (T 0).times, State.Plot (fun z => f z q))
    {q} (hq : q ∈ (T 0).times) :
    State.Plot (fun z => (T z).step e (F z) (w z) (u z) (f z) q) := by
  let g z := (T z).slope e (F z) (u z) (f z)
  intro b p
  have hi := bdisc_integral (hr.run (z := 0) (by simp)).tape.small
    (by eval_bound e (e.radius_pos big))
    (f := fun z y => g z y b p) (fun y hy =>
      slope_bdisc (fun _ => hr.run) hv (q := fun _ => y)
        (fun _ hz => by rwa [hr.slots_eq hz])
        (hr.tape.scene hy) hr.force (hp y (slots_subset_times _ hy))
        (hr.clock.mul (hr.tape.gain hy.1)) b p)
    (fun z hz => by
      rw [← hr.slots_eq hz]
      exact ((hr.run hz).slope_ni (hv z hz)).at_point b p) hq
  refine ((hr.init b p).add hi.disc).congr fun z hz => ?_
  simp only [step, rise, Pi.add_apply]
  rw [integral_congr_length (hr.tape.n hz)]

end RunPlot

namespace Run

variable (hr : Run e big T F w u)
include hr

lemma rig : T.panel.Rig T.panel (T.ValidPath e big) (T.step e F w u) := by
  have h : RunPlot e big (fun _ => T) (fun _ => F) (fun _ => w) (fun _ => u) :=
    ⟨fun _ => hr, .const _, .const _, .const _, .const _⟩
  exact fun _ hv hp i => h.step_plot hv (fun _ hq b p => hp (⟨_, hq⟩, b, p)) i.1.2 _ _

/-! ## Picard step guaranteed strict -/

lemma strict [NearlyInternal.ColKernelTheory] :
    T.panel.Strict (T.ValidPath e big) e.L⁻¹ (T.step e F w u) := by
  refine ValidPath.box.strict hr.rig e.Linv_lt (x := fun _ => w)
    ⟨fun _ => hr.init, .const hr.init.ok⟩ (fun f hf => ?_)
  rw [step_sub]
  cases big with
  | false =>
    have hu : ‖u‖ ≤ e.R⁻¹ ^ 6 := hr.clock
    exact (hr.within hf).mono (by eval_bound e hu)
  | true => exact ValidPath.within (hr.advance_ni hf) (fun _ hq => hr.within_true hf hq)

lemma valid_step [NearlyInternal.ColKernelTheory] (hf : T.ValidPath e big f) :
    T.ValidPath e big (T.step e F w u f) :=
  hr.strict.maps hf

/-! ## Sup Lipschitz bound (for tiny clocks) -/

lemma change_diff (hf : T.ValidPath e big f) (hg : T.ValidPath e big g)
    {M} (hd : ∀ y ∈ T.times, ∀ b p, ‖f y b p - g y b p‖ ≤ M)
    {q} (hq : q ∈ T.times) (b p) :
    ‖T.step e F w u f q b p - T.step e F w u g q b p‖ ≤ ‖u‖ * (e.R ^ 6 * M) := by
  have hm := (norm_nonneg _).trans (hd _ hq b p)
  have h := ValidPath.box.sub hf hg
  have hw : Within (T.ValidPath e big) (e.R ^ 2 * M) (f - g) :=
    ValidPath.within h.ni (fun y hy =>
      (State.within_of_band
        (fun b => ((h.good hy).ok.band b).rebind (hd y hy b))
        (h.good hy).ok.supp).mono (by eval_bound e hm))
  have hp : T.panel.Rig T.panel (T.ValidPath e big)
      (fun v => T.step e F w u v - (fun _ => w)) :=
    fun _ hv p => (hr.rig hv p).sub (T.panel.plot_const _)
  have k := hp.lip ValidPath.box ValidPath.box
    (fun v hv => (step_sub (w := w)).symm ▸ hr.within hv) hf hg hw
  rw [sub_sub_sub_cancel_right] at k
  exact (k.small ValidPath.bound (⟨_, hq⟩, b, p)).trans_eq (by ring)

end Run

lemma Run.step_lip (hr : Run e false T F w u)
    (hf : T.ValidPath e false f) (hg : T.ValidPath e false g)
    {M} (hd : ∀ y ∈ T.times, ∀ b p, ‖f y b p - g y b p‖ ≤ M)
    (hi : ∀ b p, ‖w b p - w' b p‖ ≤ M)
    {q} (hq : q ∈ T.times) (b p) :
    ‖T.step e F w u f q b p - T.step e F w' u g q b p‖ ≤ M := by
  have hm := (norm_nonneg _).trans (hi b p)
  have hu : ‖u‖ ≤ e.R⁻¹ ^ 6 := hr.clock
  refine um_trans ((hr.change_diff hf hg hd hq b p).trans
    (by eval_bound e (And.intro hu hm))) ?_
  simpa [step] using hi b p

end Tape

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
