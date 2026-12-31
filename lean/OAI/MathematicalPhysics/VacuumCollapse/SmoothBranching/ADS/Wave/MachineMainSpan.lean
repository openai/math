module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainBerth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Stick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFreight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid.MachineMainCross

/-!
# Strips used for station reassembly

`Boat.Span` and `Boat.Berth`: cold plans compatible with a given packet
problem. Base strip, narrower skim (may activate extended palette
at primary), and very narrow strip with wider primary dip to address
the wave stress correction (ADS, iprice).

Also some transport properties (rephasing with moving cells; sharing
one strip between two boats with different occupancy). The base and
skim choices are used e.g. so that readings computed in any compatible
problem do not depend on an on/off extension flag; this uses strip
invariance elsewhere.

`Boat.Stage`: movement plugged into Echo families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc Echo

variable [Request] [Design] [Block] [Loom]

variable {w p k : ℝ} {ext mode : Bool} {plate : Tray} {strip : Strip} {v : Boat}

public theorem Boat.Span.valid (h : v.Span plate ext p k mode strip) :
    (v.grid.plan plate mode p strip).Valid k :=
  h.cert

/-! ## Strip/mode Test -/

structure Lands (g : Grid) (k : ℝ) (mode : Bool) (strip : Strip) : Prop where
  ok : strip.OK k
  fit : strip.Fit g
  center : g.u 0 ≠ 0 →
    if mode then Price 8 (strip.L (g.q 0) / g.u 0)
    else ExactPrice 0 (strip.L (g.q 0) / g.u 0)

lemma Boat.Light.span (hv : v.Light w plate ext p) (hk : w ≤ k) (hm : ext ≤ mode)
    (h : Lands v.grid k mode strip) :
    v.Span plate ext p k mode strip := by
  refine ⟨hm, hv.lower.trans hk, hv.tier, fun _ hj => (nomatch hj), h.ok,
    hv.reg.mono hk, hv.valid, h.fit, ?_⟩
  change v.grid.u 0 ≠ 0 → ∀ i, (plate 0).flag i ≠ 0 →
    (mode = true ↔ Price (-p) ((plate 0).f i 0 * strip.L (v.grid.q 0) / v.grid.u 0))
  intro h0 i hi
  have hp := hv.tier.2
  have hc := h.center h0
  have ha := hv.valid.primary h0
  cases mode
  · simp at hc ⊢
    zprice [hp, hc, ha.basic.f_pos hi 0, ha.fits.lower hi]
  · simp at hc ⊢
    zprice [hp, hc, ha.fits.upper hi]

namespace Lands

lemma skim_dip {g : Grid} (hg : g.Reg w) (hw : w + 8 ≤ k) :
    Strip.DipOK g (g.u 0 * mon 8) 0 k where
  pos h0 := mul_pos ((hg.nonneg _).lt_of_ne' h0) (mon_pos _)
  lower _ := by zprice [hw, hg.lower 0]
  upper _ := by zprice []
  window _ := le_rfl
  small _ := by zprice []

lemma deep_dip {g : Grid} (hg : g.Reg (c 112)) :
    Strip.DipOK g (mon (s 480)) (mon (s 449)) (s 486) where
  pos _ := mon_pos _
  lower _ := by zprice []
  upper _ := by zprice [hg.lower 0]
  window _ := (mon_pos _).le
  small _ := by zprice [hg.lower 0]

variable [Box.MotionTheory] {g : Grid}

lemma base (hg : g.Reg k) (hk : 3 * Jj ≤ k) :
    Lands g k false (.base g) where
  ok := Strip.base_ok hk hg
  fit := Strip.base_fit hg
  center := fun h0 => Strip.narrow_center hg (.base hg) h0

lemma skim (hg : g.Reg w) (hw : w + 8 ≤ k) (hk : 3 * Jj ≤ k) :
    Lands g k true g.skim := by
  have h := hg.mono (show w ≤ k by linarith)
  have hd := skim_dip hg hw
  refine ⟨Strip.narrow_ok hk h hd, Strip.narrow_fit h hd, fun h0 => ?_⟩
  simp only [Grid.skim, ↓reduceIte]
  zprice [Strip.narrow_center h hd h0]

lemma deep (hg : g.Reg (c 112)) :
    Lands g (s 486) true g.deep := by
  have h := hg.mono (show (c 112 : ℝ) ≤ s 486 by zprice [])
  have hd := deep_dip hg
  refine ⟨Strip.narrow_ok (by zprice []) h hd, Strip.narrow_fit h hd, fun h0 => ?_⟩
  simp only [Grid.deep, ↓reduceIte]
  zprice [Strip.narrow_center h hd h0, hg.lower 0]

end Lands

namespace Boat

lemma Port.berth (hv : v.Port plate ext p)
    (hm : ext ≤ mode) (h : Lands v.grid (c 114) mode strip) :
    v.Berth plate ext p (c 114) mode strip :=
  ⟨hv.toLight.span (by zprice []) hm h, le_rfl, by zprice []⟩

lemma refine_plan {g : Grid} {k k' : ℝ} {a b : Strip}
    (ha : (g.plan plate ext p a).Valid k) (hb : (g.plan plate mode p b).Valid k')
    (h : ∀ t, Price 0 (b.L t / a.L t)) :
    (g.plan plate mode p b).Refines (g.plan plate ext p a) :=
  Plan.refines_of_eq ha hb rfl rfl rfl h (.refl _)

section

variable [Box.MotionTheory]

public lemma Light.span_base (hv : v.Light w plate false p) (hk : w ≤ k) :
    v.Span plate false p k false (.base v.grid) :=
  hv.span hk le_rfl (.base (hv.reg.mono hk) (by zprice [hv.lower, hk]))

public lemma Light.span_skim (hv : v.Light w plate ext p) (hk : w + 8 ≤ k) :
    v.Span plate ext p k true v.grid.skim :=
  hv.span (by linarith) (Bool.le_true _) (.skim hv.reg hk (by zprice [hv.lower, hk]))

public lemma Port.base (hv : v.Port plate false p) :
    v.Berth plate false p (c 114) false (.base v.grid) :=
  ⟨hv.toLight.span_base (by zprice []), le_rfl, by zprice []⟩

public lemma Port.skim (hv : v.Port plate ext p) :
    v.Berth plate ext p (c 114) true v.grid.skim :=
  ⟨hv.toLight.span_skim (by zprice []), le_rfl, by zprice []⟩

public lemma Port.deep (hv : v.Port plate false p) :
    v.Berth plate false p (s 486) true v.grid.deep ∧
    (v.grid.plan plate true p v.grid.deep).Refines (v.grid.plan plate false p (.base v.grid)) ∧
    ∀ t : K, Price (s 450) (K.sin t) → Price (s 480) (v.grid.deep.L t) := by
  have hd := Lands.deep_dip hv.reg
  have h := hv.reg.mono (show (c 112 : ℝ) ≤ s 486 by zprice [])
  have hs := hv.toLight.span (by zprice []) (Bool.le_true _) (.deep hv.reg)
  refine ⟨⟨hs, by zprice [], by zprice []⟩, refine_plan hv.base.valid hs.valid
    (Strip.narrow_refines h hd), fun t ht => ?_⟩
  have le : |K.sin t| ≤ mon (s 449) := by zprice +sign [ht]
  have dip := Strip.narrow_dip h hd hv.primary t (by rw [hv.start, sub_zero]; zprice [ht])
  rw [hv.start, sub_zero, max_eq_right (sub_nonpos.mpr le), add_zero] at dip
  unfold Grid.deep
  zprice [dip]

end

/-! ## Sharing a strip between different occupancies -/

variable {g g' : Grid}

/-- Move occupied sites of `g` to occupied sites of `g'`.
Surviving geometry and primary role must match. -/
@[expose] public def Layout (g g' : Grid) : Prop :=
  ∀ i, g.u i ≠ 0 → ∃ j, (i = 0 ↔ j = 0) ∧ g.u i = g'.u j ∧ g.q i = g'.q j

lemma lands (l : Layout g g') (h : Lands g' k mode strip) : Lands g k mode strip where
  ok := h.ok
  fit := {
    center := fun {i} hi => by
      obtain ⟨j, _, u, q⟩ := l i hi
      rw [u, q]
      exact h.fit.center (u ▸ hi)
    ordinary := fun {i} hi hi0 => by
      obtain ⟨j, hj, u, q⟩ := l i hi
      rw [u, q]
      exact h.fit.ordinary (u ▸ hi) (mt hj.mpr hi0)
    primary := fun hi => by
      obtain ⟨j, hj, u, q⟩ := l 0 hi
      obtain rfl := hj.mp rfl
      rw [u, q]
      exact h.fit.primary (u ▸ hi) }
  center hi := by
    obtain ⟨j, hj, u, q⟩ := l 0 hi
    obtain rfl := hj.mp rfl
    rw [u, q]
    exact h.center (u ▸ hi)

public section

lemma Port.base_of [Box.MotionTheory] (hv : v.Port plate false p) (l : Layout v.grid g)
    (hg : g.Reg (c 112)) :
    v.Berth plate false p (c 114) false (.base g) :=
  hv.berth le_rfl (lands l (.base (hg.mono (by zprice [])) (by zprice [])))

lemma Port.skim_of [Box.MotionTheory] (hv : v.Port plate ext p) (l : Layout v.grid g)
    (hg : g.Reg (c 112)) :
    v.Berth plate ext p (c 114) true g.skim :=
  hv.berth (Bool.le_true _) (lands l (.skim hg (by zprice []) (by zprice [])))

/-! ## Moving cells -/

lemma Span.mono (h : v.Span plate ext p k mode strip) {k'} (hk : k ≤ k') :
    v.Span plate ext p k' mode strip :=
  ⟨h.ext, h.valid.mono hk⟩

lemma Span.recenter (h : v.Span plate ext p k mode strip)
    {f : K → K} (hf : Box.Step (Function.invFun f)) :
    v.Span plate ext p k mode (strip.recenter f) := by
  have old := h.valid
  refine ⟨h.ext, { old with strip := old.strip.recenter hf, fit := ?_ }⟩
  exact ⟨old.fit.center, old.fit.ordinary, old.fit.primary⟩

lemma Berth.recenter (h : v.Berth plate ext p k mode strip)
    {f : K → K} (hf : Box.Step (Function.invFun f)) :
    v.Berth plate ext p k mode (strip.recenter f) :=
  ⟨h.toSpan.recenter hf, h.min, h.max⟩

end

end Boat

namespace Grid

lemma skim_arc {g : K → Grid} (hg : GapArc g) :
    Strip.DipArc g (fun t => (g t).u 0 * mon 8) (fun _ => 0) where
  level _ := ((arc_iff.mp hg.arc).2.apply 0).mul (.const _)
  window _ := .const _
  rel_e _ _ ht := by
    rw [← sub_mul, mul_div_mul_right _ _ (mon_pos _).ne']
    exact hg.rel_u ht 0
  rel_w _ _ _ := by simp

variable [Box.MotionTheory]

public lemma skim_joint {X R : Type} [Reps X R] {U : Set X} {g : X → Grid}
    (h : Joint g U) (hg : ∀ x ∈ U, (g x).Reg w) :
    Strip.Joint (fun x => (g x).skim) U :=
  Strip.narrow_joint h ((h.u.comp (LiftsOn.id.pair (.const 0)) fun _ => id).mul (.const _))
    (.const _) (fun x hx => (hg x hx).mono (show w ≤ w + 8 by linarith))
    (fun x hx => Lands.skim_dip (hg x hx) le_rfl)

variable {g : K → Grid}

public lemma skim_slide (hk : w + 8 ≤ k) (h : ∀ t ∈ delta, (g t).Reg w) (hg : GapArc g)
    {f} (hf : Box.Follow g f) :
    Strip.Slide (fun t => (g t).skim.recenter (f t)) k f :=
  Strip.narrow_slide (fun t ht => (h t ht).mono (by linarith)) (fun t ht => Lands.skim_dip (h t ht) hk)
    hg (skim_arc hg) hf

public lemma skim_slide_id (hk : w + 8 ≤ k) (h : ∀ t ∈ delta, (g t).Reg w) (hg : GapArc g)
    (hq : ∀ t ∈ delta, ∀ i, (g 0).u i ≠ 0 → Price 28 (((g t).q i - (g 0).q i) / (g 0).u i)) :
    Strip.Slide (fun t => (g t).skim) k (fun _ => id) := by
  refine Strip.narrow_slide_id (fun t ht => (h t ht).mono (by linarith))
    (fun t ht => Lands.skim_dip (h t ht) hk) hg (skim_arc hg) ?_
  intro t ht i hi
  unfold Strip.level
  split
  · subst i
    zprice [hq t ht 0 hi]
  · exact (hq t ht i hi).mono (by norm_num)

end Grid

end

/-! ## Moving through a family of plans -/

section
namespace Boat

open ZoomCalc Echo

variable [Request] [Design] [Block] [Loom]

@[expose] public section

/-- Mark centers essentially fixed. -/
def Slow (V : K → Boat) : Prop :=
  ∀ t ∈ delta, Price (c 134) ((V t).grid.q - (V 0).grid.q)

def Step (V : K → Boat) (f : K → K → K) : Prop :=
  Box.Follow (fun t => (V t).grid) f ∨ (f = fun _ => id) ∧ Slow V

/-- Hub inputs arranged for the solver family calculus. -/
structure Stage {X R : Type} [Reps X R] (F : Family X) (V : X → Boat) : Prop where
  valid : F.Valid
  min : c 114 ≤ F.k
  max : F.k ≤ s 488
  grid (x) : (F.plan x).g = (V x).grid
  cold (x) : (F.plan x).heat = none
  port (x) : x ∈ F.dom → (V x).Port (F.plan x).c (F.plan x).ext (F.plan x).p
  joint : Joint V F.dom
  move {μ f} : F.paths μ f → Move (V ∘ μ)
  step {μ f} : F.paths μ f → Step (V ∘ μ) f

/-- Pathless family. -/
def still {X : Type} (k : ℝ) (P : X → Plan) (U : Set X) : Family X where
  k := k
  plan := P
  dom := U
  paths _ _ := False

end

variable {k : ℝ}

section
variable {X R : Type} [Reps X R] {V : X → Boat} {F : Family X}

public lemma Stage.plan_eq (h : Stage F V) (x) :
    (V x).grid.plan (F.plan x).c (F.plan x).ext (F.plan x).p (F.plan x).s = F.plan x := by
  rw [← h.grid]
  unfold Grid.plan
  rw [← h.cold x]

public lemma Stage.berth (h : Stage F V) {x} (hx : x ∈ F.dom) :
    (V x).Berth (F.plan x).c (F.plan x).ext (F.plan x).p F.k (F.plan x).ext (F.plan x).s :=
  ⟨⟨le_rfl, (h.plan_eq x).symm ▸ h.valid.plan x hx⟩, h.min, h.max⟩

variable {U : Set X} {plate : X → Tray} {e : X → Bool} {p : X → ℝ}

public lemma Joint.stage (h : Joint V U)
    (hv : ∀ x ∈ U, (V x).Port (plate x) (e x) (p x))
    {strip : X → Strip} (hmin : c 114 ≤ k) (hmax : k ≤ s 488)
    (hb : ∀ x ∈ U, (V x).Berth (plate x) (e x) (p x) k (e x) (strip x))
    (hs : Strip.Joint strip U) :
    Stage (still k (fun x => (V x).grid.plan (plate x) (e x) (p x) (strip x)) U) V where
  valid := ⟨show 10 * Jj ≤ k by zprice [hmin], fun x hx => (hb x hx).valid, hs,
    fun h => h.elim, fun h => h.elim⟩
  min := hmin
  max := hmax
  grid _ := rfl
  cold _ := rfl
  port := hv
  joint := h
  move h := h.elim
  step h := h.elim

variable [Box.MotionTheory]

public lemma Joint.stage_base (h : Joint V U)
    (hv : ∀ x ∈ U, (V x).Port (plate x) false (p x)) :
    Stage (still (c 114) (fun x =>
      (V x).grid.plan (plate x) false (p x) (.base (V x).grid)) U) V :=
  h.stage hv le_rfl (by zprice []) (fun x hx => (hv x hx).base)
    (Strip.base_joint h.grid (fun x hx => (hv x hx).reg))

public lemma Joint.stage_skim (h : Joint V U)
    (hv : ∀ x ∈ U, (V x).Port (plate x) true (p x)) :
    Stage (still (c 114) (fun x =>
      (V x).grid.plan (plate x) true (p x) (V x).grid.skim) U) V :=
  h.stage hv le_rfl (by zprice []) (fun x hx => (hv x hx).skim)
    (Grid.skim_joint h.grid (fun x hx => (hv x hx).reg))

end

variable {V : K → Boat}

public lemma Slow.ratio (hq : Slow V) (hv : (V 0).grid.Reg (c 112)) {t} (ht : t ∈ delta) (i) :
    Price 28 (((V t).grid.q i - (V 0).grid.q i) / (V 0).grid.u i) := by
  have := (hq t ht).apply i
  rw [Pi.sub_apply] at this
  zprice [this, hv.lower i]

variable {plate : Tray} {e : Bool} {p : ℝ} {strip : K → Strip} {f : K → K → K}

public lemma Move.stage (h : Move V)
    (hv : ∀ t ∈ delta, (V t).Port plate e p)
    (hb : ∀ t ∈ delta, (V t).Berth plate e p k e (strip t))
    (hf : Step V f) (hs : Strip.Slide strip k f) :
    Stage (Family.curve k (fun t => (V t).grid.plan plate e p (strip t)) f) (V ∘ Stick.val) where
  valid := Family.valid_curve.mpr ⟨fun t ht => (hb t ht).valid, hs⟩
  min := (hb 0 zero_mem_delta).min
  max := (hb 0 zero_mem_delta).max
  grid _ := rfl
  cold _ := rfl
  port _ := hv _
  joint := {
    grid :=
      ⟨Stick.liftsOn_delta (fun _ => id) (fun _ ht => (hv _ ht).reg.lifts_q.restrict _),
       Stick.liftsOn_delta (fun _ => id) (fun _ ht => (hv _ ht).reg.lifts_u.restrict _)⟩
    speed := (Stick.lifts _).restrict _
    x := Stick.liftsOn_delta (fun _ ht => ht.1) (fun _ ht =>
      (hv _ ht).tight.lifts.mono fun _ hx => hx.2) }
  move := by rintro _ _ ⟨rfl, rfl⟩; exact h
  step := by rintro _ _ ⟨rfl, rfl⟩; exact hf

variable [Box.MotionTheory]

public lemma Move.stage_base_id (h : Move V)
    (hv : ∀ t ∈ delta, (V t).Port plate false p) (hq : Slow V) :
    Stage (Family.curve (c 114)
      (fun t => (V t).grid.plan plate false p (.base (V t).grid)) (fun _ => id))
      (V ∘ Stick.val) := by
  refine h.stage hv (fun t ht => (hv t ht).base) (.inr ⟨rfl, hq⟩) ?_
  exact Strip.base_slide_id (fun t ht => (hv t ht).reg.mono (by zprice [])) h.grid
    (fun _ ht i _ => (hq.ratio (hv _ zero_mem_delta).reg ht i).mono (by norm_num))

public lemma Move.stage_skim_id (h : Move V)
    (hv : ∀ t ∈ delta, (V t).Port plate true p) (hq : Slow V) :
    Stage (Family.curve (c 114)
      (fun t => (V t).grid.plan plate true p (V t).grid.skim) (fun _ => id))
      (V ∘ Stick.val) := by
  refine h.stage hv (fun t ht => (hv t ht).skim) (.inr ⟨rfl, hq⟩) ?_
  exact Grid.skim_slide_id (by zprice []) (fun t ht => (hv t ht).reg) h.grid
    (fun _ ht i _ => hq.ratio (hv _ zero_mem_delta).reg ht i)

variable [Box.StepTheory]

public lemma Move.stage_base (h : Move V)
    (hv : ∀ t ∈ delta, (V t).Port plate false p) (hf : Box.Follow (fun t => (V t).grid) f) :
    Stage (Family.curve (c 114)
      (fun t => (V t).grid.plan plate false p ((Strip.base (V t).grid).recenter (f t))) f)
      (V ∘ Stick.val) :=
  h.stage hv (fun t ht => (hv t ht).base.recenter (hf.step.ok ht).inv) (.inl hf)
    (Strip.base_slide (fun t ht => (hv t ht).reg.mono (by zprice [])) h.grid hf)

public lemma Move.stage_skim (h : Move V)
    (hv : ∀ t ∈ delta, (V t).Port plate true p) (hf : Box.Follow (fun t => (V t).grid) f) :
    Stage (Family.curve (c 114)
      (fun t => (V t).grid.plan plate true p ((V t).grid.skim.recenter (f t))) f)
      (V ∘ Stick.val) :=
  h.stage hv (fun t ht => (hv t ht).skim.recenter (hf.step.ok ht).inv) (.inl hf)
    (Grid.skim_slide (by zprice []) (fun t ht => (hv t ht).reg) h.grid hf)

end Boat
end

/-! ## Compatibility and paths -/

namespace Boat

open ZoomCalc Echo

public section

variable [Request] [Design] [Block] [Loom]

theorem arc_speed_add {x y : K → Speed} (hx : Arc x) (hy : Arc y) :
    Arc (fun t => x t + y t) := by
  rw [Speed.arc_iff] at *
  exact ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, fun i => (hx.2.2 i).add (hy.2.2 i)⟩

theorem arc_speed_smul {a : K → K} {x : K → Speed} (ha : Arc a) (hx : Arc x) :
    Arc (fun t => a t • x t) := by
  rw [Speed.arc_iff] at *
  exact ⟨ha.smul hx.1, ha.smul hx.2.1, fun i => ha.smul (hx.2.2 i)⟩

variable [FitTheory]
variable {v w : Boat} {plate : Tray} {e e' : Bool} {p k r : ℝ}

theorem Light.extend (h : v.Light k plate e p) (he : e ≤ e') :
    v.Light k plate e' p :=
  { h with toMatchGrid := h.toMatchGrid.extend he }

theorem Port.extend (h : v.Port plate e p) (he : e ≤ e') :
    v.Port plate e' p :=
  { h with toLight := h.toLight.extend he }

theorem Port.exists_move (hv : v.Port plate e p) (hw : w.Port plate e p)
    (hr : c 136 ≤ r) (hn : v.Near w r) :
    ∃ V : K → Boat, V 0 = v ∧ V (mon (r - c 135)) = w ∧
      Move V ∧ Slow V ∧ ∀ t ∈ delta, (V t).Port plate e p := by
  obtain ⟨G, v0, w1, ha, hG⟩ := hv.reg.exists_gapArc hw.reg hv.lower
    (s := c 135) (by zprice []) (by zprice [hr]) hn.q hn.u
  let a := fun t => t * (mon (r - c 135))⁻¹
  let V := fun t => Boat.mk (G t) (v.speed + a t • (w.speed - v.speed))
    (v.x + a t • (w.x - v.x))
  have h : Arc a := Arc.id.mul (.const _)
  refine ⟨V, by simp [V, a, v0], by simp [V, a, w1, (mon_pos _).ne'],
    ⟨ha, ?_, ?_⟩, ?_, ?_⟩
  · exact arc_speed_add (.const _) (arc_speed_smul h (.const _))
  · exact (Arc.const _).gadd (h.gsmul (.const _))
  · intro t ht
    change Price (c 134) ((G t).q - (G 0).q)
    rw [v0]
    exact (hG t ht).2.1.mono (by zprice [])
  intro t ht
  have hp : Price (c 135 - r) (a t) := by unfold a; zprice [mem_delta.mp ht]
  have z := ha.zero_iff ht
  rw [v0] at z
  refine ⟨⟨⟨hv.tier, fun i hi => hv.valid i (mt (z i).mpr hi), ?_,
    hv.tight.add ((hw.tight.sub hv.tight).smul (a t))⟩,
    hv.lower, (hG t ht).1, hv.x_price.add ((hp.smul hn.x.sub_symm).mono (by zprice [])),
    hv.speed_price.add ((hp.smul hn.speed.sub_symm).mono (by zprice []))⟩,
    mt (z _).mp hv.primary,
    ((hG t ht).2.2.2 0 (hv.start.trans hw.start.symm)).trans hv.start⟩
  intro i hi
  have hiv := (z i).mp hi
  have hiw := (hv.reg.u_eq_zero_iff hw.reg (by zprice [hr]) hn.u i).mp hiv
  simp [V, hv.absent i hiv, hw.absent i hiw]

end

end Boat

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
