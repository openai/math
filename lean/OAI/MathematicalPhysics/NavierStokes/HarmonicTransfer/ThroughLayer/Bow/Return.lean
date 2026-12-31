module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportOnTiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Bow.Inertia
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MajorantIntegralBudgets

/-!
# Rolling the end-solver drive

A common retarded integral on two segments. First compose the long spin
operator with an extra startup fade to make the integrals agree (even
for sources that needn't vanish in the overlap region). Then the geometry
of rays gives our required bounds and local inversion; finally add patching
and cutoff tools used in the Picard solver.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer.Bow

open Analysis.AsymptoticField Set
open scoped FastPack
variable [Scale]

/-! ## Common-start roll -/

section
open HarmonicTransfer.Frame

def ramp (u : 𝓡) := Segment.pre.win.fade u * Segment.full.win.fade u

theorem ramp_one {u : 𝓡} (hu : ¬ Overlap u) : ramp u = 1 := by
  have e (s : Segment) : s.win.fade u = 1 := s.win.fade_one (s.pad_over hu)
  rw [ramp, e, e, one_mul]

def other : Segment → Segment
  | .pre => .full
  | .full => .pre

private lemma ramp_eq (s : Segment) (u : 𝓡) :
    ramp u = s.win.fade u * (other s).win.fade u := by
  cases s
  · rfl
  · exact mul_comm _ _

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]

def delay (s : Segment) (b : Tile X) : TrigonometricField b :=
  TrigonometricField.build b fun x => (other s).win.fade (t x)

/-- Retarded integral with common fade. -/
def roll (s : Segment) (v : X → 𝓡) {b : Tile X} : TrigonometricField b →L[𝓒] TrigonometricField b :=
  (s.win.spin v).comp (ContinuousLinearMap.mul 𝓒 _ (delay s b))

variable {s : Segment} {v : X → 𝓡} {b : Tile X}

private lemma delay_jet [ModelVectorSpace X X₀]
    [FiniteDimensional 𝓡 X] (s : Segment) (x : X) {D : Set X}
    (k : ∀ d ∈ D, ‖t d‖ ≤ ‖Dawn‖) :
    JetBound D (fun x => ((other s).win.fade (t x) : 𝓒)) x 1 := by
  have e := (other s).win.jet_fade (t x)
  rw [Segment.length] at e
  exact (e.comp_linear t (fun _ => k _)).ofReal

section
variable (h : s.win.SpinOK b v) {x : X}
include h

private theorem delay_eq :
    ∀ x ∈ b.dom, delay s b x = ((other s).win.fade (t x) : 𝓒) := by
  let := b.model; let := b.finite
  have e := h.cap
  rw [Segment.length] at e
  exact fun x => TrigonometricField.build_apply (a := b)
    ⟨((other s).win.regular_fade.after (RegularOn.id.clm t)).ofReal, 1, fun x _ => delay_jet _ x e⟩

private theorem rhs (f : TrigonometricField b) (hx : x ∈ b.dom) :
    s.win.fade (t x) • ((delay s b) * f) x = ramp (t x) • f x := by
  rw [TrigonometricField.mul_apply, delay_eq h _ hx, ramp_eq s, mul_smul, ← Algebra.smul_def]

theorem roll_apply (f : TrigonometricField b) (hx : x ∈ b.dom) :
    roll s v f x = intervalIntegral FocusingFixedPoint.start (t x)
      (fun u => ramp u • f (path v x u)) := by
  change s.win.spin v (delay s b * f) x = _
  rw [h.spin_apply _ hx, ← s.lo]
  refine intervalIntegral_congr fun u hu => ?_
  simpa only [t_path] using rhs h f (h.path_mem hx (h.segment hx hu))

theorem roll_deriv (f : TrigonometricField b) (hx : x ∈ b.dom) :
    TrigonometricField.dt (roll s v f) x +
      v x • TrigonometricField.dz (roll s v f) x = ramp (t x) • f x :=
  (h.duhamel _ hx).trans (rhs h f hx)

theorem roll_jet {f : TrigonometricField b} {D : Set X} {m : 𝓡 → ℝ} {n}
    (hx : x ∈ b.dom) (hD : 0 ∈ D)
    (ht : ∀ d ∈ D, ‖t d‖ ≤ ‖Dawn‖) (hb : Budget FocusingFixedPoint.start (t x) m n)
    (hf : ∀ u ∈ uIcc FocusingFixedPoint.start (t x), ∃ D' : Set X,
      (∀ d ∈ D', ‖t d‖ ≤ ‖Dawn‖) ∧ JetBound D' f (path v x u) (m u) ∧
      PositiveOrderJetBound D (fun y => drift (u - t x) (v y) y) x D') :
    JetBound D (roll s v f) x n := by
  let := b.model; let := b.finite
  rw [← s.lo] at hf hb
  rw [← s.length] at ht
  refine h.jet (f := delay s b * f) hx hD ht hb (fun u hu => ?_)
  obtain ⟨D', hD', hg, hm⟩ := hf u hu
  have he : JetBound D' (delay s b) (path v x u) 1 :=
    (delay_jet s _ hD').congr (Filter.eventually_of_mem
      (b.isOpen.mem_nhds (h.path_mem hx (h.segment hx hu))) (fun y hy => delay_eq h y hy))
  exact ((he.mul hg).mono (one_mul _).le).comp
    (f := fun y => drift (u - t x) (v y) y) (x := x) hm

theorem roll_real {f : TrigonometricField b} (k : star f = f) : star (roll s v f) = roll s v f := by
  have hd : star (delay s b) = delay s b := by
    ext x hx
    rw [TrigonometricField.star_apply, delay_eq h _ hx, star_ofReal]
  change star (s.win.spin v (delay s b * f)) = s.win.spin v (delay s b * f)
  rw [h.star_spin, star_mul', hd, k]

private theorem roll_move {f g : TrigonometricField b} {w : X}
    (ht : t w = 0) (hv : ∀ x, v (x + w) = v x)
    (hx : x ∈ b.dom) (hw : x + w ∈ b.dom)
    (k : ∀ y ∈ b.dom, y + w ∈ b.dom → f (y + w) = g y) :
    roll s v f (x + w) = roll s v g x := by
  have ht' : t (x + w) = t x := by rw [map_add, ht, add_zero]
  rw [roll_apply h _ hw, roll_apply h _ hx, ht', ← s.lo]
  refine intervalIntegral_congr fun u hu => ?_
  have hr := h.segment hx hu
  have eq : path v (x + w) u = path v x u + w := by
    unfold path
    rw [hv, ht']
    unfold drift
    abel
  rw [eq, k _ (h.path_mem hx hr) (eq ▸ h.path_mem hw hr)]

private theorem roll_trig {w : X} {f : TrigonometricField b} (ht : t w = 0)
    (hv : ∀ (x : X) (u : 𝓡), v (x + u • w) = v x)
    (k : TrigonometricField.Trig w f) : TrigonometricField.Trig w (roll s v f) := by
  refine k.mapL _ ?_
  intro g j hg x hx u hu
  rw [← smul_eq_mul, ← TrigonometricField.smul_apply, ← map_smul]
  exact roll_move h (by simp [ht]) (fun _ => hv _ u) hx hu (fun y hy => hg y hy u)

/-- Local reproduction. -/
theorem roll_back {z : Set X}
    (hz : z ⊆ b.dom) (back : ∀ x ∈ z, ∀ u ∈ uIcc FocusingFixedPoint.start (t x), path v x u ∈ z)
    {f g : TrigonometricField b}
    (hl : ∀ x ∈ z, t x = FocusingFixedPoint.start → g x = 0)
    (eq : ∀ x ∈ z, TrigonometricField.dt g x + v x • TrigonometricField.dz g x = ramp (t x) • f x)
    (hx : x ∈ z) :
    roll s v f x = g x := by
  let := b.model; let := b.finite
  have hn : NearlyInternalOn (fun u => g (path v x u)) (uIcc FocusingFixedPoint.start (t x)) :=
    (g.reg.comp (f := path v x) (by unfold path drift; fun_prop)
      (fun _ hu => hz (back x hx _ hu))).ni
  rw [roll_apply h _ (hz hx), intervalIntegral_eq_sub hn, path_here, hl _ (back x hx _ left_mem_uIcc)
    (t_path ..), sub_zero]
  intro u hu
  have d := h.stream g (hz hx) (h.segment (hz hx) (by rwa [s.lo]))
  rw [eq _ (back x hx u hu), t_path] at d
  exact d.hasDerivWithinAt

end

theorem roll_chord [EmissionCurve] {a : Segment → Tile X} [Double a] {w : X}
    (h : ∀ s : Segment, s.win.SpinOK (a s) v)
    (ht : t w = 0) (hz : ∀ x, v (x + EmissionCurve.per • ez) = v x)
    (hv : ∀ (x : X) (u : 𝓡), v (x + u • w) = v x)
    {f : ∀ s, TrigonometricField (a s)} (k : Chord w f) :
    Chord w (fun s => roll s v (f s)) where
  trig s := roll_trig (h s) ht hv (k.trig s)
  real s := roll_real (h s) (k.real s)
  periodic s _ hx hw := roll_move (h s) (by simp) hz hx hw fun _ hy => k.periodic s hy
  sync x hx he := by
    rw [roll_apply (h _) _ (Double.pre hx he), roll_apply (h _) _ hx]
    refine intervalIntegral_congr fun u hu => ?_
    have hue : Early u :=
      (le_max_iff.mp hu.2).elim Overlap.start.early.mono he.mono
    rw [k.sync]
    · exact (h _).path_mem hx ((h _).segment hx (by rwa [Segment.lo]))
    · rwa [t_path]

end

/-!
## Roll geometry

Through either segment, the full backward rays used by our solver
have axial shifts within the buffer. Temporal weight does not
decrease and radial weight stays fixed; rates only get cheaper.
-/

open FiberEquations
open scoped FastEnds
-- Maintain a common background.
variable [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

variable {s : Segment}

local notation "G#" => reel s
local notation "P#" => s.page

section
open Segment

/-- Reachable looking backwards. -/
structure Back (s : Segment) (x y : Face) : Prop where
  mem : y ∈ s.flimsy.dom
  time : y.1.1 ∈ uIcc FocusingFixedPoint.start x.1.1
  ax : ‖y.1.2 - x.1.2‖ ≤ buffer

namespace Back
variable {x y : Face}

section

omit [Layout] [LayoutBounds]

private theorem compare (h : Back s x y) (hx : x ∈ s.flimsy.dom) :
    tide x ≤ tide y ∧
      s.tFreq y.1.1 ≤ s.tFreq x.1.1 ∧
      s.farFreq y.1.1 y.1.2 ≤ s.farFreq x.1.1 x.1.2 := by
  have ax := hx.1.1
  have ay := h.mem.1.1
  rcases le_max_iff.mp h.time.2 with hle | hle
  · have f : s.Focusing y.1.1 := Or.inr (Overlap.start.early.mono hle)
    have e : ‖y.1.1‖ = ‖Dawn‖ := by
      refine le_antisymm (norm_le ay) ?_
      have := norm_mono (show 0 ≤ -FocusingFixedPoint.start by
        rw [FocusingFixedPoint.start, neg_neg]; exact mul_nonneg (by norm_num) dawn_pos.le)
        (neg_le_neg hle)
      rwa [FocusingFixedPoint.start, neg_neg, norm_mul, norm_ofNat_col, one_mul, norm_neg] at this
    rw [f.time, f.far, show tide y = _ from floor_focus ay f, e, max_eq_left (by trop [])]
    exact ⟨floor_le ax, t_lo ax, far_lo ax⟩
  · refine ⟨floor_back ax hle, t_back ax ay hle, ?_⟩
    rw [far_shift ay _ h.ax]
    · exact far_earlier ax ay hle
    · simp [(t_pos ay).le]

theorem tide_le (h : Back s x y) (hx : x ∈ s.flimsy.dom) : tide x ≤ tide y :=
  (h.compare hx).1

theorem dir_mono (h : Back s x y) (hx : x ∈ s.flimsy.dom) (g : Grade) :
    g.dir s x ⊆ g.dir s y := by
  obtain ⟨a, b, c⟩ := h.compare hx
  have e := h.mem.1.1
  cases g
  · exact fun _ k => ⟨k.1.trans (inv_anti₀ (t_pos e) b),
      k.2.1.trans (inv_anti₀ (far_pos e) c), k.2.2⟩
  · have b : coarseTime y.1.1 ≤ coarseTime x.1.1 := min_le_min le_rfl
      (div_le_div_of_nonneg_left (by trop []) floor_pos a)
    exact fun _ k => ⟨k.1.trans (inv_anti₀ coarse_pos b),
      k.2.1.trans (inv_anti₀ coarse_pos b), k.2.2⟩
  · exact Subset.refl _

end

end Back

open EmissionCurve in
omit [Layout] [LayoutBounds] in
theorem radius_shift {x y : Face} (h : ‖y.1.2 - x.1.2‖ ≤ buffer) :
    rad y = rad x :=
  (chord_stable regular_r isOpen_univ (fun _ _ => trivial) fun _ _ _ hb _ hr =>
    (jet_r _).dirDerivWithin_lt hb (.ball_one ((div_le_one hb).mpr hr) (h.trans_lt (by trop [])))).1

/-- Patch closed under the required backward look. -/
structure Pool (s : Segment) (z : Set Face) : Prop where
  patch : s.page.Patch z
  back {x y} : Back s x y → x ∈ z → y ∈ z

namespace Pin

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem dt_bound (p : Pin s) : ∀ d ∈ p.dir, ‖Frame.t d‖ ≤ ‖Dawn‖ :=
  fun _ h => (s.far_in_seam p.hx (p.far h)).1.trans (by trop [])

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem axle (p : Pin s) (d : Face) (hd : d ∈ p.dir) (r : 𝓡)
    (hr : ‖r‖ ≤ ‖physK‖⁻¹) :
    d + r • Frame.ez ∈ p.dir := by
  obtain ⟨⟨t, x⟩, a⟩ := d
  change ((t + r * 0, x + r * 1), a + r * 0) ∈ _
  rw [mul_zero, add_zero, add_zero, mul_one]
  have hy := p.cap ((s.flimsy_cap (x := ((0, r), 0))).mpr
    ⟨by trop [], hr, by trop []⟩)
  unfold dir at *
  generalize p.grade = g at *
  cases g
  · exact ⟨hd.1, um_add hd.2.1 hy.2.1, hd.2.2⟩
  · exact ⟨hd.1, um_add hd.2.1 hy.2.1, hd.2.2⟩
  · exact ⟨⟨hd.1.1, ⟨um_add hd.1.2.width hr⟩⟩, hd.2⟩

end Pin

open HarmonicTransfer.Frame

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem wheel (s : Segment) : s.win.SpinBase s.flimsy (‖physK‖⁻¹) := by
  let p : Pin s := ⟨_, (Classical.choose_spec s.flimsy.nonempty), .fast⟩
  refine ⟨fun _ h => h.1.1, ?_, ?_, ?_⟩
  · rw [s.length]
    exact p.dt_bound
  · intro x v _ u hu
    refine s.flimsy_mem.mpr ?_
    change t (drift (u - t x) v x) ∈ _
    rwa [t_drift, add_sub_cancel]
  · exact p.axle

abbrev still (_ : Face) : 𝓡 := 0

def speed (b i) (x : Lane) := (Itin.lab b i).v x.2

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] in
private theorem speed_jet (b i) (q) (hq : q ∈ qBand.dom) :
    JetBound {d | ‖d‖ ≤ 1} (Itin.lab b i).v q ‖P‖ :=
  ((Itin.lab b i).jet q hq).mono (max_le (by trop []) ((Itin.lab b i).speed q hq))

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem wheel_base (s : Segment) : s.win.SpinOK s.flimsy still :=
  (wheel s).const 0

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem wheel_lane (s : Segment) (b i) : s.win.SpinOK s.flimsy.qSlab (speed b i) :=
  (wheel s).qSlab (Itin.lab b i).reg (speed_jet b i) (by
    rw [s.length]
    change ‖ns (-0.002)‖ * _ * _ ≤ _
    trop [])

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem base_path {x : Face} (hx : x ∈ s.flimsy.dom)
    {u} (hu : u ∈ uIcc FocusingFixedPoint.start (t x)) :
    Back s x (path still x u) := by
  have h := wheel_base s
  refine ⟨h.path_mem hx (h.segment hx (by rwa [s.lo])), ?_, ?_⟩
  · change t (path still x u) ∈ _
    rwa [t_path]
  · simp only [path, still, drift_prod, drift_base, mul_zero, add_zero, sub_self, norm_zero]
    trop []

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem dur {x : Face} (hx : x ∈ s.flimsy.dom) {u} (hu : u ∈ uIcc FocusingFixedPoint.start (t x)) :
    ‖u - t x‖ ≤ ‖Dawn‖ := by
  rw [← s.length]
  exact s.win.norm_sub_le ((wheel_base s).segment hx (by rwa [s.lo])) hx.1.1

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem lane_path (b i) {x : Lane} (hx : x ∈ s.flimsy.qSlab.dom)
    {u} (hu : u ∈ uIcc FocusingFixedPoint.start (t x)) :
    path (speed b i) x u ∈ s.flimsy.qSlab.dom ∧
    Back s x.1.1 (path (speed b i) x u).1.1 := by
  have h := wheel_lane s b i
  have k := h.path_mem hx (h.segment hx (by rwa [s.lo]) : u ∈ _)
  refine ⟨k, k.1.1, ?_, ?_⟩
  · change t (path _ x u) ∈ _
    rwa [t_path]
  · simp only [path, drift_prod, drift_base, add_sub_cancel_left, norm_mul]
    have d : ‖u - t x‖ ≤ ‖Dawn‖ := dur hx.1.1 hu
    have v : ‖speed b i x‖ ≤ ‖P‖ := (Itin.lab b i).speed _ hx.2
    trop [d, v]

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem speed_map (p : Pin s) (b i) (y : 𝓡) {q} (hq : q ∈ qBand.dom)
    {d} (hd : ‖d‖ ≤ ‖Dawn‖) :
    PositiveOrderJetBound p.laneDir (fun x => drift d (speed b i x) x) ((p.x, y), q) p.laneDir := by
  -- As for cap jets in SpinBase.qSlab.
  let l := CellCap.radius s.flimsy
  have e := (speed_jet b i _ hq).map.shrink_ball
    (show 0 < l from s.flimsy.qBand.radius_pos) s.flimsy.qBand.radius_lt.le
  rw [mul_one] at e
  have nn : 0 ≤ l * ‖P‖ := mul_nonneg s.flimsy.qBand.radius_pos.le (norm_nonneg _)
  have h0 := p.lane p.zero
  unfold speed
  refine Span.drift_map h0 ?_ ((e.toOffset nn).comp ((PositiveOrderJetBound.id h0 subset_rfl).snd))
  rintro ⟨⟨x, j⟩, k⟩ h r hr
  change ((x + r • ez, j + r • 0), k + r • 0) ∈ _
  rw [smul_zero, add_zero, add_zero]
  refine ⟨⟨p.axle _ h.1.1 _ (hr.trans ?_), h.1.2⟩, h.2⟩
  change ‖d‖ * (‖ns (-0.002)‖ * _) ≤ _
  trop [hd]

end

/-!
## Returning from drives to states

Integration budget at either of the slow grades.
The drive will usually vanish in a pool through the overlap;
then the evolution derivative recovers the drive exactly there
(and everywhere later in that pool). We can also run this
argument in reverse to identify the result of integration locally.
-/

section
open HarmonicTransfer.Frame

abbrev ret₀ : s.Ground →L[𝓒] s.Ground := roll s still

abbrev retL (f : s.Bulk) : s.Bulk := fun b i => roll s (speed b i) (f b i)

/-- State return: velocity-zero on base, straight axial speeds on lanes. -/
def ret (f : State s) := f.via ret₀ retL

variable {p : Pin s} {A : ℝ}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem budget (u) (ha : 0 ≤ A) :
    Budget FocusingFixedPoint.start u (fun t => A / Segment.floorTime t) A :=
  Budget.decay 0 ‖emissionTimescale‖ (by trop []) ha (fun t _ => by
    rw [sub_zero, max_comm]
    exact (mul_div_cancel₀ _ Segment.floor_pos.ne').le)

omit [Layout] [LayoutBounds] in
/-- Bound after roll, given source budget `A` with one extra power
of inverse time. -/
theorem pay_base {f : s.Ground}
    (h : ∀ q : Pin s, q.grade = p.grade → Back s p.x q.x →
      Bill q f (A / tide q.x))
    (ha : 0 ≤ A) : Bill p (ret₀ f) A := by
  refine roll_jet (wheel_base _) p.hx p.zero p.dt_bound (budget _ ha) ?_
  intro u hu
  have k := base_path p.hx hu
  let q : Pin s := ⟨_, k.mem, p.grade⟩
  refine ⟨q.dir, q.dt_bound, ?_, ?_⟩
  · have e : tide q.x = Segment.floorTime u :=
      congrArg Segment.floorTime (t_path still p.x u)
    rw [← e]
    exact (h q rfl k).jet
  · unfold drift still
    exact ((PositiveOrderJetBound.id q.zero (k.dir_mono p.hx p.grade)).add_const _).add_const _

theorem pay_lane {f : s.Bulk}
    (h : ∀ q : Pin s, q.grade = p.grade → Back s p.x q.x →
      Bill q f (A / tide q.x))
    (ha : 0 ≤ A) : Bill p (retL f) A := by
  intro b i y hy w hw
  have hx : ((p.x, y), w) ∈ s.flimsy.qSlab.dom := ⟨⟨p.hx, hy⟩, hw⟩
  refine roll_jet (wheel_lane _ b i) hx (p.lane p.zero) (fun _ hd => p.dt_bound _ hd.1.1)
    (budget _ ha) ?_
  intro u hu
  obtain ⟨m, k⟩ := lane_path b i hx hu
  let q : Pin s := ⟨_, k.mem, p.grade⟩
  refine ⟨q.laneDir, fun _ hd => q.dt_bound _ hd.1.1, ?_, ?_⟩
  · have e : tide q.x = Segment.floorTime u :=
      congrArg Segment.floorTime (t_path (speed b i) ((p.x, y), w) u)
    rw [← e]
    exact (h q rfl k).lane b i m.1.2 m.2
  · refine (speed_map p b i y hw (dur p.hx hu)).mono ?_
    exact prod_mono (prod_mono (k.dir_mono p.hx p.grade) (Subset.refl _)) (Subset.refl _)

/-- Drive budget propagation. -/
theorem pay_ret {f : State s} {g : Grade} (hg : g.Slow) (ha : 0 ≤ A)
    (h : ∀ p : Pin s, p.grade = g → Fits p f (A / p.time)) :
    Occupies g (ret f) A := by
  intro p hp
  have t {q : Pin s} (hq : q.grade = p.grade) : q.time = tide q.x :=
    Pin.slow_time ((hq.trans hp).symm ▸ hg)
  have le {q : Pin s} (hq : q.grade = p.grade) (b : Back s p.x q.x) : p.time ≤ q.time := by
    rw [t hq, t (q := p) rfl]
    exact b.tide_le p.hx
  refine ⟨pay_base ?_ ?_, pay_lane ?_ ?_, pay_lane ?_ ?_, pay_lane ?_ ?_, pay_lane ?_ ?_,
    pay_lane ?_ ?_⟩
  all_goals try exact mul_nonneg ha (by trop [p.facts])
  all_goals intro q hq b; rw [← t hq]; have k := h q (hq.trans hp)
  · rw [← div_mul_eq_mul_div]; exact k.H
  · rw [← div_mul_eq_mul_div]
    exact k.w.mono (mul_le_mul_of_nonneg_left (by trop [le hq b, p.facts, q.facts])
      (div_nonneg ha (by trop [q.facts])))
  · rw [← div_mul_eq_mul_div, ← show q.rad = p.rad from radius_shift b.ax]
    exact k.ell.mono (mul_le_mul_of_nonneg_left (by trop [le hq b, p.facts, q.facts])
      (div_nonneg ha (by trop [q.facts])))
  · rw [← div_mul_eq_mul_div]; exact k.m
  · rw [← div_mul_eq_mul_div]; exact k.X
  · rw [← div_mul_eq_mul_div]; exact k.A

variable {z : Set Face}

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem layer_iff {f g : s.Bulk} :
    P#.Layer z f g ↔
    ∀ x ∈ z, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
      f b i ((x, y), q) = g b i ((x, y), q) := Iff.rfl

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem base_iff {f g : s.Ground} :
    P#.Base z f g ↔ EqOn f g z := Iff.rfl

omit [Params] [FarApart] [EmissionCurve.Props] in
theorem along_eq {x} (hx : x ∈ s.flimsy.qSlab.dom) (b i) (f : s.Bulk) :
    G#.along P# f b i x =
      TrigonometricField.dt (f b i) x + speed b i x • TrigonometricField.dz (f b i) x := by
  change _ + G#.free b i x * _ = _
  rw [show G#.free b i x = (speed b i x : 𝓒) from s.cruise_apply b i hx, ← Algebra.smul_def]
  rfl

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem ramped {u} {c : 𝓒} (h : Overlap u → c = 0) : ramp u • c = c := by
  by_cases ho : Overlap u
  · rw [h ho, smul_zero]
  · rw [ramp_one ho, one_smul]

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem ret_base_deriv {f : s.Ground} (hz : z ⊆ P#.dom) (hf : P#.Base (z ∩ s.overlap) f 0) :
    P#.Base z (P#.dt (ret₀ f)) f := by
  refine base_iff.mpr fun x hx => ?_
  have d := roll_deriv (wheel_base _) f (hz hx)
  rw [show still _ = 0 from rfl, zero_smul, add_zero] at d
  exact d.trans (ramped (fun e => hf x ⟨hx, hz hx, e⟩))

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem ret_base_back {f g : s.Ground} (hz : Pool s z)
    (hf : P#.Base (z ∩ s.overlap) f 0) (hg : P#.Base (z ∩ s.overlap) g 0)
    (eq : P#.Base z (P#.dt g) f) :
    P#.Base z (ret₀ f) g := by
  refine base_iff.mpr fun x hx => ?_
  have k := hz.patch.sub
  refine roll_back (wheel_base _) k (fun x hd _ hu =>
    hz.back (base_path (k hd) hu) hd) ?_ ?_ hx
  · exact fun y hy ey => hg y ⟨hy, k hy, show Overlap (t y) from ey.symm ▸ Overlap.start⟩
  · intro y hy
    rw [show still _ = 0 from rfl, zero_smul, add_zero, ramped]
    · exact eq y hy
    · exact fun e => hf y ⟨hy, k hy, e⟩

section

omit [Params] [FarApart] [EmissionCurve.Props]

private theorem ret_lane_deriv {f : s.Bulk} (hz : z ⊆ P#.dom) (hf : P#.Layer (z ∩ s.overlap) f 0) :
    P#.Layer z (G#.along P# (retL f)) f := by
  refine layer_iff.mpr fun x hx b i y hy q hq => ?_
  have hd : ((x, y), q) ∈ s.flimsy.qSlab.dom := ⟨⟨hz hx, hy⟩, hq⟩
  rw [along_eq hd]
  exact (roll_deriv (wheel_lane _ b i) (f b i) hd).trans
    (ramped (fun e => layer_iff.mp hf x ⟨hx, hz hx, e⟩ b i y hy q hq))

private theorem ret_lane_back {f g : s.Bulk} (hz : Pool s z)
    (hf : P#.Layer (z ∩ s.overlap) f 0) (hg : P#.Layer (z ∩ s.overlap) g 0)
    (eq : P#.Layer z (G#.along P# g) f) :
    P#.Layer z (retL f) g := by
  refine layer_iff.mpr fun x hx b i y hy q hq => ?_
  let W := {p ∈ s.flimsy.qSlab.dom | p.1.1 ∈ z}
  have hd : ((x, y), q) ∈ W := ⟨⟨⟨hz.patch.sub hx, hy⟩, hq⟩, hx⟩
  refine roll_back (wheel_lane _ b i) (z := W) (fun _ => And.left) ?_ ?_ ?_ hd
  · intro p hp u hu
    obtain ⟨h, k⟩ := lane_path b i hp.1 hu
    exact ⟨h, hz.back k hp.2⟩
  · intro p hp e
    exact layer_iff.mp hg _ ⟨hp.2, hp.1.1.1, show Overlap (t p) from
      e.symm ▸ Overlap.start⟩ b i _ hp.1.1.2 _ hp.1.2
  · intro p hp
    rw [← along_eq hp.1, ramped]
    · exact layer_iff.mp eq _ hp.2 b i _ hp.1.1.2 _ hp.1.2
    · exact fun e => layer_iff.mp hf _ ⟨hp.2, hp.1.1.1, e⟩ b i _ hp.1.1.2 _ hp.1.2

theorem ret_deriv {f : State s} (hz : z ⊆ P#.dom)
    (hf : P#.SpoolEq (z ∩ s.overlap) f 0) :
    P#.SpoolEq z (G#.flow P# (ret f)) f := by
  unfold Reel.flow ret
  with_reducible_and_instances exact ⟨ret_base_deriv hz hf.H, ret_lane_deriv hz hf.w,
    ret_lane_deriv hz hf.ell,
    ret_lane_deriv hz hf.m, ret_lane_deriv hz hf.X, ret_lane_deriv hz hf.A⟩

theorem ret_back {f g : State s} (hz : Pool s z)
    (hf : P#.SpoolEq (z ∩ s.overlap) f 0) (hg : P#.SpoolEq (z ∩ s.overlap) g 0)
    (eq : P#.SpoolEq z (G#.flow P# g) f) :
    P#.SpoolEq z (ret f) g :=
  ⟨ret_base_back hz hf.H hg.H eq.H, ret_lane_back hz hf.w hg.w eq.w,
   ret_lane_back hz hf.ell hg.ell eq.ell, ret_lane_back hz hf.m hg.m eq.m,
   ret_lane_back hz hf.X hg.X eq.X, ret_lane_back hz hf.A hg.A eq.A⟩

end

end

/-!
## Cutoffs and patches

Two periodic masks in the solver: one for the artificial evolution
and one for emitting jumps. For uniqueness we will also use patches
over a given point in the belt.
-/

open Segment

/-! ### Backward patches -/

section

omit [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem pool_zone (s : Segment) {r} (h : Broad r) : Pool s (s.zone r) where
  patch := ⟨h.zone s, fun _ => And.left⟩
  back k e := ⟨k.mem, h k.ax e.2⟩

theorem pool_overlap (s : Segment) : Pool s s.overlap where
  patch := ⟨s.skin.isOpen.inter (Overlap.openSet.preimage continuous_fst.fst), fun _ => And.left⟩
  back k e := ⟨k.mem, Overlap.back e.2 k.time⟩

theorem Pool.inter {z z'} (h : Pool s z) (h' : Pool s z') : Pool s (z ∩ z') where
  patch := ⟨h.patch.isOpen.inter h'.patch.isOpen, fun _ k => h.patch.sub k.1⟩
  back k e := ⟨h.back k e.1, h'.back k e.2⟩

end

/-! ### Cutoff action -/

/-- Cutoff supported in the wider zone, identity on the smaller. -/
structure Clasp (r r' : 𝓡 → Prop) (c : s.Ground) : Prop where
  broad : Broad r
  bill (p : Pin s) : Bill p c 1
  one : P#.Base (s.zone r') c 1
  zero : P#.Base (s.zone fun x => ¬ r x) c 0

namespace Clasp

variable {r r' : 𝓡 → Prop} {c : s.Ground} {p : Pin s} {d : ℝ}

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem mul_one (h : Clasp r r' c) (f) : P#.Base (s.zone r') (c * f) f :=
  (h.one.mul .refl).trans (.of_eq (one_mul f))

theorem mul_zero (h : Clasp r r' c) (f) : P#.Base (s.zone (fun x => ¬ r x)) (c * f) 0 :=
  (h.zero.mul .refl).trans (.of_eq (zero_mul f))

theorem mask {f} (h : Clasp r r' c) (hd : 0 ≤ d) (hf : p.x ∈ s.zone r → Bill p f d) :
    Bill p (c * f) d := by
  by_cases e : r p.x.1.2
  · exact (h.bill p).act (hf ⟨p.hx, e⟩)
  exact (Bill.zero.mono hd).via ((h.broad.not.zone s).mem_nhds ⟨p.hx, e⟩) (h.mul_zero f)

end

variable [PagesTheory]

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem on (h : Clasp r r' c) (f : State s) :
    P#.SpoolEq (s.zone r') (scale c f) f := by
  have e (g) : P#.Layer (s.zone r') (P#.lift c * g) g :=
    ((h.one.lift (fun _ => And.left)).mul .refl).trans (.of_eq (by rw [P#.lift_one, one_mul]))
  exact ⟨h.mul_one _, e _, e _, e _, e _, e _⟩

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem off (h : Clasp r r' c) (f : State s) :
    P#.SpoolEq (s.zone fun x => ¬ r x) (scale c f) 0 := by
  have e (g) : P#.Layer (s.zone fun x => ¬ r x) (P#.lift c * g) 0 :=
    ((h.zero.lift (fun _ => And.left)).mul .refl).trans (.of_eq (by rw [map_zero, zero_mul]))
  exact ⟨h.mul_zero _, e _, e _, e _, e _, e _⟩

omit [Layout] [LayoutBounds] in
theorem fits {f} (h : Clasp r r' c) (hd : 0 ≤ d) (hf : p.x ∈ s.zone r → Fits p f d) :
    Fits p (scale c f) d := by
  by_cases e : r p.x.1.2
  · exact (hf ⟨p.hx, e⟩).scale_one (h.bill p)
  exact (Fits.zero hd).via ((h.broad.not.zone s).mem_nhds ⟨p.hx, e⟩) (h.off f)

end Clasp

/-! ### Two nested masks -/

def Deck (x : 𝓡) : Prop := scalePowerNorm 0.099 ≤ ‖bar x‖

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem broad_deck : Broad Deck := broad_far_away (by trop [])

theorem Deck.far {x} (h : Deck x) : Far x := le_trans (by trop []) h

theorem deck_ends {x} (h : Ends x) : Deck x := le_trans (by trop []) h

end

def hatch (s : Segment) : s.Ground := s.weaken (s.mask (ns 0.098) 0)

def hatch' (s : Segment) : s.Ground := s.weaken (s.mask (ns 0.0995) 0)

section

omit [Layout] [LayoutBounds]

private theorem adm : Admissible (ns 0.098) :=
  ⟨EmissionCurve.per_pos, by trop [], by rw [EmissionCurve.norm_per]; trop []⟩

private theorem adm' : Admissible (ns 0.0995) :=
  ⟨EmissionCurve.per_pos, by trop [], by rw [EmissionCurve.norm_per]; trop []⟩

theorem chord_hatch : Chord Face.ea hatch :=
  (chord_mask adm 0).restrict (fun s => (same_dom s).subset) flimsy_le

theorem chord_hatch' : Chord Face.ea hatch' :=
  (chord_mask adm' 0).restrict (fun s => (same_dom s).subset) flimsy_le

end

section

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds]

theorem Pin.ax_bound (p : Pin s) {v} (hv : v ∈ p.dir) : ‖v.1.2‖ ≤ buffer :=
  (s.far_in_seam p.hx (p.far hv)).2.1.trans (by trop [])

private theorem Pin.mask (p : Pin s) {l} (h : Admissible l) (hb : buffer ≤ ‖l‖)
    (a : 𝓡) : Bill p (s.weaken (s.mask l a)) 1 :=
  ((s.cjet_mask h a p.hx).mono_set (fun _ hv => (p.ax_bound hv).trans hb)).congr
    (Filter.eventually_of_mem (s.flimsy.isOpen.mem_nhds p.hx) fun _ k => weaken_apply _ k)

private theorem hatch_clasp {l} (h : Admissible l) (hbuf : buffer ≤ ‖l‖)
    {r r'} (hr : Broad r) (hz : ∀ x, ¬ r x → ‖bar x‖ < ‖l‖)
    (ho : ∀ x, r' x → ‖l‖ < ‖bar x‖) :
    Clasp r r' (s.weaken (s.mask l 0)) where
  broad := hr
  bill p := p.mask h hbuf 0
  one := base_iff.mpr fun _ k =>
    (weaken_apply _ k.1).trans (s.mask_one h _ k.1 (by simpa using ho _ k.2))
  zero := base_iff.mpr fun _ k =>
    (weaken_apply _ k.1).trans (s.mask_zero h _ k.1 (by simpa using hz _ k.2))

end

omit [Layout] [LayoutBounds] in
theorem wide_clasp (s) : Clasp Far Deck (hatch s) :=
  hatch_clasp adm (by trop []) broad_far
    (fun _ k => (not_le.mp k).trans_le (by trop []))
    (fun _ k => lt_of_lt_of_le (by trop []) k)

omit [Layout] [LayoutBounds] in
theorem narrow_clasp (s) : Clasp Deck Ends (hatch' s) :=
  hatch_clasp adm' (by trop []) broad_deck
    (fun _ k => (not_le.mp k).trans_le (by trop []))
    (fun _ k => lt_of_lt_of_le (by trop []) k)

/-! ### Spotlight within the belt -/

/-- Local patch about `a`, for masking uniqueness trials that fit the box on the belt only. -/
def Spot (a x : 𝓡) := Belt x ∧ ‖x - a‖ ≤ buffer

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
theorem broad_spot (a) : Broad (Spot a) :=
  broad_belt.and fun _ _ => um_trans

omit [Params] [FarApart] [EmissionCurve.Props] [Layout] [LayoutBounds] in
private theorem skirt {x a} (ha : Belt a) (hx : ¬ Belt x) : ‖ns 0.098‖ < ‖bar (x - a)‖ := by
  refine lt_of_not_ge fun h => ?_
  let b := bar (x - a) + a
  have e : bar b = bar x := by rw [show bar b = _ from cbar_cbar_add .., sub_add_cancel]
  have d : ‖b - a‖ < scalePowerNorm 0.1 := by
    rw [show b - a = _ from add_sub_cancel_right ..]
    exact h.trans_lt (by trop [])
  apply hx
  constructor
  · unfold Mid
    rw [← e]
    exact bar_le.trans (max_le ha.1 d.le)
  · unfold Ends
    rw [← e]
    rw [norm_sub_rev] at d
    exact (le_max_iff.mp (ha.2.trans (bar_le (x := b)))).resolve_right d.not_ge

omit [Layout] [LayoutBounds] in
theorem spot_clasp (s : Segment) {a} (ha : Belt a) : ∃ c : s.Ground, Clasp Belt (Spot a) c := by
  let l := ns 0.098
  have m : buffer < ‖l‖ := by dsimp [l]; trop []
  refine ⟨1 - s.weaken (s.mask l a), broad_belt,
    fun p => Bill.one.sub' (p.mask adm m.le _), ?_, ?_⟩
  · refine base_iff.mpr fun x hx => ?_
    have lt : ‖bar (x.1.2 - a)‖ < ‖l‖ :=
      (norm_cbar_le ..).trans_lt (hx.2.2.trans_lt m)
    rw [TrigonometricField.sub_apply, weaken_apply _ hx.1, s.mask_zero adm _ hx.1 lt, sub_zero]
  · refine base_iff.mpr fun x hx => ?_
    rw [TrigonometricField.sub_apply, weaken_apply _ hx.1, s.mask_one adm _ hx.1 (skirt ha hx.2),
      TrigonometricField.one_apply, sub_self]
    rfl

end HarmonicTransfer.ThroughLayer.Bow

end

end OAI.MathematicalPhysics.NavierStokes
