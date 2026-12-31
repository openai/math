module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Drive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.ThirdWedgeUncutAuxLocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Assembly of the exterior constraint repair

The auxiliary class lives in a cylinder chart. It carries as witness
a strand on each tape, with exact representation through the narrow
portion of tape in the operating zone. Remarkably the class needs no
special structure off these narrow portions.

Here we develop the witness calculus: the Test at the needed cost,
duals and their prices, tape/chart changes, lifted fields.

* `Encoded`: existence of a `Fabric` (one strand per tape),
  `Styled` (cost along each Visit) which `Represents` this
  chart field (exact representation on the core, on deck).
  The correction class is this plus standard price and support
  (see X.Launch).
* Traveling to/from tapes: `plain` lifts chart fields;
  `reveal` evaluates at phase, `stain` reads on the chart and
  `spill` assembles. Hence operations on encodings.
* `Insert`, `Repair`, `Loomed`: solve input at tape level,
  output at chart level, output at tape level. `Insert.repair`:
  a chart field with appropriate code for input gets chart repair.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price
open ER Ribbon Cyl Set Filter Topology

variable [Epoch]

/-! ## Tape costs, raised from the final host slope -/

def reel (l : ℋ Kit.Lens) (b : ℝ) : Test (Fin 0) :=
  { desk pilot l with R := H.val ^ b }

/-- A stop: Visit for the final trial. -/
abbrev Stop (s : Side) (l : ℋ Kit.Lens) (x y : ℋ (X 4)) :=
  Visit Δ pilot s l x y

structure Range (b : ℝ) : Prop where
  lo : υX^2 ≤ b
  hi : b ≤ 2 * υX^2

variable {b : ℝ} {l : ℋ Kit.Lens} {x y : ℋ (X 4)}

omit [Epoch] in
lemma cheap_eq (T : Test (Fin 0)) : T.cheap = T := by
  cases T
  unfold Test.cheap
  congr
  exact Subsingleton.elim _ _

namespace Range

lemma seed : Range (υX^2) := ⟨le_rfl, by price only⟩

variable (p : Range b)
include p

lemma nn : 0 ≤ b := by price only [p.lo]

variable [Ladder]

lemma small : b ≤ 0.01 := by price only [p.hi]

lemma cap : Ev (RI ≤ H.val ^ b ∧ H.val ^ b ≤ RX) := by
  rw [Ev.and_iff]
  constructor <;> dominance only [p.lo, p.hi]

variable [Underway]

lemma rise : pilot.slope ≤ b := by price only [p.lo, pilot_slope]

lemma valid (hl : Ev l.Ok) : (reel l b).Valid := by
  have h : ({ wall.reed pilot with R := H.val ^ b } : Reed 0).Valid :=
    ⟨by decide, p.cap, fun i => Fin.elim0 i⟩
  exact (Tide.shop.test hl h).2

lemma fair (hx : Screen.Ticket l x) : Fair (reel l b) x :=
  hx.fair (.all rfl) p.cap (p.valid hx.ok)

lemma slice : (desk pilot l).Slice (reel l b)
    (fun _ : X 0 => (0 : X 0)) (fun _ => none) := by
  refine ⟨rfl, .all rfl, .all le_rfl, ?_, fun _ => .refl, by simp, .all ⟨0, by simp⟩, by simp⟩
  change K.g.Dom (H.val ^ pilot.slope) (H.val ^ b)
  dominance only [p.rise]

lemma slice_cheap : (desk pilot l).cheap.Slice (reel l b).cheap
    (fun _ : X 0 => (0 : X 0)) (fun _ => none) := by
  rw [cheap_eq, cheap_eq]
  exact p.slice

variable (hl : Ev l.Ok)
include hl

lemma geo :
    (reel l b).Geometry (0 : ℋ (X 0)) (fun _ => rope pilot l) :=
  (pilot_ok.prod hl).geometry.slice (pilot_ok.prod hl).test (p.valid hl) p.slice_cheap (.all rfl)

lemma inc :
    (reel l b).IncomingOK (0 : ℋ (X 0)) (fun _ => uIncOn tuned l) :=
  (pilot_ok.rig hl).incoming.slice (pilot_ok.prod hl).test (p.valid hl) p.slice (.all rfl)

lemma graph :
    (reel l b).Graph (0 : ℋ (X 0))
      (fun _ => rope pilot l) (fun _ => uIncOn tuned l) (fun _ => leaf pilot l) :=
  (pilot_ok.rig hl).graph.slice (pilot_ok.prod hl).test (p.valid hl) p.slice (.all rfl)

end Range

/-! ## Dual calculus -/

section Cap
variable {s : Span} {r r' w w' : ℝ} (p : 0 < s.ℓ)

include p
omit [Epoch] in
lemma cap_inc (hr : 0 < r) (h : r ≤ r') (hw : 0 < w) (g : w ≤ w')
    (z : X 4) (i : Fin 4) :
    ‖s.cap r w z i‖ ≤ |s.cap r' w' z i| := by
  have le_abs {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : ‖x‖ ≤ |y| := by
    rw [Real.norm_of_nonneg hx.le]
    exact h.trans (le_abs_self _)
  refine Fin.cases (le_abs hr h) (fun j => Fin.lastCases (le_abs hr h) (fun k => ?_) j) i
  simp only [Span.cap, ixt, Fin.cons_succ, Fin.snoc_castSucc]
  have hk : 0 < s.ti (z 3) k := Real.rpow_pos_of_pos (Real.exp_pos _) _
  exact le_abs (by positivity) (min_le_min le_rfl (div_le_div_of_nonneg_right g hk.le))

end Cap

lemma Hpos [Cur] (b : ℝ) : 0 < H.val ^ b :=
  Real.rpow_pos_of_pos (zero_lt_one.trans H.one_lt) _

/-- Dual price at raised (or arbitrary) test slope. -/
def Warp (l : ℋ Kit.Lens) (x : ℋ (X 4)) (b c : ℝ) (v : ℋ Test.Strand) : Prop :=
  (reel l b).DualAt x v (H.val ^ c)

namespace Warp
variable {c b' c' : ℝ} {v v' : ℋ Test.Strand}

lemma dual (h : Warp l x b c v) : (reel l b).DualAt x v (H.val ^ c) := h

lemma grow (h : Warp l x b c v) (g : c ≤ c') : Warp l x b c' v :=
  h.dual.mono (by change K.g.Dom _ _; dominance only [g])

lemma add (h : Warp l x b c v) (k : Warp l x b c v') : Warp l x b c (v + v') :=
  h.dual.add k.dual

lemma widen (h : Warp l x b c v) (g : b ≤ b') (hp : Ev (0 < (spanOf l).ℓ)) :
    Warp l x b' c v := by
  refine ⟨h.dual.mean.cost (fun i => ?_), fun ψ j => (h.dual.osc ψ j).cost ?_⟩
  · apply Gauge.Dom.of_le
    evt [hp]
    have inc := Real.rpow_le_rpow_of_exponent_le H.one_lt.le g
    exact cap_inc hp (Hpos b) inc ((Hpos b).trans_le (le_max_left ..)) (max_le_max inc le_rfl) x i
  · rintro (i|_)
    · change K.g.Dom ((spanOf l).core (H.val ^ b) i) ((spanOf l).core (H.val ^ b') i)
      have le : K.g.Dom (H.val ^ b) (H.val ^ b') := by dominance only [g]
      refine Fin.cases le (fun j => Fin.lastCases le (fun k => ?_) j) i
      simp only [Span.core, ixt, Fin.cons_succ, Fin.snoc_castSucc]
      exact .refl
    · exact .refl

variable [Ladder] [Underway]

lemma of_blot (p : Range b) (hx : Screen.Ticket l x) {f : ℋ VecF} (h : H.Sym b c f x) :
    Warp l x b c (fun y => f y.1) :=
  Test.DualAt.of_slow (p.valid hx.ok) ((symHK h).cost fun i =>
    ((p.fair hx).slow rfl (box_case hx.box) i).2)

lemma scale (p : Range b) (hx : Screen.Ticket l x) (h : Warp l x b c v)
    {f : ℋ ScalF} (g : H.Sym b 0 f x) :
    Warp l x b c (fun y => f y.1 • v y) := by
  refine (h.dual.smul (p.valid hx.ok) ((symHK g).cost fun i => ?_)).mono ?_
  · refine (((p.fair hx).slow rfl (box_case hx.box) i).2).trans (Gauge.Dom.of_le ?_)
    evt [(p.fair hx).ℓ_pos] with hp
    exact cap_inc hp (Hpos b) le_rfl (Hpos b) (le_max_left ..) x i
  · change K.g.Dom _ _
    dominance only

-- As in Site.dual_blot, now at the raised slope.

lemma blot (p : Range b) (hx : Screen.Ticket l x) (h : Warp l x b c v) :
    H.Sym 2 c (v ∘ gaze l) x := by
  have f := p.fair hx
  apply Gauge.Sym.kcost (d := 1.961) _ (by price only)
  exact Gauge.Sym.comp (symKH (h.dual.sym f.valid (x 0 / (spanOf l).lam + 0))) (f.gaze_fits rfl)

lemma of_cord (p : Range b) (hx : Screen.Ticket l x) (hc : Tail l x c) :
    Warp l x b (c-0.72) (cord pilot l) := by
  have s : Site Δ pilot l x := ⟨pilot_ok, hx⟩
  have h : Warp l x pilot.slope (c-0.72) (cord pilot l) := s.cord_dual hc
  exact h.widen p.rise s.fair.ℓ_pos

end Warp

/-! ## Chart overlap, and lifting chart fields to tape coordinates -/

variable {s : Side} {c : ℝ}

omit [Epoch] in
lemma read_jac {z : X 4} (hz : maps s z) :
    (jac (readCylinder s) (toMaster s z)).mm (jac (toMaster s) z) = Mat.one 4 := by
  cases s
  · simp [toMaster, readCylinder]
  · exact cross_mm (s := .outer) hz

section
variable [Cur]

/-- Tape coordinates as function of chart coordinates. -/
def recede (s : Side) (l : Kit.Lens) : VecF :=
  unpin pilot l ∘ focusAt s l

def liftS (s : Side) (f : ScalF) (l : Kit.Lens) : ScalF :=
  (f ∘ readCylinder s) ∘ land pilot l

/-- Lift from chart: covector components in master coordinates,
as function on tape. -/
def liftV (s : Side) (f : VecF) (l : Kit.Lens) : VecF :=
  pullCov (readCylinder s) f ∘ land pilot l

end

namespace Stop
variable [Underway] (v : Stop s l x y)
include v

omit [Underway] in
lemma read : Ev (readCylinder s (land pilot l x) = y) := by
  evt [v.maps, v.place] with m e
  rw [← e]
  exact through_side m

lemma land_slide : Slide pilot.slope (land pilot l) x :=
  v.in_slide.add (.const _)

omit v in
lemma radius (v : Stop .outer l x y) : Ev (rad (land pilot l x) ∈ Icc 0.5 1.4) := by
  evt [v.reach, v.maps, v.place] with r m e
  rw [← e, toMaster, rad_cross m]
  constructor <;> price only [r.1, r.2]

lemma read_slide : Slide 0 (readCylinder s) (land pilot l x) := by
  cases s
  · exact Slide.self ..
  · simp only [Slide, Scale.Wander, neg_zero, Real.rpow_zero]
    exact Fixed.cross_drift .inner (by norm_num) v.radius

lemma liftS_blot {f : ℋ ScalF} (h : H.Sym b c f y) (le : pilot.slope ≤ b) (hb : 0 ≤ b) :
    H.Sym b c (liftS s f l) x :=
  (v.land_slide.widen le).kthen ((v.read_slide.widen hb).take h v.read)

lemma liftV_blot {f : ℋ VecF} (h : H.Sym b c f y) (le : pilot.slope ≤ b) (hb : 0 ≤ b) :
    H.Sym b c (liftV s f l) x :=
  (v.land_slide.widen le).kthen ((v.read_slide.widen hb).take_cov h v.read)

lemma pin_unpin :
    Ev (pin pilot l ∘ unpin pilot l =ᶠ[𝓝 (pin pilot l x)] id) := by
  evt [pilot_ok.sound, v.ok, v.box] with snd ok box
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    ((snd.pocket l ok).right x box)

lemma round : Ev (land pilot l ∘ recede s l =ᶠ[𝓝 y] toMaster s) := by
  evt [v.focus_tends, v.pin_unpin] with f e
  filter_upwards [f.eventually e] with z hz
  change pin pilot l (recede s l z) = focusAt s l z at hz
  rw [Function.comp_apply]
  exact sub_eq_iff_eq_add.mp hz.symm |>.symm

lemma roundS (f : ℋ ScalF) :
    Ev (liftS s f l ∘ recede s l =ᶠ[𝓝 y] f) := by
  evt [v.maps, v.round] with m g
  filter_upwards [maps_nhds m, g] with z mz e
  exact congrArg f ((congrArg (readCylinder s) e).trans (through_side mz))

end Stop

/-! ## From local covectors to chart fields -/

section
variable [Cur]

def tint (l : Kit.Lens) (f : VecF) : VecF := f ∘ unpin pilot l

/-- Reverse of `liftV` at a stop. No masking here. -/
def stain (s : Side) (l : Kit.Lens) (f : VecF) : VecF :=
  pullCov (focusAt s l) (tint l f)

abbrev Script := Kit.Lens → VecF

/-- Assembly: as `stain`, but assembled from all tapes, masked. -/
def spill (s : Side) (f : Script) : VecF :=
  hearCov pilot s (fun l => tint l (f l))

lemma stain_apply (s : Side) (l : Kit.Lens) (f : VecF) (z : X 4) :
    stain s l f z = (jac (toMaster s) z).tp.mv (f (recede s l z)) := by
  rw [← focus_jac s l]
  rfl

end

namespace Stop
variable [Underway] (v : Stop s l x y)
include v

lemma roundV (f : ℋ VecF) :
    Ev (stain s l (liftV s f l) =ᶠ[𝓝 y] f) := by
  evt [v.maps, v.round] with m g
  filter_upwards [maps_nhds m, g] with z mz e
  rw [stain_apply, liftV, Function.comp_apply, show land pilot l _ = _ from e, pullCov,
    through_side mz, ← Mat.mm_mv, ← Mat.tp_mm, read_jac mz, Mat.tp_one, Mat.one_mv]

lemma spill_blot [Ladder] {f : ℋ Script} (h : H.Sym b c (f l) x) (le : pilot.slope ≤ b) :
    H.Sym b c (spill s f) y :=
  v.heard_cov (v.pull h le) le

end Stop

lemma spill_off [Underway] (hy : Ev (y ∈ tube 1)) (ho : Ev (y ∉ seen pilot s)) (f : ℋ Script) :
    Ev (spill s f =ᶠ[𝓝 y] 0) :=
  pilot_ok.unheard_cov hy ho _

/-! ## Tape crossings of interest -/

lemma onDeck_of_zone [Bed] (h : Ev (y ∈ zoneX s 0.8 macroX)) : OnDeck y s := by
  unfold OnDeck
  evt [h, aperture.2.2] with h p
  refine ⟨h.1, le_trans (by norm_num) h.2.1, h.2.2.trans ?_⟩
  rw [pad_link]
  price only [p]

namespace AtCore
variable (v : AtCore Δ pilot s l x y)
include v

lemma stop : Stop s l x y := v.toVisit

variable [Underway]

lemma spill_eq (hy : OnDeck y s) (f : ℋ Script) : Ev (spill s f =ᶠ[𝓝 y] stain s l (f l)) := by
  evt [v.cov_germ (fun l => tint l (f l)), v.one hy] with g e
  filter_upwards [g, e] with z h r
  rw [spill, h, r, Pi.one_apply, one_smul]
  rfl

end AtCore

/-! ## Echo bookkeeping -/

section
variable [Underway]

lemma echo_cord : Echo Δ (cord pilot) :=
  ((pilot_ok.echo_rope.map Tube.tension).ap echo_span).ap pilot_ok.echo_leaf

lemma per_spill {f : ℋ Script} (h : Echo Δ f) (s : Side) : Ev (Periodic (spill s f) Δ) :=
  pilot_ok.period_hearCov
    (f := fun l => tint l (f l)) ((pilot_ok.echo_rope.map (fun r g => g ∘ r.back)).ap h) s

lemma echo_land :
    Ev (∀ j : ℤ, j * Δ = Δ → ∀ l : Kit.Lens, l.Ok → ∀ z,
      land pilot (l.shift j) z = land pilot l z + X.cons Δ 0) := by
  have h := pilot_ok.echo_rope
  unfold Echo at h
  evt [h]
  intro j hj l hl z
  change (rope pilot _).emb z + _ = _
  rw [offset_shift, hj, h j hj l hl, ← add_assoc]
  rfl

lemma echo_via_land {F : Type} {f : ℋ (X 4 → F)} (h : Ev (Periodic f Δ)) :
    Echo Δ (fun l => f ∘ land pilot l) := by
  unfold Echo
  evt [h, echo_land] with h e
  intro j hj l hl
  funext z
  rw [Function.comp_apply, e j hj l hl, h]
  rfl

lemma echo_liftS {f : ℋ ScalF} (h : Ev (Periodic f Δ)) (s : Side) :
    Echo Δ (liftS s f) := by
  apply echo_via_land
  evt [h]
  intro z
  cases s
  · exact h z
  simp only [Function.comp_apply, readCylinder, cross_tick, h.neg (cross .inner z)]

lemma echo_liftV {f : ℋ VecF} (h : Ev (Periodic f Δ)) (s : Side) :
    Echo Δ (liftV s f) := by
  apply echo_via_land
  evt [h]
  cases s
  · rwa [readCylinder, pullCov_id]
  intro z
  simp only [readCylinder, pullCov, cross_tick, h.neg (cross .inner z),
    cross_jac_tick .inner Δ z]

end

/-! ## Tape witnesses -/

abbrev Fabric := Kit.Lens → Test.Strand

section
variable [Cur]

/-- Evaluate at phase. -/
def reveal (τ : Fabric) : Script := fun l => τ l ∘ gaze l

/-- Lift chart field as a phase-constant fabric. -/
def plain (s : Side) (f : VecF) : Fabric :=
  fun l z => liftV s f l z.1

def maskBy (f : Kit.Lens → ScalF) (τ : Fabric) : Fabric :=
  fun l z => f l z.1 • τ l z

end

lemma Echo.reveal {τ : ℋ Fabric} (e : Echo Δ τ) : Echo Δ (reveal τ) :=
  (e.map (fun v (s : Span) x => v (x, x 0 / s.lam + 0))).ap echo_span

/-- A witness carrying a certain price. -/
structure Styled (s : Side) (b c : ℝ) (τ : ℋ Fabric) : Prop where
  echo : Echo Δ τ
  per {l : ℋ Kit.Lens} : Ev l.Ok → Ev (Cyc.Per (τ l))
  warp {l : ℋ Kit.Lens} {x y : ℋ (X 4)} : Stop s l x y → Warp l x b c (τ l)

variable {τ : ℋ Fabric}

lemma echo_mask {f : ℋ (Kit.Lens → ScalF)} (hf : Echo Δ f) (e : Echo Δ τ) :
    Echo Δ (maskBy f τ) :=
  (hf.map (fun g (v : Test.Strand) z => g z.1 • v z)).ap e

omit [Epoch] in
lemma mask_per {f : ℋ (Kit.Lens → ScalF)} (h : Ev (Cyc.Per (τ l))) :
    Ev (Cyc.Per (maskBy f τ l)) :=
  h.mono fun hp z ψ => congrArg (f l z • ·) (hp z ψ)

/-- Price for a periodic chart field needing estimates through the chamber. -/
structure Glint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Side) (b c : ℝ) (f : ℋ (X 4 → F)) : Prop where
  per : Ev (Periodic f Δ)
  blot {y : ℋ (X 4)} : Ev (y ∈ quay s) → H.Sym b c f y

namespace Glint
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℋ (X 4 → F)}

lemma mono {b' c' : ℝ} (h : Glint s b c f) (le : b ≤ b') (g : c ≤ c') :
    Glint s b' c' f :=
  ⟨h.per, fun y => relax (h.blot y) le g⟩

lemma add (h : Glint s b c f) (k : Glint s b c g) : Glint s b c (f + g) :=
  ⟨(h.per.and k.per).mono (fun p z => congrArg₂ (· + ·) (p.1 z) (p.2 z)),
    fun y => (h.blot y).add (k.blot y)⟩

lemma scale {φ : ℋ ScalF} (h : Glint s b 0 φ) (k : Glint s b c f) :
    Glint s b c (φ • f) :=
  ⟨(h.per.and k.per).mono (fun p z => congrArg₂ (· • ·) (p.1 z) (p.2 z)),
    fun y => (h.blot y).ksmul₀ (k.blot y)⟩

end Glint

section
variable [Ladder] [Underway]

lemma glint_spill {f : ℋ Script} (e : Echo Δ f) (le : pilot.slope ≤ b)
    (h : ∀ {l : ℋ Kit.Lens} {x y : ℋ (X 4)}, Stop s l x y → H.Sym b c (f l) x) :
    Glint s b c (spill s f) := by
  refine ⟨per_spill e s, ?_⟩
  intro y hy
  by_cases m : Ev (y ∈ seen pilot s)
  · obtain ⟨l, x, v⟩ := pilot_ok.entered hy m
    exact Stop.spill_blot v (h v) le
  · exact Gauge.Sym.zero.congr (spill_off (hy.mono fun h => quay_tube _ h) (Ev.not_iff.mpr m) f)

lemma Styled.spill (h : Styled s b c τ) (p : Range b) :
    Glint s 2 c (spill s (reveal τ)) :=
  glint_spill h.echo.reveal (by price only [p.rise, p.small])
    fun v => (h.warp v).blot p v.toTicket

lemma styled_cord (p : Range b) (s : Side) : Styled s b 0 (cord pilot) where
  echo := echo_cord
  per hl := ((pilot_ok.rig hl).graph.frayed (pilot_ok.prod hl).test (pilot_ok.prod hl).geometry
    (pilot_ok.rig hl).incoming).per
  warp v := (Warp.of_cord p v.toTicket (.inl rfl)).grow (by norm_num)

end

/-- On deck at every core visit, literal representation as stain,
even for germs. -/
def Represents (s : Side) (τ : ℋ Fabric) (f : ℋ VecF) : Prop :=
  ∀ {l : ℋ Kit.Lens} {x y : ℋ (X 4)}, AtCore Δ pilot s l x y → OnDeck y s →
    Ev (f =ᶠ[𝓝 y] stain s l (reveal τ l))

namespace Represents
variable {f g : ℋ VecF}

lemma congr (h : Represents s τ f) (e : ∀ y : ℋ (X 4), OnDeck y s → Ev (g =ᶠ[𝓝 y] f)) :
    Represents s τ g := by
  intro _ _ _ v hy
  evt [e _ hy, h v hy] with e g
  exact e.trans g

lemma mask {w : ℋ (Kit.Lens → ScalF)} {φ : ℋ ScalF} (h : Represents s τ f)
    (e : ∀ {l : ℋ Kit.Lens} {x y : ℋ (X 4)}, AtCore Δ pilot s l x y → OnDeck y s →
      Ev (w l ∘ recede s l =ᶠ[𝓝 y] φ)) :
    Represents s (maskBy w τ) (φ • f) := by
  intro _ _ _ v hy
  evt [e v hy, h v hy] with e h
  filter_upwards [e, h] with z a b
  rw [Pi.smul_apply', ← a, b]
  exact (Mat.mv_smul ..).symm

end Represents

/-- The property underlying the correction class: representation
with good strand costs. -/
def Encoded (s : Side) (b c : ℝ) (f : ℋ VecF) : Prop :=
  ∃ τ : ℋ Fabric, Styled s b c τ ∧ Represents s τ f

namespace Encoded
variable {f g : ℋ VecF}

lemma add (h : Encoded s b c f) (k : Encoded s b c g) : Encoded s b c (f + g) := by
  obtain ⟨τ, h, e⟩ := h
  obtain ⟨τ', k, e'⟩ := k
  refine ⟨τ + τ', ⟨(h.echo.map (· + ·)).ap k.echo, ?_, fun v => (h.warp v).add (k.warp v)⟩, ?_⟩
  · exact fun hl => Ev.mono ((h.per hl).and (k.per hl)) fun h y ψ =>
      congrArg₂ (· + ·) (h.1 y ψ) (h.2 y ψ)
  · intro _ _ _ v hy
    evt [e v hy, e' v hy] with e e'
    filter_upwards [e, e'] with z a b
    rw [Pi.add_apply, a, b]
    exact (Mat.mv_add ..).symm

lemma congr (h : Encoded s b c f) (e : ∀ y : ℋ (X 4), OnDeck y s → Ev (g =ᶠ[𝓝 y] f)) :
    Encoded s b c g := by
  obtain ⟨_, a, r⟩ := h
  exact ⟨_, a, r.congr e⟩

variable [Underway]

lemma mono {b' c' : ℝ} (h : Encoded s b c f) (le : b ≤ b') (g : c ≤ c') :
    Encoded s b' c' f := by
  obtain ⟨_, a, r⟩ := h
  exact ⟨_, ⟨a.echo, a.per, fun v => ((a.warp v).widen le v.fair.ℓ_pos).grow g⟩, r⟩

lemma spill (h : Styled s b c τ) : Encoded s b c (spill s (reveal τ)) :=
  ⟨_, h, fun v hy => v.spill_eq hy _⟩

variable [Ladder]

lemma scale (p : Range b) {φ : ℋ ScalF} (g : Glint s b 0 φ) (h : Encoded s b c f) :
    Encoded s b c (φ • f) := by
  obtain ⟨τ, h, e⟩ := h
  have k : Styled s b c (maskBy (liftS s φ) τ) :=
    ⟨echo_mask (echo_liftS g.per s) h.echo, fun hl => mask_per (h.per hl), fun v =>
      (h.warp v).scale p v.toTicket (v.liftS_blot (g.blot v.here) p.rise p.nn)⟩
  exact ⟨_, k, e.mask fun v _ => v.stop.roundS φ⟩

lemma slow (p : Range b) (h : Glint s b c f) : Encoded s b c f := by
  have k : Styled s b c (plain s f) :=
    { echo := (echo_liftV h.per s).map (fun f (z : X 4 × ℝ) => f z.1)
      per _ := .all (fun _ _ => rfl)
      warp := fun {l _ _} v => Warp.of_blot p v.toTicket (f := liftV s f l)
        (v.liftV_blot (h.blot v.here) p.rise p.nn) }
  exact ⟨_, k, fun v _ => (v.stop.roundV f).mono fun h => h.symm⟩

end Encoded

/-! ## Applying local repair -/

omit [Epoch] in
lemma cF_congr (A : Frozen) (g : TenF) {z : X 4} {f f' : VecF} (e : f =ᶠ[𝓝 z] f') :
    A.cF g f z = A.cF g f' z := by
  unfold Frozen.cF
  rw [grad4_congr e, hes4_congr e, e.self_of_nhds]

def mixed [Cur] (s : Side) (g : TenF) (f : VecF) (y : X 4) : X 4 :=
  ratio s g y • (stationX s).cF g f y

lemma mixed_congr [Cur] (s : Side) (g : TenF) {z : X 4} {f f' : VecF} (e : f =ᶠ[𝓝 z] f') :
    mixed s g f z = mixed s g f' z := by
  rw [mixed, mixed, cF_congr _ _ e]

abbrev Weights := Kit.Lens → ℝ → ℝ

/-- Tape-level input: like an encoding, but the cost is needed even
beyond stops, and with an increasing envelope. -/
structure Insert (s : Side) (a b c : ℝ) (f : ℋ VecF) (τ : ℋ Fabric) (w : ℋ Weights) :
    Prop where
  range : Range b
  echo : Echo Δ τ
  echoW : Echo Δ w
  rep : Represents s τ f
  step {l : ℋ Kit.Lens} : Ev l.Ok → K.g.StepEnv (w l)
  per {l : ℋ Kit.Lens} : Ev l.Ok → Ev (Cyc.Per (τ l))
  dual {l : ℋ Kit.Lens} : Ev l.Ok → ∀ x : ℋ (X 4), (reel l b).In x →
    (reel l b).DualAt x (τ l) (w l (x 3))
  bound {l : ℋ Kit.Lens} {x y : ℋ (X 4)} : Stop s l x y → H.Bd c (w l (x 3))
  early {l : ℋ Kit.Lens} {x y : ℋ (X 4)} : Stop s l x y →
    Ev (startX s y ≤ a) → H.Negl (w l (x 3))

/-- Chart-space output of local repair. -/
structure Repair (s : Side) (a b c : ℝ) (f r u : ℋ VecF) : Prop where
  repair : Glint s 2 (c-0.72) r
  code : Encoded s b (c-0.72) r
  slow : Glint s b (c-0.72) u
  tail {y : ℋ (X 4)} : OnDeck y s → (Ev (startX s y ≤ a) ∨ ¬ Active Δ pilot s y) →
    ∀ d, H.Sym 2 d r y ∧ H.Sym b d u y
  error {l : ℋ Kit.Lens} {x y : ℋ (X 4)} : AtCore Δ pilot s l x y → OnDeck y s →
    H.Negl (mixed s (pilot.g s) r y - (mixed s (pilot.g s) f y -
      mixed s (pilot.g s + hymn pilot s l) f y) - u y)

/-- Tape-level output: thread solve on each tape. -/
structure Loomed (s : Side) (a b c : ℝ) (f : ℋ VecF) (τ : ℋ Fabric) (w : ℋ Weights)
    (ρ : ℋ Fabric) (u : ℋ Script) : Prop extends Insert s a b c f τ w where
  echoR : Echo Δ ρ
  echoU : Echo Δ u
  done {l : ℋ Kit.Lens} : Ev l.Ok →
    (reel l b).Threaded (rope pilot l) (leaf pilot l) (w l) (τ l) (ρ l) (u l)

variable [Ladder] [Underway] {a : ℝ} {f : ℋ VecF} {w : ℋ Weights}

omit [Ladder] in
lemma echo_hi : Echo Δ (fun l => (xAlbum l).hi) :=
  Ev.mono Tide.shop.echo fun e j _ l hl => (e l hl j).2.2.2

lemma Insert.weave (h : Insert s a b c f τ w) :
    ∃ (ρ : ℋ Fabric) (u : ℋ Script), Loomed s a b c f τ w ρ u := by
  obtain ⟨φ, p⟩ := Test.threader K
  let d : ℋ (Kit.Lens → Test.Strand × VecF) :=
    fun l => φ (spanOf l) (H.val ^ b) (xAlbum l).hi (rope pilot l) (leaf pilot l) (w l) (τ l)
  have e : Echo Δ d :=
    (((((echo_span.map (fun t => φ t (H.val ^ b))).ap echo_hi).ap pilot_ok.echo_rope).ap
      pilot_ok.echo_leaf).ap h.echoW).ap h.echo
  refine ⟨_, _, h, e.map Prod.fst, e.map Prod.snd, fun {l} hl => ?_⟩
  exact p (T := reel l b) rfl (h.range.valid hl) (h.range.geo hl) (h.range.inc hl)
    (h.range.graph hl) (h.step hl) (h.per hl) (h.dual hl)

omit [Ladder] [Underway] in
lemma reel_K (l : ℋ Kit.Lens) (b : ℝ) : (reel l b).K = K := rfl

namespace Loomed
variable {ρ : ℋ Fabric} {u : ℋ Script} (h : Loomed s a b c f τ w ρ u)
include h

lemma both_aux (v : Stop s l x y) {p q d : ℝ} (m : H.Bd p (w l (x 3))) (t : Tail l x q)
    (le : p+q-0.72 ≤ d) :
    Warp l x b d (ρ l) ∧ H.Sym b d (u l) x := by
  obtain ⟨j, hj⟩ := v.tail t
  have g : (reel l b).K.g.Dom
      ((reel l b).threadPrice (w l) x * (reel l b).s.rc x ^ j) (H.val ^ d) := by
    change K.g.Dom ((desk pilot l).threadPrice (w l) x * (desk pilot l).s.rc x ^ j) _
    dominance only [v.thread m, hj, le]
  refine ⟨((h.done v.ok).frayed.dual x v.inside j).mono g, ?_⟩
  exact symKH ((((h.done v.ok).slow x v.inside j).mono g).cost fun i =>
    ((h.range.fair v.toTicket).slow rfl v.inside i).1)

lemma both (v : Stop s l x y) :
    Warp l x b (c-0.72) (ρ l) ∧ H.Sym b (c-0.72) (u l) x :=
  h.both_aux v (h.bound v) (.inl rfl) (by price only)

lemma styled : Styled s b (c-0.72) ρ :=
  ⟨h.echoR, fun hl => (h.done hl).frayed.per, fun v => (h.both v).1⟩

lemma tail (hy : OnDeck y s) (t : Ev (startX s y ≤ a) ∨ ¬ Active Δ pilot s y) (d : ℝ) :
    H.Sym 2 d (spill s (reveal ρ)) y ∧ H.Sym b d (spill s u) y := by
  by_cases m : Ev (y ∈ seen pilot s)
  · obtain ⟨l, x, v⟩ := pilot_ok.entered hy.quay m
    change Stop s l x y at v
    have g : Warp l x b d (ρ l) ∧ H.Sym b d (u l) x := by
      rcases t with t | t
      · exact h.both_aux v (h.early v t d) (.inl rfl) (by price only)
      · exact h.both_aux v (h.bound v) (q := d-c) (v.off t) (by price only)
    exact ⟨v.spill_blot (g.1.blot h.range v.toTicket) (by price only [v.slope_cap]),
      v.spill_blot g.2 h.range.rise⟩
  · exact ⟨Gauge.Sym.zero.congr (spill_off hy.cyl (Ev.not_iff.mpr m) _),
      Gauge.Sym.zero.congr (spill_off hy.cyl (Ev.not_iff.mpr m) _)⟩

def masterQ [Cur] (l : Kit.Lens) (g : TenF) (τ : Fabric) (x : X 4) : X 4 :=
  (cabin pilot l).Q g (tint l (reveal τ l)) (pin pilot l x)

omit [Ladder] [Underway] in
lemma residue (v : Stop s l x y) :
    H.Negl (masterQ l (cabin pilot l).G ρ x -
      (masterQ l (cabin pilot l).G τ x -
        masterQ l ((cabin pilot l).G + rootWave pilot l) τ x) - u l x) := by
  intro d
  have g : K.g.Dom (masterQ l (cabin pilot l).G ρ x -
      (masterQ l (cabin pilot l).G τ x -
        masterQ l ((cabin pilot l).G + rootWave pilot l) τ x) - u l x)
      (K.val ^ (Ep.a * (d-c)) * w l (x 3)) :=
    (h.done v.ok).error x v.inside 0 _
  dominance only [g, h.bound v]

omit [Ladder] [Underway] in
lemma input (v : Stop s l x y) : Warp l x b c (τ l) :=
  (h.dual v.ok x v.inside).mono (by rw [reel_K]; dominance only [h.bound v])

omit h in
lemma tint_uc (p : Range b) (v : Stop s l x y) (g : Warp l x b c (τ l)) :
    Ev (CAt 2 (tint l (reveal τ l)) (pin pilot l x)) :=
  (v.pull (g.blot p v.toTicket) (by price only [v.slope_cap])).uc 2 le_top

lemma error (v : AtCore Δ pilot s l x y) (hy : OnDeck y s) :
    H.Negl (mixed s (pilot.g s) (spill s (reveal ρ)) y -
      (mixed s (pilot.g s) f y - mixed s (pilot.g s + hymn pilot s l) f y) -
      spill s u y) := by
  intro d
  apply (v.slide_focus.jac.kval.tp.mv₀ (h.residue v.stop d)).congr
  have t := hy.dock
  evt [v.base_link t, v.wave_link t, v.spill_eq hy (reveal ρ), h.rep v hy, v.spill_eq hy u,
    tint_uc h.range v.stop (h.both v.stop).1,
    tint_uc h.range v.stop (h.input v.stop), v.focus, v.back] with b g r i U kr ki yx e
  rw [mixed_congr _ _ r, mixed_congr _ _ i, mixed_congr _ _ i, U.self_of_nhds]
  unfold mixed stain
  rw [b.Q _ kr, b.Q _ ki, g.Q _ ki, pullCov, yx,
    show tint l (u l) (pin pilot l x) = u l x from congrArg (u l) e,
    Mat.mv_sub, Mat.mv_sub, Mat.mv_sub]
  rfl

lemma repair : Repair s a b c f (spill s (reveal ρ)) (spill s u) :=
  ⟨h.styled.spill h.range, .spill h.styled,
    glint_spill h.echoU h.range.rise fun v => (h.both v).2, h.tail, h.error⟩

end Loomed

theorem Insert.repair (h : Insert s a b c f τ w) :
    ∃ r u : ℋ VecF, Repair s a b c f r u := by
  obtain ⟨_, _, h⟩ := h.weave
  exact ⟨_, _, h.repair⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
