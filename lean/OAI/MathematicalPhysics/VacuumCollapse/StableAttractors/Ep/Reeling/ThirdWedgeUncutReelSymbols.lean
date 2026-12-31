module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling.ThirdWedgeUncutReeling
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutWharf
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverSite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonScaleGeomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

/-!
# Reel assembly: fields

Local estimates for the wave and noise written from one tape,
including assembled wave, noise and equation given soundness
at the base plot point (`Site.Post`). In particular `local_error`:
on wedge 95 the wave changes the local equation by the assembled
noise up to tiny error.

Also used:

* `select`: supply the fields.
* `surge_eq`: untapered residual in lab coordinates.
* `tiny_wave`: on collars.

Applications in ReelAPI, WharfAPI, ReelTrace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling

set_option autoImplicit false
open scoped Accelerate

@[expose] public section
noncomputable section

open scoped Dominance

open Ribbon Wedge Reel Studio
open Set Filter Topology Function

/-! ## Rate margin

The depth exponent from the source (determined by the chosen regularity
and weights). Importantly `kRem ≤ mass` and `nTail < 1.6 * mass` with
room for plot fees in the second estimate.
-/

local notation "mass" => Source.m rates

section
open scoped Price
variable [Epoch] [Ladder] [Coast]

theorem large : 10^9 < mass := by price only [m_near]

theorem tail_less : nTail + 100 ≤ 1.6 * mass := by
  change (root : ℝ) + α * srcDepth / 1000 + 100 ≤ 1.6 * mass
  price only [m_near]

end

/-! ## Tape solution -/

section
variable [Epoch] {n : ℕ} [Ladder] [Coast] {r : Reel n}

/-- The internal field choice from the inner solver works for the entire array. -/
theorem select (h : r.Ready) :
    ∃ Q : ℋ (Kit.Lens → X n → Fields), { r with Q }.Full := by
  let Q : ℋ (Kit.Lens → X n → Fields) :=
    fun i => selector K (X n) (album i).s r.R (album i).hi
      (Shutter.T (album i).s.r (album i).s.ℓ) (fun t => r.pc i (t + i.t))
      {r.p} (r.tube i) (r.inc i)
  refine ⟨Q, ⟨⟨h.count, h.cap, h.inner, h.seed⟩, h.inc⟩, fun {i} hi => ?_⟩
  have a := survey h.toValid hi
  refine Test.graph_selector (S := {r.p}) a.test ?_ (Ev.all rfl)
  intro p hp
  -- At any representative of the base parameter. Re-center by slicing along id.
  have idSlice (T : Test (Fin n)) : T.Slice T (fun x : X n => x) some := by
    refine ⟨rfl, .all rfl, .all le_rfl, .refl, fun _ => .refl,
      fun a b => Option.some.inj (a.trans b.symm), .all ⟨.id _ _, by simp⟩, ?_⟩
    rintro t _ i j ⟨⟩
    exact .refl
  exact ⟨a.geometry.slice a.test a.test (idSlice _) hp,
    (h.inc hi).slice a.test a.test (idSlice _) hp⟩

end

open ER

/-- Fields written on one tape; independent of basepoint. -/
structure Clip where
  c : Case
  g : Tube
  Q : Fields

namespace Clip
variable (k : Clip)

/-- With or without the edge taper. -/
def trim (b : Bool) (y : X 4) : ℝ := if b then k.c.tape y else 1

/-- Setting a tensor in base coordinates (including optional taper). -/
def set (b : Bool) (y : X 4) := k.trim b y • k.g.put y

/-- Edge field, written in base tensor components but still as a function of label. -/
def p (b : Bool) (y : X 4) := k.set b y (k.Q.p y)

/-- Carrier field; extra argument for free phase. -/
def h (b : Bool) (z : X 4 × ℝ) := k.set b z.1 (k.Q.h z)

def wave (b : Bool) (y : X 4) :=
  k.p b y + k.h b (y, y 0 / k.c.s.lam)

def noise (b : Bool) (y : X 4) := k.set b y (k.Q.η y)

theorem set_eq (b : Bool) (y : X 4) (a : Ten ℝ) :
    k.set b y a = k.trim b y • inBase (k.g.frm y) a := /-impl-/ by
  rw [set, smul_apply, Tube.put_eq]

theorem wave_eq (b : Bool) (z : X 4) :
    k.wave b (k.g.back z) =
      k.trim b (k.g.back z) • k.g.wave k.c.s k.Q 0 z := by
  simp only [wave, p, h, Tube.wave, Tube.push, add_zero]
  rw [← map_add, k.set_eq]
  rfl

theorem noise_eq (b : Bool) (z : X 4) :
    k.noise b (k.g.back z) =
      k.trim b (k.g.back z) • k.g.push k.Q.η z :=
  k.set_eq _ _ _

end Clip

variable {n : ℕ} [Epoch]

abbrev clip (r : Reel n) : ℋ (Kit.Lens → X n → Clip) :=
  fun i q => ⟨album i, r.tube i q, r.Q i q⟩

abbrev Sound (r : Reel n) := Ev (album.SoundAt r.tubes r.p)

namespace Site
variable (s : Site n)

abbrev Q : ℋ (X n → Fields) := s.r.Q s.i
abbrev inc : ℋ (X n → Incoming) := s.r.inc s.i
abbrev k : ℋ (X n → Clip) := clip s.r s.i

/-- Size of wave addition here. -/
abbrev amp : ℋ ℝ := gain * s.d ^ mass

/-- Better size for edge and noise. -/
abbrev echo : ℋ ℝ := gain * s.d ^ (1.6 * mass)

variable [Ladder] [Coast]

theorem echo_amp : G.Dom s.echo s.amp := by
  unfold echo amp
  dominance only [s.d_pos, s.d_bd, large]

theorem amp_gain : G.Dom s.amp gain := by
  unfold amp
  dominance only [s.d_pos, s.d_bd, large]

/-! ### Costs for writing -/

omit [Coast] in
theorem tape : G.Sym ⊤ s.c.tape s.y s.iso 1 := by
  have f : Ev (RI ≤ s.R) := s.hr.cap.mono fun h => h.1
  apply Case.sym_tape
  · change G.Dom shutter⁻¹ s.R
    dominance only [f]
  · change G.Dom (R0 ^ (-0.1:ℝ))⁻¹ s.R
    dominance only [f]

theorem cheap : s.T.cheap.w s.t ≼ s.pc := by
  intro i
  change G.Dom (s.pc i / s.R ^ (0.5:ℝ)) _
  dominance only [s.one_R]

/-- Writer's frame change, with loss allowed even on the value. -/
theorem put :
    Jet s.p (fun q => (s.g q).put) s.y s.pc s.slow s.R := /-impl-/ by
  let a : Inner.Site s.T s.p s.g s.y := ⟨⟨s.geo.toGeo, s.inside⟩, s.valid⟩
  have h : Jet s.p (fun q => (s.g q).put) s.y (s.T.cheap.w s.t) s.slow (Inner.fee s.T ^ 2) :=
    a.put_free.data
  refine (h.cost s.cheap .refl).size ?_
  have f : G.Dom (Inner.fee s.T) (R0 ^ (0.000001:ℝ)) := a.fee_le
  have k : Ev (RI ≤ s.R) := s.hr.cap.mono fun h => h.1
  dominance only [f, k]

theorem write (b : Bool) :
    Jet s.p (fun q => (s.k q).set b) s.y s.pc s.slow s.R := by
  have h : Jet s.p (fun q => (s.k q).trim b) s.y s.pc s.slow 1 := by
    cases b
    · exact Gauge.Sym.fixed 1
    · exact plotSym (s.tape.cost s.iso_slow)
  exact (h.smul s.put).mono (by dominance only)

/-- Phase at zero offset. -/
abbrev phase : ℋ (X 4 → ℝ) := fun y => y 0 / s.σ.lam

omit [Coast] in
theorem phase_fits (y : ℋ (X 4)) : G.Fits ⊤ s.phase y s.dash 1 := by
  have h : G.Fits ⊤ (fun y => y 0) y s.dash (fun _ => s.σ.lam⁻¹) :=
    (Gauge.Fits.id.coord 0).cost_right fun _ => s.lam_speed
  unfold phase
  simp only [div_eq_inv_mul]
  exact (h.scaled ()).fits_one

omit [Coast] in
theorem phase_move :
    Shift (fun y => (y, s.phase y)) s.y (s.y, s.phase s.y) s.dash (Test.ang s.core) :=
  ⟨.all rfl, .prodMk (Gauge.Fits.id.cost_left s.core_dash) (s.phase_fits _)⟩

omit [Coast] [Ladder] in
theorem fst_move (a : ℋ Cap) (θ : ℋ ℝ) :
    Shift Prod.fst (s.y, θ) s.y (Test.ang a) a :=
  ⟨.all rfl, .fst_proj⟩

/-! Taper in `Test`: a different cutoff than our edge-of-tape
taper. Don't need any savings from it here; likewise for the inverse-W
factors on banded edge fields. In `edge_gain` and `core_gain`, save
one working-rate factor to pay for frame writing.
-/

private theorem taper : G.Dom (s.T.taper (s.y 0)) 1 := by
  have a : Ev (0 ≤ s.T.taper (s.y 0) ∧ s.T.taper (s.y 0) ≤ 1) := by
    evt [s.valid.taper_mag] with h
    obtain ⟨l, u⟩ := h (s.y 0)
    exact ⟨(by positivity : 0 ≤ s.T.s.ℓ ^ 1000).trans l, u⟩
  dominance only [Ev.and_iff.mp a]

private theorem edge_gain : G.Dom (1 * s.T.pRad s.y) (s.echo / s.R) := by
  change G.Dom (1 * ((s.d ^ mass) ^ (1.6:ℝ) * s.σ.ℓ * (s.T.taper (s.y 0)) ^ 2 * s.R ^ (10^30:ℝ))) _
  unfold echo gain
  dominance only [s.modest.hi, s.one_R, s.ℓ_bounds.2, s.taper, s.d_pos]

private theorem core_gain : G.Dom (1 * s.T.hRad 1.5 s.y) (s.amp / s.R) := by
  change G.Dom (1 * (s.d ^ mass * s.σ.ℓ ^ (1.5:ℝ) * s.T.taper (s.y 0) * s.R ^ (10^30:ℝ))) _
  unfold amp gain
  dominance only [s.modest.hi, s.one_R, s.ℓ_bounds.2, s.taper,
    show Ev (0 < s.σ.ℓ) from s.valid.ℓ_pos]

/-! ### Fields written

Still in label coordinates; phase free in `h_clip`.
With or without edge taper.
-/

section Estimates
variable (h : s.r.Full)
include h

omit [Coast] [Ladder] in
theorem graph : s.T.Graph s.p s.g s.inc s.Q := h.graph s.ok

omit [Coast] [Ladder] in
theorem incoming : s.T.IncomingOK s.p s.inc := h.inc s.ok

theorem bounds : s.T.Bounds s.p s.Q :=
  ((s.graph h).strong s.valid s.geo (s.incoming h)).toBounds

theorem p_clip (b : Bool) (j : ℕ) :
    Jet s.p (fun q => (s.k q).p b) s.y s.pc s.edge (s.echo * s.rc ^ j) := by
  have a : Jet s.p (fun q => (s.Q q).p) s.y s.pc s.edge (s.echo / s.R * s.rc ^ j) := by
    refine Gauge.Sym.pi fun i => ((s.bounds h).p i _ s.inside j).mono (Gauge.Dom.mul ?_ .refl)
    change G.Dom (1 * s.T.pRad s.y / s.σ.W s.R s.y ^ band i) _
    dominance only [s.W, s.edge_gain]
  exact (((s.write b).cost .refl s.slow_edge).eval a).mono (by dominance only)

theorem noise_clip (b : Bool) (j : ℕ) :
    Jet s.p (fun q => (s.k q).noise b) s.y s.pc s.slow (s.echo * s.rc ^ j) := by
  have a : Jet s.p (fun q => (s.Q q).η) s.y s.pc s.slow (s.echo / s.R * s.rc ^ j) :=
    ((s.bounds h).η _ s.inside j).mono (s.edge_gain.mul .refl)
  exact ((s.write b).eval a).mono (by dominance only)

theorem h_clip (b : Bool) (j : ℕ) (θ : ℋ ℝ) :
    Jet s.p (fun q => (s.k q).h b) (s.y, θ) s.pc (Test.ang s.core)
      (s.amp * (s.rc * s.rh) ^ j) := by
  have a : Jet s.p (fun q => (s.Q q).h) (s.y, θ) s.pc (Test.ang s.core)
      (s.amp / s.R * (s.rc * s.rh) ^ j) :=
    ((s.bounds h).h _ s.inside θ j).mono (s.core_gain.mul .refl)
  have k := ((s.write b).cost .refl (s.slow_edge.trans s.edge_core)).pull (s.fst_move _ θ).lift
  exact (k.eval a).mono (by dominance only)

/-- At actual phase. Fast, but cheap clock. Retains localization gain `rc`. -/
theorem wave_clip (b : Bool) (j : ℕ) :
    Jet s.p (fun q => (s.k q).wave b) s.y s.pc s.dash (s.amp * s.rc ^ j) := by
  have p := ((s.p_clip h b j).cost .refl (s.edge_core.trans s.core_dash)).size
    (s.echo_amp.mul .refl)
  have a := (s.h_clip h b j (s.phase s.y)).pull s.phase_move.lift
  exact p.add (a.size (by dominance only [s.rh_bd]))

/-- The untapered residual on the same tape. -/
theorem residual (b : ℝ) :
    Jet s.p (fun q y => (s.g q).resid s.σ (s.Q q) 0 ((s.g q).emb y))
      s.y s.pc s.dash (s.d ^ mass / s.d * K.val ^ b) := by
  obtain ⟨j, hj⟩ := exists_nat_ge (-b)
  have m : Jet s.p (fun q => (s.g q).residWave s.σ (s.Q q))
      (s.y, s.phase s.y) s.pc (Test.ang s.core) (s.d ^ mass / s.d * K.val ^ (-(j:ℤ))) :=
    (s.graph h).resid s.valid s.geo (s.incoming h) s.inside _ _
  refine ((m.size (.mul .refl (by dominance only [hj]))).pull s.phase_move.lift).congr ?_
  simp [Tube.residWave, phase]

end Estimates

/-! ## Tapered assembly -/

/-- At a boxed site on a full and sound reel, so
the *assembly* locally reduces to writing this one tape. -/
structure Post : Prop where
  full : s.r.Full
  sound : Sound s.r
  box : s.boxed

end Site

theorem posted {r : Reel n} {e : ℋ (X 4)}
    {i : ℋ Kit.Lens} {y : ℋ (X 4)} (h : r.Full) (sound : Sound r)
    (m : r.On i y e) :
    (visit h.toValid m).Post := ⟨h, sound, m.box⟩

/-- Inputs to album writing. -/
abbrev contribution (r : Reel n) : ℋ (X n → Kit.Lens → TenF) :=
  fun q i => (r.tube i q).wave (album i).s (r.Q i q) 0

abbrev hum (r : Reel n) : ℋ (X n → Kit.Lens → TenF) :=
  fun q i => (r.tube i q).push (r.Q i q).η

namespace Site.Post
variable {s : Site n} (h : s.Post)
include h

theorem waves :
    Ev (∀ᶠ z in 𝓝 (s.p, s.e), s.r.waves z.1 z.2 =
      (s.k z.1).wave true (s.read z.1 z.2)) := by
  evt [h.sound, s.ok, h.box] with m i b
  exact (m.here i b (contribution s.r)).mono fun _ hz =>
    hz.trans ((s.k _).wave_eq true _).symm

theorem noise :
    Ev (∀ᶠ z in 𝓝 (s.p, s.e), s.r.noise z.1 z.2 =
      (s.k z.1).noise true (s.read z.1 z.2)) := by
  evt [h.sound, s.ok, h.box] with m i b
  exact (m.here i b (hum s.r)).mono fun _ hz =>
    hz.trans ((s.k _).noise_eq true _).symm

variable [Ladder] [Coast]

/-- Fast price to return to lab: additional factor of inverse depth. -/
theorem lab_wave (j : ℕ) :
    Jet s.p s.r.waves s.e (s.toll s.pc) s.rush (s.amp * s.rc ^ j) :=
  (((s.wave_clip h.full true j).cost (.more s.toll_lo) s.dash_fast).pull s.read_fast).congr
    h.waves

theorem lab_noise (j : ℕ) :
    Jet s.p s.r.noise s.e (s.toll s.pc) s.rush (s.echo * s.rc ^ j) :=
  (((s.noise_clip h.full true j).cost (.more s.toll_lo)
    (s.slow_dash.trans s.dash_fast)).pull s.read_fast).congr h.noise

theorem lab_main {c} (cover : s.pc ≼ c) :
    Jet s.p s.r.waves s.e (s.toll c) s.rush s.amp := by
  simpa only [pow_zero, mul_one] using (h.lab_wave 0).cost (cover.mul .refl) .refl

end Site.Post

/-! ### Buying down the prices -/

section
omit [Epoch]

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Remove a loss factor on plot fees by paying up to n powers in size.
Use the characterization by slices (parameter derivatives as spatial symbols). -/
theorem Jet.trade_plot {g : ℋ (X n → E → F)} {p c : ℋ (X n)} {x : ℋ E}
    {a : ℋ (ι → ℝ)} {q s t : ℋ ℝ} {l : ℕ}
    (h : Jet p g x (q • c) a s) (len : n ≤ l) (big : G.Dom (1 : ℋ ℝ) q)
    (pay : G.Dom (s * q ^ l) t) :
    Jet p g x c a t := by
  refine Gauge.sym_of_slices h.uc fun w hw => (h.slice_left w hw).mono ?_
  have nd : w.Nodup := hw
  have L : w.length ≤ l := (by simpa using nd.length_le_card : w.length ≤ n).trans len
  change G.Dom (s * (w.map fun i => q * c i).prod) _
  simp only [List.prod_map_mul, List.map_const', List.prod_replicate, ← mul_assoc]
  exact Gauge.Dom.mul (by dominance only [big, pay, L]) .refl

end

variable [Ladder] [Coast]

theorem Site.bill_cover (s : Site n) (c : ℋ (X n)) : s.toll c ≼ bill c s.d :=
  Cheaper.refl.mul (by dominance only [s.d_bd, s.d_pos])

/-- Fee high enough to cover the full speed (for wharf, trace). -/
abbrev dock : ℋ ℝ := H.val ^ 4

omit [Coast] [Ladder] in
theorem speed_dock : G.Dom speed dock := by
  unfold speed dock
  dominance only

omit [Coast] [Ladder] in
theorem gain_bd : G.Dom gain 1 := by
  unfold gain
  dominance only

/-! ## Residual for the assembled wave

On an exterior collar of the taper, exploit smallness to arbitrary
orders in K and depth reserves to pay a few extra derivatives.
-/

omit [Coast] in
theorem speed_bound : K.Bd 100 speed := by
  unfold speed
  dominance only

omit [Epoch] [Coast] [Ladder] in
theorem power_gain {a : ℋ ℝ} (h : ¬ K.Lo 0 a) (b : ℝ) :
    ∃ j : ℕ, G.Dom (a ^ j) (K.val ^ b) := by
  obtain ⟨c, hc, m⟩ := Scale.not_lo_iff.mp h
  obtain ⟨j, hj⟩ := exists_nat_ge (b / c)
  have e : j * c ≤ b := (div_le_iff_of_neg hc).mp hj
  exact ⟨j, by dominance only [m, e]⟩

namespace Site
variable (s : Site n)

/-- Collar. -/
abbrev muffled := K.Negl s.d ∨ ¬ K.Lo 0 s.rc

/-- Gain arbitrary powers by spending a depth and enough powers of rc. -/
theorem fade (h : s.muffled) (b : ℝ) :
    ∃ j : ℕ, G.Dom (s.d * s.rc ^ j) (K.val ^ b) := by
  rcases h with d|m
  · exact ⟨0, by dominance only [d]⟩
  · obtain ⟨j, c⟩ := power_gain m b
    exact ⟨j, by dominance only [c, s.d_bd]⟩

theorem muffle (h : s.muffled) (b : ℝ) :
    ∃ j : ℕ, G.Dom (s.amp * s.rc ^ j) (s.d ^ 100 * K.val ^ b) := by
  obtain ⟨j, c⟩ := s.fade h b
  refine ⟨j, ?_⟩
  unfold amp gain
  dominance only [large, s.d_pos, s.d_bd, c]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Lab (f : ℋ (X n → X 4 → F)) (size : ℋ ℝ) :=
  Jet s.p f s.e (s.toll s.pc) s.rush size

abbrev faint (b : ℝ) : ℋ ℝ := s.d ^ 50 * K.val ^ b

/-- Arbitrary smallness, with some depth kept in reserve.
Fast lab estimate. Can restore plot fees and eliminate derivative
costs through low orders (`low`, `plot`); all orders for
non-negligible depth (`high`). -/
def Tiny (f : ℋ (X n → X 4 → F)) :=
  ∀ b : ℝ, s.Lab f (s.faint b)

theorem faint_bd (b : ℝ) : G.Dom (s.faint b) (K.val ^ b) := by
  unfold faint
  dominance only [s.d_bd]

namespace Tiny
variable {s} {f : ℋ (X n → X 4 → F)} (h : s.Tiny f)
include h

private theorem buy (k : ℕ) {b c : ℝ}
    (pay : G.Dom (s.faint c * (speed / s.d)^k) (K.val ^ b)) :
    G.Sym k (uncurry f) (s.p, s.e) (Sum.elim s.pc (flat 1)) (K.val ^ b) Mask.simple.left := by
  refine ((h c).lower le_top).trade (speed / s.d) ?_ ?_
  · rintro (_|_)
    · exact .refl
    · simp only [Sum.elim_inr, flat, mul_one]
      exact .refl
  · intro j hj
    dominance only [s.toll_lo, pay, show j ≤ k from Nat.cast_le.mp hj]

theorem low (b : ℝ) :
    G.Sym 4 (uncurry f) (s.p, s.e) (Sum.elim s.pc (flat 1)) (K.val ^ b) Mask.simple.left :=
  h.buy 4 (c := b - 400) (by unfold faint; dominance only [speed_bound, s.d_bd])

theorem plot (b : ℝ) :
    G.Sym ⊤ (fun q => f q s.e) s.p s.pc (K.val ^ b) Mask.simple :=
  ((h (b-200)).trade_plot s.hr.count s.toll_lo
    (by unfold faint; dominance only [speed_bound, s.d_bd])).onBase

theorem high (b : ℝ) (d : ¬ K.Negl s.d) :
    Jet s.p f s.e s.pc (flat 1) (K.val ^ b) := by
  obtain ⟨c, hc⟩ := Scale.not_negl_iff.mp d
  refine ⟨(h b).uc, fun w _ m => ?_⟩
  have v : K.Bd (100 - c) (speed / s.d) := by dominance only [speed_bound, hc]
  let a := b - (100 - c) * w.length
  refine (h.buy w.length (c := a) ?_).bound _ le_rfl m
  unfold a
  dominance only [v, s.faint_bd (b - (100 - c) * w.length)]

end Tiny

variable {s}

omit [Coast] [Ladder] in
private theorem lab_pds {f : ℋ (X n → X 4 → F)} {t : ℋ ℝ}
    (h : s.Lab f t) (w : List (Fin 4)) :
    s.Lab (fun q => pds w (f q)) (t * (speed / s.d) ^ w.length) := by
  induction w with
  | nil => simpa
  | cons i w ih =>
    simp only [List.length_cons, pow_succ, ← mul_assoc]
    exact ih.pd_fiber i le_top

end

namespace Post
variable {s} (h : s.Post)
include h

theorem tiny_wave_pds (m : s.muffled) (w : List (Fin 4)) (hw : w.length ≤ 2) :
    s.Tiny (fun q => pds w (s.r.waves q)) := by
  intro b
  obtain ⟨j, k⟩ := s.muffle m (b - 200)
  refine (lab_pds (h.lab_wave j) w).size ?_
  unfold faint
  dominance only [speed_bound, s.d_bd, k, hw]

theorem tiny_wave (m : s.muffled) : s.Tiny s.r.waves :=
  h.tiny_wave_pds m [] (by decide)

theorem tiny_noise (m : s.muffled) : s.Tiny s.r.noise := by
  intro b
  obtain ⟨j, k⟩ := s.muffle m b
  refine (h.lab_noise j).size ?_
  unfold faint
  dominance only [k, s.echo_amp, s.d_bd]

end Post

/-! ### Host input

For the collar estimate. Ambient bounds are given with centered-lab
partials, pulled back to tape. Lift them to the lab by `read_fast`;
a simple translation identifies them with the host partials there.
This bounds the full input of F, whose denominators stay safe.
-/

abbrev host : ℋ (X n → TenF) := fun q => (s.v q).G

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Epoch] [Coast] [Ladder] in
private theorem pds_translate {f g : X 4 → F} {c : X 4}
    (h : ∀ z, f z = g (z+c)) (w : List (Fin 4)) (x : X 4) :
    pds w f x = pds w g (x+c) := by
  rw [funext h, pds_comp_add_right]

/-- Controlled symbol with genuinely bounded value. -/
private structure Lit (f : ℋ (X n → X 4 → F)) : Prop where
  jet : s.Lab f 1
  dom : ordinary.Dom (f s.p s.e) 1

namespace Lit
variable {s}
omit [Coast] [Ladder]

private theorem apply {ι : Type} [Fintype ι] {f : ℋ (X n → X 4 → ι → F)}
    (h : s.Lit f) (i : ι) : s.Lit (fun q z => f q z i) :=
  ⟨h.jet.apply i, h.dom.clm (.proj i)⟩

private theorem pi {ι : Type} [Fintype ι] {f : ℋ (X n → X 4 → ι → F)}
    (h : ∀ i, s.Lit (fun q z => f q z i)) : s.Lit f :=
  ⟨Gauge.Sym.pi fun i => (h i).jet, .pi fun i => (h i).dom⟩

end Lit

private theorem ambient {k} {f g : ℋ (X n → X 4 → F)}
    (a : ScaleGeom.AmbientAt s.T s.p s.g s.y k f)
    (eq : Ev (∀ q z, f q z = g q (z + s.c.offset))) (w) (len : List.length w ≤ k) :
    s.Lit (fun q => pds w (g q)) := by
  have e : Ev (∀ q z, pds w (f q) z = pds w (g q) (z + s.c.offset)) :=
    eq.mono fun h q => pds_translate (h q) w
  constructor
  · have u : Jet s.p (fun q y => pds w (f q) ((s.g q).emb y)) s.y
        (s.T.cheap.w s.t) s.slow 1 := by
      have k := a.high w len [] (by simp)
      simp only [List.length_nil, pow_zero, mul_one] at k
      exact k
    refine ((u.cost (s.cheap.trans (.more s.toll_lo)) (s.slow_dash.trans s.dash_fast)).pull
      s.read_fast).congr ?_
    evt [s.lab_read, e] with h e
    filter_upwards [h] with z hz
    exact ((e _ _).trans (congrArg _ hz)).symm
  · have k := a.low.bound w (by exact_mod_cast len)
    have u : ordinary.Dom (pds w (f s.p) s.z) 1 := by simpa [Pi.one_def] using! k
    exact u.congr (e.mono fun h => h _ _)

end

theorem base : Ev (∀ q, (s.g q).base = ((s.v q).center s.τ).ambient) :=
  s.draw.base

private theorem host_offset :
    Ev (∀ q z, (s.g q).base.G z = s.host q (z + s.c.offset)) := by
  evt [s.base] with e
  intro q z; rw [e]; rfl

private theorem aux_offset :
    Ev (∀ q z, (s.g q).base.a z = (s.v q).a (z + s.c.offset)) := by
  evt [s.base] with e
  intro q z; rw [e]; rfl

private theorem host_light (w) (len : List.length w ≤ 3) :
    s.Lit (fun q => pds w (s.host q)) :=
  s.ambient s.point.packed_metric s.host_offset w len

private abbrev input : ℋ (X n → X 4 → Inp ℝ) :=
  fun q => (s.v q).frozen.input (s.host q)

private theorem light : s.Lit s.input := by
  have zero : s.Lit (fun _ _ => (0 : ℝ)) :=
    ⟨Gauge.Sym.zero, Gauge.Dom.zero⟩
  have aux := s.ambient s.point.settings s.aux_offset
  apply Lit.pi
  rintro (i|⟨a, i⟩|⟨a, b, i⟩|⟨(i|⟨a, i⟩|_|_)⟩)
  · exact (s.host_light [] (by decide)).apply i
  · exact (s.host_light [a] (by simp)).apply i
  · exact (s.host_light [a, b] (by simp)).apply i
  · exact (aux [] (by decide)).apply i
  · exact (aux [a] (by simp)).apply i
  · exact zero
  · exact zero

/-- The tape problems use their own clock covector.
Here that is indeed the standard one. -/
theorem clock : Ev (∀ᶠ z in 𝓝 s.e, ∀ q,
    (s.g q).base.clock (z - s.c.offset) = dtCov) := by
  evt [s.radius, s.base] with r e
  have bound : Cyl.rad s.e < 0.75 := lt_of_le_of_lt r (by norm_num)
  filter_upwards [Cyl.continuous_rad.continuousAt.eventually (ge_mem_nhds bound)] with z rz
  intro q
  rw [e]
  change mix .inner (z - s.c.offset) = _
  apply mix_inner
  simpa [Cyl.rad, Case.offset] using rz

omit [Epoch] [Ladder] [Coast] in
private theorem clock_bil (M : Mat 4) : M.bil dtCov dtCov = M 0 0 :=
  M.bil_axis_axis 0 0

/-- Both denominators stay safe, by viewpoint of the centered geometry. -/
private theorem limit : ∃ v, Cv (s.input s.p s.e) v ∧ v.Good := by
  obtain ⟨v, cv⟩ := s.light.dom.exists_cv
  have mat : Cv (ScaleGeom.gOf (s.g s.p) s.y) (ER.unpack v.g) := by
    apply (cv.post (Inp.smooth_g v).continuousAt |>.post
      ER.continuous_unpack.continuousAt).congr_ev
    evt [s.host_offset] with h
    exact congrArg _ (h _ _).symm
  have nz {x : ℋ ℝ} {a} (h : Cv x a) (lo : ordinary.Dom (1 : ℋ ℝ) x) : a ≠ 0 := by
    rintro rfl
    exact one_ne_zero (tendsto_nhds_unique cv_const (lo.cv_zero h))
  have det := nz (mat.post Mat.continuous_det.continuousAt) s.point.g_det
  refine ⟨v, cv, det, ?_⟩
  rw [Inp.uTime, Inp.u, invTen_unpack]
  refine nz ?_ s.point.timelike
  have inv := mat.post (Mat.continuousAt_inv det)
  apply Cv.congr_ev (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp inv 0) 0)
  evt [s.clock] with h
  have e : (s.g s.p).base.clock s.z = dtCov := by
    simpa [Site.e] using h.self_of_nhds s.p
  rw [e, clock_bil]

/-! ### Local equation

Estimate in lab with this tape's host and settings. Target:
`error` (assembled change in local equation, minus assembled noise)
is Tiny. In wedge 95; first case: the collar.
-/

abbrev changeF : ℋ (X n → TenF) :=
  fun q => (s.v q).frozen.F (s.host q + s.r.waves q) - (s.v q).frozen.F (s.host q)

abbrev error : ℋ (X n → TenF) :=
  fun q => s.changeF q - s.r.noise q

private abbrev totalInput : ℋ (X n → X 4 → Inp ℝ) :=
  fun q => (s.v q).frozen.input (s.host q + s.r.waves q)

namespace Post
variable {s} (h : s.Post)
include h

private theorem change_input (m : s.muffled) :
    s.Tiny (fun q => s.totalInput q - s.input q) := by
  intro b
  have a : s.Lab (fun q => (0 : Frozen).input (s.r.waves q)) (s.faint b) := by
    unfold Frozen.input
    simp only [Frozen.data_zero]
    apply Gauge.Sym.pi
    rintro (i|⟨u, i⟩|⟨u, v, i⟩|i)
    · exact ((h.tiny_wave m) b).apply i
    · exact (h.tiny_wave_pds m [u] (by simp) b).apply i
    · exact (h.tiny_wave_pds m [u, v] (by simp) b).apply i
    · exact Gauge.Sym.zero
  have host : s.Lit s.host := s.host_light [] (by simp)
  apply a.congr
  evt [host.jet.uc 2 le_top, (h.tiny_wave m b).uc 2 le_top] with v w
  filter_upwards [v.ev_nat, w.ev_nat] with z v w
  exact sub_eq_of_eq_add' ((s.v z.1).frozen.input_add v.right w.right)

private theorem collar_error (m : s.muffled) : s.Tiny s.error := by
  intro b
  obtain ⟨v, cv, good⟩ := s.limit
  -- Work with a strictly small input error.
  have change := h.change_input m (min b (-1))
  have small : ¬ K.Lo 0 (s.faint (min b (-1))) := by
    dominance only [s.faint_bd (min b (-1)), min_le_right b (-1)]
  have k : s.Lab s.changeF (s.faint (min b (-1))) :=
    compare_small change small s.light.jet.drift cv (Inp.localF_cAt good)
  exact (k.size (by unfold faint; dominance only [min_le_left b (-1)])).sub (h.tiny_noise m b)

end Post

/-! #### Clear of taper

No collar gains needed. Use the very small untapered residual,
which after translating gives the error directly (`clear_error`).
-/

section
omit [Epoch] [Ladder] [Coast]

private theorem shift_F {A : Ambient} {a : AuxF} {f g : TenF}
    {c x : X 4} (clock : A.clock x = dtCov)
    (aux : ∀ z, A.a z = a (z+c)) (eq : ∀ z, f z = g (z+c)) :
    A.F f x = (Frozen.mk a 0 0).F g (x+c) := by
  rw [Ambient.F, Ambient.normFactor, clock, clock_bil]
  change (Frozen.mk A.a 0 0).F f x = _
  exact Frozen.F_eq_of_input (Frozen.input_eq_of_jets (fun w _ => pds_translate eq w x)
    (Frozen.data_eq_of_jets (fun w _ => pds_translate aux w x) rfl rfl))

theorem spatialize {B : X n × X 4 → Prop} {w}
    (e : ∀ᶠ z in 𝓝 w, B z) :
    ∀ᶠ z in 𝓝 w, ∀ᶠ x in 𝓝 z.2, B (z.1, x) :=
  e.eventually_nhds.mono fun _ h => (continuousAt_const.prodMk continuousAt_id).eventually h
end

abbrev residLabel : ℋ (X n → TenF) :=
  fun q y => (s.g q).resid s.σ (s.Q q) 0 ((s.g q).emb y)

omit [Ladder] [Coast] in
theorem gust_label [Cur] (q x) :
    (s.k q).wave false (s.read q x) = s.r.gust s.i q x := by
  have w := (s.k q).wave_eq false (x - s.c.offset)
  simp only [Clip.trim, Bool.false_eq_true, ↓reduceIte, one_smul] at w
  exact w

omit [Ladder] [Coast] in
theorem noise_label [Cur] (q x) :
    (s.k q).noise false (s.read q x) =
      (s.g q).push (s.Q q).η (x - s.c.offset) := by
  have n := (s.k q).noise_eq false (x - s.c.offset)
  simp only [Clip.trim, Bool.false_eq_true, ↓reduceIte, one_smul] at n
  exact n

/-- The gust (untapered wave) still satisfies the tape equation
after translation: its change in F is the noise term plus residual. -/
theorem surge_eq :
    Ev (∀ᶠ z in 𝓝 (s.p, s.e),
      s.r.surge s.i z.1 z.2 - (s.k z.1).noise false (s.read z.1 z.2) =
        s.residLabel z.1 (s.read z.1 z.2)) := by
  evt [s.lab_read, s.clock, s.host_offset, s.aux_offset] with e c val aux
  filter_upwards [e, continuousAt_snd.eventually c] with ⟨q, x⟩ w k
  change (s.g q).emb (s.read q x) + s.c.offset = x at w
  have val' (z) :
      ((s.g q).base.G + (s.g q).wave s.σ (s.Q q) 0) z =
        (s.host q + s.r.gust s.i q) (z + s.c.offset) := by
    rw [Pi.add_apply, val, Pi.add_apply]
    unfold gust
    rw [add_sub_cancel_right]
  change s.r.surge s.i q x - (s.k q).noise false (s.read q x) = s.residLabel q (s.read q x)
  rw [noise_label, residLabel, eq_sub_of_add_eq w, Tube.resid, Pi.sub_apply, Pi.sub_apply,
    shift_F (k q) (aux q) (val q), shift_F (k q) (aux q) val', sub_add_cancel]
  rfl

namespace Post
variable {s} (h : s.Post)
include h

private theorem clear_error (u : Ev (s.c.Clear s.y)) :
    s.Tiny s.error := by
  intro b
  have v := ((s.residual h.full b).cost (.more s.toll_lo) s.dash_fast).pull s.read_fast
  refine (v.size ?_).congr ?_
  · unfold faint; dominance only [large, s.d_pos, s.d_bd]
  -- Germ: wave and noise are just the untapered ones.
  evt [s.surge_eq, h.sound, s.ok, u] with j a i c
  have w : ∀ᶠ z in 𝓝 (s.p, s.e), s.r.waves z.1 z.2 = s.r.gust s.i z.1 z.2 :=
    a.clear i c (contribution s.r)
  filter_upwards [j, spatialize w, a.clear i c (hum s.r)] with z j w n
  change s.changeF z.1 z.2 - s.r.noise z.1 z.2 = s.residLabel z.1 (s.read z.1 z.2)
  rw [← j, noise_label]
  simp only [changeF, surge, Pi.sub_apply]
  refine congrArg₂ _ (congrArg₂ _ ?_ rfl) n
  exact Frozen.F_congr_at (EventuallyEq.add .rfl w) rfl

/-- Adding assembled waves changes the local equation by assembled noise
up to a tiny error. -/
theorem local_error (wedge : Ev (s.x ∈ (drum 95).wedge)) : s.Tiny s.error := by
  by_cases u : Ev (s.c.Clear s.y)
  · exact h.clear_error u
  · exact h.collar_error (s.collar wedge (Ev.not_iff.mpr u))

end Post

end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Reeling
