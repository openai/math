module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Backstage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Local phase unwrapping

Transition palettes; cf. ADS `dann`. In bright charts, the deck rules
give local phase representatives. In particular we can take phase
derivatives without reference to any branch. The phases can be unwrapped
on suitable discs and the frequencies enjoy analytic width there.
This gives tone analysis for each of the two conventions. As
applications:

* hard boost calibration in the one-color case;
* unboosted frequency direction in the single vertex case;
* the stream convention (`Streams`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo T.Glide Stave Filter
open scoped Matrix BandPrice
variable [Zoom]

namespace Roll

def Hz (g : K4 → KC) (x : K4) : K4 :=
  fun i => (difZ g x (Pi.single i 1) * star (g x)).im

theorem dot_price {ι : Type} [Fintype ι] {x y : ι → K} {p q} (a : Price p x) (b : Price q y) :
    Price (p+q) (x ⬝ᵥ y) :=
  Price.sum fun _ _ => (a _).mul (b _)

structure Sheet (g : K4 → KC) (φ : K4 → K) (x : K4) (w : ℝ) : Prop where
  hol : Hol φ (disc w x)
  eq (y) : y ∈ disc w x → g y = KC.phase (φ y)

variable {g : K4 → KC} {φ : K4 → K} {x y : K4} {w v : ℝ}

namespace Sheet
variable (u : Sheet g φ x w)
include u

theorem mono (e : w ≤ v) : Sheet g φ x v :=
  ⟨u.hol.mono (disc_anti e), fun y h => u.eq y (disc_anti e h)⟩

theorem ev : g =ᶠ[nhdsZ x] (fun y => KC.phase (φ y)) :=
  eventually_of_mem (disc_mem_nhdsZ _) u.eq

theorem unit : g x * star (g x) = 1 := by
  rw [u.eq x mem_disc_self, KC.star_def, KC.conj_phase, ← KC.phase_add,
    add_neg_cancel, KC.phase_zero]

variable [ArcTheory] [ElemTheory]

theorem d (v) : difZ g x v = g x * KC.I * ↑(difZ φ x v) := by
  rw [difZ_congr u.ev, u.eq x mem_disc_self]
  exact ((show HolAt φ x from ⟨_, u.hol⟩).hasDifZ v).phase.difZ

theorem freq (i) : Hz g x i = difZ φ x (Pi.single i 1) := by
  rw [Hz, u.d, mul_assoc (g x), mul_right_comm (g x), u.unit, one_mul]
  simp

theorem dif (v) : difZ φ x v = Hz g x ⬝ᵥ v := by
  have e : ∑ i, v i • Pi.single i (1:K) = v := by
    ext; simp [Finset.sum_apply, Pi.single_apply]
  change ((show HolAt φ x from ⟨_, u.hol⟩).difZLinear) v = _
  nth_rw 1 [← e]
  simp only [map_sum, map_smul, dotProduct, u.freq, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem diff (v) : difZ g x v = KC.I * ↑(Hz g x ⬝ᵥ v) * g x := by
  rw [u.d, u.dif]; ring

theorem localHol : HolAt g x :=
  ((show HolAt KC.phase (φ x) from ⟨_, hol_phase _⟩).comp ⟨_, u.hol⟩).congr u.ev.symm

omit [ArcTheory] [ElemTheory] in
theorem step (e : y ∈ disc w x) : Sheet g φ y w :=
  ⟨(disc_eq e).symm ▸ u.hol, (disc_eq e).symm ▸ u.eq⟩

theorem wrap : Wrap g (Hz g) w x :=
  ⟨φ, u.hol, fun y e => ⟨u.eq y e, (u.step e).dif⟩⟩

theorem holHz : Hol (Hz g) (disc w x) :=
  hol_pi_iff.mpr fun i => (u.hol.hol_difZ_const (.disc ..) _).congr
    fun _ e => ((u.step e).freq i).symm

theorem width {t} (p : ∀ y ∈ disc w x, Price (-v) (Hz g y)) (a : w ≤ t) (b : v ≤ t) :
    Hol g (disc t x) := by
  refine ((hol_phase (φ x)).comp (u.mono a).hol ?_).congr
    (fun _ e => (u.eq _ (disc_anti a e)).symm)
  intro y hy
  have d := u.hol.high_sub_of_difZ (p := -v)
    (fun z e _ q => by rw [(u.step e).dif]; simpa using dot_price (p z e) q)
    (disc_anti a hy) mem_disc_self (mem_disc.mp hy)
  exact d.mono (by linarith only [b])

variable {k : K4 → KC} {ψ : K4 → K} (r : Sheet k ψ x w)
include r
omit [ArcTheory] [ElemTheory] in
theorem mul : Sheet (g*k) (φ+ψ) x w :=
  ⟨u.hol.add r.hol, fun y e => by simp [u.eq _ e, r.eq _ e, KC.phase_add]⟩

theorem hz_mul : Hz (g*k) x = Hz g x + Hz k x := by
  funext i
  rw [Pi.add_apply, (u.mul r).freq, u.freq, r.freq]
  exact ((HolAt.hasDifZ ⟨_, u.hol⟩ _).add (HolAt.hasDifZ ⟨_, r.hol⟩ _)).difZ

end Sheet

/-- A sheet of argument to width w and frequency priced throughout
that disc at cost v. The tone thus has analytic cost at most max(w,v). -/
structure Audible (g : K4 → KC) (x : K4) (w v : ℝ) : Prop where
  sheet : ∃ φ, Sheet g φ x w
  price' : ∀ y ∈ disc w x, Price (-v) (Hz g y)

namespace Audible
variable (u : Audible g x w v)
include u

theorem price : Price (-v) (Hz g x) := u.price' _ mem_disc_self

theorem mono {w' v'} (e : w ≤ w') (p : v ≤ v') : Audible g x w' v' :=
  let ⟨_, s⟩ := u.sheet
  ⟨⟨_, s.mono e⟩, fun _ t => (u.price' _ (disc_anti e t)).mono (neg_le_neg p)⟩

theorem unit : g x * star (g x) = 1 := u.sheet.choose_spec.unit

variable [ArcTheory] [ElemTheory]

theorem diff (z) : difZ g x z = KC.I * ↑(Hz g x ⬝ᵥ z) * g x := u.sheet.choose_spec.diff z
theorem holHz : Hol (Hz g) (disc w x) := u.sheet.choose_spec.holHz
theorem wrap : Wrap g (Hz g) w x := u.sheet.choose_spec.wrap

theorem width {t} : w ≤ t → v ≤ t → Hol g (disc t x) := u.sheet.choose_spec.width u.price'

variable {k : K4 → KC} (r : Audible k x w v)
include r

theorem hz_mul : Hz (g*k) x = Hz g x + Hz k x :=
  u.sheet.choose_spec.hz_mul r.sheet.choose_spec

theorem mul : Audible (g*k) x w v := by
  obtain ⟨_, a⟩ := u.sheet
  obtain ⟨_, b⟩ := r.sheet
  refine ⟨⟨_, a.mul b⟩, fun y e => ?_⟩
  rw [(a.step e).hz_mul (b.step e)]
  exact (u.price' y e).add (r.price' y e)

end Audible

theorem hz_one (x) : Hz 1 x = 0 := by
  funext i
  rw [Hz, show difZ (1 : K4 → KC) x (Pi.single i 1) = 0 from (HasDifZ.const _).difZ]
  simp

theorem Audible.one : Audible 1 x w v :=
  ⟨⟨fun _ => 0, Hol.const _, fun _ _ => by simp⟩, fun _ _ => by rw [hz_one]; exact .zero⟩

theorem audible_pi [ArcTheory] [ElemTheory] {ι : Type} {S : Finset ι} {g : ι → K4 → KC}
    (u : ∀ i ∈ S, Audible (g i) x w v) :
    Audible (fun x => ∏ i ∈ S, g i x) x w v ∧
      Hz (fun x => ∏ i ∈ S, g i x) x = ∑ i ∈ S, Hz (g i) x := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact ⟨.one, hz_one x⟩
  | @insert i S n r =>
    rw [Finset.forall_mem_insert] at u
    obtain ⟨a, b⟩ := r u.2
    simp only [Finset.prod_insert n, Finset.sum_insert n, ← b]
    exact ⟨u.1.mul a, u.1.hz_mul a⟩

theorem liftHz [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] {U : Set K4}
    (l : Lifts g) (u : ∀ x ∈ U, Audible g x w v) : LiftsOn (Hz g) U := by
  let r := max w v
  let V := {x | Hol g (disc r x)}
  have e : U ⊆ V := fun x p => (u x p).width (le_max_left ..) (le_max_right ..)
  have g₁ : LiftsOn g V := LiftsOn.mono l (Set.subset_univ _)
  have d := g₁.difZ_local (r := r) fun _ h =>
    ⟨fun _ i => show Hol _ _ by rwa [disc_eq i], h⟩
  apply LiftsOn.mono _ e
  exact .pi fun _ =>
    ((d.comp (.pair .id (.const _)) (fun _ p => ⟨p, trivial⟩)).mul g₁.conj).im

/-! ## From chart to Cartesian frequencies -/

def play (c : Chart K) (F : Coord K → K) (x : K4) : KC :=
  ∑ j, (c.share j x : KC) * KC.phase (F (c.back j x))

def lineGrad (F : Coord K → K) (a : Coord K) : K4 :=
  fun i => difZ F a (Wing.unit i)

/-- Matching the tone in a ruling chart. -/
structure Echo (w : ℝ) (c : Chart K) (g : K4 → KC) (F : Coord K → K) : Prop where
  port : Port w c
  hol {a} : Bright (c.light a) → Hol F (disc w a)
  peal {a} : Bright (c.light a) → g (c.pos a) = KC.phase (F a)

namespace Echo
variable {c : Chart K} {F : Coord K → K} {a : Coord K}

theorem play (p : Port w c) (hol : ∀ {a}, Bright (c.light a) → Hol F (disc w a))
    (diag : ∀ {a z}, Bright (c.light a) → c.Same a z → KC.phase (F a) = KC.phase (F z)) :
    Echo w c (Roll.play c F) F := by
  refine ⟨p, hol, fun {a} h => ?_⟩
  have y := (p.at_pos h).pos
  have s : ∑ i, (c.share i (c.pos a) : KC) = 1 := by rw [← KC.ofK_sum, p.sum_share y, KC.ofK_one]
  rw [← one_mul (KC.phase _), ← s, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (p.share i (c.pos a)).1.eq_or_lt with t|t
  · simp [← t]
  · exact congrArg _ (diag h ⟨h.pos, by rwa [p.light_back y t], (p.pos_back y t).symm⟩).symm

variable [ArcTheory] (e : Echo w c g F)
include e

theorem sheet (h : Bright (c.pad x)) : ∃ φ, Sheet g φ x (w+w) := by
  have l : w ≤ w+w := le_add_of_nonneg_right e.port.fee.le
  obtain ⟨j, p⟩ := e.port.some h
  refine ⟨_, (e.hol (e.port.at_back h p)).comp
    (((e.port.back _).hol _).mono (disc_anti l)) (e.port.maps_back h p), ?_⟩
  intro y t
  have u := e.port.step h (disc_anti l t)
  have v := e.port.share_step p (disc_anti l t)
  simpa only [e.port.pos_back u.pos v.pos] using e.peal (e.port.at_back u v)

variable [ElemTheory]

theorem dot (h : Bright (c.light a)) (v) :
    Hz g (c.pos a) ⬝ᵥ difZ c.pos a v = difZ F a v := by
  obtain ⟨_, s⟩ := e.sheet (e.port.at_pos h)
  have t := ((show HolAt c.pos a from ⟨_, e.port.pos.hol a⟩).hasDifZ v).comp s.localHol
  have q := (show HolAt F a from ⟨_, e.hol h⟩).hasDifZ v
  have k := (t.congr (eventually_of_mem (disc_mem_nhdsZ _)
    (fun _ i => e.peal (e.port.wide h i)))).difZ.symm.trans q.phase.difZ
  rw [s.d, s.dif, e.peal h] at k
  exact KC.ofK_injective (mul_left_cancel₀ (mul_ne_zero (KC.phase_ne_zero _) KC.I_ne_zero) k)

theorem grad (h : Bright (c.light a)) :
    (jacChart c a)ᵀ *ᵥ Hz g (c.pos a) = lineGrad F a := by
  funext i; rw [Matrix.mulVec, dotProduct_comm]; exact e.dot h _

theorem hz (h : Bright (c.light a)) :
    Hz g (c.pos a) = ((jacChart c a)⁻¹)ᵀ *ᵥ lineGrad F a := by
  rw [← e.grad h, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    mul_eq_one_comm.mp (e.port.inverse h).1, Matrix.transpose_one, Matrix.one_mulVec]

theorem audible (pg : ∀ {a}, Bright (c.light a) → Price (-v) (lineGrad F a))
    (h : Bright (c.pad x)) : Audible g x (w+w) (v+w) := by
  refine ⟨e.sheet h, fun y hy => ?_⟩
  obtain ⟨a, t, rfl⟩ := e.port.locate (e.port.step h
    (disc_anti (le_add_of_nonneg_right e.port.fee.le) hy))
  rw [e.hz t, neg_add_rev]
  exact Price.mulVec (fun i j => (e.port.inverse t).2 j i) (pg t)

end Echo

variable [Request] [Design] [Forecast] {m : Menu}

/-! ## Soft notes -/

def pipe (b : Roll m K) (h : Hue m) (k : K) (a : Coord K) : K :=
  2 * K.pi * (k * b.mask h a.1)

abbrev softTop (m : Menu) (f : ℝ) := f * (db m * c 9)
abbrev hardTop (m : Menu) (f : ℝ) := f * hardCap m

namespace Climate
open Temper
variable [Pen.Press] {b : Roll m K} {f : ℝ} (r : b.Climate f)
  {s : Score m K} {h : Hue m} {a : Coord K}
include r

theorem pipe_meets {k} (i : IntK k) :
    Echo (width f h) (b.chart h) (play (b.chart h) (b.pipe h k)) (b.pipe h k) :=
  .play (r.port h) (fun p => (Hol.const _).mul ((Hol.const k).mul (r.mask p)))
    (fun p t => by
      rw [pipe, pipe, ← KC.wave, ← KC.wave, KC.wave_eq_wave_iff, ← mul_sub]
      exact i.mul (r.duplicate p t).mask)

theorem ping_meets (h) : Echo (width f h) (b.chart h) (b.ping h) (b.pipe h 1) := by
  have e : b.ping h = play (b.chart h) (b.pipe h 1) := by
    funext x; simp only [play, pipe, one_mul]; rfl
  rw [e]; exact r.pipe_meets .one

theorem soft_meets (i : IntK (s.mask h)) :
    Echo (width f h) (b.chart h) (b.voice s false h) (b.pipe h (s.mask h)) :=
  r.pipe_meets i

theorem ping_spin (p : b.Lit h a) :
    b.ping h ((b.chart h).pos a) = KC.wave (b.mask h a.1) := by
  rw [(r.ping_meets h).peal p, pipe, one_mul]; rfl

theorem pipe_grad (p : b.Lit h a) (k) :
    lineGrad (b.pipe h k) a = k • b.pingChart h a := by
  funext j
  have d := ((HasDifZ.const (2*K.pi)).mul
    ((HasDifZ.const k).mul (r.mask_diff p (Wing.unit j)))).difZ
  unfold lineGrad pipe
  rw [d, pingChart, r.turn]
  fin_cases j <;> simp [penMask, Wing.unit, ctr] <;> ring

theorem ping_price (h a) : Price (-(f * h.mask)) (b.pingChart h a) := by
  rw [pingChart, r.turn]
  let z := -(f*h.mask)
  have d : Price z (b.fix h ((b.spindle h).center a.1)) :=
    (r.marks.fix h _).mono (by unfold z; eprice [r.pos])
  have p : Price 0 b.pitch := r.pitchTag.price.mono (by eprice [r.pos])
  unfold z at d
  ezprice [d, p, r.softTag h]

theorem wide2 (h : Hue m) : width f h + width f h ≤ Roll.aperture f h := by
  eprice [r.pos]

theorem scope_le (h : Hue m) : width f h + width f h ≤ scope m f := by eprice [r.pos]

variable [ArcTheory] [ElemTheory]

theorem ping_chart (p : b.Lit h a) :
    (b.jac h a)ᵀ *ᵥ b.pingHz h ((b.chart h).pos a) = b.pingChart h a := by
  simpa only [r.pipe_grad p, one_smul] using! (r.ping_meets h).grad p

theorem ping_note (p : b.On h x) :
    Audible (b.ping h) x (Roll.aperture f h) (f * h.mask + Roll.aperture f h) :=
  ((r.ping_meets h).audible (v := f*h.mask)
    (fun g => by rw [r.pipe_grad g, one_smul]; exact r.ping_price _ _) p).mono
      (r.wide2 h) (by gcongr; exact r.aperture h)

theorem soft_hz (i : IntK (s.mask h)) (p : b.On h x) :
    Hz (b.voice s false h) x = s.mask h • b.pingHz h x := by
  obtain ⟨a, g, rfl⟩ := (r.port h).locate p
  change _ = _ • Hz (b.ping h) _
  rw [(r.soft_meets i).hz g, (r.ping_meets h).hz g, r.pipe_grad g, r.pipe_grad g,
    one_smul, Matrix.mulVec_smul]

theorem soft_note (i : Harmonic f h (s.mask h)) (p : b.On h x) :
    Audible (b.voice s false h) x (scope m f) (softTop m f) := by
  refine ((r.soft_meets i.1).audible (v := f*h.band.cap + f*h.mask) ?_ p).mono
    (r.scope_le h) (by eprice [r.pos])
  intro a g
  rw [r.pipe_grad g, neg_add]
  exact i.2.smul (r.ping_price _ _)

theorem ping_lifts [TransferTheory] [FilterTheory] (h) :
    LiftsOn (b.pingHz h) {x | b.On h x} :=
  liftHz ⟨_, r.copy.choose_spec.ping h⟩ (fun _ => r.ping_note)

end Climate

/-! ## Hard notes -/

def snare (b : Roll m K) (s : Score m K) (part : Bool) (h : Hue m) : K4 → KC :=
  play (b.chart h) (b.bass part h (s.hard h))

/-- Contribution of one hard color (part=true for the secular
convention, false for additive). -/
def stroke (b : Roll m K) (s : Score m K) (part : Bool) (h : Hue m) : K4 → K4 :=
  Hz (b.snare s part h)

def brass (b : Roll m K) (s : Score m K) (part : Bool) (x : K4) : KC :=
  ∏ h ∈ s.pegs, b.snare s part h x

/-- Whole hard frequency. -/
def rumble (b : Roll m K) (s : Score m K) (part : Bool) : K4 → K4 :=
  Hz (b.brass s part)

/-- Dilation from one boost scale to a coarser one,
renormalizing frequencies to preserve the longitudinal entry. -/
def taper (z : K) : Geo.Mat K :=
  Matrix.diagonal ![1, z, z, z^2]

omit [Request] [Design] [Forecast] in
theorem taper_eq {z : K} (h : z ≠ 0) : taper z = z^2 • stretch z⁻¹ := by
  rw [stretch, taper, ← Matrix.diagonal_smul]
  congr 1
  ext i; fin_cases i <;> simp <;> field_simp

namespace Climate
open Temper
variable [Pen.Press] {b : Roll m K} {f : ℝ} (r : b.Climate f)
  {s : Score m K} {h : Hue m} {a : Coord K}
include r

theorem hard_meets (k : s.Keys) (part h) :
    Echo (width f h) (b.chart h) (b.snare s part h) (b.bass part h (s.hard h)) := by
  refine .play (r.port h) (fun g => r.hol_bass g part _) ?_
  intro _ _ p d
  have e := r.duplicate p d
  cases part
  · exact Seam.phase_eq (e.music _ (k.knot h) (k.tick h))
  · exact Seam.phase_eq (e.song _ (k.knot h) (k.tick h))

theorem loop (k : s.Keys) (p : b.Lit h a) :
    b.loop s h ((b.chart h).pos a) = KC.phase (b.music h (s.hard h) a) :=
  (r.hard_meets k false h).peal p

theorem voice (k : s.Keys) (p : b.Lit h a) (red) :
    b.voice s red h ((b.chart h).pos a) = b.sing s red h a :=
  match red with
  | true => (r.hard_meets k true h).peal p
  | false => (r.soft_meets (k.mask h)).peal p

theorem stretch_line (h F a) :
    stretch b.alpha *ᵥ lineGrad F a = b.hard h • b.keyGrad h F a := by
  funext i
  rw [stretch, Matrix.mulVec_diagonal, Pi.smul_apply, keyGrad, smul_eq_mul,
    mul_div_cancel₀ _ (r.hardTag h).low.ne_zero]; rfl

theorem alpha_ne : b.alpha ≠ 0 := r.alphaTag.low.ne_zero

theorem taper_line (h F a) :
    lineGrad F a = (b.hard h / b.alpha^2) • (taper b.alpha *ᵥ b.keyGrad h F a) := by
  rw [taper_eq r.alpha_ne, Matrix.smul_mulVec, ← mul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ r.alpha_ne), ← Matrix.mulVec_smul,
    ← r.stretch_line, Matrix.mulVec_mulVec, stretch_inv r.alpha_ne, Matrix.one_mulVec]

theorem alpha_taper : Price 0 (taper b.alpha) := by
  unfold taper
  have e : Price 0 ![1, b.alpha, b.alpha, b.alpha^2] := by ezprice [r.alphaTag, r.pos]
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact e _
  · exact .zero

theorem cane_tag (h) : ExactPrice (-cane m f) (b.hard h / b.alpha^2) := by
  ezprice [r.hardTag h, r.alphaTag]

variable [ArcTheory] [ElemTheory]

theorem stroke_pos (k : s.Keys) (p : b.Lit h a) (part) :
    stretch b.alpha *ᵥ ((b.jac h a)ᵀ *ᵥ b.stroke s part h ((b.chart h).pos a)) =
      b.hard h • b.bassGrad part h (s.hard h) a := by
  change _ *ᵥ ((jacChart _ _)ᵀ *ᵥ Hz _ _) = _
  rw [(r.hard_meets k part h).grad p, r.stretch_line h]
  rfl

theorem hard_note_of_price (k : s.Keys) (p : b.On h x) {part}
    (q : ∀ {a}, b.Lit h a → Price 0 (b.bassGrad part h (s.hard h) a)) :
    Audible (b.snare s part h) x (scope m f) (hardTop m f) := by
  refine (((r.hard_meets k part h).audible (v := cane m f) ?_ p).mono
    (r.scope_le h) (by
      have e : width f h ≤ f * (db m * c 7) := by eprice [r.pos]
      unfold cane hardTop hardCap
      rw [mul_add f (_+_)]; gcongr))

  intro a g
  rw [r.taper_line h]
  simpa using! (r.cane_tag h).price.smul (r.alpha_taper.mulVec (q g))

theorem hard_note (u : b.Range f s) (p : b.On h x) (part) :
    Audible (b.snare s part h) x (scope m f) (hardTop m f) :=
  r.hard_note_of_price u.streamRange.keys p
    (fun g => r.grad_price g (u.hard h).1 (u.hard h).2 part)

/-! ## The two hard conventions and the mask stream -/

theorem brass_note (u : b.Range f s) (p : b.Live s true x) (part) :
    Audible (b.brass s part) x (scope m f) (hardTop m f) :=
  (audible_pi (S := s.pegs) fun h e => r.hard_note u (p h e) part).1

theorem rumble_sum (u : b.Range f s) (p : b.Live s true x) (part) :
    b.rumble s part x = ∑ h ∈ s.pegs, b.stroke s part h x :=
  (audible_pi (S := s.pegs) fun h e => r.hard_note u (p h e) part).2

omit [ArcTheory] [ElemTheory] [Pen.Press] r in
theorem rumble_zero (z : s.pegs = ∅) (part x) : b.rumble s part x = 0 := by
  unfold rumble brass
  simp only [z, Finset.prod_empty]
  exact hz_one x

theorem mask_note (u : b.StreamRange f s) (p : b.Live s false x) :
    Audible (b.tone s false) x (scope m f) (softTop m f) :=
  (audible_pi (S := s.masks) fun h e => r.soft_note (u.mask h) (p h e)).1

theorem masks (u : b.Range f s) (p : b.Live s false x) :
    b.mom s false x = ∑ h ∈ s.masks, s.mask h • b.pingHz h x :=
  (audible_pi (S := s.masks) fun h e => r.soft_note (u.mask h) (p h e)).2.trans
    (Finset.sum_congr rfl fun h e => r.soft_hz (u.mask h).1 (p h e))

section
omit [ArcTheory] [ElemTheory]

theorem top_le : softTop m f ≤ hardTop m f := by eprice [r.pos]
theorem breadth_le : scope m f ≤ breadth m f := by eprice [r.pos]
theorem breadth_top : breadth m f ≤ softTop m f := by eprice [r.pos]
theorem ceiling : hardTop m f ≤ f * Spice.ceiling m := by eprice [r.pos]
theorem scope_top : scope m f ≤ softTop m f := r.breadth_le.trans r.breadth_top
theorem scope_ceiling : scope m f ≤ f * Spice.ceiling m :=
  r.scope_top.trans (r.top_le.trans r.ceiling)

theorem tone_lifts (k : s.Keys) (red) : Lifts (b.tone s red) :=
  ⟨_, r.copy.choose_spec.tone (k.snap (.rep s)) red⟩

theorem additive_lifts (k : s.Keys) : Lifts (b.additive s) :=
  ⟨_, r.copy.choose_spec.additive (k.snap (.rep s))⟩

end

theorem tone_note (u : b.Range f s) {red} (p : b.Live s red x) :
    Audible (b.tone s red) x (scope m f) (f * (if red then hardCap m else db m * c 9)) :=
  match red with
  | true => r.brass_note u p true
  | false => r.mask_note u.streamRange p

theorem masquerade (u : b.Range f s) (p : b.Live s false x) :
    Hol (b.tone s false) (disc (softTop m f) x) :=
  (r.mask_note u.streamRange p).width r.scope_top le_rfl

theorem plays (u : b.Range f s) (red) : PlaysTone b f s red where
  voice _ _ p := r.voice u.streamRange.keys p red
  lifts := r.tone_lifts u.streamRange.keys red
  live_unit _ p := (r.tone_note u p).unit
  live_width _ p := (r.tone_note u p).width r.scope_ceiling
    (by split; exact r.ceiling; exact r.top_le.trans r.ceiling)
  live_diff _ p := (r.tone_note u p).diff
  live_hol _ p := (r.tone_note u p).holHz.mono (disc_anti r.breadth_le)
  live_price _ p := (r.tone_note u p).price

theorem width_stream (u : b.StreamRange f s) (p : b.Shining s x) :
    Hol (b.stream s) (disc (f * Spice.ceiling m) x) := by
  have t (h) (e : h ∈ s.allHard) : Audible (b.loop s h) x (scope m f) (hardTop m f) := by
    have ne : s.hard h ≠ 0 := by
      simpa only [Score.allHard, Finset.mem_filter, Finset.mem_univ, true_and] using e
    have z : s h ≠ 0 := fun g => ne (congrArg Prod.fst g)
    exact r.hard_note_of_price (part := false) u.keys (p h z) (fun g => r.grad_stream g (u.hard h))
  exact ((audible_pi t).1.width r.scope_ceiling r.ceiling).mul
    ((r.mask_note u (p.live false)).width r.scope_ceiling (r.top_le.trans r.ceiling))

theorem decodes [TransferTheory] [FilterTheory] (u : b.Range f s)
    (hh : s.pegs.Nonempty → ClearHard b f s (b.rumble s false)) : b.Decodes f s where
  matchLine _ _ := r.loop u.streamRange.keys
  lifts := r.additive_lifts u.streamRange.keys
  width _ p := (r.brass_note u p false).width r.scope_ceiling r.ceiling
  unwrap _ p := (r.brass_note u p false).wrap
  hol _ p := (r.brass_note u p false).holHz

  liftsHz := liftHz (r.additive_lifts u.streamRange.keys) (fun _ p => r.brass_note u p false)
  price _ p := (r.brass_note u p false).price
  mute z := rumble_zero z false
  hard := hh

/-! ## Single-color hard normalization -/

omit [ArcTheory] [ElemTheory] [Pen.Press] r in
theorem rumble_single (e : s.pattern = .single) (part) :
    b.rumble s part = b.stroke s part s.anchor := by
  unfold rumble brass stroke
  simp only [Score.single_iff.mp e, Finset.prod_singleton]

variable (u : b.Range f s)
include u

theorem boost_one (e : s.pattern = .single) (p : b.Lit s.anchor a) :
    b.boost s a = (b.ratio s)⁻¹ • b.bassGrad true s.anchor (s.hard s.anchor) a := by
  rw [boost, show s.leading = true by simp [Score.leading, e],
    show b.mom s true = _ from rumble_single (b := b) e true,
    freq, beta, base, e]
  change (b.hard s.anchor * _)⁻¹ • ((_ * stretch b.alpha)ᵀ *ᵥ _) = _
  rw [Matrix.transpose_mul, stretch_symm, ← Matrix.mulVec_mulVec,
    r.stroke_pos u.streamRange.keys p, mul_inv_rev, ← mul_smul, mul_assoc,
    inv_mul_cancel₀ (r.hardTag _).low.ne_zero, mul_one]

omit [ArcTheory] [ElemTheory] in
theorem weighted (sec : s.sec) (g) :
    let d := s.hard s.anchor
    b.ratio s • b.model s g =
      (d.count * b.weight s.anchor d.pool d.vertex 1 d.slot) • ray g (b.vel d.pool d.vertex) := by
  rw [r.follows u sec g, ratio, ite_eq_left sec, ← mul_smul]
  dsimp only
  rw [mul_left_comm, div_mul_cancel₀ _ (r.refTag _ _).low.ne_zero]

theorem boost_single (e : s.pattern = .single) (p : b.Lit s.anchor a) :
    Price ((if s.sec then f * Spice.hard m else 0) + tol m f)
      (b.boost s a - b.model s (b.gInv s.anchor a)) := by
  rw [r.boost_one u e p]
  obtain ⟨t, v⟩ := u.hard s.anchor
  split
  · rename_i sec
    let G := b.gInv s.anchor a
    change Price _ (_ - b.model s G)
    rw [← inv_smul_smul₀ (r.ratio_pos u).ne' (b.model s G),
      r.weighted u sec, ← smul_sub]
    have rp : Price 0 (b.ratio s)⁻¹ := by ezprice [r.ratio_tag u]
    simpa using! rp.smul (r.grad_sec p t v (Score.sec_iff.mp sec).2).err
  · rw [ratio, ite_eq_right ‹_›, inv_one, one_smul, model, e, zero_add]
    exact (r.grad_plane p t v true).err.mono (by eprice [r.pos])

end Climate

section
omit [Request] [Design] [Forecast]

theorem taper_long {z : K} {v : K4} {l : K} (w : ℝ)
    (vz : Price w z) (pos : 0 ≤ w) (p : Price 0 v) (e : Price w (v 0 - l)) :
    Price w (taper z *ᵥ v - ![l, 0, 0, 0]) := by
  have v1 := vz.mul (p 1)
  have v2 := vz.mul (p 2)
  have v3 := ((vz.mul (vz.mono pos)).mul (p 3))
  intro i; fin_cases i
  all_goals simp [taper, pow_two, Matrix.mulVec_diagonal]
  · exact e
  · simpa using v1
  · simpa using v2
  · simpa using v3

end

namespace Climate
open Temper
variable [Pen.Press] {b : Roll m K} {f : ℝ} (r : b.Climate f)
  {s : Score m K} (u : b.Range f s) (sec : s.sec) {a : Coord K}
include r u sec

theorem trunk : b.trunk (s.hard s.anchor) = b.mass (s.hard s.anchor) := by
  rw [← plane_zero _ _ 1, r.plane_vertex (u.hard s.anchor).1.teeth (Score.sec_iff.mp sec).2]
  simp [ray, Roll.trunk]

theorem trunk_tag : ExactPrice 0 (b.trunk (s.hard s.anchor)) := by
  have a := (Score.sec_iff.mp sec).2
  rw [r.trunk u sec]
  refine ⟨r.mass_price (u.hard s.anchor).1, r.mass_low (u.hard s.anchor).1
    (Hard.play_of_sec a) (Hard.sec_normal a)⟩

theorem reed_tag : ExactPrice (-cane m f) (b.reed s) := by
  simpa using! (r.cane_tag s.anchor).mul (r.trunk_tag u sec)

variable [ArcTheory] [ElemTheory] (p : b.Lit s.anchor a) (part : Bool)
include p

theorem reed_normal :
    (b.reed s)⁻¹ • b.rumble s part ((b.chart s.anchor).pos a) =
      ((b.jac s.anchor a)⁻¹)ᵀ *ᵥ ((b.trunk (s.hard s.anchor))⁻¹ •
        (taper b.alpha *ᵥ b.bassGrad part s.anchor (s.hard s.anchor) a)) := by
  rw [rumble_single (Score.sec_iff.mp sec).1, stroke,
    (r.hard_meets u.streamRange.keys part s.anchor).hz p, r.taper_line s.anchor]

  rw [← Matrix.mulVec_smul, reed, mul_inv_rev, mul_smul,
    inv_smul_smul₀ (r.cane_tag _).low.ne_zero]
  rfl

theorem axis : Price (f * (db m * c 10))
    ((b.reed s)⁻¹ • b.rumble s part ((b.chart s.anchor).pos a) -
      ((b.jac s.anchor a)⁻¹)ᵀ *ᵥ Pi.single 0 1) := by
  rw [r.reed_normal u sec p, ← Matrix.mulVec_sub,
    ← inv_smul_smul₀ (r.trunk_tag u sec).low.ne_zero ((Pi.single 0 1 : K4)), ← smul_sub]
  have J : Price (-width f s.anchor) ((b.jac s.anchor a)⁻¹)ᵀ :=
    fun i j => ((r.port _).inverse p).2 j i
  have T : Price 0 (b.trunk (s.hard s.anchor))⁻¹ := by ezprice [r.trunk_tag u sec]
  obtain ⟨m₁, m₂⟩ := u.hard s.anchor
  have g := r.grad_plane p m₁ m₂ part
  rw [show b.trunk (s.hard s.anchor) • (Pi.single 0 1 : K4) =
      ![b.mass (s.hard s.anchor), 0, 0, 0] by
        rw [r.trunk u sec]; ext i; fin_cases i <;> simp]
  refine (J.mulVec (T.smul (taper_long (f * (db m * c 11))
    (r.alphaTag.price.mono (by eprice [r.pos])) (by eprice [r.pos]) g.left ?_))).mono
    (by eprice [r.pos])
  rw [← plane_zero _ _ (b.gInv s.anchor a)]
  exact (g.apply 0).err.mono (by eprice [r.pos])

omit p sec u in
theorem streams : b.Streams f where
  lanes := r.lanes
  lifts := r.copy.choose_spec.stream_lifts
  width := r.width_stream
  loop k _ _ := r.loop k
  voice k red _ _ p := r.voice k p red
  locate p := (r.port _).locate p
  reed _ := r.reed_tag
  axis _ u sec _ p := ⟨r.axis u sec p false, r.axis u sec p true⟩

end Climate
end Roll

attribute [local instance] Mark.makeFlute

omit [Zoom] in
theorem makeStreams [Request] [Design] [Forecast] [Pen.Press] [Camera] [CameraLaw]
    [ArcTheory] [ElemTheory] [ChartTheory] [PocketTheory] [Return] :
    G.Streams where
  streams r := r.sound.climate.streams

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Head.makeStreams

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
