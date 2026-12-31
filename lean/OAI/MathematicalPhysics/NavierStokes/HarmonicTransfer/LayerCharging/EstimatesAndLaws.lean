module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stage
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.TwoSizeChargesForCharging
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousStripCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField
open scoped FastPack

/-! ## Budgets -/

abbrev thin : ℝ := scalePowerNorm (-2.999)
abbrev slip : ℝ := scalePowerNorm (-1.998)

abbrev sticker : ℝ := scalePowerNorm (-100000)
abbrev ceiling : ℝ := scalePowerNorm (-0.849)

/-- Oscillation factor allowed on velocities. -/
abbrev veer := scalePowerNorm (-90000)

theorem sticker_nonneg : 0 ≤ sticker := Real.exp_nonneg _
theorem sticker_le_veer : sticker ≤ veer := by trop []
theorem veer_small : veer ≤ 1 := by trop []
theorem veer_nonneg : 0 ≤ veer := Real.exp_nonneg _
theorem sticker_small : sticker ≤ 1 := sticker_le_veer.trans veer_small
theorem ceiling_small : ceiling ≤ 1 := by trop []
theorem vmax_ge : 1 ≤ vmax := by trop []

variable [Scale] [Params] [FarApart]

theorem Token.mul_gain {d x f b M g N} (h : Token d x f (gain b) M) (k : Token d x g veer N) :
    Token d x (f * g) (gain b) (M * N) :=
  h.mul_le k (by unfold gain; split <;> trop []) le_rfl (by unfold gain; split <;> trop [])

/-!
## Input to the through solve

Paper II A4+A6. This is the momentum-solver interface the through solve
will use *in order to solve*. It does not include properties which will
only matter afterwards (e.g., using the equations on an active strand
to get actual Euler; positivity).
-/

section

def Face.pt (F : Face) (p : SkinPt) (e : 𝓡) : PlainPt := ((p, F.y), F.atQ e)

omit [Params] [FarApart] in
theorem Face.center_mem : ‖(0 : 𝓡)‖ ≤ qBand.margin := by
  rw [norm_zero]; exact (qBand.radius_pos.le.trans qBand.radius_le)

theorem Face.pad {F : Face} (hy : F.y ∈ yBand.dom) {p} (hp : p ∈ skin.dom) {e : 𝓡}
    (he : ‖e‖ ≤ qBand.margin) :
    F.pt p e ∈ plain.dom := ⟨⟨hp, hy⟩, F.atQ_mem he⟩

/-- Inner or outer bank. -/
def Face.End (F : Face) : Prop := F = .first ∨ F = .last

def SeamP (F F' : Face) (f f' : Plain) : Prop :=
  ∀ p ∈ skin.dom, ∀ e, ‖e‖ ≤ qBand.margin → f (F.pt p e) = f' (F'.pt p e)

variable [Choir]

abbrev Face.dial (F : Face) := Choir.dial F.block F.strip

/-- Only used where there really is no angular dependence. -/
def Seam (F F' : Face) (f f' : Echo) : Prop :=
  SeamP F F' (F.dial.avg f) (F'.dial.avg f')

def SeamCo (F F' : Face) (f f' : Coeff) : Prop :=
  Seam F F' f.a f'.a ∧ Seam F F' f.b f'.b ∧ Seam F F' f.i f'.i

def SeamNote (F F' : Face) (n n' : Note) : Prop :=
  Seam F F' n.u n'.u ∧ Seam F F' n.D n'.D

variable [MovingLoop]

structure BankEquation (F : Face) (u H : Plain) : Prop where
  join (ξ : 𝓡) : u (F.pt (ChargingGeometry.join, ξ) 0) = 0
  tiny : ∀ p ∈ skin.dom, ‖u (F.pt p 0)‖ ≤ scalePowerNorm (-0.84)
  equation : ∀ p ∈ skin.dom,
    (TrigonometricField.dt (metric * u) + TrigonometricField.dz H : Plain) (F.pt p 0) = 0

structure Draft (slow : Bool) (d : Dial) (h : Coeff) : Prop where
  voice : Co.All (Voice slow d) h
  cost : ∀ x ∈ plain.dom, Co.All (fun f => Token d x f sticker ceiling) h

variable [Protocol] [Play] [Riff]

structure Ticket (slow red : Bool) (l : Load) (c : 𝓡) (b : Block) (s : Strip)
    (h : Coeff) : Prop where
  valid : Valid slow red l
  cal : ‖c - 1‖ ≤ ceiling
  draft : Draft slow (dial b s) h

abbrev playOn (l : Load) (c : 𝓡) (b : Block) (s : Strip) (h : Coeff) :=
  play b s (l.2 b s) c h

/-- Budgets m for width and v for speed. -/
structure NoteCost (b : Block) (s : Strip) (n : Note) (x : PlainPt) (m v : ℝ) : Prop where
  u : Token (dial b s) x n.u veer v
  D : Token (dial b s) x n.D (gain b) (MovingLoop.weight (point x) * m)

structure Price (slow red : Bool) (b : Block) (s : Strip) (n : Note) : Prop where
  u : Voice slow (dial b s) n.u
  D : Voice slow (dial b s) n.D
  cost : ∀ x ∈ plain.dom, NoteCost b s n x thin vmax
  tail : ¬ b < .reserve → ∀ q ∈ qBand.dom, ∃ v, 1 ≤ v ∧ v ≤ vmax ∧
    ∀ x ∈ plain.dom, x.2 = q → NoteCost b s n x (purse red * scalePowerNorm 0.001 / v ^ 2) v
  k : Clear slow (dial b s).qRate n.k
  k_le : ‖n.k‖ ≤ 1
  k_eq : ∀ x ∈ plain.dom, x.2 ∈ (dial b s).ang →
    n.k x = stride n.phase x + (dial b s).period • (invG : Plain) x
  phase : Clear false (dial b s).qRate n.phase
  phase_le : ‖n.phase‖ ≤ scalePowerNorm 3
  tuned : Tuned b s n.phase

class PlayPrice : Prop where
  stress {slow red l} : Valid slow red l → ‖l.1‖ ≤ scalePowerNorm (-90)
  thread_clear (slow b s) : Clear slow (dial b s).qRate (thread b s)
  thread_le (b s) : ‖thread b s‖ ≤ 1
  thread_end {F : Face} : F.End →
    ∀ p ∈ skin.dom, thread F.block F.strip (F.pt p 0) = 0
  thread_seam {F F' : Face} : Kiss F F' →
    SeamP F F' (thread F.block F.strip) (thread F'.block F'.strip)

  face_off (F : Face) {e : 𝓡} : ‖e‖ ≤ qBand.margin → F.atQ e ∉ F.dial.ang
  bare_tail (b s) : ¬ b < .reserve → (dial b s).Bare

  price {slow red l c b s h} : Ticket slow red l c b s h →
    Price slow red b s (playOn l c b s h)
  bank_equation {F : Face} {slow red l c h} : Ticket slow red l c F.block F.strip h → F.End →
    let u := (playOn l c F.block F.strip h).u
    BankEquation F (F.dial.avg u) (F.dial.avg (h.flux u))
  seam {F F' : Face} {slow red l c h h'} :
    Ticket slow red l c F.block F.strip h → Ticket slow red l c F'.block F'.strip h' →
    Kiss F F' → SeamCo F F' h h' →
    SeamNote F F' (playOn l c F.block F.strip h) (playOn l c F'.block F'.strip h')
  play_disc {slow red b s} {l : 𝓡 → Load} {c : 𝓡 → 𝓡} {h : 𝓡 → Coeff} :
    Disc l → Disc c → Disc h →
    (∀ z, ‖z‖ < 1 → Ticket slow red (l z) (c z) b s (h z)) →
    Note.Disc (fun z => playOn (l z) (c z) b s (h z))

namespace Ticket
export PlayPrice (price bank_equation seam)
end Ticket

end

/-!
## Estimates for geometric symbols

Paper II A4.4. Evaluation of chart symbols has good symbolic
rates and costs, even with lifted angle. We state these estimates
on an ample tube. We'll have more precise costs when the symbol vanishes
on the reference graph, etc. See also character testing.
-/

open MovingLoop

variable [MovingLoop]

section

open Pack

abbrev spanCost (p : SkinPt) := ‖r p‖ ^ 2 * scalePowerNorm (-0.1)

/-- Allowances on graph and arclength derivative, for the Skin version. -/
structure Site (slow : Bool) (y z : Skin) : Prop where
  y_ok : Clean slow y
  z_ok : Clean slow z
  y_le : ∀ p ∈ skin.dom, ‖y p‖ ≤ spanCost p
  z_le : ∀ p ∈ skin.dom, ‖z p‖ ≤ spanCost p

structure StageSpot (slow : Bool) (d : Dial) (y z : Echo) : Prop where
  y_ok : Voice slow d y
  z_ok : Voice slow d z
  y_le : ∀ x ∈ plain.dom, Token d x y sticker (spanCost (point x))
  z_le : ∀ x ∈ plain.dom, Token d x z sticker (spanCost (point x))

def aimSector (χ : Label →+ 𝓡) (y z : Echo) (x : PlainPt × 𝓡) : Off :=
  aim (point x.1) (cre (sector χ y x)) (cre (sector χ z x))

variable [Meter]

class MeterLaw : Prop where
  index {s y z f} : Site s y z → Symbol f →
    Clean s (indexHat f y z)
  index_apply {s y z f} : Site s y z → Symbol f → ∀ p ∈ skin.dom,
    indexHat f y z p = cOfReal (f (aim p (cre (y p)) (cre (z p))))
  index_disc {s f} {y z : 𝓡 → Skin} : Symbol f → Disc y → Disc z →
    (∀ x, ‖x‖ < 1 → Site s (y x) (z x)) →
    Disc (fun x => indexHat f (y x) (z x))

  voice {s d y z f} : StageSpot s d y z → Symbol f →
    Voice s d (meter f y z)
  token {s d y z f} : StageSpot s d y z → Symbol f →
    ∀ x ∈ plain.dom, Token d x (meter f y z) sticker 1
  diff {s d y z y' z' f x M} : StageSpot s d y z → StageSpot s d y' z' → Symbol f →
    x ∈ plain.dom →
    Token d x (y - y') sticker M → Token d x (z - z') sticker M →
    Token d x (meter f y z - meter f y' z') sticker (M / ‖r (point x)‖ ^ 2)
  meter_disc {s d f} {y z : 𝓡 → Echo} : Symbol f → Disc y → Disc z →
    (∀ x, ‖x‖ < 1 → StageSpot s d (y x) (z x)) →
    Disc (fun x => meter f (y x) (z x))
  meter_sing {s y z f} : Site s y z → Symbol f →
    meter f (sing y) (sing z) = sing (indexHat f y z)

  /- Character test -/
  aimSector_mem {s d y z} : StageSpot s d y z → ∀ χ, ∀ x ∈ drum.dom,
    aimSector χ y z x ∈ offTube
  sector_meter {s d y z f} : StageSpot s d y z → Symbol f → ∀ χ, ∀ x ∈ drum.dom,
    sector χ (meter f y z) x = cOfReal (f (aimSector χ y z x))

namespace Site
export MeterLaw (index index_apply meter_sing)
end Site

namespace StageSpot
export MeterLaw (voice token diff sector_meter aimSector_mem)
end StageSpot

export MeterLaw (index_disc meter_disc)

end

section

/-! ## Guarantees at independent angle -/

variable [MovingLoop.Wind] [Meter] [Choir] [Protocol] [Play] [Riff]

namespace Reel

variable (d : Reel)

/-- Geometric quantities lifted to the graph, at independent angle. -/
def read (f : MovingLoop.Off → 𝓡) : Echo := meter f d.y d.z

/-- Physical radius. -/
def rr : Echo := sing radius * d.read rHat

/-- Wind coordinate speed. -/
def drift : Echo := sing radius ^ 2 * d.read vHat

/-- Induced tangential speed coefficient. -/
def b : Echo := d.v - d.drift

/-- Covariant transverse induced velocity. -/
def cross : Echo :=
  d.read mHat * d.b + sing invR ^ 2 * d.read nHat * d.g

end Reel

namespace Log

abbrev yi (h : Log) := h.offer.1.1

/-- Outer graph. -/
def yo (h : Log) := h.yi + h.offer.1.2

abbrev atFace (h : Log) (F : Face) := h.reel F.block F.strip

end Log

/-- Charges on the graph fields and their through increments. -/
structure Reel.Costs (δ : Dial) (t : Trace) (h : Log) (d : Reel)
    (x : PlainPt) : Prop where
  y : Token δ x d.y sticker (‖r (point x)‖ ^ 2 * scalePowerNorm (-0.85))
  z : Token δ x d.z sticker (‖r (point x)‖ ^ 2 * scalePowerNorm (-0.85))
  g : Token δ x d.g sticker (max (‖r (point x)‖ ^ 2 * scalePowerNorm (-0.85)) slip)
  psi : Token δ x d.psi sticker (weight (point x) * slip)
  c : Token δ x d.c sticker (scalePowerNorm (-0.85))

  y_inc : Token δ x (d.y - sing h.yi) sticker (weight (point x) * thin)
  z_inc : Token δ x (d.z - sing (stride h.yi)) sticker (weight (point x) * thin)
  g_inc : Token δ x (d.g - sing t.2) sticker (weight (point x) * slip)
  c_inc : Token δ x (d.c - sing t.1) sticker (weight (point x) * slip)
  tape : Token δ x ((1 + d.co.a) * sing h.tape ^ 2 - 1) sticker (weight (point x) * thin)

/-- Equations at independent angle. -/
structure Reel.Work (slow red : Bool) (l : Load) (t : Trace) (h : Log)
    (b : Block) (s : Strip) (d : Reel) : Prop where
  ticket : Ticket slow red l h.cal b s d.co
  note : d.note = playOn l h.cal b s d.co
  price : Price slow red b s d.note

  spot : StageSpot slow (dial b s) d.y d.z
  g : Voice slow (dial b s) d.g
  psi : Voice slow (dial b s) d.psi
  c : Voice slow (dial b s) d.c
  costs : ∀ x ∈ plain.dom, Reel.Costs (dial b s) t h d x

  z_eq : d.z = spine (dial b s) d.note.k d.y
  c_eq : d.c = sing t.1 + spine (dial b s) d.note.k d.psi
  a_eq : d.co.a = sing radius ^ 2 * d.read aHat
  b_eq : d.co.b = d.drift + (1 + d.co.a) * (d.c - d.read mHat * d.g)

/-- Virtual seams. -/
structure SeamReel (F F' : Face) (d d' : Reel) : Prop where
  co : SeamCo F F' d.co d'.co
  note : SeamNote F F' d.note d'.note
  y : Seam F F' d.y d'.y
  z : Seam F F' d.z d'.z
  g : Seam F F' d.g d'.g
  psi : Seam F F' d.psi d'.psi
  c : Seam F F' d.c d'.c

/-- Value identification on a face (which is off-angle). -/
def Face.At (F : Face) (f : Echo) (u : Skin) : Prop :=
  ∀ p ∈ skin.dom, F.dial.avg f (F.pt p 0) = u p

structure Reel.Bank (F : Face) (d : Reel)
    (y g psi c u flux : Skin) : Prop where
  y_at : F.At d.y y
  z_at : F.At d.z (stride y)
  g_at : F.At d.g g
  psi_at : F.At d.psi psi
  c_at : F.At d.c c
  u_at : F.At d.note.u u
  flux_at : F.At d.flux flux

/-- Imposed tangential coordinate velocity primitive on a graph. -/
def driftPot (y : Skin) := radius ^ 4 * indexHat vpHat y (stride y)

/-- Required normal flux G on a bank of offset y; see (eq:A4.5). -/
def bankFlux (y : Skin) := TrigonometricField.dt y + strain * y + stride (driftPot y)

structure Log.Anchor (slow : Bool) (t : Trace) (h : Log) : Prop where
  inner : Site slow h.yi (stride h.yi)
  yi_le : ∀ p ∈ skin.dom, ‖h.yi p‖ ≤ ‖r p‖ ^ 2 * scalePowerNorm (-0.85)
  inner_eq : bankFlux h.yi = t.2
  join (ξ) : h.yi (ChargingGeometry.join, ξ) = 0

  tape : Clean slow h.tape
  tape_eq : h.tape = 1 + radius ^ 2 * indexHat tHat h.yi (stride h.yi)
  tape_sub : ‖h.tape - 1‖ ≤ scalePowerNorm (-0.85)

  cal : intervalIntegral 0 1 (fun ξ => g (ChargingGeometry.calm, ξ) * cre (h.tape (1 - Slot.t0, ξ))) =
    len ChargingGeometry.calm * h.cal
  cal_sub : ‖h.cal - 1‖ ≤ scalePowerNorm (-0.85)

structure Log.Coda (slow : Bool) (t : Trace) (h : Log) : Prop where
  outer : Site slow h.yo (stride h.yo)
  width : ∀ p ∈ skin.dom, ‖h.offer.1.2 p‖ ≤ weight p * thin
  flux : ∀ p ∈ skin.dom, ‖h.offer.2.2 p‖ ≤ weight p * slip
  j : Clean slow h.j
  j_le : ∀ p ∈ skin.dom, ‖h.j p‖ ≤ weight p * scalePowerNorm (-0.998)
  phi : Clean slow h.phi
  phi_le : ‖h.phi‖ ≤ scalePowerNorm (-0.998)
  phi_eq : stride h.phi = h.j

  first : Reel.Bank .first (h.atFace .first)
    h.yi t.2 0 t.1 0 0
  last : Reel.Bank .last (h.atFace .last)
    h.yo (t.2 + h.offer.2.2) (h.offer.2.1 - h.phi)
    (t.1 + stride (h.offer.2.1 - h.phi)) h.j (-TrigonometricField.dt h.phi)

/-!
## Through laws after phase sampling

Paper II A4+A6. The area increment is width D times pitch;
arclength derivatives refer to the reference loop. We also have the
Hamiltonian through law with the stress. These identities are as
packets; in particular they hold for every character evaluation.
-/

abbrev Note.hear (n : Note) (b : Block) (s : Strip) : Echo →L[𝓒] Sound :=
  (dial b s).sample n.phase

abbrev Reel.hear (d : Reel) := d.note.hear

structure Reel.Through (l : Load) (t : Trace) (b : Block) (s : Strip) (d : Reel) : Prop where
  dq_y : dqS (d.hear b s d.y) = (eta * s.sgn) • d.hear b s d.note.D
  z : d.hear b s d.z = strideS (d.hear b s d.y)
  dq_g : dqS (d.hear b s d.g) =
    -strideS (dqS (d.hear b s d.y) * d.hear b s d.b)
  dq_psi : dqS (d.hear b s d.psi) =
    dqS (d.hear b s d.y) * d.hear b s d.cross
  c : d.hear b s d.c = audible (castSkin t.1) + strideS (d.hear b s d.psi)
  dq_flux : dqS (d.hear b s d.flux) =
    d.hear b s d.v * dqS (d.hear b s d.note.u) +
    l.1 • (d.hear b s d.rr * audible (dqP (thread b s)))
  tiny : Co.All (fun f => ‖dqS (d.hear b s f)‖ ≤ scalePowerNorm (-70)) d.co

/-! ## Engine interface -/

variable [Engine]

class EngineSpec : Prop where
  work {s r l t h} : Lit s r l t h → ∀ b i, Reel.Work s r l t h b i (h.reel b i)
  seam {s r l t h F F'} : Lit s r l t h → Kiss F F' → SeamReel F F' (h.atFace F) (h.atFace F')
  anchor {s r l t h} : Lit s r l t h → Log.Anchor s t h
  coda {s r l t h} : Lit s r l t h → Log.Coda s t h
  through {s r l t h} : Lit s r l t h → ∀ b i, Reel.Through l t b i (h.reel b i)

namespace Lit
export EngineSpec (work seam anchor coda through)
end Lit

/-- Ability to compare analytically with a slower, angle-independent input. -/
def SlowBridge (l : Load) : Prop :=
  ∃ (p : 𝓡 → Load) (x : 𝓡), Disc p ∧ ‖x‖ ≤ scalePowerNorm (-100) ∧ p x = l ∧
    Valid true false (p 0) ∧ (∀ z, ‖z‖ < 1 → Valid false true (p z))

end

/-! ## Derived estimates -/

variable {slow : Bool} {δ : Dial} {x : PlainPt} {a : ℝ}

theorem Draft.velocity_cost {c : Coeff} (h : Draft slow δ c)
    {V : ℝ} (hV : ceiling ≤ V) (ha : sticker ≤ a) (ha' : a ≤ 1)
    {u} (hu : Token δ x u a V) :
    Token δ x (c.vel u) a V := by
  have s := h.cost x hu.mem
  apply Token.add _ (s.2.1.weaken ha hV)
  simpa only [one_mul] using
    ((Token.one hu.mem hu.nonneg).add (s.1.weaken ha ceiling_small)).mul hu ha'

variable [MovingLoop.Wind] [MovingLoop.Room]

theorem r_cost_lower (p : SkinPt) : scalePowerNorm (-1) ≤ ‖r p‖ := by
  refine le_trans ?_ (Room.r_lower p)
  trop []

theorem slot_radius_cost (hx : x ∈ plain.dom) (ha : 0 ≤ a) :
    Token δ x (sing radius) a ‖r (point x)‖ :=
  .sing hx ha (by
    rw [radius_apply (show point x ∈ skin.dom from hx.1.1), norm_algebraMap']
    exact le_rfl)

theorem slot_inv_cost (hx : x ∈ plain.dom) (ha : 0 ≤ a) :
    Token δ x (sing invR) a ‖r (point x)‖⁻¹ :=
  .sing hx ha (by
    rw [invR_apply (show point x ∈ skin.dom from hx.1.1), cOfReal_apply,
      norm_algebraMap', norm_inv]
    exact le_rfl)

theorem Site.areaTube {y z} (h : Site slow y z) {p} (hp : p ∈ skin.dom) :
    (p, cre (y p)) ∈ MovingLoop.areaTube :=
  (norm_cre_le _).trans_lt ((h.y_le _ hp).trans_lt
    (mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr (Room.r_pos p).ne') _) (by trop [])))

namespace Reel.Work

variable [Meter] [Choir] [Protocol] [Play] [Riff]
variable {red : Bool} {l : Load} {t : Trace} {e : Log} {β : Block} {s : Strip} {d : Reel}
variable (w : Reel.Work slow red l t e β s d)

include w

theorem v : Voice slow (dial β s) d.v :=
  ((Voice.one.add w.ticket.draft.voice.1).mul w.price.u).add w.ticket.draft.voice.2.1

theorem flux : Voice slow (dial β s) d.flux :=
  ((((Voice.one.add w.ticket.draft.voice.1).mul (w.price.u.pow 2)).smul _).add
    (w.ticket.draft.voice.2.1.mul w.price.u)).add w.ticket.draft.voice.2.2

variable [MeterLaw] {f : MovingLoop.Off → 𝓡}

omit [Room] in
theorem read (hf : Symbol f) : Voice slow (dial β s) (d.read f) := w.spot.voice hf

omit [Room] in
theorem read_cost (hf : Symbol f) (hx : x ∈ plain.dom) :
    Token (dial β s) x (d.read f) sticker 1 := w.spot.token hf x hx

theorem vertical_cost {g} (hg : Symbol g) (hx : x ∈ plain.dom) :
    Token (dial β s) x (d.read g * sing invR * d.g) sticker (scalePowerNorm (-0.85)) := by
  refine (((w.read_cost hg hx).mul
    (slot_inv_cost hx sticker_nonneg) sticker_small).mul
    (w.costs x hx).g sticker_small).mono ?_
  trop [Room.r_upper (point x), r_cost_lower (point x)]

end Reel.Work

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
