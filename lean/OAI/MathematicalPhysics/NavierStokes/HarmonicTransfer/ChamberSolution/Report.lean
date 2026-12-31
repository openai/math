module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietBankFreezing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Display
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RestorationCriterion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotentialStation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Report of physical verification

The layer of `Annals` is obtained by unrolling in two eras.
We retain correspondence to the stock `Prelude` (charging
through the overlap) and `Finale` (from the overlap through the
possible impulse).

* `FirstLaw` packages the result of charging. This includes a
  trial ready for direct verification (`Preview`) and allows density
  handoff to terminal stages (`handoff`).
* `FinaleLaw` packages the terminal reels from those stages.
* `ReportLaw` gives both trials and physical verification.
* We include also some specific consequences.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set ThroughLayer
open Filter Topology
open scoped Matrix

variable [Scale]

/-! ## The two stock reels -/

section

/-- The moving frame for charging. -/
def charge [MovingLoop] [MovingLoop.Wind] : Frame where
  per := 1
  wall z := (MovingLoop.Y z, MovingLoop.nu z)

/-- Reference offset for vacuum displacement: height at inner rim in zero angle. -/
def Reel.offset (f : Reel) : Gap.Offset := fun s =>
  ((f s.1.2).rim .inner ((s.1.1, s.2), 0)).h

variable [Capacity]

/-- Reel for A4–6 (slot units), plus revised exterior vacuum.
Defined on the first era: from entry through an open overlap. -/
class Prelude where
  reel : Prompt → Reel
  exterior : Prompt → Gap.Water

/-- Reel for A14–17 (terminal units). Defined on the second era:
from the overlap through the possible impulse. -/
class Finale where
  reel : Prompt → Reel

variable [p : Params]

abbrev lateFare := Real.exp (p.B 241)

variable [MovingLoop] [MovingLoop.Wind]

/-- The collar for charging, using the `Prelude` reel itself. -/
def Prelude.gap [Prelude] (q : Prompt) :=
  Gap.moved (base first) (Prelude.reel q).offset

end

/-! ## First era -/

section

variable [Capacity] [Params] [MovingLoop] [MovingLoop.Wind] [Skyline]

/-- Predicate on strips prescribing vanishing of vorticity. Covers
the string mask turning off, and also, at zero stress, certain vacuum
strips even though they can carry the string marker. -/
def Night (b : Block) (i : Strip) (q σ : 𝓡) : Prop :=
  Skyline.thread b i q = 0 ∨
  (σ = 0 ∧ Skyline.night b i q ≠ 0 ∧ Skyline.gamma b i =ᶠ[𝓝 q] 0)

def swivel (y : AsymptoticVector3) : AsymptoticVector3 := ![-y 1, y 0, 0]

/-- Extra information about a charging trial at a spot. -/
structure Morning (T : PhysicalLayer.Trial) (s : Spot) : Prop where
  spin : dirDerivWithin univ (PhysicalLayer.ax 1) T.Y s = swivel (T.Y s)
  closed {p : StripGridPoint} : p.Covers (s.2 2) →
    Night p.block p.strip (probe p s).q s.1.2 → T.ClosedAt s

/-- The prelude, realized in the slot and ready for direct verification. -/
structure Preview [Prelude] (p : Prompt) (T : PhysicalLayer.Trial) : Prop where
  firstEra : (Prelude.reel p).Reach charge (Prelude.gap p) (Prelude.exterior p)
    first 1 id T
  direct : PhysicalLayer.Direct T
  morning : ∀ s ∈ T.full, Morning T s
  air : ∀ s ∈ T.world, T.H s = input p s.1.1 s.2
  bank {s} (i) : s ∈ T.faces → s.2 2 = Gap.faceLevel T.toSlab i →
    T.V s = ((Prelude.reel p s.1.2).total charge i (node s)).2

variable [Prelude]

/-- What charging achieves. Available independently of the terminal solution. -/
class FirstLaw : Prop where
  prints {p : Prompt} : p.OK → (Prelude.reel p).Prints charge 1 first id fare
  narrow {p : Prompt} : p.OK → ∀ {s}, s ∈ (Prelude.gap p).tube →
    ‖s.2 2‖ < ‖MovingLoop.r (node s).1‖
  dense {p : Prompt} : p.OK → ∀ σ ∈ loose, (Prelude.reel p σ).Dense first fare
  roll {p : Prompt} : p.OK → (Prelude.reel p).Roll first
  idle (p : Prompt) : Prelude.reel p.idle = Prelude.reel p
  play {p : Prompt} : p.OK → ∃ T, Preview p T

end

section

open Slot Seam

variable [par : Params] [MovingLoop] [MovingLoop.Wind] [EmissionCurve] [Floe] [Iced]
variable [MovingLoop.Room] [FarApart]
variable [Capacity] [Skyline] [Prelude] [FirstLaw]

/-- Across the seam, the mass changes by an explicit factor; this gives
nondegeneracy for a following terminal picture. -/
theorem FirstLaw.handoff {q : Prompt} (ok : q.OK) (σ) (hs : σ ∈ loose)
    (P : Pic) {I} (h : P.Follows ξ dj shift charge (Prelude.reel q σ) I)
    (hi : term seam ∈ I) : P.Dense {term seam} lateFare := by
  have g := FirstLaw.dense ok σ hs
  have a (b i) (s) (hs : s ∈ sites {term seam}) :
      0 < (P.cell b i s).film.m ∧ ‖(P.cell b i s).film.m‖⁻¹ ≤ lateFare ∧
      0 < (P.cell b i s).thread.k := by
    have t : s.t = term seam := hs.1
    have o : s.old ξ ∈ sites first :=
      ⟨show slot s.t ∈ first from by rw [t, slot_term]; exact seam_first, hs.2⟩
    have r := h.cell b i (s := s) ⟨t.symm ▸ hi, hs.2⟩
    have p := g.positive b i o
    have l := g.lower b i o
    have k := g.sign b i o
    rw [r.m, ← mul_assoc] at p l
    have c := mul_pos (pow_pos rStar_pos 3) (inv_pos.mpr (dj_pos s.x))
    rw [r.thread] at k
    refine ⟨pos_of_mul_pos_right p c.le, ?_, pos_of_mul_pos_right k (inv_pos.mpr rStar_pos).le⟩
    rw [norm_mul, mul_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr c.ne')] at l
    refine l.trans ?_
    rw [norm_mul, norm_inv, norm_dj]
    trop [MovingLoop.Room.g_upper (ChargingGeometry.calm, ξ s.x)]
  exact ⟨fun b i s hs => (a b i s hs).1, fun b i s hs => (a b i s hs).2.1,
    fun b i s hs => (a b i s hs).2.2⟩

end

/-! ## Finale and joint reporting -/

section
variable [Capacity] [Params] [MovingLoop] [MovingLoop.Wind]
variable [Skyline] [Seam.Floe] [EmissionCurve]

/-- What is needed of the terminal solver to continue physical
verification in the second era. Includes following the prelude
in the overlap and insensitivity to a later kick. -/
class FinaleLaw [Prelude] [Finale] : Prop where
  phase {q : Prompt} : q.OK → (Finale.reel q).Phase late lateFare
  follows {q : Prompt} : q.OK →
    (Finale.reel q).Follows Seam.ξ Seam.dj Seam.shift charge (Prelude.reel q) overlap
  incident {q : Prompt} : q.OK → ∀ σ ∈ disk, ∀ t ∈ late, ∀ x,
    ((Finale.reel q σ).inc t x).2 = cgrad univ (q.trial.veil t) x
  idle {q : Prompt} : q.OK → ∀ σ ∈ disk, (Finale.reel q σ).Alike
    (late ∩ Iic (Slot.term Slot.kick)) (Finale.reel q.idle σ)

end

section
variable [Capacity]

/-- Trials in their respective units. -/
class Report where
  left : Prompt → PhysicalLayer.Trial
  right : Prompt → PhysicalLayer.Trial

variable [Params] [MovingLoop] [MovingLoop.Wind] [Skyline]

open Report

/-- The trial in slot units gives the layer in physical coordinates;
also we have field costs, and delivery of particles with clearance.
The latter results are even for pure device (inactive) parts
of the film; used to catch motion with given errors. -/
structure Headlines [Annals] (p : Prompt) (I : Set 𝓡) (T : PhysicalLayer.Trial)
    (D : 𝓡 → ℝ) : Prop
    extends PhysicalLayer.Physical T (Annals.layer p) where
  base : T.base = ChamberSolution.base I
  H : ∀ s ∈ T.world, T.H s = input p s.1.1 s.2
  coeff : T.coeff = Prod.snd
  stable : PhysicalLayer.Carries I ((Annals.layer p).current (input p)) (T.shell 0) parcelCost
  clear {s σ x} : x ∈ T.shell σ s → Slot.clearance s x
  cost : ∀ q ∈ ChamberSolution.base I, (Annals.layer p).Price parcelCost (D q.1) q

variable [EmissionCurve] [Prelude] [Finale] [Annals] [Report]

/-- The joint result.

First, we have actual trials from the two reels (`firstEra`, `secondEra`),
satisfying the criteria for verification (`direct`, `dynamic`).
And `leftHead`, `rightHead` say *both* trials are realized by one and
the same physical `Annals.layer` (through promotion to slot units on
the right). In the whole overlap we have actual correspondence on
the film: `aligned`, and also `together` relating the labels. -/
structure News (p : Prompt) : Prop extends Preview p (left p) where
  secondEra : (Finale.reel p).Reach rail (EmissionCurve.collar (base late)) (Finale.reel p).vac
    late terminalRate terminalCoeff (right p)
  dynamic : PhysicalLayer.Dynamic (right p) (Slot.term seam)
  leftHead : Headlines p first (left p) 1
  rightHead : Headlines p second (right p).promote Slot.spanWidth
  aligned : ∀ s ∈ base (first ∩ second), PhysicalLayer.Aligned (left p) (right p).promote s
  together {t σ} (x : AsymptoticVector3) : t ∈ first ∩ second → σ ∈ disk → x 2 ∈ wide.dom →
    ∃ y : AsymptoticVector3, y 1 = x 1 ∧ y 2 = x 2 ∧
      (right p).promote.Y ((t, σ), x) = (left p).Y ((t, σ), y)

/-- Report of physical verification. -/
class ReportLaw : Prop where
  news {p : Prompt} : p.OK → News p

end

open PhysicalLayer Report

/-!
## Reading the exterior

Return to slot units by promotion; off the rail collar, refilling hasn't
changed the exterior reading.
-/

section
variable [EmissionCurve]

/-- Off the whole collar (a point in terminal units). -/
def Away (x : AsymptoticVector3) : Prop := ∀ y ∈ tube, EmissionCurve.chart y ≠ x

theorem Away.outside {x} (h : Away x) : x ∈ outside := by
  refine fun _ => h _ ?_
  change |(0 : 𝓡)| < _
  rw [abs_zero]
  exact cpowN_pos _

variable [Params] [EmissionCurve.Props]

open EmissionCurve

theorem away_of_clear {x Y} (h : Shoal.Clear x Y) (hY : ‖width‖ < Y) : Away x := by
  rintro y hy rfl
  change |y 2| < width at hy
  have e : ‖y 2‖ ≤ ‖width‖ := norm_le_of_abs_le hy.le
  exact hY.not_ge ((h.away (Gap.label y)).trans ((Track.surface y).trans e))

end

/-- Outside the image of the collar. -/
theorem far_vacuum {T C h V vac inc} (g : Gap.Inlay T C h V vac inc)
    {q} (hq : q.1 ∈ T.base) (hn : q ∉ C.move '' C.tube) :
    q ∈ T.vacuum ∧ T.bVac q = (V.1 q).2 := by
  refine ⟨Slab.vacuum_of_outside hq ?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hf : s ∈ T.full := ⟨hs.1, g.cover hs.2⟩
    exact hn ⟨_, g.maps hf, Prod.ext rfl (g.eqn hf).symm⟩
  · rw [g.vac_eq, Function.comp_apply, g.refill.far hn]

open Slot
variable [Params]

private theorem vacuum_promote {T : PhysicalLayer.Trial} {q}
    (h : Trial.lab q ∈ T.vacuum) : q ∈ T.promote.vacuum := by
  refine ⟨⟨h.1.1, trivial⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  apply h.2
  exact ⟨Trial.label z, hz,
    Prod.ext rfl (inv_smul_smul₀ rStar_pos.ne' _).symm⟩

variable [Capacity] [MovingLoop] [MovingLoop.Wind] [Skyline] [EmissionCurve]
  [Prelude] [Finale] [Annals] [Report] {p : Prompt}

/-- Read the annals in the late vacuum. -/
theorem News.at_vacuum (h : News p) {t σ x}
    (hx : ((t, σ), x) ∈ (right p).vacuum) :
    Annals.layer p (slot t, σ) (rStar • x) = 0 ∧
      (Annals.layer p).b (slot t, σ) (rStar • x) = vStar • (right p).bVac ((t, σ), x) := by
  have e : Trial.lab ((slot t, σ), rStar • x) = ((t, σ), x) := Prod.ext
    (Prod.ext (term_slot _) rfl) (inv_smul_smul₀ rStar_pos.ne' _)
  have m := vacuum_promote (T := right p) (e.symm ▸ hx)
  exact ⟨h.rightHead.zero _ m, (h.rightHead.bVac _ m).trans
    (congrArg (vStar • (right p).bVac ·) e)⟩

/-- In particular, read from the finale outside the collar. -/
theorem News.at_away (h : News p) {t σ x} (ht : t ∈ late) (hσ : σ ∈ disk)
    (hx : Away x) :
    Annals.layer p (slot t, σ) (rStar • x) = 0 ∧
      (Annals.layer p).b (slot t, σ) (rStar • x) = vStar • ((Finale.reel p σ).vac t x).2 := by
  obtain ⟨vac, hv⟩ := h.secondEra.inlay
  let C := EmissionCurve.collar (base late)
  have off : ((t, σ), x) ∉ C.move '' C.tube := by
    rintro ⟨⟨q, y⟩, hy, e⟩
    have hy' : |y 2 - 0| < EmissionCurve.width := hy.2
    rw [sub_zero] at hy'
    exact hx y hy' (congrArg Prod.snd e)
  have m : (t, σ) ∈ (right p).base := hv.base.symm ▸ (show (t, σ) ∈ C.base from ⟨ht, hσ⟩)
  obtain ⟨a, b⟩ := far_vacuum hv m off
  exact b ▸ h.at_vacuum a

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
