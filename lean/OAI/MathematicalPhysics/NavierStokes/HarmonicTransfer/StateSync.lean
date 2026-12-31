module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TracesAtFlatCylinder
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.Analysis.AsymptoticField.Integer

/-!
# Naturality of cylinder states: play, synchronization, discs

Time interfaces: `TrigonometricField.Sync`, `Packet.Sync` compare fields on all the slices in a
set of times (between different tiles; compare only on the overlap). Here we
show all the derived quantities are natural for this operation: synchronization
propagates through every step of defining wall outputs (including vacuum
fields), cell quantities, pressures and equation residuals. We can then
* construct seam conditions on a provisional trial (thread residual before
  solving stress, etc.); and
* transfer equations when stitching two stages.

We also need (and develop here) two changes-of-representation rules:
* *playing* packets on the physical layer (commutes with cell primitives),
* converting *raw* pressure (before low-mode reduction) and the reduced gauge.

Finally, analytic-disc lemmas for the layer equations (including before
the wall variables are determined: `ContinuationToEmission.LayerDisc`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

/-! ## Walls

The only non-manifestly-local operations in the wall outputs are the vacuum
quantities; the `SliceAPI` gives precisely the required locality, even across
different time tiles.
-/

section
open ExteriorPotential

variable {τ σ : Tile 𝓡} {s : Set 𝓡}

namespace Packet.Sync

variable {f : Sheet τ} {f' : Sheet σ}

theorem half : Sync s (ExteriorPotential.half : Sheet τ) (ExteriorPotential.half : Sheet σ) :=
  one.smul (2⁻¹ : 𝓒)

/-- Lab-frame time derivative. We need versions with real and complex scalar
notation to match the wall and vacuum formulas respectively. -/
theorem lab (h : Sync s f f') (hs : IsOpen s) :
    Sync s (Packet.dt f + U • Packet.dz f) (Packet.dt f' + U • Packet.dz f') :=
  (h.dt hs).add (h.dz.smul U)

theorem labC (h : Sync s f f') (hs : IsOpen s) :
    Sync s (Packet.dt f + (U : 𝓒) • Packet.dz f) (Packet.dt f' + (U : 𝓒) • Packet.dz f') :=
  (h.dt hs).add (h.dz.smul (U : 𝓒))

end Packet.Sync

namespace ContinuationToEmission

variable {w : Wall τ} {w' : Wall σ} {a : Base τ} {a' : Base σ}

theorem Base.Sync.kin (h : Sync s a a') (hs : IsOpen s) (e) :
    Packet.Sync s (a.kin e) (a'.kin e) :=
  ((h .y).lab hs).sub ((h (.f e)).red.add (h (.normal e)))

namespace Wall.Sync

variable (h : Sync s w w') (ha : Base.Sync s a a')
include h ha

theorem y (e) : Packet.Sync s (w.y a e) (w'.y a' e) := by
  have hx := (ha .y).add (h .X).red
  cases e
  · exact hx.sub (h .N)
  · exact hx

variable [Vacuum] [FrameCap (τ.prod zTile)] [FrameCap (σ.prod zTile)] [SliceAPI]
  (v : w.Valid a) (v' : w'.Valid a') (hs : IsOpen s)
include v v' hs

omit [Vacuum] [SliceAPI] in
theorem f (e) : Packet.Sync s (w.f a e) (w'.f a' e) := by
  unfold Wall.f
  refine .add (.add ?_ ?_) ?_
  · exact (ha (.f e)).add ((h .X).lab hs)
  · split
    · exact ((h .J).sub ((h .N).smul U)).mean.gz.sub ((h .N).lab hs).pane
    · exact .zero
  · exact (h.y ha e).incCorr (ha _) (ha _) (v e) (v' e)

theorem flat (e) : Packet.Sync s (w.flat a e) (w'.flat a' e) :=
  (h.y ha e).cvt (h.f ha v v' hs e) (v e) (v' e) e

theorem rise (e) : Packet.Sync s (w.rise a e) (w'.rise a' e) :=
  ((h.y ha e).intVel (h.f ha v v' hs e) (v e) (v' e) e .w).add
    ((h.y ha e).incInt (ha (.pot e)) (ha (.normal e)) (v e) (v' e) .w)

theorem pot (e) : Packet.Sync s (w.pot a e) (w'.pot a' e) :=
  ((h.y ha e).pot (h.f ha v v' hs e) (v e) (v' e) e).add
    ((h.y ha e).incPot (ha (.pot e)) (ha (.normal e)) (v e) (v' e))

theorem vel (e d) : Packet.Sync s (w.vel a e d) (w'.vel a' e d) :=
  ((h.y ha e).vel (h.f ha v v' hs e) (v e) (v' e) e d).add
    ((h.y ha e).incVel (ha (.pot e)) (ha (.normal e)) (v e) (v' e) d)

theorem bern (e) : Packet.Sync s (w.bern a e) (w'.bern a' e) :=
  (h.y ha e).bernTerm (h.vel ha v v' hs e) hs

theorem pressure (e) : Packet.Sync s (w.pressure a e) (w'.pressure a' e) :=
  ((h.pot ha v v' hs e).labC hs).neg.add (h.bern ha v v' hs e).red

theorem gap : Packet.Sync s (w.gap a) (w'.gap a') :=
  ((h.pressure ha v v' hs .inner).add (h .G).red).sub
    (h.pressure ha v v' hs .outer)

theorem raw (e) {P : Sheet τ} {P' : Sheet σ} (hP : Packet.Sync s P P') :
    Packet.Sync s (w.raw a e P) (w'.raw a' e P') :=
  ((hP.add (h.rise ha v v' hs e)).lab hs).neg.add (h.bern ha v v' hs e)

end Wall.Sync
end ContinuationToEmission

end

/-! ## Raw pressure versus the reduced gauge -/

section
open ExteriorPotential
variable [Vacuum] {τ : Tile 𝓡}

namespace ContinuationToEmission.Wall

variable (w : Wall τ) (a : Base τ)

theorem pressure_eq (e : Side) :
    w.pressure a e = -(Packet.dt (w.pot a e) + U • Packet.dz (w.pot a e)) +
      Packet.red (w.bern a e) := by
  unfold pressure fullPressure bern pot
  rw [algebraMap_smul]

theorem pot_eq (e : Side) :
    w.pot a e = flatPot e (w.flat a e) + a.p e + Packet.red (w.rise a e) := by
  rw [pot, fullPot, ExteriorPotential.pot_eq, flat,
    incPot, rise, Packet.red.map_add, add_add_add_comm]

/-- Given a full potential trace lifting the total reduced flat potential
(self plus base), computing raw pressure and reducing gives exactly the
graph pressure in our cylinder variables. -/
theorem red_raw {times : Set 𝓡} (ht : IsOpen times)
    {e : Side} {P : Sheet τ}
    (hp : Packet.Sync times (Packet.red P) (flatPot e (w.flat a e) + a.p e)) :
    Packet.Sync times (Packet.red (w.raw a e P)) (w.pressure a e) := by
  have h : Packet.Sync times (Packet.red (P + w.rise a e)) (w.pot a e) := by
    rw [Packet.red.map_add, pot_eq]
    exact hp.add .refl
  unfold raw
  rw [pressure_eq]
  dsimp only
  rw [Packet.red.map_add, Packet.red.map_neg, Packet.red.map_add, Packet.red.map_smul_of_tower,
    Packet.dt, Packet.dz, ← Packet.pd_red, ← Packet.pd_red]
  exact (h.lab ht).neg.add .refl

end ContinuationToEmission.Wall

namespace Gauge.Complete

open ContinuationToEmission

variable {times : Set 𝓡} {w : Wall τ} {a : Base τ}

/-- Raw compatibility implies reduced compatibility. -/
theorem gap {q} (h : Complete times w a q) (ht : IsOpen times) :
    Packet.Sync times (w.gap a) (Packet.red w.R) := by
  refine Packet.Sync.left ?_ (h.pressure.red)
  rw [Wall.gap, Packet.red.map_sub, Packet.red.map_add]
  exact (((w.red_raw a ht (h.pot .inner)).add .refl).sub
    (w.red_raw a ht (h.pot .outer))).symm

/-- Getting full gauge data in the case of zero self flat datum. -/
theorem of_flat [FrameCap (τ.prod zTile)] [SliceAPI]
    {H : Side → Sheet τ}
    (hp : ∀ e, Packet.red (H e) = a.p e)
    (hf : ∀ e, Packet.Sync times (w.flat a e) (0 : Sheet τ))
    (hg : Packet.Sync times
      (w.raw a .inner (H .inner) + w.G - w.raw a .outer (H .outer)) w.R) :
    Complete times w a (fun e => (H e, a.W e)) where
  pressure := hg
  flux e := by
    refine Packet.Sync.left ?_ ((hf e).red.symm.add .refl)
    rw [Packet.red.map_zero, zero_add]
    exact .refl
  pot e := by
    refine Packet.Sync.left ?_ (((hf e).flatPot _).symm.add .refl)
    rw [(flatPot _).map_zero, zero_add]
    exact .of_eq (hp e)

end Gauge.Complete

end

/-!
## Playing: packets → physical fields

Vertical primitives (`mount`, `totalV`) act on whole volumes. Here we
extend playing to volumes too, and show the primitives commute with
playing:

* Through the projection of the deck, fibers are identified. On one fiber,
  voicing a single frequency therefore just multiplies the volume by a
  scalar (`over_voiceV`). Hence each primitive commutes with voicing.
* Use continuity and sum over frequencies.

Moreover playing respects synchronization.
-/

namespace Tile

variable (τ : Tile 𝓡) [FrameCap (τ.prod zTile)]

abbrev deckY := τ.deckS.prod yBand.tile

variable [CellCap (τ.prod zTile)]

abbrev deckQ := τ.deckY.prod (τ.prod zTile).qBand.tile

open ContinuousLinearMap in
/-- Playing all strips of the layer. -/
def playV : (τ.prod zTile).Vol →L[𝓒] τ.physS.FVol :=
  pi fun b => (pi fun s => τ.deckQ.play.comp (proj s)).comp (proj b)

theorem playV_apply (f : (τ.prod zTile).Vol) (b s) :
    τ.playV f b s = τ.deckQ.play (f b s) := rfl

private def voiceV (i : Label) (f : (τ.prod zTile).FVol) : τ.physS.FVol :=
  fun b s => τ.deckQ.voice i (f b s)

private theorem over_voiceV (i : Label) (f : (τ.prod zTile).FVol)
    {x} (hx : x ∈ τ.physS.dom) :
    OverCell.EqF (τ.deckS.base x) x (wave (τ.deckS.phase i x) • f) (τ.voiceV i f) := by
  intro b s y hy q hq
  have hyq : ((x, y), q) ∈ τ.physS.qSlab.dom := ⟨⟨hx, hy⟩, hq⟩
  exact (τ.deckQ.voice_apply i _ hyq).symm

private theorem hasSum_playV (f : (τ.prod zTile).Vol) :
    HasSum (fun i => τ.voiceV i (coeffV i f)) (τ.playV f) := by
  refine Pi.hasSum.mpr fun b => Pi.hasSum.mpr fun s => ?_
  simp only [playV_apply, voiceV, coeffV_apply]
  exact τ.deckQ.hasSum_play _

theorem play_totalV (f : (τ.prod zTile).Vol) :
    τ.deckS.play (totalV f) = totalF (τ.playV f) := by
  apply (τ.deckS.hasSum_play _).unique
  refine ((τ.hasSum_playV f).map totalF totalF.continuous).congr_fun fun i => ?_
  rw [totalV_coeff]
  refine TrigonometricField.ext fun x hx => ?_
  have h := (τ.over_voiceV i (coeffV i f) hx).totalF (τ.deckS.dom hx) hx
  rw [totalF.map_smul] at h
  exact (τ.deckS.voice_apply i _ hx).trans h

theorem play_mount (f : (τ.prod zTile).Vol) :
    τ.playV (mount f) = mountF (τ.playV f) := by
  apply (τ.hasSum_playV _).unique
  refine ((τ.hasSum_playV f).map mountF mountF.continuous).congr_fun fun i => ?_
  rw [coeffV_mount]
  refine funext fun b => funext fun s => TrigonometricField.ext ?_
  rintro ⟨⟨x, y⟩, q⟩ h
  have h' := (τ.over_voiceV i (coeffV i f) h.1.1).mountF (τ.deckS.dom h.1.1) h.1.1
  rw [mountF.map_smul] at h'
  exact (τ.deckQ.voice_apply i _ h).trans (h' b s y h.1.2 q h.2)

theorem play_liftV (f : Packet (τ.prod zTile)) :
    τ.playV (liftV f) = liftF (τ.deckS.play f) := by
  funext b s
  rw [playV_apply, liftV_apply, liftF_apply]
  exact (τ.deckY.play_fst _ (liftY f)).trans (congrArg TrigonometricField.fst (τ.deckS.play_fst _ f))

end Tile

namespace Deck

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Comparing played fields requires agreement of the angular coordinates
only modulo a turn. -/
theorem play_compare
    {p p' : Tile X} {b b' : Tile Y} (d : Deck p b) (d' : Deck p' b')
    {x x'} (hx : x ∈ p.dom) (hx' : x' ∈ p'.dom)
    (hθ : wave (d.θ x) = wave (d'.θ x')) (hψ : d.ψ x = d'.ψ x')
    {f : Packet b} {g : Packet b'} (h : ∀ i, f i (d.base x) = g i (d'.base x')) :
    d.play f x = d'.play g x' := by
  apply (d.hasSum_play_apply f hx).unique
  refine (d'.hasSum_play_apply g hx').congr_fun fun i => ?_
  rw [h i, hψ]
  suffices wave (Label.m i * d.θ x) = wave (Label.m i * d'.θ x') by
    rw [wave_add, wave_add, this]
  rw [wave_eq_wave] at hθ ⊢
  rw [← mul_sub, mul_div_assoc]
  exact mul_mem (intCast_mem _ _) hθ

end Deck

namespace Packet.Sync

variable {τ σ : Tile 𝓡}
  [FrameCap (τ.prod zTile)] [FrameCap (σ.prod zTile)]
  {s : Set 𝓡}

theorem playS {f : Packet (τ.prod zTile)} {g : Packet (σ.prod zTile)}
    (h : Sync s f g) :
    TrigonometricField.Sync s (τ.deckS.play f) (σ.deckS.play g) :=
  fun x hx hx' hs => Deck.play_compare τ.deckS σ.deckS hx hx' rfl rfl fun i =>
    h i (τ.deckS.base x) (τ.deckS.dom hx) (σ.deckS.dom hx') hs

theorem playQ [CellCap (τ.prod zTile)] [CellCap (σ.prod zTile)]
    {f : (τ.prod zTile).Qpkt} {g : (σ.prod zTile).Qpkt} (h : Sync s f g) :
    TrigonometricField.Sync s (τ.deckQ.play f) (σ.deckQ.play g) :=
  fun x hx hx' hs => Deck.play_compare τ.deckQ σ.deckQ hx hx' rfl rfl fun i =>
    h i (τ.deckQ.base x) (τ.deckQ.dom hx) (σ.deckQ.dom hx') hs

end Packet.Sync

/-!
## Layer equations

First within a strip. We keep the `Motion`, `Thread`, `Y` (and finally also
`weight`) arguments separate: in an emitting trial, the agreements of motion,
thread, and wall are established in turn.
-/

open FiberEquations

variable {s : Set 𝓡}

section Stress

variable {a b : Tile QSite} {f : TrigonometricField a} {f' : TrigonometricField b}

theorem TrigonometricField.Sync.da (h : Sync s f f') : Sync s (Motion.da f) (Motion.da f') :=
  h.pd_spatial rfl

theorem TrigonometricField.Sync.dq (h : Sync s f f') : Sync s (Motion.dq f) (Motion.dq f') :=
  h.pd_spatial rfl

namespace ContinuationToEmission

variable {l : Motion a} {l' : Motion b}
  {t : Thread (TrigonometricField a)} {t' : Thread (TrigonometricField b)}

theorem MotionSync.j (h : MotionSync s l l') : TrigonometricField.Sync s l.j l'.j :=
  h.m.mul h.u

theorem MotionSync.D (h : MotionSync s l l') (hs : IsOpen s) (hf : TrigonometricField.Sync s f f') :
    TrigonometricField.Sync s (l.D f) (l'.D f') :=
  (((hf.dt hs).add (h.u.mul hf.dz)).add (h.v.mul hf.da)).add (h.w.mul hf.dq)

theorem ThreadSync.along (h : ThreadSync s t t') (hf : TrigonometricField.Sync s f f') :
    TrigonometricField.Sync s (ContinuationToEmission.along t f)
      (ContinuationToEmission.along t' f') :=
  ((h.wx.mul hf.dz).add (h.wa.mul hf.da)).add (h.wq.mul hf.dq)

/-- For the area variables we record admissibility to pass through inversions. -/
structure AreaSync (s : Set 𝓡) (Y : TrigonometricField a) (Y' : TrigonometricField b) : Prop where
  sync : TrigonometricField.Sync s Y Y'
  left : IsUnit (2 * Y)
  right : IsUnit (2 * Y')

variable {Y : TrigonometricField a} {Y' : TrigonometricField b}

theorem AreaSync.two (h : AreaSync s Y Y') : TrigonometricField.Sync s (2 * Y) (2 * Y') :=
  (TrigonometricField.Sync.ofNat 2).mul h.sync

theorem AreaSync.inv (h : AreaSync s Y Y') :
    TrigonometricField.Sync s (Ring.inverse (2 * Y)) (Ring.inverse (2 * Y')) :=
  h.two.inverse h.left h.right

theorem ThreadSync.square (h : ThreadSync s t t') (hy : AreaSync s Y Y') :
    TrigonometricField.Sync s (ContinuationToEmission.square t Y)
      (ContinuationToEmission.square t' Y') :=
  ((((h.along hy.sync).pow 2).mul hy.inv).add (h.wx.pow 2)).add
    (hy.two.mul (h.wa.pow 2))

/-- In particular synchronization of thread residuals does not need any of
the unknown wall moments as input here. -/
theorem MotionSync.threadRes (h : MotionSync s l l') (hs : IsOpen s)
    (ht : ThreadSync s t t') (hy : AreaSync s Y Y') :
    ThreadSync s (ContinuationToEmission.threadRes l t Y)
      (ContinuationToEmission.threadRes l' t' Y') where
  wx := (h.D hs ht.wx).sub (ht.along h.u)
  wa := (h.D hs ht.wa).sub (ht.along h.v)
  wq := (h.D hs ht.wq).sub (ht.along h.w)
  k := ((ht.square hy).mul (ht.k.pow 2)).sub .one

theorem MotionSync.rr (h : MotionSync s l l') (hs : IsOpen s) (hy : AreaSync s Y Y') :
    TrigonometricField.Sync s (l.rr Y) (l'.rr Y') := by
  have d := h.D hs hy.sync
  exact (((h.D hs d).mul hy.inv).sub ((d.mul hy.inv).pow 2)).sub (h.v.pow 2)

/-- Agreement of three components of force or residual. -/
structure TripleSync (s : Set 𝓡)
    (F : TrigonometricField a × TrigonometricField a × TrigonometricField a)
      (G : TrigonometricField b × TrigonometricField b × TrigonometricField b) : Prop where
  first : TrigonometricField.Sync s F.1 G.1
  second : TrigonometricField.Sync s F.2.1 G.2.1
  third : TrigonometricField.Sync s F.2.2 G.2.2

variable {w : TrigonometricField a} {w' : TrigonometricField b}
  (h : MotionSync s l l') (hs : IsOpen s)
  (ht : ThreadSync s t t') (hy : AreaSync s Y Y') (hw : TrigonometricField.Sync s w w')
include ht hy hw

theorem ThreadSync.force :
    TripleSync s (ContinuationToEmission.force t Y w) (ContinuationToEmission.force t' Y' w') := by
  have v := (ht.along hy.sync).mul hy.inv
  exact
    ⟨hw.mul (((ht.along (ht.k.mul v)).add (ht.k.mul (v.pow 2))).sub (ht.k.mul (ht.wa.pow 2))),
     hw.mul (ht.along (ht.k.mul ht.wx)),
     hw.mul (ht.along ((hy.two.mul ht.k).mul ht.wa))⟩

include h hs

namespace MotionSync

theorem net : TrigonometricField.Sync s (ContinuationToEmission.net l t Y w)
    (ContinuationToEmission.net l' t' Y' w') :=
  (h.rr hs hy).sub (ht.force hy hw).first

theorem increment : TrigonometricField.Sync s (ContinuationToEmission.increment l t Y w)
    (ContinuationToEmission.increment l' t' Y' w') :=
  (h.m.mul (h.net hs ht hy hw)).neg

theorem residual {z p : TrigonometricField a} {z' p' : TrigonometricField b}
    (hz : TrigonometricField.Sync s z z') (hp : TrigonometricField.Sync s p p') :
    TripleSync s (ContinuationToEmission.residual l t Y w z p)
      (ContinuationToEmission.residual l' t' Y' w' z' p') := by
  have n := h.net hs ht hy hw
  have force := ht.force hy hw
  exact ⟨(((h.D hs h.u).add hz).add (n.mul hy.sync.dz)).sub force.second,
    (((h.D hs (hy.two.mul h.v)).add hp).add (n.mul hy.sync.da)).sub force.third,
    (((h.m.dt hs).add h.j.dz).add (h.m.mul h.v).da).add (h.m.mul h.w).dq⟩

end MotionSync
end ContinuationToEmission
end Stress

/-! Finally the whole layer/state. -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  {p p' : Tile X} [CellCap p] [CellCap p']

theorem TrigonometricField.Sync.liftF {f : TrigonometricField p}
    {g : TrigonometricField p'} (h : Sync s f g) (b i) :
    Sync s (liftF f b i) (liftF g b i) := by
  intro x hx hx' hs
  rw [liftF_apply, liftF_apply, fst_apply _ hx, fst_apply _ hx',
    fst_apply _ hx.1, fst_apply _ hx'.1]
  exact h _ hx.1.1 hx'.1.1 hs

end

namespace ContinuationToEmission

theorem unit_of_bound {a : Tile QSite} {Y : TrigonometricField a}
    (h : ‖2 * Y - 1‖ ≤ Real.exp (-0.20)) :
    IsUnit (2 * Y) :=
  near_unit (h.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)))

variable {τ σ : Tile 𝓡}
  [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]
  [FrameCap (σ.prod zTile)] [CellCap (σ.prod zTile)]

theorem sync_area {y : ExteriorPotential.Sheet τ} {y' : ExteriorPotential.Sheet σ}
    {m : τ.physS.FVol} {m' : σ.physS.FVol}
    (hy : Packet.Sync s y y') (hm : ∀ b i, TrigonometricField.Sync s (m b i) (m' b i)) (b i) :
    TrigonometricField.Sync s (area y m b i) (area y' m' b i) :=
  ((hy.playS.sub (.totalF hm)).liftF b i).add (.mountF hm b i)

namespace State

variable {c : State τ} {c' : State σ} {a : Base τ} {a' : Base σ}

theorem Valid.unit (v : c.Valid a) (b i) : IsUnit (2 * c.Y b i) :=
  unit_of_bound (v.layer b i)

namespace Sync

variable (h : Sync s c c') (v : c.Valid a) (v' : c'.Valid a') (hs : IsOpen s)
include h

theorem motion (b i) : MotionSync s (c.motion b i) (c'.motion b i) :=
  ⟨h.layer .u b i, h.layer .v b i, h.layer .w b i, h.layer .m b i⟩

theorem thread (b i) : ThreadSync s (c.thread b i) (c'.thread b i) :=
  ⟨h.layer .wx b i, h.layer .wa b i, h.layer .wq b i, h.layer .k b i⟩

theorem j (b i) : TrigonometricField.Sync s (c.j b i) (c'.j b i) :=
  (h.motion b i).j

include v v'

theorem Y (b i) : AreaSync s (c.Y b i) (c'.Y b i) :=
  ⟨h.layer .Y b i, v.unit b i, v'.unit b i⟩

include hs

theorem g (b i) : TrigonometricField.Sync s (c.g b i) (c'.g b i) :=
  (h.motion b i).increment hs (h.thread b i) (h.Y v v' b i) (h.layer .weight b i)

theorem pz (b i) : TrigonometricField.Sync s (c.pz b i) (c'.pz b i) :=
  ((h.wall .inner).gz.playS.liftF b i).add
    (TrigonometricField.Sync.mountF (h.g v v' hs) b i).dz

theorem pa (b i) : TrigonometricField.Sync s (c.pa b i) (c'.pa b i) :=
  ((h.wall .inner).da.playS.liftF b i).add
    (TrigonometricField.Sync.mountF (h.g v v' hs) b i).da

theorem stressRes (b i) : ThreadSync s (c.stressRes b i) (c'.stressRes b i) :=
  (h.motion b i).threadRes hs (h.thread b i) (h.Y v v' b i)

/-- Synchronization of full layer residuals (including pressure terms). -/
theorem res (b i) : TripleSync s (c.res b i) (c'.res b i) :=
  (h.motion b i).residual hs (h.thread b i) (h.Y v v' b i) (h.layer .weight b i)
    (h.pz v v' hs b i) (h.pa v v' hs b i)

end Sync
end State
end ContinuationToEmission

/-! ## Analytic discs in the layer -/

section

variable {a : Tile QSite}
  {l : 𝓡 → Motion a} {f : 𝓡 → TrigonometricField a}
  {t : 𝓡 → FiberEquations.Thread (TrigonometricField a)} {y w : 𝓡 → TrigonometricField a}

theorem Motion.disc_j (hl : Disc l) : Disc (fun x => (l x).j) :=
  hl.snd.snd.mul hl.fst.fst

theorem Motion.disc_rr (hl : Disc l) (hf : Disc f)
    (h : ∀ x : 𝓡, ‖x‖ < 1 → ‖2 * f x - 1‖ < 1) :
    Disc (fun x => (l x).rr (f x)) := by
  have hD := Motion.disc_D hl hf
  have hi := ((Disc.const 2).mul hf).inverse h
  exact (((Motion.disc_D hl hD).mul hi).sub ((hD.mul hi).pow 2)).sub (hl.fst.snd.pow 2)

theorem Motion.disc_g (hl : Disc l) (hf : Disc f)
    (h : ∀ x : 𝓡, ‖x‖ < 1 → ‖2 * f x - 1‖ < 1) :
    Disc (fun x => (l x).g (f x)) :=
  (hl.snd.snd.mul (Motion.disc_rr hl hf h)).neg

namespace ContinuationToEmission

theorem disc_along (dt : Disc t) (df : Disc f) :
    Disc (fun z => ContinuationToEmission.along (t z) (f z)) :=
  ((dt.fst.fst.mul (df.cmap TrigonometricField.dz)).add (dt.fst.snd.mul (df.cmap Motion.da))).add
    (dt.snd.fst.mul (df.cmap Motion.dq))

theorem disc_force (dt : Disc t) (dy : Disc y) (dw : Disc w)
    (h : ∀ z, ‖z‖ < 1 → ‖2 * y z - 1‖ < 1) :
    Disc (fun z => ContinuationToEmission.force (t z) (y z) (w z)) := by
  have d := (Disc.const 2).mul dy
  have v := (disc_along dt dy).mul (d.inverse h)
  have k := dt.snd.snd
  have wa := dt.fst.snd
  exact Disc.prodMk
    (dw.mul (((disc_along dt (k.mul v)).add (k.mul (v.pow 2))).sub (k.mul (wa.pow 2))))
    (Disc.prodMk
      (dw.mul (disc_along dt (k.mul dt.fst.fst)))
      (dw.mul (disc_along dt ((d.mul k).mul wa))))

end ContinuationToEmission

end

namespace ContinuationToEmission

variable {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]

theorem disc_area {y : 𝓡 → ExteriorPotential.Sheet τ} {m : 𝓡 → τ.physS.FVol}
    (dy : Disc y) (dm : Disc m) :
    Disc (fun z => ContinuationToEmission.area (y z) (m z)) :=
  (((dy.cmap τ.deckS.play).sub (dm.cmap totalF)).cmap
    (liftF (a := τ.physS))).add (dm.cmap mountF)

/-- Analytic variation of the layer part of a state. We need not yet
assume analytic variation of the wall variables: in a construction
we may determine these *from* the moments. -/
structure LayerDisc (c : 𝓡 → State τ) : Prop where
  motion (b i) : Disc (fun z => (c z).motion b i)
  thread (b i) : Disc (fun z => (c z).thread b i)
  weight (b i) : Disc (fun z => (c z).weight b i)
  y (b i) : Disc (fun z => (c z).Y b i)
  small (b i) : ∀ z, ‖z‖ < 1 → ‖2 * (c z).Y b i - 1‖ < 1

namespace LayerDisc

variable {c : 𝓡 → State τ} (p : LayerDisc c)

theorem of_field (h : Disc (fun z => (c z).field))
    (small : ∀ b i z, ‖z‖ < 1 → ‖2 * (c z).Y b i - 1‖ < 1) : LayerDisc c :=
  let get b i j := (h.apply j).apply₂ b i
  { motion b i :=
      let g := get b i
      ((g .u).prodMk (g .v)).prodMk ((g .w).prodMk (g .m))
    thread b i :=
      let g := get b i
      ((g .wx).prodMk (g .wa)).prodMk ((g .wq).prodMk (g .k))
    weight b i := get b i .weight
    y b i := get b i .Y
    small := small }

include p

theorem stress (b i) :
    Disc (fun z => ContinuationToEmission.force ((c z).thread b i)
      ((c z).Y b i) ((c z).weight b i)) :=
  disc_force (p.thread b i) (p.y b i) (p.weight b i) (p.small b i)

theorem net (b i) :
    Disc (fun z => ContinuationToEmission.net ((c z).motion b i) ((c z).thread b i)
      ((c z).Y b i) ((c z).weight b i)) :=
  (Motion.disc_rr (p.motion b i) (p.y b i) (p.small b i)).sub (p.stress b i).fst

theorem field : Disc (fun z => (c z).field) := by
  refine .pi fun j => .pi₂ fun b i => ?_
  have l := p.motion b i
  have t := p.thread b i
  cases j
  · exact l.fst.fst
  · exact l.fst.snd
  · exact l.snd.fst
  · exact l.snd.snd
  · exact p.y b i
  · exact t.fst.fst
  · exact t.fst.snd
  · exact t.snd.fst
  · exact t.snd.snd
  · exact p.weight b i

theorem m : Disc (fun z => (c z).m) := p.field.apply .m

theorem j : Disc (fun z => (c z).j) :=
  .pi₂ fun b i => Motion.disc_j (p.motion b i)

theorem g : Disc (fun z => (c z).g) :=
  .pi₂ fun b i => ((p.motion b i).snd.snd.mul (p.net b i)).neg

theorem res (ip : Disc (fun z => (c z).wall.iPress)) (b i) :
    Disc (fun z => (c z).res b i) := by
  have q := (p.g.cmap mountF).apply₂ b i
  have spot {u : 𝓡 → ExteriorPotential.Sheet τ} (h : Disc u) :=
    ((h.cmap τ.deckS.play).cmap (liftF (a := τ.physS))).apply₂ b i
  have z : Disc (fun z => (c z).pz b i) :=
    (spot (ip.cmap Packet.gz)).add (q.cmap TrigonometricField.dz)
  have a : Disc (fun z => (c z).pa b i) :=
    (spot (ip.cmap Packet.da)).add (q.cmap Motion.da)
  have l := p.motion b i
  have v := l.fst.snd
  have m := l.snd.snd
  have y := p.y b i
  have n := p.net b i
  have f := (p.stress b i).snd
  refine Disc.prodMk ?_ (Disc.prodMk ?_ ?_)
  · exact (((Motion.disc_D l l.fst.fst).add z).add (n.mul (y.cmap TrigonometricField.dz))).sub f.fst
  · exact (((Motion.disc_D l (((Disc.const _).mul y).mul v)).add a).add
      (n.mul (y.cmap Motion.da))).sub f.snd
  · exact (((m.cmap TrigonometricField.dt).add ((Motion.disc_j l).cmap TrigonometricField.dz)).add
      ((m.mul v).cmap Motion.da)).add ((m.mul l.snd.fst).cmap Motion.dq)

theorem state {X N J G I R : 𝓡 → ExteriorPotential.Sheet τ}
    (w : ∀ z, (c z).wall = .mk (X z) (N z) (J z) (G z) (I z) (R z))
    (dx : Disc X) (dn : Disc N) (dj : Disc J) (dg : Disc G) (di : Disc I) (dr : Disc R) :
    Disc c := by
  have dw : Disc (fun z => (c z).wall) := by
    simp_rw [w]
    refine .pi fun v => ?_
    cases v
    · exact dx
    · exact dn
    · exact dj
    · exact dg
    · exact di
    · exact dr
  exact dw.prodMk p.field

end LayerDisc

end ContinuationToEmission

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
