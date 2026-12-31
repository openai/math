module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TestBasic

/-!
# Through-field feedback data

To get exact harmonic fields in the vacuum, it's the jumps that we
patch; we have thus to cope with the discrepancy of the resulting
global field from the local one. Cylinder solves have trial data
for the "common" field to be included on *both* sides. In the
feedback it should encode, near the center axially, the discrepancy
(global minus cylinder self, comparing the **inner** fields) plus
incident change.

Specifically we take the following data (traces in low packets):

* potential trace on the unit cylinder;
* radial velocity trace there, in primitive form
  (recover trace by `Packet.red`, i.e. here differentiate axially
  on angular mean, identity otherwise);
* diagnostic for the contribution to the regular jet (no singular part).

At the raw potential trace level we allow rather big bounds. After reduction the
bounds are small, thanks to derivative (and jet) estimates on through-fields.

See the Schwarz construction around A14/A16. Below, we give also
the box (for the contractive through-field update) and its scaling lemma.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField
variable [Scale]

namespace ThroughLayer
open scoped FastPack

/-- Power bounds in terms of `Dawn`. -/
abbrev cost (x : ℝ) := scalePowerNorm (0.001 * x)

abbrev Trace := ∀ s : Segment, Packet s.slab

def Trace.Small (f : Trace) (M : ℝ) : Prop :=
  ∀ s i x, x ∈ s.slab.dom → JetBound (s.directions x) (f s i) x M

@[mk_iff]
structure Trace.Fits (f : Trace) : Prop where
  real : ∀ s, star (f s) = f s
  low : ∀ s i, Label.tl i ≠ 0 → f s i = 0
  sync : ∀ i x, x ∈ Segment.full.slab.dom → Early x.1 →
    f .pre i x = f .full i x
  blank : ∀ s i x, x ∈ s.slab.dom → Overlap x.1 → f s i x = 0

variable [Capacity]

/-- Through-field feedback data: potential, flux primitive, jet contribution. -/
abbrev Common := Trace × Trace × Cap.Goal

namespace Common
abbrev pot (c : Common) := c.1
abbrev flux (c : Common) := c.2.1
abbrev tell (c : Common) := c.2.2

abbrev gradTrace (c : Common) : Trace := fun s => Packet.red (c.pot s)

/-- Regularity and sizes: bound `M` for raw potential, `m` for all the rest. -/
@[mk_iff]
structure Fits (c : Common) (M m : ℝ) : Prop where
  pot : c.pot.Fits
  flux : c.flux.Fits
  potSmall : c.pot.Small M
  gradSmall : c.gradTrace.Small m
  fluxSmall : c.flux.Small m
  tellSlow : ∀ l, Cap.Slow .wide (c.tell l)
  tellSmall : ‖c.tell‖ ≤ m

abbrev Valid (c : Common) := c.Fits (cost 7) (cost (-1.6))

end Common

end ThroughLayer

namespace FastPack
open ThroughLayer

fast_pair 𝓡 Trace

variable [Capacity]
fast_pair 𝓡 Common

end FastPack

/-! ## Closed disk properties of the through-field box -/

open scoped FastPack

theorem IsTest.jet {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {b : Tile X} {x} (hx : x ∈ b.dom) (P : Set X) {r} (hr : 0 ≤ r) :
    IsTest (fun f : TrigonometricField b => JetBound P f x r) := by
  have h : IsTest (fun f : TrigonometricField b =>
      ∀ vs, (∀ v ∈ vs, v ∈ P) → ‖TrigonometricField.pds vs f x‖ ≤ r) :=
    .all fun vs => .all fun _ =>
      (IsTest.norm_le hr).cmap ((TrigonometricField.evL x).comp (TrigonometricField.pds vs))
  refine h.iff fun f => ?_
  simp only [TrigonometricField.pds_apply _ _ hx]
  exact ⟨JetBound.bound, fun h => ⟨(f.jet hx).reg, h⟩⟩

namespace ThroughLayer.Trace

private abbrev field (s : Segment) (i : Label) : Trace →L[𝓡] TrigonometricField s.slab :=
  (Pack.proj 𝓡 i).comp (.proj s)

private abbrev atLoc (s : Segment) (i : Label) (x : 𝓡 × 𝓡) : Trace →L[𝓡] 𝓒 :=
  ((TrigonometricField.evL x).restrictScalars 𝓡).comp (field s i)

theorem test_small {M} (hM : 0 ≤ M) : IsTest (fun f => Small f M) :=
  .all fun s => .all fun i => .all fun x => .all fun hx =>
    (IsTest.jet hx (s.directions x) hM).map (field s i)

theorem test_fits : IsTest Fits := by
  change IsTest (fun f => Fits f)
  simp only [fits_iff]
  refine .and (.all fun s => ?_) (.and ?_ (.and ?_ ?_))
  · exact IsTest.star.map (show Trace →L[𝓡] Packet s.slab from .proj s)
  · exact .all fun s => .all fun i => .all fun _ => IsTest.eq (field s i) 0
  · exact .all fun i => .all fun x => .all fun _ => .all fun _ =>
      IsTest.eq (atLoc .pre i x) (atLoc .full i x)
  · exact .all fun s => .all fun i => .all fun x => .all fun _ => .all fun _ =>
      IsTest.eq (atLoc s i x) 0

variable {M : ℝ} {f : Trace}

theorem Small.bound (h : Small f M) (s) : ‖f s‖ ≤ M :=
  Packet.norm_le (fun i x hx => (h s i x hx).norm)

theorem Small.norm (h : Small f M) : ‖f‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h.bound .pre))).mpr h.bound

theorem Small.scale (h : Small f M) (a : 𝓡) {M'} (ha : ‖a‖ * M ≤ M') :
    Small (a • f) M' :=
  fun s i x hx => ((JetBound.const a).smul (h s i x hx)).mono ha

theorem Fits.scale (h : Fits f) (a : 𝓡) : Fits (a • f) where
  real s := by simp [h.real]
  low s i hi := by simp [h.low s i hi]
  sync i x hx ht := congrArg (a • ·) (h.sync i x hx ht)
  blank s i x hx ht := by change a • f s i x = 0; rw [h.blank s i x hx ht, smul_zero]

end ThroughLayer.Trace

namespace ThroughLayer.Common

variable [Capacity]
open ContinuousLinearMap

private def gradL : Common →L[𝓡] Trace :=
  pi (fun s => (Packet.red.restrictScalars 𝓡).comp ((proj s).comp (fst _ _ _)))

private theorem grad_scale (c : Common) (a : 𝓡) : (a • c).gradTrace = a • c.gradTrace :=
  map_smul gradL a c

variable {M m : ℝ} {c : Common}

theorem test_fits (hM : 0 ≤ M) (hm : 0 ≤ m) : IsTest (fun c => Fits c M m) := by
  simp only [fits_iff]
  refine Trace.test_fits.fst.and ?_
  refine Trace.test_fits.fst.snd.and ?_
  refine (Trace.test_small hM).fst.and ?_
  refine ((Trace.test_small hm).map gradL).and ?_
  refine (Trace.test_small hm).fst.snd.and ?_
  have h : IsTest (fun g : Cap.Goal => ‖g‖ ≤ m ∧ ∀ l, Cap.Slow .wide (g l)) :=
    ⟨(Cap.signal_box _ hm).toIsDisk, (Cap.signal_box _ hm).isClosed⟩
  exact h.snd.snd.iff (fun _ => and_comm)

theorem box (hM : 0 ≤ M) (hm : 0 ≤ m) : IsBox {c | Fits c M m} :=
  (test_fits hM hm).box (max M m) fun _ h =>
    max_le_max h.potSmall.norm (max_le h.fluxSmall.norm h.tellSmall)

theorem Fits.scale (h : Fits c M m) (a : 𝓡) {M' m'}
    (ha : ‖a‖ * M ≤ M') (ha' : ‖a‖ * m ≤ m') : Fits (a • c) M' m' where
  pot := h.pot.scale a
  flux := h.flux.scale a
  potSmall := h.potSmall.scale _ ha
  gradSmall := by rw [grad_scale]; exact h.gradSmall.scale _ ha'
  fluxSmall := h.fluxSmall.scale _ ha'
  tellSlow l := (h.tellSlow l).smul_real a
  tellSmall := (norm_smul _ _).trans_le
    ((mul_le_mul_of_nonneg_left h.tellSmall (norm_nonneg _)).trans ha')

end ThroughLayer.Common
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
