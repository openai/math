module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Sync
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.PreservationByGraphConversion
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalRegionsForPotentialFlow

/-!
# Low-rate and span interface

Vacuum estimates for the slow evolution and for the nominal beds.
Here there is no need to separate an axial carrier from each
amplitude; all the spatial derivatives themselves are cheap.

We separate three aspects:

* structural preservation by all operators
  (support, qualitative derivative rates, dependence on parameters);
* sharp value estimates at a fixed time;
* equality on a time slice for operators without time derivatives,
  even between different spans.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ExteriorPotential

open Analysis.AsymptoticField Filter Set Topology Packet
open scoped FastPack

variable [Scale]

section
variable {τ : Tile 𝓡}

abbrev LabelsIn (L : Label → Prop) (f : Sheet τ) : Prop :=
  ∀ i, ¬L i → f i = 0

abbrev TimeSlow (k : 𝓡 → ℝ) (f : Sheet τ) : Prop :=
  ∀ i, TrigonometricField.Rate Frame.et (fun x => k x.1) (f i)

abbrev SpaceSlow (k : 𝓡 × 𝓡 → ℝ) (f : Sheet τ) : Prop :=
  ∀ i, TrigonometricField.Rate Frame.ez k (f i)

/-- Space rate does not increase at nearby points on its natural
width. -/
structure SpaceOK (τ : Tile 𝓡) (k : 𝓡 × 𝓡 → ℝ) : Prop where
  rate : (τ.prod zTile).RateOK Frame.ez k
  slow {t} (ht : t ∈ τ.dom) {z z'} : ‖z' - z‖ < (k (t, z))⁻¹ → k (t, z') ≤ k (t, z)

/-- Low temporal labels only (axial shifts and angular modes allowed),
with spatial rates. -/
def Light (k : 𝓡 × 𝓡 → ℝ) (f : Sheet τ) : Prop :=
  LabelsIn Label.low f ∧ SpaceSlow k f

structure Carries [Vacuum] (P : Sheet τ → Prop) : Prop where
  self {y f} (h : Valid y) (hy : P y) (hf : P f) : Outputs fun g => P (g y f)

  inc {y p w} (h : Valid y) (hy : P y) (hp : P p) (hw : P w) : IncOutputs fun g => P (g y p w)

end

variable [Vacuum]

/-- Qualitative preservation. Uses the low-rate costs (time and space
rates independent of carrier label) and label-support predicates. -/
class LowQual : Prop where
  labelsIn {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] {L}
    (h : L 0) (add : ∀ ⦃i j⦄, L i → L j → L (i + j)) :
    Carries (τ := τ) (LabelsIn L)
  timeSlow {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] {k}
    (h : (τ.prod zTile).RateOK Frame.et (fun x => k x.1)) :
    Carries (τ := τ) (TimeSlow k)
  spaceSlow {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] {k} (h : SpaceOK τ k) :
    Carries (τ := τ) (SpaceSlow k)

export LowQual (labelsIn timeSlow spaceSlow)

section
variable {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] [LowQual]

lemma all_single [WallLaws] {y f : Sheet τ} (h : Valid y) (hy : Single y) (hf : Single f) :
    Outputs fun g => Single (g y f) := by
  have l := (labelsIn (L := (· = 0)) rfl (by rintro _ _ rfl rfl; simp)).self h hy.sole hf.sole
  have r := all_real h hy.real hf.real
  exact Outputs.core.imp fun _ pick => ⟨pick r, pick l⟩

variable {k : 𝓡 → ℝ} {j : 𝓡 × 𝓡 → ℝ}
  (ht : (τ.prod zTile).RateOK Frame.et (fun x => k x.1))
  (hz : SpaceOK τ j)

include ht hz

lemma all_horizontal [WallLaws] {y f : Sheet τ} (h : Valid y)
    (hy : Horizontal (fun x => k x.1) j y) (hf : Horizontal (fun x => k x.1) j f) :
    Outputs fun g => Horizontal (fun x => k x.1) j (g y f) := by
  have l := (labelsIn Label.low_zero (fun _ _ => Label.low.add)).self h hy.low hf.low
  have r := all_real h hy.real hf.real
  have t := (timeSlow ht).self h hy.t hf.t
  have z := (spaceSlow hz).self h hy.z hf.z
  exact Outputs.core.imp fun _ pick => ⟨pick r, pick l, pick t, pick z⟩

lemma inc_horizontal {y p w : Sheet τ} (h : Valid y)
    (hy : Horizontal (fun x => k x.1) j y) (hp : Horizontal (fun x => k x.1) j p)
    (hw : Horizontal (fun x => k x.1) j w) :
    IncOutputs fun g => Horizontal (fun x => k x.1) j (g y p w) := by
  have l := (labelsIn Label.low_zero (fun _ _ => Label.low.add)).inc h hy.low hp.low hw.low
  have r := inc_real h hy.real hp.real hw.real
  have t := (timeSlow ht).inc h hy.t hp.t hw.t
  have z := (spaceSlow hz).inc h hy.z hp.z hw.z
  exact IncOutputs.core.imp fun _ pick => ⟨pick r, pick l, pick t, pick z⟩

end

/-! ## Time slice bounds -/

section
variable {τ : Tile 𝓡}

abbrev OnSlice (t : 𝓡) (f : Sheet τ) (b : ℝ) : Prop :=
  ∀ i z, ‖f i (t, z)‖ ≤ b

/-- Low-frequency approximation of flat potential. -/
def lead (s : Side) (m : ℤ) : 𝓒 := match s with
  | .inner => if m = 0 then -2 else (m.natAbs : 𝓒)⁻¹
  | .outer => if m = 0 then 0 else -(m.natAbs : 𝓒)⁻¹

/-- Model flat-potential multiplier (ignores axial derivatives). -/
def impedance : Side → (Sheet τ →L[𝓒] Sheet τ)
  | .inner => amInv - (mean + mean)
  | .outer => -amInv

omit [Vacuum] in
theorem impedance_coeff (s : Side) (p : Sheet τ) (i) :
    impedance s p i = lead s (Label.m i) • p i := by
  have n : ((Label.m i).natAbs : 𝓒) = Label.am i := by simp [Label.am]
  cases s
  · change (amInv p - (mean p + mean p)) i = _
    simp only [Pack.sub_apply, amInv_apply, Pack.add_apply, mean_apply, lead, n]
    split
    next h =>
      simp only [Label.am_eq_zero.mpr h, inv_zero, zero_smul, zero_sub, neg_smul, two_smul]
    next => simp only [add_zero, sub_zero]
  · change (-amInv p) i = _
    simp only [Pack.neg_apply, amInv_apply, lead, n]
    split
    next h => simp only [Label.am_eq_zero.mpr h, inv_zero, zero_smul, neg_zero]
    next => rw [neg_smul]

structure Thin (τ : Tile 𝓡) (t : 𝓡) (k : 𝓡 × 𝓡 → ℝ) (σ : ℝ) : Prop where
  dom : t ∈ τ.dom
  space : SpaceOK τ k
  bound (z) : k (t, z) ≤ σ
  small : σ < 1

variable [ExRad]

/-- Allowed larger flux primitive for exterior mean. -/
def SliceFlux (s : Side) (t : 𝓡) (σ : ℝ) (f : Sheet τ) (A : ℝ) : Prop :=
  ∀ i z, ‖f i (t, z)‖ ≤ if s = .outer ∧ Label.m i = 0 then σ⁻¹ * A else A

/-- Accuracy of flat low-frequency approximation. Outward we also
pay an inverse exterior radius because of truncation. -/
def leadRate (s : Side) (σ : ℝ) : ℝ :=
  if s = .inner then σ else max σ ‖ExRad.R‖⁻¹

/-- Bounds at time `t` for lights with rate ≤ σ, height ≤ h from
reference, and flux datum of size A. -/
structure ThinBounds (s : Side) (t : 𝓡) (σ h A : ℝ) (y f : Sheet τ) : Prop where
  vel (d) : OnSlice t (ExteriorPotential.vel s y f d) A
  intVel (d) : OnSlice t (ExteriorPotential.intVel s y f d) (h * A)
  cvt_sub : OnSlice t (ExteriorPotential.cvt s y f - f) (h * A)
  pot : OnSlice t (ExteriorPotential.pot s y f) A
  potOut (hs : s = .outer) : OnSlice t (ExteriorPotential.potOut y f) A
  pot_mean_outer (hs : s = .outer) {i} (hm : Label.m i = 0) (z) :
    ‖ExteriorPotential.pot s y f i (t, z)‖ ≤ σ * A

  pot_lead (i z) :
    ‖ExteriorPotential.pot s y f i (t, z) - lead s
      (Label.m i) * f i (t, z)‖ ≤ max h (leadRate s σ) * A

/-- Sensitivity of potential and velocity to a height change. -/
structure ThinSub (s : Side) (t : 𝓡) (b : ℝ) (y y' f : Sheet τ) : Prop where
  vel (d) : OnSlice t (ExteriorPotential.vel s y f d - ExteriorPotential.vel s y' f d) b
  pot : OnSlice t (ExteriorPotential.pot s y f - ExteriorPotential.pot s y' f) b

end

/-- Quantitative version: bounds on time slices controlled by light
space rates on a tile. -/
class LowSize [ExRad] : Prop where
  thin {τ : Tile 𝓡} [FrameCap (τ.prod zTile)]
    {s t k σ h A} (a : Thin τ t k σ)
    {y f : Sheet τ} (v : Valid y) (hy : Light k y) (hf : Light k f)
    (bh : OnSlice t (y - half) h) (b : SliceFlux s t σ f A) :
    ThinBounds s t σ h A y f
  thin_sub {τ : Tile 𝓡} [FrameCap (τ.prod zTile)]
    {s t k σ δ A} (a : Thin τ t k σ)
    {y y' f : Sheet τ} (v : Valid y) (v' : Valid y')
    (hy : Light k y) (hy' : Light k y') (hf : Light k f)
    (bh : OnSlice t (y - y') δ) (b : SliceFlux s t σ f A) :
    ThinSub s t (δ * A) y y' f

  thin_inc {τ : Tile 𝓡} [FrameCap (τ.prod zTile)]
    {t k σ A} (a : Thin τ t k σ)
    {y p w : Sheet τ} (v : Valid y) (hy : Light k y) (hp : Light k p) (hw : Light k w)
    (bp : OnSlice t p A) (bw : OnSlice t w A) :
    IncOutputs fun g => OnSlice t (g y p w) A

export LowSize (thin thin_inc thin_sub)

/-- At large distances only low carriers remain, with potential trace
given to first approximation by `lead`. -/
class FarAPI : Prop where
  flatPot_zero {w} {f : Skt} (h : Macro w f) (s) (l : Label) {t z} (ht : t ∈ timeTile.dom)
    (hz : Real.exp 100 < ‖z‖) :
    ‖flatPot s f l (t, z) - lead s (Label.m l) * f l (t, z)‖ ≤
      Real.exp 100 * ‖f‖ / min ‖z‖ ‖P‖

export FarAPI (flatPot_zero)

end HarmonicTransfer.ExteriorPotential

/-! ## Synchronization

The operators on spatial slices respect `Packet.Sync` (equality of
all packets at times belonging to both tiles and in a given set).
No openness is needed; synchronized times can be isolated.
-/

namespace HarmonicTransfer

open Analysis.AsymptoticField Filter Set Topology ExteriorPotential
open scoped FastPack

variable [Scale]

namespace ExteriorPotential

open Packet

/-- Hypotheses for synchronization: the wall operators synchronize.
`SliceAPI.operators` records general hypotheses on the flat potentials
so we need no other assumptions on them. -/
class SliceAPI [Vacuum] : Prop where
  operators : WallLaws
  flatPot {τ σ : Tile 𝓡} [FrameCap (τ.prod zTile)] [FrameCap (σ.prod zTile)]
    {s} {f : Sheet τ} {f' : Sheet σ} (hf : Sync s f f') (e) :
    Sync s (ExteriorPotential.flatPot e f) (ExteriorPotential.flatPot e f')
  flatPotOut {τ σ : Tile 𝓡} [FrameCap (τ.prod zTile)] [FrameCap (σ.prod zTile)]
    {s} {f : Sheet τ} {f' : Sheet σ} (hf : Sync s f f') :
    Sync s (ExteriorPotential.flatPotOut f) (ExteriorPotential.flatPotOut f')

theorem taylorInvariant_sync (t : Bool → Tile 𝓡) (s) :
    TaylorInvariant (fun f : SheetsOver t => Sync s (f false) (f true)) univ where
  one := .one
  add := Sync.add
  smul r _ hf := hf.smul r
  mul := Sync.mul
  dz := Sync.dz
  da := Sync.da
  gz := Sync.gz
  red := Sync.red
  lim _ _ hf hg := Sync.of_ev fun x hx hy h =>
    tendsto_nhds_unique_of_eventuallyEq
      (((continuous_ev x).tendsto _).comp (hg false trivial))
      (((continuous_ev x).tendsto _).comp (hg true trivial))
      (.of_forall fun n => (hf n).ev_eq x hx hy h)

end ExteriorPotential

namespace Packet.Sync

-- To use binary relations as preservation hypotheses, regard pairs
-- as families indexed by Bool.
private def tiles (τ σ : Tile 𝓡) : Bool → Tile 𝓡
 | false => τ
 | true => σ

variable {τ σ : Tile 𝓡} {s : Set 𝓡}
 {y f p w : Sheet τ} {y' f' p' w' : Sheet σ}

private def pair (x : Sheet τ) (x' : Sheet σ) : SheetsOver (tiles τ σ)
 | false => x
 | true => x'

theorem bernTerm (hy : Sync s y y') {v : Dir → Sheet τ} {v' : Dir → Sheet σ}
    (hv : ∀ d, Sync s (v d) (v' d)) (hs : IsOpen s) :
    Sync s (ExteriorPotential.bernTerm y v) (ExteriorPotential.bernTerm y' v') :=
  (taylorInvariant_sync (tiles τ σ) s).bernTerm (fun _ hx => hx.dt hs)
    (y := pair y y') (v := fun i d => pair (v d) (v' d) i) hy hv

private theorem transport2 (op : (t : Tile 𝓡) → Sheet t → Sheet t → Sheet t)
    (h : let out := fun i => op (tiles τ σ i) (pair y y' i) (pair f f' i)
         Sync s (out false) (out true)) :
    Sync s (op τ y f) (op σ y' f') :=
  h

private theorem transport3 (op : (t : Tile 𝓡) → Sheet t → Sheet t → Sheet t → Sheet t)
    (h : let out := fun i => op (tiles τ σ i) (pair y y' i) (pair f f' i) (pair w w' i)
         Sync s (out false) (out true)) :
    Sync s (op τ y f w) (op σ y' f' w') :=
  h

private theorem ok (h : Valid y) (h' : Valid y') : ∀ i ∈ univ, Valid (pair y y' i)
 | false, _ => h
 | true, _ => h'

variable [FrameCap (τ.prod zTile)] [FrameCap (σ.prod zTile)]

private local instance (i) : FrameCap ((tiles τ σ i).prod zTile) :=
  match i with
  | false => inferInstanceAs (FrameCap (τ.prod zTile))
  | true => inferInstanceAs (FrameCap (σ.prod zTile))

variable [Vacuum] [SliceAPI]
  (hy : Sync s y y') (hf : Sync s f f') (hp : Sync s p p') (hw : Sync s w w')
  (v : Valid y) (v' : Valid y') (e : Side) (d : Dir)

section
omit [Vacuum] [SliceAPI]
include hy hp hw v v'

theorem incVel : Sync s (ExteriorPotential.incVel y p w d) (ExteriorPotential.incVel y' p' w' d) :=
  transport3 (fun _ y p w => ExteriorPotential.incVel y p w d) <|
  (taylorInvariant_sync (tiles τ σ) s).incVel (ok v v')
    (f := pair p p') (g := pair w w') hy hp hw d

theorem incInt : Sync s (ExteriorPotential.incInt y p w d) (ExteriorPotential.incInt y' p' w' d) :=
  transport3 (fun _ y p w => ExteriorPotential.incInt y p w d) <|
  (taylorInvariant_sync (tiles τ σ) s).incInt (ok v v')
    (f := pair p p') (g := pair w w') hy hp hw d

theorem incPot : Sync s (ExteriorPotential.incPot y p w) (ExteriorPotential.incPot y' p' w') :=
  transport3 (fun _ => ExteriorPotential.incPot) <|
  (taylorInvariant_sync (tiles τ σ) s).incPot (ok v v')
    (f := pair p p') (g := pair w w') hy hp hw

theorem incCorr : Sync s (ExteriorPotential.incCorr y p w) (ExteriorPotential.incCorr y' p' w') :=
  transport3 (fun _ => ExteriorPotential.incCorr) <|
  (taylorInvariant_sync (tiles τ σ) s).incCorr (ok v v')
    (f := pair p p') (g := pair w w') hy hp hw

end

attribute [local instance] SliceAPI.operators

include hf

theorem flatPot : Sync s (ExteriorPotential.flatPot e f) (ExteriorPotential.flatPot e f') :=
  SliceAPI.flatPot hf e

theorem flatPotOut : Sync s (ExteriorPotential.flatPotOut f) (ExteriorPotential.flatPotOut f') :=
  SliceAPI.flatPotOut hf

include hy v v'

theorem vel : Sync s (ExteriorPotential.vel e y f d) (ExteriorPotential.vel e y' f' d) :=
  transport2 (fun _ y f => ExteriorPotential.vel e y f d) <|
  (taylorInvariant_sync (tiles τ σ) s).vel (fun _ hx => hx.flatPot e) (ok v v')
    (f := pair f f') hy hf d

theorem intVel : Sync s (ExteriorPotential.intVel e y f d) (ExteriorPotential.intVel e y' f' d) :=
  transport2 (fun _ y f => ExteriorPotential.intVel e y f d) <|
  (taylorInvariant_sync (tiles τ σ) s).intVel (fun _ hx => hx.flatPot e) (ok v v')
    (f := pair f f') hy hf d

theorem pot : Sync s (ExteriorPotential.pot e y f) (ExteriorPotential.pot e y' f') :=
  transport2 (fun _ => ExteriorPotential.pot e) <|
  (taylorInvariant_sync (tiles τ σ) s).pot (fun _ hx => hx.flatPot e) (ok v v')
    (f := pair f f') hy hf

theorem cvt : Sync s (ExteriorPotential.cvt e y f) (ExteriorPotential.cvt e y' f') :=
  transport2 (fun _ => ExteriorPotential.cvt e) <|
  (taylorInvariant_sync (tiles τ σ) s).cvt (fun _ hx => hx.flatPot e) (ok v v')
    (f := pair f f') hy hf

end Packet.Sync

namespace ExteriorPotential
open Packet

variable [Vacuum] [SliceAPI] {τ : Tile 𝓡} [FrameCap (τ.prod zTile)]

theorem invariant_sync {s : Set 𝓡} (hs : IsOpen s) :
    Invariant (fun f : Bool → Sheet τ => Sync s (f false) (f true)) univ where
  toTaylorInvariant := taylorInvariant_sync _ _
  dt _ hf := hf.dt hs
  flatPot e _ hf := hf.flatPot e
  flatPotOut hf := hf.flatPotOut

end ExteriorPotential

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
