module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.OrderedFiberEquations
public import Mathlib.Topology.MetricSpace.Ultra.Pi
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume

/-!
# Packet pages and physical pages

On the packet page the angle is encoded (the angle derivative is
the coefficient multiplier). On the physical page it is an ordinary
base direction. Here we give the structures, and how to read their
agreement and joining predicates in terms of evaluation.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Instance caches in FastPack

These cost a bit to set up (many aliases) but are used broadly
in downstream modules; see the FastPack cache for the fields themselves.
-/

namespace HarmonicTransfer.FastPack
open Analysis.AsymptoticField

local instance normedStarGroupForall {I : Type} {E : Type} [Fintype I] [SeminormedAddCommGroup E]
    [StarAddMonoid E] [NormedStarGroup E] : NormedStarGroup (I → E) where
  norm_star_le f := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [Pi.star_apply, norm_star]
    exact norm_le_pi_norm f i

variable [Scale]

fast_pack (Pack Label 𝓒)

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} [CellCap b]

fast_pack b.Vol
fast_pack b.FVol

end HarmonicTransfer.FastPack

/-! ## Building the pages -/

namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField
open scoped FastPack

section

variable {M : Type} [NormedAddCommGroup M]

lemma strip_norm_le (f : Block → Strip → M) (b i) : ‖f b i‖ ≤ ‖f‖ :=
  (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)

lemma norm_le_of_strip {f : Block → Strip → M} {r} (h : ∀ b i, ‖f b i‖ ≤ r) : ‖f‖ ≤ r :=
  (pi_norm_le_iff_of_nonempty _).mpr fun b => (pi_norm_le_iff_of_nonempty _).mpr (h b)

end

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

-- Additional aliases aligned against the instance path in `Page` for
-- the concrete pages, to help syntactic matching. For local activation
-- here and in other calculations particularly involving these pages.
@[reducible] local instance (priority := high) cacheVol {b : Tile X} [CellCap b] :
    @NormedAlgebra 𝓒 (b.Vol) _
      (@SeminormedCommRing.toSeminormedRing _ NormedCommRing.toSeminormedCommRing) :=
  inferInstance

@[reducible] local instance (priority := high) cacheFVol {b : Tile X} [CellCap b] :
    @NormedAlgebra 𝓒 (b.FVol) _
      (@SeminormedCommRing.toSeminormedRing _ NormedCommRing.toSeminormedCommRing) :=
  inferInstance

open ContinuousLinearMap

section

variable {M : Type} [NormedAddCommGroup M] [NormedSpace 𝓒 M]

def stripMap (d : M →L[𝓒] M) : (Block → Strip → M) →L[𝓒] Block → Strip → M :=
  pi fun b => (pi fun i => d.comp (proj i)).comp (proj b)

theorem stripMap_apply (d : M →L[𝓒] M) (f : Block → Strip → M) (b i) :
    stripMap d f b i = d (f b i) := by
  simp only [stripMap, pi_apply, comp_apply, proj_apply]

def stripHom {R S : Type} [CommRing R] [CommRing S] (b : Block) (i : Strip)
    (h : R →+* S) : (Block → Strip → R) →+* S :=
  (h.comp (Pi.evalRingHom _ i)).comp (Pi.evalRingHom _ b)

omit [Scale] in
theorem stripHom_apply {R S : Type} [CommRing R] [CommRing S] (b : Block) (i : Strip)
    (h : R →+* S) (f : Block → Strip → R) : stripHom b i h f = h (f b i) := by
  simp [stripHom]

def stripPitch {R : Type} [CommRing R] [Algebra 𝓒 R] : Block → Strip → R :=
  fun _ i => algebraMap 𝓒 R ((eta * (i.sgn : 𝓡) : 𝓡) : 𝓒)

end

/-- Physical fields. -/
def fld (b : Tile X) [CellCap b] (et ex ea : X) : Page X (TrigonometricField b) b.FVol 𝓒 where
  dom := b.dom
  ev := TrigonometricField.ev
  lev x B i t q := stripHom B i (TrigonometricField.ev ((x, t), q))
  dt := TrigonometricField.pd et
  dx := TrigonometricField.pd ex
  da := TrigonometricField.pd ea
  dtL := stripMap (TrigonometricField.pd ((et, 0), 0))
  dxL := stripMap (TrigonometricField.pd ((ex, 0), 0))
  daL := stripMap (TrigonometricField.pd ((ea, 0), 0))
  dq := stripMap (TrigonometricField.pd (0, 1))
  lift := liftF
  pitch := stripPitch
  mount := mountF
  total := totalF

section

variable (b : Tile X) (y q : Tile 𝓡) (et ex : X)

abbrev SampleVol := Block → Strip → Packet ((b.prod y).prod q)

@[reducible] local instance (priority := high) cacheSampleRing :
    NormedCommRing (SampleVol b y q) := inferInstance

@[reducible] local instance (priority := high) cacheSample :
    @NormedAlgebra 𝓒 (SampleVol b y q) _
      (@SeminormedCommRing.toSeminormedRing _ NormedCommRing.toSeminormedCommRing) :=
  inferInstance

/-- Packet page with vertical tiles allowed to vary. -/
def packet
    (l : Packet b →L[𝓒] SampleVol b y q) (m : SampleVol b y q →L[𝓒] SampleVol b y q)
    (p : SampleVol b y q →L[𝓒] Packet b) :
    Page X (Packet b) (SampleVol b y q) (Pack Label 𝓒) where
  dom := b.dom
  ev := Packet.ev
  lev x B i a d := stripHom B i (Packet.ev ((x, a), d))
  dt := Packet.pd et
  dx := Packet.pd ex
  da := Packet.da
  dtL := stripMap (Packet.pd ((et, 0), 0))
  dxL := stripMap (Packet.pd ((ex, 0), 0))
  daL := stripMap Packet.da
  dq := stripMap (Packet.pd (0, 1))
  lift := l
  pitch := stripPitch
  mount := m
  total := p

def sampleLift : Packet b →L[𝓒] SampleVol b y q :=
  pi fun _ => pi fun _ => Pack.map (TrigonometricField.fst.comp TrigonometricField.fst)

/-- Sampled fields (no primitive). -/
def pktSample : Page X (Packet b) (SampleVol b y q) (Pack Label 𝓒) :=
  packet b y q et ex (sampleLift b y q) 0 0

end

/-- Packet fields. -/
def pkt (b : Tile X) [CellCap b] (et ex : X) : Page X (Packet b) b.Vol (Pack Label 𝓒) :=
  packet b yBand.tile b.qBand.tile et ex liftV mount totalV

/-- Rules of the Chronicle calculus for these pages. -/
class PagesTheory : Prop where
  fld_stack [Scale] {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (b : Tile X) [CellCap b] (et ex ea : X) : (fld b et ex ea).Stack
  pkt_stack [Scale] {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (b : Tile X) [CellCap b] (et ex : X) : (pkt b et ex).Stack
  pktSample_sound [Scale] {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (b : Tile X) {y q : Tile 𝓡} : y.dom = yBand.dom → q.dom = qBand.dom →
    ∀ et ex : X, (pktSample b y q et ex).Sound

attribute [instance] PagesTheory.fld_stack PagesTheory.pkt_stack
export PagesTheory (pktSample_sound)

section

variable (b : Tile X) [CellCap b] (et ex ea : X)

theorem fld_ev (x) : (fld b et ex ea).ev x = TrigonometricField.ev x := rfl

theorem fld_lev (x B j y q) (f : b.FVol) :
    (fld b et ex ea).lev x B j y q f = TrigonometricField.ev ((x, y), q) (f B j) :=
  stripHom_apply ..

variable (f : b.FVol) (B : Block) (j : Strip)

theorem fld_dtL : (fld b et ex ea).dtL f B j = TrigonometricField.pd ((et, 0), 0) (f B j) :=
  stripMap_apply ..

theorem fld_dxL : (fld b et ex ea).dxL f B j = TrigonometricField.pd ((ex, 0), 0) (f B j) :=
  stripMap_apply ..

theorem fld_daL : (fld b et ex ea).daL f B j = TrigonometricField.pd ((ea, 0), 0) (f B j) :=
  stripMap_apply ..

theorem fld_dq : (fld b et ex ea).dq f B j = TrigonometricField.pd (0, 1) (f B j) :=
  stripMap_apply ..

end

section

variable (b : Tile X) [CellCap b] (et ex : X)

theorem pkt_ev (x) : (pkt b et ex).ev x = Packet.ev x := rfl

theorem pkt_lev (x B j y q) (f : b.Vol) :
    (pkt b et ex).lev x B j y q f = Packet.ev ((x, y), q) (f B j) :=
  stripHom_apply ..

variable (f : b.Vol) (B : Block) (j : Strip)

theorem pkt_dtL : (pkt b et ex).dtL f B j = Packet.pd ((et, 0), 0) (f B j) :=
  stripMap_apply ..

theorem pkt_dxL : (pkt b et ex).dxL f B j = Packet.pd ((ex, 0), 0) (f B j) :=
  stripMap_apply ..

theorem pkt_daL : (pkt b et ex).daL f B j = Packet.da (f B j) :=
  stripMap_apply ..

theorem pkt_dq : (pkt b et ex).dq f B j = Packet.pd (0, 1) (f B j) :=
  stripMap_apply ..

end

/-- Locality of vertical derivatives in a single fiber. -/
lemma vertical_congr {b : Tile X} {Q : Tile 𝓡} {x : X} {q : 𝓡}
    (f g : TrigonometricField (b.prod Q)) (hx : x ∈ b.dom) (hq : q ∈ Q.dom)
    (h : ∀ q ∈ Q.dom, f (x, q) = g (x, q)) :
    TrigonometricField.pd (0, 1) f (x, q) = TrigonometricField.pd (0, 1) g (x, q) := by
  have e : TrigonometricField.lslice x f = TrigonometricField.lslice x g := by
    refine TrigonometricField.ext fun q hq => ?_
    rw [TrigonometricField.lslice_apply _ hx hq, TrigonometricField.lslice_apply _ hx hq, h q hq]
  rw [← TrigonometricField.lslice_apply _ hx hq, ← TrigonometricField.lslice_apply _ hx hq,
    ← TrigonometricField.pd_lslice, ← TrigonometricField.pd_lslice, e]

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
