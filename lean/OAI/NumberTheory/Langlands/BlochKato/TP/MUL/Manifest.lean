module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Gear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Skein
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Promote
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind

/-!
# Manifest interface: supplying movement operators

For the low-to-high handoff in arch label movement, P9 TP. Independent of the assembly from stitches, and
independent of the deductions (kinematics).

Given a packet of trimmed teeth on an edge, the writer supplies a raw
operator implementing any integer samples on the teeth; when these come from
rounding a legible coefficient at suitable denominator, an X gear that is
its promotion. For wind windows (families of such packets) we also
require additive generators on rectangular two-pin slots, representing
the raw operators using only *live* tuples of teeth (cf. Pixel.Chorus).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Light Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {J : Type}

section
variable (r : Rates K) (q : Bells I) (o : Chorus I K J)

/-- Tuple cells in a batch. -/
abbrev ions (n : ℕ) : Type :=
  Σ i, {h // Live r (pier (q n i)) (o.e n i) h}

def tooth (k : J) (n : ℕ) (u : ions r q o n) : (o.brush k).teeth n :=
  ⟨u.1, u.2.val k⟩

end

variable {R : Type} [Ring R]

variable (I K) in
structure Entry where
  brush : Brush I K
  x : ℕ
  y : ℕ
  edge : HS I K
  side : Bool
  stamp : HP I K

namespace Entry
variable (p : Entry I K)

def fee : HD I K := mark (if p.side then p.y else p.x) p.stamp

def wall : HD I K := seam p.x p.y p.edge

abbrev Operators (F : Fabric R (HD I K)) :=
  Zrows p.brush.teeth → F.Op F {p.wall} p.fee

def Valid (r : Rates K) : Prop :=
  p.x ≠ p.y ∧ p.brush.Etches r p.edge p.side p.stamp

/-- The tags of the teeth have these values, and the packet reads this hue.
There may be more than one such hue (e.g. the hue and its cuff). -/
def Exhibits (v : Aqp p.brush.teeth) (f : Hue I K) : Prop :=
  p.brush.Reads f ∧ ∀ᶠ n in uf.f, ∀ t, v.val n t = p.brush.sample f n t

variable {p} {r : Rates K}

theorem Valid.fee_nonneg (h : p.Valid r) : 0 ≤ p.fee :=
  mark_nonneg.mpr h.2.pin.nonneg

theorem Valid.wall_nonneg (h : p.Valid r) : 0 ≤ p.wall :=
  seam_nonneg h.2.nn

end Entry

/-- Raw writer for every possible entry of the manifest.
Only valid entries will matter. -/
structure Writer (F : Fabric R (HD I K)) where
  op (p : Entry I K) : p.Operators F

namespace Writer

variable {F : Fabric R (HD I K)} {a : Dust F}

def Declares (w : Writer F) (r : Rates K) (m : Mask a.X) : Prop :=
  ∀ p : Entry I K, p.Valid r → ∀ {d : HZ} {z v}, Q.intReal ≤ d.intReal → Round d z v →
    ∃ (g : a.Good {p.wall}) (o : a.X.Op a.X {p.wall} p.fee),
      Dust.Promotes g g d (w.op p z) o ∧
      ∀ f, p.Exhibits v f → m.Gear f p.x p.y p.edge o

end Writer

variable (I K J) in
/-- The data used for a family of plateau packets and a pair of pins. -/
structure Concert where
  x : ℕ
  y : ℕ
  q : Bells I
  o : Chorus I K J
  edge : J → HS I K
  stamp : HP I K
  X : HP I K
  Y : HP I K
  a : HB I
  b : HB I

namespace Concert

variable (c : Concert I K J)

def pins : Set (HD I K) := {mark c.x c.X, mark c.y c.Y}

def entry (k : J) : Entry I K :=
  ⟨c.o.brush k, c.x, c.y, c.edge k, false, c.stamp⟩

abbrev cells (r : Rates K) := ions r c.q c.o

def pull (r : Rates K) (k : J) (z : Zrows (c.o.brush k).teeth) : Zrows (c.cells r) :=
  fun n u => z n (tooth r c.q c.o k n u)

/-- We ask that the packets from this family satisfy the Ghost conditions,
the pins are at the indicated primes, and each plateau is thick enough.
Profiles of the packet bills avoid the pins. -/
structure Valid (r : Rates K) : Prop where
  xy : c.x ≠ c.y
  etch (k) : (c.o.brush k).Etches r (c.edge k) false c.stamp
  away : ∀ᶠ n in uf.f, ∀ i k, Away (pier (c.q n i)) (c.o.e n i k).bill
  chamber : ∀ᶠ n in uf.f, ∀ i k, (c.o.e n i k).Chamber r (pier (c.q n i))

  ha : 0 ≤ c.a
  hb : 0 ≤ c.b
  coinX : RingsCoin c.q c.a c.X
  coinY : RingsCoin c.q c.b c.Y
  hails (k) : Hails c.q c.a c.b (c.edge k)

theorem Valid.entry {c : Concert I K J} {r : Rates K}
    (h : c.Valid r) (k : J) : (c.entry k).Valid r :=
  ⟨h.xy,h.etch k⟩

end Concert

namespace Writer

variable {F : Fabric R (HD I K)} {a : Dust F}

/-- The pin-slot realization by additive generators indexed by tuple cells.
Each generator intertwines the writer with multiplication by the corresponding
teeth labels (on the tuple cells), paying the operator fee on the RHS.
The Skein bound is the scale control needed on passing to X. -/
structure Voices (w : Writer F) (r : Rates K) (c : Concert I K J)
    (g : a.Good c.pins) (d : HD I K)
    (σ : Zrows (c.cells r) →+ F.slot c.pins d) : Prop where
  skein : Skein (g.toOK.ball c.pins d) σ
  act (k : J) (i : F.Covers {(c.entry k).wall} c.pins)
      {d'} (u : d + (c.entry k).fee ≤ d') (v : d ≤ d')
      (z : Zrows (c.o.brush k).teeth) (y : Zrows (c.cells r)) :
    (((w.op (c.entry k) z).restrict i).map u).f (σ y) =
      (F.up c.pins v).f (σ (c.pull r k z * y))

def Resonates (w : Writer F) (r : Rates K) (a : Dust F) : Prop :=
  ∀ {J : Type} [Finite J] [Nonempty J] (c : Concert I K J), c.Valid r →
    ∀ (g : a.Good c.pins) (d : HD I K), d.2 = 0 →
      ∀ s ∈ (g.toOK.ball c.pins d).b topCut, ∃ σ, w.Voices r c g d σ ∧ σ 1 = s

end Writer

/-- Supply a writer with the two properties. -/
def Mask.Manifest {F : Fabric R (HD I K)} {a : Dust F} (m : Mask a.X) (r : Rates K) : Prop :=
  ∃ w : Writer F, w.Declares r m ∧ w.Resonates r a

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
