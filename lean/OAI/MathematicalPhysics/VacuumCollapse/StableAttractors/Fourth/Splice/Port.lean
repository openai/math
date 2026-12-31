module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.RunLink
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.SeamLamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Passage

/-!
# Section ports

Interface within the splice argument. A *port* is a seam-to-section map,
one column per tile and fiber, with lamp data to specify the principal
matrix. `Lit` = sharp lamp bounds and the column data are packets with
corresponding principal profiles.

`Stage.Route`: can build seam transfer matrices given lit ports on the
two legs (common normalization). Matching condition: at the model level, they
match **full** window transmission of the entry port data up to negligible.
Physical reconstruction is separate.

For the theorem see `Splice.Route`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K)
open Run
open scoped ComplexConjugate

variable [Epoch]

section Internal
variable [Cur]

/-- A leg on either side of a window: seam time, U coordinate of section,
seam tiles and markers on the section. On entry, tracing from seam to
section goes forward in time; on exit it goes backward. -/
structure Leg (R : Region) where
  seam : ℝ
  u : ℝ
  tiles : Finset R.Tile
  spot : R.Tile → Spot

/-- Block colors frozen using a common reference. -/
abbrev ColorMap (k : Shape) := (b : k.Pair) → (Slot k b → ℂ) ≃L[ℂ] Color k b

/-- Costed columns for data on the section, and block-diagonal lamp matrices. -/
structure Port (R : Region) (k : Shape) where
  /-- Intended: axial data on tangential torus (includes price of the fiber). -/
  data : R.Tile → Fiber k → Window.Data k
  lamp : R.Tile → (b : k.Pair) → Color k b ≃L[ℂ] Color k b

variable {R : Region} {k : Shape}

namespace Leg
variable (L : Leg R) (bin : Bin R)

def atom (i : R.Tile) (f : Fiber k) : Atom R k := ⟨L.seam, i, f⟩

def event (y : X 3) : X 4 := bin.deck.host.y (X.cons L.u y)

def center (i : R.Tile) : X 4 := bin.deck.host.y (L.spot i).x

/-- Full seam-phase carrier, restricted to the section. -/
def carr (i : R.Tile) (f : Fiber k) (y : X 3) : ℂ :=
  WKB.carrier (L.atom i f).φ (L.atom i f).M (L.event bin y)

end Leg

/-- Unit basis in a selected block, zero for other fibers. -/
def unit (f : Fiber k) (b : k.Pair) : Color k b :=
  WithLp.toLp 2 (fun j => if f = .inr ⟨b, j⟩ then 1 else 0)

end Internal

variable {R : Region} {k : Shape}

namespace Leg

/-- Geometry and tiles acceptable at either end. In particular, linkage of markers
to tiles, and clustering in position and longitudinal frequency. -/
structure Good (s : Stage R k) (L : ℋ (Leg R)) : Prop where
  ends : Ev ((L.seam = s.bin.s ∧ L.u = s.bin.entry) ∨
    (L.seam = s.bin.t ∧ L.u = s.bin.exit))
  card : K.Bd (10*s.m) (Nat.cast (R := ℝ) L.tiles.card)
  mark : Ev (∀ i ∈ L.tiles, (L.spot i).Marks s.bin.deck.host L.u L.seam i)
  link {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    Bin.Link s.c s.bin L.seam i (L.spot i).x (s.bin.M⁻¹ • (L.spot i).ξ)
  near {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    K.Bd (-0.06*δ) ((L.spot i).x - (s.bin.spot s.bin.rep).x)
  trans {i : ℋ R.Tile} : Ev (i ∈ L.tiles) → s.c.D.g.Dom (L.spot i).ξ s.bin.M
  nearτ {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    K.Bd (s.m - 0.06*δ) ((L.spot i).τ + s.bin.M)

/-- Within a packet width (subpower factors allowed). -/
def Near (L : ℋ (Leg R)) (i : ℋ R.Tile) (y : ℋ (X 3)) : Prop :=
  K.Bd (-R.mesh) (y - X.tail (L.spot i).x)

/-- Coarse position condition used during window passage. -/
def Pos (L : ℋ (Leg R)) (i : ℋ R.Tile) (y : ℋ (X 3)) : Prop :=
  ∃ n : ℋ (Torus.Z 3), K.Bd (-0.35*δ) (y - X.tail (L.spot i).x - Torus.step n)

end Leg

/-- Both directions subpower. -/
def Balanced (w : ℋ (ColorMap k)) : Prop :=
  ∀ b : k.Pair, K.Bd 0 (w b).toContinuousLinearMap ∧
    K.Bd 0 (w b).symm.toContinuousLinearMap

namespace Port

/-- Lit port. Lamp norms subpower; sharp bound with growth `rate` forward,
so for traces running backward this is sharp on lamp *inverses*.
Columns ready as input to through-window analysis; frequency and position
localization tied to their marker; demodulated symbol control near marker
and principal approximation in frozen colors, with power gain. -/
structure Lit (s : Stage R k) (w : ℋ (ColorMap k)) (L : ℋ (Leg R)) (p : ℋ (Port R k)) :
    Prop where
  bound {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    ∀ b : k.Pair, K.Bd 0 (p.lamp i b).toContinuousLinearMap
  forward {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    ∀ b : k.Pair, Ev (L.seam ≤ L.center s.bin i 0 →
      ‖(p.lamp i b).toContinuousLinearMap‖ ≤
      Real.exp (k.rate R * (L.center s.bin i 0 - L.seam)) + K.val ^ (-blur/2))
  backward {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    ∀ b : k.Pair, Ev (L.center s.bin i 0 ≤ L.seam →
      ‖(p.lamp i b).symm.toContinuousLinearMap‖ ≤
      Real.exp (k.rate R * (L.seam - L.center s.bin i 0)) + K.val ^ (-blur/2))

  ready {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    ∀ f : Fiber k, s.scene.Ready (p.data i f)
  mic {i : ℋ R.Tile} : Ev (i ∈ L.tiles) →
    ∀ (f : Fiber k) (b : k.Pair) (j : Slot k b),
      s.scene.Mic (s.scene.Near (L.spot i).ξ) (p.data i f b j)
  loc {i : ℋ R.Tile} {y : ℋ (X 3)} : Ev (i ∈ L.tiles) → Ev (y ∈ Torus.cube 3) →
    ∀ (f : Fiber k) (b : k.Pair) (j : Slot k b), ¬ K.Negl (p.data i f b j y) → Leg.Near L i y
  sym : ∃ a : ℝ, ∀ (i : ℋ R.Tile) (y : ℋ (X 3)), Ev (i ∈ L.tiles) → Leg.Near L i y →
    ∀ (f : Fiber k) (b : k.Pair) (j : Slot k b),
      K.g.Sym ⊤ (fun z => conj (L.carr s.bin i f z) * p.data i f b j z)
        y (fun _ => K.val ^ R.mesh) (K.val ^ a)
  /-- After √mass, frozen colors and removing the output charge,
  principal part = carrier × transported bump × lamp acting on unit.
  Thus only error for off-diagonal blocks or start fibers. -/
  error {i : ℋ R.Tile} {y : ℋ (X 3)} : Ev (i ∈ L.tiles) → Leg.Near L i y →
    ∀ (f : Fiber k) (b : k.Pair), K.Bd (-δ/2000)
      (√(Seam.mass R.geo L.seam (L.atom i f).z.2 (L.event s.bin y)) •
        w b ((charge s.x b)⁻¹ • (fun j => p.data i f b j y)) -
       L.carr s.bin i f y •
        R.grid.bump i.1 (Seam.foot R.geo L.seam (L.event s.bin y, (L.atom i f).z.2)) •
        p.lamp i b (unit f b))

end Port

namespace Stage

variable (s : Stage R k)

def entry [Cur] : Leg R := ⟨s.bin.s, s.bin.entry, s.bin.tiles, s.bin.spot⟩

def Sends [Cur] (j : R.Tile) (q : Spot) : Prop :=
  ∃ i ∈ s.bin.tiles, ∃ spill, s.bin.Exit s.c.S spill i j q

def outs [Cur] : Set R.Tile := {j | ∃ q, s.Sends j q}

open Classical in
/-- All tiles admitting some exit marker (finiteness shown eventually). -/
def exit [Cur] : Leg R where
  seam := s.bin.t
  u := s.bin.exit
  tiles := if h : s.outs.Finite then h.toFinset else ∅
  spot j := if h : ∃ q, s.Sends j q then h.choose else default

/-- Matrix data in the transfer: two matrices (ordinary, spill) by columns. -/
abbrev Cols [Cur] (R : Region) (k : Shape) := Bool → R.Tile → Fiber k → Line R k

def transfer [Cur] (cols : Cols R k) (body : R.Tile → Fiber k → k.Field) : Transfer R k :=
  ⟨s.exit.tiles, cols, body⟩

/-- Recomposed exit traces. -/
def recompose [Cur] (q : Port R k) (cols : Cols R k) (i : R.Tile) (f : Fiber k) :
    Window.Data k :=
  ∑ spill, ∑ j ∈ s.exit.tiles, ∑ g, (cols spill i f j g) • q.data j g

/-- Criteria for matrices linking the two ports across the window:
coefficient bounds, exit rules, L² bound on transmitted fields,
and trace matching: exit trace of full transmission from any entry column
agrees, modulo negligible, with synthesis by the exit port with coefficients
from the two matrices added. -/
structure Bridge (p q : ℋ (Port R k)) (cols : ℋ (Cols R k)) : Prop where
  bound : Ev ((s.transfer cols 0).Bound s.c.d s.bin.s s.bin.t s.bin.tiles)
  exits : Ev (∀ i ∈ s.bin.tiles, ∀ f spill j, cols spill i f j ≠ 0 →
    ∃ z, s.bin.Exit s.c.S spill i j z)
  low {i : ℋ R.Tile} : Ev (i ∈ s.bin.tiles) → ∀ (f : Fiber k) (spill : ℋ Bool) (j : ℋ R.Tile),
    K.Bd 0 (cols spill i f j)
  pass {i : ℋ R.Tile} : Ev (i ∈ s.bin.tiles) → ∀ (f : Fiber k) (b : k.Pair) (j : Slot k b),
    K.L2T (10 * surge * (Ep.a + s.x)) (s.win.pass s.C' (p.data i f) b j)
  trace {i : ℋ R.Tile} : Ev (i ∈ s.bin.tiles) → ∀ (f : Fiber k) (b : k.Pair) (j : Slot k b),
    K.VanishT (Torus.atU s.bin.exit (s.win.pass s.C' (p.data i f) b j) -
      s.recompose q cols i f b j)

def Route : Prop :=
  ∀ (w : ℋ (ColorMap k)), Balanced w → ∀ (p q : ℋ (Port R k)),
    Port.Lit s w s.entry p → Port.Lit s w s.exit q → ∃ cols, s.Bridge p q cols

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
