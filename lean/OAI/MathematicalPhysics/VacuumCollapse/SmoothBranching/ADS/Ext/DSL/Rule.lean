module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KEdge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs

/-!
# Effective operations on warped rulings

For motion in the exterior WKB effective grammars we use integrated
moves with elementary signature-gap kernels (cf. ADS bchirp).
Here is the vocabulary.

* `Palette`: the geometry for such moves of a given **color**,
  in particular the chart with warp. This geometry doesn't depend on
  the clock shifts.
* `Move`: the instruction for a move. `Move.op` specifies the operation
  on a scalar field on spacetime. `Palette.edges` gives the resulting
  set of edge operations for use in grammars.
* `Ground`, `GroundTheory`: when specifying a terminal grammar, we can
  leave out all the clocks.
* `Installed`: some basic membership requirements on geometry coefficients.
* `Ret`: retarded coefficients for the chirp pairing calculation.
  These use a cylinder in slope coordinates, with an extra offset
  variable, rather than spacetime.

The orientation convention is for example:

* The edge runs from output ("root") to input ("child").
* If it goes to higher slope, use a kernel of side `.plus` and a
  `plus` guard marker at the child.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc ChirpPair

variable [Zoom]
variable {α β ρ σ : Type} {ι : α → Type}

/-- Local ruling geometry (for a single spacetime). -/
structure Ruling where
  chart : Chart K
  warp : Warp K

/-- Ruling geometry and bandwidth for a color. -/
structure Palette (β ρ : Type) where
  band : ℝ
  rule : β → (ρ → K) → Ruling

/-- A movement instruction. -/
structure Move where
  side : Side
  scale : K
  kernel : K × K → KC
  /-- Marker level at root. -/
  root : ℕ
  /-- Marker level at child. -/
  child : ℕ
  /-- Guard marker level at child. -/
  guard : ℕ

/-- Legal moves at bandwidth `H`. -/
structure Move.Legal (H : ℝ) (m : Move) : Prop where
  scale : 0 < m.scale
  kernel : Ann H m.side m.kernel

theorem Move.Legal.disk {H : ℝ} {m : Move} (h : m.Legal H) :
    Disk H m.kernel := h.kernel.toDisk

def Warp.limit (w : Warp K) (side : Side) : Coord K → K :=
  match side with
  | .plus => w.plus
  | .minus => w.minus

/-- Weight on the child (slope coordinates). -/
def Ruling.weight (r : Ruling) (side : Side) (child guard : ℕ)
    (a : Coord K) : KC :=
  flare child (r.chart.light (r.warp.unbend a)) * flare guard (r.warp.limit side a)

/-- Bare edge integral acting on a profile in slope coordinates.
Includes the child weight but **no** cutoff at the root. -/
def Move.slope (m : Move) (r : Ruling) (f : Coord K → KC) (a : Coord K) : KC :=
  edge (fun y => r.warp.g (a.1, y)) m.kernel m.scale a.2
    (fun y => r.weight m.side m.child m.guard (a.1, y) * f (a.1, y))

/-- Pull a profile onto a ruling and apply the bare edge integral.
Output in affine coordinates. -/
def Move.onChart (m : Move) (r : Ruling) (f : K4 → KC) (a : Coord K) : KC :=
  m.slope r (fun u => f (r.chart.pos (r.warp.unbend u))) (r.warp.bend a)

/-- Move, acting on a spacetime profile. -/
def Move.op (m : Move) (r : Ruling) (f : K4 → KC) : K4 → KC :=
  r.chart.push m.root (m.onChart r f)

namespace Palette

/-- Apply a move to a sheet. -/
def apply (p : Palette β ρ) (m : Move) (f : Sheet β ι ρ) : Sheet β ι ρ :=
  fun b z => m.op (p.rule b z.2.1) (fun x => f b (z.1, z.2.1, x)) z.2.2

/-- Edges provided by this palette. -/
def edges (p : Palette β ρ) : Set (Sheet β ι ρ → Sheet β ι ρ) :=
  {e | ∃ m : Move, m.Legal p.band ∧ p.apply m = e}

def chart (p : Palette β ρ) (b : β) (v : ρ → K) : Chart K := (p.rule b v).chart
def warp (p : Palette β ρ) (b : β) (v : ρ → K) : Warp K := (p.rule b v).warp

/-- Basic quality. -/
structure Quality (w η cost : ℝ) (p : Palette β ρ) : Prop where
  band : 0 ≤ p.band
  nonneg : 0 ≤ w
  fee : 0 ≤ η
  cost_nonneg : 0 ≤ cost
  chart (b) : Chart.Quality w η (p.chart b)
  warp (b) : Warp.Quality w cost (p.chart b) (p.warp b)

end Palette

theorem Move.Legal.mem_edges {p : Palette β ρ} {m : Move} (h : m.Legal p.band) :
    p.apply (ι := ι) m ∈ p.edges := ⟨_, h, rfl⟩

/-! ## Ground (clock-free) grammars -/

abbrev Ground (β ρ : Type) := β → (ρ → K) × K4 → KC

def Ground.inert (f : Ground β ρ) : Sheet β ι ρ := fun b z => f b z.2

def Sheet.rest (f : Sheet β ι ρ) : Ground β ρ := fun b z => f b (0, z)

def Ground.dx (i : Fin 4) (f : Ground β ρ) : Ground β ρ :=
  fun b z => difZ (fun x => f b (z.1, x)) z.2 (Pi.single i 1)

def Palette.act (p : Palette β ρ) (m : Move) (f : Ground β ρ) : Ground β ρ :=
  fun b z => m.op (p.rule b z.1) (fun x => f b (z.1, x)) z.2

theorem Sheet.rest_inert (f : Ground β ρ) : (f.inert (ι := ι)).rest = f := rfl

theorem Sheet.dx_inert (f : Ground β ρ) (i : Fin 4) :
    Sheet.dx i (f.inert (ι := ι)) = (Ground.dx i f).inert := rfl

theorem Palette.apply_inert (p : Palette β ρ) (m : Move) (f : Ground β ρ) :
    p.apply m (f.inert (ι := ι)) = (p.act m f).inert := rfl

abbrev GroundGrammar (σ β ρ : Type) := MI σ → Ground β ρ → Prop

/-- Add inert clock variables. -/
def GroundGrammar.raise (G : GroundGrammar σ β ρ) : Grammar σ β ι ρ :=
  fun d f => ∃ y, G d y ∧ y.inert = f

theorem GroundGrammar.raise_inert {G : GroundGrammar σ β ρ} {d f} :
    G.raise d (Ground.inert (ι := ι) f) ↔ G d f := by
  constructor
  · rintro ⟨y, hy, e⟩
    have : y = f := congrArg Sheet.rest e
    exact this ▸ hy
  · intro h; exact ⟨_, h, rfl⟩

section

variable {C : Type} [LinearOrder C] {N : ℕ}

/-- Ticket theory without clocks. -/
structure GroundTheory (D : Set (MI σ)) (p : C → Palette β ρ)
    (G : Ticket C N → GroundGrammar σ β ρ) : Prop where
  alg (t) : Alg D (G t)
  dx {t d f} : d ∈ D → G t d f → ∀ i, G t d (Ground.dx i f)
  mono {t u d f} : t ≤ u → d ∈ D → G t d f → G u d f
  edge {t i m d f} : Ticket.Enabled t i → Move.Legal (p i).band m →
    d ∈ D → G (Ticket.step t i) d f → G t d ((p i).act m f)

variable {D : Set (MI σ)} {p : C → Palette β ρ} {G H : Ticket C N → GroundGrammar σ β ρ}

theorem GroundTheory.inter (a : GroundTheory D p G) (b : GroundTheory D p H) :
    GroundTheory D p (fun t d f => G t d f ∧ H t d f) where
  alg t := {
    down := (a.alg t).down
    stable hd := ((a.alg t).stable hd).and ((b.alg t).stable hd)
    one := ⟨(a.alg t).one, (b.alg t).one⟩
    mul hd hf hg := ⟨(a.alg t).mul hd hf.1 hg.1, (b.alg t).mul hd hf.2 hg.2⟩ }
  dx hd hf i := ⟨a.dx hd hf.1 i, b.dx hd hf.2 i⟩
  mono le hd hf := ⟨a.mono le hd hf.1, b.mono le hd hf.2⟩
  edge e l hd hf := ⟨a.edge e l hd hf.1, b.edge e l hd hf.2⟩

end

/-! ## Geometry coefficients -/

def Warp.stretch (w : Warp K) (a : Coord K) : K :=
  difZ w.aff a (0, 1)

/-- Slope velocity at a valid chart point (argument in affine coordinates). -/
def Ruling.speed (r : Ruling) (a : Coord K) : K4 :=
  r.warp.stretch (r.warp.bend a) • difZ r.chart.pos a (0, 1)

/-- Slope velocity, as a spacetime field. -/
def Ruling.velocity (r : Ruling) (x : K4) : K4 :=
  ∑ j, r.chart.share j x • r.speed (r.chart.back j x)

def Palette.velocity (p : Palette β ρ) (b : β) (v : ρ → K) (x : K4) : K4 :=
  (p.rule b v).velocity x

def Warp.gSlope (w : Warp K) (a : Coord K) : K :=
  difZ w.g a (0, 1)

namespace Palette

abbrev Allows (p : Palette β ρ) (P : Ground β ρ → Prop) :=
  Chart.Admits p.chart P

/-- Installation of basic geometry coefficients. All admission
on the chart uses affine coordinates. `W` is a probe bandwidth;
it needn't be the edge bandwidth. -/
structure Installed (W : ℝ) (p : Palette β ρ) (P : Ground β ρ → Prop) : Prop where
  pad (n) : P (fun b z => flare n ((p.chart b z.1).pad z.2))
  jac (h i) : p.Allows P
    (fun b z => (difZ (p.chart b z.1).pos z.2 h i : KC))
  inv_fst (h i) : p.Allows P (fun b z =>
    (((p.chart b z.1).inverse ((p.chart b z.1).pos z.2) h).1 i : KC))
  inv_snd (h) : p.Allows P (fun b z =>
    (((p.chart b z.1).inverse ((p.chart b z.1).pos z.2) h).2 : KC))
  stretch : p.Allows P (fun b z =>
    ((p.warp b z.1).stretch ((p.warp b z.1).bend z.2) : KC))
  limit (side n) : p.Allows P (fun b z =>
    flare n ((p.warp b z.1).limit side ((p.warp b z.1).bend z.2)))
  slope : Band W (p.Allows P) (fun b z => (p.warp b z.1).slope z.2)
  g : p.Allows P (fun b z => ((p.warp b z.1).g ((p.warp b z.1).bend z.2) : KC))
  gSlope : Band W (p.Allows P)
    (fun b z => (p.warp b z.1).gSlope ((p.warp b z.1).bend z.2))

end Palette

section

variable {V : Type}

theorem Chart.Admits.mono {c : β → V → Chart K} {P Q : (β → V × K4 → KC) → Prop}
    {Y} (a : Chart.Admits c P Y) (h : ∀ f, P f → Q f) : Chart.Admits c Q Y := by
  intro n
  obtain ⟨f, hf, he⟩ := a n
  exact ⟨f, h f hf, he⟩

theorem Band.mono {X : Type} {P Q : (β → X → KC) → Prop}
    {W : ℝ} {f} (b : Band W P f) (h : ∀ g, P g → Q g) :
    Band W Q f := ⟨h _ b.val, fun hξ => h _ (b.phase hξ)⟩

theorem Palette.Installed.mono {p : Palette β ρ} {P Q : Ground β ρ → Prop}
    {W} (g : p.Installed W P) (h : ∀ f, P f → Q f) :
    p.Installed W Q where
  pad n := h _ (g.pad n)
  jac v i := (g.jac v i).mono h
  inv_fst v i := (g.inv_fst v i).mono h
  inv_snd v := (g.inv_snd v).mono h
  stretch := g.stretch.mono h
  limit s n := (g.limit s n).mono h
  slope := g.slope.mono (fun _ a => a.mono h)
  g := g.g.mono h
  gSlope := g.gSlope.mono (fun _ a => a.mono h)

end

/-! ## Admission with clocks -/

namespace Palette

/-- Same test as `Chart.Admits`, with clocks. -/
def Admits (p : Palette β ρ) (G : Sheet β ι ρ → Prop)
    (Y : β → Clocks ι × (ρ → K) × Coord K → KC) : Prop :=
  ∀ n, ∃ f, G f ∧ ∀ b θ v a, flare n ((p.chart b v).light a) ≠ 0 →
    Y b (θ, v, a) = f b (θ, v, (p.chart b v).pos a)

variable {p : Palette β ρ} {G H : Sheet β ι ρ → Prop}

theorem Admits.mono {Y} (a : p.Admits G Y) (h : ∀ f, G f → H f) :
    p.Admits H Y := by
  intro n
  obtain ⟨f, hf, he⟩ := a n
  exact ⟨f, h f hf, he⟩

theorem Admits.inert {P Y} (a : p.Allows P Y)
    (h : ∀ f, P f → G (Ground.inert f)) :
    p.Admits G (fun b z => Y b z.2) := by
  intro n
  obtain ⟨f, hf, he⟩ := a n
  exact ⟨_, h f hf, fun b _ => he b⟩

end Palette

/-! ## Retarded coefficients -/

/-- Clocks, spectators, offset variable, launch variables.
The slope variable will be paired with this. -/
abbrev Tent (ι : α → Type) (ρ : Type) :=
  Clocks ι × (ρ → K) × K × Launch K

def Tent.noOffset (z : Tent ι ρ × K) : Clocks ι × (ρ → K) × Coord K :=
  (z.1.1, z.1.2.1, z.1.2.2.2, z.2)

/-- Widths `r` in all but offset, `u` in offset. -/
def Tent.box (r u : ℝ) (z : Tent ι ρ × K) : Set (Tent ι ρ × K) :=
  {z' | noOffset z' ∈ disc r (noOffset z) ∧ z'.1.2.2.1 ∈ disc u z.1.2.2.1}

namespace Palette

/-- Fix the offset and pass to affine coordinates. -/
def sectionAt (p : Palette β ρ) (t : K) (Y : β → Tent ι ρ × K → KC) :
    β → Clocks ι × (ρ → K) × Coord K → KC :=
  fun b z => Y b ((z.1, z.2.1, t, z.2.2.1), (p.warp b z.2.1).slope z.2.2)

/-- Retarded coefficients.

These will support operations (moves with guards, derivatives, etc.)
in the chirp pairing. They need to give good fields in the grammar
when viewed in the chart, but may be arbitrary beyond it up to
regularity. We include an offset variable passively, with its own
width (this is useful for tiled waves). -/
structure Ret (p : Palette β ρ) (r u : ℝ) (G : Sheet β ι ρ → Prop)
    (Y : β → Tent ι ρ × K → KC) : Prop where
  good : Hull.Good Y
  hol (b z) : Hol (Y b) (Tent.box r u z)
  admits (t) : p.Admits G (p.sectionAt t Y)

end Palette

/-! ## Width test for a terminal grammar

One especially useful test for a terminal (ground) theory is uniform
analyticity on discs. Since consecutive motions in the same ruling
coordinates are allowed with no charge, we test not just in physical
coordinates but in the **active** chart, using its affine frame.
When moving in another chart we can pay a switching fee.
-/

def Palette.pull (p : Palette β ρ) (n : ℕ) (f : Ground β ρ) :
    β → (ρ → K) × Coord K → KC :=
  fun b z => (p.chart b z.1).pull n (fun x => f b (z.1, x)) z.2

variable {C : Type} [Finite C] {N : ℕ}

def Ticket.rate (t : Ticket C N) (R η : ℝ) : ℝ :=
  R + 2 * η * t.mass

/-- Width test for ticket `t`. -/
structure Broad [LinearOrder C] (R η : ℝ) (p : C → Palette β ρ) (t : Ticket C N)
    (f : Ground β ρ) : Prop where
  space (b) : UniformZ (t.rate R η + η) (f b)
  active {i} : t.Active i → ∀ n b, UniformZ (t.rate R η) ((p i).pull n f b)

/-! ## Agreement -/

/-- Fields agree at a position. The scenarios and spectator values may differ. -/
def Agree (P : Sheet β ι ρ → Prop) (a b : β × (ρ → K)) (x : K4) : Prop :=
  ∀ ⦃f⦄, P f → ∀ θ, f a.1 (θ, a.2, x) = f b.1 (θ, b.2, x)

theorem Agree.mono {P Q : Sheet β ι ρ → Prop} {a b x}
    (h : Agree P a b x) (s : ∀ f, Q f → P f) : Agree Q a b x :=
  fun _ hf => h (s _ hf)

/-! ## Modules

For some arguments (e.g., transmission and Taylor theorems)
it's useful to single out a ring of ground fields `P` (where
certain geometry coefficients will be available) and module of
sheets over it (like a fixed grade). -/

structure BasisSet (P : Ground β ρ → Prop) : Prop extends Coeffs P where
  dx {f} : P f → ∀ i, P (Ground.dx i f)
  hol {f} : P f → ∀ b z, HolAt (f b) z

structure Crew (P : Ground β ρ → Prop) (V : Sheet β ι ρ → Prop) : Prop
    extends Hull.Stable V where
  mul {c f} : P c → V f → V (Ground.inert c * f)
  dx {f} : V f → ∀ i, V (Sheet.dx i f)
  hol {f} : V f → ∀ b z, HolAt (f b) z

/-- The inert part of the grade-zero ring. -/
def Grammar.base (G : Grammar σ β ι ρ) (c : Ground β ρ) : Prop :=
  G 0 (Ground.inert c)

/-! ## Replacement

For terminal width arguments we may want to use a different chart
(e.g. different ruling parametrization), giving the same moves.
Here is a simple criterion.
-/

structure Ruling.Replace (r r' : Ruling) : Prop where
  pad : r.chart.pad = r'.chart.pad
  share : r.chart.share = r'.chart.share
  back (j x) : r.warp.bend (r.chart.back j x) = r'.warp.bend (r'.chart.back j x)
  pos (a) : r.chart.pos (r.warp.unbend a) = r'.chart.pos (r'.warp.unbend a)
  light (a) : r.chart.light (r.warp.unbend a) = r'.chart.light (r'.warp.unbend a)
  g : r.warp.g = r'.warp.g
  plus : r.warp.plus = r'.warp.plus
  minus : r.warp.minus = r'.warp.minus

structure Palette.Replace (p p' : Palette β ρ) : Prop where
  band : p.band = p'.band
  rule (b v) : (p.rule b v).Replace (p'.rule b v)

theorem Palette.Replace.refl (p : Palette β ρ) : p.Replace p :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩⟩

namespace Ruling.Replace
variable {r r' : Ruling}

theorem limit (h : r.Replace r') (side) :
    r.warp.limit side = r'.warp.limit side := by
  cases side
  · exact h.plus
  · exact h.minus

theorem op_eq (h : r.Replace r') (m : Move) : m.op r = m.op r' := by
  funext f x
  simp only [Move.op, Chart.push, Move.onChart, Move.slope, Ruling.weight,
    h.pad, h.share, h.back, h.pos, h.light, h.limit, h.g]

end Ruling.Replace

namespace Palette.Replace
variable {p p' : Palette β ρ}

theorem act_eq (h : p.Replace p') (m) : p.act m = p'.act m := by
  funext f b z
  rw [act, act, (h.rule ..).op_eq]

theorem apply_eq (h : p.Replace p') (m) : p.apply (ι := ι) m = p'.apply m := by
  funext f b z
  rw [apply, apply, (h.rule ..).op_eq]

theorem edges_eq (h : p.Replace p') : p.edges (ι := ι) = p'.edges := by
  simp only [edges, h.band, h.apply_eq]

end Palette.Replace

omit [Finite C] in
theorem GroundTheory.of_replace [LinearOrder C] {p p' : C → Palette β ρ}
    {G : Ticket C N → GroundGrammar σ β ρ} {D}
    (t : GroundTheory D p' G) (h : ∀ i, (p i).Replace (p' i)) :
    GroundTheory D p G where
  alg := t.alg
  dx := t.dx
  mono := t.mono
  edge {q i m d f} en l hd hf := by
    rw [(h i).act_eq]
    rw [(h i).band] at l
    exact t.edge en l hd hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL
