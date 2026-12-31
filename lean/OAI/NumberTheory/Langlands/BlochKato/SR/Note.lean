module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Deck
public import OAI.NumberTheory.Langlands.BlochKato.SR.Echo

/-!
# Arena gap assay (single note)

The pricing proof will use energy at *vacant* outcomes. There the discrepancy is
known exactly and pointwise. No need for the axis-integrated versions of A.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R}

inductive Note (T : Screen B S) (a : T.R)
| axis (t : Brush T (T.reg · a))
| rel (f : Age B.C.base.G) (t : Brush T (T.reg · a))

/-- Event of fixed positive mass and choice of leg (latter for relative note). -/
structure Window (A : Venue T) where
  event (i : T.I) : Set (PhasePair (T.Gr i) A.p)
  idx (i : T.I) : PhasePair (T.Gr i) A.p → ℤ
  mass : ℝ

namespace Note

def Limited : Note T a → ℝ → Prop
| axis t, L => t.Limited L
| rel f t, L =>
    0 ≤ f ∧ Surface.Short f ∧
    ∃ σ, t.Limited σ ∧ ∀ z, f z * σ ≤ L

def edit : Note T a → Edit T a
| axis t => Edit.single 1 t 0 0
| rel f t => Edit.single 0 0 f t

end Note

namespace Window

variable {A : Venue T} (W : Window A)

abbrev leg (i : T.I) (z : PhasePair (T.Gr i) A.p) := T.leg i (W.idx i z) z

structure Valid : Prop where
  event i : MeasurableSet (W.event i)
  idx i : Measurable (W.idx i)
  pos : 0 < W.mass
  mass i : (legMeasure (T.Gr i) A.p).real (W.event i) = W.mass

/-- No other leg active. -/
def Opens : Note T a → Prop
| .axis _ => True
| .rel f _ =>
    ∀ i, ∀ z ∈ W.event i, ∀ l ≠ W.idx i z, f (T.blur i (T.leg i l z)) = 0

variable (o : Bool) (r : ℝ)

def obs (N : Note T a) (i : T.I) (y : T.W i a) (z : PhasePair (T.Gr i) A.p) : ℝ :=
  match N with
  | .axis t =>
    let d := t i (T.mark i z.1)
    ((T.view o i).ray A.p r).J y d z -
      ((T.view o i).axis false A.p).J y d z.1
  | .rel f t =>
    let u := W.leg i z
    let c := min 1 (r * Age.u u)
    let d := f (T.blur i u) • t i (T.record i u)
    ((T.view o i).ray A.p r).J y (c • d) z -
      c * (T.view o i).rel.J y d u

def echo (N : Note T a) (i : T.I) (y x : T.W i a) : ℝ :=
  (∫ z in W.event i, |W.obs o r N i y z - W.obs o r N i x z| ∂legMeasure (T.Gr i) A.p) / W.mass

end Window


namespace Arena

variable (A : Arena T) (o : Bool)

def hears (r : ℝ) (W : Window A.toVenue) (N : Note T a) (y x : A.g.X a) :=
  limUnder T.U.f fun i => W.echo o r N i (A.rep i y) (A.rep i x)


/-- Output for a single gap experiment. -/
structure Effort (r : ℝ) (W : Window A.toVenue) (N : Note T a) (L : ℝ) : Prop where
  int (i y x) :
    Integrable (fun z => W.obs o r N i y z - W.obs o r N i x z)
      ((legMeasure (T.Gr i) A.p).restrict (W.event i))
  tends (y x) {u v} : A.Sees y u → A.Sees x v →
    Tendsto (fun i => W.echo o r N i (u i) (v i)) T.U.f (𝓝 (A.hears o r W N y x))
  quiet : Whispers (A.hears o r W N) (2*L)
  listens {χ α β} : A.Guarantees o N.edit χ → 0 < α → 0 < β →
    Listens (A.hears o r W N) ((A.G o).d a) (A.edited o N.edit) χ α β
      (4 * Real.sqrt (r / (W.mass * α * β)))

/-- Gap service of an arena. -/
def Listens : Prop :=
  ∀ {a : T.R} (o : Bool) {N : Note T a} {L r : ℝ} {W : Window A.toVenue},
    N.Limited L → 0 < r → W.Valid → W.Opens N →
    A.Effort o r W N L

end Arena

end OAI.NumberTheory.Langlands.BlochKato.SR
