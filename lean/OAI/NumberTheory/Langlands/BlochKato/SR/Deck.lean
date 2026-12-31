module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Render
public import OAI.NumberTheory.Langlands.BlochKato.SR.Grove.Orient

/-!
# Edits: degrees

`Venue.axis`: mean axis J. Always horizontal axis of oriented engine.
`Screen.relative`: relative J summed using one of the two degree weights.
On an arena take centered limits of these quantities. We specify the
edited objectives using these limits, and require good evaluation, reserve
in cases without private meters, and loading for HS assays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands Probability.Langlands

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K}
    {T : Screen B S} {a : T.R}

namespace Venue

variable (A : Venue T) (o : Bool) (i : T.I) {Y : Lab finiteKit}

def axis (t : T.Label i → Tone Y) (y : State (T.E i).X Y) : ℝ :=
  (∫ z, ((T.view o i).axis false A.p).J y (t (T.mark i z)) z
    ∂phaseMeasure (T.Gr i) A.p) / A.s.P

end Venue

/-- Degree mass of an age. -/
def bill (b : Bool) (f : Age B.C.base.G) : ℝ := if b then Age.V f else Age.H f

namespace Screen

variable (T : Screen B S) (o : Bool) (i : T.I) {Y : Lab finiteKit}

def relative (b : Bool) (f : Age B.C.base.G) (t : T.Label i → Tone Y)
    (y : State (T.E i).X Y) : ℝ :=
  ∫ z, (if b then Age.u z else 1) *
      (T.view o i).rel.J y (f (T.blur i z) • t (T.record i z)) z ∂TimeGroup.kappa (T.Gr i)

end Screen

def Screen.meter (T : Screen B S) (i : T.I) {a : T.R} (y : T.W i a) (M : Meter T.top) :
    State (T.E i).X (T.plus i a).lab :=
  y ⊗ₑ T.chart i (M.kit n) (Cov.diag (fun _ => M.r))


namespace Arena

variable (A : Arena T)

abbrev G (o : Bool) := A.g.orient o

def Sees (x : A.g.X a) (u : ∀ i, T.W i a) : Prop :=
  Tendsto (fun i => dist (u i) (A.rep i x)) T.U.f (𝓝 0)

def collect (φ : ∀ i, T.W i a → ℝ) (x : A.g.X a) : ℝ :=
  limUnder T.U.f fun i => φ i (A.rep i x) - φ i (A.rep i (A.g.o a))

/-- Convergence of increments. -/
structure Collects (φ : ∀ i, T.W i a → ℝ) (f : A.g.X a → ℝ) (L : ℝ) : Prop where
  center : f (A.g.o a) = 0
  lip (x y) : |f x - f y| ≤ L * dist x y
  tends (x y) {u v} : A.Sees x u → A.Sees y v →
    Tendsto (fun i => φ i (u i) - φ i (v i)) T.U.f (𝓝 (f x - f y))

variable (o : Bool)

def axis (t : Brush T (T.reg · a)) :=
  A.collect fun i => A.toVenue.axis o i (t i)

def relative (b : Bool) (f : Age B.C.base.G) (t : Brush T (T.reg · a)) :=
  A.collect fun i => T.relative o i b f (t i)


def relativeM (b : Bool) (f : Age B.C.base.G) (t : Brush T (T.plus · a)) (M : Meter T.top)
    : A.g.X a → ℝ :=
  A.collect fun i y => T.relative o i b f (t i) (T.meter i y M)

variable (q : Edit T a)

/-- Centered edits to baseline. -/
def delta (b : Bool) (x : A.g.X a) : ℝ :=
  (if b then 0 else q.fill * A.s.vac * A.s.P * A.axis o q.axis x)
  + A.relative o b q.age q.rel x
  + ∑ j, A.relativeM o b (q.ages j) (q.priv j) (q.meter j) x

def edited : DegreePair (A.g.X a) where
  h := ((A.G o).d a).h.perturb (A.delta o q false)
  v := ((A.G o).d a).v.perturb (A.delta o q true)
  nonempty := ((A.G o).d a).nonempty

theorem edited_dom : (A.edited o q).dom = ((A.G o).d a).dom := rfl

@[simp] theorem edited_h_dom : (A.edited o q).h.dom = ((A.G o).d a).h.dom := rfl

@[simp] theorem edited_v_dom : (A.edited o q).v.dom = ((A.G o).d a).v.dom := rfl


/-- Access to edits in the arena. -/
structure Capital : Prop where
  gates : A.toVenue.Reliable
  horiz {a : T.R} (o) {t : Brush T (T.reg · a)} {σ} : t.Limited σ →
    A.Collects (fun i => A.toVenue.axis o i (t i)) (A.axis o t) σ
  rel {a : T.R} (o b) {f} {t : Brush T (T.reg · a)} {σ} :
    0 ≤ f → Surface.Short f → t.Limited σ →
    A.Collects (fun i => T.relative o i b f (t i)) (A.relative o b f t) (bill b f * σ)
  priv {a : T.R} (o b) {f} {t : Brush T (T.plus · a)} {σ} (M) :
    0 ≤ f → Surface.Short f → t.Limited σ →
    A.Collects (fun i y => T.relative o i b f (t i) (T.meter i y M)) (A.relativeM o b f t M)
      (bill b f * σ)
  cost {a : T.R} (o) {q : Edit T a} : q.Valid → ∀ b x,
    side (A.edited o q) b x = side ((A.G o).d a) b x + A.delta o q b x
  reserve {a : T.R} (o) {q : Edit T a} [IsEmpty q.Id] {χ} : q.Valid →
    A.Guarantees o q χ → (A.edited o q).HasReserve χ
  loaded {a : T.R} (o) {q : Edit T a} : q.Valid → ∀ {α β x s},
    0 < α → 0 < β → ((A.edited o q).mix α β).SlopeLe x s →
    ∀ N extra,
      let r := A.render o q N extra
      let rate := Real.sqrt (s^2 + 2 * r.tax α β) / β
      ∃ u, A.Sees x u ∧
        Assay.Loaded T.U r.E r.plan (fun i => r.map i (u i)) (α/β) rate

end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
