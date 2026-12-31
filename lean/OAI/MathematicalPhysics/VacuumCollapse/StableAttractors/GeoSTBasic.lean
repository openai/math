module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4

/-!
# Spacetime conventions

A spacetime is an `ST` satisfying `Regular k`. We define curvature
and induced data by the familiar local formulas (`Geo.Tensor.Curv`),
taking derivatives of extensions (representatives) at boundaries.
Intended for metric regularity ≥2 for curvature, ≥1 for Hessian
or second fundamental form with C² maps. In this regime the answers
are canonical.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- Spacetime structure for an arbitrary region. Hausdorff is built in
but not connectedness, causality, countability, etc. `τ` selects the future
cone but need not itself be continuous. -/
structure ST extends Atlas 4 where
  g : Pt → Mat 4
  τ : Pt → X 4

instance : CoeSort ST Type where coe S := S.Pt

namespace ST

variable (S T : ST)

/-- Coordinate spacetime. -/
abbrev coord (s : Set (X 4)) (G : X 4 → Mat 4) (τ : X 4 → X 4 := fun _ => dtCov) : ST :=
  ⟨Atlas.euclid s, G, τ⟩

abbrev sub (s : Set S) : ST :=
  ⟨S.toAtlas.sub s, S.g, S.τ⟩

/-- Reverse time orientation. -/
abbrev rev : ST := ⟨S.toAtlas, S.g, -S.τ⟩

abbrev scale (c : ℝ) : ST := ⟨S.toAtlas, fun p => c^2 • S.g p, S.τ⟩

/-- Closed future cone (including zero). -/
abbrev Future (p : S) : X 4 → Prop := StableAttractors.Future (S.g p) (S.τ p)

/-- Future timelike. -/
abbrev Timelike (p : S) : X 4 → Prop := StableAttractors.Timelike (S.g p) (S.τ p)

/-- Future null (excluding zero). -/
abbrev Lightlike (p : S) : X 4 → Prop := StableAttractors.Lightlike (S.g p) (S.τ p)

/-- Temporal covector. -/
abbrev IsTime (p : S) : X 4 → Prop := StableAttractors.IsTime (S.g p) (S.τ p)

/-- Time-oriented spacetime. Atlas order `k+1`, metric order `k`;
`orient` requires a consistent time orientation via a local future timelike field. -/
structure Regular (k : ℕ∞) : Prop where
  good : S.Good (k + 1)
  oriented : ∀ p ∈ S.pts, Oriented (S.g p) (S.τ p)
  metric : S.Metric k S.g
  orient : ∀ c ∈ S.charts, ∀ x ∈ c.box, ∃ v : X 4,
    ∀ᶠ y in 𝓝[c.box] x, StableAttractors.Timelike (c.metric S.g y) (c.cov S.τ y) v

def PreservesMetric (f : S → T) : Prop := EqOn (S.pull T.toAtlas f T.g) S.g S.pts

def PreservesFuture (f : S → T) : Prop :=
  ∀ p ∈ S.pts, ∀ v, S.Future p v → T.Future (f p) ((S.diff T.toAtlas f p).mv v)

/-- Time-orientation-preserving metric isometry (doesn't require an embedding or
even local surjectivity near the boundary). -/
structure Iso (f : S → T) : Prop where
  map : S.Map T.toAtlas 2 f
  metric : S.PreservesMetric T f
  future : S.PreservesFuture T f

/-- Time-orientation-preserving isometric embedding (not necessarily surjective). -/
structure IsoEmb (f : S → T) : Prop where
  emb : S.Embedding T.toAtlas 2 f
  metric : S.PreservesMetric T f
  future : S.PreservesFuture T f

structure Homothety (c : ℝ) (f : S → T) : Prop where
  pos : 0 < c
  emb : (S.scale c).IsoEmb T f
  onto : SurjOn f S.pts T.pts

end ST

variable {d e : ℕ} {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Choice of `RepMetric` metric representative. -/
def Chart.repMetric (c : Chart d P) (k : ℕ∞) (g : P → Mat d) : X d → Mat d :=
  Classical.epsilon (c.RepMetric k g)

/-- Choose a local extension agreeing on a relative neighborhood. -/
def localExt (k : ℕ∞) (f : X d → E) (s : Set (X d)) (x : X d) : X d → E :=
  Classical.epsilon fun g => g =ᶠ[𝓝[s] x] f ∧ CAt k g x

namespace Atlas

variable (M : Atlas d) (N : Atlas e)

/-- Riemann curvature, all indices down. -/
def riemann (g : M → Mat d) (p : M) : Arr4 d :=
  let c := M.chart p
  (riem (c.repMetric 2 g) (c.coord p)).pull (c.jac p)

def ricci (g : M → Mat d) (p : M) : Mat d :=
  let c := M.chart p
  (ric (c.repMetric 2 g) (c.coord p)).pull (c.jac p)

def hessian (g : M → Mat d) (f : M → ℝ) (p : M) : Mat d :=
  let c := M.chart p
  let x := c.coord p
  (hess (c.repMetric 1 g) (localExt 2 (f ∘ c.pt) c.box x) x).pull (c.jac p)

/-- Second fundamental form against a normal. Convention: minus the normal
contracted with the covariant derivative of the tangent field. -/
def second (g : N → Mat e) (f : M → N) (p : M) (n : X e) : Mat d :=
  let c := M.chart p
  let b := N.chart (f p)
  let x := c.coord p
  let F := localExt 2 (b.coord ∘ f ∘ c.pt) c.box x
  (StableAttractors.second F (b.repMetric 1 g) x ((b.jac (f p)).mv n)).pull (c.jac p)

def pullData (A B : Atlas 3) (f : A → B) (v : CData B) : CData A :=
  (A.pull B f v.1, A.pull B f v.2)

end Atlas

namespace ST
variable (S : ST)

def riem (p : S) : Arr4 4 := S.riemann S.g p

def ric (p : S) : Mat 4 := S.ricci S.g p

/-- Kretschmann scalar. -/
def kretsch (p : S) : ℝ := (S.g p).pair4 (S.riem p) (S.riem p)

def hess (f : S → ℝ) (p : S) : Mat 4 := S.hessian S.g f p

/-- Wave operator on scalars. -/
def box (f : S → ℝ) (p : S) : ℝ := (S.g p).trace (S.hess f p)

/-- Vacuum with cosmological constant `Λ`. -/
def Vacuum (Λ : ℝ) : Prop :=
  ∀ p ∈ S.pts, S.ric p = Λ • S.g p

/-- Pointwise condition; map regularity not included. -/
def Spacelike (M : Atlas d) (f : M → S) : Prop :=
  ∀ p ∈ M.pts, (M.pull S.toAtlas f S.g p).PosDef

variable (M : Atlas 3)

def IsNormal (f : M → S) (p : M) (v : X 4) : Prop :=
  S.Future (f p) v ∧ (S.g (f p)).bil v v = -1 ∧
    ∀ w, (S.g (f p)).bil v ((M.diff S.toAtlas f p).mv w) = 0

/-- Future unit normal (for spacelike slice). -/
def normal (f : M → S) (p : M) : X 4 :=
  Classical.epsilon (S.IsNormal M f p)

/-- Induced data from a spacelike slice. -/
def induced (f : M → S) : CData M :=
  (M.pull S.toAtlas f S.g, fun p => M.second S.toAtlas S.g f p (S.normal M f p))

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
