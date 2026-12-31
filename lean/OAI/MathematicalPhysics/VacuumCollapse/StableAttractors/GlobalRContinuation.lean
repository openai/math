module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoLocalLevel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRLaunch

/-!
# Continuations and crossing observers

"Tidal matrix" in an orthonormal frame with time axis 0 means the components
`R₀ᵢ₀ⱼ`. We keep the full 4×4 matrix (including the identically zero row and
column). Revised for Paper V: the family now satisfies an early
single-reading distinction, as well as the multi-time tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set Topology

namespace ST

variable (S : ST)

/-- Forward endpoint of the parameter range, not included. -/
def Halt (u : S.TanPt) (b : ℝ) : Prop :=
  0 < b ∧ Ico 0 b ⊆ S.times u.base u.vec ∧ b ∉ S.times u.base u.vec

/-- Tidal reading after proper time `t` from `p` in frame `F` parallel transported
from `p`; column 0 specifies the initial velocity. Only used on the geodesic's
domain. -/
def tide (p : S) (F : Mat 4) (t : ℝ) : Mat 4 :=
  let v := F.col 0
  let A := (S.transport p v t).mm F
  fun i j => ((S.riem (S.shoot p v t)).pull A) 0 i 0 j

end ST

structure Continuation (S : ST) where
  T : ST
  incl : S → T

namespace Continuation

variable {S : ST} (e : Continuation S)

def old : Set e.T := e.incl '' S.pts

def horizon (base : Set S) : Set e.T :=
  e.T.HorizonPlus (e.incl '' base)

/-- A strongly causal future extension with regular null Cauchy horizon.
Here the horizon is the entire frontier of the old spacetime. -/
structure Good (base : Set S) (Λ : ℝ) (J : ℕ) : Prop where
  regular : e.T.Regular 40
  open_manifold : e.T.Open
  sc : SecondCountableTopology e.T.pts
  connected : IsConnected e.T.pts
  level : e.T.Level J
  strong : e.T.Strong
  vac : e.T.Vacuum Λ
  iso : S.IsoEmb e.T e.incl
  open_image : RelOpen e.T.pts e.old
  future : ∃ p ∈ e.old, ∃ q ∈ e.T.pts \ e.old, e.T.Lt p q
  acausal : e.T.Acausal (e.incl '' base)
  closed : closure (e.incl '' base) ∩ e.T.pts ⊆ e.incl '' base
  horizon_eq : e.horizon base = (e.T.pts ∩ closure e.old) \ e.old
  null : ∀ p ∈ e.horizon base, ∃ d : e.T → ℝ, ∀ᶠ q in 𝓝[e.T.pts] p,
    e.T.FuncAt 2 d q ∧
    (q ∈ e.old ↔ d q < 0) ∧ (q ∈ e.horizon base ↔ d q = 0) ∧
    (d q = 0 → e.T.Lightlike q (-(e.T.g q).inv.mv (e.T.grad d q)))

/-- There is no local isometry (even unoriented) around any horizon point. -/
def Excludes (base : Set S) (V : ST) : Prop :=
  ∀ p ∈ e.horizon base, ∀ U, RelOpen e.T.pts U → p ∈ U →
    ¬ ∃ f : e.T → V, (e.T.sub U).Map V.toAtlas 2 f ∧ (e.T.sub U).PreservesMetric V f

def initial (u : S.TanPt) : X 4 :=
  (S.diff e.T.toAtlas e.incl u.base).mv u.vec

def pos (u : S.TanPt) : ℝ → e.T :=
  e.T.shoot (e.incl u.base) (e.initial u)

def velocity (u : S.TanPt) : ℝ → X 4 :=
  e.T.shootVel (e.incl u.base) (e.initial u)

def Frame (u : S.TanPt) (b : ℝ) (F : Mat 4) : Prop :=
  OrthoFrame (e.T.g (e.pos u b)) F ∧ F.col 0 = e.velocity u b

/-- The observer continues through a horizon point.
(Timelikeness gives transversality; the extension is open.) -/
structure Crosses (base : Set S) (u : S.TanPt) (b : ℝ) : Prop where
  time : b ∈ e.T.times (e.incl u.base) (e.initial u)
  past : EqOn (e.pos u) (e.incl ∘ S.shoot u.base u.vec) (Ico 0 b)
  crosses : e.pos u b ∈ e.horizon base
  frame : ∃ F, e.Frame u b F

def tick (δ : ℝ) (i : Fin 44) : ℝ := δ * (i.val + 1 : ℝ)

def CanRead (u : S.TanPt) (b δ : ℝ) : Prop :=
  ∀ i, tick δ i ∈ e.T.times (e.pos u b) (e.velocity u b)

def readings (u : S.TanPt) (b δ : ℝ) (F : Mat 4) : Fin 44 → Mat 4 :=
  fun i => e.T.tide (e.pos u b) F (tick δ i)

def axes (u : S.TanPt) (F : Mat 4) : Mat 4 :=
  (S.diff e.T.toAtlas e.incl u.base).mm F

/-- Tidal reading using the launch frame and proper time since launch. -/
def reading (u : S.TanPt) (F : Mat 4) (t : ℝ) :=
  e.T.tide (e.incl u.base) (e.axes u F) t

end Continuation

section

variable {S : ST} (base : Set S) (e : Icc (0 : ℝ) 1 → Continuation S)
  (u : S.TanPt) (b : ℝ)

/-- After crossing, **each single** sufficiently early tidal matrix
distinguishes the entire family, with axes parallel-transported from launch. -/
def EarlyDistinction : Prop :=
  (∃ F, OrthoFrame (S.g u.base) F ∧ F.col 0 = u.vec) ∧
    ∀ᶠ t in 𝓝[>] b,
      (∀ c, t ∈ (e c).T.times ((e c).incl u.base) ((e c).initial u)) ∧
      ∀ F, OrthoFrame (S.g u.base) F → F.col 0 = u.vec →
        Function.Injective (fun c => (e c).reading u F t)

/-- Auxiliary multi-time test, allowing arbitrary frames at crossing,
as in the original VC proof. -/
def SampleDistinction : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (∀ c, (e c).CanRead u b δ) ∧
    (∀ c d, c ≠ d → ∀ F G, (e c).Frame u b F → (e d).Frame u b G →
      (e c).readings u b δ F ≠ (e d).readings u b δ G)

/-- Auxiliary criterion for maximal selection.
Compare frames at an attached horizon point in one member with
*arbitrary* matrices at any point of a second member. -/
def TidalExclusion : Prop :=
  ∀ c d, c ≠ d → ∀ p ∈ (e c).horizon base, ∀ F,
    (OrthoFrame ((e c).T.g p) F ∧ (e c).T.Timelike p (F.col 0)) →
    ∀ q ∈ (e d).T.pts, ∀ G, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (fun i => (e c).T.tide p F (Continuation.tick δ i)) ≠
      (fun i => (e d).T.tide q G (Continuation.tick δ i))

/-- Shared coordinates at a crossing. The embeddings of the open set
give neighborhoods of the crossing in all the extensions. These are
local passages through the horizon. Old points there belong to the given
region and are identified among all extensions. -/
structure CrossingPassage (region : Set S) (W : Set (X 4)) (z : X 4)
    (φ : ∀ c, X 4 → (e c).T) : Prop where
  op : IsOpen W
  mem : z ∈ W
  emb : ∀ c, (Atlas.euclid W).Embedding (e c).T.toAtlas 2 (φ c)
  center : ∀ c, φ c z = (e c).pos u b
  overlap : ∀ x ∈ W, ∀ p ∈ S.pts, ∀ c, φ c x = (e c).incl p →
    p ∈ region ∧ ∀ d, φ d x = (e d).incl p

def Through (region : Set S) : Prop := ∃ W z φ, CrossingPassage e u b region W z φ

end

/-- A common continuum of extensions distinguished simultaneously by each
of the given observers, upon passage through the horizon. -/
structure ST.Departs (S : ST) (base : Set S) (Λ : ℝ) (J : ℕ) (region : Set S) (U : Set S.TanPt)
    (e : Icc (0 : ℝ) 1 → Continuation S) : Prop where
  launch : U ⊆ S.launch base
  good : ∀ c, (e c).Good base Λ J
  excludes : ∀ c d, c ≠ d → (e c).Excludes base (e d).T
  tidal : TidalExclusion base e
  measurements : ∀ u ∈ U, ∃ b, S.Halt u b ∧ (∀ c, (e c).Crosses base u b) ∧
    (Through e u b region ∧ EarlyDistinction e u b) ∧ SampleDistinction e u b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
