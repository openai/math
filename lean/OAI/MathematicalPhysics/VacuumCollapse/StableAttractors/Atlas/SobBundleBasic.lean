module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasClosed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Sobolev sections on a closed manifold

Sobolev norms of integer order on continuous sections of a smooth vector
bundle over a closed manifold. Use with finite dimensional fibers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

open scoped Accelerate FastAdditive

open Set
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ} {M : Atlas d}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Like the tangent bundle in our Atlas conventions, we describe a
bundle using a possibly discontinuous global frame, and trivializations
over each chart. -/
structure Bundle (M : Atlas d) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- Global frame to chart. -/
  jac : Chart d M → M → V →L[ℝ] V
  ijac : Chart d M → M → V →L[ℝ] V

variable (M V) in
def trivBundle : Bundle M V where
  jac _ _ := .id ℝ V
  ijac _ _ := .id ℝ V

namespace Bundle

variable (B : Bundle M V)

def prod (T : Bundle M W) : Bundle M (V × W) where
  jac c p := (B.jac c p).prodMap (T.jac c p)
  ijac c p := (B.ijac c p).prodMap (T.ijac c p)

/-- Transition to chart `b`, in chart `a` coordinates. -/
def trans (a b : Chart d M) (x : X d) : V →L[ℝ] V :=
  (B.jac b (a.pt x)).comp (B.ijac a (a.pt x))

/-- A closed smooth manifold with smooth bundle transitions. -/
structure Good : Prop where
  closed : M.Closed
  left : ∀ ⦃c⦄, c ∈ M.charts → ∀ ⦃p⦄, p ∈ c.dom → ∀ v, B.ijac c p (B.jac c p v) = v
  right : ∀ ⦃c⦄, c ∈ M.charts → ∀ ⦃p⦄, p ∈ c.dom → ∀ v, B.jac c p (B.ijac c p v) = v
  smooth : ∀ ⦃a⦄, a ∈ M.charts → ∀ ⦃b⦄, b ∈ M.charts →
    ∀ ⦃p⦄, p ∈ a.dom → p ∈ b.dom → CAt ⊤ (B.trans a b) (a.coord p)

/-- Chart representation of a section. -/
def coord (c : Chart d M) (f : M → V) (x : X d) : V :=
  B.jac c (c.pt x) (f (c.pt x))

def IsC (k : ℕ∞) (f : M → V) : Prop :=
  ∀ c ∈ M.charts, COn k (B.coord c f) c.box

/-- Continuous, locally Sobolev in charts. -/
def IsH (n : ℕ) (f : M → V) : Prop :=
  ∀ c ∈ M.charts, ∀ x ∈ c.box, HAt n (B.coord c f) x

open Classical in
/-- Extension of a compactly supported chart component to a section by zero. -/
def paste (c : Chart d M) (f : X d → V) (p : M) : V :=
  if p ∈ c.dom then B.ijac c p (f (c.coord p)) else 0

end Bundle

/-- A compact set in one chart. -/
structure Tile (M : Atlas d) where
  c : Chart d M
  K : Set (X d)
  chart : c ∈ M.charts
  compact : IsCompact K
  sub : K ⊆ c.box

def Tile.inside (t : M.Tile) : Set M :=
  t.c.dom ∩ t.c.coord ⁻¹' interior t.K

/-- Interiors cover. -/
def TilesCover (ts : Finset M.Tile) : Prop :=
  ∀ p, ∃ t ∈ ts, p ∈ t.inside

variable (M) in
def tiles : Finset M.Tile :=
  Classical.epsilon TilesCover

namespace Bundle

variable (B : Bundle M V)

/-- Norm of a section, using the chosen tiles. -/
def hNorm (n : ℕ) (f : M → V) : ℝ :=
  ∑ t ∈ M.tiles, StableAttractors.hNorm n (B.coord t.c f) t.K

end Bundle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas
