module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarGlue

/-!
# Last cut on a far tile

The analysis of a cut uses just the far tile and a closed set of "seeds"
(painted points on its entry gate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut

set_option autoImplicit false
noncomputable section
@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

structure Box where
  G : ℝ
  last : ℝ
  g : Lor (flat 4)
  label : ℝ × sph 2 → V 3
  seeds : Set (V 3)

namespace Box

variable (B : Box)

def entry (z : V 3) : V 4 := tx B.G z
def face (t : ℝ) (θ : sph 2) : V 4 := tx 0 (B.label (t, θ))
def pos (b : Bool) (q : ℝ × V 2) : V 4 := B.face q.1 ((sph.stereo b).symm q.2)
def core : Set (V 4) := Far.core B.G B.last

abbrev Causal := B.g.Causal B.core
abbrev Chron := B.g.Chron B.core

def painted : Set (V 4) := {x | ∃ z ∈ B.seeds, B.Causal (B.entry z) x}

def cut (θ : sph 2) : ℝ := sInf {t | t ≤ B.last ∧ B.face t θ ∈ B.painted}
def corner (θ : sph 2) : V 4 := B.face (B.cut θ) θ
def phi (b : Bool) (a : V 2) : ℝ := B.cut ((sph.stereo b).symm a)
def retained : Set (V 4) :=
  {x | x ∈ B.core ∧ x ∉ B.painted ∧ 0 < x 0 ∧ Far.t x < B.last}

def visible : Set (V 4) := {x | ∃ θ, B.Chron x (B.corner θ)}
def rim : Set (V 4) := {x | x ∈ B.retained ∧ x ∉ B.visible ∧ ∃ θ, B.Causal x (B.corner θ)}
def black : Set (V 4) := {x | x ∈ B.retained ∧ ¬ ∃ θ, B.Causal x (B.corner θ)}

structure RegularAt (x : V 4) : Prop where
  c1 : ContDiffAt ℝ 1 B.g.mat x
  c2 : 0 < x 0 → ContDiffAt ℝ 2 B.g.mat x
  mixed : ∀ i : Fin 3, ContDiffAt ℝ 1 (pd i.succ B.g.mat) x
  dn : Far.DN (B.g.mat x) x
  cone : B.g.cone x = Far.cone (B.g.mat x) x

def domain : Set (V 4) := interior {x | B.RegularAt x}

/-- Metric hypotheses. We have an auxiliary C¹ extension in double-null gauge
through null infinity. -/
structure Regular : Prop where
  G_pos : 0 < B.G
  through : B.core ⊆ B.domain
  pos_cd : ∀ b (q : ℝ × V 2), q.1 ≤ B.last → ContDiffAt ℝ 2 (B.pos b) q
  pos_rank : ∀ b (q : ℝ × V 2), q.1 ≤ B.last → Function.Injective (fderiv ℝ (B.pos b) q)
  gen : ∀ b (q : ℝ × V 2), q.1 ≤ B.last → ∃ c > 0, ∀ w,
    bil (B.g.mat (B.pos b q)) (fderiv ℝ (B.pos b) q (1,0)) w = c * (w : V 4) 0
  charts : ∀ t ≤ B.last, BijOn (B.face t) univ {x | x ∈ B.core ∧ x 0 = 0 ∧ Far.t x = t}

structure Good : Prop extends B.Regular where
  seed_mem : MapsTo B.entry B.seeds B.core
  seed_compact : IsCompact B.seeds
  late : ∃ t < B.last, ∀ z, B.entry z ∈ B.core → t ≤ Far.t (B.entry z) → z ∈ B.seeds

def feet (θ : sph 2) : Set (V 3) :=
  {z ∈ B.seeds | B.Causal (B.entry z) (B.corner θ)}

def Colors : Prop :=
  ∃ L R : Set (V 3), IsClosed L ∧ IsClosed R ∧ Disjoint L R ∧
    (∀ θ, B.feet θ ⊆ L ∪ R) ∧ (∃ θ, B.feet θ ⊆ L) ∧ (∃ θ, B.feet θ ⊆ R)

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut
