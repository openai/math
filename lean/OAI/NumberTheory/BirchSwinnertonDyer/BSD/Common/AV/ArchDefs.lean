module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function Module

namespace BSD.Common.AV

variable (A : AV ℚ)

/-- First index periods, then points. Also indexes Lie basis (first abelian, then torus). -/
abbrev MarkIdx : Type := Fin A.dim ⊕ Fin A.rank

/-- Conditions on a multiplier for the Bloch extension associated to `m • Q`. -/
structure IsBlochMult (Q : Fin A.rank → A.dual.pts ℚ) (m : ℕ) : Prop where
  pos : 0 < m
  even : Even m
  local_lift (p : Nat.Primes) (x : A.pts ℚ_[p]) :
    ∃ y ∈ (A.bloch (m • Q)).boundedOver ℚ_[p],
      (A.blochProj (m • Q)).onPts ℚ_[p] y = x
  global_lift (x : A.pts ℚ) :
    ∃ y ∈ (A.bloch (m • Q)).allBounded,
      (A.blochProj (m • Q)).onPts ℚ y = x

/-- Bases and real logarithms in a Bloch extension (used with `q = m • Q`). The
Lie basis must be adapted to a Néron basis on the abelian variety; on the torus
we use the dlog convention as usual. -/
structure ArchFrame (q : Fin A.rank → A.dual.pts ℚ)
    (lifts : Fin A.rank → (A.bloch q).pts ℚ) where
  neron : Basis (Fin A.dim) ℚ A.Lie
  isNeron : A.IsNeronBasis neron
  lie : Basis A.MarkIdx ℚ (A.bloch q).Lie
  proj_lie_inl (i : Fin A.dim) : (A.blochProj q).lie (lie (.inl i)) = neron i
  lie_inr (i : Fin A.rank) :
    lie (.inr i) = (GS.piι (fun _ => GS.Gm ℚ) i ≫ A.blochIncl q).lie ((GS.Gm.dlog ℚ).symm 1)
  real : Basis (Fin A.dim) ℤ (A.bloch q).realLattice
  logP : Fin A.rank → (A.bloch q).LieOver ℝ
  exp_logP (i) :
    (A.bloch q).expOver ℝ (logP i) = (A.bloch q).extend ℚ ℝ (2 • lifts i)

/-- Free parameters of the height-as-period calculation and downstream
theorems on the Bloch extension and marks. Bundled as a class for convenience,
**not** canonical. After existence, we also offer a default instance with m
divisible by the torsion order of `A.dual`. -/
class BlochSetup where
  P : Fin A.rank → A.pts ℚ
  Q : Fin A.rank → A.dual.pts ℚ
  mwP : IsMWBasis P
  mwQ : IsMWBasis Q
  m : ℕ
  good : A.IsBlochMult Q m
  lifts : Fin A.rank → (A.bloch (m • Q)).pts ℚ
  lift_mem (i) : lifts i ∈ (A.bloch (m • Q)).allBounded
  proj_lift (i) : (A.blochProj (m • Q)).onPts ℚ (lifts i) = P i
  frame : A.ArchFrame (m • Q) lifts

variable [s : A.BlochSetup]

def blochP : Fin A.rank → A.pts ℚ := s.P
def blochQ : Fin A.rank → A.dual.pts ℚ := s.Q
def blochMult : ℕ := s.m

def classG : Fin A.rank → A.dual.pts ℚ := A.blochMult • A.blochQ

theorem classG_apply (i : Fin A.rank) : A.classG i = A.blochMult • A.blochQ i := rfl

/-- The Bloch extension used throughout P4. -/
abbrev G : GS ℚ := A.bloch A.classG

abbrev inclG : GS.splitTorus ℚ (Fin A.rank) ⟶ A.G :=
  A.blochIncl A.classG

abbrev projG : A.G ⟶ A.toGS :=
  A.blochProj A.classG

/-- Lifts bounded at every finite prime. -/
def liftP : Fin A.rank → A.G.pts ℚ := s.lifts

/-- Composite of torus coordinate inclusion with `inclG`. -/
def torG (i : Fin A.rank) : GS.Gm ℚ ⟶ A.G :=
  GS.piι (fun _ => GS.Gm ℚ) i ≫ A.inclG

/-- Facts about the setup. -/
structure ArchFacts : Prop where
  split : A.G.IsSplitSemiAV
  smooth_exact : GS.SmoothExact A.inclG A.projG
  components : A.G.realComponents = 2 ^ A.rank * A.realComponents
  periods : Set.BijOn (A.projG.lieOver ℝ) A.G.realLattice A.realLattice
  comp_exp (x : A.G.LieOver ℝ) :
    A.G.expOver ℂ (A.G.lieExtendOver ℝ ℂ x) = A.G.extend ℝ ℂ (A.G.expOver ℝ x)

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
