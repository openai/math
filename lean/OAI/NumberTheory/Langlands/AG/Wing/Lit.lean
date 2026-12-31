module

public import OAI.NumberTheory.Langlands.AG.BlowupBasic
public import OAI.NumberTheory.Langlands.AG.EulerCut
public import OAI.NumberTheory.Langlands.AG.Cy.Fund
public import OAI.NumberTheory.Langlands.AG.Wing.Clean
public import OAI.NumberTheory.Langlands.AG.Wing.Foot

/-!
# API: lit wings

For clean cutters, both wings are smooth, and have compatible intersection on
their joint. We use this to control the cycles after perfection in a fire
where the total base itself need not be smooth. Namely the two stamp factors
of the scalar parameter cut the two wings with the same calibrated multiplicity.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X T : Space k} {ι : Type}

structure FreshDim (X : Space k) (d : ℕ) : Prop where
  qp : QP X
  smooth : Smooth (toPt X)
  bsmooth : BSmooth (toPt X) d

/-- Smooth wing data at the ordinary level. -/
structure Stem.Fresh (u : Stem X ι) (d : ℕ) : Prop where
  base : FreshDim X d
  center : FreshDim u.C (d - Nat.card ι)
  strict : FreshDim u.S d
  bubble : FreshDim u.Q d
  joint : FreshDim u.D (d - 1)
  proper_s : BProper u.s
  proper_c : BProper u.c
  proper_ds : BProper u.ds
  proper_dq : BProper u.dq
  closed_c : ClosedImm u.c
  closed_ds : ClosedImm u.ds
  closed_dq : ClosedImm u.dq
  push_s : Cy.push u.s (Cy.fund u.S) = Cy.fund X
  cut_ds : Cy.eCut u.stamp.sec (Cy.fund u.S) = Cy.push u.ds (Cy.fund u.D)
  cut_dq : Cy.eCut (ProjSpace.coord u.C none) (Cy.fund u.Q) = Cy.push u.dq (Cy.fund u.D)

/-- Cycle fills the space in a given grade. -/
structure Full (z : Cy X) (d : ℕ) : Prop where
  graded : z ∈ Cy.graded X d
  carrier : Cy.carrier z = Set.univ
  nonneg : 0 ≤ z

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Strict wing data after perfection. -/
structure Stem.Bright (u : Stem X ι) : Prop where
  strict_blowup : IsBlowup (u.ideal.pull (perfection.proj p X)) (u.s.perfection p)
  push_s : Cy.push (u.s.perfection p) (Cy.fundPerf p u.S) = Cy.fundPerf p X
  cut_ds : Cy.eCut (u.stamp.sec.pull (perfection.proj p u.S)) (Cy.fundPerf p u.S) =
    Cy.push (u.ds.perfection p) (Cy.fundPerf p u.D)
  cut_dq : Cy.eCut ((ProjSpace.coord u.C none).pull (perfection.proj p u.Q)) (Cy.fundPerf p u.Q) =
    Cy.push (u.dq.perfection p) (Cy.fundPerf p u.D)

namespace Fire

variable {p} {u : Stem X ι}

/-- Input cycle condition; `r` is the calibrated multiplicity of the scalar cutter. -/
structure Ready (F : Fire p u T) (d : ℕ) (z : Cy T) (r : ℚ) : Prop where
  foot : F.Foot
  clean : u.Clean d
  pqp : PerfectQP T
  full : Full z (d+1)
  pos : 0 < r
  cut : Cy.eCut F.δ z = r • Cy.push F.sp (Cy.fundPerf p X)

structure Lit (F : Fire p u T) (d : ℕ) (z : Cy T) (r : ℚ) (y : Cy F.Y) : Prop where
  blowup : IsBlowup F.w.ideal F.π
  pqp : PerfectQP F.Y
  proper : BProper F.π
  closed_sp : ClosedImm F.sp
  closed_rs : ClosedImm F.rs
  closed_rq : ClosedImm F.rq
  dense : Dense ((F.δ.pull F.π).zeroSetᶜ)
  full : Full y (d+1)
  push : Cy.push F.π y = z
  cut_e : Cy.eCut F.stamp.sec y = r • Cy.push F.rq (Cy.fundPerf p u.Q)
  cut_b : Cy.eCut F.b y = r • Cy.push F.rs (Cy.fundPerf p u.S)
  cut : Cy.eCut (F.δ.pull F.π) y =
    r • (Cy.push F.rs (Cy.fundPerf p u.S) + Cy.push F.rq (Cy.fundPerf p u.Q))
  uniq : ∀ y' ∈ Cy.graded F.Y (d+1), Cy.push F.π y' = z → y' = y

end Fire

variable (k) in
/-- Wing geometry and conservation. -/
class WingAPI : Prop where
  fresh {X : Space k} {ι : Type} {u : Stem X ι} {d} (h : u.Clean d) :
    u.Fresh d
  bright {X : Space k} {ι : Type} {u : Stem X ι} {d} (h : u.Clean d) :
    u.Bright p
  conservation {X T : Space k} {ι : Type} {u : Stem X ι} {F : Fire p u T} {d z r}
      (h : F.Ready d z r) : ∃ y, F.Lit d z r y

end OAI.NumberTheory.Langlands.AG.Wing
