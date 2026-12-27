module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open CategoryTheory Filter
open Common TruncPath
open scoped Topology Analytic unitInterval

/-- Pose transition through a short crossing of a sheet. -/
def Step (D : Desk) (S : Sheet D.XΩ) (γ : ArchSector)
    (p q : S.V.pts Ω) (r : ℝ) (a b : D.Pose) : Prop :=
  ∃ f, S.Crosses γ p q r f ∧ ∃ g : Path a b, ∀ t, (g t).proj = D.project S.φ γ (f t)

/-- Preplanned bounds: finitely many sheets, a safe set on each and
a compact set of poses. -/
structure Plan (D : Desk) where
  ι : Type
  [fin : Finite ι]
  sheet : ι → Sheet D.XΩ
  zone : ∀ i, Set ((sheet i).V.pts Ω)
  safe : ∀ i, Safe (zone i)
  K : Set D.Pose
  compact : IsCompact K

attribute [instance] Plan.fin
variable {D : Desk}

/-- A layout within a fixed plan, for the target path `p`, cost constant `c`,
and crossing diameter bound `exp (-s)`. -/
structure Layout (P : Plan D) (p : D.Way) (c s : ℝ) where
  L : Lines
  card : Nat.card L.Edge ≤ Real.exp (c * (1 + s))
  x : L.Vertex → D.XΩ.pts Ω
  start : x L.start = D.aΩ
  finish : x L.finish = D.bΩ
  i : L.Edge → P.ι
  a : ∀ e, P.zone (i e)
  b : ∀ e, P.zone (i e)
  src : ∀ e, (P.sheet (i e)).φ.onPts Ω (a e) = x (L.src e)
  tgt : ∀ e, (P.sheet (i e)).φ.onPts Ω (b e) = x (L.tgt e)
  pose : ArchSector → L.Vertex → D.Pose
  mem : ∀ γ v, pose γ v ∈ P.K
  proj : ∀ γ v, (pose γ v).proj = D.spot γ (x v)
  root : ∀ γ, pose γ L.start = D.root
  tip : ∀ γ, pose γ L.finish = D.tip p
  n : ℕ
  length : n ≤ Real.exp (c * (1 + s))
  trail : ArchSector → L.Trail n
  step (γ : ArchSector) (e) (he : e ∈ Set.range (trail γ).edge) :
    Step D (P.sheet (i e)) γ (a e) (b e) (Real.exp (-s)) (pose γ (L.src e)) (pose γ (L.tgt e))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
