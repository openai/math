module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bunch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open Sites Context CategoryTheory

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

variable {n : ℕ}

/-- Tube ideal on a clustered chart. -/
def clusterIdeal (b : Bunch G.Z n) : Ideal (g.Chart b.c) :=
  ⨆ i, ⨆ j, ⨆ (_ : b.idx i = b.idx j), g.seam (b.c.coord i) (b.c.coord j)

theorem clusterIdeal_le {b : Bunch G.Z n} {I : Ideal (g.Chart b.c)} :
    g.clusterIdeal b ≤ I ↔
      ∀ i j, b.idx i = b.idx j → g.seam (b.c.coord i) (b.c.coord j) ≤ I := by
  simp only [clusterIdeal, iSup_le_iff]

theorem seam_le_clusterIdeal (b : Bunch G.Z n) {i j} (h : b.idx i = b.idx j) :
    g.seam (b.c.coord i) (b.c.coord j) ≤ g.clusterIdeal b :=
  g.clusterIdeal_le.mp le_rfl i j h

variable {res : Bool}

/-- Characterization of a chart map factoring through the tube quotient. -/
theorem clusterIdeal_le_ker_iff (b : Bunch G.Z n) {X : (g.curve res).site.Test}
    (a : X ⟶ g.grid res b.c) :
    g.clusterIdeal b ≤ RingHom.ker (coeff (baseMap a)) ↔
      ∀ i j, b.idx i = b.idx j → (g.curve res).Contact X
        (((g.curve res).subst a).label i) (((g.curve res).subst a).label j) := by
  rw [clusterIdeal_le]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  rw [g.seam_le_ker_iff, Subst.pull_coord, Subst.pull_coord]

namespace Cut
variable {g} {b : Bunch G.Z n} (Q : g.Cut b.c)
local notation "F" => g.curve false

/-- The cut as a point of a power, by reading the representatives. -/
abbrev hub : ((F).pow n).Test := Q.point (b.column b.rep)

variable (h : Q.ker = g.clusterIdeal b) {pos : Fin n → Fin b.c.n}
include h

theorem meld_column (hp : ∀ i, b.idx (pos i) = i) : Q.Meld (b.column b.rep) (b.column pos) :=
  Q.meld_of_le fun i => by
    rw [h]
    exact g.seam_le_clusterIdeal b ((b.idx_rep i).trans (hp i).symm)

/-- Arrow to the ordinary chart by reading one position per cluster, in any placement. -/
abbrev spoke (h : Q.ker = g.clusterIdeal b) (hp : ∀ i, b.idx (pos i) = i)
    (p : g.Plan (b.column pos)) :
    Q.hub ⟶ g.board false true (free G.Z n) :=
  Q.arrow p (Q.meld_column h hp)

theorem coeff_spoke (hp : ∀ i, b.idx (pos i) = i) (p : g.Plan (b.column pos)) :
    coeff (baseMap (Q.spoke h hp p)) = Q.val.comp (g.map p) :=
  Q.coeff_arrow p _

/-- A row move can also be made on the quotient point. -/
theorem exists_move (m : (g.stage b.c).Rows) :
    ∃ f : Q.hub ⟶ Q.hub,
      (coeff (baseMap f)).comp Q.val = Q.val.comp ((g.stage b.c).rowMap m) ∧
      (F).forget f ≫ Q.incl = Q.incl ≫ g.gridRow m := by
  have e : (F).subst (Q.incl ≫ g.gridRow m) = 𝟙 b.c := Category.id_comp _
  obtain ⟨a, ea, ha⟩ := Q.exists_lift (Q.incl ≫ g.gridRow m) (by
    rw [h, clusterIdeal_le_ker_iff, e, ← Q.subst_incl, ← clusterIdeal_le_ker_iff,
      Q.coeff_incl]
    exact le_of_eq h.symm)
  refine ⟨(F).stageArr a (by
    rw [ea, e, Category.id_comp]
    exact (F).agree_refl _ _), ?_, ha⟩
  rw [← Q.coeff_incl, ← g.coeff_gridRow (res := false)]
  have hh := congrArg baseMap ha
  rw [baseMap_comp, baseMap_comp] at hh
  exact congrArg coeff hh

end Cut
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
