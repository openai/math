module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveMode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur

/-!
# Sobolev norms for collections of fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {F : Type} [Gear F]

/-- Sobolev membership: period `k` (in octaves; take `k = 0` for no constraint),
level `s`. Always using punctured-continuous representatives; includes the
representation conditions. -/
def Has (k : ℕ) (s : ℝ) : F → Prop :=
  Valid fun f => DSS.Has k s f

/-- Total Sobolev norm; use on `Has`, `k > 0`. -/
def norm (k : ℕ) (s : ℝ) : F → ℝ :=
  size fun f => DSS.hnorm k s f

/-- Membership and total bound. -/
def Bd (k : ℕ) (s : ℝ) (f : F) (r : ℝ) : Prop :=
  Has k s f ∧ norm k s f ≤ r

/-- Local norm on one dyadic strip. -/
def strip (i : ℤ) (s : ℝ) : F → ℝ :=
  size fun f => Torus.hnorm s (DSS.loc DSS.χ i f)

/-- Convergence on each dyadic strip separately. Pair with membership conditions. -/
def StripLim [Sub F] (s : ℝ) (f : ℋ F) (g : F) : Prop :=
  ∀ i, Filter.Tendsto (fun j => strip i s (@f j - g)) curU (nhds 0)

/-- Continuity in total norm. Pair with membership conditions. -/
def ContinuousOn {X : Type} [TopologicalSpace X] [Sub F]
    (k : ℕ) (s : ℝ) (f : X → F) (D : Set X) : Prop :=
  ∀ x ∈ D, Filter.Tendsto (fun y => norm k s (f y - f x)) (nhdsWithin x D) (nhds 0)

/-- Uniformly local Sobolev bound. -/
def Ub (s : ℝ) (f : F) (r : ℝ) : Prop :=
  Valid (fun g => ∀ i, Torus.Bd s (DSS.loc DSS.χ i g) r) f

/-- Membership and bound; total or uniformly local depending on flag. -/
def Level (total : Bool) (k : ℕ) (s : ℝ) (f : F) (r : ℝ) : Prop :=
  match total with
  | true => Bd k s f r
  | false => Has k s f ∧ Ub s f r

/-- Asymptotic Sobolev bound: total (or uniformly local), big-O (or little-o)
of `r`, at period `k` and level `s`. See `O`, `o`, `UO`, `Uo`.
Includes eventual membership; use nonnegative `r`. -/
def Pace (total big : Bool) (k : ℋ ℕ) (s : ℝ) (f : ℋ F) (r : ℋ ℝ) : Prop :=
  match big with
  | true => ∃ M : ℝ, M > 0 ∧ Ev (Level total k s f (M * r))
  | false => ∀ M : ℝ, M > 0 → Ev (Level total k s f (M * r))

/-- Big-O in total norm. See `Pace`. -/
abbrev O (k : ℋ ℕ) (s : ℝ) (f : ℋ F) (r : ℋ ℝ) : Prop :=
  Pace true true k s f r

/-- Little-o in total norm. See `Pace`. -/
abbrev o (k : ℋ ℕ) (s : ℝ) (f : ℋ F) (r : ℋ ℝ) : Prop :=
  Pace true false k s f r

/-- Uniformly local big-O. See `Pace`. -/
abbrev UO (k : ℋ ℕ) (s : ℝ) (f : ℋ F) (r : ℋ ℝ) : Prop :=
  Pace false true k s f r

/-- Uniformly local little-o. See `Pace`. -/
abbrev Uo (k : ℋ ℕ) (s : ℝ) (f : ℋ F) (r : ℋ ℝ) : Prop :=
  Pace false false k s f r

/-- Uniformly local boundedness. See `Pace`. -/
abbrev Bounded (k : ℋ ℕ) (s : ℝ) (f : ℋ F) : Prop :=
  UO k s f 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
