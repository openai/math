module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Engine

/-!
# Structural inputs to WKB

In [V] M3. For two-sided testing in smooth passages, or one-sided
testing in passages crossing the source. The algebra on a ride can
ignore the rest of spacetime. We specify ingredients kept from the
background profile, in addition to the geometry and the meaning
of the coefficients after evaluation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Germ ER

/-- Operator data equipped with structural ingredients. -/
structure Gear extends Engine where
  /-- Reference acceleration principal coefficients. -/
  a₀ : Fin 4 → Fin 4 → toBook.R
  /-- A copy of the background eikonal, small. -/
  defect : toBook.R
  /-- Approximate inverse of the mixed phase symbol. -/
  key : toBook.R
  /-- A distinguished approximate homogeneous mode: the infinitesimal circle shift
  in the background wave. -/
  hum : toEngine.Vec
  /-- Covector in the rank-one singular potential. -/
  β : toEngine.Vec

namespace Gear
variable (B : Gear)

/-- Reference transport velocity. -/
def velocity (i : Fin 4) := 2 * ∑ j, B.a₀ i j * dx j B.old

/-- Mixed phase symbol at leading order. -/
def gap := ∑ i, B.velocity i * B.φ i

/-- Regular part of the potential, removing the rank-one term. -/
def charge0 (n m : IdS) :=
  B.mass n m - B.k * wheel (B.hum n) * B.β m

/-- Forward wave operator in both cases. -/
def op (z : B.Vec) : B.Vec := fun n =>
  (∑ i, ∑ j, B.a i j * B.D i (B.D j (z n))) +
  (∑ i, ∑ m, B.drift i n m * B.D i (z m)) +
  (∑ m, B.mass n m * z m)

/-- Key structural hypotheses. `eik` and `turns` are needed only where
there can be circle dependence (off `still`). `shift` measures that `hum`
is nearly homogeneous (in particular no large potential-scale error).

We include symmetry on the principal reference matrix and require
a real inverse on the mixed phase symbol for a clean statement, even
though not all this structure is needed. -/
structure Stock : Prop where
  diag : Ev (B.diag ⊆ start ⁻¹' B.still)
  flat : B.transpose = true → B.Flat
  real_a (i j) : cc (B.a i j) = B.a i j
  symm (i j) : B.a₀ i j = B.a₀ j i
  a (i j) : Bill ordinary (B.a i j) 0 (B.level+3) (B.wt i+B.wt j-1)
  near (i j) : Bill ordinary (B.a i j - B.a₀ i j) (1/8) (B.level+3) 0
  tick (i j) : Bill ordinary (wheel (B.a i j)) (1+1/8) (B.level+3) (B.level+3)
  drift (i n m) : Bill ordinary (B.drift i n m) 0 (B.level+2) 0
  tickDrift (i n m) : Bill ordinary (wheel (B.drift i n m)) (1/8) (B.level+2) 0
  mass (n m) : Bill ordinary (B.charge0 n m) 0 (B.level+1) 0
  hum (n) : Bill ordinary (B.hum n) (1/8) (B.level+3) (B.level+3)
  primitive (n) : ∃ v, wheel v = B.hum n
  β (m) : Bill ordinary (B.β m) 0 (-2) (-2)
  tickβ (m) : Bill ordinary (wheel (B.β m)) 1 (-2) (-2)
  shift (n) : Bill ordinary (B.op B.hum n) (1/8) B.level B.level
  defect : Bill ordinary B.defect 1 (-1) (-1)
  eik : Off B.stillᶜ ((∑ i, ∑ j, B.a i j * B.φ i * B.φ j) - B.defect)
  key : Bill ordinary B.key 0 1 1
  slow : Slow B.key
  real : cc B.key = B.key
  turns : Off B.stillᶜ (B.key * B.gap - 1)

/-- Geometry for reference transport. `Floor` also takes geometry,
but there we specify only the area, not the reference principal matrix. -/
def Reference : Prop :=
  ∃ (M : X 4 → Mat 4) (area : Set (X 4)),
    B.ride.Geometry B.K M B.r B.level area ∧
    ∀ i j, (B.a₀ i j).Holds fun y => M y.1.2 i j

end Gear

/-- Structural inputs suffice. The receipt matches the signature of
`Ride.Sends` except for dropping the response. -/
def Ride.Receipt (R : Ride) (K : Scale) (area : Set (X 4))
    (calm : ℋ (Set Base)) (L : ℋ (Wave.LinearEq IdS))
    (r : Burst) (tr : Bool) (k : ℕ∞) : Prop :=
  ∃ B : Gear, B.ride = R ∧ B.K = K ∧ (∀ _ : Cur, B.still = calm) ∧ B.r = r ∧ B.transpose = tr ∧
    B.Floor L k area ∧ B.Stock ∧ B.Reference

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
