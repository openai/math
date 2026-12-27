module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Good

/-!
# Classical Selmer specialization

This ties the Selmer claim at a `Source` to abelian varieties
over the number field. In particular the coefficient condition can be
used in `Comparison.selmer`, and is exactly local Kummer. The
group `Sel` there is thus identified by inflation with the actual
(all places) pⁿ-Selmer group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact
set_option autoImplicit false
open CategoryTheory HomologicalComplex SAC BSDSpec.Abelian

variable {S : Finset Nat.Primes} {W : World S} {K : Type} [Field K] [NumberField K]

namespace Orchard

/-- One completion with choice of inclusion of algebraic closures. -/
structure Completion (K : Type) [Field K] where
  F : Type
  [field : NontriviallyNormedField F]
  [complete : CompleteSpace F]
  [alg : Algebra K F]
  dense : DenseRange (algebraMap K F)
  bar : AlgebraicClosure K →+* AlgebraicClosure F
  restricts : bar.comp (algebraMap _ _) =
    (algebraMap F _).comp (algebraMap K F)
  loc : Galois F → Galois K
  loc_ok (τ x) : bar (loc τ x) = τ (bar x)

attribute [instance] Completion.field Completion.complete Completion.alg

/-- Complete at all places, identifying the Galois groups in the Nation. -/
structure Farm (N : Nation W K) where
  places : Type
  index : places ≃ Place K
  field : places → Completion K
  realizes (v x) : ‖algebraMap K (field v).F x‖ = (index v).val x
  here : N.V → places
  agrees (w) : index (here w) = (N.place w).val
  embed : Qbar →+* AlgebraicClosure K
  extends_j (x) : embed (N.survey.j x) = algebraMap K _ x
  above (w : N.V) :
    let T := field (here w)
    ∃ a : AbsoluteValue (AlgebraicClosure T.F) ℝ,
      (∀ x : T.F, a (algebraMap _ _ x) = ‖x‖) ∧
      (∀ x, a (T.bar (embed x)) = (N.survey.ref (N.place w)).val x)
  identify : ContinuousMulEquiv (Galois K) N.H
  identifies (σ x) : embed (N.emb (identify σ) x) = σ (embed x)
  branch : ∀ w, ContinuousMulEquiv (Galois (field (here w)).F) (N.D w)
  comm (w τ) : N.loc w (branch w τ) = identify ((field (here w)).loc τ)

/-- Kummer membership of a torsion-valued local cocycle: coboundary after
including into local geometric points. -/
def Split (A : Points K) (v : Completion K) (z : Galois v.F → A.geom) : Prop :=
  let X := A.bc (algebraMap K v.F)
  ∃ b : X.geom, ∀ τ, A.map v.bar v.restricts (z τ) = X.act τ b - b

/-- Read a degree-one cochain as a function on the group. -/
def value {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {i : G →ₜ* H} (C : Cochains i) (M : Coeff G)
    (x : (C.obj M).cycles 1) (g : G) : M.B :=
  C.read M 1 ((C.obj M).iCycles 1 x) (fun j => if j = 0 then 1 else i g⁻¹)

variable {N : Nation W K}

abbrev Farm.π (T : Farm N) (g : Galois K) := N.proj (T.identify g)

/-- Absolute group cocycles with inflated coefficients, as an additive group. -/
structure CocycleGroup (T : Farm N) (M : Coeff N.Q) where
  Z : Ab
  read : Z →+ (Galois K → M.B)
  inj : Function.Injective read
  range (z) : (∃ t, read t = z) ↔
    IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + M.act (T.π g) (z h)
  H1 : Ab
  cl : Z →+ H1
  surj : Function.Surjective cl
  ker (z) : cl z = 0 ↔ ∃ x, ∀ g, read z g = M.act (T.π g) x - x

/-- The arithmetic ingredient for the Selmer specialization. -/
structure Fruit (T : Farm N) (Y : Source (arena N)) (A : Points K)
    (p : Nat.Primes) (n : ℕ) where
  M : Coeff N.Q
  allowed : (arena N).Allowed M
  point : M.B →+ A.geom
  inj : Function.Injective point
  torsion (x) : (∃ t, point t = x) ↔ p.val^n • x = 0
  action (σ t) : point (M.act (T.π σ) t) = A.act σ (point t)

  U : Y.Conditions M
  kummer (w : N.V) :
    let C := Y.D w
    let L := M.res ((arena N).loc w)
    ∀ x : (C.obj L).cycles 1,
      ((C.obj L).homologyπ 1 x ∈ U w ↔
        Split A (T.field (T.here w)) (fun τ => point (value C L x (T.branch w τ))))

  abs : CocycleGroup T M
  inflate : (Y.G.obj M).homology 1 →+ abs.H1
  mono : Function.Injective inflate
  inflation (x : (Y.G.obj M).cycles 1) :
    ∃ z, abs.read z = value Y.G M x ∘ T.π ∧
      abs.cl z = inflate ((Y.G.obj M).homologyπ 1 x)
  selmer (z) :
    (∀ v, Split A (T.field v) (point ∘ abs.read z ∘ (T.field v).loc)) ↔
    (∃ x, (∀ w, homologyMap (Y.loc M w) 1 x ∈ U w) ∧ inflate x = abs.cl z)

end Orchard

/-- Classical specialization available for all abelian varieties
with good reduction away from S, all p in S, every exponent level.
We also include the finite-bad-reduction property. -/
def ClassicalSelmer (N : Nation W K) (Y : Source (arena N)) : Prop :=
  ∃ T : Orchard.Farm N, ∀ A : Points K, A.IsAV →
    (∀ᶠ S' in Filter.atTop, A.GoodOutside S') ∧
    (A.GoodOutside S → ∀ p ∈ S, ∀ n, Nonempty (Orchard.Fruit T Y A p n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact
