module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.BivCore

/-!
# Étale cycles

Compatible families of Chow classes on étale charts of an algebraic space.
We use these for wall intersections in *top dimension*, where classes are
cycles and satisfy descent. Restrict to perfect-QP charts.

To use this, assume `[BM (Space k)] [ChartChow k]` in addition to field
assumptions. The former (total Chow theory) is available via `[ChowBM k]`.
The latter supplies two extra operations:
* `etPull`: canonical étale pullback between perfect-QP schemes,
* `topCoeff`: coefficient at a point in top degree. Normalization is
  **noncanonical** up to positive rational factor depending on the point.

Make operations total in definitions (no guarantee unless conditions hold,
zero outside the intended domain not specified unless stated). In particular
`ECy.pull`, `ECy.push`, `ECy.cap` depend on minimal data; law interfaces in
subsequent files specify behavior under hypotheses. This keeps dependencies
of downstream definitions small.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable (k : Type) [Field k] [BM (Space k)]

class ChartChow where
  /-- For an étale morphism of perfect-QP schemes: étale pull on Chow. -/
  etPull {X Y : Space k} : (X ⟶ Y) → (CH Y →ₗ[ℚ] CH X)
  /-- For `X` perfect-QP of dimension ≤ n, `x` a point of dimension n: coefficient
  of a grade n cycle at `x`, with a noncanonical positive normalization. -/
  topCoeff (X : Space k) : X.Pt → CH X →ₗ[ℚ] ℚ

export ChartChow (etPull topCoeff)

variable {k} [ChartChow k] {X Y Z : Space k} {n : ℤ}

namespace ECy

def families (X : Space k) (n : ℤ) :
    Submodule ℚ ((U : Space k) → {u : U ⟶ X // PQPChart u} → grade U n) where
  carrier := {z | ∀ ⦃U V : Space k⦄ ⦃u : U ⟶ X⦄ ⦃v : V ⟶ X⦄
    (hu : PQPChart u) (hv : PQPChart v) (a : U ⟶ V),
    a ≫ v = u → etPull a (z _ ⟨v, hv⟩) = z _ ⟨u, hu⟩}
  zero_mem' := fun _ _ _ _ _ _ a _ => (etPull a).map_zero
  add_mem' := by
    intro z z' h h' U V u v hu hv a e
    change etPull a ((_ : CH V) + _) = (_ : CH U) + _
    rw [map_add, h hu hv a e, h' hu hv a e]
  smul_mem' := by
    intro c z h U V u v hu hv a e
    change etPull a (c • (_ : CH V)) = c • (_ : CH U)
    rw [map_smul, h hu hv a e]

/- Opaque copy as for bivariant operations. -/
structure Model (X : Space k) (n : ℤ) where
  carrier : Type 1
  [add : AddCommGroup carrier]
  [mod' : Module ℚ carrier]
  equiv : carrier ≃ₗ[ℚ] families X n

opaque model (X : Space k) (n : ℤ) : Model X n := {
  carrier := families X n
  equiv := LinearEquiv.refl _ _ }

end ECy

/-- Étale `n`-chart class; used as a cycle when dimension ≤ n. -/
def ECy (X : Space k) (n : ℤ) : Type 1 := (ECy.model X n).carrier

namespace ECy

instance : AddCommGroup (ECy X n) := (model X n).add
instance : Module ℚ (ECy X n) := (model X n).mod'

def equiv : ECy X n ≃ₗ[ℚ] families X n := (model X n).equiv

variable {U V : Space k}

open scoped Classical in
/-- Evaluate on a perfect-QP chart. -/
def eval (u : U ⟶ X) : ECy X n →ₗ[ℚ] CH U :=
  if h : PQPChart u then
    { toFun := fun z => (equiv z).val _ ⟨u, h⟩
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  else 0

lemma eval_grade (u : U ⟶ X) (z : ECy X n) : eval u z ∈ grade U n := by
  unfold eval
  split
  · exact ((equiv z).val _ _).property
  · exact (grade U n).zero_mem

lemma eval_eq {u : U ⟶ X} (hu : PQPChart u) (z : ECy X n) :
    eval u z = (equiv z).val _ ⟨u, hu⟩ := by rw [eval, dite_eq_left hu]; rfl

lemma compat {u : U ⟶ X} {v : V ⟶ X} (hu : PQPChart u) (hv : PQPChart v)
    (a : U ⟶ V) (e : a ≫ v = u) (z : ECy X n) :
    etPull a (eval v z) = eval u z := by
  rw [eval_eq hu, eval_eq hv]
  exact (equiv z).property _ _ a e

@[ext]
lemma ext {z z' : ECy X n}
    (h : ∀ (U : Space k) (u : U ⟶ X), PQPChart u → eval u z = eval u z') :
    z = z' := by
  apply equiv.injective
  apply Subtype.ext
  funext U ⟨u, hu⟩
  apply Subtype.ext
  simpa only [eval_eq hu] using h U u hu

lemma exists_eval (c : ∀ {U : Space k} (u : U ⟶ X), PQPChart u → CH U)
    (hc : ∀ ⦃U : Space k⦄ (u : U ⟶ X) (hu), c u hu ∈ grade U n)
    (h : ∀ ⦃U V : Space k⦄ ⦃u : U ⟶ X⦄ ⦃v : V ⟶ X⦄
      (hu : PQPChart u) (hv : PQPChart v) (a : U ⟶ V),
      a ≫ v = u → etPull a (c v hv) = c u hu) :
    ∃ z : ECy X n, ∀ ⦃U : Space k⦄ (u : U ⟶ X) (hu), eval u z = c u hu := by
  refine ⟨equiv.symm ⟨fun _ u => ⟨_, hc u.val u.property⟩, h⟩, ?_⟩
  intro U u hu
  rw [eval_eq hu, LinearEquiv.apply_symm_apply]

/- Choose operations through intended specification. Specifications are
graphs between an input cycle and output cycle below. -/

section
variable {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

def byGraph (R : M → N → Prop) : M →ₗ[ℚ] N :=
  Classical.epsilon fun f => ∀ x, R x (f x)

lemma byGraph_spec (R : M → N → Prop)
    (h : ∀ x, ∃! y, R x y)
    (ha : ∀ ⦃x y x' y'⦄, R x y → R x' y' → R (x+x') (y+y'))
    (hs : ∀ ⦃x y⦄, R x y → ∀ r : ℚ, R (r • x) (r • y)) :
    ∀ x, R x (byGraph R x) := by
  choose f hf hu using h
  exact Classical.epsilon_spec (p := fun f : M →ₗ[ℚ] N => ∀ x, R x (f x)) ⟨{
    toFun := f
    map_add' := fun x x' => (hu _ _ (ha (hf x) (hf x'))).symm
    map_smul' := fun r x => (hu _ _ (hs (hf x) r)).symm
  }, hf⟩

end

def PullGraph (f : Y ⟶ X) (x : ECy X n) (y : ECy Y n) : Prop :=
  ∀ ⦃V : Space k⦄ (v : V ⟶ Y), PQPChart v → eval v y = eval (v ≫ f) x

/-- Étale pullback on étale cycles. -/
def pull (f : Y ⟶ X) : ECy X n →ₗ[ℚ] ECy Y n :=
  byGraph (PullGraph f)

def PushGraph (f : Y ⟶ X) (y : ECy Y n) (x : ECy X n) : Prop :=
  ∀ ⦃U V : Space k⦄ ⦃u : U ⟶ X⦄ ⦃v : V ⟶ Y⦄ ⦃g : V ⟶ U⦄,
    PQPChart u → IsPullback v g f u → eval u x = BM.push g (eval v y)

/-- Proper push on étale cycles; for `PQPProper` morphisms. -/
def push (f : Y ⟶ X) : ECy Y n →ₗ[ℚ] ECy X n :=
  byGraph (PushGraph f)

variable [Biv (Space k)] {f : Y ⟶ X}

def CapGraph {m : ℤ} (α : Op f) (x : ECy X n) (y : ECy Y m) : Prop :=
  ∀ ⦃U V : Space k⦄ [Good U] ⦃u : U ⟶ X⦄ ⦃v : V ⟶ Y⦄ ⦃g : V ⟶ U⦄,
    PQPChart u → ∀ s : IsPullback v g f u, eval v y = α.act s (eval u x)

/-- Apply a bivariant operation (of degree n−m) into top dimension:
assume charted spaces, `PQPRep f`, dimension of `Y` ≤ m. -/
def cap (α : Op f) (m : ℤ) : ECy X n →ₗ[ℚ] ECy Y m :=
  byGraph (CapGraph α)

end ECy
end OAI.NumberTheory.Langlands.AG
