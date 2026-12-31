module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.Functor

/-!
# Top-dimensional étale cycles

On an optionally nonseparated charted space, étale cycles in the top
dimension are exactly arbitrary ℚ-valued functions
on the finite set of generic points in that dimension. Again the
normalization is noncanonical up to a **positive** scalar at each point.

`ChartTopAPI`: top-cycle input on perfect-QP schemes;
`ECyAPI`: conclusion on charted spaces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k} {n : ℤ}

namespace ECy

/-- Lift a point to a chart. -/
structure Lift (x : X.Pt) where
  U : Space k
  u : U ⟶ X
  chart : PQPChart u
  p : U.Pt
  eqn : ptMap u p = x

lemma nonempty_lift (hx : Charted X) (x : X.Pt) : Nonempty (Lift x) := by
  obtain ⟨U, u, cu, h⟩ := hx.atlas
  obtain ⟨p, hp⟩ := h x
  exact ⟨U, u, cu, p, hp⟩

variable [BM (Space k)] [ChartChow k]

open scoped Classical in
/-- Coefficient at a point, via an arbitrary fixed lift to a chart.
Only for points of dimension n in a space of dimension ≤ n. -/
def coeff (x : X.Pt) : ECy X n →ₗ[ℚ] ℚ :=
  if h : Nonempty (Lift x) then (topCoeff _ h.some.p).comp (eval h.some.u) else 0

/-- Effective cycle. -/
def Effective (z : ECy X n) : Prop :=
  ∀ x, HasDim x n → 0 ≤ coeff x z

/-- Positive on every component of dimension n. -/
def Positive (z : ECy X n) : Prop :=
  ∀ x, HasDim x n → 0 < coeff x z

end ECy

variable (k) [BM (Space k)] [Biv (Space k)] [ChartChow k]

/-- Chow-theoretic input for étale cycles, part II. -/
class ChartTopAPI : Prop extends ChartChowAPI k where
  ext {X : Space k} (hx : PerfectQP X) {n} (hd : DimLE X n)
    {c d : CH X} (hc : c ∈ grade X n) (hd' : d ∈ grade X n)
    (h : ∀ x, HasDim x n → topCoeff X x c = topCoeff X x d) : c = d
  exists_coeff {X : Space k} (hx : PerfectQP X) {n} (hd : DimLE X n) (a : X.Pt → ℚ) :
    ∃ c ∈ grade X n, ∀ x, HasDim x n → topCoeff X x c = a x
  coeff_etPull {X Y : Space k} (hx : PerfectQP X) (hy : PerfectQP Y)
    {f : X ⟶ Y} (hf : Etale f) {n} (hd : DimLE Y n) (x : X.Pt) (h : HasDim x n) :
    ∃ r : ℚ, 0 < r ∧ ∀ c ∈ grade Y n,
      topCoeff X x (etPull f c) = r * topCoeff Y (ptMap f x) c
  coeff_push {X Y : Space k} (hx : PerfectQP X) (hy : PerfectQP Y) {n}
    (hxd : DimLE X n) (hyd : DimLE Y n) {f : X ⟶ Y} (hf : PQPProper f)
    (y : Y.Pt) (h : HasDim y n) (s : Finset X.Pt) (hs : ∀ x, x ∈ s ↔ ptMap f x = y) :
    ∃ r : X.Pt → ℚ, (∀ x ∈ s, 0 < r x) ∧ ∀ c ∈ grade X n,
      topCoeff Y y (BM.push f c) = ∑ x ∈ s, r x * topCoeff X x c

open ECy

/-- Top cycles on charted spaces, core interface. -/
class ECyAPI : Prop extends ChartTopAPI k where
  coeff_eval {X U : Space k} (hx : Charted X) {n} (hd : DimLE X n)
    {u : U ⟶ X} (hu : PQPChart u) (p : U.Pt) (hp : HasDim p n) :
    ∃ r : ℚ, 0 < r ∧ ∀ z : ECy X n,
      topCoeff U p (eval u z) = r * coeff (ptMap u p) z
  exists_profile {X : Space k} (hx : Charted X) {n} (hd : DimLE X n) (a : X.Pt → ℚ) :
    ∃ z : ECy X n, ∀ x, HasDim x n → coeff x z = a x

alias topCoeff_ext := ChartTopAPI.ext
alias exists_topCoeff := ChartTopAPI.exists_coeff
alias topCoeff_etPull := ChartTopAPI.coeff_etPull
alias topCoeff_push := ChartTopAPI.coeff_push

namespace ECy
alias coeff_eval := ECyAPI.coeff_eval
alias exists_coeff := ECyAPI.exists_profile
end ECy

end OAI.NumberTheory.Langlands.AG
