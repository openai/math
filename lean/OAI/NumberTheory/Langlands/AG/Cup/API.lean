module

public import OAI.NumberTheory.Langlands.AG.Cup.Degree
public import OAI.NumberTheory.Langlands.AG.Cup.Port

/-!
# Intersection product

Main interface. For a mass assignment `μ : Degree G d` as in
`AG.Cup.Degree`, an equivariant space X (stage over O by f),
a list of real equivariant line classes, and étale cycle z:

`μ.cup.app H f ls z : ℝ`.

* Always linear in z, symmetric multilinear in the list.
* Use assuming `μ.Valid`, on a stage (`Stage G H f`) of
  dimension ≤ n, in cycle degree n, with n = d + ls.length.
* Laws via `[Cup.API k]`. For classes in `port`, we have positive
  intersections for weak classes and effective cycles, compatibility
  with proper push, and a divisor cut formula when the first input
  class is given by a line with invariant section whose zero set has
  dimension < n.
* Vertical symmetry law: for sections on a larger ambient space
  cutting the stage, or cutting inside it, cutting with the first and
  counting the restricted class of the second gives the same as vice
  versa.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ}

/-- Multilinear intersections without laws. -/
structure Values (O : Space k) where
  app {X : Space k} {n : ℤ} (H : GD X) (f : X ⟶ O) (ls : List H.lineR) :
    ECy X n →ₗ[ℚ] ℝ
  perm {X : Space k} {n : ℤ} {H : GD X} (f : X ⟶ O)
    {ls ls' : List H.lineR} (h : ls.Perm ls') (z : ECy X n) :
    app H f ls z = app H f ls' z
  add {X : Space k} {n : ℤ} {H : GD X} (f : X ⟶ O)
    (ls : List H.lineR) (x y : H.lineR) (z : ECy X n) :
    app H f ((x + y) :: ls) z = app H f (x :: ls) z + app H f (y :: ls) z
  smul {X : Space k} {n : ℤ} {H : GD X} (f : X ⟶ O)
    (ls : List H.lineR) (r : ℝ) (x : H.lineR) (z : ECy X n) :
    app H f ((r • x) :: ls) z = r • app H f (x :: ls) z

instance : Nonempty (Values O) :=
  ⟨{ app := fun _ _ _ => 0
     perm := by intros; rfl
     add := by intros; simp
     smul := by intros; simp }⟩

omit [Biv (Space k)] [Orientation k] in
lemma Values.zero (v : Values O) (f : X ⟶ O) (ls : List H.lineR)
    (z : ECy X n) : v.app H f (0 :: ls) z = 0 := by
  simpa using v.smul f ls 0 0 z

/-- Covariance (projection formula) and positivity. -/
structure Covariant (G : GD O) (v : Values O) : Prop where
  push {X Y : Space k} {f : X ⟶ O} {g : Y ⟶ X} {H : GD X} {I : GD Y} {n : ℤ}
    (hx : Stage G H f) (hxd : DimLE X n) (hy : Charted Y) (hyd : DimLE Y n)
    (hg : PQPProper g) (F : Map I H g) (hF : Cart F)
    {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H) (z : ECy Y n) :
    v.app H f ls (ECy.push g z) = v.app I (g ≫ f) (ls.map (linePull F)) z
  nonneg {X : Space k} {f : X ⟶ O} {H : GD X} {n : ℤ}
    (hx : Stage G H f) (hxd : DimLE X n)
    {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H)
    (hw : ∀ x ∈ ls, x ∈ H.weak)
    {z : ECy X n} (hz : z.Effective) : 0 ≤ v.app H f ls z

/-- Symmetry law for vertical divisors: `T` has dense complement to a stage `X`,
two sections with zeros inside `X` are given, their line classes restrict into
the port subspace there. Then cutting into `X` by the first and using the
other as a line class is symmetric. -/
structure Swap (G : GD O) (v : Values O) : Prop where
  vertical {X T : Space k} {H : GD X} {J : GD T} {f : X ⟶ O} {i : X ⟶ T} {m n : ℤ}
    (hx : Stage G H f) (hxd : DimLE X n)
    (ht : Charted T) (htd : DimLE T m) (hm : m = n+1) (ha : J.Airy)
    (hi : ClosedImm i) (hd : Dense (Set.range (ptMap i))ᶜ) (F : Map H J i)
    (D E : Stroke J) (hD : D.zeros ⊆ Set.range (ptMap i))
    (hE : E.zeros ⊆ Set.range (ptMap i))
    (hpD : linePull F D.cl ∈ port H) (hpE : linePull F E.cl ∈ port H)
    {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H) (z : ECy T m) :
    v.app H f (linePull F E.cl :: ls) (ECy.cap (eulerAt D.s i) n z) =
    v.app H f (linePull F D.cl :: ls) (ECy.cap (eulerAt E.s i) n z)

/-- Normalization in length zero. -/
structure Normalized (μ : Degree G d) (v : Values O) : Prop where
  mass {X : Space k} {f : X ⟶ O} {H : GD X}
    (hx : Stage G H f) (hxd : DimLE X d) (hc : ClosedImm f)
    (z : ECy X d) : v.app H f [] z = μ.mass f z
  off {X : Space k} {f : X ⟶ O} {H : GD X} {n : ℤ}
    (hne : n ≠ d) (z : ECy X n) : v.app H f [] z = 0

/-- Proper cut formula, from one family to the next. -/
structure Cuts (G : GD O) (v w : Values O) : Prop where
  cut {X Y : Space k} {H : GD X} {I : GD Y} {f : X ⟶ O} {j : Y ⟶ X} {m n : ℤ}
    (hx : Stage G H f) (hxd : DimLE X m)
    (hy : Charted Y) (hyd : DimLE Y n) (hm : m = n+1)
    (hj : ClosedImm j) (F : Map I H j) (hF : Cart F)
    (D : Stroke H) (hD : D.zeros ⊆ Set.range (ptMap j)) (hp : D.cl ∈ port H)
    {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H) (z : ECy X m) :
    v.app H f (D.cl :: ls) z =
    w.app I (j ≫ f) (ls.map (linePull F)) (ECy.cap (eulerAt D.s j) n z)

/-- Package of laws of intersection. -/
structure Laws (μ : Degree G d) (v : Values O) : Prop
    extends Covariant G v, Swap G v, Normalized μ v, Cuts G v v

/-- Interface: existence of intersection. -/
class API (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] :
    Prop where
  exists_laws {O : Space k} {G : GD O} {d} (μ : Degree G d) (h : μ.Valid) :
    ∃ v, Laws μ v

/-- The simultaneous family of intersections. -/
def Degree.cup (μ : Degree G d) : Values O :=
  Classical.epsilon (Laws μ)

/-- Laws of the chosen intersection functional.

Assume `[Cup.API k]` and `h : μ.Valid` where `μ : Degree G d`.
* `μ.cup.app H f ls z` is the intersection against cycle `z`.
* Use `μ.cup.perm`, `.add`, `.smul` unconditionally.
* Use `h.laws.push`, `.nonneg`, `.mass`, `.cut`, `.vertical`.
-/
lemma Degree.Valid.laws [API k] {μ : Degree G d} (h : μ.Valid) :
    Laws μ μ.cup :=
  Classical.epsilon_spec (API.exists_laws μ h)

end Cup
end OAI.NumberTheory.Langlands.AG
