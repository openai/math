module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Leaf.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scene

/-!
# Multiplicity criterion for cluster separation (Ce3)

Directions coincide within each cluster; sheet perturbations are
small through three derivatives; positions almost coincide; a linear
combination of the perturbed covectors almost equals a target direction
different from all cluster directions.

Assuming no blind leaf (projection rank zero), either
* the total spatial fiber multiplicity is at least four, or
* it is at least three and a hyperplane through the target direction
  contains all directions through their multiplicities.

We only need some convenient choice of mixed Legendre chart for each
direction in which to interpret multiplicity. In the hyperplane case we
also parameterize its sky section as a graph over the slope axis in
that chart and get multiplicity of agreement with this graph.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cluster

set_option autoImplicit false

@[expose] public section
noncomputable section

open Leaf Bichar Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise FastInstances

/-- Chart choice for testing multiplicity. The two spatial transverse
axes are `axis` (x, position coordinate) and `axis.rev` (y, represented
by v = slope + c*y). Write (z,x,y) for spatial coordinates. -/
structure Flag where
  face : Face
  axis : Fin 2
  curl : Bool
  m : ℕ
  deriving Inhabited

namespace Flag

variable (f : Flag)

def patch (o : Bool) (a : Hb.Address) : Patch :=
  ⟨f.face, o, .mixed f.axis f.curl, a⟩

def x (s : V 3) : ℝ := ((front f.face).coord s).2 f.axis

def y (s : V 3) : ℝ := ((front f.face).coord s).2 f.axis.rev

def c := Leaf.curl f.curl

def slope (σ p : ℝ) : V 2 :=
  fun i => if i = f.axis then σ else p

abbrev Request := Mat 4 4 × V 4 × ℝ × ℝ

/-- Hyperplane equation, frozen at the target metric and y-coordinate.
Given (metric, normal to hyperplane, y, v), solve for σ = x-slope. -/
def echo (r : Request) (σ : ℝ) : ℝ :=
  let p := r.2.2.2 - f.c * r.2.2.1
  wav r.1 ((front f.face).ofChart (0, f.slope σ p)).2 ⬝ᵥ r.2.1

/-- Parameterize a local branch by a rational seed. -/
def solve (seed : ℚ) (r : Request) : ℝ :=
  Classical.epsilon fun σ => f.echo r σ = 0 ∧
    ∀ t, f.echo r t = 0 → dist σ seed ≤ dist t seed

/-- At least the given multiplicity (derivatives 1 through m-1 of
the projected y-position vanish). -/
structure Rules (p : Patch) (b : Book) : Prop where
  lower : 1 ≤ f.m
  upper : f.m ≤ 4
  simple : b.Regular p.center → f.m = 1
  fits : p.Fits b
  order (k : ℕ) (lo : 1 ≤ k) (hi : k < f.m) :
    iteratedFDeriv ℝ (k+1) (p.leaf b) (p.root b) (fun _ => (0, 1)) = 0

/-- Direction lies on a hyperplane and x-slope agrees with the
sky cut out by this plane, through the multiplicity. -/
def Glints (p : Patch) (b : Book) (G : Mat 4 4) (n : V 4) (s : V 3) : Prop :=
  wav G (b.dir p.center).2 ⬝ᵥ n = 0 ∧
  ∃ seed : ℚ, ContDiffAt ℝ 8 (f.solve seed) (G, n, f.y s, (p.root b).2) ∧
    ∀ k : ℕ, k < f.m →
      iteratedFDeriv ℝ (k+1) (p.leaf b) (p.root b) (Fin.snoc (fun _ => (0, 1)) (1, 0)) =
        iteratedFDeriv ℝ k (fun v => f.solve seed (G, n, f.y s, v)) (p.root b).2
          (fun _ => 1)

end Flag

/-- One distinct shot (represented in a book chart). -/
structure Rep where
  x : Shot
  b : Book
  central : Bool

def Rep.patch (r : Rep) (f : Flag) : Patch :=
  f.patch r.central r.x.a

def Rep.dir (r : Rep) : Phase :=
  r.b.dir r.x.a

/-- Smooth valid chart for this sheet. -/
structure Rep.Cards (r : Rep) (d : Scene) (t : ℝ) (q : Phase) : Prop where
  time : r.x.time = t
  pos : r.dir.1 = q.1
  unit : rad r.dir.2 = 1
  ne : r.dir ≠ q
  good : r.b.Good r.x.a
  peels : r.central = false → r.b.Peeled r.x.a
  laws : r.b.Laws 10
  regular : ¬ r.b.Blind r.x.a
  film : ∀ᶠ w in 𝓝 r.x.wing, let e := r.b.dir ⟨r.x.a.i, t, w⟩
    d.film r.x w = (e.1, cov d.g t e)

class ClusterAPI : Prop where
  flags
    {d : Scene} {t : ℝ} {q : Phase} {I : Finset ℕ} {x : ℕ → Shot}
    {ι : Type} [Fintype ι] (r : ι → Rep)
    (hne : I.Nonempty) (card : I.card ≤ 4) (unit : rad q.2 = 1)
    (cover : ∀ i ∈ I, ∃ j, (r j).x = x i)
    (inj : Function.Injective (fun j => (r j).dir))
    (slice : Sliced (d.g (tx t q.1)))
    (cd : ContDiffAt ℝ 3 d.g (tx t q.1))
    (cards : ∀ j, (r j).Cards d t q)
    (failure : ¬ d.Separated t q I x) :
    ∃ f : ι → Flag, (∀ j, (f j).Rules ((r j).patch (f j)) (r j).b) ∧
      (4 ≤ ∑ j, (f j).m ∨ ((∑ j, (f j).m) = 3 ∧
        ∃ n : V 4, (∃ i, n i = 1) ∧ cov d.g t q ⬝ᵥ n = 0 ∧
          ∀ j, (f j).Glints ((r j).patch (f j)) (r j).b (d.g (tx t q.1)) n q.1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Cluster
