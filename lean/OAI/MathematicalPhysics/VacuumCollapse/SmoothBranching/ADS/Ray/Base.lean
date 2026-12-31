module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderPiece
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Ray and null sheet markers in the propagation to the wall

Cf. ADd3, ADe2–3, ADl1 and ADl3. These markers track

* individual rays (from the launch disk),
* an immersed null sheet (from the section of the horizon).

At spacelike seams in this construction a collar is identified. Markers
propagate between seams; a *latch* describes their footprint on a seam.
For rays, we record the direction by its dual momentum on the seam, up to
positive scaling. For the sheet it suffices to give its section (together
with a sign of propagation). The concatenation then uses uniqueness of
null geodesics, and does not require global injectivity of the sheet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix

/-- Seam chart: fixed time `s`, retarded time measured in units of `μ`. -/
def seam (s μ : ℝ) (x : cyl) : V 4 := tx s ((s - μ * x.1) • x.2.1)

/-- Chart on bottom: minus radial coordinate for retarded time. -/
def shell (x : cyl) : V 3 := (-x.1) • x.2.1

variable {M : Mfd 4} (W : Wall M) (K : Set M)

/-- The chart `a` is spacelike and physical at `x`. -/
structure Space (a : cyl → M) (x : cyl) : Prop where
  cd : CdAt cyl M 1 a x
  posDef : (W.h.first cyl a x).PosDef
  phys : 0 < W.Ω (a x)

/-! ## Ray markers -/

/-- Future, nonzero null tangent. -/
def Light (p : Tangent M) : Prop :=
  W.h.IsCausal p ∧ W.h.normSq p = 0 ∧ p.vec ≠ 0

/-- A ray from a given start `p`, up to a positive multiple of `q`. -/
def Link (p q : Tangent M) : Prop :=
  Light W p ∧
  ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → Tangent M,
    W.h.GeoOn γ (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, (γ t).base ∈ K) ∧
    (∀ t ∈ Ico 0 T, 0 < W.Ω (γ t).base) ∧
    γ 0 = p ∧
    (γ T).base = q.base ∧ ∃ c : ℝ, 0 < c ∧ (γ T).vec = c • q.vec

/-- At a seam we give a position in its cylinder and the angular
part of a momentum normalized to have retarded time component one.
Angular momenta use Cartesian representatives; normal component is immaterial. -/
abbrev Stamp := cyl × V 3

/-- The ray marker at the chart `a` manifests the stamp `z`. We use the
future-nondecreasing null conormal, i.e. lower with a minus sign. -/
structure Latch (a : cyl → M) (z : Stamp) (p : Tangent M) : Prop where
  space : Space W a z.1
  base : p.base = a z.1
  momentum : ∃ c : ℝ, 0 < c ∧ ∀ v : V 3,
    bil (W.h.mat p.base) p.vec (jac cyl M a z.1 *ᵥ v) =
      -(c * (tx 1 z.2 ⬝ᵥ (jac cyl (flat 4) cylMap z.1 *ᵥ v)))

/-- The rays with given stamps land at the next seam. -/
def Across (a : cyl → M) (X : Set Stamp) (b : cyl → M) (Y : Set Stamp) : Prop :=
  ∀ z ∈ X, ∃ p q, Latch W a z p ∧ Link W K p q ∧ ∃ z' ∈ Y, Latch W b z' q

/-- All rays from a compact disk reach the seam. -/
def Feed (e : V 3 → M) (B : Set (V 3)) (a : cyl → M) (X : Set Stamp) : Prop :=
  MapsTo e B K ∧
  ∀ p : Tangent M, p.base ∈ e '' B → Light W p → ∃ q, Link W K p q ∧ ∃ z ∈ X, Latch W a z q

/-- A ray endpoint at the wall, transverse. -/
def Hit (A : Set cyl) (p : Tangent M) : Prop :=
  W.Ω p.base = 0 ∧ ((jac M line W.Ω p.base) *ᵥ p.vec) 0 < 0 ∧ W.mark p.base ∈ A

/-- The rays with given stamps land on a region of the wall. -/
def Shine (a : cyl → M) (X : Set Stamp) (A : Set cyl) : Prop :=
  ∀ z ∈ X, ∃ p q, Latch W a z p ∧ Link W K p q ∧ Hit W A q

/-- All rays from a compact disk land on a region of the wall. -/
def Lit (e : V 3 → M) (B : Set (V 3)) (A : Set cyl) : Prop :=
  MapsTo e B K ∧
  ∀ p : Tangent M, p.base ∈ e '' B → Light W p → ∃ q, Link W K p q ∧ Hit W A q

/-- Bounds on the stamps: a retarded time window and an angular momentum cap. -/
def cap (r C : ℝ) : Set Stamp := {z | |z.1.1| ≤ r ∧ ‖z.2‖ ≤ C}

/-- Strip of the wall; here for measurements at past wall
times within `μ*r` of `o`, after the marking change by `β`. -/
def strip (β : cyl → cyl) (o : sph 2 → ℝ) (μ r : ℝ) : Set cyl :=
  {x | |(β x).1 - o (β x).2| ≤ μ * r}

/-- Inclusion in a seam (the splice requires such inclusion at stamps). -/
def OnSeam (s μ : ℝ) (X : Set Stamp) (S : Set (V 4)) : Prop :=
  ∀ z ∈ X, seam s μ z.1 ∈ S

/-! ## Sheet markers -/

/-- Velocity of a chart line in a cylinder. -/
def dot (F : cyl → M) (x : cyl) : V 4 :=
  jac cyl M F x *ᵥ Pi.single 0 1

/-- Immersed sheet with future null ruling. -/
structure Sheet (k : ℕ∞ω) (F : cyl → M) : Prop where
  maps : ∀ x : cyl, x.1 ∈ Icc 0 1 → F x ∈ K
  phys : ∀ x : cyl, x.1 ∈ Ico 0 1 → 0 < W.Ω (F x)
  cd : ∀ x : cyl, x.1 ∈ Icc 0 1 → CdAt cyl M k F x
  immersion : ∀ x : cyl, x.1 ∈ Icc 0 1 →
    Function.Injective (fun v => jac cyl M F x *ᵥ v)

  ruled : ∀ x : cyl, x.1 ∈ Icc 0 1 →
    W.h.causal (F x) (dot F x) ∧
    ∀ v, bil (W.h.mat (F x)) (dot F x) (jac cyl M F x *ᵥ v) = 0
  /-- Null even through a physical edge of the sheet; no condition beyond the wall. -/
  germ : ∀ x : cyl, x.1 ∈ Icc 0 1 → 0 < W.Ω (F x) →
    ∀ᶠ y in 𝓝 x, ∀ v, bil (W.h.mat (F y)) (dot F y) (jac cyl M F y *ᵥ v) = 0

/-- Latching at the cut in a spacelike seam. Angular relabeling `f` and a
sign of the propagation relative to the seam retarded time. -/
structure Cut (F : cyl → M) (t : ℝ) (f : sph 2 → sph 2)
    (a : cyl → M) (d : sph 2 → ℝ) : Prop where
  cd : Cd (sph 2) line 1 d
  space : ∀ x, Space W a (d x, x)
  eqn : ∀ x, F (t, x) = a (d (f x), f x)
  sign : ∀ x, bil (W.h.mat (F (t, x))) (dot F (t, x)) (dot a (d (f x), f x)) < 0

/-- Immersed sheet from cut to cut. -/
def Sail (k : ℕ∞ω) (a : cyl → M) (d : sph 2 → ℝ)
    (a' : cyl → M) (d' : sph 2 → ℝ) : Prop :=
  ∃ F, Sheet W K k F ∧ Cut W F 0 id a d ∧
    ∃ f, Cd (sph 2) (sph 2) k f ∧ Function.Surjective f ∧ Cut W F 1 f a' d'

/-- Final transverse arrival on a wall cut, read in marking `β`. -/
structure Dock (F : cyl → M) (β : cyl → cyl) (δ : sph 2 → ℝ) : Prop where
  face : ∀ x, W.Ω (F (1, x)) = 0
  sign : ∀ x, (jac M line W.Ω (F (1, x)) *ᵥ dot F (1, x)) 0 < 0
  cut : Set.range (fun x => β (W.mark (F (1, x)))) = Set.range fun x => ((δ x, x) : cyl)

/-- Immersed sheet from cut to wall. -/
def Land (k : ℕ∞ω) (a : cyl → M) (d : sph 2 → ℝ)
    (β : cyl → cyl) (δ : sph 2 → ℝ) : Prop :=
  ∃ F, Sheet W K k F ∧ Cut W F 0 id a d ∧ Dock W F β δ

/-- Inclusion in a seam for a cut. -/
def OnCut (s μ : ℝ) (d : sph 2 → ℝ) (S : Set (V 4)) : Prop :=
  ∀ x, seam s μ (d x, x) ∈ S

open Ultra

/-- Convergence of moving cuts on seams, up to a given order. -/
def CutTends (k : ℕ) (cut : Hy (sph 2 → ℝ)) (d : sph 2 → ℝ) : Prop :=
  ∀ x : V 3, x ≠ 0 → TendsCAt k uf (fun i => @cut i ∘ sph.toSph) (d ∘ sph.toSph) x

lemma CutTends.of_le {k j : ℕ} {cut : Hy (sph 2 → ℝ)} {d : sph 2 → ℝ}
    (h : CutTends k cut d) (hj : j ≤ k) : CutTends j cut d :=
  fun x hx => (h x hx).of_le (by exact_mod_cast hj)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray
