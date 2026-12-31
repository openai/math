module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Ray propagation with a small Hamiltonian

Along the long leg and through the layers we use charts in which an
outgoing root of the null equation tends to zero with all needed
derivatives. This file is the interface for the argument propagating

* individual rays with controlled momenta, and
* an entire immersed null hypersurface from an incoming cut.

Cf. ADe, ADl1–4. The chart's longitudinal parameter ranges over
`[0,1]`. No uniform extension assumptions at the endpoints; we ask
for differentiability through each endpoint, with estimates just on
the closed interval.

The transverse variables `y` are Cartesian: for retarded time `u`,
offset `b` and direction `θ` we set `y = (u + b) θ`. We test momenta
with (in the limit) positive radial component. Only a neighborhood
of each limiting label matters. No global injectivity required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Hamilton

open Set Filter
open scoped Topology ContDiff Matrix

open Ultra

/-- Chart of the propagation region. -/
structure Chart where
  W : Wall (flat 4)
  K : Set (V 4)
  Φ : V 4 → V 4
  α : cyl → V 4
  β : cyl → V 4

/-- Cartesian transverse variable. -/
def y (b : ℝ) (z : cyl) : V 3 := (z.1 + b) • z.2.1

/-- Null quadratic, coefficients in longitudinal time. -/
structure Quad where
  a : ℝ
  d : ℝ
  c : ℝ

namespace Quad

def disc (q : Quad) := q.d ^ 2 - q.a * q.c

def Good (q : Quad) : Prop := q.d < 0 ∧ 0 < q.disc

/-- Negative of a root of `a x² + 2 d x + c`. -/
def root (q : Quad) := -q.c / (-q.d + Real.sqrt q.disc)

end Quad

/-- Time and transverse phase variables. -/
abbrev Param := ℝ × V 3 × V 3

namespace Chart

variable (C : Chart)

/-- Conformal metric pulled back to the chart. -/
def g := C.W.h.pullback (flat 4) C.Φ

def quad (z : Param) : Quad :=
  let A := (C.g.mat (tx z.1 z.2.1))⁻¹
  let e := tx (1 : ℝ) (0 : V 3)
  let p := tx (0 : ℝ) z.2.2
  ⟨bil A e e, bil A e p, bil A p p⟩

/-- Hamiltonian for rays in this chart: `(-H,p)` is null. -/
def H (z : Param) : ℝ := (C.quad z).root

def temporal (x : V 4) : Prop := (C.g.cone x).temporal (tx 1 0)

/-- Chart conditions at one label. -/
structure Span (k : ℕ) (b : ℝ) (z : cyl) : Prop where
  start : C.α z = C.Φ (tx 0 (y b z))
  finish : C.β z = C.Φ (tx 1 (y b z))
  forward : C.temporal (tx 0 (y b z))
  mem : ∀ t ∈ Icc 0 1, C.Φ (tx t (y b z)) ∈ C.K
  phys : ∀ t ∈ Ico 0 1, 0 < C.W.Ω (C.Φ (tx t (y b z)))
  cd : ∀ t ∈ Icc 0 1, ContDiffAt ℝ k C.Φ (tx t (y b z))
  det : ∀ t ∈ Icc 0 1, (jac (flat 4) (flat 4) C.Φ (tx t (y b z))).det ≠ 0

end Chart

/-- Good root, Hamiltonian tends to zero through order `k` at the given point. -/
structure Tiny (C : Hy Chart) (k : ℕ) (x : Hy Param) : Prop where
  good : Ev (C.quad x).Good
  cd : Ev (ContDiffAt ℝ k C.H x)
  near : Near (𝓝 0) (jnorm k C.H x)

/-- Propagation hypotheses near each desired limiting label in `D`. -/
structure Passable (C : Hy Chart) (k : ℕ) (b : ℝ) (D : Set cyl) : Prop where
  low : 2 ≤ k
  around : Ev (∃ j, C.W.Around j C.K)
  pos : ∀ z ∈ D, 0 < z.1 + b
  span : ∀ z₀ ∈ D, ∀ z : Hy cyl, Near (𝓝 z₀) z → Ev (C.Span k b z)
  tiny : ∀ z₀ ∈ D, ∀ z : Hy cyl, Near (𝓝 z₀) z →
    ∀ p₀ : V 3, 0 < z₀.2.1 ⬝ᵥ p₀ → ∀ p : Hy (V 3), Near (𝓝 p₀) p →
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → Tiny C (k + 2) (t, y b z, p)

/-! ## Conclusions -/

/-- Far end on a spacelike seam. -/
def Through (C : Hy Chart) (b : ℝ) (D : Set cyl) : Prop :=
  ∀ z₀ ∈ D, ∀ z : Hy cyl, Near (𝓝 z₀) z →
    Ev (C.temporal (tx 1 (y b z)) ∧ 0 < C.W.Ω (C.β z))

/-- Far end on the wall. -/
def Face (C : Hy Chart) (D : Set cyl) : Prop :=
  ∀ z₀ ∈ D, ∀ z : Hy cyl, Near (𝓝 z₀) z → Ev (C.W.Ω (C.β z) = 0)

/-- Sail to a cut on the wall, described in the chart's labeling. -/
def Chart.Arrival (C : Chart) (k : ℕ) (d e : sph 2 → ℝ) : Prop :=
  ∃ F, Sheet C.W C.K k F ∧ Cut C.W F 0 id C.α d ∧
    (∀ x, C.W.Ω (F (1, x)) = 0 ∧
      (jac (flat 4) line C.W.Ω (F (1, x)) *ᵥ dot F (1, x)) 0 < 0) ∧
    range (fun x => F (1, x)) = range (fun x => C.β (e x, x))

class API : Prop where
  stamp {C : Hy Chart} {k b D} (h : Passable C k b D) (e : Through C b D)
      (s₀ : Stamp) (hs₀ : s₀.1 ∈ D) (s : Hy Stamp) (hs : Near (𝓝 s₀) s) :
    ∃ s' : Hy Stamp, Near (𝓝 s₀) s' ∧
      Ev (∃ p q, Latch C.W C.α s p ∧ Link C.W C.K p q ∧ Latch C.W C.β s' q)
  stamp_face {C : Hy Chart} {k b D} (h : Passable C k b D) (e : Face C D)
      (s₀ : Stamp) (hs₀ : s₀.1 ∈ D) (s : Hy Stamp) (hs : Near (𝓝 s₀) s) :
    ∃ z : Hy cyl, Near (𝓝 s₀.1) z ∧
      Ev (∃ p q, Latch C.W C.α s p ∧ Link C.W C.K p q ∧
        q.base = C.β z ∧ Hit C.W univ q)
  sail {C : Hy Chart} {k b D} (h : Passable C k b D) (e : Through C b D)
      (f : sph 2 → ℝ) (d : Hy (sph 2 → ℝ))
      (hf : ∀ x, (f x, x) ∈ D) (hd : CutTends (k + 1) d f) :
    ∃ d' : Hy (sph 2 → ℝ), CutTends k d' f ∧ Ev (Sail C.W C.K k C.α d C.β d')
  arrival {C : Hy Chart} {k b D} (h : Passable C k b D) (e : Face C D)
      (f : sph 2 → ℝ) (d : Hy (sph 2 → ℝ))
      (hf : ∀ x, (f x, x) ∈ D) (hd : CutTends (k + 1) d f) :
    ∃ d' : Hy (sph 2 → ℝ), CutTends k d' f ∧ Ev (C.Arrival k d d')

  /-- Pointwise certificate: normalize the quadratic (and possibly
    the unknown) on a germ. Bounded jets to the requested order,
    negative limit of `d`, small jets of the constant term. -/
  tiny {C : Hy Chart} {k : ℕ} {x : Hy Param}
      (σ a d c : Hy (Param → ℝ))
      (he : Ev (∀ᶠ u in 𝓝 x, 0 < σ u ∧ ∃ L : ℝ, 0 < L ∧
        σ u * (C.quad u).a = L * a u ∧
        (C.quad u).d = L * d u ∧
        (C.quad u).c = σ u * L * c u))
      (hs : JetAt .base k 1 σ x)
      (ha : JetAt .base k 1 a x)
      (hd : JetAt .base k 1 d x)
      (neg : ∃ l : ℝ, l < 0 ∧ Near (𝓝 l) (d x))
      (hc : Ev (ContDiffAt ℝ k c x))
      (hc' : Near (𝓝 0) (jnorm k c x)) : Tiny C k x

namespace Passable
export API (stamp stamp_face sail arrival)
end Passable

end Hamilton
end

open Filter Ultra
open scoped Topology

lemma CutTends.eval_near {k : ℕ} {f : sph 2 → ℝ} {d : Hy (sph 2 → ℝ)}
    (h : CutTends k d f) {x : Hy (sph 2)} {x₀ : sph 2}
    (hx : Near (𝓝 x₀) x) : Near (𝓝 (f x₀)) (d x) := by
  have tx : Tendsto (fun i => sph.incl (@x i)) uf (𝓝 (sph.incl x₀)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx
  unfold Near
  simpa only [Function.comp_def, id_eq, sph.toSph_incl] using
    (h _ (sph.incl_ne_zero x₀)).tendsto.comp (tendsto_id.prodMk tx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray
