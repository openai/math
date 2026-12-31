module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core

/-!
# Bare vertices

Symmetric multilinear Taylor expansion of the contravariant Einstein density.
Background needn't satisfy the equation. We supply raw matrix jets without
demanding integrability. The volume **at degree zero** is supplied separately
(we don't need its square to match the determinant). Cf. the vertex usage in
Geons F4 / ADS demit. The series constructions use the same conventions as
the B formal solver.

Purpose of this interface: allow induction, phase twists, Fourier expansions
and dynamical tree reductions, all directly on *positive* degree inputs, with
the frozen local algebra kept in one box. The box obeys a simple power count,
including price cost linear in valence (important for operations on very
high degree, some of which can be derivatives, some input insertions, etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section
variable {σ : Type} [Finite σ]

open scoped Classical in
/-- Ordered splittings into positive multiindices. -/
def splits (d : MI σ) (n : ℕ) : Finset (Fin n → MI σ) :=
  (Fintype.piFinset fun _ => d.box).filter fun u => (∑ i, u i) = d ∧ ∀ i, u i ≠ 0

@[simp]
theorem mem_splits {d : MI σ} {n : ℕ} {u : Fin n → MI σ} :
    u ∈ splits d n ↔ (∑ i, u i) = d ∧ ∀ i, u i ≠ 0 := by
  classical
  rw [splits, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨rfl, _⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [MI.mem_box]
  exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ _)
end

section
variable [Zoom] {σ : Type} [Finite σ]

abbrev Jet := KM × (Fin 4 → KM) × (Fin 4 → Fin 4 → KM)

/-- Formal density. -/
def density (Λ vol0 : KC) (g : Series σ Jet) : Series σ KM :=
  let m := Series.unmat (g.map Prod.fst)
  let di := Series.C (g 0).1.det⁻¹
  Series.mat <|
    EE.density (Series.C Λ) (Series.volM (Series.C EE.half) di (Series.C vol0) m)
      m (Series.invM di m)
      (fun i => Series.unmat (g.map (·.2.1 i)))
      (fun i j => Series.unmat (g.map (·.2.2 i j)))

def linear (Λ vol0 : KC) (g h : Jet) : KM :=
  EE.linDensity Λ vol0 g.1 g.1⁻¹ g.2.1 g.2.2 h.1 h.2.1 h.2.2

/-- For use only at positive degree. -/
def nonlin (Λ vol0 : KC) (g : Series σ Jet) (d : MI σ) : KM :=
  density Λ vol0 g d - linear Λ vol0 (g 0) (g d)

/-- Symmetric Taylor coefficient, with the factorial division. -/
def vertex (Λ vol0 : KC) (g : Jet) {n : ℕ} (h : Fin n → Jet) : KM :=
  (n.factorial : KC)⁻¹ •
    density Λ vol0
      (Series.single 0 g + ∑ i, Series.single (MI.basis i) (h i))
      (fun _ => 1)

/-- Power count for a jet, charging a derivative fee `p`. -/
structure Count (p r : ℝ) (h : Jet) : Prop where
  zero : Price r h.1
  one : Price (r - p) h.2.1
  two : Price (r - 2 * p) h.2.2

/-- Background estimates. The only background quantities are the jet,
volume, inverse and cosmological term. -/
structure Ground (fee p : ℝ) (Λ vol0 : KC) (g : Jet) : Prop where
  nonneg : 0 ≤ fee
  metric : EE.IsMetric g.1
  cosmo : Price (-fee - 2 * p) Λ
  vol : Price (-fee) vol0
  jet : Count p (-fee) g
  inv : Price (-fee) g.1⁻¹

end

/-- Bare vertex laws. -/
class Theory : Prop where
  expansion [Zoom] {σ : Type} [Finite σ] (Λ vol0 : KC) {g : Series σ Jet}
    (hg : EE.IsMetric (g 0).1) {d : MI σ} (hd : d ≠ 0) :
    nonlin Λ vol0 g d =
      ∑ n ∈ Finset.Icc 2 d.size, ∑ u ∈ splits d n, vertex Λ vol0 (g 0) (fun i => g (u i))

  vertex_one [Zoom] (Λ vol0 : KC) {g : Jet} (hg : EE.IsMetric g.1) (h : Fin 1 → Jet) :
    vertex Λ vol0 g h = linear Λ vol0 g (h 0)

  vertex_add [Zoom] (Λ vol0 : KC) {g : Jet} (hg : EE.IsMetric g.1)
    {n : ℕ} [DecidableEq (Fin n)] (h : Fin n → Jet) (i : Fin n) (x y : Jet) :
    vertex Λ vol0 g (Function.update h i (x + y)) =
      vertex Λ vol0 g (Function.update h i x) + vertex Λ vol0 g (Function.update h i y)
  vertex_smul [Zoom] (Λ vol0 : KC) {g : Jet} (hg : EE.IsMetric g.1)
    {n : ℕ} [DecidableEq (Fin n)] (h : Fin n → Jet) (i : Fin n) (c : KC) (x : Jet) :
    vertex Λ vol0 g (Function.update h i (c • x)) =
      c • vertex Λ vol0 g (Function.update h i x)
  vertex_perm [Zoom] (Λ vol0 : KC) {g : Jet} (hg : EE.IsMetric g.1)
    {n : ℕ} (h : Fin n → Jet) (e : Equiv.Perm (Fin n)) :
    vertex Λ vol0 g (fun i => h (e i)) = vertex Λ vol0 g h

  vertex_price [Zoom] {Λ vol0 : KC} {g : Jet} {fee p : ℝ} (hg : Ground fee p Λ vol0 g)
    {n : ℕ} {h : Fin n → Jet} {r : Fin n → ℝ} (hh : ∀ i, Count p (r i) (h i)) :
    Price ((∑ i, r i) - 2 * p - (n + 1 : ℝ) * 100 * fee) (vertex Λ vol0 g h)

  vertex_arc [Zoom] {Λ vol0 : K → KC} (hΛ : Arc Λ) (hv : Arc vol0)
    {g : K → Jet} (hg : Arc g) (hd : Arc fun x => (g x).1.det⁻¹)
    {n : ℕ} {h : K → Fin n → Jet} (hh : Arc h) :
    Arc (fun x => vertex (Λ x) (vol0 x) (g x) (h x))
  vertex_liftsOn [Zoom] {A R : Type} [Reps A R] {U : Set A} {Λ vol0 : A → KC}
    (hΛ : LiftsOn Λ U) (hv : LiftsOn vol0 U)
    {g : A → Jet} (hg : LiftsOn g U) (hd : LiftsOn (fun x => (g x).1.det⁻¹) U)
    {n : ℕ} {h : A → Fin n → Jet} (hh : LiftsOn h U) :
    LiftsOn (fun x => vertex (Λ x) (vol0 x) (g x) (h x)) U

export Theory
  (expansion vertex_one vertex_add vertex_smul vertex_perm vertex_price vertex_arc vertex_liftsOn)

variable [Zoom] [Theory] {g : Jet}

/-- Vertex as a multilinear map. -/
def vertexMap (Λ vol0 : KC) (hg : EE.IsMetric g.1) (n : ℕ) :
    MultilinearMap KC (fun _ : Fin n => Jet) KM where
  toFun := vertex Λ vol0 g
  map_update_add' := vertex_add _ _ hg
  map_update_smul' := vertex_smul _ _ hg

theorem vertexMap_apply (Λ vol0 : KC) (hg : EE.IsMetric g.1) {n : ℕ} (h : Fin n → Jet) :
    vertexMap Λ vol0 hg n h = vertex Λ vol0 g h := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare
