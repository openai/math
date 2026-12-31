module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.PhaseTone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Event geometry in a flat frame

See ADS jfabric (principal momentum in the new frame; circular
polarizations). Pointwise, at an event, the physical metric is
congruent up to scale to a standard flat metric, in which null
covectors have two transverse velocities. We choose the Jacobian so
that these velocities are the ones used to evaluate the real action
symbol (`Seed.vel`). This will identify physical mass with
`Dome.mass` up to a common factor, and make exact action
nonvanishing transferable.

Organization:

* Frame algebra and explicit computation in a K plane. This
  completes Beam theory.
* Matching the real conventions (flat velocities, circular
  polarization) and identifying conservation and mass.
* Shadows at the oval scale. Only limited data here; for time
  outside that range we first wrap.
* Real landmarks and geometry near them. We use shadows to
  classify K events before solving for them. In particular every
  approximate event in a bounded angle chart shadows a real model
  event with nonzero velocities. Near this event the branch
  choices are forced; gradient, Hessian, and curvature matrices
  have the expected shadows, hence nondegeneracy. Infinitesimal
  total momentum on the ovals also forces such a landmark.
* Interaction amplitude nonvanishing at targeted landmarks,
  in a form to be propagated through the K calculation.
* Continuation via the real landmark classification and an implicit
  function argument: this completes Hits theory.
* The mixed variation result in Tone applies to the continued
  phase: its shadow at the mixed scale gives a chirp form at
  each landmark. The forms distinguish events in an album
  and even event-tuples in a Latin arrangement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped KArith

section
namespace Frame

open ZoomCalc Matrix

/-! ## The flat geometry -/

variable {R : Type} [Field R]

def flat : Tree.M R :=
  !![ 0, 0, 0,-1;
      0, 1, 0, 0;
      0, 0, 1, 0;
     -1, 0, 0, 0]

/-- Velocity components u, v. -/
def null (q u v : R) : Tree.V R :=
  q • ![1, u, v, (u^2 + v^2) / 2]

/-- Complex screen covector for circular polarizations, j = spin * I. -/
def circ (j u v : R) : Tree.V R :=
  ![0, 1, j, u + j * v]

def dyad (v : Tree.V R) : Tree.M R :=
  (2⁻¹ : R) • vecMulVec v v

theorem forall_four {P : Fin 4 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨_, _, _, _⟩ i
  fin_cases i <;> assumption

omit [Field R] in
theorem vec_test (x y : Tree.V R) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
  rw [funext_iff, forall_four]

theorem flat_mul (x : Tree.V R) :
    flat *ᵥ x = ![-x 3, x 1, x 2, -x 0] := by
  rw [vec_test]
  simp [flat, mulVec, dotProduct, Fin.sum_univ_four]

theorem flat_mul_flat : flat * flat = (1 : Tree.M R) := by
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec, flat_mul, flat_mul, one_mulVec]
  rw [vec_test]
  simp

theorem flat_inv : (flat : Tree.M R)⁻¹ = flat :=
  inv_eq_left_inv flat_mul_flat

theorem flat_metric : EE.IsMetric (flat : Tree.M R) where
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  isUnit_det :=
    isUnit_iff_exists_inv.mpr ⟨flat.det, by rw [← det_mul, flat_mul_flat, det_one]⟩

theorem flat_sq (x : Tree.V R) :
    Tree.sq flat x = x 1 ^ 2 + x 2 ^ 2 - 2 * x 0 * x 3 := by
  simp [Tree.sq, Tree.dot, flat_inv, flat_mul, dotProduct, Fin.sum_univ_four]
  ring

theorem sq_null [CharZero R] (q u v : R) : Tree.sq flat (null q u v) = 0 := by
  simp [flat_sq, null]
  karith

theorem circ_null (q u v j : R) :
    Tree.dot flat (circ j u v) (null q u v) = 0 := by
  simp [Tree.dot, flat_inv, flat_mul, dotProduct, Fin.sum_univ_four, circ, null]
  ring

theorem sq_circ {j : R} (hj : j^2 = -1) (u v : R) :
    Tree.sq flat (circ j u v) = 0 := by simp [flat_sq, circ, hj]

theorem dyad_symm (v : Tree.V R) : (dyad v).IsSymm := by
  rw [Matrix.IsSymm, dyad, transpose_smul, transpose_vecMulVec]

theorem dyad_pull (r : R) (J : Tree.M R) (v : Tree.V R) :
    dyad (r • (Jᵀ *ᵥ v)) = r ^ 2 • (Jᵀ * dyad v * J) := by
  rw [dyad, dyad, mul_smul_comm, smul_mul_assoc, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul r, ← pow_two, smul_comm]

theorem polar_dyad {g : Tree.M R} {p v : Tree.V R}
    (hp : Tree.sq g p = 0) (hvp : Tree.dot g v p = 0) (hv : Tree.sq g v = 0) :
    Tree.Polar g p (dyad v) where
  null := hp
  symm := dyad_symm _
  transverse := by
    unfold Tree.dot at hvp
    rw [dyad, smul_mulVec, vecMulVec_mulVec, hvp]
    simp
  trace := by
    calc
      _ = 2⁻¹ * Tree.sq g v := by
        simp only [EE.pair, Tree.sq, Tree.dot, mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        simp [dyad, vecMulVec]
        ring
      _ = 0 := by rw [hv, mul_zero]

theorem symbol [CharZero R] {g h : Tree.M R} {p : Tree.V R} (hp : Tree.Polar g p h) :
    EE.symbol g g⁻¹ p h = 0 := by
  have n : p ⬝ᵥ (g⁻¹ *ᵥ p) = 0 := hp.null
  have s : EE.sym p 0 = 0 := by ext; simp [EE.sym]
  rw [EE.symbol, EE.ricciSymbol, EE.gaugeSymbol, n, hp.transverse, hp.trace]
  simp [s, EE.raise, EE.rev, EE.pair]

/-! ## Pullback rules -/

/-- A frame up to scale. -/
structure Pane (g : Tree.M R) (r : R) (J : Tree.M R) : Prop where
  nz : r ≠ 0
  unit : IsUnit g.det
  eqn : g = r^2 • (Jᵀ * flat * J)

namespace Pane

variable {g J : Tree.M R} {r : R}

theorem metric (h : Pane g r J) : EE.IsMetric g :=
  ⟨by
    rw [Matrix.IsSymm, h.eqn, transpose_smul, transpose_mul, transpose_mul,
      flat_metric.isSymm.eq, transpose_transpose, ← Matrix.mul_assoc],
   h.unit⟩

theorem inverse (h : Pane g r J) :
    r^2 • (flat * J * g⁻¹) * Jᵀ = 1 := by
  rw [mul_eq_one_comm, mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← smul_mul_assoc, ← h.eqn, mul_nonsing_inv _ h.unit]

theorem det (h : Pane g r J) : J.det ≠ 0 := by
  by_contra he
  have e := congrArg Matrix.det h.inverse
  rw [det_mul, det_transpose, he, mul_zero, det_one] at e
  exact zero_ne_one e

theorem co (h : Pane g r J) :
    J * g⁻¹ * Jᵀ = (r^2)⁻¹ • (flat : Tree.M R)⁻¹ := by
  apply (smul_right_injective _ (pow_ne_zero 2 h.nz))
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 h.nz), one_smul]
  apply Eq.symm
  apply inv_eq_right_inv
  rw [mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← smul_mul_assoc, h.inverse]

theorem dot (h : Pane g r J) (x y : Tree.V R) :
    Tree.dot g (Jᵀ *ᵥ x) (Jᵀ *ᵥ y) = (r^2)⁻¹ * Tree.dot flat x y := by
  rw [Tree.dot, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, h.co, smul_mulVec, dotProduct_smul]
  rfl

theorem sq (h : Pane g r J) (x : Tree.V R) :
    Tree.sq g (Jᵀ *ᵥ x) = (r^2)⁻¹ * Tree.sq flat x := h.dot x x

theorem polar [CharZero R] (h : Pane g r J) {j : R} (hj : j^2 = -1) (q u v : R) :
    Tree.Polar g (Jᵀ *ᵥ null q u v)
      (r^2 • (Jᵀ * dyad (circ j u v) * J)) := by
  rw [← dyad_pull]
  apply polar_dyad
  · rw [h.sq, sq_null, mul_zero]
  · rw [Tree.dot, smul_dotProduct, ← Tree.dot, h.dot, circ_null, mul_zero, smul_zero]
  · rw [Tree.sq, Tree.dot, smul_dotProduct, mulVec_smul, dotProduct_smul,
      ← Tree.dot, ← Tree.sq, h.sq, sq_circ hj, mul_zero, smul_zero, smul_zero]

end Pane

/-! ### Extension of scalars -/

section Map

variable {S : Type} [Field S] (f : R →+* S)

theorem comp_null (q u v : R) :
    f ∘ null q u v = null (f q) (f u) (f v) := by
  rw [vec_test]
  simp [null, map_ofNat]

theorem map_flat : flat.map f = flat := by
  apply Matrix.ext
  simp [forall_four, flat]

theorem Pane.map {g J : Tree.M R} {r} (h : Pane g r J) :
    Pane (g.map f) (f r) (J.map f) where
  nz := (map_ne_zero f).mpr h.nz
  unit := by
    change IsUnit (Matrix.det (f.mapMatrix g))
    rw [← RingHom.map_det]
    exact h.unit.map f
  eqn := by
    rw [h.eqn]
    have sm (X : Tree.M R) : (r^2 • X).map f = f r ^ 2 • X.map f := by ext; simp
    rw [sm, Matrix.map_mul, Matrix.map_mul, map_flat]
    rfl

end Map

/-! ## The Jacobian -/

def sparse (a b c d e h k : R) : Tree.M R :=
  !![0, 1, a, b;
     0, 0, c, d;
     e, 0, 0, h;
     0, 0, 0, k]

private theorem sparse_mul (a b c d e h k : R) (x) :
    sparse a b c d e h k *ᵥ x =
      ![x 1 + a*x 2 + b*x 3, c*x 2 + d*x 3, e*x 0 + h*x 3, k*x 3] := by
  rw [vec_test]
  simp [mulVec, dotProduct, Fin.sum_univ_four, sparse]

private theorem sparse_covector_map {S : Type} [Field S] (f : R →+* S)
    (a b c d e h k : R) (x) :
    ((sparse a b c d e h k).map f)ᵀ *ᵥ x =
      ![f e*x 2, x 0, f a*x 0 + f c*x 1, f b*x 0 + f d*x 1 + f h*x 2 + f k*x 3] := by
  rw [vec_test]
  simp [mulVec, dotProduct, Fin.sum_univ_four, sparse]

private theorem sparse_covector (a b c d e h k : R) (x) :
    (sparse a b c d e h k)ᵀ *ᵥ x =
      ![e*x 2, x 0, a*x 0 + c*x 1, b*x 0 + d*x 1 + h*x 2 + k*x 3] :=
  sparse_covector_map (RingHom.id _) a b c d e h k x

open Beam

variable [Zoom]

/-- Jacobian for the pointwise frame at z. -/
def jac (p : Plane) (z : Screen) : Tree.M K :=
  let s := z 1
  let r := p.ρ s
  let x := r * z 0
  let a := difZ p.ρ s 1 * z 0
  let b := p.B s * x / p.A s
  sparse a ((p.C s * x^2 - a^2 - b^2) / 2) (1/r) (-a/r) (p.A s/r) (b/r) (-1/r^2)

variable {t : ℝ} {p : Plane}

theorem metric_mul (p : Plane) (u : K4) (v : K4) :
    p.metric u *ᵥ v =
      ![p.A (u 3)^2 * v 0 + p.B (u 3)*u 2 * v 3, v 3, v 2,
        p.B (u 3)*u 2 * v 0 + v 1 + p.C (u 3)*u 2^2 * v 3] := by
  rw [vec_test]
  simp [Plane.metric, mulVec, dotProduct, Fin.sum_univ_four]

private theorem congruent (hp : p.Valid t) (z : Screen) :
    p.metric (slice p z) = p.ρ (z 1)^2 • ((jac p z)ᵀ * flat * jac p z) := by
  apply mulVec_injective
  funext v
  rw [metric_mul, smul_mulVec, ← mulVec_mulVec, jac, sparse_mul, ← mulVec_mulVec,
    flat_mul, sparse_covector]
  rw [vec_test]
  simp [slice, section4]
  repeat' apply And.intro
  all_goals field_simp [(hp.A_pos (z 1)).ne', (hp.ρ_pos (z 1)).ne']
  all_goals karith

theorem pane [PlaneTheory] (hp : p.Valid t) (z : Screen) :
    Pane (p.metric (slice p z)) (p.ρ (z 1)) (jac p z) where
  nz := (hp.ρ_pos _).ne'
  unit := by
    rw [hp.geometry.metric_det]
    exact (neg_ne_zero.mpr (pow_ne_zero _ (hp.A_pos _).ne')).isUnit
  eqn := congruent hp z

theorem momentum_pull (hp : p.Valid t) (z : Screen) (a : Leg K) (v : K) :
    momentum p a z v = (jac p z)ᵀ *ᵥ
      null a.q (v + p.D (z 1)*a.y) ((p.ρ (z 1) / p.A (z 1))*a.y) := by
  rw [momentum, null, mulVec_smul, jac, sparse_covector]
  congr 1
  rw [vec_test]
  simp [ps, px, crossY]
  repeat' apply And.intro
  all_goals field_simp [(hp.A_pos (z 1)).ne', (hp.ρ_pos (z 1)).ne']
  all_goals karith

def jacC (p : Plane) (z : Screen) : KM := (jac p z).map (algebraMap K KC)

theorem paneC [PlaneTheory] (hp : p.Valid t) (z : Screen) :
    Pane (p.rest.gc (slice p z)) (p.ρ (z 1) : KC) (jacC p z) :=
  (pane hp z).map (algebraMap K KC)

theorem momC_pull (hp : p.Valid t) (z : Screen) (a : Leg K) (v : K) :
    momC p a z v = (jacC p z)ᵀ *ᵥ
      null a.q (↑(v + p.D (z 1)*a.y) : KC) ↑((p.ρ (z 1) / p.A (z 1))*a.y) := by
  funext i
  change algebraMap K KC (momentum p a z v i) = _
  rw [momentum_pull hp, RingHom.map_mulVec, comp_null]
  rfl

theorem eta_pull (hp : p.Valid t) (z : Screen) (a : Leg K) (v : K) :
    eta p a z v = (p.ρ (z 1) : KC) • ((jacC p z)ᵀ *ᵥ
      circ (a.spin * KC.I) ↑(v + p.D (z 1)*a.y) ↑((p.ρ (z 1) / p.A (z 1))*a.y)) := by
  have hr : (p.ρ (z 1) : KC) ≠ 0 := (map_ne_zero (algebraMap K KC)).mpr (hp.ρ_pos _).ne'
  have ha : (p.A (z 1) : KC) ≠ 0 := (map_ne_zero (algebraMap K KC)).mpr (hp.A_pos _).ne'
  rw [jacC, jac, sparse_covector_map, eta]
  rw [vec_test]
  simp [circ, px, crossY, KC.smul_def]
  repeat' apply And.intro
  all_goals field_simp [hr, ha]
  all_goals karith

theorem polarization_pull (hp : p.Valid t) (z : Screen) (a : Leg K) (v : K) :
    polarization p a z v =
      let e := circ (a.spin * KC.I) ↑(v + p.D (z 1)*a.y) ↑((p.ρ (z 1)/p.A (z 1))*a.y)
      (p.ρ (z 1) : KC)^2 • ((jacC p z)ᵀ * dyad e * jacC p z) := by
  dsimp only
  rw [← dyad_pull, ← eta_pull hp]
  ext i j : 1
  simp [polarization, dyad, vecMulVec, div_eq_inv_mul]

variable [PlaneTheory]

theorem polar (hp : p.Valid t) {a : Leg K} (spin : a.spin = 1 ∨ a.spin = -1) (z v) :
    Tree.Polar (p.rest.gc (slice p z)) (momC p a z v) (polarization p a z v) := by
  rw [momC_pull hp, polarization_pull hp]
  apply (paneC hp z).polar
  rcases spin with h | h <;> simp [h, KC.I_sq]

private theorem ray_vector (hp : p.Valid t) (a : Leg K) (z : Screen) (v : K) :
    (p.metric (slice p z))⁻¹ *ᵥ momentum p a z v = a.q • mast p ((z 0, z 1), a.y, v) := by
  suffices momentum p a z v = p.metric (slice p z) *ᵥ (a.q • mast p ((z 0, z 1), a.y, v)) by
    rw [this, mulVec_mulVec, nonsing_inv_mul _ (pane hp z).unit, one_mulVec]
  let s := z 1
  let x := p.ρ s * z 0
  have m : mast p ((z 0, z 1), a.y, v) =
      ![(a.y - p.B s * x) / p.A s^2,
        -((px p a z v)^2 + a.y^2/p.A s^2 - p.k s*x^2)/2,
        px p a z v, 1] := rfl
  rw [momentum, m, mulVec_smul, metric_mul]
  congr 1
  rw [vec_test]
  simp [ps, slice, section4, crossY, Plane.k, s, x]
  repeat' apply And.intro
  all_goals field_simp [(hp.A_pos (z 1)).ne']
  all_goals karith

/-! ## The Beam theory -/

theorem laws [ArcTheory] [IntegrationTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    (hp : p.Valid t) : Laws p t where
  ray ha := ray_of_eikonal hp ha (Variation.eikonal hp _)
  screen := (Lento.start.doScreen hp).slow (thick_price.disc hp.nonneg)
  slice := (Lento.start.doSlice hp).slow (thick_price.disc hp.nonneg)
  shear := (Lento.start.doShear hp).slow (thick_price.disc hp.nonneg)
  shift := (Lento.start.doShift hp).slow (thick_price.disc hp.nonneg)
  inverse z := by
    funext i; fin_cases i
    · exact mul_div_cancel_left₀ _ (hp.ρ_pos (z 1)).ne'
    · rfl
  metric z := (paneC hp z).metric
  ray_vector := ray_vector hp
  polar := polar hp
  symbol spin z v := symbol (polar hp spin z v)

omit [Zoom] in
theorem beamTheory [ArcTheory] [IntegrationTheory] [ElemTheory] [TransferTheory]
    [FilterTheory] : BeamTheory where
  laws := laws
  compare := Variation.compare_notes

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Frame.beamTheory

end Frame
end

section
namespace Frame

open Matrix

/-! ## Matching the flat conventions

Compare with `Gen.circular` (with real velocities, complex circular polarizations).
-/

theorem rosen_flat : SW.Rosen.metric (1 : Gen.M2 ℂ) = flat := by
  rfl

theorem rosen_null (x : Gen.V2 ℝ) (q : ℝ) :
    SW.Rosen.mom 1 x q = null q (x 0) (x 1) := by
  have e : SW.Rosen.omega 1 x = (x 0^2 + x 1^2) / 2 := by
    rw [SW.Rosen.omega, one_mulVec, EE.half, map_inv₀, map_ofNat, dotProduct, Fin.sum_univ_two]
    karith
  rw [SW.Rosen.mom, e]; rfl

private theorem circ_co (x : Gen.V2 ℝ) (j : ℂ) :
    circ j (x 0) (x 1) = fun i => SW.Rosen.co 1 1 x 0 i + j * SW.Rosen.co 1 1 x 1 i := by
  rw [vec_test]
  simp [circ, SW.Rosen.co, SW.Rosen.vec, dotProduct, Fin.sum_univ_two]

theorem circle_eq (x : Gen.V2 ℝ) {s : ℝ} (h : s = 1 ∨ s = -1) :
    Gen.circle x s = dyad (circ (s * Complex.I) (x 0) (x 1)) := by
  rw [Gen.circle, circ_co, Gen.pol, dyad]
  generalize SW.Rosen.co 1 1 x = c
  have j2 : ((s:ℂ) * Complex.I)^2 = -1 := by
    rcases h with rfl | rfl <;> simp
  generalize (s:ℂ) * Complex.I = j at *
  ext a b : 1
  simp [SW.pols, EE.sym, vecMulVec]
  karith [j2 * (-(c 1 a : ℂ) * c 1 b)]

/-! ## Flat conservation and mass -/

variable {N : ℕ} (m : Model) (w : Shape ℝ N) (e : Event ℝ N)

/-- Real flat momenta at an event. -/
def lines (i : Quire N) : Tree.V ℝ :=
  null (w i).q (Seed.vel m w e i 0) (Seed.vel m w e i 1)

private theorem lines_eq (i) :
    lines m w e i = (w i).q • ![
      1, m.dome.vel e.s (w i).y (e.V i), (m.ρ e.s/m.A e.s) * (w i).y,
      m.dome.ham e.s (w i).y (e.V i)] := by
  have h : m.dome.ham e.s (w i).y (e.V i) =
      ((Seed.vel m w e i 0)^2 + (Seed.vel m w e i 1)^2) / 2 := by
    rw [Dome.ham, show m.dome.E e.s = (m.ρ e.s/m.A e.s)^2 from rfl, ← mul_pow]
    rfl
  rw [h]; rfl

private theorem sum_lines (I : Finset (Quire N)) :
    ∑ i ∈ I, lines m w e i =
      ![∑ i ∈ I, (w i).q,
        ∑ i ∈ I, (w i).q * m.dome.vel e.s (w i).y (e.V i),
        (m.ρ e.s/m.A e.s) * ∑ i ∈ I, (w i).q * (w i).y,
        ∑ i ∈ I, (w i).q * m.dome.ham e.s (w i).y (e.V i)] := by
  rw [vec_test]
  simp [Finset.sum_apply, lines_eq, Finset.mul_sum, mul_left_comm]

theorem mass_lines (I : Finset (Quire N)) :
    Tree.sq flat (∑ i ∈ I, lines m w e i) = m.dome.mass w e I := by
  rw [flat_sq, sum_lines, Dome.mass,
    show m.dome.E e.s = (m.ρ e.s/m.A e.s)^2 from rfl, ← mul_pow]
  rfl

theorem conserve (bw : w.Balanced) (oval : ∀ i, e.V i^2 = m.dome.rad (w i) e.X e.s) :
    ∑ i, lines m w e i = 0 ↔ m.dome.Hit w e := by
  have vr (i) : (w i).q * m.dome.vel e.s (w i).y (e.V i) =
      (w i).q * e.V i + m.dome.D e.s * ((w i).q * (w i).y) := by
    rw [Dome.vel]; karith
  have hr (i) : (w i).q * m.dome.ham e.s (w i).y (e.V i) =
      (w i).q * m.dome.cost (w i) e.s (e.V i) - e.X^2/2 * (w i).q +
        (e.X * m.dome.d e.s) * ((w i).q * (w i).y) := by
    have hi := oval i
    rw [Dome.rad] at hi
    rw [Dome.ham, Dome.vel, Dome.cost]
    karith [hi * ((w i).q/2)]
  rw [sum_lines, vec_test]
  simp [-Fintype.sum_sum_type, vr, hr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, bw.charge, bw.pitch]
  exact ⟨fun h => ⟨oval, h.1, h.2⟩, fun h => ⟨h.radial, h.cost⟩⟩

end Frame
end

/-! ## Shadow calculus -/

section

open ZoomCalc Matrix Det.Frame Beam Hits

namespace Shade

variable {A R : Type} [Reps A R]

section
variable [TopologicalSpace R]

theorem two {a b : A} {x y} (ha : Shadows a x) (hb : Shadows b y) :
    Shadows ![a, b] ![x, y] := by
  apply Shadows.pi
  intro i; fin_cases i; exact ha; exact hb

theorem four {a b c d : A} {w x y z}
    (ha : Shadows a w) (hb : Shadows b x) (hc : Shadows c y) (hd : Shadows d z) :
    Shadows ![a, b, c, d] ![w, x, y, z] := by
  apply Shadows.pi
  exact forall_four.mpr ⟨ha, hb, hc, hd⟩

theorem mat {m n : Type} {x : m → n → A} {y} (hx : Shadows x y) :
    Shadows (of x) (of y) := hx

variable [ShadowReps A R] {m n : Type}

theorem transpose {x : Matrix m n A} {y} (hx : Shadows x y) : Shadows xᵀ yᵀ :=
  shadows_matrix_iff.mpr fun i j => hx.entry j i

variable [Field A] [Field R] [RepsGroup A R] [RepsMul A R] [IsTopologicalRing R]
variable [Fintype n]

theorem dot {x y : n → A} {u v} (hx : Shadows x u) (hy : Shadows y v) :
    Shadows (x ⬝ᵥ y) (u ⬝ᵥ v) :=
  .sum fun i _ => (hx.apply i).mul (hy.apply i)

theorem mv {x : Matrix m n A} {y : n → A} {u v} (hx : Shadows x u) (hy : Shadows y v) :
    Shadows (x *ᵥ y) (u *ᵥ v) :=
  .pi fun i => dot (.pi (hx.entry i)) hy

variable [RepsOne A R] [CharZero A] [CharZero R] [T2Space R] [ContinuousInv₀ R] [RepsInv A R]

def rel : EE.Rel A R where
  r _ := Shadows
  mono h _ := h
  add := Shadows.add
  mul := Shadows.mul
  neg := Shadows.neg
  zero := .zero
  one := .one
  half := by
    rw [EE.half, EE.half, map_inv₀, map_inv₀, map_ofNat, map_ofNat]
    exact (Shadows.ofNat 2).inv (by norm_num)

variable [DecidableEq n]

theorem det {x : Matrix n n A} {y} (hx : Shadows x y) : Shadows x.det y.det :=
  rel.det (p := 0) hx.entry

theorem inverse {x : Matrix n n A} {y} (hx : Shadows x y) (h : y.det ≠ 0) :
    Shadows x⁻¹ y⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  apply shadows_matrix_iff.mpr
  intro i j
  exact ((det hx).inv h).mul (rel.adjugate (p := 0) hx.entry i j)

end

variable [Zoom]

theorem castM {m n : Type} {x : Matrix m n K} {y} (hx : Shadows x y) :
    Shadows (x.map (algebraMap K KC)) (y.map Complex.ofRealHom) :=
  shadows_matrix_iff.mpr fun i j => (hx.entry i j).ofK

theorem limited_sq {x y : K} (hy : Limited y) (hx : x^2 ≤ y) : Limited x := by
  apply (hy.add .one).of_abs_le
  apply (le_abs_self (y + 1)).trans'
  karith [hx, sq_nonneg (|x| - 1/2), sq_abs x]

end Shade

/-! ## Geometry at the oval scale

`TimeShade` records shadows of the frame and oval coefficients at an
angle; we can always obtain them by wrapping, even at unlimited
angles. -/

variable [Zoom] {p : Plane} {t : ℝ} {N : ℕ}
variable {w : Shape K N} {W : Shape ℝ N} {e : Event K N} {E : Event ℝ N}

@[mk_iff] structure TimeShade (p : Plane) (s : K) (S : ℝ) : Prop where
  ρ : Shadows (p.ρ s) (p.model.ρ S)
  A : Shadows (p.A s) (p.model.A S)
  ρ_ne : p.model.ρ S ≠ 0
  A_ne : p.model.A S ≠ 0
  d : Shadows (p.d s) (p.model.d S)
  D : Shadows (p.D s) (p.model.D S)

namespace TimeShade

variable {s : K} {S : ℝ}

theorem of_shadow [PlaneTheory] (hp : p.Valid t) (hs : Shadows s S) :
    TimeShade p s S :=
  let m := hp.matches_model hp.model_jcond hp.models
  ⟨hp.models.ρ.value hs, hp.models.A.value hs,
   (hp.model_jcond.ρ_pos _).ne', (hp.model_jcond.A_pos _).ne', m.d.value hs, m.D.value hs⟩

theorem wraps [PlaneTheory] (hp : p.Valid t) : Plane.Wraps (TimeShade p) := by
  intro u i hi
  funext S
  rw [timeShade_iff, timeShade_iff, hp.ρ_reg.periodic _ _ hi, hp.A_reg.periodic _ _ hi,
    hp.calculus.d.periodic _ _ hi, hp.calculus.D_periodic _ _ hi]

theorem exists_wrap [PlaneTheory] (hp : p.Valid t) (s : K) : ∃ S, TimeShade p s S := by
  refine (wraps hp).ind_limited (P := Exists) ?_ s
  exact fun u ⟨U, hu⟩ => ⟨U, of_shadow hp hu⟩

variable {a : Leg K} {b : Leg ℝ}

theorem ratio (h : TimeShade p s S) :
    Shadows (p.ρ s/p.A s) (p.model.ρ S/p.model.A S) :=
  h.ρ.div h.A h.A_ne

theorem rad (h : TimeShade p s S) (ha : Shadows a b) {x : K} {X}
    (hx : Shadows x X) :
    Shadows (p.dome.rad a x s) (p.model.dome.rad b X S) :=
  ((Shadows.ofNat 2).mul ha.snd).sub ((hx.sub (h.d.mul ha.fst.snd.fst)).pow 2)

theorem cost (h : TimeShade p s S) (ha : Shadows a b) {v : K} {V}
    (hv : Shadows v V) :
    Shadows (p.dome.cost a s v) (p.model.dome.cost b S V) :=
  have y := ha.fst.snd.fst
  (ha.snd.add ((h.D.mul y).mul hv)).add
    (((y.pow 2).div (.ofNat 2) (by norm_num)).mul
      (((h.D.pow 2).add (h.ratio.pow 2)).sub (h.d.pow 2)))

variable {x v : K}

theorem limited_oval (h : TimeShade p s S) (ha : Shadows a b)
    (hv : Shadows (v^2 - p.dome.rad a x s) 0) : Limited x ∧ Limited v := by
  have bnd := hv.add ((Shadows.ofNat 2).mul ha.snd)
  let y := p.d s * a.y
  have hy : Limited y := (h.d.mul ha.fst.snd.fst).limited
  have lm : Limited (v^2 + (x-y)^2) := by
    rw [show v^2 + (x-y)^2 = v^2 - p.dome.rad a x s + 2*a.I by
      rw [Dome.rad]; dsimp [y, Plane.dome]; karith]
    exact bnd.limited
  have xm := Shade.limited_sq lm (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨by simpa only [sub_add_cancel] using xm.add hy,
    Shade.limited_sq lm (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem oval (h : TimeShade p s S) (ha : Shadows a b) {X V}
    (hx : Shadows x X) (hv : Shadows v V)
    (ov : Shadows (v^2 - p.dome.rad a x s) 0) :
    V^2 = p.model.dome.rad b X S :=
  sub_eq_zero.mp (((hv.pow 2).sub (h.rad ha hx)).uniq ov)

end TimeShade

namespace Shade

variable {z : Screen}

/-- K version of the lines. -/
def line (p : Plane) (w : Shape K N) (e : Event K N) (i : Quire N) : K4 :=
  null (w i).q (e.V i + p.D e.s * (w i).y) ((p.ρ e.s / p.A e.s) * (w i).y)

theorem lines_sh (h : TimeShade p e.s E.s) (hw : Shadows w W) (i : Quire N)
    (hv : Shadows (e.V i) (E.V i)) :
    Shadows (line p w e i) (lines p.model W E i) :=
  have y := (hw.apply i).fst.snd.fst
  have u := hv.add (h.D.mul y)
  have v := h.ratio.mul y
  (hw.apply i).fst.fst.smul (four .one u v (((u.pow 2).add (v.pow 2)).div (.ofNat 2) (by norm_num)))

theorem flat_sh : Shadows (flat : Tree.M K) flat := mat (four
  (four .zero .zero .zero (Shadows.one.neg))
  (four .zero .one .zero .zero)
  (four .zero .zero .one .zero)
  (four (Shadows.one.neg) .zero .zero .zero))

/-- Comparing the frames over the two fields. -/
structure PaneData (p : Plane) (z : Screen) (r : ℝ) (G J : Tree.M ℝ) : Prop where
  scale : Shadows (p.ρ (z 1)) r
  g : Shadows (p.metric (slice p z)) G
  jacobian : Shadows (jac p z) J
  pane : Pane G r J

private theorem sparse_sh {a b c d e f k : K} {A B C D E F K'}
    (a₀ : Shadows a A) (b₀ : Shadows b B) (c₀ : Shadows c C) (d₀ : Shadows d D)
    (e₀ : Shadows e E) (f₀ : Shadows f F) (k₀ : Shadows k K') :
    Shadows (sparse a b c d e f k) (sparse A B C D E F K') :=
  mat (four (four .zero .one a₀ b₀) (four .zero .zero c₀ d₀)
    (four e₀ .zero .zero f₀) (four .zero .zero .zero k₀))

theorem pane_data [PlaneTheory] (hp : p.Valid t) (hz : Limited (z 0)) :
    ∃ r G J, PaneData p z r G J := by
  obtain ⟨_, hz⟩ := hz
  obtain ⟨r, hr, nr⟩ := hp.bounds.ρ_unit (z 1)
  obtain ⟨_, hA, nA⟩ := hp.bounds.A_unit (z 1)
  obtain ⟨J, hJ⟩ : Limited (jac p z) := by
    obtain ⟨_, hd⟩ := hp.bounds.ρ.dif (z 1)
    obtain ⟨_, hB⟩ := hp.bounds.B.value (z 1)
    obtain ⟨_, hC⟩ := hp.bounds.C.value (z 1)
    have x := hr.mul hz
    have a := hd.mul hz
    have b := (hB.mul x).div hA nA
    exact (sparse_sh a
      ((((hC.mul (x.pow 2)).sub (a.pow 2)).sub (b.pow 2)).div (.ofNat 2) (by norm_num))
      (Shadows.one.div hr nr) (a.neg.div hr nr) (hA.div hr nr) (b.div hr nr)
      (Shadows.one.neg.div (hr.pow 2) (pow_ne_zero _ nr))).limited
  let G := r^2 • (Jᵀ * flat * J)
  have hg : Shadows (p.metric (slice p z)) G := by
    rw [(pane hp z).eqn]
    exact (hr.pow 2).smul (((transpose hJ).mul flat_sh).mul hJ)
  refine ⟨r, G, J, hr, hg, hJ, nr, ?_, rfl⟩
  have hdet := det hg
  rw [hp.geometry.metric_det] at hdet
  rw [hdet.uniq (hA.pow 2).neg]
  exact (neg_ne_zero.mpr (pow_ne_zero _ nA)).isUnit

theorem sum_momentum (hp : p.Valid t) (I : Finset (Quire N)) :
    ∑ i ∈ I, momentum p (w i) (point e) (e.V i) =
      (jac p (point e))ᵀ *ᵥ ∑ i ∈ I, line p w e i := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => momentum_pull hp (point e) (w i) _

theorem mass_sum [PlaneTheory] (hp : p.Valid t) (I : Finset (Quire N))
    (h : TimeShade p e.s E.s) (hw : Shadows w W)
    (hv : ∀ i ∈ I, Shadows (e.V i) (E.V i)) :
    Shadows
      (Tree.sq (p.metric (slice p (point e))) (∑ i ∈ I, momentum p (w i) (point e) (e.V i)))
      ((p.model.ρ E.s ^ 2)⁻¹ * p.model.dome.mass W E I) := by
  rw [sum_momentum hp, (pane hp (point e)).sq, ← mass_lines]
  apply ((h.ρ.pow 2).inv (pow_ne_zero _ h.ρ_ne)).mul
  have v := Shadows.sum fun i hi => lines_sh h hw i (hv i hi)
  rw [Tree.sq, Tree.dot, flat_inv, Tree.sq, Tree.dot, flat_inv]
  exact dot v (mv flat_sh v)

end Shade

namespace Shade

/-- Each oval equation holds up to infinitesimals. -/
def OnOvals (p : Plane) (w : Shape K N) (e : Event K N) : Prop :=
  ∀ i, Shadows (e.V i^2 - p.dome.rad (w i) e.X e.s) 0

theorem on_hit (he : p.dome.Hit w e) : OnOvals p w e := by
  intro i; rw [he.oval, sub_self]; exact .zero

variable [PlaneTheory] (hp : p.Valid t) (hw : Shadows w W)
include hp hw

theorem limited (hs : Limited e.s) (ov : OnOvals p w e) : Limited e := by
  obtain ⟨_, hs⟩ := hs
  have h (i) := (TimeShade.of_shadow hp hs).limited_oval (hw.apply i) (ov i)
  exact limited_prod_iff.mpr ⟨limited_prod_iff.mpr ⟨(h (.inl 0)).1, hs.limited⟩,
    limited_pi_iff.mpr fun i => (h i).2⟩

theorem oval (he : Shadows e E) (ov : OnOvals p w e) (i) :
    E.V i^2 = p.model.dome.rad (W i) E.X E.s :=
  (TimeShade.of_shadow hp he.fst.snd).oval (hw.apply i) he.fst.fst (he.snd.apply i) (ov i)

theorem hit_of_total (bw : W.Balanced) (he : Shadows e E) (ov : OnOvals p w e)
    (h : Shadows (∑ i, momentum p (w i) (point e) (e.V i)) 0) :
    p.model.dome.Hit W E := by
  obtain ⟨_, _, J, g⟩ := pane_data hp (z := point e) he.fst.fst.limited
  rw [sum_momentum hp] at h
  apply (conserve _ _ _ bw (oval hp hw he ov)).mp
  have u : IsUnit Jᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]
    exact g.pane.det.isUnit
  apply mulVec_injective_of_isUnit u
  rw [mulVec_zero]
  exact (mv (transpose g.jacobian) (.sum fun i _ =>
    lines_sh (TimeShade.of_shadow hp he.fst.snd) hw i (he.snd.apply i))).uniq h

theorem mass (aw : Arranged p.model W)
    (I : Finset (Quire N)) (n : 2 ≤ I.card) (c : Quire.count I ≤ 2)
    (ov : ∀ i ∈ I, Shadows (e.V i^2 - p.dome.rad (w i) e.X e.s) 0) :
    Plane.Appreciable (Tree.sq (p.metric (slice p (point e)))
      (∑ i ∈ I, momentum p (w i) (point e) (e.V i))) := by
  obtain ⟨S, h⟩ := TimeShade.exists_wrap hp e.s
  have lm i hi := h.limited_oval (hw.apply i) (ov i hi)
  obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨X, hx⟩ := (lm j hj).1
  choose! v hv using fun i hi => (lm i hi).2
  let E : Event ℝ N := ((X, S), v)
  exact ⟨_, mass_sum hp I (E := E) h hw hv, mul_ne_zero (inv_ne_zero (pow_ne_zero _ h.ρ_ne))
    (aw.elliptic I n c E (fun i hi => h.oval (hw.apply i) hx (hv i hi) (ov i hi)))⟩

theorem hit_of_coeff (he : Shadows e E) (ov : OnOvals p w e)
    (h : Shadows (coeff p w e) 0) : p.model.dome.Hit W E := by
  refine ⟨oval hp hw he ov, ?_, ?_⟩
  · exact (Shadows.sum fun i _ => (hw.apply i).fst.fst.mul (he.snd.apply i)).uniq (h.apply 0)
  · apply neg_eq_zero.mp
    exact (Shadows.sum fun i _ => (hw.apply i).fst.fst.mul
      ((TimeShade.of_shadow hp he.fst.snd).cost (hw.apply i) (he.snd.apply i))).neg.uniq (h.apply 1)

theorem shadow_hit (hs : Limited e.s) (he : p.dome.Hit w e) :
    ∃ E, p.model.dome.Hit W E ∧ Shadows e E := by
  obtain ⟨E, h⟩ := limited hp hw hs (on_hit he)
  refine ⟨_, hit_of_coeff hp hw h (on_hit he) ?_, h⟩
  rw [coeff_zero he]; exact .zero

end Shade

/-! ## Real landmarks -/

namespace Landmark

def screenPt (E : Event ℝ N) : Fin 2 → ℝ := ![E.X, E.s]

theorem screen_sh (he : Shadows e E) : Shadows (point e) (screenPt E) :=
  Shade.two he.fst.fst he.fst.snd

def sh_branch (E : Event ℝ N) : Branch N := fun i => decide (0 < E.V i)

/-- Hessian and curvature data in the real model. -/
def clockMap (p : Plane) (S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![1, 1 / p.model.ρ S ^ 2]

def angleH (p : Plane) (W : Shape ℝ N) (E : Event ℝ N) : Matrix (Fin 2) (Fin 2) ℝ :=
  clockMap p E.s * (Seed.jet p.model E.s).L W E * clockMap p E.s

def bend (p : Plane) (W : Shape ℝ N) (E : Event ℝ N) : Matrix (Quire N) (Quire N) ℝ :=
  Variation.curvature (Seed.jet p.model E.s) W E

end Landmark

variable [Stencil]

/-- Standing hypotheses at the real template. -/
structure Sheet (p : Plane) (t : ℝ) (W : Shape ℝ N) : Prop where
  hp : p.Valid t
  template : Template p.model W
  kit : PatternKit p.model
  morse : Seed.Morse p.model W

/-- An event in the model. This will give a K event for every shape on the monad. -/
structure Landmark (p : Plane) (t : ℝ) (W : Shape ℝ N) (E : Event ℝ N) : Prop
    extends Sheet p t W where
  hit : p.model.dome.Hit W E

namespace Sheet

theorem mk' [StencilLaw] [SeedTheory] (hp : p.Valid t) (hw : Template p.model W) :
    Sheet p t W :=
  ⟨hp, hw, StencilLaw.kit hp.model_jcond, SeedTheory.morse hp.model_jcond hw⟩

variable (f : Sheet p t W)
include f

theorem arranged : Arranged p.model W := f.kit.arranged f.template

theorem at_hit (h : p.model.dome.Hit W E) : Landmark p t W E := ⟨f, h⟩

theorem good (hw : Shadows w W) (i) : Good (w i) :=
  ⟨(hw.apply i).price, (hw.apply i).fst.fst.exactPrice (f.arranged.charge i)⟩

theorem charge (hw : Shadows w W) (I : Finset (Quire N)) (n : I.Nonempty) (c : Quire.count I ≤ 2) :
    Plane.Appreciable (∑ i ∈ I, (w i).q) :=
  ⟨_, .sum (fun i _ => (hw.apply i).fst.fst), f.arranged.charge_ne I n c⟩

end Sheet

namespace Landmark

variable (f : Landmark p t W E)
include f

theorem ne (i) : E.V i ≠ 0 := f.arranged.regular f.hit i

theorem branch_eq (he : Shadows e E) : branches e = sh_branch E := by
  funext i
  have v := he.snd.apply i
  rw [branches, sh_branch, branch]
  rcases lt_or_gt_of_ne (f.ne i) with h | h
  · rw [decide_eq_false (v.lt_zero h).not_gt, decide_eq_false h.not_gt]
  · rw [decide_eq_true (v.pos h), decide_eq_true h]

theorem L_det : ((Seed.jet p.model E.s).L W E).det ≠ 0 := f.morse.det f.hit

theorem det : (angleH p W E).det ≠ 0 := by
  have c : (clockMap p E.s).det ≠ 0 := by
    simp [clockMap, Fin.prod_univ_two, (f.hp.model_jcond.ρ_pos E.s).ne']
  rw [angleH, det_mul, det_mul]
  exact mul_ne_zero (mul_ne_zero c f.L_det) c

variable [PlaneTheory] (hw : Shadows w W)
include hw

section
variable {z : Screen} (hz : Shadows z (screenPt E))
include hz

theorem rad_sh (i) : Shadows (rad p (w i) z) (E.V i ^ 2) := by
  rw [f.hit.oval i]
  exact (TimeShade.of_shadow f.hp (hz.apply 1)).rad (hw.apply i) (hz.apply 0)

theorem regular : Hits.regular p w z :=
  fun i =>
    have h := f.rad_sh hw hz i
    have ps := sq_pos_of_ne_zero (f.ne i)
    ⟨hz.price, h.pos ps, h.exactPrice ps.ne'⟩

theorem field_sh : Shadows (field p w (sh_branch E) z) E := by
  refine ((hz.apply 0).pair (hz.apply 1)).pair (.pi fun i => ?_)
  have h := (f.rad_sh hw hz i).sqrt
  rw [Real.sqrt_sq_eq_abs] at h
  change Shadows (V p (w i) (sh_branch E i) z) (E.V i)
  rcases lt_or_gt_of_ne (f.ne i) with hi | hi
  · simpa [V, sh_branch, hi.not_gt, sgn, abs_of_neg hi] using h.neg
  · simpa [V, sh_branch, hi, sgn, abs_of_pos hi] using h

end

section
variable (he : Shadows e E)
include he

theorem coeff_sh : Shadows (coeff p w e) 0 := by
  have hs := TimeShade.of_shadow f.hp he.fst.snd
  have v : Shadows (coeff p w e)
      ![∑ i, (W i).q * E.V i, -(∑ i, (W i).q * p.model.dome.cost (W i) E.s (E.V i))] :=
    Shade.two
      (.sum fun i _ => (hw.apply i).fst.fst.mul (he.snd.apply i))
      (.neg (.sum fun i _ => (hw.apply i).fst.fst.mul (hs.cost (hw.apply i) (he.snd.apply i))))
  rwa [f.hit.radial, f.hit.cost, neg_zero,
    show ![(0:ℝ), 0] = 0 by funext i; fin_cases i <;> rfl] at v

theorem L_sh : Shadows ((jet p e.s).L w e) ((Seed.jet p.model E.s).L W E) := by
  have hs := TimeShade.of_shadow f.hp he.fst.snd
  have g := f.hp.matches_model f.hp.model_jcond f.hp.models
  have d := (hs.ρ.pow 2).mul (g.D.dif he.fst.snd)
  have m := (hs.ρ.pow 2).mul (g.E.dif he.fst.snd)
  refine .sum fun i _ => (hw.apply i).fst.fst.smul ?_
  have y := (hw.apply i).fst.snd.fst
  have v := he.snd.apply i
  have X := he.fst.fst.sub (hs.d.mul y)
  have z := X.div v (f.ne i)
  have xx := X.neg.div v (f.ne i)
  have xy := (z.mul hs.D).mul y
  refine Shade.mat (Shade.two (Shade.two xx xy) (Shade.two xy ?_))
  have s := ((d.mul y).mul v).add (((hs.D.pow 2).mul (y.pow 2)).mul z)
  have t := ((hs.D.mul d).add (m.div (.ofNat 2) (by norm_num))).sub (hs.d.mul hs.D)
  exact (s.add (t.mul (y.pow 2))).neg

theorem L_ne : ((jet p e.s).L w e).det ≠ 0 :=
  (Shade.det (f.L_sh hw he)).ne_zero f.L_det

theorem bend_sh :
    Shadows (Variation.curvature (jet p e.s) w e) (bend p W E) := by
  have hs := TimeShade.of_shadow f.hp he.fst.snd
  have y i := (hw.apply i).fst.snd.fst
  have v i := he.snd.apply i
  have q i := (hw.apply i).fst.fst
  have col (i) : Shadows ((jet p e.s).col (w i).y (e.V i))
      ((Seed.jet p.model E.s).col (W i).y (E.V i)) :=
    Shade.two (Shadows.one.div (v i) (f.ne i))
      (Shadows.one.add ((hs.D.mul (y i)).div (v i) (f.ne i))).neg
  have m := Shade.inverse (f.L_sh hw he) f.L_det
  apply shadows_matrix_iff.mpr
  intro i j
  refine (q i).mul (.sub ?_ ((Shade.dot (col i) (Shade.mv m (col j))).mul (q j)))
  split
  · exact ((he.fst.fst.sub (hs.d.mul (y i))).neg.div
      (((Shadows.ofNat 2).mul (hw.apply i).snd).mul (v i))
      (mul_ne_zero (mul_ne_zero (by norm_num) (f.arranged.action i).ne') (f.ne i)))
  · exact .zero

end
end Landmark

namespace TimeShade

omit [Stencil] in
theorem map_sh {s : K} {S} (h : TimeShade p s S) :
    Shadows (Hits.map p s) (Landmark.clockMap p S) := by
  have v := Shade.two (Shadows.one (A := K))
    (Shadows.one.div (h.ρ.pow 2) (pow_ne_zero _ h.ρ_ne))
  apply shadows_matrix_iff.mpr
  intro i j
  rw [Hits.map, Landmark.clockMap, diagonal_apply, diagonal_apply]
  split
  · exact v.apply i
  · exact .zero

end TimeShade

namespace Landmark

variable [PlaneTheory] (f : Landmark p t W E) (hw : Shadows w W)
include f hw

theorem second_sh (he : Shadows e E) :
    Shadows (second p w e) (angleH p W E) := by
  have hs := TimeShade.of_shadow f.hp he.fst.snd
  have l := (hs.map_sh.mul (f.L_sh hw he)).mul hs.map_sh
  have c : Shadows (coeff p w e 1) 0 := (f.coeff_sh hw he).apply 1
  have d := ((Shadows.ofNat 2).neg.mul (f.hp.models.ρ.dif he.fst.snd)).div
    (hs.ρ.pow 3) (pow_ne_zero _ hs.ρ_ne)
  have b := c.mul d
  rw [zero_mul] at b
  rw [second, angleH, ← add_zero (_ * _ : Matrix _ _ ℝ)]
  apply l.add
  apply shadows_matrix_iff.mpr
  intro i j
  rw [single, of_apply, Matrix.zero_apply]
  split
  · exact b
  · exact .zero

theorem station (he : Shadows e E) : Station p w e where
  limited := he.limited
  regular := f.regular hw (screen_sh he)
  unit i := ⟨_, he.snd.apply i, f.ne i⟩
  hessian := (f.second_sh hw he).limited
  det := ⟨_, Shade.det (f.second_sh hw he), f.det⟩

variable {z : Screen} (hz : Shadows z (screenPt E))
include hz

theorem hess_sh : Shadows (hess p w (sh_branch E) z) (angleH p W E) :=
  f.second_sh hw (f.field_sh hw hz)

theorem grad_sh : Shadows (grad p w (sh_branch E) z) 0 := by
  have hs := TimeShade.of_shadow f.hp (hz.apply 1)
  simpa only [Hits.grad, mulVec_zero] using Shade.mv hs.map_sh (f.coeff_sh hw (f.field_sh hw hz))

end Landmark

namespace Sheet

open Landmark

variable [PlaneTheory] (f : Sheet p t W) (hw : Shadows w W)
include f hw

theorem landmark (hs : Limited e.s) (h : p.dome.Hit w e) :
    ∃ E, Landmark p t W E ∧ Shadows e E :=
  let ⟨_, hE, he⟩ := Shade.shadow_hit f.hp hw hs h
  ⟨_, f.at_hit hE, he⟩

theorem of_grad {z : Screen} (hs : Limited (z 1)) (hrad : ∀ i, 0 ≤ rad p (w i) z) {b}
    (hg : Shadows (grad p w b z) 0) :
    ∃ E, Landmark p t W E ∧ Shadows z (screenPt E) ∧ b = sh_branch E := by
  let e := field p w b z
  have ov : Shade.OnOvals p w e := by
    intro i
    change Shadows (V p (w i) (b i) z ^ 2 - rad p (w i) z) 0
    rw [V_sq (hrad i), sub_self]; exact .zero
  obtain ⟨E, he⟩ := Shade.limited f.hp hw hs ov
  have hs' := TimeShade.of_shadow f.hp he.fst.snd
  have hn : (clockMap p E.1.2).det ≠ 0 := by
    simp [clockMap, Fin.prod_univ_two, hs'.ρ_ne]
  have m : Shadows (Hits.map p (z 1)) (clockMap p E.1.2) := hs'.map_sh
  have h := Shade.mv (Shade.inverse m hn) hg
  rw [Hits.grad, mulVec_mulVec, nonsing_inv_mul _ ((Shade.det m).ne_zero hn).isUnit,
    one_mulVec, mulVec_zero] at h
  have l := f.at_hit (Shade.hit_of_coeff f.hp hw he ov h)
  have hz := screen_sh he
  rw [show point e = z from point_field ..] at hz
  exact ⟨_, l, hz, (branches_field (l.regular hw hz) b).symm.trans (l.branch_eq he)⟩

theorem mass (I : Finset (Quire N)) (n : 2 ≤ I.card) (c : Quire.count I ≤ 2)
    (z : Screen) (v : Quire N → K)
    (ov : ∀ i ∈ I, Shadows (v i ^ 2 - rad p (w i) z) 0) :
    Plane.Appreciable (Tree.sq (p.metric (slice p z)) (∑ i ∈ I, momentum p (w i) z (v i))) := by
  let e : Event K N := ((z 0, z 1), v)
  have ez : point e = z := by funext i; fin_cases i <;> rfl
  rw [← ez]
  exact Shade.mass f.hp hw f.arranged I n c ov

theorem total {z : Screen} (hs : Limited (z 1)) (v : Quire N → K)
    (ov : ∀ i, Shadows (v i ^ 2 - rad p (w i) z) 0)
    (h : Shadows (∑ i, momentum p (w i) z (v i)) 0) :
    ∃ E, p.model.dome.Hit W E ∧ Shadows ((z 0, z 1), v) E := by
  let e : Event K N := ((z 0, z 1), v)
  obtain ⟨E, he⟩ : Limited e := Shade.limited f.hp hw hs ov
  refine ⟨_, Shade.hit_of_total f.hp hw f.arranged.balanced he ov ?_, he⟩
  have ez : point e = z := by funext i; fin_cases i <;> rfl
  rw [ez]; exact h

end Sheet

namespace Landmark

variable {C : ℝ}

/-- A cut avoids the upper endpoint as well. Use a K lift of the angle to
compare the coefficients. -/
theorem upper_ne [PlaneTheory] (f : Landmark p t W E)
    (h : Cut p.model W C) : E.s ≠ C + 2*Real.pi := by
  intro eq
  have h₁ := TimeShade.of_shadow f.hp (Shadows.real C)
  have h₂ := TimeShade.of_shadow f.hp ((Shadows.real C).add Plane.shadows_two_pi)
  rw [(TimeShade.wraps f.hp).period, ← eq] at h₂
  have d : p.model.dome.d C = p.model.dome.d E.s := h₁.d.uniq h₂.d
  have D : p.model.dome.D C = p.model.dome.D E.s := h₁.D.uniq h₂.D
  have e : p.model.dome.E C = p.model.dome.E E.s := (h₁.ratio.pow 2).uniq (h₂.ratio.pow 2)
  refine h ((E.X, C), E.V) ⟨?_, f.hit.radial, ?_⟩ rfl
  · intro i
    change E.V i ^ 2 = p.model.dome.rad _ _ C
    rw [Dome.rad, d, f.hit.oval, Dome.rad]
  · change ∑ i, (W i).q * p.model.dome.cost (W i) C (E.V i) = 0
    simp only [Dome.cost, d, D, e]
    exact f.hit.cost

theorem in_open [PlaneTheory] (f : Landmark p t W E) (h : Cut p.model W C)
    (hs : E.s ∈ Set.Icc C (C + 2*Real.pi)) :
    E.s ∈ Set.Ioo C (C + 2*Real.pi) :=
  ⟨lt_of_le_of_ne hs.1 (h E f.hit).symm, lt_of_le_of_ne hs.2 (f.upper_ne h)⟩

end Landmark

end

/-! ## The real interaction at landmarks

We compute the amplitude from the macroscopic data at a landmark.
In the flat frame this is just `Seed.symbol`. The frame pulls
back to physical data giving the shadows of momenta, metric and
polarizations. At targets the pulled-back amplitude is nonzero.
This will be used for the minor action evaluated on physical data:
by geometric ellipticity the latter is regular, and on the real
interaction it agrees with the amplitude by exact conservation.
-/

section
namespace Frame

open Matrix

variable {N : ℕ}

section Real

variable (m : Model) (W : Shape ℝ N) (E : Event ℝ N)

def linesC (i : Quire N) : Tree.V ℂ :=
  Complex.ofRealHom ∘ lines m W E i

def edge (i : Quire N) : Tree.V ℂ :=
  circ ((W i).spin * Complex.I) (Seed.vel m W E i 0) (Seed.vel m W E i 1)

theorem seed_eq_amp (bw : W.Balanced) :
    Seed.symbol m W E =
      Tree.amp flat (linesC m W E) (fun i => dyad (edge m W E i)) Finset.univ := by
  rw [Seed.symbol, Gen.circular, rosen_flat]
  congr 1
  · funext i a
    rw [Gen.momenta, rosen_null]
    rfl
  · funext i
    exact circle_eq _ (bw.spin i)

theorem sum_linesC (bw : W.Balanced) (h : m.dome.Hit W E) :
    ∑ i, linesC m W E i = 0 := by
  funext a
  rw [Finset.sum_apply]
  simp only [linesC, Function.comp_apply, ← map_sum, ← Finset.sum_apply]
  rw [(conserve _ _ _ bw h.oval).mpr h]
  simp

def pullP (J : Tree.M ℂ) (i : Quire N) : Tree.V ℂ :=
  Jᵀ *ᵥ linesC m W E i

def pullH (r : ℂ) (J : Tree.M ℂ) (i : Quire N) : Tree.M ℂ :=
  r ^ 2 • (Jᵀ * dyad (edge m W E i) * J)

variable {m W E} {G J : Tree.M ℂ} {r : ℂ}

theorem pull_conserve (bw : W.Balanced) (h : m.dome.Hit W E) :
    Tree.mom (pullP m W E J) Finset.univ = 0 := by
  simp only [Tree.mom, pullP, ← mulVec_sum, sum_linesC _ _ _ bw h, mulVec_zero]

theorem pull_polar (f : Pane G r J) (bw : W.Balanced) (i) :
    Tree.Polar G (pullP m W E J i) (pullH m W E r J i) := by
  rw [pullP, linesC, lines, comp_null]
  unfold pullH edge
  apply f.polar
  rcases bw.spin i with h | h <;> simp [h]

theorem pull_inputs (f : Pane G r J) (bw : W.Balanced) :
    Tree.Inputs G (pullP m W E J) (pullH m W E r J) Finset.univ where
  metric := f.metric
  symm i _ := (pull_polar f bw i).symm
  symbol i _ := symbol (pull_polar f bw i)

theorem pull_amp [Tree.Theory] (f : Pane G r J) (bw : W.Balanced) :
    Tree.amp G (pullP m W E J) (pullH m W E r J) Finset.univ =
      1 / r ^ 2 * Seed.symbol m W E := by
  have g : Tree.Frame (r ^ 2) 1 J Finset.univ flat G (linesC m W E) (pullP m W E J) :=
    ⟨pow_ne_zero _ f.nz, one_ne_zero, f.det, flat_metric, f.eqn, fun _ _ => (one_smul ..).symm⟩
  simpa only [one_pow, seed_eq_amp _ _ _ bw] using
    (g.frameFacts (h' := pullH m W E r J)
      (fun i _ => dyad_symm (edge m W E i)) (fun _ _ => rfl)).amp

end Real

open ZoomCalc Beam

variable [Zoom]

/-- Exact physical-frame data as shadows
of a K interaction. -/
structure Snapshot (p : Plane) (w : Shape K N) (e : Event K N)
    (G : Tree.M ℂ) (P : Quire N → Tree.V ℂ) (H : Quire N → Tree.M ℂ) : Prop where
  g : Shadows (p.rest.gc (slice p (point e))) G
  mom (i) : Shadows (momC p (w i) (point e) (e.V i)) (P i)
  pol (i) : Shadows (polarization p (w i) (point e) (e.V i)) (H i)
  inputs : Tree.Inputs G P H Finset.univ
  conserve : Tree.mom P Finset.univ = 0

private theorem circ_sh {j u v : KC} {l a b}
    (hj : Shadows j l) (hu : Shadows u a) (hv : Shadows v b) :
    Shadows (circ j u v) (circ l a b) :=
  Shade.four .zero .one hj (hu.add (hj.mul hv))

private theorem dyad_sh {x : Tree.V KC} {y} (h : Shadows x y) :
    Shadows (dyad x) (dyad y) :=
  shadows_matrix_iff.mpr fun i j =>
    ((Shadows.ofNat 2).inv (by norm_num)).mul ((h.apply i).mul (h.apply j))

/-- At a target the shadows have nonzero amplitude. -/
theorem snapshot [Stencil] [PlaneTheory] [Tree.Theory] {p : Plane} {t : ℝ}
    {W : Shape ℝ N} {E : Event ℝ N} (f : Landmark p t W E)
    {w : Shape K N} {e : Event K N} (hw : Shadows w W) (he : Shadows e E) :
    ∃ G P H, Snapshot p w e G P H ∧
      (Target p.model W E → Tree.amp G P H Finset.univ ≠ 0) := by
  obtain ⟨r, G, J, g⟩ := Shade.pane_data f.hp (z := point e) he.fst.fst.limited
  have pc := g.pane.map Complex.ofRealHom
  have bw := f.arranged.balanced
  have c := Shade.castM g.jacobian
  have s := TimeShade.of_shadow f.hp he.fst.snd
  refine ⟨_, _, _, ⟨Shade.castM g.g, ?_, ?_, pull_inputs (m := p.model) (E := E) pc bw,
    pull_conserve bw f.hit⟩, ?_⟩
  · intro i
    rw [momC_pull f.hp]
    have l := Shade.lines_sh s hw i (he.snd.apply i)
    have sh : Shadows (algebraMap K KC ∘ Shade.line p w e i) (linesC p.model W E i) :=
      .pi fun k => (l.apply k).ofK
    rw [Shade.line, comp_null] at sh
    exact Shade.mv (Shade.transpose c) sh
  · intro i
    rw [polarization_pull f.hp]
    have y := (hw.apply i).fst.snd.fst
    have d := dyad_sh (circ_sh ((hw.apply i).fst.snd.snd.ofK.mul .I)
      ((he.snd.apply i).add (s.D.mul y)).ofK (s.ratio.mul y).ofK)
    exact (g.scale.ofK.pow 2).smul (((Shade.transpose c).mul d).mul c)
  · intro h
    rw [pull_amp pc bw]
    exact mul_ne_zero (one_div_ne_zero (pow_ne_zero _ pc.nz)) (f.morse.amplitude h)

end Frame
end

/-!
# Continuing the events

See ADS jfabric and the interfaces in `Hits` and `Seed`.

On the monad of a template, continue a real event by implicit
function: we solve the stationary equations in two variables,
on the branches of the real event, using the real Hessian. This
is a weak contraction (need not gain a positive price). As well as
liftability, we get analytic dependence at plane width and lossless
price stability.

This gives precise event correspondences over a window of one
circuit, uniqueness, and capture of approximate events; we
establish `HitsTheory`.
-/

section

open ZoomCalc Set Beam Hits
open ZoomCalc.Cart (size size_nonneg)
open scoped Matrix

variable [Zoom]

/-! ## Monads -/

section
variable {A R : Type} [Reps A R] [AddCommGroup A] [TopologicalSpace R] [AddCommGroup R]
variable [IsTopologicalAddGroup R] [ShadowReps A R] [RepsGroup A R]
variable {x y : A} {r : R}

omit [Zoom] in
theorem close_sh (hx : Shadows x r) (hy : Shadows y r) : Shadows (x-y) 0 := by
  simpa only [sub_self] using hx.sub hy

omit [Zoom] in
theorem of_close_sh (hy : Shadows y r) (h : Shadows (x-y) 0) : Shadows x r := by
  simpa only [zero_add, sub_add_cancel] using h.add hy

variable [Prices A] [ShadowPrice A R]

omit [Zoom] in
theorem thick_monad : Thick {x : A | Shadows x r} :=
  fun _ _ hx hy => of_close_sh hx (mem_disc.mp hy).shadows

end

namespace MonadSolver

variable [GenericTheory] {v : Screen} {r : K}

theorem coord_le (v : Screen) (i : Fin 2) : |v i| ≤ size v := by
  let j : Cart.Index Screen := ⟨i, ()⟩
  exact Cart.abs_coord_le_size v j

theorem size_le (h : ∀ i, |v i| ≤ r) : size v ≤ r :=
  Cart.size_le_iff.mpr ⟨(abs_nonneg _).trans (h 0), fun j => h j.1⟩

theorem size_sh : Shadows (size v) 0 ↔ Shadows v 0 := by
  refine ⟨fun h => .pi fun i => h.of_abs_le (coord_le _ _), fun h => ?_⟩
  have a : Shadows (max |v 0| |v 1|) 0 := by
    simpa using (h.apply 0).abs.max (h.apply 1).abs
  exact Shadows.zero.squeeze a (size_nonneg _) (size_le fun i => by fin_cases i <;> simp)

abbrev RealPt := Fin 2 → ℝ

def fiber (P : RealPt) : Set Screen := {z | Shadows z P}

theorem guard_exists {P : RealPt} {x : Screen} {f : Screen → Screen}
    (hx : x ∈ fiber P) (hy : f x ∈ fiber P) (h : SizeLip (1/2) f (fiber P)) :
    ∃ T, x ∈ T ∧ T ⊆ fiber P ∧ GuardZ (f '' T) T := by
  let d := size (f x - x)
  let b := d + (d + mon 1)
  have bd : d + d < b := add_lt_add_right (lt_add_of_pos_right _ (mon_pos _)) _
  have b0 := (add_nonneg (size_nonneg _) (size_nonneg _)).trans_lt bd
  have db := size_sh.mpr (close_sh hy hx)
  have hb : Shadows b 0 := by
    simpa only [add_zero] using db.add (db.add ((Price.mon 1).high zero_lt_one).shadows)
  have sub : {z | size (z-x) ≤ b} ⊆ fiber P := fun z hz =>
    of_close_sh hx (size_sh.mp (Shadows.zero.squeeze hb (size_nonneg _) hz))
  refine ⟨_, ?_, sub, (GuardZ.ball x b).mono_left ?_⟩
  · simpa only [mem_ofPred, sub_self, Cart.size_zero] using b0.le
  rintro _ ⟨z, hz, rfl⟩
  change size (f z - x) < b
  have hz' := (h.bound (sub hz) hx).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
  rw [← sub_add_sub_cancel _ (f x)]
  exact (Cart.size_add_le _ _).trans_lt (show _ + d < b by linarith only [bd, hz'])

omit [GenericTheory] in
theorem low_gap : Low 0 (1 - (1/2:K)) :=
  (Shadows.one.sub (.div .one (.ofNat 2) (by norm_num))).low (by norm_num)

variable {A R : Type} [Reps A R] [AddCommGroup A] [Prices A] [Arcs A]

def root (P : RealPt) (f : A → Screen → Screen) (a : A) : Screen :=
  fixedZ (f a) (fiber P)

/-- Parametric contraction on a monad, with regularity. -/
structure Stable (t : ℝ) (D : Set A) (P : RealPt) (f : A → Screen → Screen) : Prop where
  slow : Lento t (D ×ˢ fiber P) (Function.uncurry f)
  maps {a} : a ∈ D → MapsTo (f a) (fiber P) (fiber P)
  contracts {a} : a ∈ D → SizeLip (1/2) (f a) (fiber P)

namespace Stable

open Ultra

variable {t : ℝ} {D : Set A} {P : RealPt} {f : A → Screen → Screen} {a b : A} {z : Screen}
variable (h : Stable t D P f)
include h

theorem shrinks (ha : a ∈ D) : ShrinksZ (f a) (fiber P) :=
  (h.contracts ha).shrinks (by norm_num)

/-- Though the guard region may vary wildly within the monad, one
renderer reads the family of fixed points. -/
theorem rendered : ∃ g : Hy (R → RealPt), ∀ {a}, a ∈ D →
    root P f a ∈ fiber P ∧ f a (root P f a) = root P f a ∧
    ∀ {j : Hy R}, Reads a j → Reads (root P f a) (g j) := by
  let x : Screen := K.real ∘ P
  have hx : x ∈ fiber P := Shadows.pi fun _ => .real _
  obtain ⟨F, hF⟩ := h.slow.lifts
  let g : Hy (R → RealPt) := fun j => Render.fixed (fun z => F (j, z)) (rep x)
  refine ⟨@g, ?_⟩
  intro a ha
  obtain ⟨T, hxT, sub, guard⟩ := guard_exists hx (h.maps ha hx) (h.contracts ha)
  have aux (j : Hy R) (hj : Reads a j) :
      root P f a ∈ T ∧ f a (root P f a) = root P f a ∧ Reads (root P f a) (g j) :=
    (h.shrinks ha).spec_render sub guard (g := fun z => F (j, z))
      (fun z hz _ h' => hF (a := (a, z)) ⟨ha, sub hz⟩ (hj.pair h')) hxT (.rep x)
  obtain ⟨hT, eq, _⟩ := aux _ (.rep a)
  exact ⟨sub hT, eq, fun hj => (aux _ hj).2.2⟩

theorem lifts : LiftsOn (root P f) D :=
  let ⟨j, g⟩ := h.rendered
  ⟨@j, fun _ ha _ hy => (g ha).2.2 hy⟩

theorem mem (ha : a ∈ D) : root P f a ∈ fiber P :=
  let ⟨_, g⟩ := h.rendered
  (g ha).1

theorem fixed (ha : a ∈ D) : f a (root P f a) = root P f a :=
  let ⟨_, g⟩ := h.rendered
  (g ha).2.1

theorem eq (ha : a ∈ D) (hz : z ∈ fiber P) (e : f a z = z) : root P f a = z :=
  (h.shrinks ha).eq hz e

theorem error (ha : a ∈ D) (hz : z ∈ fiber P) {q}
    (he : Price q (f a z - z)) : Price q (z - root P f a) := by
  rw [(h.contracts ha).price_iff (by norm_num) low_gap hz (h.mem ha),
    h.fixed ha, sub_self, sub_zero]
  exact he

theorem lips (ha : a ∈ D) (hb : b ∈ D) {q} (hab : Price q (a-b)) :
    Price q (root P f a - root P f b) := by
  apply Price.sub_symm
  apply h.error ha (h.mem hb)
  have p : Price q (root P f b - root P f b) := by rw [sub_self]; exact .zero
  have g : Price q (f a (root P f b) - f b (root P f b)) :=
    h.slow.lips (x := (a, _)) (y := (b, _)) ⟨ha, h.mem hb⟩ ⟨hb, h.mem hb⟩ (hab.pair p)
  rwa [h.fixed hb] at g

/-- Analyticity now uses contraction restricted to price discs. -/
theorem lento [ArcTheory] (ht : 0 ≤ t) : Lento t D (root P f) where
  lifts := h.lifts
  price ha := Shadows.price (h.mem ha)
  lips ha hb e := h.lips ha hb e
  local_hol {a} ha := by
    let U := disc t a ∩ D
    let c := root P f a
    have hc : c ∈ fiber P := h.mem ha
    have sub : disc t c ⊆ fiber P := thick_monad.disc ht _ hc
    have w b (hb : b ∈ U) : WeakDisc t (f b) c := by
      refine .of_sizeLip ?_ ((h.contracts hb.2).mono sub)
        (by norm_num) (by norm_num) low_gap ?_
      · exact h.slow.lifts.comp ((LiftsOn.const b).pair .id) (fun _ hz => ⟨hb.2, sub hz⟩)
      · have close : f b c ∈ disc t (f a c) :=
          h.slow.close (x := (b, c)) (y := (a, c)) ⟨hb.2, hc⟩ ⟨ha, hc⟩
            (by rw [disc_prod]; exact ⟨hb.1, mem_disc_self⟩)
        rwa [show f a c = c from h.fixed ha] at close
    refine (WeakDisc.hol_fixedZ (u := fun _ => c) w (.const c) ?_).congr ?_
    · apply (h.slow.local_hol (x := (a, c)) ⟨ha, hc⟩).mono
      rw [disc_prod]
      exact fun _ hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2, sub hp.2⟩
    · exact fun b hb => (h.eq hb.2 (sub (w b hb).mem) (w b hb).fixed).symm

end Stable

/-! ### A differential criterion -/

theorem small_mv {M : Square} (h : Shadows M 0) (w : Screen) (i) :
    |(M *ᵥ w) i| ≤ 1/2 * size w := by
  have q : Shadows (1/4 : K) (1/4) := .div .one (.ofNat 4) (by norm_num)
  have e (j) : |M i j| ≤ 1/4 :=
    ((h.entry i j).abs.lt q (by norm_num)).le
  have u j : |M i j * w j| ≤ 1/4 * size w :=
    (abs_mul ..).trans_le (mul_le_mul (e j) (coord_le w j) (abs_nonneg _) (by norm_num))
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (abs_add_le ..).trans ((add_le_add (u 0) (u 1)).trans_eq (by rw [← add_mul]; norm_num))

omit [GenericTheory] in
theorem line_change {f : Screen → K} {y w : Screen} {s b : K}
    (h : HasDifZ f (y + s • w) w b) : HasDifZ (fun t => f (y + t • w)) s 1 b := by
  simpa only [HasDifZ, smul_eq_mul, mul_one, add_smul, ← add_assoc] using h

theorem by_mean_value [IntegrationTheory] {P : RealPt} {f : Screen → Screen}
    (lf : LiftsOn f (fiber P)) (M : Screen → Square)
    (h : ∀ z ∈ fiber P, Shadows (M z) 0)
    (hd : ∀ z ∈ fiber P, ∀ w i, HasDifZ (fun z => f z i) z w ((M z *ᵥ w) i)) :
    SizeLip (1/2) f (fiber P) := by
  intro x hx y hy
  let l (s : K) := y + s • (x-y)
  have hl s (hs : Limited s) : l s ∈ fiber P := by
    obtain ⟨_, hs⟩ := hs
    have e := (Shadows.add hy (hs.smul (close_sh hx hy)))
    rwa [smul_zero, add_zero] at e
  have ll : LiftsOn l {s | Limited s} := (.add (.const y) (.smul .id (.const _)))
  apply size_le
  intro i
  have li : LiftsOn (fun s => f (l s) i) {s | Limited s} :=
    ((lf.comp ll (fun _ hs => hl _ hs)).apply i)
  have dif t (ht : Limited t) : HasDifZ (fun s => f (l s) i) t 1 ((M (l t) *ᵥ (x-y)) i) :=
    line_change (f := fun z => f z i) (y := y) (w := x-y) (hd _ (hl t ht) (x-y) i)
  obtain ⟨s, hs, e⟩ := Variation.segment_MVT li dif
  rw [show l 0 = y by simp [l], show l 1 = x by simp [l]] at e
  rw [Pi.sub_apply, e]
  exact small_mv (h _ (hl s hs)) _ _

end MonadSolver

variable {N : ℕ}

namespace Landmark

theorem residual_dif (M : Square) {f : Screen → Screen} {x v b} (h : HasDifZ f x v b) (i) :
    HasDifZ (fun z => z i - (M *ᵥ f z) i) x v (v i - (M *ᵥ b) i) := by
  have a : HasDifZ (fun z : Screen => z i) x v (v i) := (HasDifZ.id (x := x) (v := v)).apply i
  apply a.sub
  simp only [Matrix.mulVec, dotProduct]
  exact .sum fun j _ => Variation.left (.const _) (h.apply j)

open Matrix MonadSolver

section
variable (p : Plane) (W : Shape ℝ N) (E : Event ℝ N)

def precond : Square := ((angleH p W E)⁻¹).map K.real

def solveStep (w : Shape K N) (z : Screen) : Screen :=
  z - precond p W E *ᵥ grad p w (sh_branch E) z

/-- Unique stationary point on the monad. -/
def solvePt : Shape K N → Screen :=
  root (screenPt E) (solveStep p W E)

/-- Continuation of a real event, over the monad of W. -/
def recall (w : Shape K N) : Event K N :=
  field p w (sh_branch E) (solvePt p W E w)

theorem recall_point (w) : point (recall p W E w) = solvePt p W E w :=
  point_field ..

theorem precond_sh : Shadows (precond p W E) (angleH p W E)⁻¹ :=
  shadows_matrix_iff.mpr fun _ _ => Shadows.real _

end

variable {p : Plane} {t : ℝ} {W : Shape ℝ N} {w : Shape K N}
variable {E : Event ℝ N} {e : Event K N} {z : Screen}
variable [Stencil] (f : Landmark p t W E)
include f

theorem unit_precond : IsUnit (precond p W E) := by
  rw [isUnit_iff_isUnit_det]
  refine ((Shade.det (precond_sh ..)).ne_zero ?_).isUnit
  rw [det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero f.det

theorem solve_iff : solveStep p W E w z = z ↔ grad p w (sh_branch E) z = 0 := by
  rw [solveStep, sub_eq_self]
  exact (mulVec_injective_of_isUnit f.unit_precond).eq_iff' (mulVec_zero _)

variable [PlaneTheory]

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [GenericTheory]

theorem stable :
    Stable t {w | Shadows w W} (screenPt E) (solveStep p W E) := by
  let D := {w : Shape K N | Shadows w W} ×ˢ fiber (screenPt E)
  have u := precond_sh p W E
  have slow : Lento t D (Function.uncurry (solveStep p W E)) := by
    have g : Lento t D (fun x => x) :=
      .id fun _ hx => (Shadows.price hx.1).pair (Shadows.price hx.2)
    exact g.snd.sub (.mulVec (.const u.price)
      (.doGrad f.hp g.fst g.snd (fun _ hx => f.regular hx.1 hx.2) _))
  refine ⟨slow, ?_, ?_⟩
  · intro w hw z hz
    have e := Shadows.sub hz (Shade.mv u (f.grad_sh hw hz))
    rwa [mulVec_zero, sub_zero] at e
  intro w hw
  refine by_mean_value ?_ (fun z => 1 - precond p W E * hess p w (sh_branch E) z) ?_ ?_
  · exact slow.lifts.comp ((LiftsOn.const w).pair .id) (fun _ hz => ⟨hw, hz⟩)
  · intro z hz
    have e := Shadows.one.sub (u.mul (f.hess_sh hw hz))
    rwa [nonsing_inv_mul _ f.det.isUnit, sub_self] at e
  · intro z hz v i
    have e := Variation.gradient_change f.hp (f.regular hw hz) (sh_branch E) v
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
    exact residual_dif (precond p W E) e i

variable (hw : Shadows w W)
include hw

theorem solve_sh : Shadows (solvePt p W E w) (screenPt E) := f.stable.mem hw

theorem solve_zero : grad p w (sh_branch E) (solvePt p W E w) = 0 :=
  f.solve_iff.mp (f.stable.fixed hw)

theorem solve_eq (hz : Shadows z (screenPt E)) (h : grad p w (sh_branch E) z = 0) :
    solvePt p W E w = z := f.stable.eq hw hz (f.solve_iff.mpr h)

theorem error (hz : Shadows z (screenPt E)) {q}
    (h : Price q (grad p w (sh_branch E) z)) :
    Price q (z - solvePt p W E w) := by
  apply f.stable.error hw hz
  rw [solveStep, sub_sub_cancel_left, price_neg_iff]
  simpa only [zero_add] using (precond_sh p W E).price.mulVec h

theorem recall_sh : Shadows (recall p W E w) E :=
  f.field_sh hw (f.solve_sh hw)

theorem recall_branch : branches (recall p W E w) = sh_branch E :=
  f.branch_eq (f.recall_sh hw)

theorem recall_hit : p.dome.Hit w (recall p W E w) := by
  let z := solvePt p W E w
  have r := f.regular hw (f.solve_sh hw)
  have g := f.solve_zero hw
  refine ⟨fun i => V_sq (r i).pos.le _, ?_, ?_⟩
  · exact (Variation.map_zero ..).symm.trans (congrFun g 0)
  · have h : rate p (z 1) * coeff p w (recall p W E w) 1 = 0 :=
      (Variation.map_one ..).symm.trans (congrFun g 1)
    have n : rate p (z 1) ≠ 0 := one_div_ne_zero (pow_ne_zero _ (f.hp.ρ_pos _).ne')
    exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left n)

theorem recall_eq' (he : p.dome.Hit w e) (hz : Shadows (point e) (screenPt E))
    (hb : branches e = sh_branch E) :
    recall p W E w = e := by
  rw [recall, f.solve_eq hw hz (hb ▸ grad_zero he), ← hb, field_eq he]

theorem recall_eq (he : p.dome.Hit w e) (sh : Shadows e E) : recall p W E w = e :=
  f.recall_eq' hw he (screen_sh sh) (f.branch_eq sh)

omit hw

theorem recall_slow : Lento t {w | Shadows w W} (recall p W E) :=
  .doField f.hp (.id fun _ hg => Shadows.price hg) (f.stable.lento f.hp.nonneg)
    (fun _ hg => f.regular hg (f.solve_sh hg)) _

theorem continues : Continues p t W E (recall p W E) where
  lifts := f.recall_slow.lifts
  hol hg := (f.recall_slow.slow (thick_monad.disc f.hp.nonneg)).hol hg
  hit hg := f.recall_hit hg
  shadow hg := f.recall_sh hg
  lips := f.recall_slow.lips

end Landmark

/-! ## Cataloguing events -/

variable [Stencil] {p : Plane} {t : ℝ} {c : K}
variable {W : Shape ℝ N} {w : Shape K N} {e : Event K N}

/-- Fix the cut and template data to obtain an index set good
for the whole monad. -/
structure Album (p : Plane) (t : ℝ) (N : ℕ) (c : K) where
  W : Shape ℝ N
  sheet : Sheet p t W
  C : ℝ
  sh : Shadows c C
  cut : Cut p.model W C

namespace Album

variable (a : Album p t N c)

@[ext] structure Index where
  pt : Event ℝ N
  hit : p.model.dome.Hit a.W pt
  arc : pt.s ∈ Ioo a.C (a.C + 2*Real.pi)

instance : Fintype a.Index := by
  have s := a.sheet.morse.finite a.C (a.C + 2*Real.pi)
  have h : (range (Index.pt (a := a))).Finite :=
    s.subset (range_subset_iff.mpr fun i => ⟨i.hit, Ioo_subset_Icc_self i.arc⟩)
  have : Finite a.Index := (finite_range_iff (fun _ _ => Index.ext)).mp h
  exact Fintype.ofFinite _

def mark (w : Shape K N) (i : a.Index) : Event K N := Landmark.recall p a.W i.pt w

theorem event (i : a.Index) : Landmark p t a.W i.pt := a.sheet.at_hit i.hit

theorem gap (i j : a.Index) : |i.pt.s - j.pt.s| < 2*Real.pi := by
  obtain ⟨_, _⟩ := i.arc
  obtain ⟨_, _⟩ := j.arc
  rw [abs_lt]
  constructor <;> linarith

theorem upper : Shadows (c + 2*K.pi) (a.C + 2*Real.pi) := a.sh.add Plane.shadows_two_pi

variable [PlaneTheory]

theorem target : ∃ i : a.Index, Target p.model a.W i.pt := by
  obtain ⟨E, h⟩ := a.sheet.template
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos E.s a.C
  have h' := a.sheet.kit.period h (s := E.s - m • (2*Real.pi))
    ⟨-m, by simp [sub_eq_add_neg]⟩
  have g := a.sheet.at_hit (a.sheet.kit.hit h')
  exact ⟨⟨_, g.hit, g.in_open a.cut (Ico_subset_Icc_self hm)⟩, h'⟩

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [GenericTheory] (hw : Shadows w a.W)
include hw

theorem shadow (i : a.Index) : Shadows (a.mark w i) i.pt := (a.event i).recall_sh hw

theorem inj : Function.Injective (a.mark w) := by
  intro i j h
  apply Index.ext
  have sh := a.shadow hw i
  rw [h] at sh
  exact sh.uniq (a.shadow hw j)

theorem mem (i : a.Index) : a.mark w i ∈ events p w c :=
  have h := (a.shadow hw i).fst.snd
  ⟨(a.event i).recall_hit hw, a.sh.lt h i.arc.1, h.lt a.upper i.arc.2⟩

theorem covers (h : p.dome.Hit w e) {s} (hs : s ∈ Icc c (c + 2*K.pi))
    (sh : Shadows (s - e.s) 0) : e ∈ range (a.mark w) := by
  have b := (a.sh.limited.squeeze a.upper.limited hs.1 hs.2).sub sh.limited
  rw [sub_sub_cancel] at b
  obtain ⟨E, f, he⟩ := a.sheet.landmark hw b h
  have g := of_close_sh he.fst.snd sh
  exact ⟨⟨_, f.hit, f.in_open a.cut ⟨a.sh.le g hs.1, g.le a.upper hs.2⟩⟩, f.recall_eq hw h he⟩

theorem range_eq : range (a.mark w) = events p w c :=
  Subset.antisymm (range_subset_iff.mpr (a.mem hw))
    fun _ h => a.covers hw h.1 (Ioo_subset_Icc_self h.2) (by rw [sub_self]; exact .zero)

theorem window : Hits.Window p w c where
  finite := by rw [← a.range_eq hw]; exact finite_range _
  clean h hs sh := by rw [← a.range_eq hw]; exact a.covers hw h hs sh
  limited he := by
    rw [← a.range_eq hw] at he
    obtain ⟨_, rfl⟩ := he
    exact (a.shadow hw _).limited

end Album

omit [Stencil] [Zoom] in
theorem close_sh' {A R : Type} [Reps A R] [AddCommGroup A] [TopologicalSpace R] [AddCommGroup R]
    [IsTopologicalAddGroup R] [ShadowReps A R] [RepsGroup A R] {x y : A} {r : R}
    (hx : Shadows x r) (h : Shadows (x-y) 0) : Shadows y r := by
  simpa only [sub_zero, sub_sub_cancel] using hx.sub h

namespace Sheet

open Landmark

variable [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [GenericTheory]

theorem facts (f : Sheet p t W) (hw : Shadows w W) : Facts p w W where
  good := f.good hw
  charge := f.charge hw
  mass := f.mass hw
  total := f.total hw
  station he hs :=
    let ⟨_, g, h⟩ := f.landmark hw hs he
    g.station hw h
  unique he hs hu sh :=
    let ⟨_, g, h⟩ := f.landmark hw hs he
    (g.recall_eq hw he h).symm.trans (g.recall_eq hw hu (close_sh' h sh))
  unique_branch he hs hu hb sh :=
    let ⟨_, g, h⟩ := f.landmark hw hs he
    (g.recall_eq hw he h).symm.trans
      (g.recall_eq' hw hu (close_sh' (screen_sh h) sh) (hb.symm.trans (g.branch_eq h)))
  shadow he hs := Shade.shadow_hit f.hp hw hs he
  capture hs hr _ _ hq hg := by
    obtain ⟨_, g, h, rfl⟩ := f.of_grad hw hs hr (hg.high hq).shadows
    exact ⟨_, g.recall_hit hw, g.recall_branch hw,
      by rw [recall_point]; exact g.error hw h hg⟩
  window sh cut := Album.window ⟨_, f, _, sh, cut⟩ hw

end Sheet

end

section

open ZoomCalc

theorem hitsTheory [PlaneTheory] [Stencil] [StencilLaw] [SeedTheory] [ArcTheory]
    [IntegrationTheory] [ElemTheory] [TransferTheory] [FilterTheory] [GenericTheory] :
    HitsTheory where
  calculus hp := Variation.calculus hp
  facts hp hw := (Sheet.mk' hp hw).facts
  continues hp hw h := ⟨_, ((Sheet.mk' hp hw).at_hit h).continues⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.hitsTheory

end

/-! ## Mixed phase variation

On the continued branch, vary action by two increments, of
order 1/λ at some positive power scale λ. We consider mixed
difference of the critical value, times λ². We obtain its shadow
by the mixed-difference theorem in Tone, since in the monad the
critical-value Hessian has constant shadow. This bilinear form
of the two variations distinguishes events; it is the key input
for the noncancellation lemma.
-/

open ZoomCalc Set Beam Hits
open scoped Matrix

variable [Zoom] {N : ℕ}

namespace Landmark

/-- Action increments. -/
def alter (w : Shape K N) (d : Quire N → K) : Shape K N :=
  fun i => ((w i).1, (w i).I + d i)

/-- Critical phase on a continued branch. -/
def critical (p : Plane) (W : Shape ℝ N) (E : Event ℝ N) (w : Shape K N) :=
  phi p w (sh_branch E) (solvePt p W E w)

theorem alter_zero (w : Shape K N) : alter w 0 = w :=
  funext fun _ => Prod.ext rfl (add_zero _)

theorem alter_add (w : Shape K N) (d u : Quire N → K) :
    alter (alter w d) u = alter w (d + u) :=
  funext fun _ => Prod.ext rfl (add_assoc ..)

variable {p : Plane} {t : ℝ} {W : Shape ℝ N} {w : Shape K N}
variable {E : Event ℝ N} {d u : Quire N → K}

theorem alter_sh (hw : Shadows w W) (hd : Shadows d 0) : Shadows (alter w d) W := by
  refine .pi fun i => (hw.apply i).fst.pair ?_
  simpa using (hw.apply i).snd.add (hd.apply i)

theorem smul_sh (hd : Shadows d 0) {x : K} (hx : Limited x) : Shadows (x • d) 0 := by
  obtain ⟨_, hx⟩ := hx
  simpa using hx.smul hd

variable [Stencil] [PlaneTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [GenericTheory]
variable (f : Landmark p t W E)
include f

theorem critical_eq (hw : Shadows w W) :
    critical p W E w = value p w (recall p W E w) := by
  rw [value, f.recall_branch hw, recall_point]; rfl

theorem critical_lento : Lento t {w | Shadows w W} (critical p W E) :=
  Lento.doPhi f.hp (.id fun _ hx => Shadows.price hx)
    (f.stable.lento f.hp.nonneg) (fun _ hx => f.regular hx (f.solve_sh hx)) _

theorem route (hw : Shadows w W) (hd : Shadows d 0) :
    let k (x : K) := alter w (x • d)
    Variation.Route p t k (fun x => solvePt p W E (k x)) (sh_branch E) d := by
  intro k
  let D := {x : K | Limited x}
  have sk x (hx : x ∈ D) : Shadows (k x) W := alter_sh hw (smul_sh hd hx)
  have lk : Lento t D k := by
    have h := Lento.id (D := D) (w := t) (fun _ hx => Limited.price hx)
    exact .pi fun i => (.pair (.const (hw.apply i).price.fst)
      (.add (.const (hw.apply i).price.snd) (h.mul (.const (hd.apply i).price))))
  exact {
    shapes := lk
    points := (f.stable.lento f.hp.nonneg).comp lk (fun x => sk x)
    regular x hx := f.regular (sk x hx) (f.solve_sh (sk x hx))
    stationary x hx := coeff_zero (f.recall_hit (sk x hx))
    det x hx := f.L_ne (sk x hx) (f.recall_sh (sk x hx))
    actions x _ i := ⟨.const (w i).y, .const (w i).q, by
      have h := Variation.right (HasDifZ.id (x := x) (v := 1)) (.const (d i))
      exact ((HasDifZ.const (w i).I).add h).congr_value (by simp)⟩
  }

theorem mixed_diff (hw : Shadows w W) (hd : Shadows d 0) (hu : Shadows u 0) :
    let val := critical p W E
    ∃ M, Shadows M (bend p W E) ∧
      val (alter w (d + u)) - val (alter w d) - (val (alter w u) - val w) =
        d ⬝ᵥ M *ᵥ u := by
  intro val
  let k (x y : K) := alter w (x • d + y • u)
  let z x y := solvePt p W E (k x y)
  have row y (hy : Limited y) :
      Variation.Route p t (fun x => k x y) (fun x => z x y) (sh_branch E) d := by
    unfold z k
    simp_rw [add_comm _ (y • u), ← alter_add]
    exact f.route (alter_sh hw (smul_sh hu hy)) hd
  have col x (hx : Limited x) :
      Variation.Route p t (k x) (z x) (sh_branch E) u := by
    unfold z k
    simp_rw [← alter_add]
    exact f.route (alter_sh hw (smul_sh hd hx)) hu
  obtain ⟨x, y, hx, hy, h⟩ := Variation.rectangle f.hp row col
  have sk : Shadows (k x y) W := alter_sh hw
    (by simpa using (smul_sh hd hx).add (smul_sh hu hy))
  refine ⟨_, f.bend_sh sk (f.recall_sh sk), ?_⟩
  change val (k 1 1) - val (k 1 0) - (val (k 0 1) - val (k 0 0)) = _ at h
  simp only [k, one_smul, zero_smul, add_zero, zero_add, alter_zero] at h
  exact h

/-- With increments also known on a finer scale, read the mixed variation there. -/
theorem mixed_sh (hw : Shadows w W) (hd : Shadows d 0) (hu : Shadows u 0)
    {s : K} {X Y} (hx : Shadows (s • d) X) (hy : Shadows (s • u) Y) :
    let val := critical p W E
    Shadows (s^2 * (val (alter w (d+u)) - val (alter w d) - (val (alter w u) - val w)))
      (X ⬝ᵥ bend p W E *ᵥ Y) := by
  dsimp only
  obtain ⟨_, h, e⟩ := f.mixed_diff hw hd hu
  rw [e]
  have g := Shade.dot hx (Shade.mv h hy)
  rwa [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at g

end Landmark

namespace Album

variable {p : Plane} {t : ℝ} {c : K} [Stencil]
variable (a : Album p t N c)

theorem distinguish {i j : a.Index} (ne : i ≠ j) :
    ∃ r s : Fin 5, r ≠ s ∧
      Landmark.bend p a.W i.pt (.inl r) (.inl s) ≠ Landmark.bend p a.W j.pt (.inl r) (.inl s) := by
  obtain ⟨r, s, h, neq⟩ := a.sheet.morse.distinguish i.hit j.hit
    (mt Index.ext ne) (a.gap i j)
  refine ⟨r, s, h, ?_⟩
  simpa [Landmark.bend, Variation.curvature, h, a.sheet.arranged.charge] using neq

abbrev ChirpForm (J : Type) := (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ

variable {J : Type} (k : Fin 5 → J)

/-- Map level variations on selected variables into principal actions. -/
def ravel (X : J → ℝ) : Quire N → ℝ
  | .inl i => X (k i) / |(a.W (.inl i)).q|
  | .inr _ => 0

def pull : (J → ℝ) →ₗ[ℝ] (Quire N → ℝ) where
  toFun := a.ravel k
  map_add' x y := by funext j; cases j <;> simp [ravel, add_div]
  map_smul' r x := by funext j; cases j <;> simp [ravel, mul_div_assoc]

/-- Chirp form on selected variables at an event. -/
def twist (i : a.Index) : ChirpForm J :=
  LinearMap.mk₂ ℝ (fun x y => a.pull k x ⬝ᵥ Landmark.bend p a.W i.pt *ᵥ a.pull k y)
    (by intros; rw [map_add, add_dotProduct])
    (by intros; rw [map_smul, smul_dotProduct])
    (by intros; rw [map_add, Matrix.mulVec_add, dotProduct_add])
    (by intros; rw [map_smul, Matrix.mulVec_smul, dotProduct_smul])

theorem twist_eq (i : a.Index) (X Y : J → ℝ) :
    a.twist k i X Y = a.ravel k X ⬝ᵥ Landmark.bend p a.W i.pt *ᵥ a.ravel k Y := rfl

section
variable [DecidableEq J]

theorem single_zero {j} (h : j ∉ range k) (r) :
    a.ravel k (Pi.single j r) = 0 := by
  funext x
  cases x with
  | inr => rfl
  | inl y =>
    have ne : k y ≠ j := fun e => h ⟨y, e⟩
    simp [ravel, ne]

theorem single_one (hk : Function.Injective k) (x) :
    a.ravel k (Pi.single (k x) |(a.W (.inl x)).q|) = Pi.single (.inl x) 1 := by
  funext j
  cases j with
  | inr => simp [ravel]
  | inl y =>
    obtain rfl | ne := eq_or_ne y x
    · simp [ravel, a.sheet.arranged.charge]
    · simp [ravel, ne, hk.ne ne]

theorem twist_ne (hk : Function.Injective k) {i j : a.Index} (ne : i ≠ j) :
    ∃ x y r s, x ≠ y ∧
      a.twist k i (Pi.single (k x) r) (Pi.single (k y) s) ≠
        a.twist k j (Pi.single (k x) r) (Pi.single (k y) s) := by
  obtain ⟨x, y, h, g⟩ := a.distinguish ne
  refine ⟨x, y, |(a.W (.inl x)).q|, |(a.W (.inl y)).q|, h, ?_⟩
  simpa [twist_eq, a.single_one k hk] using g

end

theorem twist_injective (hk : Function.Injective k) : Function.Injective (a.twist k) := by
  classical
  intro i j h
  by_contra ne
  obtain ⟨_, _, _, _, _, g⟩ := a.twist_ne k hk ne
  rw [h] at g
  exact g rfl

end Album

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
