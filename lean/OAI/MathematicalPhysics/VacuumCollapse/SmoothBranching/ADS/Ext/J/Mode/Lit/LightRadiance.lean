module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Light-gauge calculations

Following F E2 "The light gauge". At nonzero axial frequency, the
projected linearized Einstein density on a plane in light gauge
has triangular pivots proportional to squared axial frequency.
The remaining two equations give scalar wave operators with spin.

The calculations use the Ricci variation formula from
`B.EE.Geometry`. Key simplifications are geometric: ∂U parallel;
flatness on the screen (meaning: curvature with all entries there
vanishes); circular polarization diagonalizing the connection induced
on screen tensors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped ZoomCalc.KRing

section
open ZoomCalc Cal EE.Spot
open scoped Matrix

variable [Zoom]

/-- Plane geometry facts used here. -/
structure Radiance (p : Plane) : Prop where
  manifold (X) : IsMetricAt p.rest.gc X
  inv (X) (i j) : (p.rest.gc X)⁻¹ i j = p.cometric X i j
  volume (X) : p.rest.mu X = p.A (X 3)
  gamma (X) (i j k) : christ p.rest.gc X i j k = p.gamma X i j k
  vac (X) : ricci p.rest.gc X = 0
  nz (s) : p.A s ≠ 0
  clock (s) : p.clockRate s ≠ 0
  nice (X : K4) : Cal.nice (fun Y => (p.A (Y 3) : KC)) X
  d (i) (X : K4) : D i (fun Y => (p.A (Y 3) : KC)) X =
    if i = 3 then ((difZ p.A (X 3) 1 : K) : KC) else (0 : KC)

/-- Hypotheses on a light variation at a frequency. -/
structure Ray (l : Label) (f : MF) : Prop extends Pinned 1 f where
  nice (X) : niceM f X
  dy (X) (i j) : D 0 (fun Y => f Y i j) X = KC.I * l.b * f X i j
  du (X) (i j) : D 1 (fun Y => f Y i j) X = KC.I * l.q * f X i j

variable {p : Plane} {l : Label} {f : MF}
local notation "g" => p.rest.gc

theorem Ray.atX (h : Ray l f) (X) : IsSymmAt f X :=
  ⟨h.nice X, Filter.Eventually.of_forall h.sym⟩

theorem Ray.flip (h : Ray l f) (X) (i j) : f X i j = f X j i :=
  (h.sym X).apply _ _

theorem Ray.col (h : Ray l f) (X) (i) : f X i 1 = 0 :=
  (h.flip ..).trans (h.row ..)

/-! ### Curvature on the parallel hyperplane -/

namespace Radiance
variable (r : Radiance p)
include r

theorem parallel (X) (i j) : christ g X i j 1 = 0 := by
  rw [r.gamma, p.gamma_one_right]
  exact KC.ofK_zero

theorem parallel' (X) (i j) : christ g X i 1 j = 0 := by
  rw [r.gamma, p.gamma_one_left]
  exact KC.ofK_zero

theorem ds (X) (i j) : christ g X 3 i j = 0 := by
  rw [r.gamma, p.gamma_last]
  exact KC.ofK_zero

omit r [Zoom] in
private theorem three {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, i ≠ 3 → P i := Plane.byFour (fun _ => h0) (fun _ => h1) (fun _ => h2)
      (fun h => (h rfl).elim)

theorem modU (X) {i j k} (hi : i ≠ 1) (hj : j ≠ 3) (hk : k ≠ 3) :
    christ g X i j k = 0 := by
  rw [r.gamma, KC.ofK_eq_zero]
  revert i; apply Plane.byFour
  · intro _
    revert j; apply three <;> revert k <;> apply three <;> rfl
  · exact fun h => (h rfl).elim
  · intro _
    revert j; apply three <;> revert k <;> apply three <;> rfl
  · exact fun _ => rfl

omit r in
private theorem metric (p : Plane) (X) (i j) :
    p.rest.gc X i j = p.metric X i j := rfl

variable [ZoomTheory]

theorem up (X) (i j k s) :
    riemannUp g X i j k s =
     D k (fun Y => christ g Y i s j) X - D s (fun Y => christ g Y i k j) X +
       ∑ a, (christ g X i k a * christ g X a s j - christ g X i s a * christ g X a k j) := by
  rw [(r.manifold X).D_christ, (r.manifold X).D_christ]
  rfl

omit r [ZoomTheory] in
private theorem lower (X) (i j k s) :
    riemann g X i j k s = ∑ a, g X i a * riemannUp g X a j k s := rfl

theorem upS (X) (j k s) : riemannUp g X 3 j k s = 0 := by
  rw [r.up]
  simp only [r.ds, zero_mul, sub_zero, D_const, Finset.sum_const_zero, add_zero]

theorem lowerU (X) (j k s) : riemann g X 1 j k s = 0 := by
  rw [lower, Fin.sum_univ_four, r.upS]
  simp only [metric, Plane.metric, Matrix.of_apply, Plane.getFour, KC.ofK_zero,
    zero_mul, mul_zero, add_zero]

theorem upFlat (X) {i j k s} (hi : i ≠ 1) (hj : j ≠ 3) (hk : k ≠ 3) (hs : s ≠ 3) :
    riemannUp g X i j k s = 0 := by
  rw [r.up, funext (r.modU · hi hs hj), funext (r.modU · hi hk hj),
    D_const, D_const, sub_zero, zero_add]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a = 1
  · rw [ha, r.parallel, r.parallel, zero_mul, zero_mul, sub_zero]
  · rw [r.modU X ha hs hj, r.modU X ha hk hj, mul_zero, mul_zero, sub_zero]

theorem lowerFlat (X) {i j k s} (hi : i ≠ 3) (hj : j ≠ 3) (hk : k ≠ 3) (hs : s ≠ 3) :
    riemann g X i j k s = 0 := by
  rw [lower]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a = 1
  · have m : g X i 1 = 0 := by
      rw [metric, KC.ofK_eq_zero]
      revert i; apply three <;> rfl
    rw [ha, m, zero_mul]
  · rw [r.upFlat X ha hj hk hs, mul_zero]

theorem upU (X) (i j s) : riemannUp g X i j 1 s = 0 := by
  have e : ∑ a, (g X)⁻¹ i a * riemann g X a j 1 s = riemannUp g X i j 1 s :=
    (r.manifold X).isMetric.raise_riemann (dm g X) (ddm g X) i j 1 s
  rw [← e]
  apply Finset.sum_eq_zero
  intro a _
  rw [(r.manifold X).riemann_isCurv.swap, r.lowerU, mul_zero]

end Radiance

/-- Raise one index by the plane metric. -/
def mix (p : Plane) (X : K4) (i : Fin 4) (v : Fin 4 → KC) : KC :=
  ![(1 / (p.A (X 3) ^ 2)) • v 0 + (-p.f (X 3) * X 2) • v 1,
    (-p.f (X 3) * X 2) • v 0 + (p.k (X 3) * X 2 ^ 2) • v 1 + v 3,
    v 2, v 1] i

namespace Radiance
variable (r : Radiance p)
include r

theorem sum_one (X) (i) (v : Fin 4 → KC) :
    (∑ a, (g X)⁻¹ i a * v a) = mix p X i v := by
  rw [Fin.sum_univ_four]
  simp only [r.inv]
  revert i; apply Plane.byFour <;>
    simp only [Plane.cometric, mix, Matrix.of_apply, Plane.getFour, KC.ofK_zero,
      KC.ofK_one, zero_mul, zero_add, one_mul, add_zero] <;> kring +merge

theorem contract (X) (T : Fin 4 → Fin 4 → KC) :
    (∑ a, ∑ b, (g X)⁻¹ a b * T a b) =
     (1 / (p.A (X 3) ^ 2)) • T 0 0 + (-p.f (X 3) * X 2) • T 0 1 +
     ((-p.f (X 3) * X 2) • T 1 0 + (p.k (X 3) * X 2 ^ 2) • T 1 1 + T 1 3) +
     T 2 2 + T 3 1 := by
  simp only [r.sum_one, Fin.sum_univ_four, mix, Plane.getFour]

variable [ZoomTheory]

theorem raised (X) (T : KM) (i j) :
    EE.raise (g X)⁻¹ T i j = mix p X j (fun b => mix p X i (fun a => T a b)) := by
  rw [EE.raise, Matrix.mul_apply, ← r.sum_one]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm, (r.manifold X).isSymm.inv.apply, Matrix.mul_apply, r.sum_one]

variable (h : Ray l f)
include h

theorem raiseLast (X) (i) :
    EE.raise (g X)⁻¹ (f X) i 3 = 0 ∧ EE.raise (g X)⁻¹ (f X) 3 i = 0 := by
  simp only [r.raised]
  change mix p X i (fun a => f X a 1) = 0 ∧ mix p X i (fun b => f X 1 b) = 0
  simp only [h.row, h.col, ← r.sum_one, mul_zero, Finset.sum_const_zero, and_self]

/-- Ricci variation, restricted to the screen or null slot.
The curvature term drops out. -/
theorem ric [EE.Theory] (X) (i j) (hij : i = 1 ∨ (i ≠ 3 ∧ j ≠ 3)) :
    2 * linRicci g f X i j =
      -wave g f X i j + deform g (bGauge g f) X i j := by
  have e : EE.riemannAct (g X)⁻¹ (riemann g X) (f X) i j = 0 := by
    rw [EE.riemannAct, Matrix.of_apply]
    refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero fun b _ => ?_)
    rcases hij with rfl | ⟨hi, hj⟩
    · rw [r.lowerU, zero_mul]
    by_cases ha : a = 3
    · rw [ha, (r.raiseLast h X b).2, mul_zero]
    by_cases hb : b = 3
    · rw [hb, (r.raiseLast h X a).1, mul_zero]
    rw [r.lowerFlat X hi ha hj hb, zero_mul]
  change ((2 : KC) • linRicci g f X) i j = _
  rw [(r.manifold X).linRicci_wave (h.atX X), r.vac, EE.ricciAct,
    zero_mul, zero_mul, mul_zero, add_zero, add_zero, Matrix.sub_apply, Matrix.smul_apply,
    e, smul_zero, sub_zero]
  rfl

end Radiance

/-! ### Connection and divergence -/

private theorem nabla_eq (X) (a i j) :
    nabla g f X a i j =
      D a (fun Y => f Y i j) X -
        ∑ k, (christ g X k a i * f X k j + christ g X k a j * f X i k) := rfl

namespace Radiance
variable (r : Radiance p) (h : Ray l f)
include r h

theorem nabla_U (X) (i j) :
    nabla g f X 1 i j = KC.I * l.q * f X i j := by
  simp only [nabla_eq, r.parallel', zero_mul, add_zero, Finset.sum_const_zero, sub_zero,
    h.du]

theorem nabla_row [ZoomTheory] (X) (a j) :
    nabla g f X a 1 j = 0 := by
  simp only [nabla_eq, r.parallel, h.row, D_const, zero_mul, mul_zero, add_zero,
    Finset.sum_const_zero, sub_zero]

theorem nabla_col [ZoomTheory] (X) (a i) :
    nabla g f X a i 1 = 0 := by
  simp only [nabla_eq, r.parallel, h.col, D_const, zero_mul, mul_zero, add_zero,
    Finset.sum_const_zero, sub_zero]

/-- Connection action reduced to screen terms. -/
theorem nabla_short (X) (a i j) :
    nabla g f X a i j =
      D a (fun Y => f Y i j) X -
        (christ g X 0 a i * f X 0 j + christ g X 0 a j * f X i 0 +
          (christ g X 2 a i * f X 2 j + christ g X 2 a j * f X i 2)) := by
  simp only [nabla_eq, Fin.sum_univ_four, h.row, h.col, r.ds, mul_zero, zero_mul, add_zero]

theorem nabla_flat (X) {a i j} (ha : a ≠ 3) (hi : i ≠ 3) (hj : j ≠ 3) :
    nabla g f X a i j = D a (fun Y => f Y i j) X := by
  rw [r.nabla_short h, r.modU X (by decide) ha hi, r.modU X (by decide) ha hj,
    r.modU X (by decide) ha hi, r.modU X (by decide) ha hj]
  simp only [zero_mul, add_zero, sub_zero]

variable [ZoomTheory]

/-- Reduced divergence before the last-slot connection. -/
private theorem div_short (X) (j) :
    divCov g f X j =
      (1 / p.A (X 3) ^ 2) • nabla g f X 0 0 j +
      ((-p.f (X 3) * X 2) • (KC.I * l.q * f X 0 j) + KC.I * l.q * f X 3 j) +
      nabla g f X 2 2 j := by
  have c := r.contract X (fun a b => nabla g f X a b j)
  simp only [r.nabla_row h, smul_zero, add_zero] at c
  rw [r.nabla_U h, r.nabla_U h] at c
  exact c

end Radiance

/-- The Y frequency in the screen frame, divided by A. -/
def drift (p : Plane) (l : Label) (X : K4) : K :=
  (l.b - p.B (X 3) * X 2 * l.q) / p.A (X 3) ^ 2

namespace Radiance
variable (r : Radiance p) (h : Ray l f)
include r h

theorem trace (X) :
    EE.pair (g X)⁻¹ (f X) = (1 / p.A (X 3) ^ 2) • f X 0 0 + f X 2 2 := by
  simpa only [EE.pair, h.row, h.col, smul_zero, add_zero] using r.contract X (f X)

variable [ZoomTheory]

theorem div_flat (X) {j} (hj : j ≠ 3) :
    divCov g f X j =
      D 2 (fun Y => f Y 2 j) X + KC.I * drift p l X * f X 0 j + KC.I * l.q * f X 3 j := by
  rw [r.div_short h, r.nabla_flat h X (by decide) (by decide) hj, h.dy,
    r.nabla_flat h X (by decide) (by decide) hj]
  unfold drift Plane.f
  kring +merge

theorem div_row (X) : divCov g f X 1 = 0 := by
  rw [r.div_flat h X (by decide)]
  simp only [h.col, D_const, mul_zero, add_zero]

theorem div_last (X) :
    divCov g f X 3 =
      D 2 (fun Y => f Y 2 3) X + KC.I * drift p l X * f X 0 3 + KC.I * l.q * f X 3 3 -
        (difZ p.A (X 3) 1 / p.A (X 3) ^ 3) • f X 0 0 := by
  rw [r.div_short h, r.nabla_short h, r.nabla_short h, h.dy, h.flip X 2 0]
  simp only [r.gamma, Plane.gamma, Plane.getFour, KC.ofK_zero, zero_mul, zero_add, add_zero]
  unfold drift Plane.f
  kring +merge

theorem trace_du (X) :
    Cal.nice (fun Y => EE.pair (g Y)⁻¹ (f Y)) X ∧
    D 1 (fun Y => EE.pair (g Y)⁻¹ (f Y)) X = KC.I * l.q * EE.pair (g X)⁻¹ (f X) := by
  have t (Y) : EE.pair (g Y)⁻¹ (f Y) =
      ((p.A (Y 3) : KC) ^ 2)⁻¹ * f Y 0 0 + f Y 2 2 := by rw [r.trace h]; kring +merge
  simp only [t]
  have e : (p.A (X 3) : KC) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (KC.ofK_eq_zero _).mp (r.nz _))
  have a := ((r.nice X).pow 2).inv e
  have m := a.mul (h.nice X 0 0)
  refine ⟨m.add (h.nice X ..), ?_⟩
  rw [D_add m (h.nice X ..), D_mul a (h.nice X ..), D_inv ((r.nice X).pow _) e,
    D_pow (r.nice X), r.d, ite_eq_right (by decide), mul_zero, h.du, h.du]
  kring +merge

variable [EE.Theory]

omit r h [EE.Theory] [ZoomTheory] in
private theorem half : (EE.half : KC) = 2⁻¹ := by
  rw [EE.half, map_inv₀, map_ofNat]

theorem gauge (X) (i) :
    bGauge g f X i = divCov g f X i - 2⁻¹ * D i (fun Y => EE.pair (g Y)⁻¹ (f Y)) X := by
  rw [(r.manifold X).bGauge_eq (h.nice X), half]
  rfl

theorem gauge_row (X) :
    bGauge g f X 1 = (-(KC.I * (l.q : KC)) / 2) * EE.pair (g X)⁻¹ (f X) := by
  rw [r.gauge h, r.div_row h, (r.trace_du h X).2]
  kring +merge

theorem gauge_free (ht : ∀ X, EE.pair (g X)⁻¹ (f X) = 0) (X) (i) :
    bGauge g f X i = divCov g f X i := by
  rw [r.gauge h, funext ht, D_const, mul_zero, sub_zero]

end Radiance

/-! ### The tensor wave -/

private theorem second_eq (X) (a b i j) :
    second g f X a b i j =
      D a (fun Y => nabla g f Y b i j) X -
        ∑ k, (christ g X k a b * nabla g f X k i j +
          christ g X k a i * nabla g f X b k j +
          christ g X k a j * nabla g f X b i k) := rfl

private theorem wave_eq (X) (i j) :
    wave g f X i j = ∑ a, ∑ b, (g X)⁻¹ a b * second g f X a b i j := by
  simp only [wave, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

namespace Radiance
variable [ZoomTheory] (r : Radiance p) (h : Ray l f)
include r h

theorem wave_row (X) (j) : wave g f X 1 j = 0 := by
  simp only [wave_eq, second_eq, r.nabla_row h, r.parallel, mul_zero, zero_mul, add_zero,
    D_const, Finset.sum_const_zero, sub_zero]

theorem second_U (X) (a i j) :
    second g f X a 1 i j = KC.I * l.q * nabla g f X a i j := by
  rw [second_eq]
  simp only [r.nabla_U h, r.parallel, zero_mul, zero_add]
  rw [D_const_mul _ (h.nice X ..), nabla_eq, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by kring +merge

theorem second_flat (X) {a i j} (ha : a ≠ 3) (hi : i ≠ 3) (hj : j ≠ 3) :
    second g f X a a i j =
      D a (D a (fun Y => f Y i j)) X -
        christ g X 1 a a * (KC.I * l.q * f X i j) := by
  rw [second_eq, funext (fun Y => r.nabla_flat h Y ha hi hj)]
  congr 1
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [r.nabla_U h, r.nabla_row h, r.nabla_col h, mul_zero, mul_zero, add_zero, add_zero]
  intro k _ hk
  rw [r.modU X hk ha ha, r.modU X hk ha hi, r.modU X hk ha hj,
    zero_mul, zero_mul, zero_mul, add_zero, add_zero]

variable [EE.Theory]

theorem second_U' (X) (a i j) :
    second g f X 1 a i j = KC.I * l.q * nabla g f X a i j := by
  rw [← r.second_U h, ← sub_eq_zero, (r.manifold X).second_comm (h.nice X)]
  simp only [r.upU, zero_mul, add_zero, Finset.sum_const_zero, neg_zero]

/-- On screen components, the wave operator only needs the screen components.
It reduces to a scalar operator except that the s derivative is covariant. -/
theorem wave_flat (X) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    wave g f X i j =
      D 2 (D 2 (fun Y => f Y i j)) X -
      (((l.b - p.B (X 3) * X 2 * l.q) / p.A (X 3)) ^ 2 -
        p.C (X 3) * X 2 ^ 2 * l.q ^ 2) • f X i j +
      KC.I * l.q * (2 * nabla g f X 3 i j +
        (difZ p.A (X 3) 1 / p.A (X 3)) • f X i j) := by
  rw [wave_eq, r.contract X (fun a b => second g f X a b i j)]
  simp only [r.second_U h, r.second_U' h, r.nabla_U h,
    r.second_flat h X (by decide : (0 : Fin 4) ≠ 3) hi hj,
    r.second_flat h X (by decide : (2 : Fin 4) ≠ 3) hi hj,
    r.gamma, Plane.gamma, Plane.getFour]
  rw [r.nabla_flat h X (by decide) hi hj,
    funext (fun Y => h.dy Y i j), D_const_mul _ (h.nice X ..), h.dy]
  unfold Plane.k Plane.f
  kring +merge [r.nz (X 3)]

theorem ric_row (X) (j) :
    2 * linRicci g f X 1 j =
      D 1 (fun Y => bGauge g f Y j) X + D j (fun Y => bGauge g f Y 1) X := by
  rw [r.ric h X _ _ (Or.inl rfl), r.wave_row h, neg_zero, zero_add]
  simp only [deform, Matrix.of_apply, nablaCov, EE.nablaCov, dv, r.parallel, r.parallel',
    zero_mul, Finset.sum_const_zero, sub_zero]

omit [EE.Theory] in
theorem ric_flip (X) (i j) : linRicci g f X i j = linRicci g f X j i :=
  ((r.manifold X).isSymmAt.linRicci_isSymm (h.atX X)).apply _ _

omit h [EE.Theory] in
theorem density (f : MF) (X) (i j) :
    p.rest.L f X i j =
      (2 * (p.A (X 3) : KC)) *
        (EE.raise (g X)⁻¹ (linRicci g f X) i j -
          (2⁻¹ * EE.pair (g X)⁻¹ (linRicci g f X)) * (g X)⁻¹ i j) := by
  have e : (p.rest.lam : KC) = 0 := KC.ofK_zero
  have m := (r.manifold X).isMetric
  rw [Rest.L, e, linDensity,
    m.linDensity_vac (Fintype.card_fin _) (by rw [zero_smul]; exact r.vac X),
    zero_smul, sub_zero, EE.rev, EE.raise_sub, EE.raise_smul, m.raise_self, half, r.volume]
  rfl

end Radiance

/-! ### Triangular elimination -/

/-- Vanishing screen block. -/
structure Clear (f : MF) : Prop where
  yy (X) : f X 0 0 = 0
  xy (X) : f X 2 0 = 0
  xx (X) : f X 2 2 = 0

namespace Radiance
variable [ZoomTheory] [EE.Theory]
variable (r : Radiance p) (h : Ray l f)
include r h

theorem ric_UU (X) :
    2 * linRicci g f X 1 1 = l.q ^ 2 • EE.pair (g X)⁻¹ (f X) := by
  rw [r.ric_row h, funext (r.gauge_row h), D_const_mul _ (r.trace_du h X).1,
    (r.trace_du h X).2]
  kring +merge

theorem pivot_trace (X) :
    p.rest.L f X 3 3 =
      (p.A (X 3) * l.q ^ 2) • ((1 / p.A (X 3) ^ 2) • f X 0 0 + f X 2 2) := by
  rw [r.density, r.raised, r.inv, ← r.trace h]
  simp only [mix, Plane.cometric, Matrix.of_apply, Plane.getFour, KC.ofK_zero, mul_zero, sub_zero]
  kring +merge [r.ric_UU h X]

variable (hc : Clear f)
include hc

omit [EE.Theory] [ZoomTheory] in
theorem trace_clear (X) : EE.pair (g X)⁻¹ (f X) = 0 := by
  rw [r.trace h, hc.yy, hc.xx, smul_zero, add_zero]

theorem ric_clear (j) (hy : ∀ X, f X 0 j = 0) (hx : ∀ X, f X 2 j = 0) (X) :
    linRicci g f X 1 j = (-(l.q ^ 2) / 2) • f X j 3 := by
  have e (Y) : bGauge g f Y j = KC.I * l.q * f Y j 3 := by
    rw [r.gauge_free h (r.trace_clear h hc)]
    by_cases hj : j = 3
    · subst j
      rw [r.div_last h, hc.yy, smul_zero, sub_zero, funext hx, D_const, hy, mul_zero,
        add_zero, zero_add]
    · rw [r.div_flat h Y hj, funext hx, D_const, hy, mul_zero, add_zero, zero_add,
        h.flip Y 3 j]
  have v (Y) : bGauge g f Y 1 = 0 := by
    rw [r.gauge_row h, r.trace_clear h hc, mul_zero]
  have s := r.ric_row h X j
  rw [funext v, D_const, funext e, D_const_mul _ (h.nice X ..), h.du] at s
  kring +merge [s]

theorem ric'U (X) : linRicci g f X 1 1 = 0 := by
  rw [r.ric_clear h hc _ (fun _ => h.col ..) (fun _ => h.col ..), h.row, smul_zero]

theorem ric'Y (X) : linRicci g f X 1 0 = (-(l.q ^ 2) / 2) • f X 0 3 :=
  r.ric_clear h hc _ hc.yy hc.xy X

theorem ric'X (X) : linRicci g f X 1 2 = (-(l.q ^ 2) / 2) • f X 2 3 :=
  r.ric_clear h hc _ (fun Y => (h.flip ..).trans (hc.xy Y)) hc.xx X

theorem pivot_mixed (X) :
    p.rest.L f X 0 3 = (-(l.q ^ 2) / p.A (X 3)) • f X 0 3 ∧
    p.rest.L f X 2 3 = (-p.A (X 3) * l.q ^ 2) • f X 2 3 := by
  simp only [r.density, r.raised, mix, r.inv, Plane.cometric, Matrix.of_apply, Plane.getFour,
    KC.ofK_zero, mul_zero, sub_zero]
  rw [r.ric'U h hc, r.ric_flip h X 0, r.ric_flip h X 2,
    r.ric'Y h hc, r.ric'X h hc]
  constructor
  · kring +merge [r.nz (X 3)]
  · kring +merge

theorem pivot_last (hy : ∀ Y, f Y 0 3 = 0) (hx : ∀ Y, f Y 2 3 = 0) (X) :
    p.A (X 3) ^ 2 • p.rest.L f X 0 0 + p.rest.L f X 2 2 =
      (2 * p.A (X 3) * l.q ^ 2) • f X 3 3 := by
  simp only [r.density, r.raised, mix, EE.pair, ↓r.contract X (linRicci g f X), r.inv,
    Plane.cometric, Matrix.of_apply, Plane.getFour]
  rw [r.ric'U h hc, r.ric_flip h X 0 1, r.ric_flip h X 3 1, r.ric'Y h hc,
    r.ric_clear h hc 3 hy hx, hy]
  kring +merge [r.nz (X 3)]

end Radiance

/-! ### Circular polarization -/

variable {u : K4 → KC} {σ : K}

/-- Circular polarization field component. -/
def shade (p : Plane) (σ : K) (i : Fin 4) (X : K4) : KC :=
  Plane.pol σ (p.A (X 3)) i

/-- Connection rotation for one index. -/
def twist (p : Plane) (σ : K) (X : K4) : KC :=
  (σ * p.B (X 3) / (2 * p.A (X 3))) • KC.I

/-- Mixed amplitude (recall circular fields have an overall 1/2). -/
def side (p : Plane) (l : Label) (σ : K) (u : K4 → KC) (X : K4) : KC :=
  KC.I * p.circD l σ u X / l.q

/-- Longitudinal amplitude. -/
def rear (p : Plane) (l : Label) (σ : K) (u : K4 → KC) (X : K4) : KC :=
  KC.I * (p.circD l σ (side p l σ u) X + (difZ p.A (X 3) 1 / p.A (X 3)) • u X) / l.q

theorem extend_eq (p : Plane) (l) (σ) (u) (X) (i j) :
    p.extend l σ u X i j =
      let z := ![0, 0, 0, (1 : KC)]
      u X * (shade p σ i X * shade p σ j X / 2) +
      side p l σ u X / 2 * (shade p σ i X * z j + z i * shade p σ j X) +
      rear p l σ u X / 4 * (z i * z j + z i * z j) := rfl

private theorem stop {i : Fin 4} (hi : i ≠ 3) : ![0, 0, 0, (1 : KC)] i = 0 := by
  revert i; apply Radiance.three <;> rfl

theorem extend_screen (p : Plane) (l) (σ) (u) (X) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    p.extend l σ u X i j = u X * Plane.circ σ (p.A (X 3)) i j := by
  rw [extend_eq]
  simp only [stop hi, stop hj, mul_zero, zero_mul, add_zero]
  rfl

theorem extend_light (p : Plane) (l) (σ) (u) : Light (p.extend l σ u) where
  sym X := by
    funext i j
    simp only [Matrix.transpose_apply, extend_eq]
    kring +merge
  row X j := by
    have e : shade p σ 1 X = 0 := rfl
    simp only [extend_eq, e, Plane.getFour, zero_mul, mul_zero, zero_div, add_zero]

structure Halo (p : Plane) (l : Label) (σ : K) (u : K4 → KC) (f : MF) : Prop extends
    Radiance p where
  ray : Ray l f
  spin : σ ^ 2 = 1
  charge : l.q ≠ 0
  source (X) : Cal.nice u X
  ext_eq : f = p.extend l σ u

namespace Halo
variable (r : Halo p l σ u f)
include r

theorem pane (X) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    f X i j = (2⁻¹ * u X * shade p σ i X) * shade p σ j X := by
  rw [r.ext_eq, extend_screen p l σ u X hi hj]
  simp only [shade, Plane.circ, Matrix.of_apply]
  kring +merge

theorem flank (X) {i} (hi : i ≠ 3) :
    f X i 3 = side p l σ u X * shade p σ i X / 2 := by
  have e : shade p σ 3 X = 0 := rfl
  simp only [r.ext_eq, extend_eq, e, stop hi, Plane.getFour]
  kring +merge

theorem tail (X) : f X 3 3 = rear p l σ u X / 2 := by
  have e : shade p σ 3 X = 0 := rfl
  simp only [r.ext_eq, extend_eq, e, Plane.getFour]
  kring +merge

omit r in
private theorem hue :
    shade p σ 0 = fun X => KC.I * σ * (p.A (X 3) : KC) := by
  funext X
  simp only [shade, Plane.pol, Plane.getFour]
  kring +merge

variable [ZoomTheory]

theorem niceV (i) (X) : Cal.nice (shade p σ i) X := by
  revert i; apply Plane.byFour
  · rw [hue]
    exact (nice_const ..).mul (r.nice X)
  · exact nice_const 0
  · exact nice_const 1
  · exact nice_const 0

theorem moveV (i) (X) : D 2 (shade p σ i) X = 0 := by
  revert i; apply Plane.byFour
  · rw [hue, D_const_mul _ (r.nice X), r.d, ite_eq_right (by decide), mul_zero]
  · exact D_const _ 0
  · exact D_const _ 1
  · exact D_const _ 0

/-- Connection in s rotates the screen; the polarization is an eigenvector. -/
theorem rotate (X) {i} (hi : i ≠ 3) :
    D 3 (shade p σ i) X =
      -twist p σ X * shade p σ i X +
      christ g X 0 3 i * shade p σ 0 X + christ g X 2 3 i * shade p σ 2 X := by
  have e₁ : shade p σ 1 = fun _ => 0 := rfl
  have e₂ : shade p σ 2 = fun _ => 1 := rfl
  revert i; apply Radiance.three
  · rw [hue, e₂, D_const_mul _ (r.nice X), r.d, ite_eq_left rfl]
    simp only [r.gamma, Plane.gamma, Plane.getFour, twist]
    kring +merge [r.spin, r.nz (X 3)]
  · rw [e₁, D_const, r.parallel, r.parallel, mul_zero, zero_mul, zero_mul, add_zero, add_zero]
  · rw [e₂, hue, D_const]
    simp only [r.gamma, Plane.gamma, Plane.getFour, Plane.f, twist]
    kring +merge [r.nz (X 3)]

theorem nabla_s (X) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    nabla g f X 3 i j =
      (D 3 u X - 2 * twist p σ X * u X) * shade p σ i X * shade p σ j X / 2 := by
  have n := (nice_const (2⁻¹ : KC)).mul (r.source X)
  rw [r.nabla_short r.ray, funext (fun Y => r.pane Y hi hj),
    r.pane X (by decide) hj, r.pane X hi (by decide),
    r.pane X (by decide) hj, r.pane X hi (by decide),
    D_mul (n.mul (r.niceV i X)) (r.niceV j X),
    D_mul n (r.niceV i X), D_const_mul _ (r.source X), r.rotate X hi, r.rotate X hj]
  kring +merge

theorem move (i j) {w : K4 → KC} (X) (nw : Cal.nice w X) :
    D 2 (fun Y => (2⁻¹ * w Y * shade p σ i Y) * shade p σ j Y) X =
      (2⁻¹ * D 2 w X * shade p σ i X) * shade p σ j X := by
  have n := (nice_const (2⁻¹ : KC)).mul nw
  rw [D_mul (n.mul (r.niceV i X)) (r.niceV j X), D_mul n (r.niceV i X),
    D_const_mul _ nw, r.moveV, r.moveV, mul_zero, add_zero, mul_zero, add_zero]

theorem first (X) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    D 2 (fun Y => f Y i j) X = (2⁻¹ * D 2 u X * shade p σ i X) * shade p σ j X := by
  rw [funext (fun Y => r.pane Y hi hj)]
  exact r.move i j X (r.source X)

theorem vanish_screen (X) {j} (hj : j ≠ 3) : divCov g f X j = 0 := by
  rw [r.div_flat r.ray X hj, r.first X (by decide) hj, r.pane X (by decide) hj,
    r.ray.flip X 3 j, r.flank X hj]
  simp only [shade, Plane.pol, Plane.getFour, side, Plane.circD, drift]
  kring +merge [r.charge, r.nz (X 3)]

theorem vanish_last (X) : divCov g f X 3 = 0 := by
  have e : side p l σ u = fun Y => 2 * f Y 2 3 := by
    funext Y
    rw [r.flank Y (by decide)]
    simp only [shade, Plane.pol, Plane.getFour]
    kring +merge
  rw [r.div_last r.ray, r.tail, r.flank X (by decide), r.pane X (by decide) (by decide)]
  simp only [shade, Plane.pol, Plane.getFour, rear, Plane.circD, drift]
  rw [e, D_const_mul _ (r.ray.nice X ..)]
  kring +merge [r.charge, r.spin, r.nz (X 3)]

variable [EE.Theory]

theorem harmonic (X) (j) : bGauge g f X j = 0 := by
  rw [r.gauge_free r.ray]
  · by_cases hj : j = 3
    · subst j; exact r.vanish_last X
    exact r.vanish_screen X hj
  · intro Y
    rw [r.trace r.ray, r.pane Y (by decide) (by decide), r.pane Y (by decide) (by decide)]
    simp only [shade, Plane.pol, Plane.getFour]
    kring +merge [r.nz (Y 3), r.spin]

/-- The screen wave operator reduces to the scalar oscillator. -/
theorem minus_wave (X) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    -wave g f X i j =
      (p.clockRate (X 3) • p.osc l σ u X) * shade p σ i X * shade p σ j X / 2 := by
  rw [r.wave_flat r.ray X hi hj,
    funext (f := D 2 (fun Y => f Y i j)) (fun Y => r.first Y hi hj),
    r.move i j X ((r.source X).diff 2), r.nabla_s X hi hj, r.pane X hi hj]
  simp only [Plane.osc, twist]
  kring +merge [r.clock (X 3)]

theorem ric_screen (X) {i j} (hi : i ≠ 3) (hj : j ≠ 3) :
    linRicci g f X i j =
      (p.clockRate (X 3) • p.osc l σ u X / 4) * shade p σ i X * shade p σ j X := by
  have e := r.ric r.ray X i j (.inr ⟨hi, hj⟩)
  rw [r.minus_wave X hi hj] at e
  simp only [deform, Matrix.of_apply, nablaCov, EE.nablaCov, dv, r.harmonic,
    D_const, mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at e
  kring +merge [e]

theorem ric_null (X) (j) : linRicci g f X 1 j = 0 := by
  have e := r.ric_row r.ray X j
  simp only [r.harmonic, D_const, add_zero] at e
  kring +merge [e]

theorem traceless (X) : EE.pair (g X)⁻¹ (linRicci g f X) = 0 := by
  rw [EE.pair, r.contract X (linRicci g f X),
    r.ric_flip r.ray X 0 1, r.ric_flip r.ray X 3 1]
  simp only [r.ric_null, smul_zero, add_zero]
  rw [r.ric_screen X (by decide) (by decide), r.ric_screen X (by decide) (by decide)]
  simp only [shade, Plane.pol, Plane.getFour]
  kring +merge [r.spin, r.nz (X 3)]

omit [EE.Theory] [ZoomTheory] in
private theorem mix_shade (X : K4) (c : KC) (v : Fin 4 → KC)
    (e : ∀ a, a ≠ 3 → v a = c * shade p σ a X) :
    ∀ i, i ≠ 1 → mix p X i v = c * Plane.pol σ (p.A (X 3))⁻¹ i := by
  apply Plane.byFour
  · intro _
    simp only [mix, Plane.pol, Plane.getFour]
    rw [e 0 (by decide), e 1 (by decide)]
    simp only [shade, Plane.pol, Plane.getFour]
    kring +merge [r.nz (X 3)]
  · exact fun h => (h rfl).elim
  · exact fun _ => e 2 (by decide)
  · exact fun _ => e 1 (by decide)

theorem equation :
    keepOff 1 (p.rest.L f) = p.toneDen σ (p.osc l σ u) := by
  funext X i j
  simp only [keepOff, Matrix.of_apply, Plane.toneDen, Matrix.smul_apply,
    Plane.circ, smul_eq_mul]
  split
  · have e : Plane.pol σ (p.A (X 3))⁻¹ 1 = 0 := rfl
    next h => rcases h with rfl | rfl <;> rw [e] <;> kring
  next h =>
    obtain ⟨hi, hj⟩ := not_or.mp h
    rw [r.density, r.traceless, mul_zero, zero_mul, sub_zero, r.raised]
    let c := p.clockRate (X 3) • p.osc l σ u X / 4
    let v := Plane.pol σ (p.A (X 3))⁻¹ i
    rw [r.mix_shade X (c * v) _ ?_ j hj]
    · unfold c v
      kring +merge
    intro b hb
    rw [r.mix_shade X (c * shade p σ b X) _ ?_ i hi]
    · unfold v; kring +merge
    intro a ha
    rw [r.ric_screen X ha hb]
    unfold c; kring +merge

end Halo

end

section
open ZoomCalc Cal
open scoped Matrix
variable [Zoom] {p : Plane} {l : Label} {σ : K} {f g : MF}

/-! ### Screen algebra -/

theorem circ_pair (σ a : K) (T : KM) :
    EE.pair (Plane.circ σ a) T =
      ((-((σ * a)^2)) • T 0 0 +
        KC.I * (σ * a) * (T 0 2 + T 2 0) + T 2 2) / 2 := by
  simp only [EE.pair, Fin.sum_univ_four, Plane.circ, Plane.pol, Plane.getFour,
    Matrix.of_apply, mul_zero, zero_mul, zero_div, add_zero]
  kring +merge

section
variable (p σ f g)

theorem component_add : p.component σ (f + g) = p.component σ f + p.component σ g :=
  funext fun _ => EE.pair_add _ _ _

theorem component_sub : p.component σ (f - g) = p.component σ f - p.component σ g :=
  funext fun _ => EE.pair_sub _ _ _

theorem component_smul (c : KC) :
    p.component σ (c • f) = c • p.component σ f :=
  funext fun _ => EE.pair_smul _ _ _

theorem toneGet_add : p.toneGet σ (f + g) = p.toneGet σ f + p.toneGet σ g := by
  funext X
  rw [Pi.add_apply, Plane.toneGet, Pi.add_apply, EE.pair_add, smul_add]
  rfl

variable (v w : K4 → KC)

theorem tone_add : p.toneDen σ (v + w) = p.toneDen σ v + p.toneDen σ w := by
  funext X
  rw [Plane.toneDen, Pi.add_apply, add_smul, smul_add]
  rfl

theorem tone_smul (c : KC) : p.toneDen σ (c • v) = c • p.toneDen σ v := by
  funext X i j
  simp only [Pi.smul_apply, Plane.toneDen, Matrix.smul_apply]
  kring +merge

theorem tone_zero : p.toneDen σ 0 = 0 := by
  funext X
  rw [Plane.toneDen, Pi.zero_apply, zero_smul, smul_zero]
  rfl

theorem tone_light : Light (p.toneDen σ v) where
  sym X := by
    funext i j
    simp only [Matrix.transpose_apply, Plane.toneDen, Matrix.smul_apply, Plane.circ,
      Matrix.of_apply]
    rw [mul_comm (Plane.pol _ _ j)]
  row X j := by
    simp only [Plane.toneDen, Matrix.smul_apply, Plane.circ, Matrix.of_apply, Plane.pol,
      Plane.getFour, zero_mul, zero_div, smul_zero]

end

theorem Radiance.component_ext (r : Radiance p) (l : Label) (hs : σ^2 = 1) (v) :
    p.component σ (p.extend l σ v) = v ∧ p.component (-σ) (p.extend l σ v) = 0 := by
  have a : (0 : Fin 4) ≠ 3 := by decide
  have b : (2 : Fin 4) ≠ 3 := by decide
  constructor <;> funext X
  all_goals
    rw [Plane.component, circ_pair, extend_screen p l σ v X a a, extend_screen p l σ v X a b,
      extend_screen p l σ v X b a, extend_screen p l σ v X b b]
    simp only [Plane.circ, Matrix.of_apply, Plane.pol, Plane.getFour, Pi.zero_apply]
    kring +merge [hs, r.nz (X 3)]

theorem Radiance.get_tone (r : Radiance p) (hs : σ^2 = 1) (v) :
    p.toneGet σ (p.toneDen σ v) = v ∧ p.toneGet (-σ) (p.toneDen σ v) = 0 := by
  constructor <;> funext X
  all_goals
    simp only [Plane.toneGet, ↓circ_pair, Plane.toneDen, Matrix.smul_apply,
      Plane.circ, Plane.pol, Matrix.of_apply, Plane.getFour, Pi.zero_apply]
    kring +merge [hs, r.nz (X 3), r.clock (X 3)]

theorem Radiance.get_both (r : Radiance p) (v w) :
    p.toneGet 1 (p.toneDen 1 v + p.toneDen (-1) w) = v ∧
    p.toneGet (-1) (p.toneDen 1 v + p.toneDen (-1) w) = w := by
  have h := r.get_tone (σ := 1) (by kring) v
  have k := r.get_tone (σ := -1) (by kring) w
  rw [neg_neg] at k
  rw [toneGet_add, toneGet_add, h.1, h.2, k.1, k.2, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- Vanishing auxiliary tests. -/
structure Pure (p : Plane) (f : MF) : Prop where
  last (X) : f X 3 3 = 0
  y (X) : f X 0 3 = 0
  x (X) : f X 2 3 = 0
  trace (X) : p.A (X 3) ^ 2 • f X 0 0 + f X 2 2 = 0

namespace Pure

theorem add (h : Pure p f) (k : Pure p g) : Pure p (f + g) := by
  constructor <;> intro X <;>
    simp only [Pi.add_apply, Matrix.add_apply, h.last, h.x, h.y, k.last, k.x, k.y, add_zero]
  kring +merge [h.trace X, k.trace X]

theorem sub (h : Pure p f) (k : Pure p g) : Pure p (f - g) := by
  constructor <;> intro X <;>
    simp only [Pi.sub_apply, Matrix.sub_apply, h.last, h.x, h.y, k.last, k.x, k.y, sub_zero]
  kring +merge [h.trace X, k.trace X]

theorem of_keep (h : Pure p (keepOff 1 f)) : Pure p f :=
  ⟨h.last, h.y, h.x, h.trace⟩

theorem tone (r : Radiance p) (hs : σ ^ 2 = 1) (v) : Pure p (p.toneDen σ v) := by
  constructor <;> intro X <;>
    simp only [Plane.toneDen, Matrix.smul_apply, Plane.circ, Plane.pol, Matrix.of_apply,
      Plane.getFour, mul_zero, zero_div, smul_zero]
  kring +merge [hs, r.nz (X 3)]

theorem of_eq (r : Radiance p) {v w}
    (e : keepOff 1 f = p.toneDen 1 v + p.toneDen (-1) w) : Pure p f := by
  apply of_keep; rw [e]
  exact add (tone r (by kring) _) (tone r (by kring) _)

end Pure

theorem six (hf : Light f) (hg : Light g)
    (a : ∀ X, f X 0 0 = g X 0 0)
    (b : ∀ X, f X 2 0 = g X 2 0)
    (c : ∀ X, f X 2 2 = g X 2 2)
    (d : ∀ X, f X 0 3 = g X 0 3)
    (e : ∀ X, f X 2 3 = g X 2 3)
    (z : ∀ X, f X 3 3 = g X 3 3) : f = g := by
  funext X i j
  have rev (i j) (h : f X i j = g X i j) : f X j i = g X j i := by
    rw [hf.sym.apply, h, hg.sym.apply]
  have row (j) : f X 1 j = g X 1 j := by rw [hf.row, hg.row]
  have col (i) := rev 1 i (row i)
  revert i j; apply Plane.byFour
  · exact Plane.byFour (a X) (col _) (rev _ _ (b X)) (d X)
  · exact row
  · exact Plane.byFour (b X) (col _) (c X) (e X)
  · exact Plane.byFour (rev _ _ (d X)) (col _) (rev _ _ (e X)) (z X)

theorem Pure.reconstruct (h : Pure p f) (r : Radiance p) (hf : SymF f) :
    keepOff 1 f =
      p.toneDen 1 (p.toneGet 1 f) + p.toneDen (-1) (p.toneGet (-1) f) := by
  have lift (i j) (hi : i ≠ 1) (hj : j ≠ 1) (X) : keepOff 1 f X i j = f X i j :=
    ite_eq_right (not_or.mpr ⟨hi, hj⟩)
  apply six (hf.keepOff 1) ((tone_light ..).add (tone_light ..))
  all_goals
    intro X
    rw [lift _ _ (by decide) (by decide)]
    simp only [h.x, h.y, h.last, Pi.add_apply, Matrix.add_apply, Plane.toneDen, Matrix.smul_apply,
      Plane.toneGet, ↓circ_pair, Plane.circ, Matrix.of_apply, Plane.pol, Plane.getFour,
      mul_zero, zero_div, smul_zero, add_zero]
  all_goals
    kring +merge [hf.apply X 2 0, h.trace X, r.nz (X 3), r.clock (X 3)]

theorem Radiance.zero_of_pure [ZoomTheory] [EE.Theory]
    (r : Radiance p) (q : l.q ≠ 0) (h : Ray l f)
    (c : p.component 1 f = 0) (d : p.component (-1) f = 0)
    (k : Pure p (p.rest.L f)) : f = 0 := by
  have s (X) : f X 0 0 = 0 ∧ f X 2 0 = 0 ∧ f X 2 2 = 0 := by
    have c' : p.component 1 f X = 0 := congrFun c X
    have d' : p.component (-1) f X = 0 := congrFun d X
    rw [Plane.component, circ_pair, h.flip X 0 2] at c' d'
    have e := k.last X
    rw [r.pivot_trace h] at e
    refine ⟨?_, ?_, ?_⟩ <;> kring +merge [r.nz (X 3), q, e, c', d']
  have t : Clear f := ⟨fun X => (s X).1, fun X => (s X).2.1, fun X => (s X).2.2⟩
  have y (X) : f X 0 3 = 0 := by
    kring +merge [r.nz (X 3), q, k.y X, (r.pivot_mixed h t X).1]
  have x (X) : f X 2 3 = 0 := by
    kring +merge [r.nz (X 3), q, k.x X, (r.pivot_mixed h t X).2]
  have z (X) : f X 3 3 = 0 := by
    kring +merge [r.nz (X 3), q, k.trace X, r.pivot_last h t y x X]
  exact six h.toPinned Pinned.zero t.yy t.xy t.xx y x z

/-! ### Elimination -/

theorem light_trace (p : Plane) (l) (f) : Light (p.traceFix l f) where
  sym := SymF.iff.mpr (fun _ => by apply Plane.byFour <;> apply Plane.byFour <;> rfl)
  row _ := by apply Plane.byFour <;> rfl

theorem light_mix (p : Plane) (l) (f) : Light (p.mixFix l f) where
  sym := SymF.iff.mpr (fun _ => by apply Plane.byFour <;> apply Plane.byFour <;> rfl)
  row _ := by apply Plane.byFour <;> rfl

theorem light_last (p : Plane) (l) (f) : Light (p.lastFix l f) where
  sym := SymF.iff.mpr (fun _ => by apply Plane.byFour <;> apply Plane.byFour <;> rfl)
  row _ := by apply Plane.byFour <;> rfl

theorem light_aux (p : Plane) (l) (f) : Light (p.aux l f) := by
  unfold Plane.aux
  exact ((light_trace ..).add (light_mix ..)).add (light_last ..)

theorem Radiance.component_aux (r : Radiance p) (l) (hs : σ ^ 2 = 1) (f) :
    p.component σ (p.aux l f) = 0 := by
  funext X
  rw [Plane.component, circ_pair]
  simp only [Plane.aux, Plane.traceFix, Plane.mixFix, Plane.lastFix, Pi.add_apply,
    Matrix.add_apply, Matrix.of_apply, Plane.getFour, add_zero, Pi.zero_apply]
  kring +merge [r.nz (X 3), hs]

/-- Plane facts and profile closure properties for elimination. -/
structure Wiring (p : Plane) (l : Label) : Prop extends Radiance p where
  charge : l.q ≠ 0
  ops : p.rest.HessLaw
  ray {f : MF} : Profile l f → Light f → Ray l f
  source {v : K4 → KC} : Profile l v → ∀ X, Cal.nice v X
  ext {v} (σ : K) : Profile l v → Profile l (p.extend l σ v)
  comp {f : MF} (σ : K) : Profile l f → Profile l (p.component σ f)
  first {f : MF} : Profile l f → Profile l (p.traceFix l f)
  mixed {f : MF} : Profile l f → Profile l (p.mixFix l f)
  last {f : MF} : Profile l f → Profile l (p.lastFix l f)

namespace Wiring
variable (r : Wiring p l)
include r

theorem aux (hf : Profile l f) : Profile l (p.aux l f) := by
  have v := r.first hf
  have w := v.add (r.mixed ((r.ops.profile_L v).add hf))
  exact w.add (r.last ((r.ops.profile_L w).add hf))

variable [ZoomTheory] [EE.Theory]

theorem stage1 (hf : Profile l f) (X) : (p.rest.L (p.traceFix l f) + f) X 3 3 = 0 := by
  rw [Pi.add_apply, Matrix.add_apply, r.pivot_trace (r.ray (r.first hf) (light_trace ..))]
  simp only [Plane.traceFix, Matrix.of_apply, Plane.getFour]
  kring +merge [r.nz (X 3), r.charge]

theorem stage2 (hf : Profile l f) (X) (k : f X 3 3 = 0) :
    let u := p.rest.L (p.mixFix l f) + f
    u X 3 3 = 0 ∧ u X 0 3 = 0 ∧ u X 2 3 = 0 := by
  have h := r.ray (r.mixed hf) (light_mix ..)
  have c : Clear (p.mixFix l f) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a, b⟩ := r.pivot_mixed h c X
  simp only [Pi.add_apply, Matrix.add_apply, r.pivot_trace h, c.yy, c.xx, k, smul_zero,
    add_zero, true_and, a, b]
  simp only [Plane.mixFix, Matrix.of_apply, Plane.getFour]
  constructor <;> kring +merge [r.nz (X 3), r.charge]

theorem stage3 (hf : Profile l f) (k : ∀ X, f X 3 3 = 0 ∧ f X 0 3 = 0 ∧ f X 2 3 = 0) :
    Pure p (p.rest.L (p.lastFix l f) + f) := by
  have h := r.ray (r.last hf) (light_last ..)
  have c : Clear (p.lastFix l f) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have y (X) : p.lastFix l f X 0 3 = 0 := rfl
  have x (X) : p.lastFix l f X 2 3 = 0 := rfl
  constructor <;> intro X <;> simp only [Pi.add_apply, Matrix.add_apply, r.pivot_trace h,
    c.yy, c.xx, r.pivot_mixed h c, y, x, k, smul_zero, add_zero]
  rw [smul_add, add_add_add_comm, r.pivot_last h c y x]
  simp only [Plane.lastFix, Matrix.of_apply, Plane.getFour]
  kring +merge [r.nz (X 3), r.charge]

theorem polish (hf : Profile l f) : Pure p (p.rest.L (p.aux l f) + f) := by
  let v := p.traceFix l f
  let m := p.mixFix l (p.rest.L v + f)
  let u := v + m
  change Pure p (p.rest.L (u + p.lastFix l (p.rest.L u + f)) + f)
  have hv : Profile l v := r.first hf
  have h := (r.ops.profile_L hv).add hf
  have hm : Profile l m := r.mixed h
  have hu : Profile l u := hv.add hm
  have g := (r.ops.profile_L hu).add hf
  rw [r.ops.L_add hu.reg (r.last g).reg, add_comm (p.rest.L u), add_assoc]
  apply r.stage3 g
  have e : p.rest.L u + f = p.rest.L m + (p.rest.L v + f) := by
    rw [show u = m + v from add_comm _ _, r.ops.L_add hm.reg hv.reg, add_assoc]
  rw [e]
  exact fun X => r.stage2 h X (r.stage1 hf X)

theorem residual (hf : Profile l f) (hs : SymF f) :
    keepOff 1 (p.rest.L (p.aux l f) + f) =
      p.toneDen 1 (p.forcing l 1 f) + p.toneDen (-1) (p.forcing l (-1) f) :=
  (r.polish hf).reconstruct r.toRadiance
    ((r.ops.sym_L (r.aux hf).reg (light_aux ..).sym).add hs)

theorem density (hs : σ^2 = 1) {v} (hv : Profile l v) :
    keepOff 1 (p.rest.L (p.extend l σ v)) = p.toneDen σ (p.osc l σ v) :=
  Halo.equation ⟨r.toRadiance, r.ray (r.ext _ hv) (extend_light ..),
    hs, r.charge, r.source hv, rfl⟩

end Wiring

/-- Trial field for a given source and two scalar unknowns. -/
def trial (p : Plane) (l : Label) (f : MF) (v w : K4 → KC) : MF :=
  p.aux l f + p.extend l 1 v + p.extend l (-1) w

theorem trial_light (p : Plane) (l f v w) : Light (trial p l f v w) :=
  ((light_aux ..).add (extend_light ..)).add (extend_light ..)

theorem Radiance.component_trial (r : Radiance p) (l f v w) :
    p.component 1 (trial p l f v w) = v ∧ p.component (-1) (trial p l f v w) = w := by
  have a : (1 : K)^2 = 1 := by kring
  have b : (-1 : K)^2 = 1 := by kring
  have h := r.component_ext l b w
  rw [neg_neg] at h
  simp only [trial, component_add, r.component_aux l a, r.component_aux l b,
    (r.component_ext l a v).1, (r.component_ext l a v).2, h,
    zero_add, add_zero, and_self]

namespace Wiring
variable (r : Wiring p l) {v w : K4 → KC}
include r

theorem trial_profile (hf : Profile l f) (hv : Profile l v) (hw : Profile l w) :
    Profile l (trial p l f v w) :=
  ((r.aux hf).add (r.ext _ hv)).add (r.ext _ hw)

variable [ZoomTheory] [EE.Theory]

theorem trial_eq (hf : Profile l f) (hs : SymF f) (hv : Profile l v) (hw : Profile l w) :
    keepOff 1 (p.rest.L (trial p l f v w) + f) =
      p.toneDen 1 (p.osc l 1 v + p.forcing l 1 f) +
      p.toneDen (-1) (p.osc l (-1) w + p.forcing l (-1) f) := by
  rw [trial, r.ops.L_add ((r.aux hf).add (r.ext 1 hv)).reg (r.ext _ hw).reg,
    r.ops.L_add (r.aux hf).reg (r.ext _ hv).reg]
  have move (a b c d : MF) : a + b + c + d = (b + c) + (a + d) := by
    rw [add_assoc a, add_comm a, add_assoc]
  rw [move, keepOff_add, keepOff_add, r.residual hf hs,
    r.density (by kring) hv, r.density (by kring) hw,
    tone_add, tone_add, add_add_add_comm]

theorem unique {a b : MF} (ha : Profile l a) (hb : Profile l b)
    (la : Light a) (lb : Light b)
    (pa : Pure p (p.rest.L a + f)) (pb : Pure p (p.rest.L b + f))
    (c : p.component 1 a = p.component 1 b)
    (d : p.component (-1) a = p.component (-1) b) : a = b := by
  refine sub_eq_zero.mp (r.zero_of_pure r.charge (r.ray (ha.sub hb) (la.sub lb)) ?_ ?_ ?_)
  · rw [component_sub, c, sub_self]
  · rw [component_sub, d, sub_self]
  · rw [r.ops.L_sub ha.reg hb.reg, ← add_sub_add_right_eq_sub (p.rest.L a) (p.rest.L b) f]
    exact pa.sub pb

omit r [ZoomTheory] [EE.Theory] in
theorem spin_sq (h : σ = 1 ∨ σ = -1) : σ^2 = 1 := by
  rcases h with rfl | rfl <;> kring

theorem laws : p.LightLaws l where
  extension {_} _ {_} hv := ⟨r.ext _ hv, extend_light ..⟩
  component_ext h := r.component_ext l (spin_sq h)
  density h := r.density (spin_sq h)
  auxiliary hf _ := ⟨r.aux hf, light_aux ..⟩
  component_aux h := r.component_aux l (spin_sq h)
  residual := r.residual
  recover {f} hf hs {u} hu hl {a b} h := by
    let v := p.component 1 u
    let w := p.component (-1) u
    have hv : Profile l v := r.comp 1 hu
    have hw : Profile l w := r.comp (-1) hu
    have e := r.trial_eq hf hs hv hw
    have c := r.component_trial l f v w
    have eq : u = trial p l f v w :=
      r.unique hu (r.trial_profile hf hv hw) hl (trial_light ..)
        (Pure.of_eq r.toRadiance h) (Pure.of_eq r.toRadiance e) c.1.symm c.2.symm
    rw [← eq, h] at e
    have k := r.get_both a b
    rw [e] at k
    rw [(r.get_both _ _).1, (r.get_both _ _).2] at k
    exact ⟨eq, k⟩

end Wiring

end

open ZoomCalc Cal
open scoped ComplexConjugate

/-! ## Wave symmetry and normalization formulas -/

variable [Zoom]

theorem dual_eq (p : Plane) (n : Note) : p.dual n = p.toneDen n.spin (p.basis n) := by
  funext X
  simp only [Plane.dual, Plane.toneDen, Plane.clockRate, ← mul_div_assoc, mul_one]

theorem pol_conj (σ a : K) :
    ∀ i, Plane.pol (-σ) a i = conj (Plane.pol σ a i) := by
  apply Plane.byFour <;> simp only [Plane.pol, Plane.getFour] <;> kring +merge

theorem tone_conj (p : Plane) (σ) (u) :
    p.toneDen (-σ) (fun X => conj (u X)) = bar (p.toneDen σ u) := by
  funext X i j
  simp only [Plane.toneDen, bar, Matrix.map_apply, Matrix.smul_apply,
    Plane.circ, Matrix.of_apply, pol_conj]
  kring +merge

theorem tap (p : Plane) (n : Note) (f : MF) (X) :
    EE.pair (bar (p.dual n) X) (f X) =
      (p.A (X 3) * p.clockRate (X 3)) •
        (conj (p.basis n X) * p.component n.spin f X) := by
  rw [dual_eq, ← tone_conj, Plane.toneDen, Plane.component]
  rw [← smul_assoc, EE.smul_pair]
  kring +merge

theorem observe (p : Plane) (n : Note) (f : MF) :
    listen (p.dual n) f = p.coeff n (p.component n.spin f) := by
  unfold listen couple Plane.coeff
  apply congrArg pave
  funext X
  exact tap p n f X

variable {p : Plane} {l : Label} {σ : K} {u : K4 → KC}

theorem Wiring.side_profile (r : Wiring p l) (h : Profile l u) (σ : K) :
    Profile l (side p l σ u) := by
  refine (((r.ext σ h).entry 2 3).const_smul (2 : KC)).cong fun X => ?_
  simp only [Pi.smul_apply, extend_eq, Plane.getFour, shade, Plane.pol]
  kring +merge

private def starK : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add conj
  map_smul' c x := by dsimp; kring

theorem D_star [ArcTheory] (h : Profile l u) (X) :
    D 2 (fun X => conj (u X)) X = conj (D 2 u X) := by
  rw [Cal.D_zoom, Cal.D_zoom]
  exact (((h.reg.holAt X).hasDifZ _).linear starK).difZ

private theorem circ_star [ArcTheory] (p : Plane) (σ) (h : Profile l u) (X) :
    p.circD (-l) (-σ) (fun X => conj (u X)) X = conj (p.circD l σ u X) := by
  rw [Plane.circD, D_star h, Plane.circD,
    show (-l).b = -l.b from rfl, show (-l).q = -l.q from rfl]
  kring +merge

theorem Wiring.extend_star [ArcTheory] (r : Wiring p l) (h : Profile l u) (σ) :
    p.extend (-l) (-σ) (fun X => conj (u X)) = bar (p.extend l σ u) := by
  have q : (-l).q = -l.q := rfl
  have v : side p (-l) (-σ) (fun X => conj (u X)) =
      fun X => conj (side p l σ u X) := by
    funext X
    simp only [side, circ_star p σ h, q]
    kring +merge
  funext X i j
  have w : rear p (-l) (-σ) (fun X => conj (u X)) X =
      conj (rear p l σ u X) := by
    simp only [rear, v, circ_star p σ (r.side_profile h σ), q]
    kring +merge
  have z : ∀ i, conj (![0, 0, 0, (1 : KC)] i) = ![0, 0, 0, 1] i := by
    apply Plane.byFour <;> simp only [Plane.getFour] <;> kring
  simp only [extend_eq, v, w, shade, pol_conj, bar, Matrix.map_apply]
  kring +merge [z i, z j]

theorem basis_opp (p : Plane) (n : Note) :
    p.basis n.opp = fun X => conj (p.basis n X) := by
  funext X
  have pit : n.opp.pitch = n.pitch := by
    change -n.b / -n.q = _
    exact neg_div_neg_eq ..
  simp only [Plane.basis, pit, Hermite.scaled, show n.opp.q = -n.q from rfl,
    show n.opp.spin = -n.spin from rfl, show n.opp.lab = -n.lab from rfl,
    show n.opp.level = n.level from rfl, abs_neg, Plane.phase_neg, ← KC.conj_phase]
  kring +merge

theorem dual_opp (p : Plane) (n : Note) : p.dual n.opp = bar (p.dual n) := by
  rw [dual_eq, dual_eq, basis_opp]
  exact tone_conj p n.spin _

theorem Wiring.wave_opp [ArcTheory] {n : Note} (r : Wiring p n.lab)
    (h : Profile n.lab (p.basis n)) : p.wave n.opp = bar (p.wave n) := by
  rw [Plane.wave, basis_opp]
  exact r.extend_star h n.spin

private theorem D_rev (u : K4 → KC) (X) :
    D 2 u (rev X) = D 2 (fun Y => u (rev Y)) X := by
  rw [Cal.D_zoom, Cal.D_zoom]
  apply difZ_congr_line
  refine Filter.Eventually.of_forall fun t => ?_
  apply congrArg u
  apply funext
  apply Plane.byFour <;>
    simp [rev]

theorem pol_rev (σ a : K) :
    ∀ i, revWeight i • Plane.pol σ a i = conj (Plane.pol σ a i) := by
  apply Plane.byFour <;> simp only [revWeight, Plane.pol, Plane.getFour] <;> kring

variable {w : ℝ} (hp : p.Valid w)
include hp

theorem basis_rev [PlaneTheory] (n : Note) (X) :
    p.basis n (rev X) = conj (p.basis n X) := by
  simp only [Plane.basis, hp.geometry.phase_rev, ← KC.conj_phase]
  simp only [rev, Plane.getFour, hp.ρ_reg.even (X 3), hp.ξ_reg.even (X 3), hp.A_reg.even (X 3)]
  kring +merge

theorem dual_rev [PlaneTheory] (n : Note) :
    revF (p.dual n) = bar (p.dual n) := by
  funext X i j
  simp only [revF, bar, Plane.dual, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply,
    Plane.circ, basis_rev hp]
  simp only [rev, Plane.getFour, hp.ρ_reg.even (X 3), hp.A_reg.even (X 3)]
  kring +merge [pol_rev n.spin (p.A (X 3))⁻¹ i, pol_rev n.spin (p.A (X 3))⁻¹ j]

variable [ArcTheory]

private theorem circ_rev (h : Profile l u) (d : K)
    (hr : ∀ X, u (rev X) = d • conj (u X)) (σ) (X) :
    p.circD l σ u (rev X) = d • conj (p.circD l σ u X) := by
  have step : D 2 u (rev X) = d • conj (D 2 u X) := by
    rw [D_rev, funext hr, Cal.D_zoom, Cal.D_zoom]
    exact ((((h.reg.holAt X).hasDifZ _).linear starK).const_smul d).difZ
  simp only [Plane.circD, step, hr]
  simp only [rev, Plane.getFour, hp.B_reg.even (X 3), hp.A_reg.even (X 3)]
  kring +merge

theorem Wiring.extend_rev (r : Wiring p l) (h : Profile l u)
    (hr : ∀ X, u (rev X) = conj (u X)) (σ) :
    revF (p.extend l σ u) = bar (p.extend l σ u) := by
  have v X : side p l σ u (rev X) = (-1 : K) • conj (side p l σ u X) := by
    have hc := circ_rev hp h 1 (fun Y => (hr Y).trans (one_smul ..).symm) σ X
    simp only [side, hc]
    kring +merge
  have w X : rear p l σ u (rev X) = conj (rear p l σ u X) := by
    simp only [rear, circ_rev hp (r.side_profile h σ) _ v, hr]
    simp only [rev, Plane.getFour, hp.A_reg.even (X 3), hp.A_reg.dif_neg]
    kring +merge
  have z : ∀ i, revWeight i • ![0, 0, 0, (1 : KC)] i =
      -conj (![0, 0, 0, (1 : KC)] i) := by
    apply Plane.byFour <;> simp only [revWeight, Plane.getFour] <;> kring
  funext X i j
  simp only [revF, bar, Matrix.of_apply, Matrix.map_apply, extend_eq, shade, v, w, hr]
  simp only [rev, Plane.getFour, hp.A_reg.even (X 3)]
  kring +merge [pol_rev σ (p.A (X 3)) i, pol_rev σ (p.A (X 3)) j, z i, z j]

theorem Wiring.wave_rev [PlaneTheory] {n : Note} (r : Wiring p n.lab)
    (h : Profile n.lab (p.basis n)) : revF (p.wave n) = bar (p.wave n) :=
  r.extend_rev hp h (basis_rev hp n) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Lit
