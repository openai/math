module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Station
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Preparing the physical task

This completes the preparation; see the `Theory` instance at
the end. We're given a physical request, i.e. a symmetric density.
First split it into wings with `Coverage`. Now on each wing
send that wing's request into the fixed-offset chart. Modulate
with the mean-one tiling spike to route it into the illuminated strip.
This makes a possibly huge divergence error. We correct by adding
two more terms (with differentiated spikes); then we can publish
in ambient spacetime coordinates. On taking the tile-clock mean,
the corrections drop out, returning the split request.

We're working in a `Station` (one wing). We define all terms
and prove that the result meets the requirements. In particular,
proving sharp width for corrections involves using the ruling
primitive in the silk calculus. And the actual local divergence
calculation uses the geometry of a pair of charts (`Jacobi`).

## First part: solving the correction along rulings

Some pointwise geometry and density identities in four coordinates,
with index 3 reserved for the ruling parameter. The following are
the main steps towards local correction of the density.

* We'll use two geodesic charts (both run along geodesics in their
  fourth coordinate). One is adapted to the tiling (`leaf`); one
  is an auxiliary fixed-offset chart. In the leaf chart the dual of
  the ruling tangent is closed.
* Along a common ruling: if J is the fixed-offset Jacobian, L
  the leaf Jacobian, U = J⁻¹ L, then Jacobi gives U″ + B U′ = 0,
  where B = 2 Γ(e,−) in fixed-offset coordinates.
  The closedness gives a first-order identity too,
  2 U′ + B U = U M⁻¹ M′, with M the leaf metric.
  This is `fundamental`.
* `solve`: to get z′ + Bz = f, take z = (U h)′,
  where (M h′)′ = M U⁻¹ f (two primitives).
* This lets us correct the divergence error incurred by modulating
  with the tiling.

No existence, width or support issues here; we can do this part
with the ordinary local calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal to the preparation construction; keep contract parameters uniform in blocks.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped KArith

section
namespace Jacobi
open scoped TensorRing.Gen
open ZoomCalc Cal EE.Spot Filter
open Rotate (Iso RM)
open Cover (Z)
open scoped Matrix

variable [Zoom] [ArcTheory] [ZoomTheory]

open Station (e₄)

variable {x : K4}

abbrev e : K4 := e₄ 3

/-! ## Local calculus -/

def line (x : K4) := (nhdsZ (0:K)).map (fun t => x + t • e)

theorem line_le : line x ≤ nhdsZ x := (limZ_line x e).tendsto

theorem line_self {P : K4 → Prop} (h : ∀ᶠ y in line x, P y) : P x := by
  have : P (x + (0:K) • e) :=
    of_eventually_nhdsZ (P := fun t : K => P (x + t • e)) h
  rwa [zero_smul, add_zero] at this

theorem line_line {P : K4 → Prop} (h : ∀ᶠ y in line x, P y) :
    ∀ᶠ y in line x, ∀ᶠ z in line y, P z := by
  obtain ⟨p, h⟩ := h
  refine ⟨p, fun t ht => ⟨p, ?_⟩⟩
  intro s hs
  change P (x + t • e + s • e)
  rw [add_assoc, ← add_smul]
  exact h (show t+s ∈ disc p (0:K) by
    rw [mem_disc, sub_zero] at *
    exact ht.add hs)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f g : K4 → A}

theorem line_eq (h : f =ᶠ[line x] g) : f x = g x := line_self h

theorem line_D (h : f =ᶠ[line x] g) : D 3 f x = D 3 g x :=
  difZ_congr_line h

theorem line_DD (h : f =ᶠ[line x] g) : D 3 (D 3 f) x = D 3 (D 3 g) x :=
  line_D ((line_line h).mono fun _ => line_D)

theorem D_eq (h : f =ᶠ[nhdsZ x] g) (i) : D i f x = D i g x :=
  difZ_congr h _

theorem hol_D (h : HolAt f x) (i) : HolAt (D i f) x := h.holAt_difZ_const _

theorem D_swap (h : HolAt f x) (i j) : D i (D j f) x = D j (D i f) x := h.difZ_comm ..

theorem D_plus (h : HolAt f x) (k : HolAt g x) (i) :
    D i (fun y => f y + g y) x = D i f x + D i g x := h.difZ_add k _

theorem D_scale {a : K4 → K} (h : HolAt a x) (k : HolAt g x) (i) :
    D i (fun y => a y • g y) x = D i a x • g x + a x • D i g x := h.difZ_smul k _

end

variable {g m : K4 → RM} {f : K4 → K4}

theorem D_mm (h : HolAt g x) (k : HolAt m x) (i) :
    D i (fun y => g y * m y) x = D i g x * m x + g x * D i m x := h.difZ_mul k _

theorem D_mv (h : HolAt g x) (k : HolAt f x) (i) :
    D i (fun y => g y *ᵥ f y) x = D i g x *ᵥ f x + g x *ᵥ D i f x :=
  h.difZ_bilinear k (Matrix.mulVecBilin K K) _

theorem D_vec (h : HolAt f x) (i j) :
    D i (fun y => f y j) x = D i f x j := h.difZ_apply j _

theorem D_mat (h : HolAt g x) (i j k) :
    D i (fun y => g y j k) x = D i g x j k :=
  h.difZ_linear (Matrix.entryLinearMap K K j k) _

theorem dm_D (h : HolAt g x) (i) : dm g x i = D i g x :=
  Matrix.ext (D_mat h i)

theorem jac_D (h : HolAt f x) (i j) : Jac f x i j = D j f x i :=
  D_vec h j i

variable [EE.Theory]
/-- Matrix of the connection in direction 3. -/
def C (g : K4 → RM) (x : K4) : RM := Matrix.of fun i j => christ g x i 3 j

theorem Ce (g x i) : (C g x *ᵥ e) i = christ g x i 3 3 := by
  simp [e, e₄, C]

def B (g x) := C g x + C g x

/-! ## Optical potential -/

/-- The dual is closed and the ruling tangent is null. -/
structure Optical (g : K4 → RM) (x) : Prop where
  closed (i j) : dm g x i 3 j = dm g x j 3 i
  null (i) : dm g x i 3 3 = 0

theorem optical {a : K4 → K} (ha : HolAt a x)
    (eq : ∀ᶠ y in nhdsZ x, ∀ i, g y 3 i = D i a y)
    (zero : ∀ᶠ y in nhdsZ x, D 3 a y = 0) :
    Optical g x := by
  have h (i j) : dm g x i 3 j = D i (D j a) x :=
    D_eq (eq.mono fun _ k => k j) i
  refine ⟨fun i j => by rw [h, h, D_swap ha], fun i => ?_⟩
  rw [h, D_eq (g := fun _ => 0) zero, D_zoom, difZ_const]

theorem Optical.geodesic (h : Optical g x) : C g x *ᵥ e = 0 := by
  funext i
  rw [Ce, christ, EE.christ]
  simp only [show ∀ i, dm g x 3 3 i = 0 from
    fun i => (h.closed ..).trans (h.null i), h.null, add_zero, sub_zero,
    mul_zero, Finset.sum_const_zero, Pi.zero_apply]

theorem Optical.connection (h : Optical g x) (hg : IsMetricAt g x) :
    B g x = (g x)⁻¹ * D 3 g x := by
  ext i j
  simp only [B, C, Matrix.add_apply, Matrix.of_apply, christ, EE.christ]
  rw [← two_mul, ← mul_assoc]
  have half : 2 * (EE.half : K) = 1 := by
    rw [EE.half, map_inv₀, map_ofNat, mul_inv_cancel₀ (by norm_num)]
  rw [half, one_mul, Matrix.mul_apply, ← dm_D (niceM_zoom.mp hg.nice)]
  apply Finset.sum_congr rfl
  intro a _
  rw [h.closed j a, add_sub_cancel_right, hg.isSymmAt.jet.d_symm 3 |>.apply]

/-! ## Geodesic charts -/

structure Scene (g : K4 → RM) (f : K4 → K4) (x : K4) : Prop where
  chart : IsChartAt f x
  target : IsMetricAt g (f x)

def Γ (g : K4 → RM) (y v : K4) : RM :=
  Matrix.of fun i c => ∑ b, christ g y i b c * v b

abbrev induced (g : K4 → RM) (f : K4 → K4) := EE.Spot.pull f g

/-- Ambient geodesic equation. -/
def acc (g : K4 → RM) (f : K4 → K4) (x : K4) : K4 :=
  D 3 (D 3 f) x + Γ g (f x) (D 3 f x) *ᵥ D 3 f x

namespace Scene
variable (h : Scene g f x)
include h

theorem det : (Jac f x).det ≠ 0 := h.chart.det_ne

theorem metric : IsMetricAt (induced g f) x := h.target.pull h.chart

theorem hol : HolAt f x := niceV_zoom.mp h.chart.nice

theorem jac : HolAt (Jac f) x := niceM_zoom.mp h.chart.nice.jac

theorem near : ∀ᶠ y in nhdsZ x, Scene g f y :=
  (h.chart.eventually.and
    ((tendsto_hood h.chart.nice).eventually h.target.eventually)).mono fun _ p => ⟨p.1, p.2⟩

theorem last (i) : Jac f x i 3 = D 3 f x i := jac_D h.hol i 3

theorem DJ (a i j) :
    D a (Jac f) x i j = D a (D j f) x i := by
  rw [← D_mat h.jac, ← D_vec (hol_D h.hol j)]
  exact D_eq (h.near.mono fun _ k => jac_D k.hol i j) a

theorem change_chart :
    D 3 (Jac f) x + Γ g (f x) (D 3 f x) * Jac f x = Jac f x * C (induced g f) x := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have k := h.chart.christ_pull h.target i 3 j
  rw [funext (jac_self f), dm_D h.jac] at k
  simp only [C, Matrix.of_apply, induced]
  rw [k, add_comm _ (D 3 (Jac f) x i j)]
  congr 1
  simp only [Γ, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [h.last]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem acc_eq : acc g f x = Jac f x *ᵥ (C (induced g f) x *ᵥ e) := by
  have a : Jac f x *ᵥ e = D 3 f x := by funext i; simpa [e, e₄] using h.last i
  have b : D 3 (Jac f) x *ᵥ e = D 3 (D 3 f) x :=
    by funext i; simpa [e, e₄] using h.DJ 3 i 3
  rw [Matrix.mulVec_mulVec, ← h.change_chart, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, a, b]
  rfl

theorem acc_zero (o : Optical (induced g f) x) : acc g f x = 0 := by
  rw [h.acc_eq, o.geodesic, Matrix.mulVec_zero]

theorem geodesic (a : acc g f x = 0) : C (induced g f) x *ᵥ e = 0 := by
  have d := Matrix.nonsing_inv_mul _ h.det.isUnit
  rw [← Matrix.one_mulVec (C _ _ *ᵥ e), ← d, ← Matrix.mulVec_mulVec,
    ← h.acc_eq, a, Matrix.mulVec_zero]

end Scene

variable {k : K4 → K4}

theorem acc_eq (h : f =ᶠ[line x] k) : acc g f x = acc g k x := by
  rw [acc, acc, line_DD h, line_eq h, line_D h]

/-- dΓ[ - ] (v, v) -/
def Tide (g : K4 → RM) (y v : K4) : RM := Matrix.of fun i j =>
  ∑ c, ∑ b, D j (fun p => christ g p i b c) y * v b * v c

def drag (g : K4 → RM) (f) (x : K4) :=
  Γ g (f x) (D 3 f x) + Γ g (f x) (D 3 f x)

namespace Scene
variable (h : Scene g f x)
include h

theorem mixed (i j) :
    D j (fun y => D 3 f y i) x = D 3 (Jac f) x i j := by
  rw [h.DJ, D_vec (hol_D h.hol 3), D_swap h.hol]

theorem mixed' (i j) :
    D j (fun y => D 3 (D 3 f) y i) x = D 3 (D 3 (Jac f)) x i j := by
  have a := hol_D h.hol 3
  rw [D_vec (hol_D a 3), D_swap a, ← D_vec (hol_D a j),
    ← D_mat (hol_D h.jac 3)]
  exact D_eq (h.near.mono fun _ k =>
    by rw [← D_vec (hol_D k.hol 3), k.mixed]) 3

/-- Jacobi equation, by differentiating the geodesic equation. -/
theorem jacobi (a : ∀ᶠ y in nhdsZ x, acc g f y = 0) :
    D 3 (D 3 (Jac f)) x + drag g f x * D 3 (Jac f) x +
      Tide g (f x) (D 3 f x) * Jac f x = 0 := by
  ext i j
  have hv := niceV_zoom.mpr (hol_D h.hol 3)
  have hw := niceV_zoom.mpr (hol_D (hol_D h.hol 3) 3)
  have hant := h.target.nice_christ i
  have hΓ b c := (hant b c).comp h.chart.nice
  have hm b c := (hΓ b c).mul (hv b)
  have hn c b := (hm b c).mul (hv c)
  have hp c := nice_sum (s := Finset.univ) (hn c)
  have eq := D_eq (f := fun y => acc g f y i) (g := fun _ => (0:K))
    (a.mono fun _ e => congrFun e i) j
  simp only [acc, Pi.add_apply, Matrix.mulVec, dotProduct, Γ, Matrix.of_apply,
    Finset.sum_mul] at eq
  rw [D_add (hw i) (nice_sum hp), D_sum hp, D_const, h.mixed'] at eq
  simp only [D_sum (hn _), D_mul (hm _ _) (hv _), D_mul (hΓ _ _) (hv _),
    D_comp_jac (hant _ _) h.chart.nice, h.mixed, jac_self] at eq
  simp only [Matrix.add_apply, drag, Matrix.mul_apply, Γ, Matrix.of_apply, Tide,
    Matrix.zero_apply]
  rw [← eq]
  tensor_ring! [h.target.isSymmAt.christ_symm]

theorem transport :
    D 3 (Jac f) x + D 3 (Jac f) x + drag g f x * Jac f x =
    Jac f x * B (induced g f) x := by
  rw [drag, B, add_mul, mul_add, ← h.change_chart]
  abel

theorem cancel {a b} (e : Jac f x * a = Jac f x * b) : a = b :=
  (Matrix.isUnit_iff_isUnit_det _ |>.mpr h.det.isUnit).mul_right_inj.mp e

end Scene

/-- Second and first order equations for U. -/
structure Pairing (g u m : K4 → RM) (x : K4) : Prop where
  metric : IsMetricAt g x
  geodesic : C g x *ᵥ e = 0
  u_hol : HolAt u x
  m_hol : HolAt m x
  u_det : (u x).det ≠ 0
  m_det : (m x).det ≠ 0
  second : D 3 (D 3 u) x + B g x * D 3 u x = 0
  first : D 3 u x + D 3 u x + B g x * u x = u x * ((m x)⁻¹ * D 3 m x)

theorem hol_mm (h : HolAt g x) (k : HolAt m x) : HolAt (fun y => g y * m y) x :=
  h.bilinear k (LinearMap.mul K RM)

theorem DD_mm (h : HolAt g x) (k : HolAt m x) :
    D 3 (D 3 (fun y => g y * m y)) x =
      (D 3 (D 3 g) x * m x + D 3 g x * D 3 m x) +
      (D 3 g x * D 3 m x + g x * D 3 (D 3 m) x) := by
  apply (D_eq ((h.eventually.and k.eventually).mono fun _ p => D_mm p.1 p.2 3) 3).trans
  rw [D_plus (hol_mm (hol_D h _) k) (hol_mm h (hol_D k _)), D_mm (hol_D h _) k,
    D_mm h (hol_D k _)]

section
variable {R : Type} [Ring R]

private theorem algSecond {J J' J'' u u' u'' d t b : R}
    (s : J'' + d * J' + t * J = 0)
    (w : ((J'' * u + J' * u') + (J' * u' + J * u'')) +
      d * (J' * u + J * u') + t * (J * u) = 0)
    (r : J' + J' + d * J = J * b) :
    J * (u'' + b * u') = J * 0 := by
  rw [mul_zero]
  apply add_right_cancel (b := (J'' + d * J' + t * J)*u)
  nth_rw 2 [s]
  rw [zero_mul, add_zero, ← w, mul_add, ← mul_assoc _ b, ← r]
  simp only [add_mul, mul_add, mul_assoc]
  abel

private theorem algFirst {J J' u u' d b c : R}
    (w : (J' * u + J * u') + (J' * u + J * u') + d * (J * u) = (J * u) * c)
    (r : J' + J' + d * J = J * b) :
    J * (u' + u' + b * u) = J * (u * c) := by
  rw [mul_add, ← mul_assoc _ b, ← r, ← mul_assoc _ u, ← w]
  simp only [add_mul, mul_add, mul_assoc]
  abel

end

theorem fundamental (p : Scene g f x) (pf : ∀ᶠ y in nhdsZ x, acc g f y = 0)
    (q : Scene g k x) (opt : ∀ᶠ y in nhdsZ x, Optical (induced g k) y)
    (line_match : k =ᶠ[line x] f)
    {u : K4 → RM} (hu : HolAt u x) (hm : HolAt m x)
    (match_J : Jac k =ᶠ[line x] (fun y => Jac f y * u y))
    (match_M : m =ᶠ[line x] induced g k) :
    Pairing (induced g f) u m x := by
  have l := line_eq line_match
  have v := line_D line_match
  have d : drag g k x = drag g f x := by rw [drag, v, l, drag]
  have o := of_eventually_nhdsZ opt
  have a := (q.near.and opt).mono fun _ h => h.1.acc_zero h.2
  have j := line_eq match_J
  have j' := (line_D match_J).trans (D_mm p.jac hu 3)
  have j'' := (line_DD match_J).trans (DD_mm p.jac hu)
  have p0 := of_eventually_nhdsZ pf
  refine ⟨p.metric, p.geodesic p0, hu, hm, ?_, ?_, ?_, ?_⟩
  · have h := q.det
    rw [j, Matrix.det_mul] at h
    exact right_ne_zero_of_mul h
  · rw [line_eq match_M]
    exact q.metric.det_ne
  · apply p.cancel
    have w := q.jacobi a
    rw [j'', d, j', l, v, j] at w
    exact algSecond (p.jacobi pf) w p.transport
  · apply p.cancel
    rw [line_eq match_M, line_D match_M, ← o.connection q.metric]
    have w := q.transport
    rw [j', d, j] at w
    exact algFirst w p.transport

/-! ## Variation of parameters -/

theorem hol_mv (h : HolAt g x) (k : HolAt f x) : HolAt (fun y => g y *ᵥ f y) x :=
  h.bilinear k (Matrix.mulVecBilin K K)

private theorem algSolve {u u' u'' M M' b : RM} {v v' v'' y : K4}
    (hu : u.det ≠ 0) (hm : M.det ≠ 0)
    (h : u'' + b * u' = 0)
    (g : u' + u' + b * u = u * (M⁻¹ * M'))
    (q : M' *ᵥ v' + M *ᵥ v'' = M *ᵥ (u⁻¹ *ᵥ y)) :
    ((u'' *ᵥ v + u' *ᵥ v') + (u' *ᵥ v' + u *ᵥ v'')) +
      b *ᵥ (u' *ᵥ v + u *ᵥ v') = y := by
  calc
    _ = (u'' + b * u') *ᵥ v + (u' + u' + b * u) *ᵥ v' + u *ᵥ v'' := by
      simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    _ = u *ᵥ (M⁻¹ *ᵥ (M' *ᵥ v' + M *ᵥ v'')) := by
      rw [h, g, Matrix.zero_mulVec, zero_add, Matrix.mulVec_add,
        Matrix.mulVec_mulVec v'', Matrix.nonsing_inv_mul _ hm.isUnit, Matrix.one_mulVec]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    _ = y := by
      rw [q, Matrix.mulVec_mulVec _ M⁻¹, Matrix.nonsing_inv_mul _ hm.isUnit, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu.isUnit, Matrix.one_mulVec]

theorem solve {u : K4 → RM} {v t : K4 → K4} {y : K4}
    (h : Pairing g u m x) (a : HolAt v x)
    (inner : D 3 t x = m x *ᵥ ((u x)⁻¹ *ᵥ y))
    (outer : (fun p => m p *ᵥ D 3 v p) =ᶠ[nhdsZ x] t) :
    let z := D 3 (fun p => u p *ᵥ v p)
    D 3 z x + B g x *ᵥ z x = y := by
  rw [← D_eq outer, D_mv h.m_hol (hol_D a _)] at inner
  dsimp only
  have j := h.u_hol
  rw [D_mv j a,
    D_eq ((j.eventually.and a.eventually).mono fun _ p => D_mv p.1 p.2 3),
    D_plus (hol_mv (hol_D j _) a) (hol_mv j (hol_D a _)),
    D_mv (hol_D j _) a, D_mv j (hol_D a _)]
  exact algSolve h.u_det h.m_det h.second h.first inner

/-! ## Density correction -/

variable {S X T : K4 → RM} {v w : K4}

def bar : K4 →ₗ[K] RM where
  toFun v := Matrix.of fun i j => e i * v j + e j * v i
  map_add' := by
    intros
    ext
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    ring
  map_smul' := by
    intros
    ext
    simp only [RingHom.id_apply, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

def cap : K →ₗ[K] RM where
  toFun v := Matrix.of fun i j => e i * e j * v
  map_add' := by
    intros
    ext
    simp only [Matrix.add_apply, Matrix.of_apply, mul_add]
  map_smul' := by
    intros
    ext
    simp only [RingHom.id_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem bar_apply (v i j) : bar v i j = e i * v j + e j * v i := rfl
theorem cap_apply (v i j) : cap v i j = e i * e j * v := rfl
theorem e_apply (i) : e i = if i = 3 then 1 else 0 := Pi.single_apply ..

theorem bar_symm (v) : (bar v).IsSymm :=
  Matrix.ext fun _ _ => add_comm ..

theorem cap_symm (a) : (cap a).IsSymm :=
  Matrix.ext fun _ _ => congrArg (· * a) (mul_comm ..)

theorem bar_mv (v w : K4) : bar v *ᵥ w = (v ⬝ᵥ w) • e + w 3 • v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, bar_apply, e_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring!

theorem cap_mv (a) (w : K4) : cap a *ᵥ w = (w 3 * a) • e := by
  funext i
  simp only [Matrix.mulVec, dotProduct, cap_apply, e_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring!

def dv (f : K4 → K4) (x) := ∑ i, D i f x i

theorem div_eq (h : S =ᶠ[nhdsZ x] T) : divDen g S x = divDen g T x := by
  have d : dm S x = dm T x := by
    funext i
    ext j k
    exact D_eq (h.mono fun _ e => congrArg (fun m : RM => m j k) e) i
  rw [divDen, divDen, d, eq_of_eventuallyEq_nhdsZ h]

theorem div_zero (g : K4 → RM) (x) : divDen g (fun _ => 0) x = 0 := by
  funext i
  simp only [divDen, EE.divDen, dm_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, D_zoom, difZ_const, Pi.zero_apply]

theorem div_at (h : HolAt S x) (i) : divDen g S x i =
    (∑ a, D a S x a i) + ∑ a, ∑ b, christ g x i a b * S x a b := by
  simp only [divDen, EE.divDen, dm_D h]

theorem div_add (h : HolAt S x) (k : HolAt T x) :
    divDen g (fun y => S y + T y) x = divDen g S x + divDen g T x := by
  funext i
  simp only [Pi.add_apply, div_at h, div_at k, div_at (h.add k), D_plus h k, Matrix.add_apply,
    mul_add, Finset.sum_add_distrib]
  abel

theorem div_bar (hg : IsMetricAt g x) (h : HolAt f x) :
    divDen g (fun y => bar (f y)) x = D 3 f x + B g x *ᵥ f x + dv f x • e := by
  have d (i) : D i (fun y => bar (f y)) x = bar (D i f x) := h.difZ_linear bar _
  funext i
  simp only [div_at (h.linear bar), Pi.add_apply, d, bar_apply, e_apply, Pi.smul_apply,
    smul_eq_mul, B, C, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply, dv]
  tensor_ring! [hg.isSymmAt.christ_symm]

theorem div_cap (p : C g x *ᵥ e = 0) {a : K4 → K} (h : HolAt a x) :
    divDen g (fun y => cap (a y)) x = D 3 a x • e := by
  have d (i) : D i (fun y => cap (a y)) x = cap (D i a x) := h.difZ_linear cap _
  funext i
  have eq : christ g x i 3 3 = 0 := (Ce ..).symm.trans (congrFun p i)
  calc
    _ = D 3 a x * e i + christ g x i 3 3 * a x := by
      simp only [div_at (h.linear cap), d, cap_apply, e_apply]
      tensor_ring!
    _ = _ := by rw [eq, zero_mul, add_zero]; rfl

structure Repair (g S X T : K4 → RM) (x w : K4) : Prop where
  div_first : divDen g X x = -(S x *ᵥ w)
  div_next : divDen g T x = -(X x *ᵥ w)
  top : T x *ᵥ w = 0

theorem repair (hg : IsMetricAt g x) (p : C g x *ᵥ e = 0)
    (last : w 3 = 0) {a b : K4 → K}
    (h : HolAt f x) (ha : HolAt a x) (hb : HolAt b x)
    (hf : D 3 f x + B g x *ᵥ f x = -(S x *ᵥ w))
    (da : D 3 a x = -dv f x) (db : D 3 b x = -(f x ⬝ᵥ w)) :
    Repair g S (fun y => bar (f y) + cap (a y)) (fun y => cap (b y)) x w where
  div_first := by
    rw [div_add (h.linear bar) (ha.linear cap), div_bar hg h, div_cap p ha, hf, da,
      neg_smul, add_neg_cancel_right]
  div_next := by
    rw [div_cap p hb, db, neg_smul, Matrix.add_mulVec, bar_mv, cap_mv, last,
      zero_smul, zero_mul, zero_smul, add_zero, add_zero]
  top := by rw [cap_mv, last, zero_mul, zero_smul]

structure Strike (a : K4 → K) (x w : K4) (b : K) : Prop where
  hol : HolAt a x
  eq (i) : D i a x = b * w i

structure Sound (S : K4 → RM) (x : K4) : Prop where
  hol : HolAt S x
  symm : (S x).IsSymm

theorem div_smul (h : Sound S x) {a b} (e : Strike a x w b) :
    divDen g (fun y => a y • S y) x = a x • divDen g S x + b • (S x *ᵥ w) := by
  funext i
  simp only [div_at (e.hol.smul h.hol), D_scale e.hol h.hol, e.eq, Matrix.add_apply,
    Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_at h.hol,
    Matrix.mulVec, dotProduct]
  tensor_ring! [h.symm.apply]

theorem corrected (r : Repair g S X T x w)
    (h : Sound S x) (j : Sound X x) (k : Sound T x) {a b c : K4 → K} {d : K}
    (ha : Strike a x w (b x)) (hb : Strike b x w (c x)) (hc : Strike c x w d) :
    divDen g (fun y => a y • S y + b y • X y + c y • T y) x =
    a x • divDen g S x := by
  have a' := ha.hol.smul h.hol
  have b' := hb.hol.smul j.hol
  rw [div_add (a'.add b') (hc.hol.smul k.hol), div_add a' b',
    div_smul h ha, div_smul j hb, div_smul k hc,
    r.div_first, r.div_next, r.top, smul_neg, smul_neg, smul_zero]
  simp only [add_zero, ← add_assoc, add_neg_cancel_right]

def back (j : RM) : RM →ₗ[K] RM where
  toFun v := j.det • (j⁻¹ * v * (j⁻¹)ᵀ)
  map_add' := by intros; rw [mul_add, add_mul, smul_add]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply]

def forth (j v : RM) := j.det⁻¹ • (j * v * jᵀ)

theorem back_forth {j : RM} (h : j.det ≠ 0) (v) :
    back j (forth j v) = v := by
  change j.det • (j⁻¹ * (j.det⁻¹ • _) * _) = v
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_inv_smul₀ h, ← mul_assoc, ← mul_assoc, mul_assoc _ jᵀ,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ h.isUnit, one_mul, Matrix.transpose_one, mul_one]

theorem forth_back {j : RM} (h : j.det ≠ 0) (v) :
    forth j (back j v) = v := by
  change j.det⁻¹ • (j * (j.det • _) * _) = v
  rw [Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ h, ← mul_assoc, ← mul_assoc,
    mul_assoc _ (j⁻¹)ᵀ, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ h.isUnit, one_mul,
    Matrix.transpose_one, mul_one]

def traceBack (f : K4 → K4) (S : K4 → RM) (x) :=
  back (Jac f x) (S (f x))

theorem div_trace (h : Scene g f x) (j : HolAt S (f x)) :
    Jac f x *ᵥ divDen (induced g f) (traceBack f S) x =
    (Jac f x).det • divDen g S (f x) := by
  have e : traceBack f S = pullDen f S := by
    funext y
    rw [pullDen, jac_self]
    rfl
  rw [e, ← jac_self]
  exact h.chart.divDen_push h.target (niceM_zoom.mpr j)

theorem return_div (h : Scene g f x)
    (j : HolAt S (f x)) (k : HolAt T (f x)) {a : K}
    (e : divDen (induced g f) (traceBack f T) x = a • divDen (induced g f) (traceBack f S) x) :
    divDen g T (f x) = a • divDen g S (f x) := by
  apply smul_right_injective _ h.det
  dsimp only
  rw [← div_trace h k, e, Matrix.mulVec_smul, div_trace h j, smul_comm]

end Jacobi
end

section

open Jacobi ZoomCalc DSL Filter
open Rotate (RM)
open scoped Matrix
variable [Request] [Design] [Forecast] [Zoom]

variable [Stave.Theory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [Ribbon.CoreTheory]
  [EE.Theory] [Cal.ZoomTheory]

namespace Station
open Stave (Bright)
open SlotAperture
variable (s : Station)

/-! ## Back in the patches

Apply the geometry at lit points. The ODE coefficients then have
the required properties on the (slightly more restrictive) clear region.
-/

variable {v : K} {x y : K4}

theorem row_lit (l : s.Lit (atRow v x)) :
    ∀ᶠ y in nhdsZ x, s.Lit (atRow v y) :=
  ⟨s.b, fun _ h => s.light_stays l (at_near h)⟩

theorem row_clear (l : s.Clear (atRow v x)) :
    ∀ᶠ y in nhdsZ x, s.Clear (atRow v y) :=
  ⟨s.hold, fun _ h => s.clear_near l (at_near h)⟩

theorem row_D {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (F : Q → A) (v i) :
    row (D i F) v = Cal.D i (row F v) := funext fun _ => D_row ..

theorem map_J (v x) : Cal.Jac (s.map v) x = s.J (atRow v x) := by
  ext i j
  rw [jac_D (s.map_at v x)]
  exact congrFun (D_row ..).symm i

theorem nom_metric (v x) : EE.Spot.IsMetricAt (s.nom v) x where
  nice := Cal.niceM_zoom.mpr ((s.nom_width.holAt (v, x)).comp ((HolAt.const v).pair HolAt.id))
  det_ne := (s.ok.nom.healthy v x).det_neg.ne
  eventually_isSymm := Eventually.of_forall fun y => (s.ok.nom.healthy v y).symm

theorem map_scene (l : s.Lit (atRow v x)) :
    Jacobi.Scene (s.nom v) (s.map v) x := by
  refine ⟨⟨Cal.niceV_zoom.mpr (s.map_at v x), ?_⟩, s.nom_metric ..⟩
  rw [s.map_J]
  exact s.J_frame.regular _ l

/-! ## Leaf chart -/

def slotZ (v x y) := row s.phase v y + (s.z - row s.phase v x)
def leafPose (v x y) := (s.slotZ v x y, splitQ y)
def leaf (v x y) := s.tap v (s.leafPose v x y)
def tone (v) (p : K × Coord K) := (s.f v).u p.1 p.2.1
def root (v x y) := s.tone v (s.leafPose v x y)

theorem row_phase (v y) : HolAt (row s.phase v) y := row_at (s.phase_width.holAt _)

theorem slotZ_at (v x y) : HolAt (s.slotZ v x) y :=
  (s.row_phase v y).add (HolAt.const _)

theorem split_at (y) : HolAt (fun y => splitQ y) y := HolAt.id.linear splitQ

theorem pose_at (v x y) : HolAt (s.leafPose v x) y :=
  (s.slotZ_at v x y).pair (split_at y)

theorem leaf_at (v x y) : HolAt (s.leaf v x) y :=
  (s.tap_at v _).comp (s.pose_at v x y)

theorem tone_at (v p) : HolAt (s.tone v) p :=
  ((s.rich v).smooth.u.holAt _).comp (HolAt.id.fst.pair HolAt.id.snd.fst)

theorem root_at (v x y) : HolAt (s.root v x) y :=
  (s.tone_at v _).comp (s.pose_at v x y)

theorem slotZ_D (v x y i) : difZ (s.slotZ v x) y (e₄ i) = row s.grad v y i := by
  unfold slotZ
  rw [(s.row_phase v y).difZ_add (HolAt.const _), difZ_const, add_zero]
  exact (D_row ..).symm

theorem split_D (y i) : difZ (fun y => splitQ y) y (e₄ i) = Wing.unit i :=
  (HolAt.id.difZ_linear splitQ (e₄ i)).trans (by rw [difZ_id, split_unit])

theorem pose_D (v x y i) :
    difZ (s.leafPose v x) y (e₄ i) = (s.f v).direction (splitQ y) i := by
  unfold leafPose
  rw [(s.slotZ_at v x y).difZ_pair (split_at y), s.slotZ_D, split_D, row, s.grad_eq]
  rfl

theorem leaf_jac (v x y) :
    Cal.Jac (s.leaf v x) y = (s.f v).jac (s.slotZ v x y) (splitQ y) := by
  ext i j
  rw [jac_D (s.leaf_at v x y)]
  change difZ (s.leaf v x) y (e₄ j) i = _
  unfold leaf
  rw [(s.tap_at v _).difZ_comp (s.pose_at v x y), s.pose_D]
  rfl

theorem root_D (v x y i) :
    Cal.D i (s.root v x) y = (s.f v).opt (s.slotZ v x y) (splitQ y) i := by
  change difZ (s.root v x) y (e₄ i) = _
  unfold root
  rw [(s.tone_at v _).difZ_comp (s.pose_at v x y), s.pose_D]
  rfl

theorem slot_self (v x) : s.slotZ v x x = s.z := add_sub_cancel ..

theorem slot_line (v x) : ∀ᶠ y in Jacobi.line x, s.slotZ v x y = s.z := by
  rw [Jacobi.line, eventually_map]
  refine Eventually.of_forall fun t => ?_
  rw [slotZ]
  change (s.f v).theta (splitQ (x + t • e₄ 3)).1 + _ = _
  rw [map_add, map_smul, split_e, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  exact s.slot_self ..

theorem leaf_line (v x) : s.leaf v x =ᶠ[Jacobi.line x] s.map v :=
  (s.slot_line v x).mono fun y h => by rw [leaf, leafPose, h]; rfl

theorem jac_line (v x) : Cal.Jac (s.leaf v x) =ᶠ[Jacobi.line x] row s.LJ v :=
  (s.slot_line v x).mono fun y h => by rw [s.leaf_jac, h]

theorem slot_band (v x) :
    ∀ᶠ y in nhdsZ x, s.slotZ v x y ∈ s.g.band (-1) 1 := by
  unfold Stave.Gear.band
  split
  · have b := s.valid.port_pos
    have h := s.slotZ_at v x x
    have l := Cal.City.eventually_pos (Cal.nice_zoom.mpr h)
      (by rw [s.slot_self, z]; karith [b])
    have u := Cal.City.eventually_pos (Cal.nice_zoom.mpr ((HolAt.const s.g.port).sub h))
      (by rw [s.slot_self, z]; karith [b])
    exact (l.and u).mono fun _ p =>
      ⟨0, IntK.zero, by karith [b, p], by karith [b, p]⟩
  · exact Eventually.of_forall fun _ => trivial

theorem leaf_scene (l : s.Lit (atRow v x)) :
    Jacobi.Scene (s.nom v) (s.leaf v x) x := by
  refine ⟨⟨Cal.niceV_zoom.mpr (s.leaf_at v x x), ?_⟩, s.nom_metric ..⟩
  rw [line_self (s.jac_line v x)]
  exact s.LJ_frame.regular _ l

private theorem pose_optical {f : Wing K} {g : K4 → RM} {z a}
    (h : f.Posed s.g g z a) (i) :
    ((f.jac z a)ᵀ * g (f.hit z a) * f.jac z a) 3 i = -(f.opt z a i) := by
  have d : (f.adapt z a).det ≠ 0 := by rw [h.det_adapt]; exact h.opt_low.ne_zero
  have e : f.frame 0 z a * f.adapt z a = f.jac z a := by
    rw [Wing.frame, clipMat_zero_floor, mul_assoc, Matrix.nonsing_inv_mul _ d.isUnit, mul_one]
  have k : ∀ j, ((f.jac z a)ᵀ * g (f.hit z a)) 3 j =
      ((f.frame 0 z a)ᵀ * g (f.hit z a)) 3 j := by
    intro j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, h.frame_last]
  rw [Matrix.mul_apply]
  simp_rw [k]
  rw [← Matrix.mul_apply]
  rw [← e, ← mul_assoc]
  change (f.metric g 0 z a * f.adapt z a) 3 i = _
  simp only [Matrix.mul_apply, h.rosen, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, neg_mul, one_mul]
  simp [Wing.adapt]

theorem induced_eq (g f y) : induced g f y =
    (Cal.Jac f y)ᵀ * g (f y) * Cal.Jac f y := by
  rw [induced, EE.Spot.pull, EE.Spot.jac_self]
  rfl

theorem leaf_optical (l : s.Lit (atRow v x)) :
    ∀ᶠ y in nhdsZ x, Jacobi.Optical (induced (s.nom v) (s.leaf v x)) y := by
  have pose : ∀ᶠ y in nhdsZ x, (s.f v).Posed s.g (s.nom v) (s.slotZ v x y) (splitQ y) :=
    ((s.slot_band v x).and (s.row_lit l)).mono fun _ h => (s.rich v).posed h.1 h.2
  have d (y i) : Cal.D i (fun y => -s.root v x y) y =
      - (s.f v).opt (s.slotZ v x y) (splitQ y) i := by
    rw [← s.root_D]
    exact (s.root_at v x y).difZ_neg _
  refine (eventually_eventually_nhdsZ pose).mono fun y h =>
    Jacobi.optical (s.root_at v x y).neg (h.mono fun u k i => ?_) (h.mono fun u k => ?_)
  · rw [induced_eq, d, s.leaf_jac]; exact s.pose_optical k i
  · rw [d, k.opt_last, neg_zero]

theorem map_geodesic (l : s.Lit (atRow v x)) : acc (s.nom v) (s.map v) x = 0 := by
  have o := of_eventually_nhdsZ (s.leaf_optical l)
  rw [← Jacobi.acc_eq (s.leaf_line v x)]
  exact (s.leaf_scene l).acc_zero o

theorem ground_band : s.Band s.R := ⟨le_rfl, by karith [s.wide]⟩

abbrev fabric (v) := induced (s.nom v) (s.map v)

theorem pairing (p : s.Clear (atRow v x)) :
    Pairing (s.fabric v) (row s.uMat v) (row s.mMat v) x := by
  have l := s.clear_lit p
  have b := s.ground_band
  have n := (s.row_clear p).filter_mono line_le
  refine fundamental (s.map_scene l) ((s.row_lit l).mono fun _ => s.map_geodesic)
    (s.leaf_scene l) (s.leaf_optical l) (s.leaf_line v x)
    (row_at ((s.uMat_silk b).atPoint b.range _))
    (row_at ((s.mMat_silk b).atPoint b.range _)) ?_ ?_
  · refine (s.jac_line v x).trans (n.mono fun y g => ?_)
    change _ = _ * s.uMat (atRow v y)
    rw [s.uMat_clear g, s.map_J, ← mul_assoc,
      Matrix.mul_nonsing_inv _ (s.J_frame.regular _ (s.clear_lit g)).isUnit, one_mul]
  · filter_upwards [n, s.jac_line v x, s.leaf_line v x] with y g e f
    rw [induced_eq, f, e]
    exact s.mMat_clear g

end Station
end

/-! ## Second part: construction -/

section
open ZoomCalc Credit DSL
open Rotate (Iso RM)
open Cover (Z)
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

variable [Stave.Theory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [Ribbon.CoreTheory]
  [EE.Theory] [Cal.ZoomTheory]

namespace Station
open Stave (Bright)
variable (s : Station)

open Jacobi Filter

/-! ## Scales after the split -/

abbrev wPre := width s.e s.i 0.51
abbrev r₀ := width s.e s.i 0.52
def r₁ := s.r₀ + 3*s.g.η
def r₂ := s.r₁ + 3*s.g.η
abbrev r₃ := width s.e s.i 0.53

def purse := s.d - s.e.y.x * c 160 - 1e9 * s.wPre
def dPurse := s.d + s.e.y.x * c 175 - 1e9 * s.wPre

theorem r_outer :
    s.wPre ≤ 2*s.R ∧ s.R ≤ s.r₀ ∧ s.r₂ + 3*s.g.η ≤ s.r₃ ∧ s.r₃ ≤ 2*s.R := by
  change s.R + 0.51 * s.step ≤ _ ∧ _ ≤ s.R + 0.52 * s.step ∧
    s.R + 0.52 * s.step + 3*s.g.η + 3*s.g.η + 3*s.g.η ≤ s.R + 0.53 * s.step ∧
    s.R + 0.53 * s.step ≤ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> karith [s.wide, s.tiny]

theorem le₁ : s.r₀ ≤ s.r₁ := by unfold r₁; karith [s.tiny]
theorem le₂ : s.r₁ ≤ s.r₂ := by unfold r₂; karith [s.tiny]
theorem final_fee : s.r₂ + 3*s.g.η ≤ s.r₃ := s.r_outer.2.2.1
theorem le₃ : s.r₂ ≤ s.r₃ := by karith [s.tiny, s.final_fee]

theorem end_le : s.r₀ ≤ s.r₃ := (s.le₁.trans s.le₂).trans s.le₃

theorem r₀_ok : s.Band s.r₀ := ⟨s.r_outer.2.1, s.end_le.trans s.r_outer.2.2.2⟩
theorem r₃_ok : s.Band s.r₃ := ⟨s.r₀_ok.1.trans s.end_le, s.r_outer.2.2.2⟩
theorem r₁_ok : s.Band s.r₁ :=
  ⟨s.r₀_ok.1.trans s.le₁, (s.le₂.trans s.le₃).trans s.r₃_ok.2⟩
theorem r₂_ok : s.Band s.r₂ := ⟨s.r₁_ok.1.trans s.le₂, s.le₃.trans s.r₃_ok.2⟩

theorem save : s.d - s.e.y.x * c 163 ≤ s.purse - 100*s.P := by
  have k : s.e.y.x * c 160 + 102*(s.e.y.x * c 150) < s.e.y.x * c 163 := by yearprice []
  unfold purse
  karith [k, s.r_outer.1, s.wide, s.scales.2.2.2.2.2.2]

theorem dSave : s.d + s.e.y.x * c 173 ≤ s.dPurse - s.tip := by
  have k : s.e.y.x * c 173 + 2*(s.e.y.x * c 150) < s.e.y.x * c 175 := by yearprice []
  unfold dPurse
  karith [k, s.tip_box, s.r_outer.1, s.wide, s.scales.2.2.2.2.2.2]

/-! ## Seed -/

/-- Split assignment. -/
structure Work (S : Z → RM) : Prop where
  symm (z) : (S z).IsSymm
  uniform : UniformZ s.r₀ S
  price : Price s.purse S
  turns : Film.Turns s.e.group (Function.curry S)
  support (z) : S z ≠ 0 → z ∈ s.set.thru s.w
  div (v x) : s.r.waste (v, x) ≤ 0.8 →
    Price s.dPurse (EE.Spot.divDen (s.nom v) (Function.curry S v) x)

abbrev patch (S : Z → RM) := s.trim (fun q => S (s.Y q))
abbrev jacDet := s.trim (fun q => (s.J q).det)
abbrev jacRec := s.trim (fun q => (s.J q).det⁻¹)

def seed (S) (q) := s.jacDet q • (s.jacBack q * s.patch S q * (s.jacBack q)ᵀ)

variable {S : Z → RM} {q : Q} {v : K} {x : K4}

namespace Work
variable {s} (h : s.Work S)
include h

theorem patch : s.Silk false true s.r₀ s.purse (s.patch S) := by
  have k := s.silk_reach s.r₀_ok h.uniform h.price
  exact ⟨k.toFine, k.price, k.jumps, fun n => ⟨k.strong n, fun _ =>
    s.thru_firm (k.lit n) (h.support _ (s.trim_on n))⟩⟩
end Work

theorem envelop {m : RM} (h : m.IsSymm) (a : K) (b : RM) :
    (a • (b * m * bᵀ)).IsSymm := by
  refine Matrix.IsSymm.smul ?_ _
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, h.eq, mul_assoc]

theorem jacDet_jump : s.Jumps s.jacDet := by
  intro v v' t z j a a' l
  exact congrArg₂ (· • ·) (s.cut_jump j l) (s.J_carried.det j l)

theorem jacRec_jump : s.Jumps s.jacRec := by
  intro v v' t z j a a' l
  exact congrArg₂ (· • ·) (s.cut_jump j l) (congrArg Inv.inv (s.J_carried.det j l))

namespace Work
variable {s} (h : s.Work S)
include h

theorem seed : s.Silk true true s.r₀ (s.purse-s.P) (s.seed S) := by
  have a := s.J_frame.inv s.r₀_ok
  have k := (s.J_frame.det s.r₀_ok).smul ((a.mm h.patch).mm a.transpose)
  refine (k.fixFlag ?_).pay (by karith [s.wide])
  intro v v' t z j c d l
  exact congrArg₂ (· • ·) (s.jacDet_jump j l)
    (s.J_carried.sandwich_inv (s.turns_reach h.turns).trim j l)

theorem seed_symm (q) : (s.seed S q).IsSymm :=
  envelop ((h.symm _).smul _) _ _

theorem seed_eq (l : s.Lit q) : s.seed S q = Jacobi.back (s.J q) (S (s.Y q)) := by
  by_cases n : S (s.Y q) = 0
  · rw [Station.seed, Station.patch, trim, n, smul_zero, mul_zero, zero_mul, smul_zero, map_zero]
  have c := s.thru_clear l (h.support _ n)
  rw [Station.seed, Station.patch, jacBack, jacDet, s.trim_clear c, s.trim_clear c, s.trim_clear c]
  rfl

theorem seed_match (l : s.Lit (atRow v x)) :
    traceBack (s.map v) (Function.curry S v) =ᶠ[nhdsZ x] row (s.seed S) v :=
  (s.row_lit l).mono fun _ g => by rw [traceBack, s.map_J]; exact (h.seed_eq g).symm

end Work

/-! ## Making the corrections -/

def load (S q) := -(s.seed S q *ᵥ s.trim s.grad q)

/-- Feed the source through two primitives; see `Jacobi.solve`. -/
def feed₀ (S q) := s.mMat q *ᵥ (s.uInv q *ᵥ s.load S q)
def feed₁ (S q) := s.mInv q *ᵥ s.hem (s.feed₀ S) q
def feed₂ (S) := s.hem (s.feed₁ S)

/-- Solves the first-order system. -/
def rod (S) := D 3 (fun q => s.uMat q *ᵥ s.feed₂ S q)

def flush (S q) := -(∑ i, D i (s.rod S) q i)
def drop (S q) := -(s.rod S q ⬝ᵥ s.trim s.grad q)

/-- First correction in fixed-offset coordinates. -/
def X (S q) := bar (s.rod S q) + cap (s.hem (s.flush S) q)

/-- Second correction. -/
def XS (S q) := cap (s.hem (s.drop S) q)

namespace Silk
variable {s} {r p : ℝ} {f : Q → K} {F : Q → K4}

theorem cap (h : s.Silk true true r p f) : s.Silk true true r p (fun q => Jacobi.cap (f q)) := by
  refine mat fun i j => ?_
  simp only [cap_apply, e_apply]
  split_ifs <;> simp only [one_mul, zero_mul] <;> first | exact h | exact zero

theorem bar (h : s.Silk true true r p F) : s.Silk true true r p (fun q => Jacobi.bar (F q)) := by
  refine mat fun i j => ?_
  simp only [bar_apply, e_apply]
  refine add ?_ ?_
  all_goals split_ifs <;> simp only [one_mul, zero_mul] <;> first | exact h.component _ | exact zero

end Silk

namespace Work
variable {s} (h : s.Work S)
include h

theorem load : s.Silk true true s.r₀ (s.purse-3*s.P) (s.load S) :=
  (h.seed.mv (s.grad_silk s.r₀_ok)).neg.pay (by karith)

theorem feed₀ : s.Silk true true s.r₀ (s.purse-4*s.P) (s.feed₀ S) :=
  ((s.mMat_silk s.r₀_ok).mv ((s.uInv_silk s.r₀_ok).mv h.load)).pay (by karith [s.wide])

theorem feed₁ : s.Silk true true s.r₁ (s.purse-5*s.P) (s.feed₁ S) :=
  ((s.mInv_silk s.r₁_ok).mv
    (h.feed₀.stitch s.r₀_ok s.r₁_ok le_rfl)).pay (by karith [s.wide])

theorem feed₂ : s.Silk true true s.r₂ (s.purse-6*s.P) (s.feed₂ S) :=
  (h.feed₁.stitch s.r₁_ok s.r₂_ok le_rfl).pay (by karith [s.wide])

theorem rod : s.Silk true true s.r₂ (s.purse-7*s.P) (s.rod S) :=
  (((s.uMat_silk s.r₂_ok).mv h.feed₂).dif s.r₂_ok.range 3).pay
    (by karith [s.wide, s.r₂_ok.2])

theorem flush : s.Silk true true s.r₂ (s.purse-8*s.P) (s.flush S) :=
  (Silk.sum Finset.univ (fun i => (h.rod.dif s.r₂_ok.range i).component i)).neg.pay
    (by karith [s.wide, s.r₂_ok.2])

theorem drop : s.Silk true true s.r₂ (s.purse-9*s.P) (s.drop S) :=
  (h.rod.dot (s.grad_silk s.r₂_ok)).neg.pay (by karith)

theorem hem_flush : s.Silk true true s.r₃ (s.purse-10*s.P) (s.hem (s.flush S)) :=
  (h.flush.stitch s.r₂_ok s.r₃_ok s.final_fee).pay (by karith [s.wide])

theorem hem_drop : s.Silk true true s.r₃ (s.purse-10*s.P) (s.hem (s.drop S)) :=
  (h.drop.stitch s.r₂_ok s.r₃_ok s.final_fee).pay (by karith [s.wide])

end Work

/-- The terms of the corrected modulation. -/
structure Fiber (T : Q → RM) : Prop extends s.Silk true true s.r₃ (s.purse-10*s.P) T where
  symm (q : Q) : (T q).IsSymm

namespace Work
variable {s} (h : s.Work S)
include h

theorem first : s.Fiber (s.seed S) :=
  ⟨(h.seed.wider s.end_le).pay (by karith [s.wide]), h.seed_symm⟩

theorem second : s.Fiber (s.X S) :=
  ⟨((h.rod.bar.wider s.le₃).pay (by karith [s.wide])).add h.hem_flush.cap,
   fun _ => (bar_symm _).add (cap_symm _)⟩

theorem third : s.Fiber (s.XS S) :=
  ⟨h.hem_drop.cap, fun _ => cap_symm _⟩

end Work

/-! ## Local corrections -/

namespace Silk
variable {s} {r p : ℝ}
variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable {F : Q → A}

theorem along (h : s.Silk true true r p F) (e : s.Band r) (v x) :
    HolAt (row F v) x := row_at (h.atPoint e.range _)

theorem along_hem (h : s.Silk true true r p F) (c : s.Clear (atRow v x)) :
    Cal.D 3 (row (s.hem F) v) x = row F v x := by
  rw [← row_D]; exact s.hem_D h.lifts c

end Silk

theorem rod_row (S v) :
    row (s.rod S) v = Cal.D 3 (fun x => row s.uMat v x *ᵥ row (s.feed₂ S) v x) :=
  row_D (fun q => s.uMat q *ᵥ s.feed₂ S q) ..

namespace Work
variable {s} (h : s.Work S)
include h

theorem solves (c : s.Clear (atRow v x)) :
    Cal.D 3 (row (s.rod S) v) x + Jacobi.B (s.fabric v) x *ᵥ row (s.rod S) v x =
    -(row (s.seed S) v x *ᵥ row s.grad v x) := by
  rw [rod_row]
  refine solve (t := row (s.hem (s.feed₀ S)) v)
    (s.pairing c) (h.feed₂.along s.r₂_ok v x) ?_ ?_
  · rw [h.feed₀.along_hem c, row, Station.feed₀, s.uInv_clear c, Station.load, s.trim_clear c]
  · refine (s.row_clear c).mono fun y k => ?_
    change s.mMat (atRow v y) *ᵥ Cal.D 3 (row (s.hem _) v) y = _
    rw [h.feed₁.along_hem k, row, Station.feed₁, s.mInv_clear k, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (s.pairing k).m_det.isUnit, Matrix.one_mulVec]

theorem repairs (c : s.Clear (atRow v x)) :
    Repair (s.fabric v) (row (s.seed S) v) (row (s.X S) v) (row (s.XS S) v) x
      (row s.grad v x) := by
  have k := s.pairing c
  refine repair k.metric k.geodesic (s.grad_last (atRow v x))
    (h.rod.along s.r₂_ok ..) (h.hem_flush.along s.r₃_ok ..)
    (h.hem_drop.along s.r₃_ok ..) (h.solves c) ?_ ?_
  · rw [h.flush.along_hem c, dv]
    simp_rw [← row_D]
    rfl
  · rw [h.drop.along_hem c, row, Station.drop, s.trim_clear c]

end Work

/-! ## Returning to ambient coordinates -/

/-- When a fiber doesn't automatically vanish, correction and
frame calculations see no cutoff. This happens in particular
when waste is low. -/
def Free (q) := s.Fits true q → s.Clear q

theorem row_free (k : s.Free (atRow v x)) :
    ∀ᶠ y in nhdsZ x, s.Free (atRow v y) :=
  ⟨s.hold, fun _ d f => s.clear_near (k (s.fits_near f (at_near d).sub_symm)) (at_near d)⟩

def liftDensity (T : Q → RM) (q) :=
  s.jacRec q • (s.jacCut q * T q * (s.jacCut q)ᵀ)

theorem lift_zero {T : Q → RM} (h : T q = 0) :
    s.liftDensity T q = 0 := by rw [liftDensity, h, mul_zero, zero_mul, smul_zero]

theorem lift_clear (T) (k : s.Clear q) :
    s.liftDensity T q = forth (s.J q) (T q) := by
  rw [liftDensity, jacRec, jacCut, s.trim_clear k, s.trim_clear k, forth]

namespace Fiber
variable {s} {T : Q → RM} (h : s.Fiber T)
include h

theorem sound (v x) : Sound (row T v) x :=
  ⟨h.toSilk.along s.r₃_ok .., h.symm _⟩

theorem zero (f : ¬ s.Fits true q) : T q = 0 := by_contra fun n => f (h.fits n)

theorem row_zero (f : ¬ s.Fits true (atRow v x)) : row T v x = 0 := h.zero f

theorem div_quiet (f : ¬ s.Fits true (atRow v x)) :
    EE.Spot.divDen (s.fabric v) (row T v) x = 0 :=
  have g : row T v =ᶠ[nhdsZ x] (fun _ => 0) :=
    ⟨s.hold, fun _ d => h.row_zero fun w => f (s.fits_near w (at_near d).sub_symm)⟩
  (div_eq g).trans (div_zero ..)

theorem lift_back (k : s.Free q) :
    Jacobi.back (s.J q) (s.liftDensity T q) = T q := by
  by_cases f : s.Fits true q
  · rw [s.lift_clear T (k f), back_forth (s.J_frame.regular _ (s.strong_lit f.1))]
  · rw [s.lift_zero (h.zero f), map_zero, h.zero f]

theorem lift :
    s.Silk false true s.r₃ (s.purse-11*s.P) (s.liftDensity T) := by
  have a := s.J_frame.trim s.r₃_ok
  exact ((s.J_frame.detInv s.r₃_ok).smul
    ((a.mm h.toSilk).mm a.transpose)).pay (by karith [s.wide])

theorem lift_symm (q) : (s.liftDensity T q).IsSymm := envelop (h.symm _) _ _

theorem lift_turns : s.Turns (s.liftDensity T) := by
  intro v v' t z j a a' l
  rw [liftDensity, liftDensity, s.jacRec_jump j l, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ ((s.J_carried.trim.push (h.jumps rfl)) j l)

theorem lift_ready : s.Ready (s.liftDensity T) where
  flash := h.lift.flash
  deck l := by
    rw [h.lift_turns .refl l, Iso.az_zero, Iso.m_ident, Matrix.transpose_one, one_mul, mul_one]

end Fiber

namespace Work
variable {s} (h : s.Work S)
include h

theorem repairs_free (k : s.Free (atRow v x)) :
    Repair (s.fabric v) (row (s.seed S) v) (row (s.X S) v) (row (s.XS S) v) x
      (row s.grad v x) := by
  by_cases f : s.Fits true (atRow v x)
  · exact h.repairs (k f)
  · constructor
    · rw [h.second.div_quiet f, h.first.row_zero f, Matrix.zero_mulVec, neg_zero]
    · rw [h.third.div_quiet f, h.second.row_zero f, Matrix.zero_mulVec, neg_zero]
    · rw [h.third.row_zero f, Matrix.zero_mulVec]

theorem lift_seed (l : s.Lit q) :
    s.liftDensity (s.seed S) q = S (s.Y q) := by
  by_cases n : S (s.Y q) = 0
  · exact (s.lift_zero (by rw [h.seed_eq l, n, map_zero])).trans n.symm
  · rw [s.lift_clear _ (s.thru_clear l (h.support _ n)), h.seed_eq l,
      forth_back (s.J_frame.regular _ l)]

end Work

/-! ## Modulation -/

structure MeasureBeat (F : K × Q → RM) : Prop extends s.Beat s.r₃ 0.7 F where
  symm (q : K × Q) : (F q).IsSymm
  turns (t) : s.Turns (fun q => F (t, q))
  price : Price (s.d - s.e.y.x * c 163) F

namespace MeasureBeat
variable {s} {F G : K × Q → RM}

theorem add (h : s.MeasureBeat F) (k : s.MeasureBeat G) :
    s.MeasureBeat (fun y => F y + G y) where
  toBeat := h.toBeat.add k.toBeat
  symm y := (h.symm y).add (k.symm y)
  turns t _ _ _ _ j _ _ l := by
    rw [mul_add, add_mul]
    exact congrArg₂ (· + ·) (h.turns t j l) (k.turns t j l)
  price := h.price.add k.price

theorem post_turns (h : s.MeasureBeat F) (t) :
    Film.Turns s.e.group (fun v x => s.post F (t, v, x)) :=
  fun _ _ u z j x => (h.ready t).jump j (fun m => (Iso.az u z).m * m * (Iso.az u z).mᵀ)
    (by simp) (fun _ _ l => h.turns t j l) x

theorem post_symm (h : s.MeasureBeat F) (t z) : (s.post F (t, z)).IsSymm := by
  by_cases n : s.post F (t, z) = 0
  · rw [n]
    exact Matrix.isSymm_zero
  · obtain ⟨q, _, _, e⟩ := (h.ready t).find_Y n
    rw [post, e]; exact h.symm _

theorem post_price (h : s.MeasureBeat F) (t z) : Price (s.d - s.e.y.x * c 163) (s.post F (t, z)) := by
  by_cases n : s.post F (t, z) = 0
  · rw [n]; exact Price.zero
  · obtain ⟨q, _, _, e⟩ := (h.ready t).find_Y n
    rw [post, e]; exact h.price _

end MeasureBeat

theorem Fiber.note {s : Station} {T : Q → RM} (h : s.Fiber T) {p g}
    (k : s.Spike p g) (lo : -3*s.tip ≤ p) :
    s.MeasureBeat (s.profile g (s.liftDensity T)) where
  toBeat := s.profile_beat s.r₃_ok.range k h.lift.toFine h.lift_ready (fun _ n =>
    have a := s.key_on (s.strong_key (h.lift.strong n))
    ⟨by karith [a], by karith [a]⟩)
  symm _ := (h.lift_symm _).smul _
  turns t v v' u z j a a' l := by
    change g (s.spin (v', a') t) • s.liftDensity T (v', a') =
      _ * (g (s.spin (v, a) t) • _) * _
    rw [h.lift_turns j l, k.int (s.spin_jump j l t), Matrix.mul_smul, Matrix.smul_mul]
  price := fun _ => ((k.price _).smul (h.lift.price _)).mono
    (by karith [s.save, s.tip_box, s.wide, lo])

def play (S : Z → RM) (q) :=
  s.profile s.beta (s.liftDensity (s.seed S)) q +
  s.profile (dotK s.beta) (s.liftDensity (s.X S)) q +
  s.profile (dotK (dotK s.beta)) (s.liftDensity (s.XS S)) q

def dye (S : Z → RM) : Dye := fun v t x => s.post (s.play S) (t, v, x)

theorem Work.play {s : Station} (h : s.Work S) : s.MeasureBeat (s.play S) :=
  ((h.first.note s.spike (by karith [s.tip_pos])).add
    (h.second.note s.spike.dot (by karith [s.tip_pos]))).add
    (h.third.note s.spike.dot.dot (by karith))

/-! ## Dye divergence at lit lifts -/

def chime (v t) (x) := s.spin (atRow v x) t

theorem chime_hol (v t x) : HolAt (s.chime v t) x :=
  ((s.row_phase v x).add (HolAt.const _)).sub (HolAt.const _)

theorem chime_D (v t x i) :
    difZ (s.chime v t) x (e₄ i) = row s.grad v x i := by
  change difZ (fun y => row s.phase v y + s.sign*t - s.z) _ _ = _
  rw [((s.row_phase v x).add (HolAt.const _)).difZ_sub (HolAt.const _),
    (s.row_phase v x).difZ_add (HolAt.const _), difZ_const, difZ_const, add_zero, sub_zero]
  exact (D_row ..).symm

def strike (g : K → K) (v t x) := g (s.chime v t x)

theorem Spike.strike {s : Station} {p g} (h : s.Spike p g) (v t x) :
    Strike (s.strike g v t) x (row s.grad v x) (s.strike (dotK g) v t x) where
  hol := (h.toUniformZ.holAt _).comp (s.chime_hol ..)
  eq i := by
    change difZ (fun y => g (s.chime v t y)) x (e₄ i) = _
    rw [(h.toUniformZ.holAt _).difZ_comp (s.chime_hol v t x),
      s.chime_D, (h.toUniformZ.holAt _).difZ_eq_smul, smul_eq_mul, mul_comm]
    rfl

namespace Work
variable {s} (h : s.Work S)
include h

theorem dye_map (l : s.Lit (atRow v x)) (t) :
    s.dye S v t (s.map v x) = s.play S (t, atRow v x) := by
  have e : (v, s.map v x) = s.Y (atRow v x) := rfl
  rw [dye, e]
  exact (h.play.ready t).on_Y l

theorem trace_match (l : s.Lit (atRow v x)) (k : s.Free (atRow v x)) (t) :
    traceBack (s.map v) (s.dye S v t) =ᶠ[nhdsZ x] fun y =>
      s.strike s.beta v t y • row (s.seed S) v y +
      s.strike (dotK s.beta) v t y • row (s.X S) v y +
      s.strike (dotK (dotK s.beta)) v t y • row (s.XS S) v y := by
  filter_upwards [s.row_lit l, s.row_free k] with y g n
  rw [traceBack, h.dye_map g, s.map_J, Station.play,
    map_add, map_add]
  simp only [profile, map_smul, h.first.lift_back n,
    h.second.lift_back n, h.third.lift_back n]
  rfl

theorem trace_div (l : s.Lit (atRow v x)) (k : s.Free (atRow v x)) (t) :
    EE.Spot.divDen (s.fabric v) (traceBack (s.map v) (s.dye S v t)) x =
    s.strike s.beta v t x •
      EE.Spot.divDen (s.fabric v) (traceBack (s.map v) (Function.curry S v)) x := by
  rw [div_eq (h.seed_match l), div_eq (h.trace_match l k t)]
  exact corrected (h.repairs_free k) (h.first.sound ..) (h.second.sound ..) (h.third.sound ..)
    (s.spike.strike ..) (s.spike.dot.strike ..) (s.spike.dot.dot.strike ..)

theorem dye_width : UniformZ (2*s.P) (fun p : K × K × K4 => s.dye S p.1 p.2.1 p.2.2) :=
  h.play.toBeat.post_reg.comp
    (UniformZ.id.snd.fst.pair (UniformZ.id.fst.pair UniformZ.id.snd.snd))
    (fun _ _ g => g.snd.fst.pair (g.fst.pair g.snd.snd))

theorem dye_at (v t x) : HolAt (s.dye S v t) x :=
  (h.dye_width.holAt (v, t, x)).comp (f := fun y => (v, t, y))
    ((HolAt.const v).pair ((HolAt.const t).pair HolAt.id))

theorem local_div (l : s.Lit (atRow v x)) (w : s.r.waste (v, s.map v x) ≤ 0.8) (t) :
    Price (s.d + s.e.y.x * c 173) (EE.Spot.divDen (s.nom v) (s.dye S v t) (s.map v x)) := by
  have k : s.Free (atRow v x) := fun b => s.fits_clear b (w.trans_lt (by karith []))
  have n : HolAt (Function.curry S v) (s.map v x) :=
    (h.uniform.holAt (v, _)).comp ((HolAt.const v).pair HolAt.id)
  rw [return_div (s.map_scene l) n (h.dye_at v t _) (h.trace_div l k t)]
  exact ((s.spike.price _).smul (h.div _ _ w)).mono (by karith [s.dSave])

end Work

theorem map_lift (g : Bright (s.pad (v, x))) : ∃ y, s.Lit (atRow v y) ∧ s.map v y = x := by
  obtain ⟨j, n⟩ := s.sees g
  obtain ⟨l, e⟩ := s.sees_inverse n
  let q := s.pull j (v, x)
  refine ⟨pairQ q.2, ?_⟩
  rw [map, row, show atRow v (pairQ q.2) = q from at_pair q]
  exact ⟨l, congrArg Prod.snd e⟩

theorem dye_dark (g : ¬ Bright (s.pad (v, x))) (S t) : s.dye S v t x = 0 :=
  by_contra fun n => g (s.pad_publish (F := fun q => s.play S (t, q)) n)

namespace Work
variable {s} (h : s.Work S)
include h

theorem dye_div (w : s.r.waste (v, x) ≤ 0.8) (t) :
    Price (s.d + s.e.y.x * c 173) (EE.Spot.divDen (s.nom v) (s.dye S v t) x) := by
  by_cases g : Bright (s.pad (v, x))
  · obtain ⟨y, l, rfl⟩ := s.map_lift g
    exact h.local_div l w t
  · have n : s.dye S v t =ᶠ[nhdsZ x] (fun _ => 0) :=
      ⟨s.b, fun y d => s.dye_dark (x := y) (fun m => g (s.pad_ok.keep
        (show High s.b ((v, x)-(v, y)) from (highSelf _).pair (High.sub_symm d)) m)) ..⟩
    rw [div_eq n, Jacobi.div_zero]
    exact Price.zero

theorem good : (s.dye S).Good s.r s.e s.i s.d s.w s.spool where
  symm v t x := h.play.post_symm t (v, x)
  jumps := h.play.post_turns
  periodic v _ _ k := funext fun x => h.play.toBeat.post_periodic k (v, x)
  untiled e v t t' := funext fun x => h.play.toBeat.post_plain e t t' (v, x)
  uniform := h.dye_width
  woven := h.play.toBeat.post_woven
  price v t x := h.play.post_price t (v, x)
  div {z} g t := h.dye_div (v := z.1) (x := z.2) g t
  support v t x n :=
    have ⟨w, a, p, k, c⟩ := h.play.toBeat.post_support (t := t) (x := (v, x)) n
    ⟨w, a, p, le_trans (by karith []) k, c⟩

end Work

/-! ## Recovering the mean -/

theorem play_avg (S q) :
    (∫ᶻ t : Clock (Fin 1), s.play S (t 0, q) ∂unitZ) = s.liftDensity (s.seed S) q := by
  simp only [play, profile, integralZ_add, integralZ_smul_const]
  rw [s.spike.spin_avg, s.spike.dot.spin_avg, s.spike.dot.dot.spin_avg,
    s.beta_avg, s.spike.avg_dot, s.spike.dot.avg_dot, one_smul, zero_smul, zero_smul,
    add_zero, add_zero]

namespace Work
variable {s} (h : s.Work S)
include h

theorem mean (v x) : (s.dye S).mean v x = S (v, x) := by
  change (∫ᶻ t : Clock (Fin 1), s.dye S v (t 0) x ∂unitZ) = _
  by_cases g : Bright (s.pad (v, x))
  · obtain ⟨y, l, rfl⟩ := s.map_lift g
    simp only [h.dye_map l]
    rw [s.play_avg, h.lift_seed l]
  · simp only [s.dye_dark g, integralZ_zero]
    symm
    by_contra n
    obtain ⟨q, l, e⟩ := s.lift_Y (h.support _ n)
    exact g (e ▸ s.Y_bright l)

end Work
end Station

/-! ## Assembly -/

namespace Route
variable {r : Tray} {e : Venue} {p : Cover.Problem e.Wings} {χ}
variable {i : Fin e.y.steps} {d : ℝ} {S : Z → RM}

theorem turns (h : Route r e p χ) :
    p.PerM S ↔ Film.Turns e.group (Function.curry S) := by
  rw [← h.lattice]
  rfl

theorem fit (h : Route r e p χ) (f : Want r e i d S) :
    p.Fit S (width e i 0.51) (d - e.y.x * c 160) p.demand :=
  ⟨f.symm, f.uniform, f.price, h.turns.mpr f.jumps, fun _ n => h.need (f.support _ n)⟩

theorem wide (i : Fin e.y.steps) (h : Route r e p χ) : 1e10 * p.b ≤ width e i 0.51 := by
  rw [h.b]
  unfold width radial
  calc
    _ ≤ 1e10 * e.y.aim e.j 0 :=
      mul_le_mul_of_nonneg_left (Year.width_bounds ..).1 (by norm_num)
    _ ≤ _ := by yearprice []

theorem bigger (i : Fin e.y.steps) : width e i 0.51 < width e i 0.52 := by
  unfold width
  yearprice []

end Route

theorem paint {r : Tray} {e : Venue} {i d S}
    (ok : e.OK) (m : Manifest r e) (f : Want r e i d S) :
    ∃ (F : e.Wings → Spool) (T : e.Wings → Dye),
      (∀ w, (F w).Works r e w ∧ (T w).Good r e i d w (F w)) ∧
      ∀ v x, ∑ w, (T w).mean v x = S (v, x) := by
  obtain ⟨p, χ, h⟩ := m.route
  obtain ⟨S', fit, sum, k⟩ := h.coverage.split (h.wide i) (Route.bigger i) (h.fit f)
  let s (w) : Station := ⟨e, r, p, χ, w, i, d, ok, m, h⟩
  rw [h.nom] at k
  have a (w) : (s w).Work (S' w) := by
    refine ⟨(fit w).symm, (fit w).uniform, (fit w).price, h.turns.mp (fit w).per,
      (fit w).support, ?_⟩
    intro v x b
    have b' : r.waste (v, x) < 0.92 := b.trans_lt (by karith [])
    exact k w (v, x) (fun n => (h.waste n).not_gt b') _ (f.div b')
  refine ⟨fun w => (s w).spool, fun w => (s w).dye (S' w),
    fun w => ⟨(s w).works, (a w).good⟩, ?_⟩
  intro v x
  simp only [(a _).mean, ← Finset.sum_apply, sum]

end

section
open ZoomCalc

theorem provide [Stave.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [GenericTheory] [TransferTheory] [FilterTheory] [Ribbon.CoreTheory]
    [EE.Theory] [Cal.ZoomTheory] : Theory where
  latch h w _ _ _ _ j := latchVenue h w j
  brush ok h f := brush ok h f
  paint ok h f := paint ok h f

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pass.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass
