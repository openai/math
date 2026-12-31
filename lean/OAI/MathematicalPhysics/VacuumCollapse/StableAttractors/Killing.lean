module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Killing prolongation

Coordinate strain equation (Lie derivative prescribed), in covector variables.
The differentiated equation determines all second derivatives, so the
first jet satisfies a transport system. Consequences:

* `zero` — rigidity in the homogeneous case;
* `extend` — regular extension in star-like domains, **as a vector field**,
  not necessarily as a solution.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Killing

set_option autoImplicit false

open scoped EO Est PD

open Set Filter Topology
open AffineMap (lineMap)
open scoped Accelerate FastAdditive

variable {d : ℕ} {s D : Set (X d)} {x y : X d}
variable {A : X d → Arr3 d} {g h : X d → Mat d}
variable {w V : X d → X d} {b : ℝ} {k : ℕ∞}

/-- Lowering a field puts its Lie derivative in strain form. -/
public theorem strain_lie (hg : MetricAt 1 g x) (hv : CAt 1 V x) (i j : Fin d) :
    pd i (fun y => (g y).mv (V y)) x j + pd j (fun y => (g y).mv (V y)) x i =
      2 * (∑ k, christ g x k i j * (g x).mv (V x) k) + lie V g x i j := /-impl-/ by
  have e := lie_raise hg (hg.reg.mv hv)
  rw [lie_congr ((hg.ev (by decide)).mono (fun _ hg => Mat.inv_mv_mv hg.det _)) .rfl] at e
  rw [e]
  simp only [nabla1, christ_symm hg _ j i, Pi.add_apply, Mat.tp_apply, two_mul]
  abel

-- begin internal

/-! ## The prolonged system -/

-- Append a scalar constant `b` to the covector first jet to encode the source amplitude.

abbrev State (d : ℕ) := X d × (Fin d × Fin d → ℝ) × ℝ

def state (w : X d → X d) (b : ℝ) (x : X d) : State d :=
  (w x, fun p => pd p.1 w x p.2, b)

section
variable (A h)
open ContinuousLinearMap

def Strain (w : X d → X d) (b : ℝ) (x : X d) :=
  ∀ i j, pd i w x j + pd j w x i =
    2 * (∑ l, A x l i j * w x l) + h x i j * b

-- The three coordinate projections.

def W (l : Fin d) : State d →L[ℝ] ℝ :=
  (proj (φ := fun _ => ℝ) l).comp (fst ℝ _ _)

def J (i l : Fin d) : State d →L[ℝ] ℝ :=
  (proj (φ := fun _ => ℝ) (i, l)).comp ((fst ℝ _ _).comp (snd ℝ _ _))

def B : State d →L[ℝ] ℝ := (snd ℝ _ _).comp (snd ℝ _ _)

-- ∂ᵢ of the RHS of the (j,k) equation.

def entry (x : X d) (i j k : Fin d) : State d →L[ℝ] ℝ :=
  (2 : ℝ) • (∑ l, (pd i A x l j k • W l + A x l j k • J i l)) +
    pd i h x j k • B

-- ∂ᵢ ∂ⱼ wₖ.

def hessian (x : X d) (i j k : Fin d) : State d →L[ℝ] ℝ :=
  let E := entry A h x
  (2 : ℝ)⁻¹ • (E i j k + E j i k - E k i j)

-- ∂ᵢ of the full state.

def rhs (x : X d) (i : Fin d) : State d →L[ℝ] State d :=
  .prod (.pi (J i)) (.prod (.pi (fun p => hessian A h x i p.1 p.2)) 0)

end

lemma state_reg (hw : CAt (k+1) w x) : CAt k (state w b) x := by unfold state; est

lemma rhs_reg (ha : CAt (k+1) A x) (hh : CAt (k+1) h x) (i : Fin d) (z : State d) :
    CAt k (fun y => rhs A h y i z) x := by
  have entry_reg (i j r) : CAt k (fun y => entry A h y i j r z) x := by
    simp only [entry, add_apply, smul_apply, sum_apply]
    est
  have hessian_reg (j r) : CAt k (fun y => hessian A h y i j r z) x :=
    (CAt.const (2 : ℝ)⁻¹).smul (((entry_reg i j r).add (entry_reg j i r)).sub (entry_reg r i j))
  exact (CAt.const (fun l => J i l z)).prodMk
    ((CAt.pi_iff.mpr fun p : Fin d × Fin d => hessian_reg p.1 p.2).prodMk (CAt.const (0 : ℝ)))

lemma d_state (ha : CAt 1 A x) (hh : CAt 1 h x) (hw : CAt 2 w x)
    (e : ∀ᶠ y in 𝓝 x, Strain A h w b y) (i : Fin d) :
    pd i (state w b) x = rhs A h x i (state w b x) := by
  have d_eq (i j k) :
      pd i (pd j w) x k + pd i (pd k w) x j = entry A h x i j k (state w b x) := by
    have u := pd_congr i (e.mono fun _ e => e j k)
    pdiff at u
    simp only [entry, add_apply, smul_apply, sum_apply]
    exact u
  unfold state
  pdiff
  refine Prod.ext rfl (Prod.ext (funext fun ⟨j, k⟩ => ?_) rfl)
  change pd i (pd j w) x k = hessian A h x i j k (state w b x)
  simp only [hessian, smul_apply, sub_apply, add_apply, ← d_eq, smul_eq_mul]
  rw [pd_comm j i hw, pd_comm k i hw, pd_comm k j hw]
  ring

/-! ## Transport along segments -/

def coeff (A : X d → Arr3 d) (h : X d → Mat d) (p : X d × X d) (t : ℝ) :=
  ∑ i, (p.2 - p.1) i • rhs A h (lineMap p.1 p.2 t) i

/-- Linear propagator for the prolonged system, from `p.1` to `p.2`. -/
def send (A : X d → Arr3 d) (h : X d → Mat d) (p : X d × X d) :=
  Ode.prop (coeff A h p) 0 1

lemma coeff_reg (ha : COn (k+1) A s) (hh : COn (k+1) h s)
    (hxy : MapsTo (lineMap x y) (Icc (0 : ℝ) 1) s) (t) (ht : t ∈ uIcc (0 : ℝ) 1) :
    CAt k (Function.uncurry (coeff A h)) ((x, y), t) := by
  rw [uIcc_of_le zero_le_one] at ht
  refine .of_columns fun z => ?_
  simp only [Function.uncurry, coeff, sum_apply, smul_apply]
  refine ContDiffAt.sum fun i _ => ContDiffAt.fun_smul ?_
    (CAt.chain (x := ((x, y), t)) (f := fun p => lineMap p.1.1 p.1.2 p.2)
      (rhs_reg (ha _ (hxy ht)) (hh _ (hxy ht)) i (axis _ z))
      (by simp only [AffineMap.lineMap_apply_module]; est))
  change CAt k _ _
  est

lemma send_reg (ha : COn (k+1) A s) (hh : COn (k+1) h s)
    (hxy : MapsTo (lineMap x y) (Icc (0 : ℝ) 1) s) :
    CAt k (send A h) (x, y) :=
  (Ode.contDiffAt_prop_param (coeff_reg ha hh hxy)).comp
    (f := fun z => (z, (0 : ℝ), (1 : ℝ))) (x, y) (by fun_prop)

lemma send_state (hs : IsOpen s)
    (ha : COn 1 A s) (hh : COn 1 h s) (hw : COn 2 w s)
    (e : ∀ z ∈ s, Strain A h w b z)
    (hxy : MapsTo (lineMap x y) (Icc (0 : ℝ) 1) s) :
    send A h (x, y) (state w b x) = state w b y := by
  have c : Ode.Coeff (coeff A h (x, y)) 0 1 := fun t ht =>
    (coeff_reg (k := 0) ha hh hxy t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have u := c.eq_prop_apply (f := state w b ∘ lineMap x y) (fun t ht => ?_)
  · simp only [Function.comp_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] at u
    exact u.symm
  · rw [uIcc_of_le zero_le_one] at ht
    have hz := hxy ht
    have eqn := d_state (ha _ hz) (hh _ hz) (hw _ hz) ((hs.eventually_mem hz).mono e)
    have diff := (state_reg (b := b) (k := 1) (hw _ hz)).diff1.hasFDerivAt.comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
    simp only [fderiv_eq_sum, eqn] at diff
    simp only [coeff, sum_apply, smul_apply]
    exact diff.hasDerivWithinAt

-- end internal

/-! ## Consequences -/

/-- A Killing covector is determined by its first jet at one point, in a
connected chart. Here even arbitrary coefficients `Aᵏᵢⱼ` in the strain equation are OK. -/
public theorem zero {Y : X d → X d} {A : X d → Arr3 d}
    (hs : IsOpen s) (hc : IsPreconnected s) (hY : COn 2 Y s) (hA : COn 1 A s)
    (he : ∀ y ∈ s, ∀ i j, pd i Y y j + pd j Y y i = 2 * ∑ k, A y k i j * Y y k)
    (hx : x ∈ s) (hz : Y x = 0) (hdz : ∀ i, pd i Y x = 0) :
    ∀ y ∈ s, Y y = 0 := /-impl-/ by
  have e z (hz : z ∈ s) : Strain A (fun _ => 0) Y 0 z :=
    fun i j => by rw [he z hz, mul_zero, add_zero]
  have init : state Y 0 x = 0 :=
    Prod.ext hz (Prod.ext (funext fun p => congrFun (hdz p.1) p.2) rfl)
  intro y hy
  refine congrArg Prod.fst (hc.induction₂' (fun a b => state Y 0 a = 0 → state Y 0 b = 0)
    ?_ (fun _ _ _ _ _ _ f g h => g (f h)) hx hy init)
  intro z hz
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hs z hz
  have step {a b} (ha : a ∈ Metric.ball z r) (hb' : b ∈ Metric.ball z r)
      (h : state Y 0 a = 0) : state Y 0 b = 0 := by
    rw [← send_state hs hA (fun _ _ => .const _) hY e
      (fun _ ht => hb ((convex_ball _ _).lineMap_mem ha hb' ht)), h, map_zero]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)] with u hu
  have hz := Metric.mem_ball_self (x := z) hr
  exact ⟨step hz hu, step hu hz⟩

/-- Regular extension to a larger region by integrating from an inner spine `r`.
This needn't satisfy any equation off the original domain `s`. -/
public theorem extend {r : X d → X d} (hs : IsOpen s) (hsub : s ⊆ D)
    (hr : COn k r D) (hr' : MapsTo r D s)
    (seg : ∀ x ∈ D, MapsTo (lineMap (r x) x) (Icc (0 : ℝ) 1) D)
    (seg' : ∀ x ∈ s, MapsTo (lineMap (r x) x) (Icc (0 : ℝ) 1) s)
    (hg : ∀ x ∈ D, MetricAt (k+1+1) g x)
    (hh : COn (k+1) h D) (hv : COn (k+1+1) V s)
    (he : EqOn h (lie V g) s) :
    ∃ V', COn k V' D ∧ EqOn V' V s := /-impl-/ by
  let w x := (g x).mv (V x)
  have hw : COn (k+1+1) w s := fun x hx => (hg _ (hsub hx)).reg.mv (hv x hx)
  have ha : COn (k+1) (christ g) D := fun x hx => christ_reg (hg x hx).reg (hg x hx).det
  let tr x := send (christ g) h (r x, x) (state w 1 (r x))
  refine ⟨fun x => (g x).inv.mv (tr x).1, fun x hx => ?_, fun x hx => ?_⟩
  · have htr : CAt k tr x :=
      ((send_reg ha hh (seg _ hx)).comp (f := fun y => (r y, y)) x
        ((hr _ hx).prodMk contDiffAt_id)).clm_apply
        (((state_reg (hw _ (hr' hx))).lower le_self_add).comp x (hr _ hx))
    exact ((hg x hx).inv.reg.lower (le_self_add.trans le_self_add)).mv htr.fst
  · have hz : ∀ y ∈ s, Strain (christ g) h w 1 y := by
      intro y hy i j
      rw [mul_one, he hy]
      exact strain_lie ((hg _ (hsub hy)).lower le_add_self) ((hv _ hy).lower le_add_self) i j
    have e : tr x = state w 1 x :=
      send_state hs (fun _ hy => (ha _ (hsub hy)).lower le_add_self)
        (fun _ hy => (hh _ (hsub hy)).lower le_add_self)
        (hw.lower (by enat_omega)) hz (seg' x hx)
    dsimp only
    rw [e]
    exact Mat.inv_mv_mv (hg _ (hsub hx)).det _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Killing
