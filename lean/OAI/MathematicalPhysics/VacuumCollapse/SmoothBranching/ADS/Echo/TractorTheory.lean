module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.TractorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp.CommonEmptyGeoHypAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Radius

/-!
# Proof of the tractor construction

See `Echo.Tractor.API` for the algorithm.

We'll use the moving basis of ambient six-space consisting of
`n` (cone vector), `m`, and `r` (four tangent vectors, with
raised spacetime index). For a current, we can then take its
ambient slots, e.g., nr or rr. Taking slots of the divergence
gives a derivative part and terms due to the motion of the
basis. The latter are the key here.

* `eval_divergence`: basic differentiation formula.
* `nr_divergence`, `rr_divergence`: simplifying it when
  certain slots of the current are zero.
* We first derive what we need from a current in the
  desired normal form (vanishing slots nr and rr).
* Then we justify the two stages getting to this form.
  These are just pointwise algebra after applying the
  divergence formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

noncomputable section

namespace Tractor

open Matrix Cal Filter Ext
open Collar (V4 M4)
open Hyp (V6 M6)

local notation "I" => Fin 4

/-! ## Slot notation -/

section
variable {E : Type} [Field E] (A B : M6 E) (v w u : V6 E) (c : E)

lemma evM_add :
    ev (A + B) v w = ev A v w + ev B v w := by
  simp [ev, add_mulVec]

lemma evM_sub :
    ev (A - B) v w = ev A v w - ev B v w := by
  simp [ev, sub_mulVec]

lemma evM_smul :
    ev (c • A) v w = c * ev A v w := by
  simp [ev, smul_mulVec]

lemma evM_sum (f : I → M6 E) :
    ev (∑ i : I, f i) v w = ∑ i : I, ev (f i) v w := by
  simp [ev, sum_mulVec, dotProduct_sum]

lemma evL_sub :
    ev A (v - u) w = ev A v w - ev A u w := by
  simp [ev]

lemma evL_smul :
    ev A (c • v) w = c * ev A v w := by
  simp [ev]

lemma evL_sum (f : I → V6 E) :
    ev A (∑ i : I, f i) w = ∑ i : I, ev A (f i) w := by
  simp [ev, sum_dotProduct]

lemma evR_sub :
    ev A v (w - u) = ev A v w - ev A v u := by
  simp [ev, mulVec_sub]

lemma evR_smul :
    ev A v (c • w) = c * ev A v w := by
  simp [ev, mulVec_smul]

lemma evR_sum (f : I → V6 E) :
    ev A v (∑ i : I, f i) = ∑ i : I, ev A v (f i) := by
  simp [ev, mulVec_sum, dotProduct_sum]

lemma flip (h : Aᵀ = -A) : ev A v w = - ev A w v := by
  rw [ev, dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  rfl

lemma self [CharZero E] (h : Aᵀ = -A) : ev A v v = 0 :=
  self_eq_neg.mp (flip A v v h)

lemma dot_comm : ev Hyp.η6 v w = ev Hyp.η6 w v := by
  rw [ev, dotProduct_mulVec, ← mulVec_transpose,
    show (Hyp.η6 : M6 E)ᵀ = _ from (diagonal_transpose _), dotProduct_comm]
  rfl

lemma ev_wedge (s t : V6 E) :
    ev (wedge s t) v w =
    ev Hyp.η6 v s * ev Hyp.η6 w t - ev Hyp.η6 v t * ev Hyp.η6 w s := by
  simp [ev, wedge, sub_mulVec, vecMulVec_mulVec, dotProduct_comm _ w, mul_comm]

end

attribute [local simp] evM_sum evL_sum evR_sum evM_add evM_sub
  evM_smul evL_sub evR_sub evL_smul evR_smul ev_wedge

-- Internal lemmas over local calculus; allow a fixed background throughout.

set_option linter.unusedSectionVars false

open Ext.EE.Spot

variable {F E : Type}
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Streets F] [Spots F F] [City F] [Laws F F]
  [Cal.Circle F] [CircleLaw F] [Hyp.API]
  [Field E] [Algebra F E] [Algebra ℚ E] [CharZero E] [Spots F E] [Laws F E]

local notation "φ" => algebraMap F E
local notation "g" => FG.base E
local notation "Γ" => christ (FG.base E)
local notation "η" => Hyp.η6

lemma D_ev {x : V4 F} {A : V4 F → M6 E} {v w : V4 F → V6 E}
    (h : niceM A x) (hv : niceV v x) (hw : niceV w x) (i : I) :
    D i (fun y => ev (A y) (v y) (w y)) x =
      ev (dm A x i) (v x) (w x) +
      ev (A x) (dv v x i) (w x) +
      ev (A x) (v x) (dv w x i) := by
  unfold ev
  rw [D_dotProduct hv (h.mulVec hw), dv_mulVec h hw, dotProduct_add]
  abel

/-! ## Frame geometry -/

variable (E) (x : V4 F) (i j : I)

lemma eta_map : Hyp.η6.map φ = η := by
  rw [Hyp.η6, Hyp.η6, diagonal_map (map_zero _)]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => exact map_one φ
  | cast j =>
    simp only [Hyp.last, Fin.snoc_castSucc]
    cases j using Fin.cases with
    | zero => simp [Hyp.pair]
    | succ k => cases k using Fin.cases <;> simp [Hyp.pair, Collar.put_succ]

lemma dot_map (v w : V6 F) :
    ev η (φ ∘ v) (φ ∘ w) = φ (Hyp.dot6 v w) := by
  rw [ev, Hyp.dot6, RingHom.map_dotProduct]
  rw [show φ ∘ (η *ᵥ w) = _ from funext (RingHom.map_mulVec φ η w), eta_map]

@[local simp] lemma nn : ev η (n E x) (n E x) = 0 := by
  rw [n, dot_map, Hyp.n6_null, map_zero]

@[local simp] lemma mn : ev η (m E x) (n E x) = 1 := by
  rw [dot_comm, m, n, dot_map, Hyp.n6_m6, map_one]

@[local simp] lemma ne : ev η (n E x) (e E x i) = 0 := by
  rw [n, e, dot_map, Hyp.dot6, dotProduct_mulVec]
  exact (congrArg _ (congrFun (Hyp.n6_e x) i)).trans (map_zero φ)

@[local simp] lemma me : ev η (m E x) (e E x i) = 0 := by
  rw [m, e, dot_map, Hyp.dot6, dotProduct_mulVec]
  exact (congrArg _ (congrFun (Hyp.m6_e x) i)).trans (map_zero φ)

@[local simp] lemma ee : ev η (e E x i) (e E x j) = g x i j := by
  rw [e, e, dot_map, Hyp.dot6, dotProduct_mulVec]
  exact congrArg φ (Matrix.ext_iff.mpr (Hyp.e6_metric x) i j)

@[local simp] lemma nr : ev η (n E x) (r E x i) = 0 := by simp [r]

@[local simp] lemma rn : ev η (r E x i) (n E x) = 0 := by rw [dot_comm, nr]

@[local simp] lemma mr : ev η (m E x) (r E x i) = 0 := by simp [r]

lemma g_symm : g x i j = g x j i :=
  congrArg φ ((Hyp.isMetric_g x).isMetric.isSymm.apply j i)

lemma up_symm : gUp E x i j = gUp E x j i :=
  congrArg φ ((Hyp.isMetric_g x).isMetric.inv_isSymm.apply j i)

lemma up_g : (∑ k, gUp E x i k * g x k j) = if i = j then 1 else 0 := by
  rw [← one_apply, ← Matrix.mul_apply, gUp, FG.base, ← Matrix.map_mul,
    nonsing_inv_mul _ (Hyp.isMetric_g x).isMetric.isUnit_det,
    Matrix.map_one _ (map_zero φ) (map_one φ)]

lemma g_up : (∑ k, g x i k * gUp E x k j) = if i = j then 1 else 0 := by
  rw [← one_apply, ← Matrix.mul_apply, gUp, FG.base, ← Matrix.map_mul,
    mul_nonsing_inv _ (Hyp.isMetric_g x).isMetric.isUnit_det,
    Matrix.map_one _ (map_zero φ) (map_one φ)]

@[local simp] lemma re : ev η (r E x i) (e E x j) = if i = j then 1 else 0 := by
  simp [r, up_g]

@[local simp] lemma er : ev η (e E x i) (r E x j) = if j = i then 1 else 0 := by rw [dot_comm, re]

@[local simp] lemma rr : ev η (r E x i) (r E x j) = gUp E x i j := by
  rw [r]
  simp

lemma lower : e E x i = ∑ j, g x i j • r E x j := by
  simp only [r, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, g_up, ite_smul]

lemma resolve (v : V6 E) :
    v = (ev η (n E x) v + ev η (m E x) v) • n E x + ev η (n E x) v • m E x +
      ∑ i, ev η (e E x i) v • r E x i := by
  let A := (Hyp.e6 x).map φ
  have vm (a b : V6 F) : (vecMulVec a b).map φ =
      vecMulVec (φ ∘ a) (φ ∘ b) := by ext i j; exact map_mul φ (a i) (b j)
  have h := congrArg (fun M => M.map φ) (Hyp.resolve6 x)
  simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, vm, eta_map,
    Matrix.map_one _ (map_zero φ) (map_one φ), transpose_map] at h
  have hh := congrArg (fun M => M *ᵥ v) h
  simp only [← mulVec_mulVec, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    one_mulVec] at hh
  have tang : (∑ i, ev η (e E x i) v • r E x i) =
      A *ᵥ gUp E x *ᵥ Aᵀ *ᵥ η *ᵥ v := by
    simp only [r, Finset.smul_sum, smul_smul, mul_comm (ev ..)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    funext k
    rw [Finset.sum_apply, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [up_symm E x _ j]
    exact mul_comm _ (A k j)
  rw [tang, add_smul, add_comm _ (A *ᵥ _), ← add_assoc, ← add_assoc]
  exact hh.symm

lemma nice_n : niceV (n E) x :=
  fun k => nice_map (Hyp.nice_n6 x k)

lemma nice_m : niceV (m E) x :=
  fun k => nice_map (Hyp.nice_m6 x k)

lemma nice_e : niceV (fun y => e E y i) x :=
  fun k => nice_map (Hyp.nice_e6 x k i)

lemma nice_g : niceM (FG.base E) x :=
  fun a b => nice_map ((Hyp.isMetric_g x).nice a b)

lemma nice_up : niceM (gUp E) x :=
  fun a b => nice_map ((Hyp.isMetric_g x).nice.inv (Hyp.isMetric_g x).det_ne a b)

lemma nice_r : niceV (fun y => r E y i) x := by
  intro a
  simp only [r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact nice_sum fun j => (nice_up E x i j).mul (nice_e E x j a)

/-! ## Moving frame derivatives -/

lemma dn : dv (n E) x i = e E x i := by
  funext k
  exact (D_map (Hyp.nice_n6 x k) i).trans
    (congrArg φ (Matrix.ext_iff.mpr (Hyp.jac_n6 x) k i))

lemma dm_vec : dv (m E) x i = - (if i = 0 then 1 else 0 : E) • e E x i := by
  funext k
  refine (D_map (Hyp.nice_m6 x k) i).trans ?_
  refine (congrArg φ (congrFun (Hyp.dm6 x i) k)).trans ?_
  split
  · simp [e]
  · simp

lemma de : dv (fun y => e E y j) x i =
    (∑ k, Γ x k i j • e E x k) -
      φ (Hyp.h x i j) • n E x -
      g x i j • m E x := by
  funext l
  refine (D_map (Hyp.nice_e6 x l j) i).trans ?_
  have a := Matrix.ext_iff.mpr (Hyp.gauss6 x i) l j
  rw [Matrix.sub_apply, sub_eq_iff_eq_add'] at a
  refine (congrArg φ a).trans ?_
  simp [Matrix.mul_apply, vecMulVec_apply, Hyp.christMat, WCart.Radius.christ_base,
    e, n, m, FG.base, Finset.sum_apply, mul_comm, sub_eq_add_neg, add_assoc, -algebraMap_smul]

-- The component of dr along n will never be needed.

def coeff (a b : I) (x : V4 F) : E :=
  ev η (n E x) (dv (fun y => r E y b) x a) +
    ev η (m E x) (dv (fun y => r E y b) x a)

@[local simp] lemma ev_zero (v w : V6 E) : ev 0 v w = 0 := by simp [ev]

lemma dr :
    dv (fun y => r E y j) x i =
      coeff E i j x • n E x - (if i = j then 1 else 0 : E) • m E x -
      ∑ k, Γ x j i k • r E x k := by
  have a := D_ev (niceM.const η) (nice_n E x) (nice_r E x j) i
  simp only [nr, D_const, dm_const, Pi.zero_apply, ev_zero, dn, er, zero_add] at a
  rw [eq_comm, add_comm, ← eq_neg_iff_add_eq_zero] at a
  simp only [eq_comm (a := j) (b := i)] at a
  have b (k) : ev η (e E x k) (dv (fun y => r E y j) x i) = - Γ x j i k := by
    have t := D_ev (niceM.const η) (nice_e E x k) (nice_r E x j) i
    simp [D_const, dm_const, de, -algebraMap_smul] at t
    exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans t.symm)
  refine (resolve E x _).trans ?_
  simp only [coeff, a, b, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ## Currents -/

variable {E x i j}

def Good (p : V4 F → Current E) (x : V4 F) : Prop :=
  (∀ a, niceM (fun y => p y a) x) ∧ (∀ a, (p x a)ᵀ = -p x a)

def High (p : V4 F → Current E) (x : V4 F) : Prop :=
  ∀ a i, ev (p x a) (n E x) (r E x i) = 0

def Thin (p : V4 F → Current E) (x : V4 F) : Prop :=
  ∀ a i j, ev (p x a) (r E x i) (r E x j) = 0

variable {p : V4 F → Current E}

lemma eval_divergence {v w : V4 F → V6 E}
    (h : Good p x) (hv : niceV v x) (hw : niceV w x) :
    ev (divergence p x) (v x) (w x) =
      (∑ a, D a (fun y => ev (p y a) (v y) (w y)) x) -
      (∑ a, ev (p x a) (dv v x a) (w x)) -
       ∑ a, ev (p x a) (v x) (dv w x a) := by
  rw [divergence, evM_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by
    rw [D_ev (h.1 a) hv hw, add_right_comm, add_sub_cancel_right, add_sub_cancel_right]
    rfl

lemma D_zero_slots {v w : V4 F → V6 E}
    (h : ∀ᶠ y in hood x, ∀ a, ev (p y a) (v y) (w y) = 0) :
    (∑ a, D a (fun y => ev (p y a) (v y) (w y)) x) = 0 :=
  Finset.sum_eq_zero fun a _ =>
    (D_congr (nice_const 0) (h.mono fun _ hy => (hy a).symm) a).symm.trans (D_const a 0)

/-- Main formula for currents with vanishing nr.
An algebraic trace and a shift to nm. -/
lemma nr_divergence (h : Good p x) (hi : ∀ᶠ y in hood x, High p y) (i) :
    ev (divergence p x) (n E x) (r E x i) =
      ev (p x i) (n E x) (m E x) - ∑ a, ev (p x a) (e E x a) (r E x i) := by
  have H := hood_self hi
  unfold High at H
  rw [eval_divergence h (nice_n E x) (nice_r E x i),
    D_zero_slots (hi.mono fun _ h a => h a i)]
  simp only [dr, evR_sub, evR_smul]
  simp [dn, fun a => self _ (n E x) (h.2 a), H]
  abel

lemma rr_divergence (h : Good p x) (hi : High p x) (ht : ∀ᶠ y in hood x, Thin p y)
    (i j) :
    ev (divergence p x) (r E x i) (r E x j) =
      ev (p x i) (m E x) (r E x j) - ev (p x j) (m E x) (r E x i) := by
  rw [eval_divergence h (nice_r E x i) (nice_r E x j),
    D_zero_slots (ht.mono fun _ h a => h a i j)]
  have T := hood_self ht
  unfold Thin at T
  simp only [dr, evR_sub, evR_smul, evL_sub, evL_smul]
  unfold High at hi
  simp [hi, T,
    fun a => flip _ (r E x i) (m E x) (h.2 a),
    fun a => flip _ (r E x i) (n E x) (h.2 a)]

/-! ## Reading the result in normal form -/

def Carries (v : V4 F → V4 E) (p : V4 F → Current E) (x : V4 F) : Prop :=
  Good p x ∧ divergence p x = source x (v x)

variable {v : V4 F → V4 E}

lemma normal_nm (h : Carries v p x) (hi : ∀ᶠ y in hood x, High p y) (ht : Thin p x) (a) :
    ev (p x a) (n E x) (m E x) = 0 := by
  have d := nr_divergence h.1 hi a
  have z : ev (divergence p x) (n E x) (r E x a) = 0 := by simp [h.2, source]
  unfold Thin at ht
  simpa [z, lower, ht] using! d.symm

lemma normal_read (h : ∀ᶠ y in hood x, Carries v p y)
    (hi : ∀ᶠ y in hood x, High p y) (ht : ∀ᶠ y in hood x, Thin p y) :
    (read x (p x)).IsSymm ∧
      WAction.divB Collar.z g (fun y => read y (p y)) x = Collar.z x • v x := by
  have H := hood_self h
  have hi₀ := hood_self hi
  unfold High at hi₀
  have T := hood_self ht
  unfold Thin at T
  have w : ∀ᶠ y in hood x, ∀ a, ev (p y a) (n E y) (m E y) = 0 := by
    filter_upwards [h, hood_hood hi, ht] using fun _ => normal_nm
  constructor
  · ext i j
    apply sub_eq_zero.mp
    change ev (p x j) (m E x) (r E x i) - ev (p x i) (m E x) (r E x j) = 0
    rw [← rr_divergence H.1 hi₀ ht, H.2]
    simp [source]
  have tr : EE.pair (g x) (read x (p x)) = 0 := by
    have d := eval_divergence H.1 (nice_n E x) (nice_m E x)
    have z : ev (divergence p x) (n E x) (m E x) = 0 := by simp [H.2, source]
    rw [z, D_zero_slots w] at d
    simp only [dm_vec, evR_smul] at d
    simpa [dn, lower, hi₀,
      fun a i => flip _ (r E x i) (m E x) (H.1.2 a)] using! d.symm
  rw [WAction.divB, tr, zero_smul, add_zero]
  congr 1
  funext i
  have d := eval_divergence H.1 (nice_m E x) (nice_r E x i)
  have z : ev (divergence p x) (m E x) (r E x i) = v x i := by simp [H.2, source]
  rw [z] at d
  simp only [dm_vec, evL_smul, dr, evR_sub, evR_smul] at d
  simpa [fun a => self _ (m E x) (H.1.2 a), lower, T,
    fun a => flip _ (m E x) (n E x) (H.1.2 a), hood_self w] using! d.symm

/-! ## Admissible modifications -/

lemma divergence_apply (p : V4 F → Current E) (x : V4 F) (i j) :
    divergence p x i j = ∑ a, D a (fun y => p y a i j) x := by
  simp [divergence, Matrix.sum_apply]

lemma nice_divergence (h : Good p x) : niceM (divergence p) x := by
  intro i j
  simp only [divergence_apply]
  exact nice_sum fun a => (h.1 a i j).diff _

lemma D_eq_neg {f k : V4 F → E} (hk : nice k x)
    (e : ∀ᶠ y in hood x, f y = -k y) (i) :
    D i f x = - D i k x :=
  (D_congr hk.neg (e.mono fun _ h => h.symm) i).symm.trans (D_neg hk i)

lemma skew_divergence (h : ∀ᶠ y in hood x, Good p y) :
    (divergence p x)ᵀ = - divergence p x := by
  ext i j
  rw [transpose_apply, Matrix.neg_apply, divergence_apply, divergence_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => D_eq_neg ((hood_self h).1 a i j) ?_ _
  exact h.mono fun _ h => Matrix.ext_iff.mpr (h.2 a) i j

lemma double_divergence (q : I → V4 F → Current E)
    (h : ∀ᶠ y in hood x, (∀ a, Good (q a) y) ∧ (∀ a b, q a y b = - q b y a))
    (i j) :
    (∑ a, D a (fun y => divergence (q a) y i j) x) = 0 := by
  have nq (a b) := ((hood_self h).1 a).1 b i j
  simp_rw [divergence_apply, D_sum (fun b => (nq _ b).diff b)]
  apply self_eq_neg.mp
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [D_comm (nq a b)]
  apply D_eq_neg ((nq b a).diff a)
  filter_upwards [h, hood_hood h] with y hy hh
  apply D_eq_neg ((hy.1 b).1 a i j)
  exact hh.mono fun z hz => Matrix.ext_iff.mpr (hz.2 a b) i j

def Admissible (Q : V4 F → Current E → I → Current E) : Prop :=
  ∀ (p : V4 F → Current E) x, Good p x →
    (∀ a, Good (fun y => Q y (p y) a) x) ∧
    (∀ a b, Q x (p x) a b = - Q x (p x) b a)

lemma carries_stage {Q : V4 F → Current E → I → Current E}
    (ad : Admissible Q) (h : ∀ᶠ y in hood x, Carries v p y) :
    Carries v (stage Q p) x := by
  let q (a : I) (y : V4 F) := Q y (p y) a
  have P := (hood_self h).1
  have nq (a) : niceM (divergence (q a)) x :=
    nice_divergence ((ad _ _ P).1 a)
  refine ⟨⟨fun a => (P.1 a).add (nq a), ?_⟩, ?_⟩
  · intro a
    have hq : ∀ᶠ y in hood x, Good (q a) y := h.mono fun _ hy => (ad _ _ hy.1).1 a
    rw [stage, transpose_add, P.2 a, skew_divergence hq]
    exact (neg_add ..).symm
  · rw [← (hood_self h).2]
    ext i j
    rw [divergence_apply, divergence_apply]
    change (∑ a, D a (fun y => p y a i j + divergence (q a) y i j) x) = _
    simp only [D_add (P.1 _ i j) (nq _ i j), Finset.sum_add_distrib]
    rw [double_divergence q (h.mono fun _ hy => ad _ _ hy.1), add_zero]

@[local simp] lemma skew_wedge (v w : V6 E) : (wedge v w)ᵀ = - wedge v w := by
  simp [wedge]

lemma carries_sk (np : ∀ a, niceM (fun y => p y a) x)
    (h : divergence p x = source x (v x)) :
    Carries v (sk ∘ p) x := by
  refine ⟨⟨fun a => ((np a).sub (np a).transpose).smul (nice_const _), ?_⟩, ?_⟩
  · simp [sk, ← smul_neg]
  · have s : (source x (v x))ᵀ = - source x (v x) := by simp [source, transpose_sum]
    ext i j
    rw [divergence_apply]
    simp only [Function.comp_apply, sk, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, transpose_apply, D_const_mul _ ((np _ i j).sub (np _ j i)),
      D_sub (np _ i j) (np _ j i), ← Finset.mul_sum, Finset.sum_sub_distrib, ← divergence_apply, h]
    rw [← transpose_apply (source x (v x)) i j, s, Matrix.neg_apply]
    ring

/-! ## First stage -/

lemma nice_wedge {v w : V4 F → V6 E} (hv : niceV v x) (hw : niceV w x) :
    niceM (fun y => wedge (v y) (w y)) x :=
  let h := (niceM.const η).mulVec hv
  let k := (niceM.const η).mulVec hw
  fun i j => ((h i).mul (k j)).sub ((k i).mul (h j))

lemma nice_sumM {f : V4 F → Current E}
    (h : ∀ i, niceM (fun y => f y i) x) : niceM (fun y => ∑ i, f y i) x := by
  intro i j
  simp only [Matrix.sum_apply]
  exact nice_sum fun k => h k i j

lemma nice_div {f : V4 F → E} (h : nice f x) (c : E) :
    nice (fun y => f y / c) x := by simpa [div_eq_mul_inv] using h.mul (nice_const c⁻¹)

lemma nice_u (h : Good p x) : niceM (fun y => u y (p y)) x := by
  have b (a i) : nice (fun y => ev (p y a) (n E y) (r E y i)) x :=
    (nice_n E x).dot ((h.1 a).mulVec (nice_r E x i))
  intro i j
  simp only [u, of_apply]
  exact nice_div ((b i j).sub ((nice_up E x i j).mul (nice_div
    (nice_sum fun k => nice_sum fun l => (nice_g E x k l).mul (b k l)) _))) _

lemma admissible_first : Admissible (F := F) (E := E) first := by
  intro p x h
  constructor
  · intro a
    refine ⟨?_, fun b => ?_⟩
    · intro b
      unfold first
      apply niceM.sub
      · exact nice_sumM fun j =>
          (nice_wedge (nice_r E x b) (nice_e E x j)).smul (nice_u h a j)
      · exact nice_sumM fun j =>
          (nice_wedge (nice_r E x a) (nice_e E x j)).smul (nice_u h b j)
    · simp [first, transpose_sum]
      abel
  · intro a b; simp [first]

lemma trace_u (x : V4 F) (p : Current E) :
    EE.pair (g x) (u x p) =
      (∑ i, ∑ j, g x i j * ev (p i) (n E x) (r E x j)) / 6 := by
  have one (i) : ∑ j, g x i j * gUp E x i j = 1 := by
    simp [up_symm E x i _, g_up]
  simp only [EE.pair, u, of_apply, ← mul_div_assoc, mul_sub, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, one]
  norm_num
  ring

lemma trace_first (x : V4 F) (p : Current E) (a i : I) :
    (∑ b, ev (first x p a b) (e E x b) (r E x i)) = ev (p a) (n E x) (r E x i) := by
  have b : (∑ b, ∑ j, u x p a j * (g x b j * gUp E x i b)) = u x p a i := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, mul_comm (g x _ _) (gUp E x _ _), up_g]
  have c : (∑ b, ∑ j, u x p b j * (g x b j * gUp E x i a)) =
      EE.pair (g x) (u x p) * gUp E x a i := by
    rw [up_symm E x i a]
    simp [EE.pair, ← mul_assoc, ← Finset.sum_mul, mul_comm (u x p _ _) (g x _ _)]
  simp [first, mul_sub, Finset.sum_sub_distrib, b, c]
  rw [trace_u]
  simp only [u, of_apply]
  ring

lemma high_first (h : Good p x) : High (stage first p) x := by
  intro a i
  have nh (y) : High (fun y => first y (p y) a) y := by
    intro b j; simp [first]
  rw [stage, evM_add, nr_divergence ((admissible_first _ _ h).1 a) (.of_forall nh),
    trace_first]
  simp [first]

/-! ## Second stage -/

lemma nice_bend (h : Good p x) (a b c) :
    nice (fun y => bend y (p y) a b c) x :=
  let Y (a i j) : nice (fun y => ev (p y a) (r E y i) (r E y j)) x :=
    (nice_r E x i).dot ((h.1 a).mulVec (nice_r E x j))
  nice_div (((Y c a b).sub (Y a b c)).sub (Y b c a)) _

lemma bend_skew (h : Good p x) (a b c) : bend x (p x) a b c = - bend x (p x) b a c := by
  simp only [bend]
  rw [flip _ _ _ (h.2 c), flip _ _ _ (h.2 a), flip _ _ _ (h.2 b)]
  ring

lemma admissible_second : Admissible (F := F) (E := E) second := by
  intro p x h
  constructor
  · intro a
    constructor
    · intro b; unfold second
      exact nice_sumM fun j =>
        (nice_wedge (nice_n E x) (nice_e E x j)).smul (nice_bend h a b j)
    · intro b; simp [second, transpose_sum]
  · intro a b
    unfold second
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [bend_skew h a b, neg_smul]

lemma high_potential (p : V4 F → Current E) (a y) :
    High (fun y => second y (p y) a) y := by
  intro b j; simp [second]

lemma high_second (h : Good p x) (hi : High p x) : High (stage second p) x := by
  intro a i
  rw [stage, evM_add, hi a i, zero_add, nr_divergence ((admissible_second _ _ h).1 a)
    (.of_forall (high_potential p a))]
  have en (b) : ev η (e E x b) (n E x) = 0 := by rw [dot_comm, ne]
  simp [second, en]

lemma thin_second (h : Good p x) : Thin (stage second p) x := by
  intro a i j
  have th (y) : Thin (fun y => second y (p y) a) y := by
    intro _ _ _; simp [second]
  rw [stage, evM_add, rr_divergence ((admissible_second _ _ h).1 a)
    (high_potential p a x) (.of_forall th)]
  have e (i j) : ev (second x (p x) a i) (m E x) (r E x j) = bend x (p x) a i j := by
    simp [second]
  rw [e, e]
  simp only [bend]
  rw [flip _ _ _ (h.2 i), flip _ _ _ (h.2 j),
    flip _ (r E x j) _ (h.2 a)]
  ring

lemma recovery (np : ∀ a, niceM (fun y => p y a) x)
    (h : ∀ᶠ y in hood x, divergence p y = source y (v y)) :
    (recover p x).IsSymm ∧
      WAction.divB Collar.z g (recover p) x = Collar.z x • v x := by
  have h₀ : ∀ᶠ y in hood x, Carries v (sk ∘ p) y := by
    filter_upwards [eventually_all.mpr (fun a => (np a).eventually), h] using
      fun _ => carries_sk
  have h₁ := (hood_hood h₀).mono fun _ => carries_stage admissible_first
  exact normal_read ((hood_hood h₁).mono fun _ => carries_stage admissible_second)
    ((h₁.and h₀).mono fun _ a => high_second a.1.1 (high_first a.2.1))
    (h₁.mono fun _ a => thin_second a.1)

end Tractor

public theorem tractor_provider [Hyp.API] : TractorTheory where
  works := by
    intro F E _ _ _ _ _ _ _ _ _ _ _ _ _ _ v p x
    let := Algebra.charZero_of_charZero F E
    exact Tractor.recovery

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.tractor_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
