module

public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution.Energy
import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Trimming and cold tails

Trim to the delivery radius. Conversion costs from Bog estimates to
unit jets are allowed to depend on grade. The trim operator acts on
all fields, although we package its result as a packet only on
solenoidal fields.

Pursue a packet through the leg without trimming. Multiply its field by
a weight, exponential of a multiple of a spatial test function. We can
bound this product by the same method as in the unweighted case. This
implies exponentially small jet tails, and also tails for the velocity in
time. This is used in physical comparison: travel trajectories solving
a local equation after trimming, with exponentially cold outskirts
(not a decomposition of the final NS solution).
-/

open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ParabolicEvolution

open Set Metric Filter
open scoped Topology FastNormed FastVector FastSheet

namespace Trim

local notation "C" => Bog.totalCost

def factor (k : ℕ) := C ^ k * (k.factorial * (4 * C))

lemma factor_pos (k) : 0 < factor k := by
  have := Bog.totalCost_pos
  have := k.factorial_pos
  unfold factor
  positivity

variable {R : ℝ} (hr : 2 ≤ R)
include hr

lemma half : 0 < R / 2 ∧ R / 2 < R :=
  ⟨by linarith, by linarith⟩

abbrev On (R) (s t) :=
  Bog.On ℝ (trim (𝕜 := ℝ) 0 (R / 2) R) s t (Bog.trimCost C (R / 2) R) ((R - R / 2) / C)

lemma full : On R (closedBall 0 R) univ :=
  Bog.trim_full ℝ 0 (half hr).1 (half hr).2

/-- On the exterior of the half radius, use only exterior data. -/
lemma tail : On R (closedBall 0 R \ ball 0 (R / 2)) (ball 0 (R / 2))ᶜ :=
  Bog.trim_tail ℝ 0 (half hr).1 (half hr).2

lemma bound {s t} (h : On R s t) {f k A} (hf : JetBoundOn k 1 1 f s A) :
    JetBoundOn k 1 1 (trim (𝕜 := ℝ) 0 (R / 2) R f) t (factor k * A) := by
  have pos := Bog.totalCost_pos
  have one_le := Bog.one_le_totalCost
  have hw := inv_pos.mpr pos
  have hle : C⁻¹ ≤ (R - R / 2) / C := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left hw.le (by linarith)
  have j := h.jetOn le_rfl hw.le hle (hf.mono le_rfl (by norm_num) (inv_le_one_of_one_le₀ one_le))
  rw [Bog.trimCost_half C (by linarith)] at j
  simpa only [mul_inv_cancel₀ pos.ne', factor, mul_assoc] using j.one_of_two.scale one_le

lemma whole (k) (x : Sheet) :
    JetBoundOn k 1 1 (trim 0 (R / 2) R x) univ (factor k * mass k x) :=
  bound hr (full hr) ((mass_jet x k).subset (subset_univ _))

-- Lift generically and choose: avoid defeq through trim-tower constructions.
omit hr in
lemma lift {f : (R3 → R3) → R3 → R3} {s A w} (on : Bog.On ℝ f s univ A w)
    (bc : ∀ (x : Sheet) k, BoundedContDiff k (f x)) :
    ∃ L : Op, ∀ x, ⇑(L x) = f x :=
  ⟨{ toFun := fun x => Sm.mk _ (bc x)
     map_add' := fun x y => Sm.ext fun _ =>
       on.add x.continuous.continuousOn y.continuous.continuousOn trivial
     map_smul' := fun r x => Sm.ext fun _ => on.smul r x.continuous.continuousOn trivial },
    fun _ => rfl⟩

lemma lift_trim : ∃ L : Op, ∀ x, ⇑(L x) = trim 0 (R / 2) R x :=
  lift (full hr) fun x k => ⟨_, whole hr k x⟩

def op (hr : 2 ≤ R) : Op := (lift_trim hr).choose

lemma op_eq (x) : ⇑(op hr x) = trim 0 (R / 2) R x := (lift_trim hr).choose_spec x

lemma op_mass (k x) : mass k (op hr x) ≤ factor k * mass k x := by
  rw [mass_iff, op_eq]; exact whole hr k x

lemma bounded : BoundedOp (op hr) := fun k => ⟨_, _, op_mass hr k⟩

lemma sol {x} (hx : Sol x) : Sol (op hr x) := by
  unfold Sol
  rw [op_eq]
  exact Bog.trim_solution (half hr).1 (half hr).2
    (fun _ _ => (x.contDiff.of_le (by decide)).contDiffAt) (fun _ _ => congrFun hx _)

lemma support (x) : Function.support (op hr x) ⊆ closedBall 0 R := by
  rw [op_eq]
  exact Bog.trim_support (half hr).1 (half hr).2

lemma core (x) : EqOn (op hr x) x (closedBall 0 (R / 2)) := by
  rw [op_eq]
  exact Bog.trim_inside (half hr).1 (half hr).2

lemma exterior {x : Sheet} {k A}
    (hx : ∀ p, R / 2 ≤ ‖p‖ → ‖p‖ ≤ R → JetBoundAt k 1 1 x p A) {p} (hp : R / 2 ≤ ‖p‖) :
    JetBoundAt k 1 1 (op hr x) p (factor k * A) := by
  rw [op_eq]
  exact bound hr (tail hr) (fun q hq => hx q (by simpa using hq.2)
    (by simpa using hq.1)) p (by simpa)

lemma exterior_norm {x : Sheet} {A}
    (hx : ∀ p, R / 2 ≤ ‖p‖ → ‖p‖ ≤ R → ‖x p‖ ≤ A) {p} (hp : R / 2 ≤ ‖p‖) :
    ‖op hr x p‖ ≤ factor 0 * A :=
  (exterior (k := 0) hr (fun q lo hi => ⟨(mass_jet x 0 q trivial).smooth,
    jetNorm_zero_order.trans_le (hx q lo hi)⟩) hp).norm_le

lemma identity {x : Sheet} (hx : ∀ p, R / 2 ≤ ‖p‖ → x p = 0) : op hr x = x := by
  refine Sm.ext fun p => ?_
  rcases le_total ‖p‖ (R / 2) with h | h
  · exact core hr x (by simpa)
  rw [hx p h]
  simpa using exterior_norm hr (fun q hq _ => norm_le_zero_iff.mpr (hx q hq)) h

/-- A linear map on Breeze including non-solenoidal inputs. -/
def breeze (hr : 2 ≤ R) : Lane →ₗ[ℝ] Lane where
  toFun x := Breeze.mk (fun t => op hr (x t)) (fun k =>
    let ⟨l, c⟩ := (bounded hr).find k
    (x.isCad_all l).map c)
  map_add' x y := Breeze.ext fun t => map_add (op hr) (x t) (y t)
  map_smul' r x := Breeze.ext fun t => map_smul (op hr) r (x t)

lemma price (k) (x : Lane) :
    weight k (breeze hr x) ≤ factor k * weight k x :=
  (Breeze.norm_le_iff _).mpr fun t =>
    (op_mass hr k (x t)).trans (mul_le_mul_of_nonneg_left (weight_at k x t) (factor_pos _).le)

lemma cut_eq {x : Lane} (hx : ∀ t, Sol (x t)) (t) :
    ⇑(cut R x t) = trim 0 (R / 2) R (x t) :=
  Classical.epsilon_spec (p := fun y : PktStream grade R =>
    ∀ s, ⇑(y s) = trim 0 (R / 2) R (x s))
    ⟨.mk (breeze hr x) (fun s => sol hr (hx s))
      (fun s => support hr (x s)), fun s => op_eq hr (x s)⟩ t

lemma cut_at {x : Lane} (hx : ∀ t, Sol (x t)) (t) :
    cut R x t = op hr (x t) :=
  DFunLike.coe_injective ((cut_eq hr hx t).trans (op_eq ..).symm)

lemma output {x : Lane} (hx : ∀ t, Sol (x t)) :
    Breeze.incl (cut R x) = breeze hr x :=
  Breeze.ext (cut_at hr hx)

lemma cut_bound (k) {x : Lane} (hx : ∀ t, Sol (x t)) :
    ‖(cut R x).atOrder k‖ ≤ factor k * weight k x := by
  change weight k (Breeze.incl (cut R x)) ≤ _
  rw [output hr hx]
  exact price ..

end Trim

/-! ## Cold tails -/

namespace Decay

open scoped Real

/-- Scalar multiplier. -/
structure Mask where
  f : R3 → ℝ
  bc (k) : BoundedContDiff k f

namespace Mask

variable (m : Mask) (i : Fin 3) (x y : Sheet)

def pd (m : Mask) (i : Fin 3) : Mask := ⟨_, fun _ => (m.bc _).partialDeriv i⟩
def exp (m : Mask) : Mask := ⟨_, fun _ => (m.bc _).exp⟩

def op (m : Mask) : Op where
  toFun x := Sm.mk _ fun k => (m.bc k).smul (x.bc k)
  map_add' x y := Sm.ext fun p => smul_add (m.f p) (x p) (y p)
  map_smul' r x := Sm.ext fun p => smul_comm (m.f p) r (x p)

lemma op_apply (p) : m.op x p = m.f p • x p := rfl

lemma diff : Differentiable ℝ m.f := (m.bc 1).contDiff.differentiable (by decide)

lemma product : D i (m.op x) = (m.pd i).op x + m.op (D i x) :=
  Sm.ext fun p => partialDeriv_smul i (m.diff p) (x.differentiable p)

lemma mass_le {k A X} (h : JetBoundOn k 1 1 m.f univ A) (hx : mass k x ≤ X) :
    mass k (m.op x) ≤ A * X :=
  (mass_iff ..).mpr (h.smul ((mass_iff ..).mp hx))

lemma bounded : BoundedOp m.op :=
  fun k => ⟨k, _, fun x => m.mass_le x (m.bc k).bound le_rfl⟩

/-- Through the exponential weight a derivative picks up
a multiplier, minus the derivative of the mask. -/
lemma through :
    m.exp.op (D i x) = D i (m.exp.op x) - (m.pd i).op (m.exp.op x) := by
  rw [product]
  have e : (m.exp.pd i).op x = (m.pd i).op (m.exp.op x) := by
    refine Sm.ext fun p => ?_
    rw [op_apply, op_apply, op_apply, smul_smul]
    congr 1
    exact (partialDeriv_comp i (Real.hasDerivAt_exp _).differentiableAt (m.diff p)).trans
      (by rw [(Real.hasDerivAt_exp _).hasFDerivAt.fderiv]; rfl)
  rw [e, add_sub_cancel_left]

lemma twist_eq : m.op (twist x y) = twist x (m.op y) :=
  Sm.ext fun p => (cross_smul_right (m.f p) (x p) (y p)).symm

/-- Commutator written so derivatives can cost in the propagator. -/
def pairError (m : Mask) (i j : Fin 3) (y : Sheet) : Sheet :=
  (((m.pd i).pd j).op y + (m.pd i).op ((m.pd j).op y)) -
    (D i ((m.pd j).op y) + D j ((m.pd i).op y))

lemma through_two (j : Fin 3) :
    m.exp.op (D i (D j x)) =
      D i (D j (m.exp.op x)) + m.pairError i j (m.exp.op x) := by
  rw [through, through, map_sub, map_sub, pairError, (m.pd i).product j]
  abel

/-- Full residual relative to recentred propagation. -/
def remainder (m : Mask) (A : Mat3) (p : R3) (d y : Sheet) : Sheet :=
  (∑ i, ∑ j, mentry A i j • m.pairError i j y) +
    (∑ i, p i • (m.pd i).op y) +
    ∑ i, (D i (flux i d y) - (m.pd i).op (flux i d y))

lemma conjugate {x} (hx : Sol x) (w t) (c : Cad R3) :
    m.exp.op (gen t w x) - coreGen c w t (m.exp.op x) =
      m.remainder (G w t) (c t) (drift c w t) (m.exp.op x) := by
  rw [hx.recenter w t (c t), coreGen, LinearMap.sub_apply, remainder, drift]
  generalize w.1 t - Sm.const (c t) = d
  simp only [K_eq, T_eq, eddy_eq, map_add, map_sub, map_sum, map_smul]
  simp only [through_two]
  simp only [through, flux, twist_eq, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

structure Controlled (m : Mask) (k : ℕ) (L : ℝ) : Prop where
  one (i : Fin 3) : JetBoundOn k 1 1 (m.pd i).f univ L
  two (i j : Fin 3) : JetBoundOn k 1 1 ((m.pd i).pd j).f univ L

end Mask

variable {k : ℕ}

/-- After Q, a derivative costs d at this grade. -/
structure Lens (k : ℕ) (d : ℝ) (Q : Op) : Prop where
  bare {x X} : mass k x ≤ X → mass k (Q x) ≤ X
  slope {x X} : mass k x ≤ X → ∀ i, mass k (Q (D i x)) ≤ d * X

variable {d L X : ℝ} {Q : Op} {x y : Sheet}

/-- Cost of the remainder if: a derivative costs d; the mask
is controlled by L; matrix, centre and nonconstant drift
cost g, c and v. -/
def charge (d L g c v : ℝ) :=
  9 * g * (2 * d * L + L + L ^ 2) + 3 * c * L + 3 * (d + L) * v

namespace Lens
variable (h : Lens k d Q)
include h

variable {m : Mask} (hm : m.Controlled k L)
include hm

lemma pair (hx : mass k x ≤ X) (i j) :
    mass k (Q (m.pairError i j x)) ≤ (2 * d * L + L + L ^ 2) * X := by
  have a t := Mask.mass_le _ _ (hm.one t) hx
  have b := Mask.mass_le _ _ (hm.two i j) hx
  have c := Mask.mass_le _ _ (hm.one i) (a j)
  simp only [Mask.pairError, map_sub, map_add]
  exact (mass_sub (mass_add (h.bare b) (h.bare c))
    (mass_add (h.slope (a j) i) (h.slope (a i) j))).trans_eq (by ring)

lemma remainder (hx : mass k x ≤ X) {A : Mat3} {p : R3} {g c v}
    (hg : ‖A‖ ≤ g) (hc : ‖p‖ ≤ c) (hv : mass k y ≤ v) :
    mass k (Q (m.remainder A p y x)) ≤ charge d L g c v * X := by
  have a := mass_triple k fun i => mass_triple k fun j =>
    mass_factor _ k ((norm_mentry_le A i j).trans hg) (h.pair hm hx i j)
  have b := mass_triple k fun i => mass_factor _ k ((PiLp.norm_apply_le p i).trans hc)
    (h.bare (Mask.mass_le _ _ (hm.one i) hx))
  have f i : mass k (flux i y x) ≤ v * X :=
    (mass_flux ..).trans (mul_le_mul hv hx (mass_nonneg ..) ((mass_nonneg ..).trans hv))
  have u := mass_triple k fun i =>
    mass_sub (h.slope (f i) i) (h.bare (Mask.mass_le _ _ (hm.one i) (f i)))
  simp only [Mask.remainder, map_add, map_sum, map_smul, map_sub]
  exact (mass_add (mass_add a b) u).trans_eq (by unfold charge; ring)

end Lens

section

variable {a b σ : ℝ} {w : Wire}

lemma lens (h : Elliptic a b w σ) (lt : a < b) (p) :
    Lens k (relief k / σ) (√(b - a) • sweep p w a b) := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr lt)
  have c x := h.sweep_bound k p x
  refine ⟨fun {x _} hx => ?_, fun {x _} hx i => ?_⟩
  · rw [LinearMap.smul_apply, mass_smul, abs_of_pos hs]
    exact (mul_le_of_le_one_left (mass_nonneg ..) (Real.sqrt_le_one.mpr h.span.length)).trans
      ((c x).trans ((blur_le ..).trans hx))
  · rw [LinearMap.smul_apply, mass_smul, abs_of_pos hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (div_nonneg (relief_pos _).le h.pos.le))
    refine (mul_le_mul_of_nonneg_left ((c _).trans (blur_D _ _ (mul_pos h.pos hs) i))
      hs.le).trans_eq ?_
    rw [← div_div, ← mul_assoc, mul_div_cancel₀ _ hs.ne']

/-- Smallness condition for masks controlled by L.
The smoothing allows us a derivative price, provided we
also pay an inverse root on the whole remainder. -/
def Safe (k : ℕ) (L a b σ : ℝ) (w : Wire) : Prop :=
  ∃ g c v, charge (relief k / σ) L g c v ≤ 1 / 4 ∧
    ∀ t ∈ Ico a b, ‖G w t‖ ≤ g ∧ ‖center w t‖ ≤ c ∧ mass k (drift (center w) w t) ≤ v

/-- The solution estimate through the mask weight. -/
lemma weighted (h : Elliptic a b w σ) (hx : Sol x) (hs : Safe k L a b σ w)
    {m : Mask} (hm : m.Controlled k L) {t} (ht : t ∈ Icc a b) :
    mass k (m.exp.op (flow a b w x t)) ≤ 2 * mass k (m.exp.op x) := by
  obtain ⟨g, c, v, fee, r⟩ := hs
  have f := h.solve hx
  have z := f.motion.map m.exp.bounded
  obtain ⟨u, hu, max⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ (z.steady k).norm
  refine (max ht).trans ?_
  let M := mass k (m.exp.op (flow a b w x u))
  have nn : 0 ≤ M := mass_nonneg ..
  have zu := (z.mono (Icc_subset_Icc_right hu.2)).swept (center w) (h.first hu)
  have l := zu.quick (k := k) (C := (1 / 4) * M) (h.first hu).span (by positivity) (fun s hs => by
    rw [m.conjugate (f.closed s)]
    obtain ⟨g', c', v'⟩ := r s ⟨hs.1, hs.2.trans_le hu.2⟩
    have y := (lens (h.shorter hs.1 hs.2.le hu.2) hs.2 (center w)).remainder hm
      (max ⟨hs.1, hs.2.le.trans hu.2⟩) g' c' v'
    have p := Real.sqrt_pos.mpr (sub_pos.mpr hs.2)
    rw [LinearMap.smul_apply, mass_smul, abs_of_pos p] at y
    rw [le_div_iff₀ p, mul_comm]
    exact y.trans (mul_le_mul_of_nonneg_right fee nn))
  rw [sweep_self, f.start] at l
  change M ≤ _ at l ⊢
  linarith only [l, ((h.first hu).sweep_bound k (center w) (m.exp.op x)).trans (blur_le ..)]

end

/-! ### Target a point outside the payload -/

def bump : Mask := ⟨cutBall 0 1 2, fun _ =>
  (jetOn_cutBall zero_le_one (by norm_num : (1 : ℝ) < 2)).bcOn (by norm_num)⟩

def fogCost := 12 * bcNorm 4 bump.f

def fog (u : ℝ) (p : R3) : Mask :=
  ⟨_, fun _ => ((bump.bc _).shift (-p)).const_smul u⟩

variable {u : ℝ}

lemma fog_controlled (hu : 0 ≤ u) (p) : (fog u p).Controlled 2 (fogCost * u) := by
  have e := ((bump.bc 4).bound.shift (-p)).const_smul u
  rw [Real.norm_of_nonneg hu] at e
  have h i : JetBoundOn 3 1 1 ((fog u p).pd i).f univ (pdCost 3 1 1 * (u * bcNorm 4 bump.f)) :=
    e.partialDeriv i zero_lt_one
  refine ⟨fun i => ((h i).order (by decide)).weaken ?_,
    fun i j => ((h i).partialDeriv j zero_lt_one).weaken ?_⟩
  · rw [pdCost_unit, fogCost]
    norm_num
    linarith only [e.nonneg univ_nonempty]
  · rw [pdCost_unit, pdCost_unit, fogCost]
    exact le_of_eq (by norm_num; ring)

lemma fog_clear {p : R3} {r} (hx : ∀ y, r < ‖y‖ → x y = 0) (hp : r + 2 ≤ ‖p‖) :
    (fog u p).exp.op x = x := by
  refine Sm.ext fun y => ?_
  change Real.exp (u * cutBall 0 1 2 (-p + y)) • x y = x y
  rcases lt_or_ge r ‖y‖ with h | h
  · rw [hx y h, smul_zero]
  have d : 2 ≤ dist (-p + y) 0 := by
    rw [dist_zero_right, neg_add_eq_sub, norm_sub_rev]
    linarith only [h, hp, norm_sub_norm_le p y]
  rw [cutBall_zero zero_le_one (by norm_num) d, mul_zero, Real.exp_zero, one_smul]

lemma fog_dense (p : R3) (x : Sheet) :
    ⇑x =ᶠ[𝓝 p] ⇑(Real.exp (-u) • (fog u p).exp.op x) := by
  filter_upwards [Metric.closedBall_mem_nhds p zero_lt_one] with y hy
  have d : dist (-p + y) 0 ≤ 1 := by
    rwa [dist_zero_right, neg_add_eq_sub, ← dist_eq_norm]
  change x y = Real.exp (-u) • Real.exp (u * cutBall 0 1 2 (-p + y)) • x y
  rw [cutBall_one (by norm_num) d, mul_one, smul_smul, ← Real.exp_add]
  simp

/-- At distance two we have the germ of a cheap field:
use weight high on the target region, neutral on the initial support. -/
lemma tail {a b σ r A} {w : Wire}
    (h : Elliptic a b w σ) (hx : Sol x) (hr : ∀ y, r < ‖y‖ → x y = 0)
    (ha : mass 2 x ≤ A) (hu : 0 ≤ u) (hs : Safe 2 (fogCost * u) a b σ w)
    {t} (ht : t ∈ Icc a b) {p : R3} (hp : r + 2 ≤ ‖p‖) :
    ∃ y : Sheet, ⇑(flow a b w x t) =ᶠ[𝓝 p] ⇑y ∧ mass 2 y ≤ Real.exp (-u) * (2 * A) := by
  refine ⟨_, fog_dense p _ (u := u), ?_⟩
  have e := weighted h hx hs (fog_controlled hu p) ht
  rw [fog_clear hr hp] at e
  rw [mass_smul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left ha zero_le_two))
    (Real.exp_pos _).le

end Decay

/-! ### Locality of velocity -/

variable {x y : Sheet} {p : R3}

lemma same_D (e : ⇑x =ᶠ[𝓝 p] ⇑y) (i) : ⇑(D i x) =ᶠ[𝓝 p] ⇑(D i y) :=
  eventuallyEq_partialDeriv e i

lemma same_gen (e : ⇑x =ᶠ[𝓝 p] ⇑y) (w t) :
    gen t w x p = gen t w y p := by
  simp only [gen_eq, K_eq, eddy_eq, Sm.add_apply, sum_apply, Sm.smul_apply]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg _ (same_D (same_D e j) i).eq_of_nhds)
    (Finset.sum_congr rfl fun i _ => (same_D ?_ i).eq_of_nhds)
  filter_upwards [e] with q h
  exact congrArg (fun a => cross (unitVec i) (cross (w.1 t q) a)) h

variable {a b σ R : ℝ} {w : Wire}

/-- Outside: exponential decay after trimming, including velocity. -/
lemma cold (hr : 2 ≤ R)
    (h : Elliptic a b w σ) (hw : ‖w‖ ≤ 1) (hx : Sol x)
    (hz : ∀ y, R / 2 - 2 < ‖y‖ → x y = 0)
    {u} (hu : 0 ≤ u) (hs : Decay.Safe 2 (Decay.fogCost * u) a b σ w)
    {A C : ℝ} (ha : mass 2 x ≤ A)
    (hv : Trim.factor 2 * (Real.exp (-u) * (2 * A)) ≤ C)
    (hd : Trim.factor 0 * (200 * (Real.exp (-u) * (2 * A))) ≤ C)
    {t} (ht : t ∈ Icc a b) (hp : R / 2 ≤ ‖p‖) :
    JetBoundAt 2 1 1 (Trim.op hr (flow a b w x t)) p C ∧
    ‖Trim.op hr (gen t w (flow a b w x t)) p‖ ≤ C := by
  have small q (hq : R / 2 ≤ ‖q‖) := Decay.tail h hx hz ha hu hs ht (p := q) (by simpa)
  constructor
  · refine (Trim.exterior hr (fun q hq _ => ?_) hp).weaken hv
    obtain ⟨y, e, d⟩ := small q hq
    exact ((mass_jet y 2 q trivial).weaken d).congr e
  · refine (Trim.exterior_norm hr (fun q hq _ => ?_) hp).trans hd
    obtain ⟨y, e, d⟩ := small q hq
    rw [same_gen e]
    refine (mass_jet _ 0 q trivial).norm_le.trans
      ((mass_gen (by decide) y hw t).trans ?_)
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left d (by norm_num)

lemma warm (hr : 2 ≤ R) (hp : ‖p‖ < R / 2) (x : Sheet) (w t) :
    Trim.op hr (gen t w x) p = rhs w t (Trim.op hr x) p := by
  have h : ⇑(Trim.op hr x) =ᶠ[𝓝 p] ⇑x := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact Trim.core hr x (by simpa using (show ‖q‖ < R / 2 from hq).le)
  rw [← coe_gen, same_gen h]
  exact Trim.core hr _ (by simpa using hp.le)

end StableCascade.ParabolicEvolution

end

end OAI.MathematicalPhysics.NavierStokes
