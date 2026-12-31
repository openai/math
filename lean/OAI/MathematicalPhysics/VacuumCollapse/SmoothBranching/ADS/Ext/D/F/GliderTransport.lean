module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Transport of glider modes

The station metric, Penrose and pocket charts, linearized Einstein
density and character spaces.

* We prepare the unscaled field for mode analysis, using an extension
  (smooth saturation in the normal direction) unmodified anywhere near
  the glider. Here we can use exactly a plane jet, not just an approximation.
* Tensor transformations for this setup. Density convention uses the
  absolute Jacobian. Covariance includes the constant rescaling of lengths.
* We give estimates for how to cross between these charts on short arcs.
* Transport the two spectral windows. We work with source transportation
  from pocket envelopes (`Draped`) to Penrose profiles, and both kinds of
  responses backwards. Symmetries, prices, lift, also key-stripped arc
  response. We use clipping to define these maps economically: as soon as
  we know nonvanishing at the evaluation point we can show the clip was
  inactive on the entire slab.
* Thus transport of the station equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay ZoomCalc.ZMove
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J

namespace Kiosk
variable (k : Kiosk) (i : k.Stop) (Λ : K)

/-- Here Λ is in pocket units. -/
def studio : Rest := ⟨Λ, k.c.b.gPocket⟩

/-- Smooth radial saturation. -/
def damp (x : K) :=
  let r := x * mon (-k.c.dfee)
  x * K.smoothTransition (1 - r) * K.smoothTransition (1 + r)

def guard (v : K4) : K4 := ![v 0, v 1, k.damp (v 2), v 3]

def field : Rest := ⟨k.c.b.a ^ 2 * Λ, k.c.b.gMoving (k.locus i) ∘ k.guard⟩

def pen := (k.field i Λ).pen k.c.penScale

def Paid : Prop := Price 0 (k.c.b.a ^ 2 * Λ)

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

lemma damp_price (x : K) : Price γ (k.damp x) := by
  by_cases p : Price γ x
  · unfold damp
    simpa only [add_zero] using
      ((p.mul (Price.smoothTransition _)).mul (Price.smoothTransition _))
  · have : ¬ |x * mon (-γ)| ≤ 1 := fun hp =>
      p (by
        simpa using (Planted.scale_iff (.mon (-γ)) 0 x).mp
          (by rw [mul_comm]; exact Price.one.of_abs_le (by rw [abs_one]; exact hp)))
    unfold damp; dsimp only
    rcases lt_abs.mp (lt_of_not_ge this) with a|a
    · rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr a.le), mul_zero, zero_mul]; exact .zero
    rw [K.smoothTransition.zero_of_nonpos (show 1 + _ ≤ 0 by linarith only [a]), mul_zero]
    exact .zero

lemma guard_mem (v) : k.guard v ∈ k.tube := by
  exact (damp_price (v 2)).mono (by xpay budget [])

lemma guard_eq {v : K4} (g : High γ (v 2)) : k.guard v = v := by
  have p : High 0 (v 2 * mon (-γ)) := by simpa using g.mul_price (.mon (-γ))
  have s (x) (a : High 0 x) : K.smoothTransition (1-x) = 1 :=
    K.smoothTransition.one_of_small (by simpa)
  ext j
  fin_cases j <;> try rfl
  change k.damp (v 2) = _
  unfold damp; dsimp only
  rw [s _ p, ← sub_neg_eq_add, s _ p.neg, mul_one, mul_one]
  rfl

lemma guard_reg [ElemTheory] [ArcTheory] : ShiftRate γ Set.univ k.guard := by
  have n : 0 ≤ γ := by xpay budget []
  refine .pi fun j => ?_
  fin_cases j
  · exact pick n 0
  · exact pick n 1
  · show ShiftRate γ _ (fun v : K4 => k.damp (v 2))
    have s : Adapted 0 Set.univ K.smoothTransition :=
      ⟨by zmove, fun x _ => hol_smoothTransition x⟩
    have v : ShiftRate γ Set.univ (fun v : K4 => v 2 * mon (-γ)) :=
      right n (.mon _) (pick (by simp) 2)
    refine ⟨?_, fun x _ y _ => ((damp_price _).sub (damp_price _)).high (by xpay budget [])⟩
    refine ((pick n 2).toAdapted.mul ?_).mul ?_

    · simpa using s.comp_shift ((ShiftRate.const 1).sub v) (fun _ _ => trivial) le_rfl
    · simpa using s.comp_shift ((ShiftRate.const 1).add v) (fun _ _ => trivial) le_rfl
  · exact pick n 3

variable (Λ : K)
include h

lemma lift_field [ElemTheory] [ArcTheory] :
    Lifts fun z : k.Stop × K4 => (k.field z.1 Λ).g z.2 := by
  have l : Lifts k.guard := guard_reg.lifts
  have m : Lifts fun z : k.Stop × K4 => (k.locus z.1, k.guard z.2) :=
    (LiftsOn.id.fst.post h.lift_locus).pair (LiftsOn.id.snd.post l)
  have v := h.fly.metric.lifts.comp m (fun z _ => h.tube_gdom z.1 (guard_mem z.2))
  simp only [Function.uncurry_apply_pair] at v
  simp only [field, Function.comp_apply]
  exact v

lemma field_still : Still (k.field i Λ).g := by
  intro X y u d g
  unfold field; dsimp only [Function.comp_apply]
  have m := guard_mem (k := k) X
  have t := h.tube_gdom i m

  have e : k.guard (X + shift4 y u d) = slide y u (k.guard X) +
      Pi.single 3 (2 * K.pi * d) := by
    ext j
    fin_cases j <;> simp [Kiosk.guard, slide, shift4]
  have m' : slide y u (k.guard X) ∈ k.tube := by
    simpa only [tube, Set.mem_ofPred_eq, slide, Pi.add_apply, getFour, add_zero] using m
  rw [e, h.fly.periodic (h.tube_gdom i m'), h.fly.toric t]
  rw [Turn, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]
  exact g

open Filter

lemma field_jet (a : ℝ) : PlaneJet (k.base i) a (k.field i Λ).g := by
  let f := k.c.b.gMoving (k.locus i)
  have axis (s) := h.fly.axis (h.near i) (show section4 0 s 2 = 0 from rfl)
  have eq (s) : (k.field i Λ).g =ᶠ[nhdsZ (section4 0 s)] f := by
    filter_upwards [eventually_high_nhdsZ γ] with x g
    have p := g.apply 2
    rw [Pi.sub_apply, show section4 0 s 2 = 0 from rfl, sub_zero] at p
    simp only [field, Function.comp_apply, guard_eq p, f]
  have dm {x} (e : (k.field i Λ).g =ᶠ[nhdsZ x] f) (j m) :
      EE.Spot.dm (k.field i Λ).g x 2 j m =
        difZ (fun y => f y j m) x (Pi.single 2 1) :=
    difZ_congr (f := fun y => (k.field i Λ).g y j m)
      (e.mono fun y p => congrArg (fun M => M j m) p) _
  subst f
  constructor <;> intro s
  · rw [eq_of_eventuallyEq_nhdsZ (eq s), (axis s).yy,
      show k.c.b.A (k.locus i) (section4 0 s 3) = (k.base i).A s from rfl, sub_self]
    exact .zero
  · rw [eq_of_eventuallyEq_nhdsZ (eq s), (axis s).us, sub_self]
    exact .zero
  · rw [eq_of_eventuallyEq_nhdsZ (eq s), (axis s).ys]
    exact .zero
  · rw [dm (eq s), (axis s).dn_ys,
      show k.c.b.B (k.locus i) (section4 0 s 3) = (k.base i).B s from rfl, sub_self]
    exact .zero
  · rw [eq_of_eventuallyEq_nhdsZ (eq s), (axis s).ss]
    exact .zero
  · rw [dm (eq s), (axis s).dn_ss]
    exact .zero
  · have e := difZ_congr ((eventually_eventually_nhdsZ (eq s)).mono fun x ex => dm ex 3 3)
      (Pi.single 2 1)
    rw [(axis s).d2_ss] at e
    rw [show EE.Spot.ddm (k.field i Λ).g (section4 0 s) 2 2 3 3 = 2 * (k.base i).C s from e,
      sub_self]
    exact .zero

section
variable [ElemTheory] [ArcTheory]

lemma pilot (paid : k.Paid Λ) :
    Pilot (k.base i) (Emission.geometry ω) (0.5 * ω) (k.field i Λ) := by
  have g : 0 ≤ γ := by xpay budget []
  have a : Rate (Emission.geometry ω) Set.univ (k.field i Λ).g := by
    simp only [field]
    exact ((h.metric_reg i).comp_shift guard_reg (fun v _ => guard_mem v) g g).mono
      (by xpay budget [])
  have b : UniformZ _ _ := ⟨a.lifts, fun x => a.hol x trivial⟩
  have d (v) := h.tube_gdom i (guard_mem v)
  have m (v) := h.fly.mild (d v)
  have p (v) : Price 0 ((k.field i Λ).g v) :=
    fun x y => ((m v).two x y).val.price
  have n (v) : ((k.field i Λ).g v).det < 0 := (m v).det
  refine ⟨⟨⟨_, b⟩, h.field_still i Λ, fun x => h.fly.symm (d x), n, ?_⟩,
    ?_, b, p, paid, h.field_jet i Λ _⟩
  · intro v
    have q : Price 0 ((k.field i Λ).g v)⁻¹ :=
      fun x y => ((m v).inverse x y).price
    refine ⟨by simpa only [mul_zero] using (p v).detZ, ?_⟩
    have r := q.detZ
    rw [mul_zero, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at r
    intro lo
    have z := lo.mul_price r
    rw [mul_inv_cancel₀ (n v).ne, zero_add] at z
    exact ExactPrice.one.low z
  · intro x j
    have e := congrFun (h.fly.row (d x)) j
    simpa only [Pi.single_apply, field, Function.comp_apply] using e

lemma mode [ModeTheory] (paid : k.Paid Λ) :
    Emission.Laws ω (k.base i) (k.pen i Λ) :=
  ModeTheory.emission (by xpay budget [])
    ((h.fly.mono (by xpay budget [])).planes (h.quiet i)) (h.pilot i Λ paid)
    (by rw [mul_comm]; exact ExactPrice.mon _)

end

section
variable [ElemTheory] [ArcTheory] {Λ : K}

lemma pen_valid [ProfileTheory] (paid : k.Paid Λ) :
    (k.pen i Λ).Valid :=
  (h.pilot i Λ paid).valid.field.pen (mon_pos _).ne'

lemma lift_pen (l : K) : Lifts fun z : k.Stop × K4 => (k.pen z.1 l).g z.2 := by
  have x : Lifts (fun z : k.Stop × K4 => (k.field z.1 l).g (dil α z.2)) :=
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.post (lift_dil α))).post (h.lift_field l)
  simp only [pen, Rest.pen, dilate]
  zmove [x]

end

end Glider.Planted

namespace Glider

/-! ### Tensor transformations -/

omit [Request] [Design] [Forecast]

abbrev Mat := KMat 4 4

def castM : Mat →+* KM := (algebraMap K KC).mapMatrix

lemma castM_val (J) (i j) : castM J i j = (J i j : KC) := rfl

lemma castM_tr (J) : castM Jᵀ = (castM J)ᵀ := rfl

lemma castM_smul (s : K) (J : Mat) :
    castM (s • J) = (s : KC) • castM J := by
  ext i j : 1
  simp [castM_val]

def push (s : K) (J : Mat) : KM →ₗ[KC] KM where
  toFun f := (s : KC) • (castM J * f * (castM J)ᵀ)
  map_add' := by intros; rw [mul_add, add_mul, smul_add]
  map_smul' := by intros; rw [mul_smul_comm, smul_mul_assoc, smul_comm]; rfl

section
variable {s t : K} {J A : Mat} {f : KM}

lemma push_def (s J f) : push s J f = (s : KC) • (castM J * f * (castM J)ᵀ) := rfl

lemma push_comp : push s J (push t A f) = push (s*t) (J*A) f := by
  simp only [push_def, mul_smul_comm, smul_mul_assoc, smul_smul,
    map_mul, KC.ofK_mul, Matrix.transpose_mul, mul_assoc]

lemma push_id : push 1 1 f = f := by simp [push_def]

lemma push_symm (s J) (e : f.IsSymm) : (push s J f).IsSymm := by
  rw [push_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, e.eq, mul_assoc]

lemma castM_star (J) : star (castM J) = (castM J)ᵀ := by
  ext i j : 1
  simp [castM_val, Matrix.star_apply]

lemma push_star : push s J (star f) = star (push s J f) := by
  rw [push_def, push_def, star_smul, star_mul, star_mul, castM_star, ← castM_tr, castM_star,
    castM_tr, Matrix.transpose_transpose, mul_assoc]
  simp

lemma price_castM {p} (g : Price p J) : Price p (castM J) := fun i j => (g i j).ofK

lemma price_push {p q r} (h : Price p s) (g : Price q J) (u : Price r f) :
    Price (p + (q + r + q)) (push s J f) :=
  h.ofK.smul (((price_castM g).matMul u).matMul (price_castM g).transposeZ)

end

lemma arc_castM {J : K → Mat} (g : Arc J) : Arc (fun t => castM (J t)) :=
  fun i j => (g i j).ofK

lemma arc_push {s : K → K} {J : K → Mat} {f : K → KM}
    (h : Arc s) (g : Arc J) (u : Arc f) :
    Arc (fun t => push (s t) (J t) (f t)) :=
  by
    simp only [push_def]
    zmove [h, arc_castM g, u]

lemma lift_castM : Lifts (castM : Mat → KM) := by
  change Lifts (fun J : Mat => Matrix.of fun i j => (J i j : KC))
  zmove

lemma lift_push {U V : Type} [Reps U V] {D} {s : U → K} {J : U → Mat} {f : U → KM}
    (h : LiftsOn s D) (g : LiftsOn J D) (u : LiftsOn f D) :
    LiftsOn (fun t => push (s t) (J t) (f t)) D :=
  by
    simp only [push_def]
    zmove [h, g.post lift_castM, u]

/-! The factor `s` converts squared lengths. -/
section
variable [Cal.ZoomTheory]

open Filter EE.Spot
local notation "Jac" => T.Glide.jac

lemma lin_congr {g f g' f' : MF} {u} (Λ : KC) (μ : K4 → KC)
    (a : Cal.niceM g u) (b : Cal.niceM f u)
    (p : g =ᶠ[nhdsZ u] g') (q : f =ᶠ[nhdsZ u] f') :
    linDensity Λ μ g f u = linDensity Λ μ g' f' u := by
  unfold linDensity
  rw [eq_of_eventuallyEq_nhdsZ p, eq_of_eventuallyEq_nhdsZ q,
    dm_congr a p, dm_congr b q, ddm_congr a p, ddm_congr b q]

lemma vol_pull {s : K} {G H : Metric} {u v} {J : Mat}
    (e : G u = s • (Jᵀ * H v * J)) :
    vol G u = s ^ 2 * (|J.det| * vol H v) := by
  unfold vol
  apply (sq_eq_sq₀ (Cal.rt_nonneg _) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (abs_nonneg _) (Cal.rt_nonneg _)))).mp
  rw [Cal.rt_sq, mul_pow, mul_pow, Cal.rt_sq, e, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ s ^ 4 from by positivity)]
  ring
omit [Cal.ZoomTheory] in
lemma cast_pull (j : K4 → K4) (s : K) (f : MF) (x) :
    (s : KC) • EE.Spot.pull j f x = push s (Jac j x)ᵀ (f (j x)) := by
  rw [push_def, castM_tr, Matrix.transpose_transpose]
  rfl

lemma covariance [EE.Theory] {G H : Rest} {F f : MF} {j : K4 → K4} {u S} {s : K}
    (chart : IsChartAt j u)
    (left : S * Jac j u = 1)
    (non : s ≠ 0)
    (lam : G.lam = s⁻¹ * H.lam)
    (metric : G.g =ᶠ[nhdsZ u] fun x => s • ((Jac j x)ᵀ * H.g (j x) * Jac j x))
    (variation : F =ᶠ[nhdsZ u] fun x => push s (Jac j x)ᵀ (f (j x)))
    (ok : IsMetricAt H.gc (j u))
    (symm : IsSymmAt f (j u)) :
    G.L F u = push |(Jac j u).det| S (H.L f (j u)) := by
  let m (_ : K4) := (|(Jac j u).det| : K) * H.mu (j u)
  have vol : G.mu u = (s : KC)^2 * m u := by
    unfold Rest.mu m
    rw [vol_pull (eq_of_eventuallyEq_nhdsZ metric)]
    simp only [KC.ofK_mul, KC.ofK_pow]; rfl
  have a := nice_pull chart.nice ok.nice
  have b := nice_pull chart.nice symm.nice
  have p : (fun x => (s : KC) • EE.Spot.pull j H.gc x) =ᶠ[nhdsZ u] G.gc := by
    filter_upwards [metric] with x e

    rw [cast_pull, push_def, castM_tr, Matrix.transpose_transpose]
    change _ = castM (G.g x)
    rw [e, castM_smul, map_mul, map_mul, castM_tr]
    rfl
  have q : (fun x => (s : KC) • EE.Spot.pull j f x) =ᶠ[nhdsZ u] F := by
    simpa only [cast_pull] using variation.symm
  have n : (s : KC) ≠ 0 := by simpa
  rw [Rest.L, lam, KC.ofK_mul, KC.ofK_inv,
    ← lin_congr _ _ (a.smul (Cal.nice_const _)) (b.smul (Cal.nice_const _)) p q,
    linDensity_smul_metric n a _ m b vol]
  have t := eq_of_push (chart.det_jac_ne KC).isUnit
    (chart.linDensity_push ok symm (ν := m) H.lam H.mu (|(Jac j u).det| : K) rfl)
  have e : (EE.Spot.jac KC j u)⁻¹ = castM S :=
    Matrix.inv_eq_left_inv (show castM S * castM (Jac j u) = 1 by rw [← map_mul, left, map_one])
  rw [e] at t
  exact t

end

lemma push_light {J : Mat} (e : ∀ i, i ≠ 1 → J 1 i = 0) (s : K) {f : KM}
    (g : Light f) : Light (push s J f) := by
  refine ⟨push_symm _ _ g.symm, fun i => ?_⟩
  have z (a) : (castM J * f) 1 a = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases k : b = 1
    · rw [k, g.axial, mul_zero]
    · rw [castM_val, e b k, KC.ofK_zero, zero_mul]
  rw [push_def, Matrix.smul_apply, Matrix.mul_apply]
  simp only [z, zero_mul, Finset.sum_const_zero, smul_zero]

lemma test_push {J : Mat} (e : ∀ i, i ≠ 1 → J i 1 = 0) (s : K) {f g : KM}
    (h : lightTest f = lightTest g) :
    lightTest (push s J f) = lightTest (push s J g) := by
  ext i j : 1
  by_cases k : i = 1 ∨ j = 1
  · simp only [lightTest, Matrix.of_apply, ite_eq_left k]
  rw [lightTest, Matrix.of_apply, ite_eq_right k, lightTest, Matrix.of_apply, ite_eq_right k]
  simp only [push_def, Matrix.smul_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases a1 : a = 1
  · simp [a1, castM_val, e j (not_or.mp k).2]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases b1 : b = 1
  · simp [b1, castM_val, e i (not_or.mp k).1]
  congr 1
  simpa [lightTest, a1, b1] using congrFun (congrFun h b) a

lemma contract_trace (a b : KM) : contract a b = (a * bᵀ).trace := rfl

lemma contract_smul (s : KC) (a b : KM) : contract (s • a) b = s * contract a b := by
  rw [contract_trace, contract_trace, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

lemma contract_smul_right (s : KC) (a b : KM) : contract a (s • b) = s * contract a b := by
  rw [contract_trace, contract_trace, Matrix.transpose_smul, mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]

lemma push_contract (s t : K) {J S : Mat} (e : J*S = 1) (a b : KM) :
    contract (push s Jᵀ a) (push t S b) = (s:KC) * t * contract a b := by
  rw [push_def, push_def, contract_smul, contract_smul_right, contract_trace, contract_trace,
    castM_tr, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, mul_assoc, ← mul_assoc (castM J), ← map_mul, e, map_one, one_mul,
    mul_assoc, Matrix.trace_mul_comm, mul_assoc, mul_assoc, ← Matrix.transpose_mul,
    ← map_mul, e, map_one, Matrix.transpose_one, mul_one, ← mul_assoc]

end Glider

local notation "Jac" => T.Glide.jac

namespace Kiosk
open Glider
variable (k : Kiosk) (i : k.Stop)

def size2 := k.c.b.a ^ 2 * k.c.penScale ^ 2

def backMetric (u : K4) : KM →ₗ[KC] KM :=
  push k.size2 (Jac (k.see i) u)ᵀ

def backDen (u : K4) : KM →ₗ[KC] KM :=
  push |(Jac (k.see i) u).det| (Jac (k.read i) (k.see i u))

def forthDen (X : K4) : KM →ₗ[KC] KM :=
  push |(Jac (k.read i) X).det| (Jac (k.see i) (k.read i X))

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

include h

lemma size2_pos : Pos (2 * ω) k.size2 := by
  have t : Pos ω (α ^ 2) := by
    rw [α_sq]
    exact ⟨mon_pos _, (Price.mon _).mono (by xpay budget []), (ExactPrice.mon _).inv.price⟩
  exact (pos_mul h.ann_sq t).mono (by xpay budget [])

variable [ArcTheory] {u : K4}

lemma chart (m : u ∈ k.zone) : EE.Spot.IsChartAt (k.see i) u := by
  refine ⟨Cal.niceV_zoom.mpr (h.see_at i m), ?_⟩
  change (Jac (k.see i) u).det ≠ 0
  intro e
  have p := congrArg Matrix.det (h.see_left i m)
  rw [Matrix.det_mul, Matrix.det_one, e, mul_zero] at p
  exact zero_ne_one p

section
omit h [Request] [Design] [Forecast] [ArcTheory]

lemma dia_cancel (a : K) (n : a ≠ 0) (g : Metric) (X) :
    (a ^ 2) • ((Matrix.diagonal (dilWeight a⁻¹))ᵀ * dilate a g X *
      Matrix.diagonal (dilWeight a⁻¹)) = g (dil a X) := by
  rw [Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
    dilate, Matrix.of_apply]
  have p (k) : dilWeight a⁻¹ k * dilWeight a k = 1 := by
    fin_cases k <;> simp [dilWeight, n]
  field_simp
  rw [one_div]
  linear_combination
    dilWeight a⁻¹ j * dilWeight a j * g (dil a X) i j * p i + g (dil a X) i j * p j

end

lemma metric_pen (Λ : K) (p : k.c.Halo (k.xSlot i) (u 2)) :
    (k.studio Λ).g u = k.size2 • ((Jac (k.see i) u)ᵀ *
      (k.pen i Λ).g (k.see i u) * Jac (k.see i) u) := by
  have m := h.near_zone (h.halo_near i p)

  simp only [studio, pen, Rest.pen]
  have e := dia_cancel α (mon_pos _).ne' (k.field i Λ).g (k.see i u)
  have q : dil α (k.see i u) = k.inward i u := dil_right _
  have t : (k.field i Λ).g (k.inward i u) = k.c.b.gMoving (k.locus i) (k.inward i u) := by
    simp only [field, Function.comp_apply,
      guard_eq (k := k) ((h.halo_depth i p).high (by xpay budget []))]
  rw [q, t] at e
  rw [h.see_jac i m, Matrix.transpose_mul, size2, mul_smul, h.metric i m, T.Glide.pull, ← e,
    mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

open Filter

lemma covariant [ElemTheory] [Cal.ZoomTheory] [EE.Theory] [ProfileTheory]
    {Λ : K} (paid : k.Paid Λ) (p : k.c.Halo (k.xSlot i) (u 2))
    {F f : MF} (b : J.Reg f) (s : SymF f)
    (e : ∀ x : K4, k.c.Halo (k.xSlot i) (x 2) →
      F x = k.backMetric i x (f (k.see i x))) :
    (k.studio Λ).L F u = k.backDen i u ((k.pen i Λ).L f (k.see i u)) := by
  have m := h.near_zone (h.halo_near i p)
  have ev : ∀ᶠ x in nhdsZ u, k.c.Halo (k.xSlot i) (x 2) := by
    filter_upwards [eventually_high_nhdsZ k.c.hiWidth] with x g
    exact h.halo_step i p (g.apply 2)

  refine covariance (h.chart i m) (h.see_left i m) h.size2_pos.pos.ne' ?_
    (ev.mono fun x g => h.metric_pen i Λ g) (ev.mono e)
    ((h.pen_valid i paid).live.fieldLive.metricAt_c _) ⟨Cal.niceM_zoom.mpr (b.holAt _),
      Eventually.of_forall s⟩
  apply (eq_inv_mul_iff_mul_eq₀ h.size2_pos.pos.ne').mpr
  simp only [studio, pen, field, Rest.pen, size2]
  ring

lemma back_forth (m : u ∈ k.zone) (f) :
    k.backDen i u (k.forthDen i (k.see i u) f) = f := by
  rw [backDen, forthDen, push_comp, h.read_see i m, ← abs_mul, mul_comm, ← Matrix.det_mul,
    h.see_left i m, Matrix.det_one, abs_one, push_id]

lemma metric_light (m : u ∈ k.zone) {f : KM} (g : Light f) :
    Light (k.backMetric i u f) := by
  refine push_light (fun j n => ?_) _ g
  change (Jac (k.see i) u).col 1 j = _
  rw [h.see_axis i m, Pi.single_eq_of_ne n]

lemma density_test (m : u ∈ k.zone) {f g}
    (p : lightTest f = lightTest g) :
    lightTest (k.backDen i u f) = lightTest (k.backDen i u g) := by
  refine test_push ?_ _ p
  have v (j) := congrFun (congrFun (h.see_left i m) j) 1
  have w (j) : Jac (k.read i) (k.see i u) j 1 * k.headZ i =
      if j = 1 then 1 else 0 := by
    have e := v j
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    have a (k') : Jac (k.see i) u k' 1 = (Pi.single 1 (k.headZ i) : K4) k' :=
      congrFun (h.see_axis i m) k'
    simpa [a, Pi.single_apply] using e
  intro j n
  have nz : k.headZ i ≠ 0 := by
    intro e
    have t := w 1
    simp [e] at t
  exact (mul_eq_zero.mp (by simpa [n] using w j)).resolve_right nz

/-! ### Prices and small arcs -/

lemma read_jac {X} (m : X ∈ k.shaft) :
    Jac (k.read i) X = Jac (k.outward i) (dil α X) * Matrix.diagonal (dilWeight α) := by
  rw [← dil_jac _ X]
  exact jac_comp ((h.outward_reg i).atZ m) (dil_at _ _)

lemma price_see_jac (m : u ∈ k.zone) : Price (-(2 * ω)) (Jac (k.see i) u) := by
  have c : Price (-ω) (Matrix.diagonal (dilWeight α⁻¹)) := by
    intro p q
    rw [Matrix.diagonal_apply]
    split
    · have a := (ExactPrice.mon (ω * 0.5)).inv.price
      fin_cases p
      · exact a.mono (by xpay budget [])
      · change Price _ (α⁻¹ ^ 2)
        rw [inv_pow, α_sq]
        exact (ExactPrice.mon ω).inv.price
      · exact a.mono (by xpay budget [])
      exact Price.one.mono (by xpay budget [])
    · exact .zero
  rw [h.see_jac i m]
  exact (c.matMul ((h.inward_reg i).price_jac m)).mono (by xpay budget [])

lemma price_read_jac {X} (m : X ∈ k.shaft) : Price (-ω) (Jac (k.read i) X) :=
  ((h.read_reg i).price_jac m).mono (by xpay budget [])

lemma price_backMetric (m : u ∈ k.zone) {p f} (a : Price p f) :
    Price (p - 6 * ω) (k.backMetric i u f) :=
  (price_push h.size2_pos.val (h.price_see_jac i m).transposeZ a).mono (by linarith only)

lemma price_backDen (m : u ∈ k.zone) {p f} (a : Price p f) :
    Price (p - 10 * ω) (k.backDen i u f) :=
  (price_push (h.price_see_jac i m).detZ.abs
    (h.price_read_jac i (h.see_mem i m)) a).mono (by norm_num; linarith only)

lemma price_forthDen {X} (m : X ∈ k.shaft) {p f} (a : Price p f) :
    Price (p - 8 * ω) (k.forthDen i X f) :=
  (price_push (h.price_read_jac i m).detZ.abs
    (h.price_see_jac i (h.read_mem i m)) a).mono (by norm_num; linarith only)

/-- A short in-zone arc and its Penrose mate. -/
structure Voyage (k : Kiosk) (i : k.Stop) (u X : K → K4) : Prop where
  zone : Set.MapsTo u delta k.zone
  join : Set.EqOn (k.see i ∘ u) X delta
  arc : Arc u
  short : Set.MapsTo u delta (disc (500 * k.c.dfee) (u 0))

omit [ArcTheory] in
lemma see_voyage {v} (m : v 0 ∈ k.zone) (a : Arc v)
    (s : Set.MapsTo v delta (disc (500 * γ) (v 0))) :
    Voyage k i v (fun t => k.see i (v t)) :=
  ⟨fun _ ht => h.disc_zone m (disc_anti (by xpay budget []) (s ht)), fun _ _ => rfl, a, s⟩

lemma read_voyage {X} (m : X 0 ∈ k.shaft) (a : Arc X)
    (s : Set.MapsTo (dil α ∘ X) delta (disc (1000 * γ) (dil α (X 0)))) :
    Voyage k i (fun t => k.read i (X t)) X := by
  have z : Set.MapsTo X delta k.shaft := fun _ ht =>
    disc_tube m (disc_anti (by xpay budget []) (s ht))
  have e := h.outward_reg i
  refine ⟨fun _ ht => h.read_mem i (z ht), fun _ ht => h.see_read i (z ht),
    e.hol _ m ((hol_dil α) a (fun _ _ => trivial))
      (fun _ ht => disc_anti (by xpay budget []) (s ht)), fun t ht => ?_⟩
  exact (e.high_diff m (s ht) (by xpay budget [])).mono (by xpay budget [])

variable {i} {v X : K → K4} (g : Voyage k i v X)
include g

lemma mate_arc : Arc X :=
  ((h.hol_see i (g.zone zero_mem_delta)) g.arc
    (fun _ ht => disc_anti (by xpay budget []) (g.short ht))).congr g.join

variable [TransferTheory] [FilterTheory]

lemma inward_jac_arc : Arc (fun t => Jac (k.inward i) (v t)) :=
  ((h.inward_reg i).jac h.wide_zone).hol _ (g.zone zero_mem_delta) g.arc
    (fun _ ht => disc_anti (by xpay budget []) (g.short ht))

lemma see_jac_arc : Arc (fun t => Jac (k.see i) (v t)) :=
  ((Arc.const _).matMulZ (h.inward_jac_arc g)).congr fun _ ht => (h.see_jac i (g.zone ht)).symm

lemma read_jac_arc : Arc (fun t => Jac (k.read i) (X t)) := by
  have p := ((h.outward_reg i).jac wide_tube).comp_shift
    (h.inward_reg i) (fun _ => h.inward_mem i) (by xpay budget []) (by xpay budget [])
  refine ((p.hol _ (g.zone zero_mem_delta) g.arc
    (fun _ ht => disc_anti (by xpay budget []) (g.short ht))).matMulZ
      (.const (Matrix.diagonal (dilWeight α)))).congr fun t ht => ?_
  have e : X t = k.see i (v t) := (g.join ht).symm
  rw [e, h.read_jac i (h.see_mem i (g.zone ht)), see, dil_right]

lemma inward_sign :
    ∃ s, ∀ t ∈ delta, let x := (Jac (k.inward i) (v t)).det; |x| = s * x := by
  have m := g.zone zero_mem_delta
  let d t := (Jac (k.inward i) (v t)).det
  have l : Low (16 * γ) (d 0) := by
    intro b
    have p := ((h.outward_reg i).price_jac (h.inward_mem i m)).detZ.mul_high b
    simp only [d, ← Matrix.det_mul, h.inward_jac i m, Matrix.det_one] at p
    exact ExactPrice.one.low (p.mono (by norm_num; linarith only))
  have det := ((h.inward_reg i).jac h.wide_zone).det (by xpay budget [])
  norm_num at det
  have diff t (ht : t ∈ delta) : |d t - d 0| < |d 0| :=
    ((det.high_diff m (g.short ht) (by xpay budget [])).mono
      (by xpay budget [])).abs_lt l
  change ∃ s, ∀ t ∈ delta, |d t| = s * d t

  rcases le_total 0 (d 0) with a|a
  · refine ⟨1, fun t ht => ?_⟩
    have q := diff t ht
    rw [abs_of_nonneg a] at q
    rw [one_mul, abs_of_pos (by linarith only [(abs_lt.mp q).1])]
  refine ⟨-1, fun t ht => ?_⟩
  have q := diff t ht
  rw [abs_of_nonpos a] at q
  rw [neg_one_mul, abs_of_neg (by linarith only [(abs_lt.mp q).2])]

lemma see_sign :
    ∃ s, ∀ t ∈ delta, let x := (Jac (k.see i) (v t)).det; |x| = s * x := by
  have p : 0 ≤ (Matrix.diagonal (dilWeight α⁻¹)).det := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_nonneg fun j _ => ?_
    have z := mon_pos (ω * 0.5)
    fin_cases j <;> simp [dilWeight, z.le]
  obtain ⟨s, a⟩ := h.inward_sign g
  refine ⟨s, fun t ht => ?_⟩
  dsimp only
  rw [h.see_jac i (g.zone ht), Matrix.det_mul, abs_mul, abs_of_nonneg p, a t ht, mul_left_comm]

variable {f : K → KM}

lemma arc_backMetric (a : Arc f) : Arc fun t => k.backMetric i (v t) (f t) :=
  arc_push (.const _) (h.see_jac_arc g).transposeZ a

lemma arc_backDen (a : Arc f) : Arc fun t => k.backDen i (v t) (f t) := by
  obtain ⟨s, z⟩ := h.see_sign g
  refine arc_push (((Arc.const s).mul (h.see_jac_arc g).detZ).congr
    (fun t ht => (z t ht).symm)) ((h.read_jac_arc g).congr fun t ht => ?_) a
  dsimp only
  rw [← g.join ht]; rfl

lemma arc_forthDen (a : Arc f) : Arc fun t => k.forthDen i (X t) (f t) := by
  obtain ⟨s, z⟩ := h.see_sign g
  refine arc_push (((Arc.const s).mul (h.read_jac_arc g).detZ).congr ?_)
    ((h.see_jac_arc g).congr ?_) a
  · intro t ht
    dsimp only
    have e : (Jac (k.read i) (X t)).det * (Jac (k.see i) (v t)).det = 1 := by
      rw [← g.join ht, Function.comp_apply, ← Matrix.det_mul, h.see_left i (g.zone ht),
        Matrix.det_one]
    generalize (Jac (k.read i) (X t)).det = x at *
    have q := z t ht
    dsimp only at q
    calc
      _ = s * x ^ 2 * (Jac (k.see i) (v t)).det := by
        rw [sq, ← mul_assoc, mul_assoc _ x, e, mul_one]
      _ = |x|^2 * |(Jac (k.see i) (v t)).det| := by rw [q, sq_abs]; ring
      _ = _ := by rw [sq, mul_assoc, ← abs_mul, e, abs_one, mul_one]
  · intro t ht
    dsimp only
    rw [← g.join ht, Function.comp_apply, h.read_see i (g.zone ht)]

end Glider.Planted

/-! ## From pocket envelopes to Penrose windows -/

namespace Glider

abbrev Cloth := K × K → KM

section
variable (k : Kiosk) (i : k.Stop)
local notation "r" => k.c.haloRate

/-- Envelope on a pocket slab. -/
structure Draped (P : ℝ) (b : Cloth) : Prop where
  lift : Lifts b
  symm (z) : (b z).IsSymm
  core {z} : b z ≠ 0 → Price (-P) (k.across i z.1)
  deck {d} : k.c.DeckY d → ∀ x y, b (x, y+d) = b (x, y)
  hol (x y) : Hol b (disc (k.c.glowWidth + P) x ×ˢ disc k.c.yCore y)

def Proper (P : ℝ) : Prop := P = r ∨ P = 0

def radial (P : ℝ) := P + P

abbrev Band (P : ℝ) (l : Label) (f : MF) :=
  Window (radial P) (2*r) l f

structure Tight (l : Label) : Prop where
  q : ExactPrice 0 l.q
  key : Price (-(2*r)) l.ell

end

def shed (l : Label) (X : K4) (f : MF) : KM :=
  KC.phase (-toneOf l X) • f X

end Glider

namespace Kiosk

open Glider

variable (k : Kiosk) (i : k.Stop) (l : Label)

def screen (X : K4) : K4 :=
  ![X 0, X 1, k.clip (k.c.penScale * X 2) / k.c.penScale, X 3]

def toPen : Cloth →ₗ[KC] MF where
  toFun b X :=
    let u := k.read i (k.screen X)
    l.carrier X • k.forthDen i (k.screen X) (b (u 2, u 3))

  map_add' := by intros; ext X : 1; simp [smul_add]
  map_smul' := by intros; ext X : 1; simp; rw [smul_comm]

/-- Transport the stripped field or density back. -/
def mount (den : Bool) (u : K4) := if den then k.backDen i u else k.backMetric i u

def landing (den : Bool) : MF →ₗ[KC] Cloth where
  toFun f z :=
    k.mount i den (k.apron z) (shed l (k.see i (k.apron z)) f)
  map_add' := by intros; ext z : 1; simp [shed, smul_add]
  map_smul' := by intros; ext z : 1; simp [shed]; rw [smul_comm]

end Kiosk

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

local notation "r" => k.c.haloRate
variable {l : Label} {f : MF}

section
omit [Request] [Design] [Forecast]

lemma shed_smul (l X f) : l.carrier X • shed l X f = f X := by
  rw [shed, smul_smul, Label.carrier, toneOf, ← KC.phase_add, add_neg_cancel,
    KC.phase_zero, one_smul]

lemma shed_orbit (g : Flo l f) {X Y} (e : Orbit X Y) :
    shed l Y f = shed l X f := by
  let d := (Y 3 - X 3) / (2 * K.pi)
  have w : Y = X + shift4 (Y 0-X 0) (Y 1-X 1) d := by
    ext j
    fin_cases j <;> simp [shift4, d, e.1]
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]
    abel
  apply smul_right_injective _ (show l.carrier Y ≠ 0 from KC.phase_ne_zero _)
  dsimp only
  rw [shed_smul, w, g _ _ _ _ e.2, l.flo_carrier _ _ _ _ e.2, smul_eq_mul, mul_smul, shed_smul]

lemma shed_slice (g : Flo l f) (X : K4) :
    shed l X f = KC.phase (-(l.ell * X 3)) • f (section4 (X 2) (X 3)) := by
  rw [← shed_orbit g (X := X) (Y := section4 (X 2) (X 3))
    ⟨rfl, by simp only [section4, getFour, sub_self]; exact turn_zero⟩,
    shed, toneOf]
  simp [section4]

end

variable {P : ℝ}

lemma roc (p : Tight k l) {x} :
    x ∈ Roc.zone (radial P) l.q ↔ Price (-P) x := by
  rw [Roc.zone_mem p.q, radial]; ring_nf

lemma width (p : Tight k l) {x} :
    Roc.width (radial P) l.q x = disc P x := by
  rw [Roc.width_eq p.q, radial]; ring_nf

lemma core (p : Tight k l) (g : Band k P l f) {X} (n : f X ≠ 0) :
    Price (-P) (X 2) :=
  (roc p).mp (g.within X n)

lemma shed_core (p : Tight k l) (g : Band k P l f) {X} (n : shed l X f ≠ 0) :
    Price (-P) (X 2) :=
  core p g (fun e => n (by rw [shed, e, smul_zero]))

lemma shed_arc [ElemTheory] (p : Tight k l) (g : Band k P l f)
    {X : K → K4} {x s : K} (a : Arc X)
    (m : Set.MapsTo (fun t => (X t 2, X t 3)) delta (disc P x ×ˢ disc (2*r) s)) :
    Arc fun t => shed l (X t) f := by
  have v : Arc (fun t => (X t 2, X t 3)) := by zmove [a]
  have hol := g.hol' x s
  rw [width p] at hol
  have b := hol v m
  have c := Label.hol_slice_carrier (l := -l) p.key.neg (disc P x) s v m
  simp only [onSlice, Label.carrier_section] at b c
  simp only [shed_slice g.flo]
  change Arc (fun t => KC.phase (-l.ell * X t 3)) at c
  simp only [neg_mul] at c
  zmove [b, c]

/- Reduce a slab arc check to a slab through a nonzero value. -/

omit [Request] [Design] [Forecast] in
lemma slab {f : Cloth} {p q}
    (g : ∀ u : K → K × K, Arc u →
      Set.MapsTo u delta (disc p (u 0).1 ×ˢ disc q (u 0).2) →
      (∃ t ∈ delta, f (u t) ≠ 0) → Arc (f ∘ u))
    (x y : K) : Hol f (disc p x ×ˢ disc q y) := by
  intro u a d
  by_cases z : ∃ t ∈ delta, f (u t) ≠ 0
  · refine g u a ?_ z
    rw [disc_eq (d zero_mem_delta).1, disc_eq (d zero_mem_delta).2]
    exact d
  · push Not at z
    exact (Arc.const 0).congr fun t ht => (z t ht).symm

lemma rates (e : Proper k P) : StepRates k P P (2*r) := by
  rcases e with rfl|rfl
  · exact step_regular
  · exact step_glow

lemma rates_bound (e : Proper k P) : 0 ≤ P ∧ P ≤ r := by
  rcases e with rfl|rfl <;> constructor <;> first | exact le_rfl | xpay budget []

lemma clip_cost (x) : Price (γ/2) (k.clip x) :=
  (Price.mon _).of_abs_le (by
    have p := mon_pos (γ/2)
    rw [abs_of_pos p, abs_le]
    exact ⟨le_min (by linarith only [p]) (le_max_left ..), min_le_left ..⟩)

lemma clip_tiny {x} (m : Price γ (k.clip x)) : k.clip x = x := by
  have g := (m.high (show γ/2 < _ by xpay budget [])).abs_lt_mon
  unfold clip at *
  simp only at *
  rw [min_def] at g ⊢
  split at g <;> rename_i s
  · rw [abs_of_pos (mon_pos _)] at g; exact (lt_irrefl _ g).elim
  rw [ite_eq_right s, max_def]
  rw [max_def] at g
  split at g
  · rename_i t
    rw [ite_eq_left t]
  rw [abs_neg, abs_of_pos (mon_pos _)] at g
  exact (lt_irrefl _ g).elim

lemma screen_mem (X) : k.screen X ∈ k.shaft := by
  change Price _ (α * (k.clip (α * X 2) / α))
  rw [mul_div_cancel₀ _ (mon_pos _).ne']
  exact (clip_cost _).mono (by xpay budget [])

lemma screen_tiny (X) (m : Price γ (α * X 2) ∨ Price γ (α * k.screen X 2)) :
    k.screen X = X := by
  have e : k.clip (α * X 2) = α * X 2 := by
    rcases m with m|m
    · exact clip_eq m
    change Price _ (α * (_ / α)) at m
    rw [mul_div_cancel₀ _ (mon_pos _).ne'] at m
    exact clip_tiny m
  ext j
  fin_cases j <;> try rfl
  simp [screen, e, (mon_pos _).ne']

omit [Request] [Design] [Forecast] in
lemma lift_det : Lifts (fun J : Mat => J.det) := by
  simp only [Matrix.det_apply', Fin.prod_univ_four]
  zmove

lemma lift_screen : Lifts k.screen := by
  unfold screen clip
  zmove

section
variable [ArcTheory] [TransferTheory] [FilterTheory]
variable {U V : Type} [Reps U V] {s : Set U} {j : U → k.Stop} {lab : U → Label}

include h

lemma lift_toPen {b : U → Cloth} (g : LiftsOn j s) (t : LiftsOn lab s)
    (a : LiftsOn (Function.uncurry b) (s ×ˢ Set.univ)) :
    LiftsOn (fun z => k.toPen (j z.1) (lab z.1) (b z.1) z.2) (s ×ˢ Set.univ) := by
  let D : Set (U × K4) := s ×ˢ Set.univ
  have l : LiftsOn (fun z => j z.1) D := g.comp LiftsOn.id.fst (fun _ => And.left)
  have t' : LiftsOn (fun z => lab z.1) D := t.comp LiftsOn.id.fst (fun _ => And.left)
  have p := l.pair (LiftsOn.id.snd.post (lift_screen (k := k)))
  have v := h.lift_read.comp p (fun _ _ => ⟨trivial, screen_mem _⟩)
  simp only [Function.uncurry_apply_pair] at v
  have rj := h.lift_read_jac.comp p (fun _ _ => ⟨trivial, screen_mem _⟩)
  dsimp only at rj
  simp only [toPen, LinearMap.coe_mk, AddHom.coe_mk, forthDen]
  have sj := h.lift_see_jac.comp (l.pair v)
    (fun _ _ => ⟨trivial, h.read_mem _ (screen_mem _)⟩)
  dsimp only at sj
  refine LiftsOn.smul ?_ (lift_push ?_ sj ?_)
  · simp only [Label.carrier, Label.b, Label.q, Label.ell]
    zmove [t']
  · exact (rj.post lift_det).abs
  · exact a.comp (LiftsOn.id.fst.pair ((v.apply 2).pair (v.apply 3))) (fun _ m => ⟨m.1, trivial⟩)

lemma lift_landing (den : Bool) {f : U → MF} (g : LiftsOn j s) (t : LiftsOn lab s)
    (a : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ)) :
    LiftsOn (fun z => k.landing (j z.1) (lab z.1) den (f z.1) z.2) (s ×ˢ Set.univ) := by
  let D : Set (U × (K × K)) := s ×ˢ Set.univ
  have l : LiftsOn (fun z => j z.1) D := g.comp LiftsOn.id.fst (fun _ => And.left)
  have t' : LiftsOn (fun z => lab z.1) D := t.comp LiftsOn.id.fst (fun _ => And.left)
  have p := l.pair (LiftsOn.id.snd.post (lift_apron (k := k)))
  have v := h.lift_see.comp p (fun _ _ => ⟨trivial, h.apron_mem _⟩)
  simp only [Function.uncurry_apply_pair] at v
  have sj := h.lift_see_jac.comp p (fun _ _ => ⟨trivial, h.apron_mem _⟩)
  have rj := h.lift_read_jac.comp (l.pair v)
    (fun _ _ => ⟨trivial, h.see_mem _ (h.apron_mem _)⟩)
  dsimp only at sj rj
  have u : LiftsOn (fun z => shed (lab z.1) (k.see (j z.1) (k.apron z.2)) (f z.1)) D := by
    unfold shed toneOf Label.b Label.q Label.ell
    refine LiftsOn.smul ?_ (a.comp (LiftsOn.id.fst.pair v) (fun _ m => ⟨m.1, trivial⟩))
    zmove [t', v]

  cases den <;>
    simp only [landing, LinearMap.coe_mk, AddHom.coe_mk, mount, Bool.false_eq_true,
      ↓reduceIte, backMetric, backDen]
  · exact lift_push (.const _) (by zmove [sj]) u
  · exact lift_push (sj.post lift_det).abs rj u

omit [Request] [Design] [Forecast] [Zoom] [ArcTheory] [TransferTheory] [FilterTheory] h in
lemma drop_dup {A B : Type} [Reps A B] {f : U → A}
    (p : LiftsOn (fun x : U × U => f x.2) (Set.univ ×ˢ Set.univ)) : Lifts f :=
  p.comp (LiftsOn.id.pair .id) (fun _ _ => ⟨trivial, trivial⟩)

lemma lift_pen_slice (l) {b} (g : Lifts b) : Lifts (k.toPen i l b) :=
  drop_dup (h.lift_toPen (j := fun _ => i) (lab := fun _ => l) (s := Set.univ)
    (.const i) (.const l) (b := fun _ => b)
    (LiftsOn.id.snd.post g))

lemma lift_land_slice (l den) {f} (g : Lifts f) : Lifts (k.landing i l den f) :=
  drop_dup (h.lift_landing den (j := fun _ => i) (lab := fun _ => l) (s := Set.univ)
    (.const i) (.const l) (f := fun _ => f)
    (LiftsOn.id.snd.post g))

end

lemma toPen_val (l b X) :
    k.toPen i l b X =
      let u := k.read i (k.screen X)
      l.carrier X • k.forthDen i (k.screen X) (b (u 2, u 3)) := rfl

lemma landing_val (l den f z) :
    k.landing i l den f z =
      k.mount i den (k.apron z) (shed l (k.see i (k.apron z)) f) := rfl

include h

variable {b : Cloth}

lemma pen_support (e : Proper k P) (p : Draped k i P b) {X}
    (g : k.toPen i l b X ≠ 0) :
    Price (-P) (X 2) := by
  rw [toPen_val] at g
  dsimp only at g
  have a := (h.read_cost i (screen_mem X) (-P)).mp
    (p.core (fun z => g (by rw [z, map_zero, smul_zero])))
  rwa [screen_tiny X (.inr (((Price.mon _).mul a).mono (by xpay budget [rates_bound e])))] at a

variable [ArcTheory]

lemma pen_flo (p : Draped k i P b) (l) : Flo l (k.toPen i l b) := by
  intro X y u n g
  have m := screen_mem (k := k) X
  have e : Orbit (k.screen X) (k.screen (X + shift4 y u n)) := by
    simp only [Orbit, screen, Pi.add_apply, shift4, getFour, add_zero, add_sub_cancel_left,
      true_and]
    rw [Turn, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]
    exact g
  have w := h.read_same i m e
  have c := p.deck w.2 (k.read i (k.screen X) 2) (k.read i (k.screen X) 3)
  rw [add_sub_cancel] at c
  rw [toPen_val, toPen_val, l.flo_carrier _ _ _ _ g]
  dsimp only
  rw [smul_eq_mul, mul_smul, w.1, c, forthDen, h.read_orbit i m e,
    h.see_same i (h.read_mem i m) w]
  rfl

omit h [ArcTheory] in
lemma pen_symm (p : Draped k i P b) (l) : SymF (k.toPen i l b) := by
  intro X
  rw [toPen_val]
  exact (push_symm _ _ (p.symm _)).smul _

section
variable [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]

lemma pen_band (e : Proper k P) (p : Draped k i P b) (q : Tight k l) :
    Band k P l (k.toPen i l b) := by
  refine Window.build q.q.ne_zero (h.lift_pen_slice i l p.lift)
    (h.pen_flo i p l) (fun _ n => (roc q).mpr (h.pen_support i e p n)) ?_
  simp only [width q]
  apply slab
  intro u a d n
  let X t := section4 (u t).1 (u t).2
  have x : Arc X := by unfold X section4; zmove [a]
  have steps t (m : t ∈ delta) : High P (X t 2 - X 0 2) ∧ High (2*r) (X t 3 - X 0 3) := d m
  obtain ⟨t, td, n⟩ := n
  have pt : Price (-P) (X t 2) := h.pen_support i e p n
  have v := rates e
  have p₀ : Price (-P) (X 0 2) := by
    simpa using pt.sub ((steps t td).1.price.mono v.stay)
  have voyage : Voyage k i (fun t => k.read i (X t)) X := by
    refine h.read_voyage i (shaft_of (p₀.mono v.bound)) x (fun s sd => ?_)
    apply high_pi_iff.mpr
    have g := steps s sd
    apply byFour
    · simp [dil, X, section4]
    · simp [dil, X, section4]

    · simp only [Pi.sub_apply, Function.comp_apply, dil, dilWeight, getFour, ← mul_sub]
      exact ((Price.mon _).mul_high g.1).mono (by xpay budget [rates_bound e])
    · simpa [dil, dilWeight] using (g.2.mono (show 1000 * γ ≤ _ by xpay budget []))
  have coat := p.hol (k.read i (X 0) 2) (k.read i (X 0) 3)
  have path : Arc (fun t => (k.read i (X t) 2, k.read i (X t) 3)) :=
    ⟨voyage.arc 2, voyage.arc 3⟩
  have ar := coat path (fun s sd => h.read_step i v p₀ (steps s sd).1 (steps s sd).2)
  have car : Arc (fun t => l.carrier (X t)) := Label.hol_slice_carrier q.key _ _ a d
  have pu := h.arc_forthDen voyage ar
  have z : Arc fun t => l.carrier (X t) •
      k.forthDen i (X t) (b (k.read i (X t) 2, k.read i (X t) 3)) := by zmove [car, pu]
  refine z.congr fun s sd => ?_
  have ps : Price (-P) (X s 2) := by
    simpa using ((steps s sd).1.price.mono v.stay).add p₀
  have sc := screen_tiny (k := k) (X s)
    (.inl (((Price.mon _).mul ps).mono (by xpay budget [rates_bound e])))
  change _ = k.toPen i l b (X s)
  rw [toPen_val, sc]

end

lemma mount_same {u v} (m : u ∈ k.zone) (e : Same k u v) (den) :
    k.mount i den v = k.mount i den u := by
  cases den
  · change k.backMetric i v = _
    rw [backMetric, h.see_same i m e]
    rfl
  · change k.backDen i v = _
    rw [backDen, h.see_same i m e,
      h.read_orbit i (h.see_mem i m) (h.see_orbit i m e)]
    rfl

lemma landing_at (den) (g : Flo l f) {u : K4} (p : Price γ (u 2)) :
    k.landing i l den f (u 2, u 3) =
      k.mount i den u (shed l (k.see i u) f) := by
  have m := h.apron_mem (u 2, u 3)
  have e : Same k (k.apron (u 2, u 3)) u :=
    ⟨(clip_eq p).symm, by
      simp only [apron, getFour, sub_self, h.deckY, zero_div]
      exact turn_zero⟩
  rw [landing_val, h.mount_same i m e,
    shed_orbit g (h.see_orbit i m e)]

omit [ArcTheory] in
lemma landing_core (den) (e : Proper k P) (p : Tight k l) (g : Band k P l f) {z}
    (n : k.landing i l den f z ≠ 0) :
    Price (-P) (k.across i z.1) := by
  rw [landing_val] at n
  have t := (h.see_cost i (h.apron_mem z) _).mp
    (shed_core p g (fun q => n (by rw [q, map_zero])))
  change Price _ (k.across i (k.clip z.1)) at t
  have v := h.across_near i (t.mono (rates e).bound)
  rwa [clip_tiny (v.mono (by xpay budget []))] at t

lemma landing_draped [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory]
    (den) (e : Proper k P) (p : Tight k l) (g : Band k P l f) (s : SymF f) :
    Draped k i P (k.landing i l den f) := by
  refine ⟨h.lift_land_slice i _ _ g.reg.lifts, fun z => ?_,
    h.landing_core i den e p g, ?_, slab ?_⟩
  · rw [landing_val]
    cases den <;> exact push_symm _ _ ((s _).smul _)
  · intro d td x y
    have m := h.apron_mem (x, y)
    have w : Same k (k.apron (x, y)) (k.apron (x, y+d)) :=
      ⟨rfl, by simpa [apron]⟩
    rw [landing_val, landing_val, h.mount_same i m w,
      shed_orbit g.flo (h.see_orbit i m w)]
  intro z a d n
  let u t := section4 (z t).1 (z t).2
  have u_arc : Arc u := by unfold u section4; zmove [a]
  obtain ⟨t, td, n⟩ := n
  have v := rates e
  have pt : Price (-P) (k.across i (u t 2)) := h.landing_core i den e p g n
  have p₀ : Price (-P) (k.across i (u 0 2)) := by
    simpa using pt.sub ((((h.step_iff i (u 0 2) (u t 2) P).mpr (d td).1).price).mono v.stay)
  have voyage : Voyage k i u (fun s => k.see i (u s)) := by
    refine h.see_voyage i (h.zone_of i (p₀.mono v.bound)) u_arc ?_
    intro s sd

    apply high_pi_iff.mpr
    apply byFour
    · simp [u, section4]
    · simp [u, section4]
    · exact (mem_disc.mp (d sd).1).mono (by xpay budget [rates_bound e, h.fee_bounds])
    · exact (mem_disc.mp (d sd).2).mono (by xpay budget [h.fee_bounds])
  have c := shed_arc p g (h.mate_arc voyage) (fun s sd =>
    h.see_step i v p₀ (v := u s) (d sd).1 (d sd).2)
  have b : Arc fun s => k.mount i den (u s) (shed l (k.see i (u s)) f) := by
    cases den
    · exact h.arc_backMetric voyage c
    · exact h.arc_backDen voyage c
  refine b.congr fun s sd => Eq.symm (h.landing_at i den g.flo (u := u s) ?_)
  have ps : Price (-P) (k.across i (u s 2)) := by
    simpa using ((((h.step_iff i (u 0 2) (u s 2) P).mpr (d sd).1).price).mono v.stay).add p₀
  exact (h.across_near i (ps.mono v.bound)).mono (by xpay budget [])

lemma price_pen {p} (a : Price p b) (l) :
    Price (p - 8 * ω) (k.toPen i l b) := by
  intro X
  rw [toPen_val]
  exact ((Price.phase _).smul (h.price_forthDen i (screen_mem X) (a _))).mono (zero_add _).ge

lemma price_land {p} (a : Price p f) (l den) :
    Price (p - 10 * ω) (k.landing i l den f) := by
  intro z
  rw [landing_val]
  have m := h.apron_mem z
  have q : Price p (shed l (k.see i (k.apron z)) f) :=
    ((Price.phase _).smul (a _)).mono (zero_add _).ge
  cases den
  · exact (h.price_backMetric i m q).mono (by gcongr <;> xpay budget [])
  · exact h.price_backDen i m q

lemma landing_light (g : J.Light f) (z) (l) :
    Light (k.landing i l false f z) := by
  rw [landing_val]
  refine h.metric_light i (h.apron_mem z) ⟨(g.sym _).smul _, fun j => ?_⟩
  rw [shed, Matrix.smul_apply, g.row, smul_zero]

section
omit h [ArcTheory]

omit [Request] [Design] [Forecast] in
lemma star_phase (x : K) : star (KC.phase x) = KC.phase (-x) := KC.conj_phase _

lemma star_pen (l b) :
    k.toPen i (-l) (star b) = star (k.toPen i l b) := by
  ext X : 1
  rw [Pi.star_apply, toPen_val, toPen_val]
  simp only [Pi.star_apply, star_smul, forthDen, push_star, Label.carrier, Label.b, Label.q,
    Label.ell, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add]

  rw [star_phase]

lemma star_landing (l den f) :
    k.landing i (-l) den (star f) = star (k.landing i l den f) := by
  ext z : 1
  rw [Pi.star_apply, landing_val, landing_val]
  have a X : shed (-l) X (star f) = star (shed l X f) := by
    simp only [shed, toneOf, Label.b, Label.q, Label.ell, Prod.fst_neg, Prod.snd_neg,
      neg_mul, ← neg_add, Pi.star_apply, star_smul]
    rw [star_phase]
  rw [a]
  cases den <;> exact push_star

end

section
omit h [ArcTheory]

lemma pen_strip (l : K → Label) {b : K → Cloth} (g : ∀ z, Arc fun t => b t z) :
    Emission.StripArc (fun t => (l t).ell) (fun t => k.toPen i (l t) (b t)) := by
  intro x s
  simp only [toPen_val, Label.carrier_section, smul_smul, ← KC.phase_add, neg_add_cancel,
    KC.phase_zero, one_smul]
  exact arc_push (.const _) (.const _) (g _)

lemma landing_strip (den) (l : K → Label) {f : K → MF}
    (g : ∀ t ∈ delta, Flo (l t) (f t))
    (p : Emission.StripArc (fun t => (l t).ell) f) (z) :
    Arc (fun t => k.landing i (l t) den (f t) z) := by
  have a (X) : Arc (fun t => shed (l t) X (f t)) :=
    (p _ _).congr fun t ht => (shed_slice (g t ht) X).symm
  simp only [landing_val]
  cases den <;> exact arc_push (.const _) (.const _) (a _)

end

end Glider.Planted

def Kiosk.singing (k : Kiosk) (i : k.Stop) (l : Label) (b : Glider.Cloth) : MF :=
  fun u => l.carrier (k.see i u) • b (u 2, u 3)

namespace Glider.Planted

variable {k : Kiosk} (h : Planted k) (i : k.Stop)
local notation "ω" => k.c.ω
local notation "budget" => k.c.y.pos
local notation "α" => k.c.penScale
open Kiosk
open J.Plane (byFour getFour)

local notation "γ" => k.c.dfee

include h

variable [ArcTheory] {u : K4}

lemma singing_landing (p : k.c.Halo (k.xSlot i) (u 2)) {l f}
    (g : Flo l f) (den) :
    k.singing i l (k.landing i l den f) u =
      k.mount i den u (f (k.see i u)) := by
  rw [singing, h.landing_at i den g ((h.halo_near i p).mono (by xpay budget [])),
    ← map_smul, shed_smul]

lemma singing_source (p : k.c.Halo (k.xSlot i) (u 2)) (l b) :
    k.backDen i u (k.toPen i l b (k.see i u)) = k.singing i l b u := by
  have m := h.near_zone (h.halo_near i p)
  have t := (h.see_cost i m _).mpr ((h.halo_iff i _).mp p)
  have c := screen_tiny (k := k) (k.see i u) (.inl (((Price.mon _).mul t).mono (by xpay budget [])))
  rw [toPen_val, c, h.read_see i m]
  dsimp only
  rw [map_smul, h.back_forth i m]
  rfl

lemma station_equation [ElemTheory] [Cal.ZoomTheory] [EE.Theory] [ProfileTheory]
    {Λ : K} (paid : k.Paid Λ) (p : k.c.Halo (k.xSlot i) (u 2))
    {l f pin b}
    (g : Profile l f) (s : SymF f) (q : Flo l pin)
    (eqn : keepOff 1 ((k.pen i Λ).L f + k.toPen i l b) = keepOff 1 pin) :
    lightTest ((k.studio Λ).L (k.singing i l (k.landing i l false f)) u + k.singing i l b u) =
      lightTest (k.singing i l (k.landing i l true pin) u) := by

  rw [h.covariant i paid p g.reg s (fun _ d => h.singing_landing i d g.flo false),
    h.singing_landing i p q, ← h.singing_source i p, ← map_add]
  refine h.density_test i (h.near_zone (h.halo_near i p)) ?_
  exact congrFun eqn _

end Glider.Planted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
