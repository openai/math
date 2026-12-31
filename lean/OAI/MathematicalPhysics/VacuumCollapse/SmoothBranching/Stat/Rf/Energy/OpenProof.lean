module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyOpenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyTelescope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy.CoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power.RfEnergyInsertion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Dyadic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Propagation with an open parameter

Potential insertions admit an ℓ² summation over low fields compatible
with the open masks in either orientation. Estimate the *actual*
propagator family about a fixed center using this insertion estimate,
band leakage and discounted Duhamel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll

section

open Micro Ultra
open Freq (N)
open scoped FastInstances

/-- Prices with fixed low-frequency input(s). -/
class GateAPI [Engine] : Prop where
  quad {I : Type} [Fintype I] {X : Indices} [Freq] [Later] {s : Hy (Sys I X)}
    (hs : Good s) (f : Flavor) (t : Hy ℝ) {k : Hy (Port I)}
    (hk : Ev (kb k ≤ 3 * f.mu N)) (p : Hy ℝ) :
    OBd sharp 1 1 (gatedQ s N f t (unit k) ∘ₗ projOp (fball p)) ((kb k)⁻¹ * p)
  cubic {I : Type} [Fintype I] {X : Indices} [Freq] [Later] {s : Hy (Sys I X)}
    (hs : Good s) (f : Flavor) (t : Hy ℝ) {k l : Hy (Port I)}
    (hk : Ev (kb k ≤ 3 * f.mu N)) (hl : Ev (kb l ≤ 3 * f.mu N)) (p : Hy ℝ) :
    OBd sharp 1 1 (gatedC s N f t (unit k) (unit l) ∘ₗ projOp (fball p))
      ((kb k)⁻¹ * (kb l)⁻¹ * p)

theorem makeGate [QTAPI] : GateAPI where
  quad hs f t _ hk p := Power.gateQ (of_good hs) f t hk p
  cubic hs f t _ _ hk hl p := Power.gateC (of_good hs) f t hk hl p

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Energy.makeGate

section
namespace Adaptive

open Micro Ultra
open scoped FastInstances

variable {I : Type} [Fintype I] {P : Hy Type} [Testable P] {rev : Bool} [MaskTheory]

/-! ## The insertion estimate by open summation -/

variable {m c r : Hy ℝ} {v : Family (P → FSeq 3 I)}

/-- Many thin fields at once. -/
def Pack (m : Hy ℝ) (v : Family (P → FSeq 3 I)) (r : Hy ℝ) :=
  ∀ i : Family P, Thin m (v i) r

local notation "w" => vsob 0.5025

omit [MaskTheory] [Fintype I] in
lemma low_weights {x : Hy (FSeq 3 I)} (h : OBall sharp w x r)
    (s : Hy (Finset (Port I))) :
    Real.sqrt (∑ k ∈ s, ‖(w k : ℂ) * x k‖^2) ≲[sharp] r := by
  obtain ⟨a,ha,g⟩ := h
  refine (Budget.Bound.of_le (.of_forall (Real.sqrt_nonneg _)) (ha.mono fun e => ?_)).trans g
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((vsob _).nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨e.nonneg, e.2 s⟩

omit [MaskTheory] in
lemma dual_weights (c : Hy ℝ) (s : Hy (Finset (Port I))) :
    Real.sqrt (∑ k ∈ s, ((w k)⁻¹ * (c * (kb k)⁻¹))^2) ≲[sharp] c := by
  obtain ⟨a,ha⟩ := Thin.dual_fits (I := I)
  refine (Budget.Bound.of_le (.of_forall (Real.sqrt_nonneg _)) ?_).trans
    (.mul_left (.const a) (Budget.Bound.refl _).abs)
  exact .of_forall (by
    intro
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, sq_abs]
    refine ⟨mul_nonneg ha.nonneg (abs_nonneg _), le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (ha.2 s) (sq_nonneg _))⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, mul_pow _ (abs _), sq_abs]
    rw [Wt.inv_apply]
    ring)

lemma Pack.lift (g : Pack m v r) (F : Family (P → FSeq 3 I →ₗ[ℂ] FOp 3 I I))
    (h : ∀ k : Hy (Port I), Ev (kb k ≤ 3*m) →
      OpenOp sharp rev (fun i => F i (unit k)) (c * (kb k)⁻¹)) :
    OpenOp sharp rev (fun i => F i (v i)) (c*r) := by
  have e := OpenOp.l2_sum (T := fun k i => (((w k)⁻¹ : ℝ) : ℂ) • F i (unit k))
    (Thin.indices m) (fun k => (w k)⁻¹ * (c * (kb k)⁻¹)) (fun i k => (w k : ℂ) * v i k)
    (fun k hk => (h k (hk.mono fun e => Thin.mem.mp e)).smul (by
      simp only [Complex.norm_real, Real.norm_eq_abs]
      exact (Budget.Bound.refl _).abs))
    (fun i => low_weights (g i).sob _)
  refine (e.trans ((Budget.Bound.mul .rfl (dual_weights c _)).trans
    (.of_ev_eq (.of_forall (mul_comm ..))))).congr ?_
  simp only [funext_iff]
  refine Testable.ev_all fun i => ?_
  filter_upwards [(g i).basis] with _ b
  conv_rhs => rw [← b, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_smul, Complex.ofReal_inv, mul_right_comm, mul_inv_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.mpr ((w).pos k).ne'

variable [Freq] [Later]
variable {X : Indices} {s : Hy (Sys I X)} {f : Flavor} {t : Hy ℝ}
variable {v' : Family (P → FSeq 3 I)} {r' : Hy ℝ}

local notation "N" => Freq.N
local notation "R" => radius N

def cut (p : ℝ) : FOp 3 I I →ₗ[ℂ] FOp 3 I I :=
  LinearMap.lcomp ℂ _ (projOp (fball p))

variable [Engine] [GateAPI]

lemma Pack.quad (g : Pack (f.mu N) v r) (hs : Good s) (p : Hy ℝ) :
    OpenOp sharp rev (fun i => cut p (gatedQ s N f t (v i))) (p*r) :=
  g.lift (fun _ => cut p ∘ₗ gatedQ s N f t) fun _ h =>
    .const ((GateAPI.quad hs f t h p).trans (.of_ev_eq (.of_forall (mul_comm ..))))

lemma Pack.cubic (g : Pack (f.mu N) v r) (g' : Pack (f.mu N) v' r')
    (hs : Good s) (p : Hy ℝ) :
    OpenOp sharp rev (fun i => cut p (gatedC s N f t (v i) (v' i))) (p*r*r') := by
  refine g'.lift (fun i => cut p ∘ₗ gatedC s N f t (v i)) fun l hl => ?_
  refine (g.lift (c := p*(kb l)⁻¹)
    (fun _ => cut p ∘ₗ (gatedC s N f t).flip (unit l)) ?_).trans
      (.of_ev_eq (.of_forall (mul_right_comm ..)))
  intro k hk
  exact .const ((GateAPI.cubic hs f t hk hl p).trans (.of_ev_eq (.of_forall (by intro; ring))))

local notation "ε" => R/N

omit [Engine] [GateAPI] [Freq] [Later] [Testable P] [Fintype I] in
lemma scale_open {T : Family (P → FOp 3 I I)} (h : OpenOp sharp rev T c) (a : ℂ) :
    OpenOp sharp rev (fun i => a • T i) c :=
  (h.smul (.const _)).trans (.mul_left .rfl .rfl)

lemma delta (hs : Good s) (f : Flavor)
    (h : Pack (f.mu N) (fun i => low f N (v i)) ε)
    (h' : Pack (f.mu N) (fun i => low f N (v' i)) ε)
    (g : Pack (f.mu N) (fun i => low f N (v i) - low f N (v' i)) r)
    (p : Hy ℝ) :
    OpenOp sharp rev (fun i => cut p (s.ins N f t (v i) - s.ins N f t (v' i))) (p*r) := by
  have a := g.quad (t := t) (rev := rev) hs p
  have b := (g.cubic (t := t) (rev := rev) h hs p).trans (.mul_right .rfl radius_small.bound)
  have c := (h'.cubic (t := t) (rev := rev) g hs p).trans
    (.mul (.mul_right .rfl radius_small.bound) .rfl)
  refine ((scale_open a 2).add (scale_open (b.add c) 3)).congr (.of_forall (funext fun i => ?_))
  simp only [Pi.add_apply, ins_eq, map_sub, LinearMap.sub_apply, sub_add_sub_cancel,
    map_add, map_smul, smul_sub]
  exact (add_sub_add_comm ..).symm

lemma insert_open (hs : Good s) (f : Flavor)
    (h : ∀ i : Family P, InsInput (v i)) (p : Hy ℝ) :
    OpenOp sharp rev (fun i => cut p (s.ins N f t (v i))) (ε*p) := by
  have g : Pack (f.mu N) (fun i => low f N (v i)) ε := fun i => Thin.of_input f (h i)
  simp only [ins_eq, map_add, map_smul]
  exact ((scale_open (g.quad hs p) 2).add
    (scale_open ((g.cubic g hs p).trans (.mul_right .rfl radius_small.bound)) 3)).trans
      (.of_ev_eq (.of_forall (mul_comm ..)))

end Adaptive
end

/-! ## A discounted norm argument -/

section
namespace Adaptive
open scoped Ultra.Grow

open Micro Ultra Set
open scoped FastInstances

variable {E : Hy Type} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]

def FitsRate (p : Family (Gauge E)) (T : Hy (Set ℝ)) (Y : Family (ℝ → E))
    (L A : Hy ℝ) :=
  ∀ t : Hy ℝ, Ev (t ∈ T) → GBound sharp.Bound p (Y t) (A * Real.exp (L*t))

variable {p : Family (Gauge E)} {T : Hy (Set ℝ)} {Y : Family (ℝ → E)}
  {L A : Hy ℝ}

private theorem almost_min {S : Set ℝ} (h : S.Nonempty) (e : ∀ a ∈ S, 1 ≤ a) :
    ∃ a ∈ S, ∀ b ∈ S, a ≤ 2*b := by
  obtain ⟨a,ha,g⟩ := exists_lt_of_csInf_lt h (lt_add_one (sInf S))
  exact ⟨a,ha,fun b hb => by linarith [csInf_le (show BddBelow S from ⟨1,e⟩) hb, e b hb]⟩

lemma peak (hp : EvValid p) (one : 1 ≲[sharp] A) (h : FitsRate p T Y L A) :
    ∃ a : Hy ℝ, Ev (1 ≤ a) ∧ FitsRate p T Y L a ∧
      ∀ b : Hy ℝ, 1 ≲[sharp] b → FitsRate p T Y L b → a ≲[sharp] b := by
  let S : Hy (Set ℝ) := {a | 1 ≤ a ∧ ∀ t ∈ T, p (Y t) (a * Real.exp (L*t))}
  have lift (b : Hy ℝ) (e : 1 ≲[sharp] b) (g : FitsRate p T Y L b) :
      ∃ d : Hy ℝ, Ev (d ∈ S) ∧ d ≲[sharp] b := by
    obtain ⟨c,hc,_,u⟩ := hp.uniform (· ∈ T) Y (fun t => b * Real.exp (L*t)) g
    refine ⟨max 1 (c*|b|), ?_, e.max (hc.mul_left (Budget.Bound.refl _).abs)⟩
    filter_upwards [hp, u] with _ v r
    refine ⟨le_max_left .., fun t ht => v.mono (r t ht) ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
  obtain ⟨d,u,_⟩ := lift A one h
  obtain ⟨a,g⟩ := ev_exists.mp (u.mono fun hd => almost_min ⟨d,hd⟩ (fun _ hb => hb.1))
  refine ⟨a, g.mono (fun r => r.1.1), ?_, fun b e f => ?_⟩
  · intro t ht
    exact ⟨_, filter_all _i => (¡g).1.2 t ¡ht, .rfl⟩
  · obtain ⟨w,hw,r⟩ := lift b e f
    exact (Budget.Bound.of_le (g.mono fun r => zero_le_one.trans r.1.1)
      (filter_all _i => (¡g).2 w ¡hw)).trans (.mul_left (.const _) r)

lemma absorb (hp : EvValid p) (one : 1 ≲[sharp] A) (h : FitsRate p T Y L A)
    {ρ : Hy ℝ} (small : ρ ≺[sharp] 1)
    (step : ∀ a b : Hy ℝ, Ev (1 ≤ a) → FitsRate p T Y L a →
        1 ≲[sharp] b → ρ*a ≲[sharp] b → FitsRate p T Y L b) :
    FitsRate p T Y L 1 := by
  obtain ⟨a,ha,fa,ea⟩ := peak hp one h
  have g : ρ*a ≲[sharp] 1 := by
    by_contra h
    have i : 1 ≲[sharp] ρ*a := by ugrow [h]
    have v := ea _ i (step a _ ha fa i .rfl)
    exact small (by ugrow [ha,v])
  exact step a _ ha fa .rfl g

end Adaptive
end

section
namespace Adaptive

open Micro Ultra Set MeasureTheory
open scoped FastInstances

variable {J : Type}

/-- Duhamel integrand for data preprocessed by C. -/
def link (C : Op J J) (A B : ℝ → Op J J) (τ t u : ℝ) :=
  prop B t u ∘ₗ (A u - B u) ∘ₗ prop A u τ ∘ₗ C

lemma unroll {A B : ℝ → Op J J} {D : Set ℝ} {S : Set J}
    (ha : FGenOn D S A) (hb : FGenOn D S B)
    (C : Op J J) {τ t : ℝ} (hτ : τ ∈ D) (ht : t ∈ D) (i : J × J) :
    IntervalIntegrable (fun u => vecOp (link C A B τ t u) i) volume τ t ∧
    vecOp (prop A t τ ∘ₗ C) i = vecOp (prop B t τ ∘ₗ C) i +
      ∫ u in τ..t, vecOp (link C A B τ t u) i := by
  have sc := (ha.prop_deriv hτ (C (unit i.2))).continuousOn
  have fc := (ha.cont_apply sc).sub (hb.cont_apply sc)
  have g := continuousOn_pi.mp (hb.transport_cont ht fc) i.1
  refine ⟨(g.mono (hb.interval.ordConnected.uIcc_subset hτ ht)).intervalIntegrable, ?_⟩
  rw [ha.perturb hb hτ ht, LinearMap.add_comp, map_add, Pi.add_apply]
  have e := hb.respond_eq hτ ht fc i.1
  rw [respond_def] at e
  exact congrArg (_ + ·) e

lemma clock_integrable (L τ t b : ℝ) :
    IntervalIntegrable (fun u => L * |b| * Real.exp (L*u)) volume τ t :=
  (continuous_const.mul (continuous_const.mul continuous_id').rexp).intervalIntegrable _ _

lemma clock_integral (L τ t b : ℝ) :
    ∫ u in τ..t, L * |b| * Real.exp (L*u) =
      |b| * Real.exp (L*t) - |b| * Real.exp (L*τ) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => |b| * Real.exp (L*u)) ?_ (clock_integrable ..)
  intro u _
  rw [mul_assoc, mul_left_comm L |b|, mul_comm L (Real.exp _)]
  simpa only [mul_one] using ((hasDerivAt_id' u).const_mul L).exp.const_mul |b|

variable {τ t L b : Hy ℝ}

lemma discount (l : Ev (0 ≤ L)) (e : Ev (τ ≤ t)) :
    (∫ u in τ..t, L * |b| * Real.exp (L*u)) ≲[sharp] b * Real.exp (L*t) := by
  simp only [clock_integral]
  exact .of_abs_le (filter_all _i => by
    have le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ¡e ¡l)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left le (abs_nonneg _)))]
    exact sub_le_self _ (by positivity))

variable [MaskTheory]
variable {P : Hy Type} {rev : Bool}
variable {A : Family (P → ℝ → Op J J)} {B : Hy (ℝ → Op J J)}
variable {C : Hy (Op J J)} {D : Hy (Set ℝ)} {S : Hy (Set J)}

lemma open_step (ha : Ev (∀ i, FGenOn D S (A i))) (hb : Ev (FGenOn D S B))
    (hτ : Ev (τ ∈ D)) (ht : Ev (t ∈ D))
    (l : Ev (0 ≤ L)) (e : Ev (τ ≤ t))
    (maps : Ev (∀ i, Maps 1 1 (prop (A i) t τ ∘ₗ C)))
    (base : OBd sharp 1 1 (prop B t τ ∘ₗ C) (b * Real.exp (L*t)))
    (cost : ∀ u : Hy ℝ, Ev (u ∈ Icc τ t) →
      OpenOp sharp rev (fun i => link C (A i) B τ t u) (L * b * Real.exp (L*u))) :
    OpenOp sharp rev (fun i => prop (A i) t τ ∘ₗ C) (b * Real.exp (L*t)) := by
  have k := Open.intervalIntegral (f := fun u i => vecOp (link C (A i) B τ t u))
    (fun u => L * |b| * Real.exp (L*u))
    (l.mono fun l _ _ => by positivity) (.of_forall (clock_integrable L τ t b))
    (filter_all _i => fun i j => (unroll ((¡ha) i) ¡hb C ¡hτ ¡ht j).1)
    (fun u g => (cost u (filter_all _i => uIcc_of_le ¡e ▸ ¡g)).1.trans
      (.of_abs_le (.of_forall (by intro; simp only [abs_mul, abs_abs, le_refl]))))
  exact ⟨((OpenOp.const base).1.add (k.trans (discount l e))).congr
    (filter_all _i => funext fun i => funext fun j =>
      (unroll ((¡ha) i) ¡hb C ¡hτ ¡ht j).2.symm), maps⟩

end Adaptive
end

/-! ## Box cleanup

To bound a family whose members are uniformly tiny, pay the size of
the box. Also yields a crude starting bound in the bootstrap.
-/

section
namespace Adaptive

open Micro Ultra Set
open scoped FastInstances

variable [Freq] {I : Type} [Fintype I]
local notation "N" => Freq.N
local notation "R" => radius N

def blowup (I : Type) : Hy ℝ := max 1 ((cap (I := I) N).ncard ^ 2 : ℝ)

omit [Fintype I] in
lemma blowup_one : 1 ≲[sharp] blowup I :=
  .of_le (.of_forall zero_le_one) (.of_forall (le_max_left ..))

lemma blowup_poly : blowup I ≲[poly] 1 := by
  unfold blowup
  apply (Budget.Bound.refl _).max
  fgrow [CT.card (I := I)]

variable {P : Hy Type} [Testable P] {rev : Bool} [MaskTheory]
variable {F : Family (P → FOp 3 I I)} {c : Hy ℝ}

lemma box_open (g : ∀ i : Family P, Ev (Box (cap N) (cap N) (F i)))
    (h : ∀ i : Family P, OBd sharp 1 1 (F i) c) :
    OpenOp sharp rev F (blowup I * c) := by
  refine ⟨?_, Testable.ev_all fun i => (h i).maps⟩
  let S : Hy (Finset (Port I)) := (finite_cap N).toFinset
  refine (Open.crude (A := c) (S ×ˢ S) ?_ ?_).trans (.mul ?_ .rfl)
  · refine Testable.ev_all fun i => ?_
    filter_upwards [g i] with _ e a ha
    simp only [S, Finset.mem_product, Finite.mem_toFinset] at ha
    by_cases b : a.1 ∈ cap N
    · exact e.1.mat_eq_zero _ (fun d => ha ⟨b,d⟩)
    · exact e.2.mat_eq_zero b _
  · intro i a
    have d := ((h i).ap_one (.of_ball (.of_forall (ball_unit 1 a.2)))).coord a.1
    simp only [Wt.one_apply, one_mul] at d
    exact d
  · refine .of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall ?_)
    intro
    simp only [blowup, S, Finset.card_product, Nat.cast_mul, sq,
      ncard_eq_toFinset_card _ (finite_cap N)]
    exact le_max_right ..

variable [Later]

lemma tiny_open (g : ∀ i : Family P, Ev (Box (cap N) (cap N) (F i)))
    (h : ∀ i : Family P, RBd poly.Little 1 1 (F i) 1) :
    OpenOp sharp rev F 1 := by
  have e := sharp_le.trans subpow_le_poly
  have l := blowup_one (I := I)
  refine (box_open (c := (blowup I)⁻¹) g ?_).trans (by fgrow [l])
  intro i
  obtain ⟨a,b,d⟩ := h i
  exact ⟨a,b,by fgrow [d, l, e, blowup_poly (I := I)]⟩

/-! ## Duhamel on a cluster -/

/-- A family of generators with an anchor, and an open insertion price
(per frequency) on the differences. -/
structure Team (rev : Bool) (T r : Hy ℝ)
    (A : Family (P → ℝ → FOp 3 I I)) (B : Hy (ℝ → FOp 3 I I)) : Prop where
  anchor : StableGen T B
  stable (i : Family P) : StableGen T (A i)
  cheap : r ≲[poly] 1
  gate {u : Hy ℝ} : Ev (u ∈ Icc 0 T) → ∀ q : Hy ℝ,
    OpenOp sharp rev (fun i => cut q (A i u - B u)) (q*r)

namespace Team
variable {A : Family (P → ℝ → FOp 3 I I)} {B : Hy (ℝ → FOp 3 I I)}
variable {T r τ t u p q L a b : Hy ℝ}

omit [Freq] [Later] [MaskTheory] [Fintype I] in
lemma shutter (p : Hy ℝ) :
    OBd sharp 1 1 (projOp (fball (I := I) p)) 1 :=
  .of_ball (.of_forall (bd_projOp ..))

omit [Later] [MaskTheory] [Fintype I] in
lemma box_prop {G : Hy (ℝ → FOp 3 I I)} (g : StableGen T G)
    (hu : Ev (u ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 u)) :
    Ev (Box (cap N) (cap N) (prop G u τ - 1)) :=
  filter_all _i => (¡g.gen).prop_sub_box (Icc_subset_Icc_right (¡hu).2 ¡hτ) ¡hu

variable (h : Team rev T r A B)
include h

omit [Later] [MaskTheory] [Testable P] [Fintype I] in
lemma box (hu : Ev (u ∈ Icc 0 T)) (i : Family P) :
    Ev (Box (cap N) (cap N) (A i u - B u)) :=
  filter_all _i => ((¡((h.stable i).gen)).box ¡hu).sub ((¡h.anchor.gen).box ¡hu)

omit [Testable P] [Fintype I] in
lemma poly_cost (hu : Ev (u ∈ Icc 0 T)) (i : Family P) :
    OBd poly 1 1 (A i u - B u) 1 :=
  ((((h.gate hu (3*N^2)).fix i).mono (sharp_le.trans subpow_le_poly)).trans
    (by fgrow [Freq.tame, h.cheap])).congr ((h.box hu i).mono fun g => g.1)

lemma improv (hu : Ev (u ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 u))
    (apart : BandsApart (fball (I := I) p) (fball (I := I) q)ᶜ)
    (g : OpenOp sharp rev (fun i => cut p (prop (A i) u τ)) a)
    (pay : q*r*a ≲[sharp] b) (base : 1 ≲[sharp] b) :
    OpenOp sharp rev (fun i => (A i u - B u) ∘ₗ cut p (prop (A i) u τ)) b := by
  have down := ((h.gate hu q).comp g).trans pay
  have up : OpenOp sharp rev
      (fun i => (A i u - B u) ∘ₗ projOp (fball q)ᶜ ∘ₗ cut p (prop (A i) u τ)) b := by
    refine (tiny_open ?_ ?_).trans base
    · intro i
      have clipped := CT.AcrossBox.box_sub (box_prop (h.stable i) hu hτ) apart
      exact filter_all _i => (¡(h.box hu i)).comp ¡clipped
    · intro i
      have d := (h.poly_cost hu i).comp_right (((h.stable i).prop hu hτ).bands.across apart)
      simp only [mul_one] at d
      exact d
  refine (down.add up).congr (.of_forall (funext fun i => LinearMap.ext fun x => ?_))
  let z := cut p (prop (A i) u τ) x
  change (A i u - B u) (projOp (fball q) z) +
    (A i u - B u) (projOp (fball q)ᶜ z) = (A i u - B u) z
  classical
  rw [← map_add]
  congr 1
  ext j
  simp only [Pi.add_apply, projOp_apply, mem_compl_iff]
  split_ifs <;> simp

omit [Later] in
lemma crude (hu : Ev (u ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 u)) (p : Hy ℝ) :
    OpenOp sharp rev (fun i => cut p (prop (A i) u τ)) (blowup I) := by
  have d : OBd sharp 1 1 (1 : Hy (FOp 3 I I)) 1 :=
    .of_ball (.of_forall Bd.id)
  have e := box_open (rev := rev) (F := fun i => prop (A i) u τ - 1)
    (fun i => box_prop (h.stable i) hu hτ)
    (fun i => ((h.stable i).prop hu hτ).l2.sub d)
  simp only [mul_one] at e
  have g : OpenOp sharp rev (fun i => prop (A i) u τ) (blowup I) :=
    (e.add (.const (d.trans blowup_one))).congr (.of_forall (funext fun _ => sub_add_cancel ..))
  have c := g.comp (.const (shutter p))
  simp only [mul_one] at c
  exact c

abbrev Bill (rev : Bool) (T L τ p : Hy ℝ) (A : Family (P → ℝ → FOp 3 I I)) (a : Hy ℝ) :=
  FitsRate (facOpGauge rev) (Icc τ T) (fun t i => cut p (prop (A i) t τ)) L a

omit [MaskTheory] [Testable P] [Freq] [Later] h in
lemma enlarged (l : Ev (1 ≤ L)) (e : Ev (0 ≤ t)) :
    a ≲[sharp] a * Real.exp (L*t) := by
  have g : Ev (1 ≤ Real.exp (L*t)) :=
    filter_all _i => Real.one_le_exp (mul_nonneg (zero_le_one.trans ¡l) ¡e)
  fgrow [g]

lemma step (hτ : Ev (τ ∈ Icc 0 T)) (l : Ev (1 ≤ L))
    (apart : BandsApart (fball (I := I) p) (fball (I := I) q)ᶜ)
    (g : Bill rev T L τ p A a)
    (base : 1 ≲[sharp] b) (pay : q*r*a ≲[sharp] L*b) :
    Bill rev T L τ p A b := by
  intro t ht
  have top : Ev (t ∈ Icc 0 T) :=
    filter_all _i => Icc_subset_Icc_left (¡hτ).1 ¡ht
  have floor : Ev (τ ∈ Icc 0 t) :=
    filter_all _i => ⟨(¡hτ).1,(¡ht).1⟩
  have maps := (OpenOp.iff.mpr (g t ht)).2
  have src := ((h.anchor.prop top floor).l2.comp (shutter p)).trans
    ((Budget.Bound.mul_left .rfl base).trans (enlarged l (top.mono fun e => e.1)))
  refine OpenOp.iff.mp (open_step (Testable.ev_all fun i => (h.stable i).gen)
    h.anchor.gen hτ top (l.mono (zero_le_one.trans ·)) (ht.mono fun e => e.1) maps src ?_)
  intro u hu
  have uv := filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡hu
  have uk : Ev (u ∈ Icc 0 t) := filter_all _i => Icc_subset_Icc_left (¡hτ).1 ¡hu
  have w := h.improv (filter_all _i => Icc_subset_Icc_left (¡hτ).1 ¡uv)
    (filter_all _i => ⟨(¡hτ).1,(¡hu).1⟩) apart (OpenOp.iff.mpr (g u uv))
    ((Budget.Bound.of_ev_eq (.of_forall (mul_assoc ..).symm)).trans (pay.mul .rfl))
    (Budget.Bound.trans (by fgrow [l,base]) (enlarged (a := L*b) l (uk.mono fun e => e.1)))
  exact ((OpenOp.const (h.anchor.prop top uk).l2).comp w).trans (.mul_left .rfl .rfl)

lemma carry (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t)) (l : Ev (1 ≤ L))
    (apart : BandsApart (fball (I := I) p) (fball (I := I) q)ᶜ)
    (small : q*r ≺[sharp] L) :
    OpenOp sharp rev (fun i => cut p (prop (A i) t τ)) (Real.exp L) := by
  have g : Bill rev T L τ p A 1 := by
    refine absorb (facOp_evValid rev) (blowup_one (I := I)) ?_
      (ρ := q*r/L) (by fgrow [small,l]) ?_
    · intro u e
      exact OpenOp.iff.mp ((h.crude
        (filter_all _i => Icc_subset_Icc_left (¡hτ).1 ¡e)
        (filter_all _i => ⟨(¡hτ).1,(¡e).1⟩) p).trans
          (enlarged l (filter_all _i => (¡hτ).1.trans (¡e).1)))
    · intro a b _ c d v
      exact h.step (filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡hτ)
        l apart c d (by fgrow [l,v])
  refine (OpenOp.iff.mpr (g t (filter_all _i => ⟨(¡hτ).2,(¡ht).2⟩))).trans
    (.mul_left .rfl (.of_le (.of_forall (Real.exp_pos _).le)
      (filter_all _i => Real.exp_le_exp.mpr (mul_le_of_le_one_right
        (zero_le_one.trans ¡l) ((¡ht).2.trans (¡h.anchor.time).2)))))

end Team

/-! ## Application to the low potential -/

variable [Engine] {X : Indices} {s : Hy (Sys I X)}
variable {d T : Hy ℝ} {r : Family (P → ℝ → FSeq 3 I)}
local notation "ε" => R/N

lemma team [EnergyAPI] [GateAPI] [GalAPI] (hs : Good s) (f : Flavor)
    (hd : Ev (1/2 ≤ d)) (hr : Ev (Cluster N R T d (range r)))
    (j : Family P) :
    Team rev T (ε/d)
      (fun i => s.gen N f (r i)) (s.gen N f (r j)) := by
  have a (i : Family P) := hr.mono fun g => g.admissible _ (mem_range_self i)
  refine ⟨hs.gen_stable f (a j), fun i => hs.gen_stable f (a i), ?_, ?_⟩
  · exact ((show ε/d ≲[sharp] 1 from by fgrow [hd, radius_small])).mono
      (sharp_le.trans subpow_le_poly)
  intro u hu q
  have b (i : Family P) := Thin.of_input f (insInput_of (a i) hu)
  simp only [Sys.gen, add_sub_add_left_eq_sub]
  refine delta (v := fun i => r i u) (v' := fun _ => r j u) hs f b (fun _ => b j) ?_ q
  intro i
  simp only [← map_sub]
  exact Thin.of_low f (.of_ball (filter_all _i =>
    (¡hr).near _ (mem_range_self i) _ (mem_range_self j) u ¡hu))

lemma run [EnergyAPI] [GateAPI] [GalAPI] (hs : Good s) (f : Flavor)
    (hd : Ev (1/2 ≤ d)) (hr : Ev (Cluster N R T d (range r)))
    {t τ p : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t))
    (hp : p ≲[sharp] d*N) :
    OpenOp sharp rev (fun i => cut p (prop (s.gen N f (r i)) t τ)) (Real.exp (R^2)) := by
  rcases Testable.cases' (ι := P) with inhabited | vacant
  · let q : Hy ℝ := Real.sqrt R * (d*N)
    have qpos : Ev (0 ≤ q) := filter_all _i =>
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans ¡hd)
        (zero_le_one.trans ¡big))
    have away : p ≺[sharp] q := by
      unfold q
      fgrow [hp, hd, big, radius_pos, radius_large]
    have hi : 1 ≺ₛ q := by
      unfold q
      fgrow [hd, Freq.large, radius_pos, radius_soft]
    exact (team hs f hd hr (Classical.choice inhabited)).carry ht hτ
      (radius_huge.one_lt.mono fun e => one_le_pow₀ e.le)
      (bandsApart_fball qpos away hi)
      (by unfold q; fgrow [big, hd, radius_large, radius_pos])
  · exact OpenOp.zero.congr (vacant.mono fun _ => funext fun i => isEmptyElim i)

end Adaptive
end

theorem makeOpen [Engine] [EnergyAPI] [GateAPI] [GalAPI] [MaskTheory] : OpenEnergyAPI where
  ins hs f _ _ hv p _ := Adaptive.insert_open hs f hv p
  prop_gen hs f _ _ hd _ hr _ _ ht hτ _ hp _ := Adaptive.run hs f hd hr ht hτ hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.Energy.makeOpen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy
