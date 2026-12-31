module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearFProp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensorDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Mean bounds on operator paths

We work with paths on an interval and their derivatives in every
coordinate, for all fixed inputs. Path bounds can be in Hilbert-Schmidt
norm (via `vecOp`) or operator norm. Includes conjugation of the path by
propagators. In particular `transmit` lets us treat covariance evolution
and extract Duhamel estimates by just a mean value theorem. See V.D3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open Ultra

section

variable {I J K : Type}
variable {T : Set ℝ} {S : Set I}

/-- Derivative of total operators, tested on any fixed input. -/
def OpDerivOn (T : Set ℝ) (C C' : ℝ → Op I J) : Prop :=
  ∀ x, PathDerivOn T (fun r => C r x) (fun r => C' r x)

namespace OpDerivOn

variable {C C' D D' : ℝ → Op I J}

theorem entry (h : OpDerivOn T C C') : EntryDerivOn T C C' :=
  fun j i => h (unit i) j

theorem vec (h : OpDerivOn T C C') :
    PathDerivOn T (fun r => vecOp (C r)) (fun r => vecOp (C' r)) :=
  fun p => h.entry p.1 p.2

theorem mono (h : OpDerivOn T C C') {T' : Set ℝ} (ht : T' ⊆ T) :
    OpDerivOn T' C C' :=
  fun x => (h x).mono ht

theorem congr (h : OpDerivOn T C C') (e : EqOn C D T) (e' : EqOn C' D' T) :
    OpDerivOn T D D' :=
  fun x => (h x).congr (fun _ ht => DFunLike.congr_fun (e ht) x)
    (fun _ ht => DFunLike.congr_fun (e' ht) x)

theorem congr_deriv (h : OpDerivOn T C C') (e : EqOn C' D' T) : OpDerivOn T C D' :=
  h.congr (fun _ _ => rfl) e

theorem const (T : Set ℝ) (C : Op I J) : OpDerivOn T (fun _ => C) 0 :=
  fun _ => PathDerivOn.const _ _

theorem add (h : OpDerivOn T C C') (g : OpDerivOn T D D') :
    OpDerivOn T (C + D) (C' + D') :=
  fun x => (h x).add (g x)

theorem sub (h : OpDerivOn T C C') (g : OpDerivOn T D D') :
    OpDerivOn T (C - D) (C' - D') :=
  fun x => (h x).sub (g x)

theorem neg (h : OpDerivOn T C C') : OpDerivOn T (-C) (-C') :=
  fun x => (h x).neg

theorem sub_const (h : OpDerivOn T C C') (D : Op I J) :
    OpDerivOn T (fun r => C r - D) C' := by
  have g := h.sub (const T D)
  rw [sub_zero] at g
  exact g

theorem of_dop (h : ∀ t ∈ T, OpDiffAt C t) : OpDerivOn T C (dop C) :=
  fun x j t ht => ((h t ht).hasOpDerivAt x j).hasDerivWithinAt

private theorem apply_entry {x x' : Traj I} (h : EntryDerivOn T C C')
    (g : PathDerivOn T x x') (hs : S.Finite)
    (ha : ∀ r ∈ T, InSupp S (C r) ∨ Supported S (x r))
    (hb : ∀ r ∈ T, InSupp S (C' r) ∨ Supported S (x r))
    (hc : ∀ r ∈ T, InSupp S (C r) ∨ Supported S (x' r)) :
    PathDerivOn T (fun r => C r (x r))
      (fun r => C' r (x r) + C r (x' r)) := by
  let := hs.fintype
  intro j r hr
  dsimp only
  rw [Pi.add_apply, apply_eq_sum (hb _ hr), apply_eq_sum (hc _ hr),
    ← Finset.sum_add_distrib]
  refine HasDerivWithinAt.congr (f := fun v => ∑ i : S, mat (C v) j i * x v i) ?_
    (fun v hv => apply_eq_sum (ha v hv) j) (apply_eq_sum (ha r hr) j)
  exact HasDerivWithinAt.fun_sum fun _ _ => (h _ _ _ hr).mul (g _ _ hr)

theorem of_entry (h : EntryDerivOn T C C') (hs : S.Finite)
    (ha : ∀ r ∈ T, InSupp S (C r)) (hb : ∀ r ∈ T, InSupp S (C' r)) :
    OpDerivOn T C C' := by
  intro x
  refine (apply_entry h (PathDerivOn.const T x) hs (fun _ hr => .inl (ha _ hr))
    (fun _ hr => .inl (hb _ hr)) (fun _ hr => .inl (ha _ hr))).congr_deriv ?_
  intro r _
  simp only [Pi.zero_apply, map_zero, add_zero]

theorem adjoint (h : OpDerivOn T C C') {U : Set J} (hu : U.Finite)
    (ha : ∀ r ∈ T, OutSupp U (C r)) (hb : ∀ r ∈ T, OutSupp U (C' r)) :
    OpDerivOn T (fun r => adj (C r)) (fun r => adj (C' r)) := by
  refine of_entry ?_ hu (fun _ hr => (ha _ hr).adjoint) (fun _ hr => (hb _ hr).adjoint)
  intro i j r hr
  simp only [mat_adj]
  exact (h.entry j i r hr).star

theorem comp {L L' : ℝ → Op K I} (h : OpDerivOn T C C')
    (g : OpDerivOn T L L') (hs : S.Finite)
    (ha : ∀ r ∈ T, OutSupp S (L r)) (hb : ∀ r ∈ T, OutSupp S (L' r)) :
    OpDerivOn T (fun r => C r ∘ₗ L r)
      (fun r => C' r ∘ₗ L r + C r ∘ₗ L' r) :=
  fun x => apply_entry h.entry (g x) hs (fun _ hr => .inr ((ha _ hr).write _))
    (fun _ hr => .inr ((ha _ hr).write _)) (fun _ hr => .inr ((hb _ hr).write _))

end OpDerivOn

/-! ## Covariance transport -/

/-- Evolve rows by A and columns by B. -/
def transmit (A : ℝ → Op J J) (B : ℝ → Op I I) (t s : ℝ) (C : Op I J) : Op I J :=
  prop A t s ∘ₗ C ∘ₗ adj (prop B t s)

/-- Left-plus-right infinitesimal action. -/
def twistBoth (A : Op J J) (B : Op I I) : Op I J →ₗ[ℂ] Op I J where
  toFun C := A ∘ₗ C + C ∘ₗ adj B
  map_add' C D := by rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm]
  map_smul' a C := by rw [LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply, smul_add]

private theorem adjoint_id : adj (LinearMap.id : Op I I) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [adj_apply, LinearMap.id_apply, LinearMap.id_apply, pair_unit_left]

variable {A : ℝ → Op J J} {B : ℝ → Op I I}
variable {C C' : ℝ → Op I J} {t : ℝ} {U : Set J}

theorem transmit_self (C : Op I J) :
    transmit A B t t C = C := by
  rw [transmit, prop_self, prop_self, adjoint_id]
  rfl

private theorem comp_diff_adj {P P' : ℝ → Op I I}
    (h : OpDerivOn T C C') (g : OpDerivOn T P P')
    (hs : S.Finite) (hp : ∀ r ∈ T, Box S S (P r - LinearMap.id))
    (hp' : ∀ r ∈ T, Box S S (P' r)) :
    OpDerivOn T (fun r => C r ∘ₗ adj (P r))
      (fun r => C' r ∘ₗ adj (P r) + C r ∘ₗ adj (P' r)) := by
  have ht := h.comp ((g.sub_const LinearMap.id).adjoint hs (fun _ hr => (hp _ hr).out)
    (fun _ hr => (hp' _ hr).out)) hs (fun _ hr => (hp _ hr).adjoint.out)
    (fun _ hr => (hp' _ hr).adjoint.out)
  refine (ht.add h).congr (fun r _ => ?_) (fun r _ => ?_) <;>
    rw [Pi.add_apply, adj_sub, adjoint_id, LinearMap.comp_sub, LinearMap.comp_id]
  · exact sub_add_cancel _ _
  · rw [add_right_comm, sub_add_cancel]

namespace FGenOn

theorem deriv_right (hb : FGenOn T S B) (ht : t ∈ T) (h : OpDerivOn T C C') :
    OpDerivOn T (fun r => C r ∘ₗ adj (prop B t r))
      (fun r => (C' r - C r ∘ₗ adj (B r)) ∘ₗ adj (prop B t r)) := by
  have g : OpDerivOn T (fun r => prop B t r) (fun r => -(prop B t r ∘ₗ B r)) :=
    hb.prop_deriv_start ht
  have hs (r) (hr : r ∈ T) : Box S S (-(prop B t r ∘ₗ B r)) :=
    Box.neg ⟨(hb.box hr).inp.comp _, OutSupp.of_write fun x =>
      hb.prop_supported hr ht ((hb.box hr).out.write x)⟩
  refine (comp_diff_adj h g hb.finite (fun _ hr => hb.prop_sub_box hr ht) hs).congr_deriv ?_
  intro r hr
  dsimp only
  have hn (P : Op I I) : adj (-P) = -adj P := map_neg adjLin P
  rw [hn, adj_comp_of_finSupp, LinearMap.sub_comp, LinearMap.comp_neg,
    sub_eq_add_neg, LinearMap.comp_assoc]
  exact fun i => ((hb.box hr).out.write _).finSupp hb.finite

theorem deriv_left (ha : FGenOn T U A) (ht : t ∈ T) (h : OpDerivOn T C C') :
    OpDerivOn T (fun r => prop A t r ∘ₗ C r)
      (fun r => prop A t r ∘ₗ (C' r - A r ∘ₗ C r)) :=
  fun x => ha.transport_deriv ht (h x)

/-- Intertwining evolution derivatives. No box required of the path. -/
theorem transmit_deriv (ha : FGenOn T U A) (hb : FGenOn T S B)
    (ht : t ∈ T) (h : OpDerivOn T C C') :
    OpDerivOn T (fun r => transmit A B t r (C r))
      (fun r => transmit A B t r (C' r - twistBoth (A r) (B r) (C r))) := by
  refine (ha.deriv_left ht (hb.deriv_right ht h)).congr_deriv (fun r _ => ?_)
  show prop A t r ∘ₗ _ = prop A t r ∘ₗ (_ - (_ + _)) ∘ₗ _
  rw [add_comm (A r ∘ₗ C r), ← sub_sub]
  rfl

variable {s : ℝ}

theorem transmit_box (ha : FGenOn T U A) (hb : FGenOn T S B)
    (hs : s ∈ T) (ht : t ∈ T) {D : Op I J} (hd : Box S U D) :
    Box S U (transmit A B t s D) := by
  have g := (hd.comp (hb.prop_sub_box hs ht).adjoint).add hd
  rw [adj_sub, adjoint_id, LinearMap.comp_sub, LinearMap.comp_id,
    sub_add_cancel] at g
  exact ⟨g.inp.comp _, OutSupp.of_write fun x =>
    ha.prop_supported hs ht (g.out.write x)⟩

/-- Homogeneous solution of covariance evolution. -/
theorem transmitted_deriv (ha : FGenOn T U A) (hb : FGenOn T S B)
    (hs : s ∈ T) (D : Op I J) :
    OpDerivOn T (fun t => transmit A B t s D)
      (fun t => twistBoth (A t) (B t) (transmit A B t s D)) := by
  have h : OpDerivOn T (fun t => prop A t s ∘ₗ D)
      (fun t => A t ∘ₗ prop A t s ∘ₗ D) :=
    fun x => ha.prop_deriv hs (D x)
  have g : OpDerivOn T (fun t => prop B t s) (fun t => B t ∘ₗ prop B t s) :=
    hb.prop_deriv hs
  have hbox t (ht : t ∈ T) : Box S S (B t ∘ₗ prop B t s) := by
    have hp := ((hb.box ht).comp (hb.prop_sub_box hs ht)).add (hb.box ht)
    rwa [LinearMap.comp_sub, LinearMap.comp_id, sub_add_cancel] at hp
  refine (comp_diff_adj h g hb.finite (fun _ ht => hb.prop_sub_box hs ht) hbox).congr_deriv ?_
  intro t ht
  dsimp only
  have hp i : FinSupp (prop B t s (unit i)) := by
    have h₁ := (((hb.prop_sub_writes hs ht).write (unit i)).finSupp hb.finite).add (.unit i)
    rwa [LinearMap.sub_apply, LinearMap.id_apply, sub_add_cancel] at h₁
  rw [adj_comp_of_finSupp hp]
  rfl

end FGenOn

/-! ## Path bounds -/

theorem PathDerivOn.bound_clock {x x' : Traj I} {w : Wt I} {s c : ℝ}
    {u u' : ℝ → ℝ} (h : PathDerivOn T x x') (hT : IsPreconnected T)
    (hs : s ∈ T) (ht : t ∈ T) (hc : 0 ≤ c)
    (hu : ∀ r ∈ T, HasDerivWithinAt u (u' r) T r)
    (g : ∀ r ∈ T, Ball w (x' r) (c * u' r)) :
    Ball w (x t - x s) (c * |u t - u s|) := by
  suffices goal : ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      Ball w (x t - x s) (c * |u t - u s|) by
    rcases le_total s t with hle|hle
    · exact goal _ hs _ ht hle
    · rw [abs_sub_comm, ← neg_sub]
      exact (goal _ ht _ hs hle).neg
  intro a ha b hb hab
  refine Ball.of_dual_re fun y hy hw => ?_
  let f := fun r => c * u r - (pair y (x r)).re
  let f' := fun r => c * u' r - (pair y (x' r)).re
  have hd (r) (hr : r ∈ T) : HasDerivWithinAt f (f' r) T r := by
    have hp : HasDerivWithinAt (fun r => pair y (x r)) (pair y (x' r)) T r := by
      simp only [hy.pair_eq_sum_left]
      exact HasDerivWithinAt.fun_sum fun i _ => (h i r hr).const_mul _
    exact ((hu r hr).const_mul _).sub
      (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r hp)
  have hmono : MonotoneOn f T := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') hT.convex
      (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).mono interior_subset) ?_
    intro r hr
    refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
    simpa only [one_mul] using hw.pair_le (g _ (interior_subset hr))
  rw [pair_sub_right, Complex.sub_re]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hc)
  rw [mul_sub]
  have hp := hmono ha hb hab
  dsimp only [f] at hp
  linarith only [hp]

end

/-- The real variable `u` has nonnegative derivative `u'`. -/
structure Tick (T : Set ℝ) (u u' : ℝ → ℝ) : Prop where
  deriv : ∀ r ∈ T, HasDerivWithinAt u (u' r) T r
  nonneg : ∀ r ∈ T, 0 ≤ u' r

theorem Tick.id (T : Set ℝ) : Tick T (fun r => r) (fun _ => 1) :=
  ⟨fun _ _ => hasDerivWithinAt_id _ _, fun _ _ => zero_le_one⟩

/-! ## Budgeted path bounds -/

variable {I J : Hy Type} {w : Family (Wt I)} {z : Family (Wt J)}
variable {T : Hy (Set ℝ)} {s t c : Hy ℝ}
variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b]
include rel

variable {u u' : Hy (ℝ → ℝ)}

theorem RBall.meanClock {x x' : Family (Traj I)} (h : Ev (PathDerivOn T x x'))
    (hT : Ev (IsPreconnected T)) (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hu : Ev (Tick T u u'))
    (g : ∀ r : Hy ℝ, Ev (r ∈ T) → RBall R w (x' r) (c * u' r)) :
    RBall R w (x t - x s) (c * |u t - u s|) := by
  obtain ⟨d, hd, hd0, hder⟩ :=
    (wg_evValid w).uniform (fun r => r ∈ T) x' (fun r => c * u' r) g
  refine ⟨d * |c| * |u t - u s|, ?_, GRel.mul_left (GRel.scale hd c) (.refl _)⟩
  filter_upwards [h, hT, hs, ht, hu, hd0, hder] with i h hT hs ht hu hd0 hh
  refine h.bound_clock hT hs ht (mul_nonneg hd0.le (abs_nonneg c)) hu.deriv
    (fun r hr => ?_)
  have hw : Ball w (x' r) (d * |c * u' r|) := hh _ hr
  rwa [abs_mul, abs_of_nonneg (hu.nonneg r hr), ← mul_assoc] at hw

theorem RBall.mean {x x' : Family (Traj I)} (h : Ev (PathDerivOn T x x'))
    (hT : Ev (IsPreconnected T)) (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (g : ∀ r : Hy ℝ, Ev (r ∈ T) → RBall R w (x' r) c) :
    RBall R w (x t - x s) (c * |t - s|) :=
  RBall.meanClock h hT hs ht (.of_forall (Tick.id _))
    (fun r hr => by simpa only [mul_one] using g r hr)

theorem RBd.meanClock {C C' : Family (ℝ → Op I J)} (h : Ev (OpDerivOn T C C'))
    (hT : Ev (IsPreconnected T)) (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hu : Ev (Tick T u u'))
    (g : ∀ r : Hy ℝ, Ev (r ∈ T) → RBd R w z (C' r) (c * u' r)) :
    RBd R w z (C t - C s) (c * |u t - u s|) :=
  RBd.of_ap_one fun x hx => RBall.meanClock (h.mono (fun hi => hi x))
    hT hs ht hu (fun _ hr => (g _ hr).ap_one hx)

theorem RBd.mean {C C' : Family (ℝ → Op I J)} (h : Ev (OpDerivOn T C C'))
    (hT : Ev (IsPreconnected T)) (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (g : ∀ r : Hy ℝ, Ev (r ∈ T) → RBd R w z (C' r) c) :
    RBd R w z (C t - C s) (c * |t - s|) :=
  RBd.of_ap_one fun x hx => RBall.mean (h.mono (fun hi => hi x))
    hT hs ht (fun _ hr => (g _ hr).ap_one hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
