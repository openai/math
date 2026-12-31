module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Axial transactions: metric expansion

Profile calculus for ink coefficients and analytic asymptotics.
We transfer the Penrose metric expansion (given in terms of
germ variables) to the rack, including the full asymptotic series.
This file also treats volume density and inverse.

Also: momentum accuracy, bench expansion and the flat comparison algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Rack.InkTac

section
open ZoomCalc
open scoped Matrix
open Oven Place Family

variable [FrameTheory] {F : Family} {T : Type}

namespace Rack

/-- Ink coefficient (empty token mask). -/
def Shade (R : Rack F T) (f : F.Gas) : Prop := R.ink ∅ f

namespace Shade
variable {R : Rack F T} {f g : F.Gas}

theorem good (a : R.Shade f) : R.Good .base f := .of_ink a
theorem same (a : R.Shade f) : R.Base f f := .same a.good
theorem err (a : R.Shade f) : F.Err 0 f := R.cost a

theorem zero : R.Shade 0 := R.zero
theorem cplx (z : ℂ) : R.Shade (F.cplx z) := R.cplx _
theorem tau : R.Shade F.tau := R.tau

theorem congr (a : R.Shade f) (e : F.Agree f g) : R.Shade g := R.congr a e

theorem neg (a : R.Shade f) : R.Shade (-f) := R.neg a
theorem add (a : R.Shade f) (b : R.Shade g) : R.Shade (f+g) := R.add a b
theorem sub (a : R.Shade f) (b : R.Shade g) : R.Shade (f-g) := sub_eq_add_neg f g ▸ a.add b.neg

theorem one : R.Shade 1 := by
  exact (cplx 1).congr (Area.of_all fun _ _ _ _ => map_one KC.complex)

theorem act (a : R.Shade f) {i} (h : R.ink i g) : R.ink i (f*g) := by
  simpa only [Set.empty_union] using R.mul a h (by simp)

theorem mul (a : R.Shade f) (b : R.Shade g) : R.Shade (f*g) := a.act b

theorem pow (a : R.Shade f) (n : ℕ) : R.Shade (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul a

theorem sum {ι : Type*} (s : Finset ι) {f : ι → F.Gas}
    (h : ∀ j ∈ s, R.Shade (f j)) :
    R.Shade (fun z i x => ∑ j ∈ s, f j z i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j _ hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

end Shade

end Rack

abbrev Family.Mist (F : Family) := ∀ z : Zoom, F.Case z → Pnt → K

namespace Rack

def Pale (R : Rack F T) (f : F.Mist) := R.Shade (fun z i x => f z i x)

namespace Pale
variable {R : Rack F T} {f g : F.Mist}

theorem shade (a : R.Pale f) : R.Shade (fun z i x => f z i x) := a

theorem zero : R.Pale 0 :=
  Shade.zero.congr (Area.of_all fun _ _ _ _ => KC.ofK_zero.symm)

theorem one : R.Pale 1 :=
  Shade.one.congr (Area.of_all fun _ _ _ _ => KC.ofK_one.symm)

theorem neg (a : R.Pale f) : R.Pale (-f) :=
  a.shade.neg.congr (Area.of_all fun _ _ _ _ => (KC.ofK_neg _).symm)

theorem add (a : R.Pale f) (b : R.Pale g) : R.Pale (f+g) :=
  (a.shade.add b.shade).congr (Area.of_all fun _ _ _ _ => (KC.ofK_add ..).symm)

theorem sub (a : R.Pale f) (b : R.Pale g) : R.Pale (f-g) := sub_eq_add_neg f g ▸ a.add b.neg

theorem mul (a : R.Pale f) (b : R.Pale g) : R.Pale (f*g) :=
  (a.shade.mul b.shade).congr (Area.of_all fun _ _ _ _ => (KC.ofK_mul ..).symm)

theorem real (r : ℝ) : R.Pale fun _ _ _ => K.real r :=
  (Shade.cplx r).congr (Area.of_all fun _ _ _ _ => KC.complex_ofReal _)

theorem tau : R.Pale fun _ i _ => (F.scene i).τ := R.tau

theorem pow (a : R.Pale f) (n : ℕ) : R.Pale (f^n) :=
  (a.shade.pow _).congr (Area.of_all fun _ _ _ _ => (KC.ofK_pow ..).symm)

open MvPolynomial

theorem eval {σ : Type*} {y : ∀ z : Zoom, F.Case z → Pnt → σ → K}
    (h : ∀ j, R.Pale fun z i x => y z i x j) (p : MvPolynomial σ ℝ) :
    R.Pale fun z i x => aeval (y z i x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [aeval_C]; exact real _
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ j a => simp only [map_mul, aeval_X]; exact a.mul (h j)

theorem recipe {σ ρ : Type*} {y : ∀ z : Zoom, F.Case z → Pnt → σ → K}
    {w : ∀ z : Zoom, F.Case z → Pnt → ρ → K}
    (h : ∀ j, R.Pale fun z i x => y z i x j) (k : ∀ j, R.Pale fun z i x => w z i x j)
    (p : MvPolynomial σ (MvPolynomial ρ ℝ)) :
    R.Pale fun z i x => MvPolynomial.eval (y z i x)
      (MvPolynomial.map (aeval (w z i x)).toRingHom p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [map_C, eval_C]; exact eval k r
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ j a => simp only [map_mul, map_X, eval_X]; exact a.mul (h j)

end Pale

/-- The primitive ink of scene geometry. No mention of the offset
parameter (not needed for launching). -/
structure Canvas (R : Rack F T) : Prop where
  germ (j) : R.Pale fun _ i _ => (F.scene i).germ j
  window (j) : R.Pale fun _ _ x => x j

/-! ## Matrix expansion -/

variable {R : Rack F T}

namespace Base

theorem prod {ι : Type*} (s : Finset ι) {f g : ι → F.Gas}
    (h : ∀ j, R.Base (f j) (g j)) :
    R.Base (fun z i x => ∏ j ∈ s, f j z i x) (fun z i x => ∏ j ∈ s, g j z i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Diff.one
  | @insert j _ hj ih => simp only [Finset.prod_insert hj]; exact (h j).act ih

theorem int (n : ℤ) : R.Base (fun _ _ _ => n) (fun _ _ _ => n) :=
  have a : F.Agree (F.cplx n) (fun _ _ _ => n) :=
    Area.of_all fun _ _ _ _ => map_intCast KC.complex _
  (Diff.cplx n).congr a a

end Base

namespace BaseM
variable {a b : F.Breeze}

theorem det (h : R.BaseM a b) :
    R.Base (fun z i x => (a z i x).det) (fun z i x => (b z i x).det) := by
  simp only [Matrix.det_apply']
  refine Diff.sum _ fun σ =>
    (Base.int _).act (Base.prod _ fun j => h (σ j) j)

theorem adj (h : R.BaseM a b) :
    R.BaseM (fun z i x => (a z i x).adjugate) (fun z i x => (b z i x).adjugate) := by
  intro j k
  simp only [Matrix.adjugate_apply]
  refine det fun r c => ?_
  rcases eq_or_ne r k with rfl|e
  · simp only [Matrix.updateRow_self]
    rcases eq_or_ne c j with rfl|e
    · simp only [Pi.single_eq_same]; exact .one
    · simp only [Pi.single_eq_of_ne e]; exact .zero
  · simp only [Matrix.updateRow_ne e]; exact h r c

end BaseM
end Rack

open Place.Glass

omit [FrameTheory] in
section

variable {A B : Type} [CommRing A] [CommRing B]

theorem map_plane (f : A →+* B) (j k) :
    f (plane j k) = plane j k := by
  have h : f (-1) = -1 := by simp
  fin_cases j <;> fin_cases k <;> first | exact map_zero f | exact map_one f | exact h

theorem det_plane : (plane : SW.Mat A).det = -1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  -- First three terms zero
  change _ * (0 : A) * _ + _ * (0 : A) * _ + _ * (0 : A) * _ + (-1)^3 * (-1) * _ = _
  simp only [mul_zero, zero_mul, zero_add]
  rw [Matrix.det_fin_three]
  change (-1)^3 * (-1) *
    (0*0*0 - 0*1*0 - 1*0*0 + 1*1*(-1) + 0*0*0 - 0*0*(-1)) = (-1 : A)
  ring

theorem plane_mulVec (v : SW.Vec A) :
    plane *ᵥ v = ![-v 3, v 1, v 2, -v 0] := by
  ext i
  change ∑ j, plane i j * v j = _
  rw [Fin.sum_univ_four]
  fin_cases i
  · change 0* _ + 0* _ + 0* _ + (-1)* _ = -v 3
    simp
  · change 0* _ + 1* _ + 0* _ + 0* _ = v 1
    simp
  · change 0* _ + 0* _ + 1* _ + 0* _ = v 2
    simp
  · change (-1)* _ + 0* _ + 0* _ + 0* _ = -v 0
    simp

theorem plane_mul : (plane : SW.Mat A) * plane = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, plane_mulVec, plane_mulVec]
  ext i
  fin_cases i <;> first | rfl | exact neg_neg _

theorem inv_plane : (plane : SW.Mat A)⁻¹ = plane := Matrix.inv_eq_left_inv plane_mul

theorem plane_symm : (plane : SW.Mat A).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end

namespace Family

variable (F)
def flat : F.Breeze := fun _ _ _ => plane
def g : F.Breeze := fun _ i => (F.scene i).bg
def u : F.Breeze := fun z i x => (F.g z i x)⁻¹
def μ : F.Gas := fun _ i x => (F.scene i).vol x
def Λ : F.Gas := fun _ i _ => (F.scene i).Λ
def t (N : ℕ) : F.Gas := fun _ i _ => (F.scene i).t N

theorem t_eq (N : ℕ) : F.t N = F.tau ^ (5*N) :=
  funext fun _ => funext fun _ => funext fun _ => KC.ofK_pow ..

theorem t_ne (N : ℕ) {z : Zoom} (i : F.Case z) (x) : F.t N z i x ≠ 0 := by
  rw [t_eq]
  exact pow_ne_zero _ (F.sound i).tau.ofK.ne_zero

theorem symm : F.Area fun z i x => (F.g z i x).IsSymm :=
  .of_all fun _ i x hx => ((F.sound i).symm x hx).map _

end Family

namespace Rack
variable {R : Rack F T}

theorem flat : R.BaseM F.flat F.flat := by
  intro j k
  have e : F.Agree (F.cplx (plane j k)) (fun z i x => F.flat z i x j k) :=
    Area.of_all fun _ _ _ _ => map_plane KC.complex j k
  exact (Diff.cplx _).congr e e

namespace BaseM
variable {a : F.Breeze}

theorem volSq (h : R.BaseM a F.flat) :
    R.Base (fun z i x => -(a z i x).det) 1 :=
  h.det.neg.congr Joint.refl
    (Area.of_all fun _ _ _ _ => show -plane.det = 1 by rw [det_plane, neg_neg])

theorem unit (h : R.BaseM a F.flat) :
    F.Area fun z i x => IsUnit (a z i x).det :=
  h.volSq.unit_cost.mp fun _ _ _ p => (neg_ne_zero.mp p.ne_zero).isUnit

theorem inv [ArcTheory] (h : R.BaseM a F.flat) :
    R.BaseM (fun z i x => (a z i x)⁻¹) F.flat := by
  suffices R.BaseM (fun z i x => (a z i x)⁻¹)
      (fun z i x => (F.flat z i x)⁻¹) from
    this.congr Joint.refl (Area.of_all fun _ _ _ _ => inv_plane)
  have p : R.Base (fun z i x => (a z i x).det⁻¹) (fun z i x => (F.flat z i x).det⁻¹) :=
    h.volSq.reciprocal.neg.congr
      (Area.of_all fun _ _ _ _ => show -(-_)⁻¹ = _ by rw [inv_neg, neg_neg])
      (Area.of_all fun _ _ _ _ => show -1 = plane.det⁻¹ by rw [det_plane, inv_neg, inv_one])
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact fun _ _ => p.act (h.adj ..)

end BaseM

/-! ## Asymptotic series

A profile has a given power series if it has ink coefficients and
the price estimate to each order.
-/

open Finset

theorem Shade.finsum {ι : Type*} (s : Finset ι) {f : ι → F.Gas}
    (h : ∀ j ∈ s, R.Shade (f j)) : R.Shade (∑ j ∈ s, f j) :=
  (Shade.sum s h).congr (Area.of_all fun _ _ _ _ => by simp only [Finset.sum_apply])

private theorem err_sum {ι : Type*} (s : Finset ι) {q} {f : ι → F.Gas}
    (h : ∀ j ∈ s, F.Err q (f j)) : F.Err q (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert j s hj ih =>
      rw [sum_insert hj]
      exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))

def approx (c : ℕ → F.Gas) (n : ℕ) := ∑ k ∈ range n, F.tau ^ k * c k

theorem approx_shade {c : ℕ → F.Gas} (h : ∀ k, R.Shade (c k)) (n : ℕ) :
    R.Shade (approx c n) :=
  .finsum _ fun k _ => (Shade.tau.pow _).mul (h k)

theorem approx_succ (c : ℕ → F.Gas) (n : ℕ) :
    approx c (n+1) = F.tau * approx (fun k => c (k+1)) n + c 0 := by
  unfold approx
  rw [sum_range_succ', pow_zero, one_mul, mul_sum]
  simp only [pow_succ', mul_assoc]

structure Develops (R : Rack F T) (f : F.Gas) (c : ℕ → F.Gas) : Prop where
  coeff (k) : R.Shade (c k)
  error (n) : F.Err (F.digits n) (f - approx c n)

namespace Develops
variable {f g : F.Gas} {c d : ℕ → F.Gas}

theorem zero : R.Develops 0 0 where
  coeff _ := Shade.zero
  error _ := by simp only [approx, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]; exact Err.zero

theorem add (h : R.Develops f c) (k : R.Develops g d) : R.Develops (f+g) (c+d) where
  coeff j := (h.coeff j).add (k.coeff j)
  error n := by
    simp only [approx, Pi.add_apply, mul_add, sum_add_distrib]
    rw [← sub_add_sub_comm]
    exact (h.error n).add (k.error n)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → F.Gas} {c : ι → ℕ → F.Gas}
    (h : ∀ j, R.Develops (f j) (c j)) :
    R.Develops (∑ j ∈ s, f j) (fun k => ∑ j ∈ s, c j k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert j s hj ih => simp only [sum_insert hj]; exact (h j).add ih

theorem good (h : R.Develops f c) : R.Good .base f :=
  ⟨approx c R.cut,approx_shade h.coeff _,by rw [pow_zero, one_mul]; exact h.error _⟩

theorem leading (h : R.Develops f c) : R.Base f (c 0) := by
  refine ⟨(h.coeff 0).good, approx (fun k => c (k+1)) R.cut, approx_shade (fun k => h.coeff (k+1)) _, ?_⟩
  have p := h.error (R.cut + 1)
  rw [approx_succ, add_comm _ (c 0), ← sub_sub] at p
  rw [pow_one]
  exact p.digits (Nat.le_succ _)

private theorem tau_inv_err : F.Err (-F.step) F.tau⁻¹ :=
  .of_holds (Area.of_all fun z i x _ => Hol.const ((F.tau z i x)⁻¹)) <|
    Area.of_all fun _ i _ _ => (F.sound i).tau.ofK.low.inv

theorem pop (h : R.Develops f c) (e : c 0 = 0) :
    R.Develops (F.tau⁻¹ * f) (fun k => c (k+1)) where
  coeff _ := h.coeff _
  error n := by
    have p := tau_inv_err.mul (h.error (n+1))
    have q : F.tau⁻¹ * F.tau = 1 :=
      funext fun _ => funext fun i => funext fun _ => inv_mul_cancel₀ (F.sound i).tau.ofK.ne_zero
    rw [digits, succ_nsmul', neg_add_cancel_left, approx_succ, e, add_zero, mul_sub,
      ← mul_assoc, q, one_mul] at p
    exact p

theorem shift (h : R.Develops f c) (m : ℕ) (e : ∀ k < m, c k = 0) :
    R.Develops ((F.tau^m)⁻¹ * f) (fun k => c (m+k)) := by
  induction m with
  | zero => simpa only [pow_zero, inv_one, one_mul, zero_add]
  | succ m ih =>
      have p := ih fun k hk => e k (Nat.lt_succ_of_lt hk)
      rw [pow_succ, mul_inv_rev, mul_assoc]
      simp only [show ∀ k, m+1+k = m+(k+1) from by omega]
      exact p.pop (e (m+0) (by omega))

private theorem term (hs : R.Shade f) (n : ℕ) : F.Err (F.digits n) (F.tau^n * f) :=
  mul_comm f (F.tau^n) ▸ hs.err.act (tau_err.pow _)

/-- A finite series. -/
theorem finite (m : ℕ) (h : ∀ k, R.Shade (c k)) (e : ∀ k, m ≤ k → c k = 0) :
    R.Develops (approx c m) c where
  coeff := h
  error n := by
    unfold approx
    rcases le_total n m with hm | hm
    · rw [← sum_sdiff_eq_sub (range_mono hm)]
      refine err_sum _ fun k hk => ((term (h k) k).digits ?_)
      exact not_lt.mp (fun l => (mem_sdiff.mp hk).2 (mem_range.mpr l))
    · rw [sum_subset (range_mono hm) ?_, sub_self]
      · exact .zero
      · intro k _ hk
        rw [e k (not_lt.mp fun l => hk (mem_range.mpr l)), mul_zero]

private abbrev Tri := ℕ × ℕ × ℕ
private abbrev wt (r : Tri) := r.1 + r.2.1 + r.2.2

private abbrev cube (n : ℕ) := range n ×ˢ range n ×ˢ range n

private theorem low_terms (n : ℕ) (a : Tri → F.Gas) :
    approx (fun k => ∑ r ∈ Song.triples k, a r) n =
    ∑ r ∈ cube n with wt r < n, F.tau^wt r * a r := by
  let S := (cube n).filter (wt · < n)
  have h : ∀ r ∈ S, wt r ∈ range n := fun r hr => mem_range.mpr (mem_filter.mp hr).2
  change _ = ∑ r ∈ S, _
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun k hk => ?_
  have u : k < n := mem_range.mp hk
  rw [mul_sum]
  have e : Song.triples k = S.filter (wt · = k) := by
    ext
    simp only [Song.triples, Song.cube, S, cube, wt, mem_filter, mem_product, mem_range]
    omega
  rw [e]
  exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]

private theorem high_terms (n : ℕ) {a : Tri → F.Gas} (h : ∀ r, R.Shade (a r)) :
    F.Err (F.digits n) ((∑ r ∈ cube n, F.tau^wt r * a r) -
      approx (fun k => ∑ r ∈ Song.triples k, a r) n) := by
  rw [low_terms, ← sum_sdiff_eq_sub (filter_subset _ _)]
  refine err_sum _ fun r hr => (term (h r) _).digits ?_
  obtain ⟨hr,hk⟩ := mem_sdiff.mp hr
  exact not_lt.mp (fun e => hk (mem_filter.mpr ⟨hr,e⟩))

private theorem cube_sum (c d e : ℕ → F.Gas) (n : ℕ) :
    ∑ r ∈ cube n, F.tau^wt r * (d r.2.1 * (c r.1 * e r.2.2)) =
    approx d n * (approx c n * approx e n) := by
  rw [mul_left_comm (approx d n)]
  simp only [cube, sum_product, wt, pow_add, approx]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

private theorem error_mul {f g u v : F.Gas} {q : F.Fee}
    (a : F.Err 0 f) (b : F.Err 0 v)
    (h : F.Err q (f-u)) (k : F.Err q (g-v)) : F.Err q (f*g-u*v) := by
  rw [show f*g-u*v = f*(g-v)+v*(f-u) by ring]
  exact (a.act k).add (b.act h)

/-- Triple product in the order used by `Song.eik`. -/
theorem triple {w : F.Gas} {e : ℕ → F.Gas}
    (a : R.Develops f c) (b : R.Develops g d) (p : R.Develops w e) :
    R.Develops (g * (f * w)) (fun k =>
      ∑ r ∈ Song.triples k, d r.2.1 * (c r.1 * e r.2.2)) := by
  have s (r : Tri) := (b.coeff r.2.1).mul ((a.coeff r.1).mul (p.coeff r.2.2))
  refine ⟨fun _ => Shade.finsum _ (fun r _ => s r), fun n => ?_⟩
  have z := high_terms n s
  rw [cube_sum] at z
  have aw := (approx_shade p.coeff n).err
  have r := error_mul b.good.cost ((approx_shade a.coeff n).err.act aw)
    (b.error n) (error_mul a.good.cost aw (a.error n) (p.error n))
  simpa only [sub_add_sub_cancel] using r.add z

end Develops

end Rack

/-! ## Applying the germ expansion -/

namespace Family

open MvPolynomial Place.Glass

/-- Metric expansion coefficients from the curvature pattern. -/
def pigment (F : Family) (P : Pattern) (n : ℕ) : F.Breeze :=
  fun _ i x => Matrix.of fun j k => eval (Scene.xs x) (P.specialize (F.scene i).germ n j k)

theorem pigment_zero (P : Pattern) : F.pigment P 0 = F.flat := by
  funext z i x
  ext j k : 1
  change KC.ofK (eval _ (map _ (P.term 0 j k))) = plane j k
  rw [P.flat, map_plane, map_plane]
  exact map_plane (algebraMap K KC) j k

end Family

namespace Rack.Canvas
open Place.Glass
variable {R : Rack F T}

theorem xs (a : R.Canvas) (j) : R.Pale (fun _ _ x => Scene.xs x j) := by
  fin_cases j
  · exact a.window 1
  · exact a.window 2

theorem pigment (a : R.Canvas) (P : Pattern) (n : ℕ) (j k) :
    R.Shade (fun z i x => F.pigment P n z i x j k) :=
  Pale.recipe a.xs a.germ (P.term n j k)

theorem develop (a : R.Canvas) {m : ∀ z : Zoom, F.Case z → Pnt → SW.Mat K}
    {y : F.Breeze} (w : F.WarmM y)
    (e : F.EqM y (fun z i x => (m z i x).map KC.ofK))
    {P : Pattern} (h : ∀ (z : Zoom) i, (F.scene i).Fits P (m z i))
    (j k) :
    R.Develops (fun z i x => y z i x j k)
      (fun n z i x => F.pigment P n z i x j k) := by
  refine ⟨fun n => a.pigment P n j k, fun n => ?_⟩
  have ap := approx_shade (fun r => a.pigment P r j k) n
  refine ⟨Area.pair (w j k) ap.err.warm fun _ _ _ => Hol.sub, (n:ℝ)*10000, ?_⟩
  refine Ev.mp e fun z i he x hx => ?_
  have p := (h z i n x hx j k).ofK
  simp only [approx, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
    Family.pigment, Matrix.of_apply, Family.tau, he x hx, Matrix.map_apply]
  rw [KC.ofK_sub, KC.ofK_sum] at p
  simp only [KC.ofK_mul,KC.ofK_pow] at p
  refine p.mono ?_
  simp only [digits, Family.step, Pi.smul_apply, nsmul_eq_mul, Family.d, Family.w]
  exact le_of_eq (by ring)

theorem metric (a : R.Canvas) : R.BaseM F.g F.flat := by
  have w : F.WarmM F.g :=
    fun j k => Area.of_all fun _ i x hx _ p q =>
      (Hol.apply (Hol.apply ((F.sound i).hol x hx) j) k p q).ofK
  intro j k
  have v := (a.develop (m:=fun _ i => (F.scene i).g) w Joint.refl
    (fun _ i => (F.sound i).fits) j k).leading
  simpa only [pigment_zero] using v

theorem cometric [ArcTheory] (a : R.Canvas) : R.BaseM F.u F.flat :=
  a.metric.inv

theorem inverse (a : R.Canvas) :
    F.Area (fun z i x => F.g z i x * F.u z i x = 1) :=
  a.metric.unit.mp fun _ _ _ => Matrix.mul_nonsing_inv _

theorem volume [ElemTheory] (a : R.Canvas) : R.Base F.μ 1 :=
  Diff.sqrt (a.metric.volSq.congr
    (Area.of_all fun _ _ _ _ => by
      simp only [KC.ofK_neg]
      exact congrArg Neg.neg (RingHom.map_det (algebraMap K KC) _).symm)
    Joint.refl)

end Rack.Canvas

omit [FrameTheory] in
theorem inv_ofK [Zoom] (g : SW.Mat K) : (g.map KC.ofK)⁻¹ = g⁻¹.map KC.ofK := by
  let f := algebraMap K KC
  change (f.mapMatrix g)⁻¹ = f.mapMatrix (g⁻¹)
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    ← f.map_det, ← map_inv₀, ← f.map_adjugate]
  ext j k : 1
  exact (map_mul f _ _).symm

theorem Family.u_eq {z : Zoom} (i : F.Case z) (x) :
    F.u z i x = ((F.scene i).g x)⁻¹.map KC.ofK :=
  inv_ofK _

namespace Rack
variable {R : Rack F T}

theorem Canvas.series [ArcTheory] (a : R.Canvas) (j k) :
    R.Develops (fun z i x => F.u z i x j k)
      (fun n z i x => F.pigment FrameTheory.copattern n z i x j k) :=
  a.develop (m:=fun _ i x => ((F.scene i).g x)⁻¹)
    a.cometric.left.regular.warm (Area.of_all fun _ _ _ _ => Family.u_eq ..)
    (fun _ i => (F.sound i).cofits) j k

theorem tau_power {n : ℕ} (p : 0 < n) : R.Base (F.tau^n) 0 := by
  simpa only [zero_pow p.ne'] using Diff.tau (R:=R) |>.pow n

theorem t {N : ℕ} (hN : 0 < N) : R.Base (F.t N) 0 := by
  rw [F.t_eq]
  exact tau_power (by omega)

theorem Canvas.lambda (a : R.Canvas) : R.Base F.Λ 0 := by
  have p := (tau_power (n:=20) (by decide)).act (a.germ none).shade.same
  rw [zero_mul] at p
  refine p.congr (Area.of_all fun z i x _ => ?_) Joint.refl
  simp only [Pi.mul_apply, Pi.pow_apply, Family.tau, Family.Λ,
    (F.sound i).cosmo, KC.ofK_mul, KC.ofK_pow]

theorem ν : R.Base (fun _ i _ => ((F.scene i).ν : KC)) 0 := by
  refine (tau_power (n:=3) (by decide)).congr (Area.of_all fun z i x _ => ?_) Joint.refl
  simp only [Pi.pow_apply, Family.tau, (F.sound i).shift, KC.ofK_pow]

end Rack

/-! ## Chirp and momentum

The null correction at a rail will need **more** precision than
a mere expansion of the phase gradient: the normalized null defect
divided by t should still have zero leading term. We use the cometric
series, the eikonal polynomial identities and orthogonality of
the shear to the plane propagation vector.
-/

namespace Rail

variable [Zoom] (l : Rail)

-- Plane data in complex notation

def X : KC := l.x
def Z : KC := l.z
def W : KC := l.weight
def C : KC := EE.half * (l.Z ^ 2 + l.X ^ 2)
def P : SW.Vec KC := ![1, -l.Z, -l.X, l.C]
def Kvec : SW.Vec KC := ![-l.C, -l.Z, -l.X, -1]

omit [FrameTheory] in
section

theorem C_eq : l.C = l.cost := by
  have h : (EE.half : KC) = 2⁻¹ := by simp [EE.half, map_ofNat]
  simp only [C, Z, X, cost, KC.ofK_div, KC.ofK_add, KC.ofK_pow, h]
  simp [div_eq_mul_inv, mul_comm]

theorem mom_eq (j : Fin 4) : KC.ofK (Song.mom l.x l.z j) = l.P j := by
  have e : Song.mom l.x l.z 3 = l.cost := by
    change algebraMap ℝ K (1/2) * _ = _
    rw [map_div₀, map_one, map_ofNat]
    unfold cost
    ring
  fin_cases j
  · exact KC.ofK_one
  · exact KC.ofK_neg _
  · exact KC.ofK_neg _
  · exact (congrArg KC.ofK e).trans l.C_eq.symm

theorem plane_p : plane *ᵥ l.P = l.Kvec := by
  rw [plane_mulVec]
  rfl

theorem shear_k : (KC.ofK ∘ l.shear) ⬝ᵥ l.Kvec = 0 := by
  rw [dotProduct, Fin.sum_univ_four]
  change (l.shearA : KC) * (-l.C) + KC.ofK 0 * _ + (l.shearX : KC) * (-l.X) +
    KC.ofK (-l.cost * l.shearA - l.x * l.shearX) * (-1) = 0
  rw [C_eq, X, KC.ofK_sub, KC.ofK_mul, KC.ofK_neg, KC.ofK_mul, KC.ofK_zero]
  ring

end
end Rail

/-- A rail over each scene. -/
structure Route (F : Family) (N : ℕ) where
  rail : ∀ z : Zoom, F.Case z → Rail
  valid {z : Zoom} (i : F.Case z) : (rail z i).Valid (F.scene i) N
  pos : 0 < N

namespace Route

variable {N : ℕ} (l : Route F N)

def w : F.Gas := fun z i _ => (l.rail z i).W
def refP : F.Rod := fun z i _ => (l.rail z i).P
def main : F.Rod := fun z i x => l.w z i x • l.refP z i x
def shear : F.Rod := fun z i _ => KC.ofK ∘ (l.rail z i).shear

theorem w_ne {z : Zoom} (i : F.Case z) x : l.w z i x ≠ 0 :=
  (l.valid i).low.ofK.ne_zero

open MvPolynomial Place.Song

def cov : F.Rod :=
  fun z i x => let r := l.rail z i
               KC.ofK ∘ Song.cov (10*N) (F.scene i).τ r.x r.z r.curve (Scene.xs x)

def note (k : ℕ) : F.Rod :=
  if k ≤ 10*N then
    fun z i x => let r := l.rail z i
                 KC.ofK ∘ eval (Scene.xs x) ∘ pitch r.x r.z r.curve k
  else 0

theorem note_zero : l.note 0 = l.refP := by
  funext z i x j
  simp only [note, Nat.zero_le, ite_true, Function.comp_apply, pitch, eval_C]
  exact (l.rail z i).mom_eq j

omit [FrameTheory] in
private theorem grad_total [Zoom] (m : ℕ) (τ : K) (P : Line K) (j : Fin 4) :
    Song.grad (total m τ P) j =
      ∑ k ∈ Finset.Icc 1 m, τ^k • Song.grad (P k) j := by
  fin_cases j <;> simp [Song.grad, total]

theorem cov_approx (j) :
    (fun z i x => l.cov z i x j) =
    Rack.approx (fun k z i x => l.note k z i x j) (10*N+1) := by
  have hs : Finset.range (10*N+1) = insert 0 (Finset.Icc 1 (10*N)) := by
    ext
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Rack.approx, hs, Finset.sum_insert (by simp), pow_zero, one_mul]
  funext z i x
  simp only [cov, Song.cov, Function.comp_apply, Pi.add_apply, grad_total, map_sum,
    KC.ofK_add, KC.ofK_sum, Rail.mom_eq, note_zero, Finset.sum_apply, Pi.mul_apply,
    Pi.pow_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_)
  obtain ⟨kp,kle⟩ := Finset.mem_Icc.mp hk
  simp only [note, ite_eq_left kle, Function.comp_apply, pitch, ite_eq_right (by omega : k ≠ 0)]
  rw [Algebra.smul_def, map_mul, KC.ofK_mul, MvPolynomial.algebraMap_eq, eval_C,
    KC.ofK_pow]
  rfl

def defect : F.Gas := fun z i x => SW.sq (F.u z i x) (l.cov z i x)

def defectCoeff (n : ℕ) : F.Gas := fun z i x =>
  ∑ r ∈ Song.triples n,
    l.note r.2.1 z i x ⬝ᵥ
      (F.pigment FrameTheory.copattern r.1 z i x *ᵥ l.note r.2.2 z i x)

theorem defectCoeff_low {n} (hn : n ≤ 10*N) : l.defectCoeff n = 0 := by
  funext z i x
  have e := congrArg (fun p => KC.ofK (eval (Scene.xs x) p)) ((l.valid i).null hn)
  simp only [eik, map_sum, KC.ofK_sum, map_zero, KC.ofK_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro r hr
  have hr' := (Finset.mem_filter.mp hr).2
  have h₁ : r.2.1 ≤ 10*N := by omega
  have h₂ : r.2.2 ≤ 10*N := by omega
  simp only [note, ite_eq_left h₁, ite_eq_left h₂, dotProduct, Matrix.mulVec, Function.comp_apply,
    map_sum, map_mul, KC.ofK_sum, KC.ofK_mul]
  rfl

end Route

namespace Family

abbrev Signal (F : Family) := ∀ z : Zoom, F.Case z → Freq

def chord (p : F.Signal) : F.Rod := fun z i x => KC.ofK ∘ p z i x

/-- Momentum on normalized scale. -/
def normalized (F : Family) (N : ℕ) (p : F.Signal) : F.Rod :=
  fun z i x => F.t N z i x • chord p z i x

end Family

namespace Route

variable {N : ℕ} (l : Route F N)

def p : F.Signal := fun z i => (l.rail z i).p
def bar : F.Rod := F.normalized N l.p

theorem bar_eq : F.EqV l.bar
    (fun z i x => l.w z i x • l.cov z i x + F.t N z i x • l.shear z i x) := by
  refine Area.of_all fun z i x hx => ?_
  funext j
  change F.t N z i x * KC.ofK ((l.rail z i).p x j) = _ * _ + _ * _
  rw [(l.valid i).formula hx]
  simp only [Rail.formula, Pi.add_apply, Pi.smul_apply, smul_eq_mul, KC.ofK_add,
    KC.ofK_mul, KC.ofK_inv]
  change F.t N z i x * ((F.t N z i x)⁻¹ * _ * _ + _) = _
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (F.t_ne N i x), one_mul]
  rfl

end Route

namespace Rack
variable {N : ℕ}

/-- All the one-rail parameters belong to ink. -/
structure Mounted (R : Rack F T) (l : Route F N) : Prop extends Canvas R where
  knows (k) : R.Pale fun z i _ => (l.rail z i).knows (F.scene i) N k

namespace Mounted
variable {R : Rack F T} {l : Route F N}

theorem x (a : R.Mounted l) : R.Pale fun z i _ => (l.rail z i).x := a.knows .x
theorem z (a : R.Mounted l) : R.Pale fun z i _ => (l.rail z i).z := a.knows .z
theorem cost (a : R.Mounted l) : R.Pale fun z i _ => (l.rail z i).cost := by
  simp only [Rail.cost, div_eq_mul_inv]
  have h : R.Pale fun _ _ _ => 2⁻¹ := by
    simpa only [map_inv₀, map_ofNat] using Pale.real (R:=R) 2⁻¹
  exact ((a.z.pow 2).add (a.x.pow 2)).mul h

theorem X (a : R.Mounted l) : R.Shade fun z i _ => (l.rail z i).X := a.x.shade
theorem Z (a : R.Mounted l) : R.Shade fun z i _ => (l.rail z i).Z := a.z.shade
theorem w (a : R.Mounted l) : R.Shade l.w := (a.knows .weight).shade

theorem iw (a : R.Mounted l) : R.Shade l.w⁻¹ :=
  (a.knows .invWeight).shade.congr (Area.of_all fun _ _ _ _ => KC.ofK_inv _)

theorem refP (a : R.Mounted l) (j) : R.Shade fun z i x => l.refP z i x j := by
  fin_cases j
  · exact Shade.one
  · exact a.Z.neg
  · exact a.X.neg
  · exact a.cost.shade.congr (Area.of_all fun _ _ _ _ => (Rail.C_eq _).symm)

theorem shear (a : R.Mounted l) : R.BaseV l.shear l.shear := by
  intro j
  suffices R.Pale (fun z i _ => (l.rail z i).shear j) from this.shade.same
  fin_cases j
  · exact a.knows .shearA
  · exact Pale.zero
  · exact a.knows .shearX
  · exact (a.cost.neg.mul (a.knows .shearA)).sub (a.x.mul (a.knows .shearX))

open MvPolynomial Place.Song Place.Glass

private def pattern (k : ℕ) : XS (MvPolynomial Multi ℝ) :=
  ∑ v ∈ (Finsupp.finite_of_degree_le (Song.cap k)).toFinset, monomial v (MvPolynomial.X v)

omit [FrameTheory] in
private theorem pattern_map [Zoom] (k : ℕ) (p : XS K) (hp : p.totalDegree ≤ Song.cap k) :
    map (aeval (fun v => p.coeff v)).toRingHom (pattern k) = p := by
  ext v
  rw [coeff_map, pattern, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split
  · exact aeval_X _ _
  · rw [map_zero]
    symm
    by_contra h
    exact ‹¬_› ((le_totalDegree (mem_support_iff.mpr h)).trans hp)

omit [FrameTheory] in
private theorem grad_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : XS A) (j) :
    map f (Song.grad p j) = Song.grad (map f p) j := by
  fin_cases j
  · exact map_zero (map f)
  · exact map_zero (map f)
  · exact pderiv_map.symm
  · exact pderiv_map.symm

private theorem note (a : R.Mounted l) (k : ℕ) (j) :
    R.Shade fun z i x => l.note k z i x j := by
  rcases eq_or_ne k 0 with rfl|hk
  · rw [Route.note_zero]; exact a.refP j
  by_cases h : k ≤ 10*N
  · simp only [Route.note, ite_eq_left h, Function.comp_apply, pitch, ite_eq_right hk]
    have kp : 1 ≤ k := by omega
    have hp (v : Multi) : R.Pale fun z i _ => ((l.rail z i).curve k).coeff v := by
      simpa only [Rail.knows, ite_eq_left (And.intro kp h)] using a.knows (.curve k v)
    refine (Pale.recipe a.toCanvas.xs hp (Song.grad (pattern k) j)).shade.congr ?_
    refine Area.of_all fun z i x _ => ?_
    -- Push grad through
    have hm := pattern_map k _ ((l.valid i).degree kp h)
    simp only [grad_map, hm]
  · simp only [Route.note, ite_eq_right h]
    exact Shade.zero

private theorem notes (a : R.Mounted l) (j) :
    R.Develops (fun z i x => l.cov z i x j) (fun k z i x => l.note k z i x j) := by
  rw [l.cov_approx j]
  refine Develops.finite _ (fun k => a.note k j) ?_
  intro k hk
  simp only [Route.note, ite_eq_right (by omega : ¬ k ≤ 10*N)]
  rfl

theorem cov (a : R.Mounted l) : R.BaseV l.cov l.refP := by
  intro j
  simpa only [Route.note_zero] using (a.notes j).leading

theorem bar (a : R.Mounted l) : R.BaseV l.bar l.main := by
  have p : R.BaseV
      (fun z i x => l.w z i x • l.cov z i x + F.t N z i x • l.shear z i x)
      (fun z i x => l.w z i x • l.refP z i x + (0 : KC) • l.shear z i x) := by
    ink [a.w.same,a.cov,t (R:=R) l.pos,a.shear]
  simp only [zero_smul, add_zero] at p
  exact p.congr l.bar_eq.symm Joint.refl

variable [ArcTheory]

private theorem defectDev (a : R.Mounted l) : R.Develops l.defect l.defectCoeff := by
  have p := Develops.sum Finset.univ fun j => Develops.sum Finset.univ fun k =>
    Develops.triple (a.toCanvas.series j k) (a.notes j) (a.notes k)
  convert p using 1
  · funext z i x
    simp only [Route.defect, SW.sq, dotProduct, Matrix.mulVec, Finset.sum_apply,
      Pi.mul_apply, Finset.mul_sum]
  · funext n z i x
    simp only [Route.defectCoeff, dotProduct, Matrix.mulVec, Finset.sum_apply,
      Pi.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem defect_scale (a : R.Mounted l) :
    R.Base ((F.t N)⁻¹ * l.defect) 0 := by
  have p := (a.defectDev.shift (5*N) (fun _ _ => l.defectCoeff_low (by omega))).leading
  rw [F.t_eq]
  simpa only [l.defectCoeff_low (show 5*N+0 ≤ 10*N by omega)] using p

/-- The scaled null defect of the full covector has zero leading term. -/
theorem scaled (a : R.Mounted l) :
    R.Base (fun z i x => (F.t N z i x)⁻¹ * SW.sq (F.u z i x) (l.bar z i x)) 0 := by
  let combine {A : Type} [CommRing A] (t w : A) (u : SW.Mat A) (c s : SW.Vec A) (d : A) :=
    w*w*d + w*(s ⬝ᵥ (u *ᵥ c) + c ⬝ᵥ (u *ᵥ s)) + t * SW.sq u s
  have h : R.Base
      (fun z i x => combine (F.t N z i x) (l.w z i x) (F.u z i x)
        (l.cov z i x) (l.shear z i x) ((F.t N z i x)⁻¹ * l.defect z i x))
      (fun z i x => combine 0 (l.w z i x) (F.flat z i x)
        (l.refP z i x) (l.shear z i x) 0) := by
    have d : R.Base (fun z i x => (F.t N z i x)⁻¹ * l.defect z i x) 0 := a.defect_scale
    ink [d,a.w.same,a.toCanvas.cometric,a.cov,a.shear,t (R:=R) l.pos]
  refine h.congr (l.bar_eq.mp fun z i x e => ?_) (Area.of_all fun z i x _ => ?_)
  · simp only [combine, Route.defect, SW.sq, e,
      Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [F.t_ne N i x]
    ring
  · have v : (l.rail z i).P ᵥ* plane = (l.rail z i).Kvec := by
      rw [← plane_symm.eq, Matrix.vecMul_transpose]
      exact Rail.plane_p _
    simp only [combine, Route.refP, Family.flat, Route.shear, Rail.plane_p,
      Rail.shear_k, Pi.zero_apply]
    rw [Matrix.dotProduct_mulVec, v, dotProduct_comm, Rail.shear_k]
    simp

end Mounted
end Rack
end

/-!
# Axial transactions: bench geometry and flat comparison identities

The probe is adapted to each leg. It is built from `Bench`, using a
metric corrected to put the leg exactly on shell. We need the full
expansion of the bench, and also an identity for testing the symbol
with the uncorrected metric.

The reference plane data below are at exactly the flat metric.
-/

open ZoomCalc
open scoped Matrix
open Oven Place Family

open Place.Glass

/-! ## Flat reference -/

section
variable {A : Type} [CommRing A]

theorem axis_axis : (axis : SW.Vec A) ⬝ᵥ axis = 1 := by simp [axis]

open SW.Rosen

theorem gauge_eq (a : A) : gauge a = a • axis := by
  funext j
  fin_cases j <;> simp [gauge, vec, axis]

theorem metric_one : metric (1 : Mat2 A) = plane := by
  ext j k; fin_cases j <;> fin_cases k <;> rfl

theorem co_one (v : Vec2 A) (j : Fin 2) :
    co 1 1 v j = vec 0 (Pi.single j 1) (v j) := by
  have e : (1 : Mat2 A)ᵀ j = Pi.single j 1 := by
    funext k; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [co, e, Matrix.one_mulVec, single_dotProduct, one_mul]

end

namespace Rail
open SW.Rosen
variable [Zoom] (l : Rail)

def v : Vec2 KC := ![-l.Z, -l.X]
def screen := co 1 1 l.v
def H := SW.pols l.screen

theorem mom_eq_smul (a : KC) : mom 1 l.v a = a • l.P := by
  have e : omega 1 l.v = l.C := by simp [omega, dotProduct, Fin.sum_univ_two, v, C, sq]
  rw [mom, e]; rfl

theorem setup : SW.Setup plane plane l.P axis :=
  ⟨plane_symm, plane_mul, by simp [P, axis]⟩

theorem P_null : SW.sq plane l.P = 0 := by
  rw [SW.sq, plane_p]
  simp [dotProduct, Fin.sum_univ_four, P, Kvec, C, EE.half]
  ring

theorem screen_pair (i j : Fin 2) :
    l.screen i ⬝ᵥ (plane *ᵥ l.screen j) = if i = j then 1 else 0 := by
  rw [plane_mulVec]
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_four, screen, co_one, vec]

variable [SW.Theory]

theorem frame : SW.Frame plane l.P axis l.H := by
  apply SW.Theory.frame_pols l.setup l.P_null
  have h := SW.Theory.coframe_rosen
    (Γ := 1) (G := 1) (pol := 1) (by simp [Matrix.IsSymm]) (by simp) (by simp)
    (one_mul 1) l.v
  simpa only [metric_one, mom_eq_smul, gauge_eq, one_smul, screen] using h

end Rail

section
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

theorem map_axis : f ∘ axis = axis := by
  funext j; simp [axis, Pi.single_apply, apply_ite f]

theorem map_pairing (u : SW.Mat A) (p q : SW.Vec A) :
    f (p ⬝ᵥ (u *ᵥ q)) = (f ∘ p) ⬝ᵥ (u.map f *ᵥ (f ∘ q)) := by
  simp [Matrix.mulVec, dotProduct]

theorem map_sq (u : SW.Mat A) (p : SW.Vec A) :
    f (SW.sq u p) = SW.sq (u.map f) (f ∘ p) :=
  map_pairing ..

theorem map_pols (s : Fin 2 → SW.Vec A) (i : Fin 2) :
    (SW.pols s i).map f = SW.pols (fun j => f ∘ s j) i := by
  ext j k; unfold SW.pols; split <;> simp [EE.sym, Matrix.vecMulVec]

theorem vec_map_smul (c : A) (p : SW.Vec A) :
    f ∘ (c • p) = f c • (f ∘ p) := by funext j; simp

end

namespace Oven.Bench
variable [Zoom] (b : Bench)

theorem model :
    b.complexU = b.g⁻¹.map KC.ofK - SW.sq (b.g⁻¹.map KC.ofK) b.complexQ •
      Matrix.vecMulVec axis axis := by
  unfold complexQ KC.ofK; rw [← map_sq, ← map_axis (algebraMap K KC)]
  ext j k : 1; simp [complexU, u, Matrix.vecMulVec]

theorem k_eq : KC.ofK ∘ b.k = b.complexU *ᵥ b.complexQ := by
  funext j
  simp [k, Matrix.mulVec, dotProduct, KC.ofK_sum, complexU, complexQ]

theorem Q_eq (t : KC) (ht : t ≠ 0) :
    b.complexQ = (t * ↑(b.p 0))⁻¹ • t • (KC.ofK ∘ b.p) := by
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht, mul_one]
  funext j; simp [complexQ, q]

theorem scale (hb : b.Setup) (t : KC) :
    t • (KC.ofK ∘ b.p) = (t * ↑(b.p 0)) • b.complexQ := by
  rw [b.Q_eq 1 one_ne_zero, one_mul, one_smul]
  have hn : (b.p 0 : KC) ≠ 0 := by
    intro e
    have h := hb.rules.gauge
    rw [b.Q_eq 1 one_ne_zero, e] at h
    simp at h
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]

end Oven.Bench

/-! ## Expansion of the bench -/

section
variable [FrameTheory] {F : Family} {T : Type} {R : Rack F T} {N : ℕ}

namespace Route
variable (l : Route F N)

def bench (z : Zoom) (i : F.Case z) (x : Pnt) : Bench :=
  (F.scene i).bench (l.p z i) x

def bar0 : F.Gas := fun z i x => l.bar z i x 0
def q : F.Rod := fun z i x => (l.bench z i x).complexQ
def u : F.Breeze := fun z i x => (l.bench z i x).complexU
def g : F.Breeze := fun z i x => (l.u z i x)⁻¹
def k : F.Rod := fun z i x => KC.ofK ∘ (l.bench z i x).k
def Kref : F.Rod := fun z i _ => (l.rail z i).Kvec
def screen (j : Fin 2) : F.Rod := fun z i _ => (l.rail z i).screen j

def h (z : Zoom) (i : F.Case z) (x : Pnt) := (l.bench z i x).h
def H (z : Zoom) (i : F.Case z) (_ : Pnt) := (l.rail z i).H

theorem setup : F.Area fun z i x => (l.bench z i x).Setup :=
  Area.of_all fun _ i => (l.valid i).setup

end Route

theorem Family.Agree.refl {f : F.Gas} : F.Agree f f := Area.of_all fun _ _ _ _ => rfl

namespace Rack.Mounted
variable [ArcTheory] {l : Route F N}

theorem q (a : R.Mounted l) : R.BaseV l.q l.refP := by
  have b : R.Base l.bar0 l.w := (a.bar 0).congr .refl (Area.of_all fun z i x _ =>
    show l.w z i x * 1 = _ from mul_one _)
  have c : R.Base l.bar0⁻¹ l.w⁻¹ :=
    b.inv_of a.iw.good (Area.of_all fun z i x _ => mul_inv_cancel₀ (l.w_ne i x))
  intro j
  refine (c.act (a.bar j)).congr ?_ ?_
  · exact Area.of_all fun z i x _ =>
      congrFun ((l.bench z i x).Q_eq _ (F.t_ne N i x)).symm j
  · exact Area.of_all fun z i x _ => inv_mul_cancel_left₀ (l.w_ne i x) _

theorem u (a : R.Mounted l) : R.BaseM l.u F.flat := by
  have b : R.BaseM
      (fun z i x => F.u z i x - SW.sq (F.u z i x) (l.q z i x) • Matrix.vecMulVec axis axis)
      (fun z i x =>
        F.flat z i x - SW.sq (F.flat z i x) (l.refP z i x) • Matrix.vecMulVec axis axis) := by
    ink [a.cometric, a.q, axis_base (R := R)]
  refine b.congr ?_ ?_
  · refine Area.of_all fun z i x _ => ?_
    dsimp only
    rw [F.u_eq]
    exact (l.bench z i x).model.symm
  · refine Area.of_all fun z i x _ => ?_
    simp [Family.flat, Route.refP, Rail.P_null]

theorem g (a : R.Mounted l) : R.BaseM l.g F.flat := a.u.inv

theorem k (a : R.Mounted l) : R.BaseV l.k l.Kref := by
  have b : R.BaseV (fun z i x => l.u z i x *ᵥ l.q z i x)
      (fun z i x => F.flat z i x *ᵥ l.refP z i x) := by ink [a.u, a.q]
  exact b.congr (Area.of_all fun z i x _ => (l.bench z i x).k_eq.symm)
    (Area.of_all fun z i _ _ => (l.rail z i).plane_p)

private theorem ik (a : R.Mounted l) :
    R.Base (fun z i x => (l.k z i x 3)⁻¹) (-1) :=
  (a.k 3).inv_of (Diff.one.neg.left) (Area.of_all fun _ _ _ _ =>
    show (-1:KC) * -1 = 1 by simp)

omit [ArcTheory] in
private theorem unit (j : Fin 4) :
    R.BaseV (fun _ _ _ => Pi.single j 1) (fun _ _ _ => Pi.single j 1) := by
  intro k; simp only [Pi.single_apply]; by_cases h : k = j
  · simp only [ite_eq_left h]; exact .one
  · simp only [ite_eq_right h]; exact .zero

private theorem screen (a : R.Mounted l) (j : Fin 2) :
    R.BaseV (fun z i x => KC.ofK ∘ (l.bench z i x).screen (if j = 0 then 1 else 2))
      (l.screen j) := by
  let e : Fin 4 := if j = 0 then 1 else 2
  change R.BaseV (fun z i x => KC.ofK ∘ (l.bench z i x).screen e) _
  have b : R.BaseV
      (fun z i x => Pi.single e 1 - (l.k z i x e * (l.k z i x 3)⁻¹) • (Pi.single 3 1 : SW.Vec KC))
      (fun z i x => Pi.single e 1 - (l.Kref z i x e * -1) • (Pi.single 3 1 : SW.Vec KC)) := by
    ink [unit (R := R), a.k, a.ik]
  refine b.congr ?_ ?_
  · refine Area.of_all fun z i x _ => ?_
    funext k
    simp [Route.k, Pi.single_apply, Bench.screen, div_eq_mul_inv, apply_ite KC.ofK]
  · refine Area.of_all fun z i x _ => ?_
    funext k
    fin_cases j <;> fin_cases k <;>
      simp [e, Route.screen, Rail.screen, Rail.v, co_one, SW.Rosen.vec, Route.Kref, Rail.Kvec]

abbrev RealRod (F : Family) := ∀ z : Zoom, F.Case z → Pnt → SW.Vec K

private def Face (R : Rack F T) (l : Route F N) (v : RealRod F) (j : Fin 2) :=
  R.BaseV (fun z i x => KC.ofK ∘ v z i x) (l.screen j)

variable {v v' : RealRod F} {j j' : Fin 2}

private theorem pair (a : R.Mounted l) (hv : Face R l v j) (hw : Face R l v' j') :
    R.Base (fun z i x => ((v z i x ⬝ᵥ ((l.bench z i x).u *ᵥ v' z i x)) : K))
      (fun _ _ _ => if j = j' then 1 else 0) := by
  have b : R.Base
      (fun z i x => (KC.ofK ∘ v z i x) ⬝ᵥ (l.u z i x *ᵥ (KC.ofK ∘ v' z i x)))
      (fun z i x => l.screen j z i x ⬝ᵥ (F.flat z i x *ᵥ l.screen j' z i x)) := by
    ink [a.u, hv, hw]
  exact b.congr (Area.of_all fun _ _ _ _ => (map_pairing (algebraMap K KC) _ _ _).symm)
    (Area.of_all fun z i _ _ => (l.rail z i).screen_pair _ _)

variable [ElemTheory]

private theorem normalize (a : R.Mounted l) (hv : Face R l v j) :
    Face R l (fun z i x => (l.bench z i x).normalize (v z i x)) j := by
  have hs := a.pair hv hv
  simp only [↓reduceIte] at hs
  have hi := hs.sqrt.inv_of Diff.one.left (Area.of_all fun _ _ _ _ => one_mul _)
  intro k
  refine (hi.act (hv k)).congr ?_ (Area.of_all fun _ _ _ _ => one_mul _)
  refine Area.of_all fun z i x _ => ?_
  dsimp [Bench.normalize, SW.sq]
  simp

omit [ElemTheory] in
private theorem gram (a : R.Mounted l) (hv : Face R l v 0) (hw : Face R l v' 1) :
    Face R l (fun z i x =>
      v' z i x - (v z i x ⬝ᵥ ((l.bench z i x).u *ᵥ v' z i x)) • v z i x) 1 := by
  intro k
  refine ((hw k).sub ((a.pair hv hw).act (hv k))).congr ?_ ?_
  · refine Area.of_all fun z i x _ => ?_
    dsimp; simp
  · refine Area.of_all fun z i x _ => ?_
    dsimp; simp

theorem co (a : R.Mounted l) (j : Fin 2) :
    R.BaseV (fun z i x => KC.ofK ∘ (l.bench z i x).co j) (l.screen j) := by
  have hv := a.normalize (v := fun z i x => (l.bench z i x).screen 1)
    (j := 0) (a.screen 0)
  fin_cases j
  · exact hv
  · exact a.normalize (a.gram (v' := fun z i x => (l.bench z i x).screen 2) hv (a.screen 1))

theorem h (a : R.Mounted l) (j : Fin 2) :
    R.BaseM (fun z i x => l.h z i x j) (fun z i x => l.H z i x j) := by
  have b : R.BaseM
      (fun z i x => SW.pols (fun k => KC.ofK ∘ (l.bench z i x).co k) j)
      (fun z i x => SW.pols (fun k => l.screen k z i x) j) := by
    by_cases hj : j = 0
    · simp only [SW.pols, ite_eq_left hj]; ink [a.co]
    · simp only [SW.pols, ite_eq_right hj]; ink [a.co]
  exact b.congr (Area.of_all fun _ _ _ _ => (map_pols (algebraMap K KC) _ j).symm) .refl

end Rack.Mounted
end

/-! ## Symbol identities -/

section
variable {A : Type} [CommRing A]
open EE SW

theorem sq_scale (a : A) (u : SW.Mat A) (p : Vec A) :
    SW.sq u (a • p) = a^2 * SW.sq u p := by
  rw [SW.sq, SW.sq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]; ring

theorem tt_scale {p v : Vec A} {u y : SW.Mat A} (h : TT u p v y) (a : A) :
    TT u (a • p) v y :=
  ⟨h.slice, by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h.2.1, smul_zero], h.2.2⟩

theorem slice_unscale {a b : A} (he : a * b = 1) {v : Vec A} {y : SW.Mat A}
    (h : Slice (b • v) y) : Slice v y := by
  refine ⟨h.1, ?_⟩
  rw [← one_smul A v, ← he, mul_smul, Matrix.mulVec_smul, h.2, smul_zero]

theorem slice_scale {v : Vec A} {y : SW.Mat A} (h : Slice v y) (a : A) :
    Slice (a • v) y :=
  ⟨h.1, by rw [Matrix.mulVec_smul, h.2, smul_zero]⟩

/-- Changing inverse metric by a multiple of the slice vector squared
does not affect the TT conditions. -/
theorem tt_correct {u y : SW.Mat A} {p v : Vec A} {a : A}
    (h : TT (u - a • Matrix.vecMulVec v v) p v y) :
    TT u p v y := by
  refine ⟨h.slice, ?_, ?_⟩
  · have k := h.2.1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h.slice.2, smul_zero,
      smul_zero, sub_zero] at k
    exact k
  · have e : pair (Matrix.vecMulVec v v) y = v ⬝ᵥ (y *ᵥ v) := by
      simp only [pair, Matrix.vecMulVec, Matrix.of_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    simpa [sub_pair, smul_pair, e, h.slice.2] using h.2.2

theorem zero_of_pair {y : SW.Mat A} (h : ∀ z, pair z y = 0) : y = 0 := by
  ext i j
  simpa [pair, Matrix.single, ite_mul, and_comm (a := i = _), ite_and] using
    h (Matrix.single i j 1)

variable [Algebra ℚ A]

theorem symbol_tt {u y : SW.Mat A} {p v : Vec A} (h : TT u p v y) (g : SW.Mat A) :
    symbol g u p y = SW.sq u p • raise u y := by
  rw [symbol, ricciSymbol, gaugeSymbol, h.2.1, h.2.2, mul_zero, zero_smul, sub_zero,
    (sym_linear p).map_zero, sub_zero, rev_smul, rev, h.2.2, mul_zero, zero_smul,
    sub_zero, raise_smul]
  rfl

theorem symbol_scale (g u : SW.Mat A) (a : A) (p : Vec A) (y : SW.Mat A) :
    symbol g u (a • p) y = a^2 • symbol g u p y := by
  have ga : gaugeSymbol u (a • p) y = a • gaugeSymbol u p y := by
    rw [gaugeSymbol, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm _ a, ← smul_sub]
    rfl
  have sa (v) : sym (a • p) (a • v) = a^2 • sym p v := by
    ext; simp [sym]; ring
  rw [symbol, ricciSymbol, ga, sa, ← SW.sq, sq_scale, mul_smul, ← smul_sub, rev_smul,
    raise_smul]
  rfl

variable [SW.Theory]

theorem pair_symbol {g u h y : SW.Mat A} {p v : Vec A}
    (hg : g.IsSymm) (hi : g * u = 1) (ht : TT u p v h) (hy : y.IsSymm) :
    pair h (symbol g u p y) = SW.sq u p * pair (raise u h) y := by
  rw [← SW.Theory.symbol_pair hg hi p ht.slice.1 hy, symbol_tt ht, smul_pair]

theorem kills {f : SW.Mat A} (e : SW.test axis axis f = 0)
    {y} (h : Slice axis y) : pair y f = 0 := by
  rw [← SW.Theory.cut_slice axis h, SW.Theory.pair_cut, e, pair_zero]

theorem kills_complement {g u f : SW.Mat A} {p}
    (he : Setup g u p axis) (hn : SW.sq u p = 0) (h : SW.test axis axis f = 0) :
    complement g p axis f = 0 := by
  refine zero_of_pair fun _ => ?_
  rw [← SW.Theory.complement_pair he hn]
  exact kills h (SW.Theory.slice_complement he.gauge ..)

theorem kills_virtual {g u f : SW.Mat A} {p} {a b : A}
    (hab : a * b = 1) (he : Setup g u p (b • axis))
    (h : SW.test axis axis f = 0) (iq : A) :
    virtual g p (b • axis) iq f = 0 := by
  refine zero_of_pair fun _ => ?_
  rw [← SW.Theory.virtual_pair he]
  exact kills h (slice_unscale hab (SW.Theory.slice_virtual he.gauge ..))

end

namespace Route
variable [FrameTheory] {F : Family} {N : ℕ} (l : Route F N)

/-- Bench TT polarizations are also TT with the uncorrected metric
and actual momentum (though the latter need not be exactly null). -/
theorem tt : F.Area fun z i x => ∀ j,
    SW.TT (F.u z i x) (l.bar z i x) axis (l.h z i x j) := by
  refine l.setup.mp fun z i x hs j => ?_
  have h := hs.frame.tt j
  rw [(l.bench z i x).model] at h
  rw [F.u_eq]
  change SW.TT _ (F.t N z i x • (KC.ofK ∘ (l.bench z i x).p)) _ _
  rw [(l.bench z i x).scale hs]
  exact tt_scale (tt_correct h) _

end Route

/-! ## Flat TT identities -/

section
variable {A : Type} [CommRing A] [Algebra ℚ A]
open SW

theorem mid_scale (g u : SW.Mat A) (dg) (a : A) (p : Vec A) (y dy) :
    mid g u dg (a • p) 0 y dy = a • mid g u dg p 0 y dy := by
  unfold mid
  rw [← (EE.linDensity_linear ..).smul]
  congr 1
  · simp
  · funext i
    simp [mul_smul]
  · funext i j
    simp [mul_smul, smul_add]

theorem transport_zero (u : SW.Mat A) (p y dy) :
    transport u 0 p 0 y dy = ∑ i, (2 * (u *ᵥ p) i) • dy i := by
  have e : EE.nabla 0 y dy = dy := by funext i; ext; simp [EE.nabla]
  unfold transport
  rw [(EE.christ_linear u).map_zero]
  dsimp only
  simp [e, EE.nablaCov]

omit [Algebra ℚ A] in
theorem stays_zero {u : SW.Mat A} {p v : Vec A} (y) {dy}
    (h : ∀ i, TT u p v (dy i)) : stays u 0 p 0 y dy := by
  intro i
  simp [dRay, (h i).2.1, (EE.linInv_linear u).map_zero]

end

namespace Rail
variable [Zoom] (l : Rail)
open SW

def write := writeTT l.H
def lab := readTT plane l.H
def solve (f : SW.Mat KC) := l.W⁻¹^2 • complement plane l.P axis f

variable [SW.Theory]

theorem slice_write (b) : Slice axis (l.write b) := (l.frame.tt_writeTT b).slice

theorem read_write_pair (b) (j) :
    EE.pair (EE.raise plane (l.H j)) (l.write b) = 2 * b j := by
  have h : EE.half * EE.pair (EE.raise plane (l.H j)) (l.write b) = b j :=
    congrFun (l.frame.read_write b) j
  rw [← h, ← mul_assoc, show (2 : KC) * EE.half = 1 by simp [EE.half], one_mul]

theorem mid_read (a : KC) (b : Lane KC) (db : Fin 4 → Lane KC) (j) :
    EE.pair (l.H j)
        (mid plane plane 0 (a • l.P) 0 (l.write b) (fun i => l.write (db i))) =
      -4 * a * (l.Kvec ⬝ᵥ (fun i => db i j)) := by
  rw [mid_scale, EE.pair_smul, SW.Theory.mid_transport l.setup l.P_null
    (by simp [Matrix.IsSymm]) (l.frame.tt j) (y := l.write b) (l.frame.tt_writeTT b)
    (fun i => (l.slice_write (db i)).1)
    (stays_zero _ fun i => l.frame.tt_writeTT (db i))]
  rw [transport_zero, plane_p, EE.pair_sum, mul_neg, ← neg_mul, Finset.mul_sum,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EE.pair_smul, l.read_write_pair]
  ring

theorem solve_symbol {w : KC} (hw : l.W ≠ 0) (ha : w^2 = l.W^2)
    {y} (hy : Slice axis y) :
    y - l.solve (EE.symbol plane plane (w • l.P) y) = l.write (l.lab y) := by
  rw [solve, symbol_scale, ha, (lin_complement ..).map_smul,
    SW.Theory.complement_symbol l.setup l.P_null l.frame hy.1,
    SW.Theory.cut_slice _ hy, smul_smul, ← mul_pow, inv_mul_cancel₀ hw, one_pow,
    one_smul, sub_sub_cancel]
  rfl

theorem probe_symbol (w : KC) {y : SW.Mat KC} (hy : y.IsSymm) (j) :
    EE.pair (l.H j) (EE.symbol plane plane (w • l.P) y) = 0 := by
  rw [symbol_scale, EE.pair_smul,
    SW.Theory.pair_tt_symbol l.setup l.P_null (l.frame.tt j) hy, mul_zero]

end Rail

/-! ## Flat linearization -/

theorem lin_flat {A : Type} [Field A] [CharZero A] (μ : A)
    (g u y : SW.Mat A) (dy ddy) :
    EE.linDensity 0 μ g u 0 0 y dy ddy = EE.linDensity 0 μ g u 0 0 0 0 ddy := by
  let L := EE.linDensity 0 μ g u 0 0
  have hL : EE.JointLinear3 A L := EE.linDensity_linear ..
  have rule (c : A) (z : SW.Mat A) : L z (c • dy) 0 = c^2 • L z dy 0 := by
    simpa [L] using EE.linDensity_rescale (one_mul 1) c 1 0 μ g u 0 0 z dy 0
  have h : L y 0 0 = 0 := by simpa using rule 0 y
  have q : - L 0 dy 0 = L 0 dy 0 := by rw [← hL.neg]; simpa using rule (-1) 0
  have hy : L 0 dy 0 = 0 := by
    ext i j; exact neg_eq_self.mp (congrArg (· i j) q)
  have e : L y dy 0 = 0 := by
    simpa [h, hy] using hL.add y 0 0 0 dy 0
  change L y dy ddy = L 0 0 ddy
  simpa [e] using hL.add y dy 0 0 0 ddy

/-! ## Principal/subprincipal splitting

We extract the singular part of `t * lin`, *without* expanding derivatives
of the momentum. It suffices to factor out a constant from an inner
derivative, before making an asymptotic comparison treating scaled first
derivatives as inputs to the outer derivative.
-/

section
variable [Zoom]

section
variable {A : Type} [AddCommGroup A] [Module KC A] [Module K A] [Prices A]

/-- Shifted derivative, also used on flat amplitudes in comparing the
subprincipal part. -/
def δ (v : Fin 4 → Pnt) (o : Freq) (j : Fin 4) (f : Pnt → A) (x : Pnt) :=
  difZ f x (v j) + (KC.I * ↑(o x j)) • f x

variable [Arcs A] [Cart A] [IsScalarTower K KC A]
variable {B : Type} [AddCommGroup B] [Module KC B] [Module K B] [Prices B]
  [Arcs B] [Cart B] [IsScalarTower K KC B]
variable [ArcTheory]

theorem δ_linear (v o j) {f : Pnt → A} {x} (h : HolAt f x) (L : A →ₗ[KC] B) :
    δ v o j (fun y => L (f y)) x = L (δ v o j f x) := by
  rw [δ, δ, map_add, map_smul]
  exact congrArg (· + _) (h.difZ_linear (L.restrictScalars K) _)

theorem δ_scale (v o j) {f : Pnt → A} {x} (h : HolAt f x) (a : KC) :
    δ v o j (a • f) x = a • δ v o j f x :=
  δ_linear v o j h (a • (LinearMap.id : A →ₗ[KC] A))

end

/-- The regular part of `t` times a second derivative; `z` stands
for the scaled first derivatives. -/
def stepTwo (v : Fin 4 → Pnt) (o : Freq) (y : Wave)
    (z : Fin 4 → Wave) (x : Pnt) (p : SW.Vec KC) (i j : Fin 4) :=
  δ v o i (z j) x + (KC.I * p i) • δ v o j y x

namespace Oven.Patch
variable (b : Patch) (q o : Freq) (y : Wave) {x : Pnt} {t : KC} {p : SW.Vec KC}

/-- A momentum `q` consists of a low part `o` and a high part `p/t`. -/
def Split (q o : Freq) (x : Pnt) (t : KC) (p : SW.Vec KC) : Prop :=
  t ≠ 0 ∧ ∀ j, t * ↑(q x j) = t * ↑(o x j) + p j

theorem first (s : Split q o x t p) (j) :
    t • b.der q j y x =
      t • δ b.partials o j y x + (KC.I * p j) • y x := by
  rw [der, δ, smul_add, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
    mul_left_comm t KC.I, s.2, mul_add, mul_left_comm KC.I t]

theorem first' (s : Split q o x t p) (j) :
    b.der q j y x =
      δ b.partials o j y x + (t⁻¹ * (KC.I * p j)) • y x := by
  rw [← inv_smul_smul₀ s.1 (b.der q j y x), first _ _ _ _ s, smul_add,
    inv_smul_smul₀ s.1, smul_smul]

def scaledDer (t : KC) (q : Freq) (y : Wave) (j : Fin 4) : Wave :=
  t • b.der q j y

variable [ArcTheory]

theorem der_scale (i) (ht : t ≠ 0) (h : HolAt (t • y) x) :
    t • b.der o i y x = b.der o i (t • y) x := by
  have e := δ_scale b.partials o i h t⁻¹
  rw [inv_smul_smul₀ ht] at e
  change t • δ .. = _
  rw [e, smul_inv_smul₀ ht]
  rfl

theorem second (s : Split q o x t p) (i j)
    (h : HolAt (b.scaledDer t q y j) x) :
    t • b.der q i (b.der q j y) x =
      stepTwo b.partials o y (b.scaledDer t q y) x p i j +
      t⁻¹ • EE.plane p (y x) i j := by
  have e : KC.I * p i * (t⁻¹ * (KC.I * p j)) = t⁻¹ * (-(p i * p j)) := by
    linear_combination (p i * t⁻¹ * p j) * KC.I_mul_I
  have ht : t • δ b.partials o i (b.der q j y) x =
      δ b.partials o i (b.scaledDer t q y j) x :=
    b.der_scale o (b.der q j y) i s.1 h
  rw [b.first _ _ _ s, ht, b.first' _ _ _ s, smul_add,
    ← add_assoc, smul_smul, e, mul_smul t⁻¹]
  rfl

/-- Regular piece. -/
def lesser (t : KC) (q o : Freq) (y : Wave) (x : Pnt) (p : SW.Vec KC) :=
  EE.linDensity (b.Λ : KC) (b.vol x) (b.bg x) (b.bg x)⁻¹
    (fun i => b.der 0 i b.bg x)
    (fun i j => b.der 0 i (b.der 0 j b.bg) x)
    (t • y x)
    (fun i => b.scaledDer t q y i x)
    (stepTwo b.partials o y (b.scaledDer t q y) x p)

theorem split (s : Split q o x t p)
    (h : ∀ j, HolAt (b.scaledDer t q y j) x)
    (hg : ((b.bg x)⁻¹).IsSymm) (hy : (y x).IsSymm) :
    t • b.lin q y x =
      b.lesser t q o y x p +
      t⁻¹ • (b.vol x : KC) • EE.symbol (b.bg x) (b.bg x)⁻¹ p (y x) := by
  rw [lin, lesser, ← (EE.linDensity_linear ..).smul,
    ← EE.linDensity_plane (b.Λ : KC) _ _ hg (fun i => b.der 0 i b.bg x)
      (fun i j => b.der 0 i (b.der 0 j b.bg) x) p hy,
    ← (EE.linDensity_linear ..).smul,
    ← (EE.linDensity_linear ..).add, smul_zero, smul_zero, add_zero, add_zero]
  congr 1
  funext i j
  exact b.second q o y s i j (h j)

end Oven.Patch

/-- Flat first derivative coefficient. -/
def highOne (p : SW.Vec KC) (y : Wave) (j : Fin 4) : Wave :=
  (KC.I * p j) • y

variable [ArcTheory]

theorem lesser_flat (v o) (p : SW.Vec KC) {y : Wave} {x}
    (h : HolAt y x) :
    EE.linDensity 0 1 plane plane 0 0 0 (fun i => highOne p y i x)
      (stepTwo v o y (highOne p y) x p) =
      KC.I • SW.mid plane plane 0 p 0 (y x) (fun i => δ v o i y x) := by
  rw [SW.mid, ← (EE.linDensity_linear ..).smul, smul_zero]
  congr 1
  · funext i
    simp [highOne, mul_smul]
  · funext i j
    rw [stepTwo, highOne, δ_scale _ _ _ h]
    simp [mul_smul, add_comm, smul_add]

theorem Rail.δ_write (l : Rail) (v o i) {b : Probe} {x} (h : HolAt b x) :
    δ v o i (fun u => l.write (b u)) x = l.write (δ v o i b x) :=
  δ_linear v o i h (IsLinearMap.mk' l.write (SW.lin_writeTT _))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
