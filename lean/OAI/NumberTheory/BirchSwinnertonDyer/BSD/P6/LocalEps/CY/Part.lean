module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Descent
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Partial inversion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

section

open IsUltrametricDist

variable {R X : Type} [Ring R] [NormedAddCommGroup X] [Module R X]

/-- Partial inverse, supported on T. -/
structure Part (A B T : X →L[R] X) (b : ℝ) : Prop where
  pos : 0 < b
  le (x) : ‖B x‖ ≤ b * ‖x‖
  left (x) : B (A x)=T x
  right (x) : A (B x)=T x
  supported (x) : T (B x)=B x

namespace Part

variable {A B T : X →L[R] X} {b : ℝ} (h : Part A B T b)

include h

lemma B_support (x) : B (T x)=B x := by rw [← h.right,h.left,h.supported]

lemma idem (x) : T (T x)=T x := by rw [← h.left x,h.supported]

lemma AT (x) : A (T x)=T (A x) := by rw [← h.left x,h.right]

lemma comm (f : X → X) (ha : ∀ x, A (f x)=f (A x)) (ht : ∀ x, T (f x)=f (T x)) (x) :
    B (f x)=f (B x) := by rw [← h.B_support,ht,← h.right,←ha,h.left,ht,h.supported]

lemma factor (G N : X →L[R] X) (ht : ∀ x, T (G x)=G (T x))
    (hl : ∀ x, N (G x)=A x) (hr : ∀ x, G (N x)=A x)
    (le : ∀ x, ‖N x‖ ≤ ‖x‖) : Part G (B.comp N) T b where
  pos := h.pos
  le x := (h.le _).trans (mul_le_mul_of_nonneg_left (le _) h.pos.le)
  left x := by rw [ContinuousLinearMap.comp_apply,hl,h.left]
  right x := by
    have := h.comm G (fun x => by rw [← hr,hl]) ht
    rw [ContinuousLinearMap.comp_apply, ← this,hr,h.left]
  supported _ := h.supported _

variable [IsUltrametricDist X]

/-- From an inverse for g^n−1 to one for g−1, at no cost. -/
lemma root (g : X →L[R] X) (n : ℕ)
    (e : ∀ x, g^[n] x - x = A x)
    (le : ∀ x, ‖g x‖ ≤ ‖x‖) (ht : ∀ x, T (g x)=g (T x)) :
    ∃ K, Part (g - .id _ _) K T b := by
  have geom (m : ℕ) : ∃ N : X →L[R] X, (∀ x, ‖N x‖ ≤ ‖x‖) ∧
      (∀ x, N (g x-x)=g^[m] x-x) ∧ (∀ x, g (N x)-N x=g^[m] x-x) := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨N,leN,l,r⟩ := ih
      refine ⟨g.comp N + .id _ _,fun x =>
        (norm_add_le_max ..).trans (max_le ((le _).trans (leN _)) le_rfl),?_,?_⟩
      · intro x
        change g (N _) + (g x-x) = _
        rw [l,map_sub,Function.iterate_succ_apply']
        abel
      · intro x
        change g (g (N x)+x)-(g (N x)+x)=_
        rw [map_add,add_sub_add_comm, ← map_sub,r,map_sub,Function.iterate_succ_apply']
        abel
  obtain ⟨N,leN,l,r⟩ := geom n
  refine ⟨_,h.factor _ N ?_ (fun x => (l x).trans (e x)) (fun x => (r x).trans (e x)) leN⟩
  intro x
  change T (g x - x)=_
  rw [map_sub,ht]; rfl

variable [CompleteSpace X]

lemma perturb (G : X →L[R] X) {r : ℝ} (r0 : 0 ≤ r) (hr : b*r < 1)
    (le : ∀ x, ‖G x - A x‖ ≤ r*‖x‖) (comm : ∀ x, T (G x)=G (T x)) :
    ∃ K, Part G K T b := by
  let D := B.comp (G-A)
  have bd (x) : ‖D x‖ ≤ b*r*‖x‖ :=
    (h.le _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le x) h.pos.le)
  have ct (x) : ContractingWith ⟨b*r,mul_nonneg h.pos.le r0⟩ (fun y => B x - D y) :=
    ⟨hr, LipschitzWith.of_dist_le_mul (fun y z => by
      rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev,←map_sub]
      exact bd _)⟩
  let f (x) := (ct x).fixedPoint _
  have e (x) : B x - D (f x)=f x := (ct x).fixedPoint_isFixedPt
  have un (x y) (eq : B x - D y=y) : f x=y := ((ct x).fixedPoint_unique eq).symm
  have add (x y) : f (x+y)=f x + f y := by
    apply un
    rw [map_add,map_add,add_sub_add_comm,e,e]
  have smu (c : R) (x) : f (c • x)=c • f x := by
    apply un
    rw [map_smul,map_smul,←smul_sub,e]
  have nf (x) : ‖f x‖ ≤ b*‖x‖ := by
    apply tiny (mul_nonneg h.pos.le (norm_nonneg _)) hr
    nth_rw 1 [←e]
    exact (norm_diff_le ..).trans (max_le_max (h.le _) (bd _))
  have cont : Continuous f :=
    AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' _ add) _ nf
  have sup (x) : T (f x)=f x := by
    rw [←e]
    change T (B x-B _)=_
    rw [map_sub,h.supported,h.supported]; rfl
  refine ⟨⟨⟨⟨f,add⟩,smu⟩,cont⟩,h.pos,nf,?_,?_,sup⟩
  · intro x
    apply un
    change B (G x)-B (G (T x)-A (T x))=_
    rw [map_sub,h.left,h.idem,←comm,h.B_support,sub_sub_cancel]
  · intro x
    have t := congrArg A (e x)
    change A (B x - B (G (f x)-A (f x)))=_ at t
    rw [map_sub,h.right,h.right,map_sub,comm,← h.AT,sup] at t
    change G (f x)=T x
    linear_combination (norm := abel) -t

end Part
end



open Common S Matrix IsUltrametricDist
open scoped Fast Matrix.Norms.Elementwise

variable {V : CRep ℚ_[p] (Gp p)} {c : Coord V}

/-- Lift coefficientwise, with torsion projection. -/
def Gauge.op (u : Gauge c J) (f : S p J →L[ℚ_[p]] S p J) :
    c.D J →L[ℚ_[p]] c.D J :=
  u.write.comp (ContinuousLinearMap.pi (fun i =>
    f.comp ((ContinuousLinearMap.proj i).comp u.read)))

lemma Gauge.op_eq (u : Gauge c J) (f : S p J →L[ℚ_[p]] S p J) (x) :
    u.op f x = u.write (fun i => f (u.read x i)) := rfl

lemma Gauge.read_op (u : Gauge c J) (f : S p J →L[ℚ_[p]] S p J)
    (h : ∀ g x, f (gal g x)=gal g (f x)) (x i) :
    u.read (u.op f x) i=f (u.read x i) := by
  rw [op_eq,read_write]
  refine av_eq (fun g hg => ?_)
  rw [← h,u.fixed_read x i g hg]

namespace Stable

variable {u : Gauge c J} {s : Step p} {a : ℕ} {η : ℝ} (w : Stable u s a η)

include w in
lemma square {x y : c.D J} {b : ℝ} (b0 : 0 ≤ b)
    (h : ‖u.read y‖ ≤ b*‖u.read x‖) : ‖y‖ ≤ η^2*b*‖x‖ := by
  refine (u.of_read_bound w.gauge w.pos.le y).trans
    ((mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
      (u.read_bound w.gauge w.pos.le x) b0)) w.pos.le).trans_eq ?_)
  ring

include w in
lemma op_bound {f : S p J →L[ℚ_[p]] S p J}
    (h : ∀ g x, f (gal g x)=gal g (f x)) {b : ℝ} (b0 : 0 ≤ b)
    (hf : ∀ x, ‖f x‖ ≤ b*‖x‖) (x) :
    ‖u.op f x‖ ≤ η^2*b*‖x‖ := by
  apply w.square b0
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [u.read_op f h]
  exact (hf _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) b0)

def high (j : ℕ) := u.op (w.F j)
def low (j : ℕ) := u.op (w.G j)
def base (_w : Stable u s a η) := u.op s.D

abbrev T := w.high 0

lemma read_high (j x i) :
    u.read (w.high j x) i=w.F j (u.read x i) := u.read_op _ (w.F_gal j) _ _

lemma read_low (j x i) :
    u.read (w.low j x) i=w.G j (u.read x i) := u.read_op _ (w.G_gal j) _ _

lemma read_base (x i) : u.read (w.base x) i=s.D (u.read x i):= u.read_op _ (Wave.D_gal _) _ _

lemma base_high (j x) : w.base (w.high (j+1) x) = w.high j x :=
  u.read_injective (funext (fun _ => by rw [read_base,read_high,read_high,Wave.D_F]))

lemma high_base (j x) : w.high (j+1) (w.base x) = w.high j x :=
  u.read_injective (funext (fun _ => by rw [read_high,read_base,read_high,Wave.F_D]))

lemma base_low (j x) : w.base (w.low j x) = w.low (j+1) x :=
  u.read_injective (funext (fun _ => by rw [read_base,read_low,read_low,Wave.D_G]))

lemma low_base (j x) : w.low j (w.base x) = w.low (j+1) x :=
  u.read_injective (funext (fun _ => by rw [read_low,read_base,read_low,Wave.G_D]))

lemma read_T (x i) : u.read (w.T x) i=w.P (u.read x i) := w.read_high ..

lemma low0 (x) : w.low 0 x=x-w.T x :=
  u.read_injective (funext (fun _ => by rw [read_low,map_sub,Pi.sub_apply,read_T,Wave.G0]))

lemma T_high (j x) : w.T (w.high j x)=w.high j x :=
  u.read_injective (funext (fun _ => by rw [read_T,read_high,Wave.P_F]))

lemma T_gal (g x) : w.T (c.gal g x)=c.gal g (w.T x) := by
  apply u.read_injective
  funext i
  rw [read_T,u.law,u.law]
  simp [mulVec,dotProduct,Wave.P_mul _ (w.level _ _ _),Wave.P_gal,read_T]

lemma high_cost (j x) : ‖w.high (j+1) x‖ ≤
    (B.radX p J.hi (a+2))⁻¹ ^ j * η^3 * ‖x‖ := by
  have r := Ready.rad_pos p J.hi (a+2)
  have r' := Ready.rad_pos p J.hi a
  refine (w.op_bound (w.F_gal _) (by positivity) (w.F_bound (j+1)) x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [pow_succ _ j, mul_assoc (_ ^ j), mul_left_comm (η^2), pow_succ η 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w.small (sq_nonneg _)) (by positivity)

lemma low_cost (j x) : ‖w.low j x‖ ≤
    B.radX p J.lo (a+1) ^ j * η^3 * ‖x‖ := by
  have r := Ready.rad_pos p J.lo (a+1)
  have r' := Ready.rad_pos p J.hi a
  refine (w.op_bound (w.G_gal _) (by positivity) (w.G_bound j) x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_left_comm (η^2), pow_succ η 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w.cost (sq_nonneg _)) (by positivity)

lemma base_part : Part w.base (w.high 1) w.T (η^3) where
  pos := pow_pos w.pos _
  le x := by simpa using w.high_cost 0 x
  left := w.high_base 0
  right := w.base_high 0
  supported := w.T_high 1

lemma error (x) : ‖c.gal s.σ x - x - w.base x‖ ≤ 1/16 * ‖x‖ := by
  let y i := gal s.σ (u.read x i)
  have e : u.read (w.base x)=y-u.read x :=
    funext fun i => by rw [read_base,Step.D_apply]; rfl
  have r : ‖y‖ ≤ ‖u.read x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => (norm_gal ..).trans_le (norm_le_pi_norm _ i))
  refine (w.square (b:=1/32) (by norm_num) ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith [w.pow_le (show 2 ≤ 4 by decide)]) (norm_nonneg _))
  rw [map_sub,map_sub,u.law,e,sub_sub_sub_cancel_right]
  have h := (vec_bound (u.A s.σ - 1) y).trans
    (mul_le_mul w.near r (norm_nonneg _) (by norm_num))
  rwa [sub_mulVec,one_mulVec] at h

lemma gal_pow (c : Coord V) (g : Gp p) (m : ℕ) (x : c.D J) :
    (c.gal g)^[m] x=c.gal (g^m) x := by
  induction m with
  | zero => simp [gal_one]
  | succ _ ih => rw [Function.iterate_succ_apply',ih,pow_succ',gal_mul]

lemma gamma_part : ∃ K, Part (c.gal (gamma p) - .id _ _) K w.T (η^3) := by
  obtain ⟨B,h⟩ := w.base_part.perturb (c.gal s.σ - .id _ _) (r:=1/16) (by norm_num)
    (by linarith [w.pow_le (show 3 ≤ 4 by decide)]) (fun x => by
      rw [_root_.sub_apply,ContinuousLinearMap.id_apply]
      exact w.error x)
    (fun x => by
      simp only [_root_.sub_apply,ContinuousLinearMap.id_apply,map_sub,T_gal])
  exact h.root (c.gal (gamma p)) s.m (fun x => by rw [gal_pow,_root_.sub_apply,ContinuousLinearMap.id_apply,Step.σ])
    (fun x => (c.norm_diag w.integral _ _).le) (w.T_gal _)

include w in
lemma tail_primitive (x) (hx : ∀ i, IsTail (s.k (a+1)) (u.read x i)) :
    ∃ y, c.gal (gamma p) y-y=x := by
  obtain ⟨K,h⟩ := w.gamma_part
  exact ⟨_,(h.right x).trans (u.read_injective
    (funext fun i => (w.read_T x i).trans (w.eq_self (hx i))))⟩

end Stable

open Filter

lemma tail_descent [IsModuleTopology ℚ_[p] V] (hc : c.Integral) (J : Band) :
    ∃ u : Gauge c J, ∀ᶠ n : ℕ in atTop, ∀ x : c.D J, (∀ i, S.IsTail n (u.read x i)) →
      ∃ y : c.D J, c.gal (gamma p) y - y = x := by
  obtain ⟨u,s,h⟩ := stable_eventually hc J (11/10) (by norm_num) (by norm_num)
  refine ⟨u,remap s ?_⟩
  filter_upwards [h] with a w
  exact w.tail_primitive

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
