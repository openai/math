module

public import OAI.NumberTheory.BSD.C11.B.Atlas
public import OAI.NumberTheory.BSD.C11.B.Surge
import OAI.NumberTheory.BSD.Prob.Law.Square
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Second moments of horizontal laws

At normalized rank, the horizontal laws on the base sheet are centered
probability laws with second moments adding across letters. Hence:

* small letter bound gives small uniform bound;
* spectator boost spectator-only laws have vanishing second
  moments at tilt vectors.

The `Ripple` conditions follow readily from volume normalization, Base
and Width (to be proven in later file).
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MeasureTheory C10
open scoped Matrix.Norms.Frobenius

variable {G : Stage} [G.Tensor] {X : G.Obj} {ι : Type}

namespace Surge

/-- The word of appended spectator copies. -/
public abbrev spectator (m : ℕ) (w : Word X ι) : Word X ι :=
  (extras m w).word X

end Surge

variable [G.Full]

namespace Atlas

@[expose] public def law (A : Atlas X ι) (w : Word X ι) (x : QCol w.axis) :=
  A.bLaw w x ⊥ ⊤

variable {A : Atlas X ι} {a : ℝ}

public structure Ripple (A : Atlas X ι) (a : ℝ) : Prop extends A.Base where
  positive : 0 < a
  prob (w x) : (A.law w x).mass = 1
  center (w x) : (A.law w x).mean = 0
  sq (w x) : (A.law w x).Sq
  bound (w x) : (A.law w x).second ≤ a^2 * ‖x‖^4

lemma Base.law_perm (h : A.Base) (w v : Word X ι) (e : w.idx ≃ v.idx)
    (x : QCol v.axis) :
    A.law w (x.submatrix (w.permAxis v e) id) = A.law v x := by
  simpa only [law, map_bot, map_top] using
    h.perm w v e x (A.col w).base.reg_bot (A.col w).base.reg_top bot_le

lemma Base.law_add (h : A.Base) (w v : Word X ι) (x : QCol w.axis) (y : QCol v.axis) :
    A.law (w.add v) (Matrix.fromRows x y) = A.law w x * A.law v y := by
  simpa [law] using h.tensor w v x y
    (A.col w).base.reg_bot (A.col w).base.reg_top bot_le
    (A.col v).base.reg_bot (A.col v).base.reg_top bot_le

namespace Ripple

open Surge

variable [Fintype ι] [DecidableEq ι]

public lemma second (h : A.Ripple a) (w : Word X ι) (x : QCol w.axis) :
    (A.law w x).second =
      ∑ i, (A.law (.one ..) (w.localize x i)).second := by
  induction w using Word.induction with
  | one => rw [Fintype.sum_unique]; rfl
  | add w v hw hv =>
    let y := x.submatrix Sum.inl id
    let z := x.submatrix Sum.inr id
    rw [Fintype.sum_sum_type]
    change _ = (∑ i, (A.law (.one ..) (w.localize y i)).second) +
      (∑ i, (A.law (.one ..) (v.localize z i)).second)
    rw [← hw, ← hv]
    conv_lhs => rw [show x = Matrix.fromRows y z by ext (_|_) : 1 <;> rfl]
    rw [h.toBase.law_add, Law.second_mul (h.sq ..) (h.sq ..), h.prob, h.prob, h.center]
    ring
  | perm w v e h' =>
    rw [← h.toBase.law_perm w v e, h']
    exact Fintype.sum_equiv e _ _ (fun i => by rw [Shape.localize_perm])

omit [G.Full] [DecidableEq ι] in
lemma norm (w : Word X ι) (x : QCol w.axis) :
    ∑ i, ‖w.localize x i‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq]
  symm; exact w.sum_axis _


lemma numeric {I : Type} [Fintype I] (f : I → ℝ) (r : ℝ)
    (h : ∑ i, f i ^ 2 = r ^ 2) : ∑ i, f i ^ 4 ≤ r ^ 4 := by
  rw [show 4=2+2 from rfl, pow_add r, ← h, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)

public lemma second_bound (h : A.Ripple a) {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ x, (A.law (.one ..) x).second ≤ ε * ‖x‖^4)
    (w : Word X ι) (x : QCol w.axis) :
    (A.law w x).second ≤ ε * ‖x‖^4 := by
  rw [h.second]
  apply le_trans (Finset.sum_le_sum fun i _ => hh (w.localize x i))
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (numeric (fun i => ‖w.localize x i‖) ‖x‖ (norm w x)) hε

lemma second_spectator (h : A.Ripple a) (m : ℕ) (w : Word X ι) (x : QCol w.axis) :
    (A.law (spectator m w) (copies m x)).second =
      count m * (A.law w x).second := by
  rw [h.second]; conv_rhs => rhs; rw [h.second w]
  dsimp only [spectator,Shape.word]
  have k := sum_extras m w.toShape (fun z => (A.law (.one ..) z).second) x
  beta_reduce at k
  exact k

lemma tilt_absMean (h : A.Ripple a) (m : ℕ) (w : Word X ι) (z : QCol w.axis) :
    (A.law (spectator m w) (copies m ((-(t m ^ 2)) • z))).absMean ≤
      a * t m * ‖z‖^2 := by
  have ha := h.positive
  have ht := t_pos m
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans (Law.absMean_sq_le_second (h.sq ..))
  rw [h.prob,one_mul,h.second_spectator]
  apply le_trans (mul_le_mul_of_nonneg_left (h.bound ..) (Nat.cast_nonneg _))
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (sq_nonneg _)]
  cash only [count_t m]

omit [Fintype ι] [DecidableEq ι] in
private lemma average_error (m : Law) (hm : m.mass = 1)
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ)
    (hh : ∀ x, |f x - f 0| ≤ C * |x|) :
    |(∫ x, f x ∂m.μ) - f 0| ≤ C * m.absMean := by
  have hi : Integrable (fun x => f x - f 0) m.μ :=
    (m.int.abs.const_mul C).mono' (by fun_prop) (Filter.Eventually.of_forall hh)
  have hi' : Integrable f m.μ :=
    (hi.add (integrable_const (f 0))).congr (Filter.Eventually.of_forall (fun _ => sub_add_cancel ..))
  have k : ∫ _x, f 0 ∂m.μ = f 0 := by rw [integral_const, ← Law.mass, hm, one_smul]
  rw [← k, ← integral_sub hi' (integrable_const _), Law.absMean, ← integral_const_mul]
  exact (abs_integral_le_integral_abs ..).trans (integral_mono hi.abs (m.int.abs.const_mul C) hh)

open HeckeWeil.AR

public lemma pressure_error (h : A.Ripple a)
    (w : Word X ι) (s : Sheet w.obj) (x : QCol w.axis)
    (p : Penalty s.obj.Cut) (hp : ∀ U ∈ p, ((A.col w).d s).reg U)
    (r : ℝ) (m : ℕ) (z : QCol w.axis) :
    let B := A.law (spectator m w) (copies m ((-(t m ^ 2)) • z))
    |(∫ u, A.W w s x (r + u) p ∂B.μ) - A.W w s x r p| ≤
      (total s.obj.Cut * a) * t m * ‖z‖^2 := by
  intro B
  have c := (h.box w s).continuous p hp
  have k := average_error B (h.prob ..) (fun u => A.W w s x (r + u) p)
    (c.comp (continuous_const.prodMk (continuous_const.add continuous_id)))
    (total s.obj.Cut)
  rw [add_zero] at k
  have q : ∀ u, |A.W w s x (r+u) p - A.W w s x r p| ≤ total s.obj.Cut * |u| := by
    obtain ⟨M,_,i,d,hd⟩ := (h.box w s).horizontal x
    intro u
    rw [← hd.pressure _ p hp, ← hd.pressure r p hp, ← hd.total_eq]
    simpa [Degree.pressure,Real.dist_eq] using!
      (d.penalize (p.push i)).lipschitzWith_call.dist_le_mul (-(r+u)) (-r)
  rw [mul_assoc (total _) a, mul_assoc]
  exact (k q).trans (mul_le_mul_of_nonneg_left (h.tilt_absMean ..) (total_nonneg _))

end Ripple
end Atlas
end OAI.NumberTheory.BSD.C11
