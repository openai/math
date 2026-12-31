module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stretch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Settlement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Funds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record

/-!
# Zero-budget settlements

Scores, and conclusion of the bank laws.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Arith
open scoped Ac NNReal PrimeCentral
variable {B : Base} {N L M : Type}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N} {r : Account}

namespace Station

variable (S : Station X) [Finite L]

attribute [local simp] Prod.fst_sum Prod.snd_sum

theorem free [Desk B] (P : Moving (arena B) N L)
    (z : P.Positions) (x : Nat.Primes → P.Positions)
    (hz : P.Valid Bundle.BoundedSlopes z)
    (hx : ∀ p ∈ r.E, P.Valid Bundle.BoundedSlopes (x p))
    (h : (P.trial hz).Integral)
    (eq : r.rate • z = ∑ p ∈ r.E, x p) :
    ∃ d : Settlement X r L,
      d.voucher = X.generic.ofTrial ((P.trial hz).paint r.tint) ∧
      ∀ p, ∀ hp : p ∈ r.E, d.payment S p = S.render (P.trial (hx p hp)) p := by
  refine ⟨⟨P.A,P.B,P.I,P.S,P.F,P.a,P.f,z,x,fun _ => 0,fun _ _ => 0,
    hz,?_,?_,.zero,h,fun _ => ⟨0,le_rfl,le_rfl⟩,fun _ _ _ => Twist.split_zero,?_⟩,
    rfl,fun _ _ => rfl⟩
  · intro p hp
    exact { hx p hp with runs := fun l i => ((hx p hp).runs l i).specialize (post B p) }
  · change (r.rate • z).layout = _
    rw [eq]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Config.layout, Config.tin, Config.tout, Config.coord]
  · intro i
    simp only [Desk.zero, Finset.sum_const_zero, sub_self, mul_zero, add_zero]
    change (r.rate • z).score i ≤ _
    rw [eq]
    simp [Config.score, Finset.sum_apply]

theorem draw_score [Desk B] [Finite M]
    (a : Apt N) (u : Plane) (v : Nat.Primes → Plane)
    (f : L → M) (s : M → ℝ) (t : Nat.Primes → M → ℝ)
    (h : ∑ p ∈ r.E, v p = r.rate • u)
    (k : ∀ m, ∑ p ∈ r.E, t p m = r.rate * s m) :
    S.samples.score (a.site u) f s ≤
      S.bank.draw r (S.samples.mix fun p => S.samples.score (a.site (v p)) f (t p)) := by
  let P : Moving (arena B) N L :=
    ⟨.one,.one,Unit,M,.single (),fun _ => a,flag B f⟩
  let z (w : Plane) (c : M → ℝ) : P.Positions :=
    (P.A.time,P.B.time,fun _ => w,c)
  have hz (w c) : P.Valid Bundle.BoundedSlopes (z w c) :=
    flag_legal f _ (.single ..)
  have zi : (P.trial (hz u s)).Integral := flag_budget f
  have eq : r.rate • z u s = ∑ p ∈ r.E, z (v p) (t p) := by
    refine Prod.ext (funext fun i => i.elim)
      (Prod.ext (funext fun i => i.elim) (Prod.ext ?_ ?_))
    · funext; simp [z, Finset.sum_apply, h]
    · funext i; simp [z, Finset.sum_apply, k i]
  have zr (w c) : S.render (P.trial (hz w c)) = S.samples.score (a.site w) f c := by
    rw [← S.render_ticket]
    apply congrArg
    unfold ticket Moving.trial
    congr 1
    change (Tensor.Format.single ()).map (fun _ => a.site w) = _
    ext; simp; grind
  obtain ⟨d,vd,dd⟩ := S.free P _ _ (hz u s)
    (fun p _ => hz (v p) (t p)) zi eq
  rw [← zr]
  intro p
  refine Backed.le_draw ⟨.of_integral zi p,d,?_,?_⟩
  · rw [vd]
  · intro q hq
    rw [dd q hq,zr]
    exact le_rfl

variable [Nontrivial N] [Desk B]

set_option backward.isDefEq.respectTransparency.types false in
theorem draw_scalar (c : ℝ) (d : Nat.Primes → ℝ)
    (h : ∑ p ∈ r.E, d p = r.rate * c) :
    S.samples.shift (1 : S.samples.Pack L) c ≤
      S.bank.draw r (S.samples.mix fun p => S.samples.shift 1 (d p)) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  have eq (t : ℝ) : S.samples.shift (1 : S.samples.Pack L) t =
      S.samples.score (a.site 0) (fun _ => ()) (fun _ => t) := by
    funext p i
    simp [Samples.score, Samples.shift, Probe.shift_eq]
  simp_rw [eq]
  exact S.draw_score a 0 (fun _ => 0) _ _ (fun p _ => d p) (by simp) (fun _ => h)

theorem draw_one :
    1 ≤ S.bank.draw r (1 : S.samples.Pack L) := by
  have h := S.draw_scalar (L := L) (r := r) 0 (fun _ => 0) (by simp)
  simpa using! h

theorem draw_shift (x : S.samples.Pack L) (c : ℝ) (d : Nat.Primes → ℝ)
    (h : ∑ p ∈ r.E, d p = r.rate * c) :
    S.samples.shift (S.bank.draw r x) c ≤
      S.bank.draw r (S.samples.mix fun p => S.samples.shift x (d p)) := by
  let y := S.samples.mix fun p => S.samples.shift (1 : S.samples.Pack L) (d p)
  calc
    _ = S.bank.draw r x * S.samples.shift 1 c := by rw [Samples.mul_shift, mul_one]
    _ ≤ _ := ?_
  refine (le_trans ?_ (S.draw_mul (r := r) x y)).trans (S.draw_mono ?_)
  · exact fun p i => mul_le_mul' le_rfl (S.draw_scalar c d h p i)
  · intro p _
    change (x * S.samples.shift (1 : S.samples.Pack L) (d p)) p ≤ _
    rw [Samples.mul_shift, mul_one]
    exact le_rfl

theorem bank_law : S.bank.Law where
  safe_lt_top := Sheltered.lt_top
  safe_mono := Sheltered.mono
  safe_one := S.shelter_one
  safe_mul := Sheltered.mul
  safe_pull := Sheltered.pull
  safe_push := Sheltered.push
  safe_vert := Sheltered.vert
  safe_shift := Sheltered.shift
  safe_score := S.shelter_score
  draw_bound := S.draw_bound
  draw_mono _ := S.draw_mono
  draw_one _ := S.draw_one
  draw_mul _ := S.draw_mul
  draw_pull _ := S.draw_pull
  draw_push _ := S.draw_push
  draw_vert _ := S.draw_vert
  draw_shift _ := S.draw_shift
  draw_score _ := S.draw_score

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
