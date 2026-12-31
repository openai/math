module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Cross
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
import OAI.ArithmeticGeometry.Langlands.Script.Generic.StackPlug
import OAI.ArithmeticGeometry.Langlands.Script.Generic.LegRecover
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.Pressure
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Recovery
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Specialize
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Uniform rates for the local corrected operator
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
open Matrix
open scoped Ac Scalar
variable {C : Ac.{0}} [Scalar C] [Tensor C] {D B : C}
variable [TensorScalar C] {O : C} (s : Reads d D B)
variable [TorsionLaws] {W : Width d} {K : Type} [Fintype K] {f : K → Param d → K0}

namespace Fan

variable {g : Seed W} (F : Fan W f g.f) (u : s.z.Rˣ) (a : K → Mor O D)

open Filter Stack

/-- `L` steps per unit ordinary rank-thickness suffice for `δ` error. -/
def Launch (F : Fan W f g.f) (δ L : ℝ) : Prop :=
  ∀ {l : Ultrafilter (Param d)} (_ : Uni l)
    {C : Ac.{0}} [Abel C] [Measured C] [Scalar C] [Tensor C]
    [TensorMeasured C] [TensorScalar C]
    {O D B : C} (s : Reads d D B) (u : s.z.Rˣ)
    (a : K → Mor O D) (c : Param d)
    (_ : 0 < len C (bip O (Vec g.J D))) (Z : C) (_ : 0 < len C Z) (n : ℕ),
    L * len C (bip O (Vec g.J D)) ≤ n * (len C).rk (∑ k, f k c • a k) →
      ∀ᶠ t in (l : Filter _), (len C).sb (run Z n (F.cross s u a t)).ker ≤
        δ * len C (box O (Vec g.J D) Z n ⊗ₒ B)

variable [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

private theorem bounce [DecidableEq d] (t : Param d) :
    Bounce s.y.op
      (plug (Rep.left s.y.op _) (backward s.y.seat t) (W+W) (F.cross s u a))
      (plug s.x.op (backward s.x.seat t) W (fun c => ∑ k, f k c • a k)) := by
  obtain ⟨v,hv,h⟩ := F.leg_recover s t u a
  obtain ⟨r,hr⟩ := Rep.join s.z.op hv

  have ep (j : g.J) := Rep.central_pure s.y.op (proj D j)
  have hb := F.based_cross s u a
  refine ⟨central_plug s.y.op _ hb (F.central_cross s u a), _,
    Rep.Central.sum (fun j => (ep j).seq (s.central (r j))), ?_⟩
  rw [Mor.seq_sum]
  refine Eq.trans ?_ (hr _)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Mor.seq_assoc, plug_post _ _ _ _ hb (ep j).own]
  simp only [cross_proj, h]

theorem launch (δ : ℝ) (hd : 0 < δ) : ∃ L > 0, F.Launch δ L := by
  classical
  let V := Submodule.span K0 (Set.range f)
  have : Module.Finite K0 V := Module.Finite.span_of_finite K0 (Set.finite_range _)
  obtain ⟨κ,hκ,rc⟩ := recovery F.w V (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr F.mem_f))
  obtain ⟨ε,he,sp⟩ := specialization (F.w.add F.w) F.cloud F.cloud_le hd
  obtain ⟨L,hL,pr⟩ := Stack.pump ε he
  refine ⟨L/κ, div_pos hL hκ, ?_⟩
  intro l uni C _ _ _ _ _ _ O D B s u a c hw Z hz n hn
  have hb := F.based_cross s u a
  refine sp uni (Rep.left s.y.op _) (s.y.seat.push (-1))
    (Stack.based Z n hb)
    (fun t => own _ _ (F.central_cross s u a t).own) ?_
  have hm : Based V (fun t => ∑ k, f k t • a k) :=
    Based.sums fun k => Based.leaf (Submodule.subset_span (Set.mem_range_self k)) _
  filter_upwards [rc uni s.x.op (s.x.seat.push (-1)) hm c] with t ht
  rw [plug_run _ _ _ _ _ hb]
  refine pr hw (F.bounce s u a t) Z hz n ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hκ, mul_assoc, mul_comm _ κ] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

end Fan

end OAI.ArithmeticGeometry.Langlands.Script.Generic
