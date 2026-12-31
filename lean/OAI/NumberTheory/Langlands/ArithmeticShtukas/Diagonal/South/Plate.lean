module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition

/-! # Scalar plates survive any lock -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South

open ArithmeticIntersections FundamentalCurve

private theorem right_shift {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    (i : Box (1/50)) (z : TimeGroup G) :
    i.profile.right z = (i.shift z.1.toAdd).profile := by
  ext x
  simp [Box.profile_apply, Box.shift]
  split <;> split <;> try rfl
  · rename_i h h'
    exact (h' ((FBand.mem_shift_region ..).mpr (by rw [sub_eq_add_neg]; exact h))).elim
  · rename_i h h'
    have := (FBand.mem_shift_region ..).mp h'
    exact (h (by rwa [sub_eq_add_neg] at this)).elim

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]
variable (L : T.Lock) (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w)

private theorem shifted (z : T.Z) (i : Box (1/50)) :
    T.D.action.act z (A.unaryKernel hw i.profile) =
    A.unaryKernel hw (i.shift z.1.toAdd).profile := by
  apply (T.axis false).injective
  rw [← T.act_axis (fun _ => z) false, ← A.kernel_axis, ← A.kernel_axis, A.act_kernel,
    right_shift]

def plate (i : Box (1/50)) : L.unary.pred (A.wire hw) :=
  ⟨A.unaryKernel hw i.profile, L.mem_unarySub.mpr (by
    intro k _
    rw [shifted]
    simp [Box.shift])⟩

theorem ambient (i : Box (1/50)) :
    L.ambient (plate L A hw i) = A.label.kernel w i.profile := rfl

theorem shift (z : T.Z) (i : Box (1/50)) :
    L.shift z (plate L A hw i) = plate L A hw (i.shift z.1.toAdd) := by
  apply L.unarySub.incl.injective
  rw [L.incl_shift]
  exact shifted A hw z i

variable {J : Type} [Finite J] (x : J)

theorem unlock (i : Box (1/50)) :
    (L.prodSub J).incl (L.axis x (plate L A hw i)) = A.kernel x hw i.profile := by
  rw [L.incl_axis, A.kernel_axis]
  rfl

theorem size [A.Unit] (i : Box (1/50)) (fits : i.mass ≤ w) :
    (L.prod J).mass (A.wire hw) - rk (L.axis x (plate L A hw i)) = i.mass := by
  have wt : (T.prod J).mass (A.wire hw) = A.tape.mult * w := by
    have e := A.rk_kernel x hw 0
    rw [A.kernel_zero, show (0 : Profile T.K).mass = 0 from by simp [Profile.mass], sub_zero, max_eq_left hw] at e
    exact e
  rw [(L.prodSub J).incl.mass_eq, ← (L.prodSub J).incl.rk_app, unlock, A.rk_kernel, wt,
    Box.mass_profile, max_eq_left (sub_nonneg.mpr fits), A.mult]
  ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
