module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Loom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# The pair estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Loom

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (L : k.Loom d) {X : H}

variable {S T : Sb (i X)} {Y : R.C} {g : Mor S.obj Y}
    (e : S.incl.push g.ker = T)

theorem budget (S : Sb (i X)) (n) : (len H).sb (L.val S n) =
    (len H).sb (L.A.val S n) + (len H).sb (L.B.val S n) :=
  (len H).sb_prod ..

include e in
theorem estimate :
    ∀ᶠ n in atTop, (len H).sb (L.catchment S T n) ≤
      R.capacity (L.start n) Y + R.capacity (L.A.span n) T.obj +
      R.capacity (L.B.span n) T.obj := by
  filter_upwards [L.A.pos,L.B.pos,L.C.pos] with n ha hb hc
  dsimp only [catchment,run,Strut.run,val,Node.val]
  rw [Subsingleton.elim (L.A.slot n) (.yes ha),
    Subsingleton.elim (L.B.slot n) (.yes hb),Subsingleton.elim (L.C.slot n) (.yes hc)]
  exact k.pair L.ne ha hb hc (L.a.le n) (L.b.le n) e

variable (S T)

def spill (n : ℕ) :=
  R.capacity (L.A.span n) T.obj + R.capacity (L.B.span n) T.obj - (len H).sb (L.val T n)

theorem spill_zero [R.Coherent] [k.Ready] :
    Tendsto (L.spill T) atTop (𝓝 0) := by
  have h := (L.A.loss T).add (L.B.loss T)
  rw [add_zero] at h
  exact h.congr (fun n => by rw [spill,budget,sub_add_sub_comm])


def bias (n : ℕ) :=
  (len H).sb (L.val S n) - (len H).sb (L.C.val S n) - R.chi (L.start n) S.obj

theorem bias_zero [k.Ready] :
    Tendsto (L.bias S) atTop (𝓝 0) := by
  have h := ((L.A.err S).add (L.B.err S)).sub (L.C.err S)
  rw [add_zero,sub_zero] at h
  refine h.congr (fun n => ?_)
  rw [bias,budget]
  unfold start chi
  ring

variable {S T}
include e

theorem kernel_estimate :
    ∀ᶠ n in atTop, (len H).sb (L.catchment S T n) - (len H).sb (L.val T n) ≤
      R.capacity (L.start n) Y + L.spill T n :=
  (L.estimate e).mono fun n hn => by rw [spill,← add_sub_assoc,← add_assoc]
                                     exact sub_le_sub hn le_rfl

theorem cokernel_estimate (ep : g.Epic) :
    ∀ᶠ n in atTop, (len H).sb (L.C.val S n) - (len H).sb (L.fill S T n) ≤
      R.capacity (L.start n) Y - R.chi (L.start n) Y +
      L.spill T n + L.bias T n - L.bias S n := by
  filter_upwards [L.kernel_estimate e] with n hn
  have he : R.chi (L.start n) S.obj = R.chi (L.start n) T.obj + R.chi (L.start n) Y := by
    rw [← e,R.chi_push_of_monic _ S.incl_monic]
    exact R.chi_exact _ ⟨g.ker.incl_monic,g.exact_ker,ep⟩

  have h : (len H).sb (L.fill S T n) + (len H).sb (L.catchment S T n) =
      (len H).sb (L.val S n) + (len H).sb (L.C.val T n) :=
    plug_add_latch ..
  rw [bias,bias,he]
  linarith only [hn,h]
end Loom
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
