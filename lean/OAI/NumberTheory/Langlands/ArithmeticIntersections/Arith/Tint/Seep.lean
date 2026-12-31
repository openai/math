module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength

/-!
# Inclusion through a tinted quotient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace Tint

variable {R : Arith} {a : R.UnitForm} {X : R.C}

/-- V maps under X → X/U into the darkening of that quotient. -/
def Seeps (a : R.UnitForm) (U V : Sb X) : Prop :=
  V ≤ U ⊔ a.eclipse ⊤

theorem seeps_iff (U V : Sb X) :
    Seeps a U V ↔ (V.incl ≫ₐ U.proj).range ≤ a.eclipse ⊤ := by
  rw [Mor.range_seq,Sb.range_incl,Mor.push_le_iff]
  conv_rhs =>
    rw [← U.proj_epic.range, ← Mor.push_top, Form.eclipse_push, Mor.pull_push,
      Sb.ker_proj, sup_comm]
  rfl

theorem loss_quot (a : R.UnitForm) (U : Sb X) :
    loss a U.quot = R.deg X - R.deg (U ⊔ a.eclipse ⊤).obj := by
  simpa [sup_comm] using loss_of_epic a U.proj_epic

theorem loss_bundle [IsBundle X] (ha : a ≤ 0) :
    loss a X = -a.deg * R.rk X := by
  rw [loss,Form.deg_eclipse ha,R.deg_top,R.rk_top,neg_mul,sub_add_cancel_left]


theorem seeps_iff_loss [IsBundle X] (ha : a ≤ 0) (U V : Sb X) :
    Seeps a U V ↔ loss a (U ⊔ V).quot = loss a U.quot := by
  rw [loss_quot,loss_quot,sub_right_inj]
  have h : U ⊔ a.eclipse ⊤ ≤ U ⊔ V ⊔ a.eclipse ⊤ :=
    sup_le_sup le_sup_left le_rfl
  constructor
  · intro hs
    rw [h.antisymm (sup_le (sup_le le_sup_left hs) le_sup_right)]
  intro he
  have hr := Form.rk_eclipse ha (⊤ : Sb X)
  rw [R.rk_top] at hr
  have e := R.eq_of_le_of_deg h ((R.rk_mono h).antisymm
    ((R.rk_le _).trans (hr.ge.trans (R.rk_mono le_sup_right)))) he.le
  exact le_trans (le_trans le_sup_right le_sup_left) e.ge

theorem seeps_sum {ι : Type*} (s : Finset ι) (f : ι → R.UnitForm)
    (hf : ∀ i, f i ≤ 0) (hp : Pairwise fun i j => Apart (f i) (f j))
    {U V : Sb X} (h : ∀ i ∈ s, Seeps (f i) U V) :
    Seeps (∑ i ∈ s, f i) U V := by
  simp only [seeps_iff] at h ⊢
  exact (Apart.sum_meet s f hf hp ..).mpr ⟨le_top,h⟩

end Tint

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
