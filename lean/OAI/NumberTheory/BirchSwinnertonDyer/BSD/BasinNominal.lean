module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Paddle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BranchCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Stars as uniform ribbons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open P3.Stars P4

namespace P3.Stars.Aster

variable (a : Aster ℝ Unit) (b : ℝ → P2.Pole) (z : ℝ)

/-- Uniform spokes, coefficient trivial. -/
@[instance_reducible] def ribbon : Ribbon :=
  ⟨a.uniform,b,1,z⟩

@[simp] lemma star_ribbon : (a.ribbon b z).star = a.uniform := rfl

@[simp] lemma base_ribbon : (a.ribbon b z).base = b := rfl

@[simp] lemma coeff_ribbon : (a.ribbon b z).coeff = 1 := rfl

@[simp] lemma scale_ribbon : (a.ribbon b z).scale = z := rfl

@[simp] lemma leaves_ribbon : (a.ribbon b z).leaves = a.face.erase a.root := rfl

@[simp] lemma width_ribbon (i : ℝ) : (a.ribbon b z).width i = (b i).width := rfl

end P3.Stars.Aster

namespace P4.Context

variable (C : Context) (a : Aster ℝ Unit)

/-- Nominal: uniform spokes, nominal widths, scale 1, coefficient trivial. -/
@[instance_reducible] def nominal : Ribbon :=
  a.ribbon (fun _ => C.R.ref) 1



@[simp] lemma star_nominal : (C.nominal a).star = a.uniform := rfl

@[simp] lemma base_nominal : (C.nominal a).base = fun _ => C.R.ref := rfl

@[simp] lemma coeff_nominal : (C.nominal a).coeff = 1 := rfl

@[simp] lemma scale_nominal : (C.nominal a).scale = 1 := rfl

@[simp] lemma leaves_nominal : (C.nominal a).leaves = a.face.erase a.root := rfl

private lemma reference : C.R.ref.width = C.R.b := by
  simp [P2.Realization.ref]

@[simp] lemma width_nominal (i : ℝ) : (C.nominal a).width i = C.R.b :=
  C.reference

lemma passive_nominal : (C.nominal a).Passive := by
  intro i _
  rw [width_nominal]
  exact C.R.b_pos.le

@[simp] lemma live_nominal : (C.nominal a).live C.R.ref = a.face := by
  ext i; simp [Ribbon.mem_live]

lemma valid_nominal {a} (ha : C.stars.Valid a) : (C.nominal a).Valid C :=
  Ribbon.good_nominal (by rw [C.reference]; exact C.R.b_pos.le)
    _ ha.1 a.arithmetic_uniform _ zero_lt_one

end P4.Context
end BSD


namespace BSD.P4

variable {b : ℝ}

/-- Branch data for uniform-spoke removals. -/
@[instance_reducible] def Paddle.branch (p : Paddle b) (j r : ℝ) : Branch :=
  ⟨j,r,(fun _ => p.w),p.place⟩

open P3.Stars

namespace Slice.Test

variable {q : Aster ℝ Unit → Prop} {a a' : Test q} {j r : ℝ}

lemma Cover.uniform {p : Paddle b} (h : a.Cover a' j r p.w) :
    (p.branch j r).Cover a'.val.uniform a.val.uniform where
  fresh := h.fresh
  face := h.face
  root := h.center
  spoke _ hi := congrArg (fun w => fun _ => w) (h.wind hi)
  hook_mem := h.attach
  atCenter he _ := h.atCenter he
  atLeaf ne x y _ _ := h.atLeaf ne x y

lemma Cover.applies {C : Context} {p : Paddle C.R.b} (h : a.Cover a' j r p.w)
    (x : Wrd Unit) :
    (p.branch j r).Applies ((C.nominal a'.val).tag x) ((C.nominal a.val).tag x) where
  toCover := h.uniform
  valid := Spoke.Valid.const _
  width := by
    rw [Ribbon.width_tag,C.width_nominal]
    change _ < Spoke.mass (fun _ => p.w)
    rw [Spoke.mass_const]
    exact p.gap
  coeff := rfl
  base := rfl

end Slice.Test

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
