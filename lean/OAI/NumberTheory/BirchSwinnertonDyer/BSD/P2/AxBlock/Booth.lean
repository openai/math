module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Geometry

/-! The booth adjoins the reference axis as the first one.
Here we switch to Option, matching the kernel constructions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock

open P3.Refinement P3.Track

variable {z : ℝ} {I J : Type} (B : AxBlock (Axis z) I)

def booth : AxBlock ℝ (Option I) := B.reserve

@[simp] theorem booth_none : B.booth.k none = z := rfl
@[simp] theorem booth_some (i : I) : B.booth.k (some i) = B.k i := rfl

theorem booth_s : B.booth.s = insert z B.ord.s := rfl

theorem sub_booth : B.ord.Sub free B.booth :=
  B.ord_sub_reserve

variable {B} {C : AxBlock (Axis z) J} {a : I ↪ J}

theorem disjoint_booth (h : Disjoint B.s C.s) : Disjoint B.booth.s C.ord.s :=
  disjoint_reserve_ord h

theorem Sub.booth (h : B.Sub a C) :
    B.booth.Sub (a.optionMap) C.booth :=
  h.reserve

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock
