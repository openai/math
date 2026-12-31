module

public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.NumberTheory.Langlands.FRep.ClassDefs

/-!
# Continuity for isomorphism classes of representations
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep.Class

variable {k l : Type} {G H : Type*}
  [Field k] [TopologicalSpace k] [Field l] [TopologicalSpace l]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {x y : Class k G}

@[simp]
theorem isContinuous_cl (X : FRep k G) : X.cl.IsContinuous ↔ X.IsContinuous :=
  X.out_cl.isContinuous_iff

@[simp]
theorem isContinuous_zero : (0 : Class k G).IsContinuous :=
  (isContinuous_cl _).mpr FRep.isContinuous_zero

@[simp]
theorem isContinuous_one : (1 : Class k G).IsContinuous :=
  (isContinuous_cl _).mpr FRep.isContinuous_one

theorem IsContinuous.out (h : x.IsContinuous) : x.out.IsContinuous := h

theorem IsContinuous.comp (h : x.IsContinuous) (f : H →* G) (hf : Continuous f) :
    (x.comp f).IsContinuous :=
  (isContinuous_cl _).mpr (h.out.comp _ hf)

theorem IsContinuous.dual [ContinuousInv G] (h : x.IsContinuous) : x.dual.IsContinuous :=
  (isContinuous_cl _).mpr h.out.dual

theorem IsContinuous.map [IsTopologicalRing l] (h : x.IsContinuous)
    (f : k →+* l) (hf : Continuous f) : (x.map f).IsContinuous :=
  (isContinuous_cl _).mpr (h.out.map _ hf)

variable [IsTopologicalRing k]

theorem IsContinuous.add (hx : x.IsContinuous) (hy : y.IsContinuous) :
    (x + y).IsContinuous :=
  (isContinuous_cl _).mpr (hx.out.prod hy.out)

theorem IsContinuous.mul (hx : x.IsContinuous) (hy : y.IsContinuous) :
    (x * y).IsContinuous :=
  (isContinuous_cl _).mpr (hx.out.tensor hy.out)

theorem IsContinuous.continuous_char (h : x.IsContinuous) : Continuous x.char :=
  h.out.continuous_char

theorem IsContinuous.continuous_det (h : x.IsContinuous) : Continuous x.det :=
  h.out.continuous_det

end OAI.NumberTheory.Langlands.FRep.Class
