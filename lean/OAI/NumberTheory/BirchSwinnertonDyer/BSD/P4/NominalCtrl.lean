module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BasinNominal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WindowCtrl

/-!
# Geometry control of nominal ribbons
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Bound P3.Stars

namespace Context
variable (C : Context)

lemma support_nominal {a} (h : C.stars.Valid a) :
    (C.nominal a).support C.R.ref = a.face := by
  rw [← Finset.coe_inj, (C.valid_nominal h).coe_support]
  exact C.live_nominal a

lemma nominal_edge {q} (a : Slice.Test q) (j : ℝ) :
    (C.nominal a.val).edge j = fun _ => a.edge j := by
  unfold Ribbon.edge Slice.Test.edge
  have e : j ∈ (C.nominal a.val).leaves ↔ a.Leaf j :=
    (C.nominal a.val).mem_leaves
  split_ifs <;> first | rfl | exact (by tauto)

lemma nominal_mass {q} (a : Slice.Test q) (j : ℝ) :
    ((C.nominal a.val).star.spoke j).mass = (a.wind j).mass :=
  Spoke.mass_const _

end Context

variable {I : Type} {u v : I → ℝ}

namespace Slice.Test.Control

variable {q : I → Aster ℝ Unit → Prop} {a : ∀ i, Test (q i)} (C : Context)

lemma nominal_geo (h : Control u v a) : Ribbon.Geo v (fun i => C.nominal (a i).val) where
  bases := .const _ C.R.ref
  edges := h.edges.ctrl_spoke.congr fun _ => (C.nominal_edge ..).symm
  coeff := .const _ 1
  scale := .const _ 1
  inv_scale := .const _ 1⁻¹

lemma nominal_ctrl (h : Control u u a) (ha : ∀ i, C.stars.Valid (a i).val) :
    Ribbon.Ctrl C u (fun i => C.nominal (a i).val) where
  toGeo := h.nominal_geo C
  valid i := C.valid_nominal (ha i)
  card := h.card.congr fun i => by rw [C.support_nominal (ha i)]

end Slice.Test.Control

namespace Paddle.Control

variable (C : Context) {p : I → Paddle C.R.b}

lemma branch_ctrl (h : Control u p) (a : I → Aster ℝ Unit) (j r : I → ℝ) :
    Branch.Ctrl u (fun i => (p i).branch (j i) (r i)) (fun i => C.nominal (a i)) where
  edge := h.window.ctrl_spoke
  place := h.size
  inverse := h.gap.congr fun i => by
    rw [Branch.gap,C.width_nominal,Window.mass,← Spoke.mass_const]
    rfl

end Paddle.Control

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
