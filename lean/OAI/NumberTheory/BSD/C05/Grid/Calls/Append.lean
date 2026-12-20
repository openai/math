module

public import OAI.NumberTheory.BSD.C05.Var.Border.Append
public import OAI.NumberTheory.BSD.C05.Var.Action
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Lift

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Plot.Lot
open Term ShaFiniteness ShaFiniteness.Stage

variable {κ : Bool → Type} [∀ b, Fintype (κ b)]
variable {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {P : Plot κ} (s : P.Lot) (Z : DCols κ ι)

/-- Appending as a reframing. -/
@[implicit_reducible] def apFrame :
    Reframe (fun _ : DFace ι => True) ((s.site ι).OK s.scope) where
  emb := DInc.inr.toEmb
  face f := ⟨f.val.carry .inr, s.site_ok _⟩
  width := s.B.append Z
  width_add W T := by
    rw [Border.append_add, DWidth.lift_pad]
  mono _ _ h := DFace.carry_mono h _

theorem apFrame_valid : (s.apFrame Z).Valid where
  thick f _ _ := f.val.thick_lift ..
  cuts _ _ _ _ h := h.lift _

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C}
variable {X Y : Bundle W}

@[implicit_reducible] def diag (hx : X.Good s.scope) : FDiag M ι C :=
  (hx.diag (s.site ι)).reframe (s.apFrame Z)

theorem diag_obj (hx : X.Good s.scope) (x : Vtx ι) :
    (s.diag Z hx).obj x = X.obj (s.ap Z x) := rfl

theorem diag_map (hx : X.Good s.scope) {x y : Vtx ι} (a : FLbl M ι) (h) :
    (s.diag Z hx).map (i := x) (j := y) a h =
      X.act (s.site ι) (s.apV Z x) (s.apV Z y) (a.pad .inr) := rfl

theorem diag_reg (hx : X.Good s.scope) {k : C.Scalars Kalg}
    (hr : (hx.diag (s.site ι)).Reg k) :
    (s.diag Z hx).Reg k :=
  hr.reframe (s.apFrame_valid Z)

@[implicit_reducible] def arr {p : X.Map Y} (hp : Arrow s.scope p) :
    s.diag Z hp.src ⟶ᵣ s.diag Z hp.tgt :=
  (hp.diag (s.site ι)).pre ((s.apFrame Z).shape M)

theorem arr_app {p : X.Map Y} (hp : Arrow s.scope p) (x : Vtx ι) :
    (s.arr Z hp).app x = p (s.ap Z x) := rfl

@[implicit_reducible] def cut {U : X.Cut} (hu : PP s.scope U) :
    (s.diag Z hu.good).Cut :=
  (hu.diag (s.site ι)).pre ((s.apFrame Z).shape M)

theorem cut_app {U : X.Cut} (hu : PP s.scope U) (x : Vtx ι) :
    (s.cut Z hu).app x = U (s.ap Z x) := rfl

end OAI.NumberTheory.BSD.C05.Plot.Lot
