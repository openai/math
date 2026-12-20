module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Lift
public import OAI.NumberTheory.BSD.C05.Grid.Pair.FaceLift

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {C : Stage}

namespace DIso

variable (s : DSplit ι κ σ)

section
variable (g : DFace κ) (V : DWidth κ)
variable {ok : DFace ι → Prop} {ok' : DFace σ → Prop}
variable (h : ∀ f, ok f → ok' (s.joinFace f g))

/-- Reframe by joining with fixed face and width on the right. -/
@[implicit_reducible] def frame : Reframe ok ok' where
  emb := s.left
  face f := ⟨s.joinFace f.val g, h _ f.2⟩
  width U := s.joinWidth U V
  width_add _ _ := s.joinWidth_add_left ..
  mono := fun _ _ hfg => s.joinFace_mono hfg le_rfl

theorem frame_valid : (s.frame g V h).Valid where
  thick _ _ _ := s.thick_joinFace_left ..
  cuts _ _ _ _ hc := s.cuts_joinFace_left g hc

end

/-- Reframe on tiny faces by joining with fixed point face and width on the right. -/
@[implicit_reducible] def freeze {p : DFace κ} (hp : p.Point) (V : DWidth κ) :
    Reframe (DFace.Tiny (ι := ι)) (DFace.Tiny (ι := σ)) :=
  s.frame p V (fun _ hf => s.joinFace_tiny hf hp)

theorem freeze_valid {p : DFace κ} (hp : p.Point) (V : DWidth κ) :
    (s.freeze hp V).Valid :=
  s.frame_valid ..

/-- Scale of capacities under freezing. -/
def factor (p : DFace κ) : ℝ := s.scale * p.b

end DIso

namespace Rep

/-- Freeze some axes in a grid diagram. -/
@[implicit_reducible] def freeze (d : GDiag M σ C) (s : DSplit ι κ σ)
    {p : DFace κ} (hp : p.Point) (V : DWidth κ) : GDiag M ι C :=
  d.reframe (s.freeze hp V)

section

variable (d : GDiag M σ C) (s : DSplit ι κ σ)
variable {p : DFace κ} (hp : p.Point) (V : DWidth κ)

theorem cell_freeze (f) (U) :
    (d.freeze s hp V).cell f U =
      d.cell ⟨_, s.joinFace_tiny f.2 hp⟩ (s.joinWidth U V) :=
  rfl

theorem op_run_freeze (f) (a) (U U') :
    ((d.freeze s hp V).op f a).run U U' =
      (d.op ⟨_, s.joinFace_tiny f.2 hp⟩ (a.lift s.left)).run
        (s.joinWidth U V) (s.joinWidth U' V) :=
  d.op_run_reframe (s.freeze hp V) f a U U'

theorem res_freeze {f f'} (h : f ≤ f') (U) :
    (d.freeze s hp V).res h U =
      d.res (f := ⟨_, s.joinFace_tiny f.2 hp⟩)
        (g := ⟨_, s.joinFace_tiny f'.2 hp⟩)
        ((s.freeze hp V).mono h) (s.joinWidth U V) :=
  d.res_reframe (s.freeze hp V) h U

end

theorem Reg.freeze {d : GDiag M σ C} {k : C.Scalars Kalg}
    (hd : d.Reg k) (s : DSplit ι κ σ)
    {p : DFace κ} (hp : p.Point) (V : DWidth κ) :
    (d.freeze s hp V).Reg k :=
  hd.reframe (s.freeze_valid ..)

end Rep

end OAI.NumberTheory.BSD.C05
