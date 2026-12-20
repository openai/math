module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordOps
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.WordOps

open C11EC

variable {C : Sheet} [C.Tensor] [C.Linear KB] {W : C.Ob}
variable {U : Type} (P : WordOps W) (w : Words W U)
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

section Evaluation
variable [C.Ab]
variable (p : I → U) (L : AG.Line (mp (I × Fin 2)))

/-- Evaluate with the chosen line frame. Dependence on the probe
is only through chart regularity (in a plane, definitional independence). -/
def evalL : (W.word I).columnShell.Free :=
  (P.point I).objL (w.chart p).famShapes (W.word I).familyBase
    L ((P.point I).lframe L)

def evalD : Deg C.Cut ℝ :=
  (w.chart p).free.D (P.evalL w p L)

@[simp]
theorem obj_evalL : (P.evalL w p L).obj = W.word I :=
  Op.eta_objL ((W.word I).columnShell.freeStrict _)

theorem Valid.ok_evalL {P : WordOps W} {w : Words W U} (h : P.Valid w) :
    ((W.word I).columnShell.free (w.chart p).Reg).Ok (P.evalL w p L) :=
  (h.good p).ok_objL ((P.point I).lframe_spec L)

end Evaluation

variable [C.Length] [C.Ranked]
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

structure Adm (L : Label (W.word I).End α) : Prop where
  integral (p : I → U) (E) : (w.chart p).free.Integral
    (W.word I).familyBase (W.word I).familyBase (L.proj E)
  centralizes (E) : (P.point I).Centralizes (L.event E)

namespace Adm
variable {P w}

theorem mono {L : Label (W.word I).End α} {K : Label (W.word I).End β}
    (h : P.Adm w L) (hK : Set.range K.event ⊆ Set.range L.event) : P.Adm w K where
  integral p E := by
    obtain ⟨F,hF⟩ := hK (Set.mem_range_self E)
    rw [Label.proj, ← hF]
    exact h.integral p F
  centralizes E := by
    obtain ⟨F,hF⟩ := hK (Set.mem_range_self E)
    rw [← hF]
    exact h.centralizes F

theorem map {L : Label (W.word I).End α} (h : P.Adm w L)
    (f : α → β) : P.Adm w (L.map f) :=
  h.mono <| by rintro _ ⟨E,rfl⟩; exact L.event_map_mem _ _

theorem fst {L : Label (W.word I).End (α × β)} (h : P.Adm w L) : P.Adm w L.fst := h.map _
theorem snd {L : Label (W.word I).End (α × β)} (h : P.Adm w L) : P.Adm w L.snd := h.map _

end Adm
end OAI.NumberTheory.BSD.RADCOM.C11.WordOps
