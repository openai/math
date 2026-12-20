module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Step

/-!
# The all-row probe plane
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Energy Sheet

/-- Choose an order realizing chain property when possible. -/
@[instance_reducible]
def order {C : Sheet} {γ : Type} [Finite γ] (f : C.Fil γ) : LinearOrder γ :=
  let := Fintype.ofFinite γ
  let : Nonempty (LinearOrder γ) := ⟨LinearOrder.lift' _ (Fintype.equivFin γ).injective⟩
  Classical.epsilon (fun (_ : LinearOrder γ) => f.Chain)

theorem order_spec {C : Sheet} {γ : Type} [Finite γ] (f : C.Fil γ)
    (h : ∃ _ : LinearOrder γ, f.Chain) :
    letI := order f; f.Chain :=
  Classical.epsilon_spec h

section
variable {β : Beta} {C : Sheet} [C.Tensor]
variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

def probe {W : C.Ob} (p : Plane β W) :
    Chart (W.word I).columnShell (β.Form (Fin 2)) :=
  (p.phase 1).map (β.select Prod.snd).pull

variable [C.Ab] [C.Length]

def stage (s : Sample C β) : Stage C (β.dims (Fin 2)) where
  W := s.W.word I
  W' := s.gr.word I
  raw := probe I s.plane
  gr := probe I s.unc
  e := (Fintype.card I : ℝ) • s.e
  γ := I → s.chain.ι
  order := order (s.fil.power I)
  fil := s.fil.power I

variable [C.Rectangle] [C.ProductLength]
variable [UPTheory] {u : Ultrafilter ℕ}
  {D : Sheet} [D.Tensor] {F : (UP u (fun _ => C)).Map D} [F.Sym]

def corridor (s : ℕ → Sample C β) (w : Step F β) : Corridor F (β.dims (Fin 2)) where
  s i := stage I (s i)
  l := w.l.word I
  W := w.l.tgt.word I
  d := probe I w.unc
  e := (Fintype.card I : ℝ) • w.e

end

class ProbeTheorem : Prop where
  valid [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Complete]
      [D.Linear KB] [D.Compatible KB] [D.Linear ℂ]
      {F : (UP u (fun _ => C)).Map D} [F.Total] [F.PP] [F.Sym]
      [F.IsEquiv] [F.LengthPreserving] [F.Linear KB]
      {β : Beta} {S : Finset TBin} {s : ℕ → Sample C β} {w : Step F β}
      (hu : (u : Filter ℕ) ≤ Filter.atTop) (hs : Sample.ValidSeq u S s) (hw : w.Valid s)
      (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
      (corridor I s w).Valid

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
