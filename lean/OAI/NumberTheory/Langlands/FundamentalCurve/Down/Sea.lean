module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Decode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Sail
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rating
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Pier.Fairway

/-! The pitch binding and valid Reel imply crest signatures for all Ward flags. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var ED Pier Sail
open scoped Ac

variable {M : ModeAlg} {w : Tree} {Λ Ω : Type} [MeasurableSpace Λ] [MeasurableSpace Ω]

private theorem pay (p : Price M w) (x : w.pos → ℤ) (b : Bool) (k : w.pos → Knob M) :
    let u := line (draw x)
    p (aim k) (side (-twice u) u b) = wage b * p.read k x := by
  dsimp only
  cases b <;> simp [Sail.side, twice, wage, Price.read, wall, Rat.smul_def] <;> rfl

variable [Division] {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A} [F.Still]
    {r : Reel F Ω} (h : r.Valid) (row : Ω → Record Λ w.pos)

omit [MeasurableSpace Λ] in
private theorem crest (x : w.pos → ℤ) (b : Bool) (k : w.pos → Knob M) (t : ℝ) :
    let E := h.decode row ⁻¹' Ward.flag b k x t
    let u := line (draw x)
    Crest (Set.Icc ⊥ ⊤) (F.val (aim k) (side (-twice u) u b)) t
      ((r.m.cell E) (side (-twice u) u b)) := by
  let u := line (draw x)
  let W := side (-twice u) u b
  have e : h.decode row ⁻¹' Ward.flag b k x t =
      {ω | t ≤ r.score ω (aim k) W} := by
    ext ω
    simp only [Set.mem_ofPred_eq, W,u,pay]
    rfl
  dsimp only
  rw [e]
  have hr := h.aim k W
  have span : Span (∅ : Set Ω) Set.univ := ⟨.empty,.univ,Set.empty_subset _⟩
  apply Tip.crest hr.toTariff
  simpa using hr.tip span t

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {X : C} {s : Studio M X} {g : AF G C} {i : Lens g (A 0) (w.eval X)}
    {y : Yaw X}

theorem sounding (ill : S.Illustration (F.m _) s i)
    (p : Pitch y (A.post g) i.i)
    (m : Meter (Sb (w.eval X)) (Ward M Λ w.pos))
    (cell : ∀ E, MeasurableSet E →
      m.cell E = i.cut ((r.m.cell (h.decode row ⁻¹' E)) 0)) :
    Sounding s y m where
  graph x hx :=
    let ⟨_,ready,_⟩ := start ill p (draw_ne hx) (neg_add_cancel _)
    ready.regular
  flag x hx b k t := by
    obtain ⟨j,ready,eq⟩ := start ill p (draw_ne hx) (neg_add_cancel _)
    let K := r.m.cell (h.decode row ⁻¹' Ward.flag b k x t)
    obtain ⟨P,hp,g⟩ := ready.transport K.flat.toInvariant b (crest h row x b k t)
    exact ⟨P,hp,(cell _ (Ward.meas_flag ..)).trans ((eq K).symm.trans g)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
