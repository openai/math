module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Crossover

/-!
# Mixed pin inversion

On a pin of potentially mixed support, cutoff steps (in context)
are invertible rationally given the price bound.
This is here in the setting of the ordinary model, before
we have even built edge transports.
We prove this ordinary-model statement by comparing with a slice
of the leg model.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

abbrev HouseRat (R : Realization) {α I : Type} (b : Budget α) (B : α → AxBlock ℝ I) :=
  VP (Glaze.rat R).plot b (fun i => (Glaze.rat R).live (B i).s)

abbrev House.rat (R : Realization) [R.World] {α I : Type} (b : Budget α)
    (B : α → AxBlock ℝ I) :
    House R b B ⥤ HouseRat R b B :=
  (Glass.rat R).map.vp (fun _ => (Glass.rat R).mem_live _)

namespace Model

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {R : Realization} [R.World]
variable {α I : Type} [Finite I] [LinearOrder I]
variable (M : Model R) [M.Full]
variable (b : Budget α) (B : α → AxBlock ℝ I)

/-- Mixed pin inversion, ordinary model. -/
theorem isIso_cutoff_right_rat (a : Letter) (j : I)
    {c d : α → ℝ} (hh : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => .ins a j (c i)))
    (hd : M.Valid b B (fun i => .ins a j (d i)))
    {w} (hw : M.Valid b B w)
    (p : Cut (Ctrl b.u Pole)) (pin : ∀ i, (p.val i).IsPin)
    (dur : ∃ k, Poly b.u k ∧ ∀ i g, p.val i g ≤ k i * Real.exp (min (c i) (d i))) :
    IsIso ((Sh.push (Obj.change (House.rat R b B))).map
      (QSlot.map [unaryCut j p]
        ((M.station b B).evalX 0 (fun i => (WOp.cutoff a j (c i) (d i)).right (w i))).nat)) := by
  exact WX.crossover (C := ⟨R, M⟩)
    { α := α, I := I, fin := Fintype.ofFinite I, b := b, B := B, allows := hc.allows }
    a j hh hc hd hw p pin dur

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
