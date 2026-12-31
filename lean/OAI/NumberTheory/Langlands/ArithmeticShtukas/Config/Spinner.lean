module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Palettes
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest.TailActive.Turnout

/-!
# Resolution of the slot nest
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications Tori FieldSetup Scope

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    {p : Nat.Primes} (l : g.setup.Scope p)

lemma slotNest_tailActive : (g.slotNest l).TailActive g.d.copies where
  blocks := g.d.goodHist_hi.blocks panel
  order := by
    let a := (g.slot l).arr false
    have eq (d) : a.part g.d.hi d = a.part g.d.cold (!d) := by
      unfold Arrangement.part
      apply List.filter_congr
      intro i _
      cases i <;> cases d <;> rfl
    change a.order = a.part g.d.hi false ++ a.part g.d.hi true
    rw [eq,eq]
    exact (g.slot_arranged l (g.lids p)).grouped
  pos := g.copies_pos
  inv _ := rfl
  disp := rfl

lemma slotNest_spun : (g.slotNest l).Spun :=
  (g.slotNest_tailActive l).spun

lemma slotNest_shines : (g.slotNest l).Shines (g.lids p) := by
  apply (g.slotNest_tailActive l).shines (β := Coil.beta p)
  refine ⟨⟨_,_,rfl,Tilt.norm_pFlat _⟩, ?_, fun i => Fin.elim0 i⟩
  rintro (_ | _)
  · exact Tag.F_zero _
  · rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
