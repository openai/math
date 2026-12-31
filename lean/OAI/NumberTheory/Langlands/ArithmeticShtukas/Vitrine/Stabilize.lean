module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Cabinet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Weight

/-!
# Spectator equalization

For passive intervals themselves, and their viewer images,
simultaneously countably many, using a **single** neutral spectator
battery (chart) within prescribed reserve.

Thus e.g. in slot-calculus terms a given passive auxiliary interval
can be recoded as a wire via an actual slot iso. Applies also to such
an interval carrying batteries; beware such a battery then plays the role of
another explicit wire factor, not of a freely exchangeable slot.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

open ArithmeticIntersections Arith Couture

variable [Transverse.BaseStrongAPI] [LargeBatteryAPI] (B : Base) [B.Valid] [B.R.NeutralTensor]
    {Ω : Store.{0}} {book : ChartBook Ω} (M : PackOn book B.R.N)
    (rich : M.Rich (len B.R.N)) {b} (bank : Ω.Bank b)
    {S : WireSys B.R.N.op} (d : RankDress S M.op)
    {I : Type} [Countable I]

include rich bank in
/-- A common chart, neutral representative of each interval, and actual
slot isos (hence supported on that chart).

Apply `d.caseIso` and `d.case_support` for the viewer iso on each
of the designated pairs X, Y. -/
theorem stabilize (X : I → d.m.cat) :
    ∃ (Y : I → B.R.N) (j : book.Chart), book.loc j ≤ b ∧
      (∀ i, len B.R.N (Y i) = len d.m.cat (X i)) ∧
      ∀ i, Nonempty (IsoA (d.jewelPack.bat j ⊗ₒ X i)
                           (d.jewelPack.bat j ⊗ₒ d.m.wire (Y i).op)) := by
  choose Y he using fun i => (Transverse.BaseStrongAPI.strong B).all_sizes _
    ((len _).nonneg (X i))
  obtain ⟨j,hj,e⟩ := Weight.passive B M rich bank d X (fun i => d.m.wire (Y i).op)
    (fun i => ((Weight.passive_weight B M rich d (Y i)).trans (he i)).symm)
  exact ⟨Y,j,hj,he,e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
