module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Armament
public import OAI.NumberTheory.Langlands.Stock.Fuse
import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open Galley Filter

namespace Ore

variable {K : Ac.{0}} [Tensor K] {Ω Ω' : Store.{0}}

/-- Wiring active stock is immaterial: the rank-generated image realizes
every object of a sound stock. Consequently palette input is armed. -/
lemma wired (W : Stock K Ω) [W.Sound] (h : Ore W.C) :
    Ore W.wired := by
  let e := W.equivalence.equiv
  have t : (e.inverse.seq W.realize).Scales 1 :=
    (AF.scales_id W.C).of_iso e.counit.symm
  exact h.send (t.of_seq_one W.realize_scales)

/-- Send through a fuse, into wires of the new stock. -/
lemma add {W : Stock K Ω} [W.Sound] {W' : Stock K Ω'} [W'.Sound]
    (h : Ore W.C) (a : W.Fuse W') : Ore W'.wired :=
  (wired W h).send a.scales

variable {I : Type} {U : UFrame I}
  [Serre.Available.{0}] (x : Brine K Ω U)

/-- Enter active stock of an era, yearwise. -/
lemma era [Abel K] [Measured K] (h : Ore K)
    (leaf : ∀ i, ∃ F : AF K (x.salt i).W.C, F.Scales 1) :
    Quarry x := by
  choose F k using leaf
  have ok : ∀ X, x.deck.ok (fun i => F i X) :=
    fun X => ⟨_,Eventually.of_forall (fun i => ((k i).len_eq X).le)⟩
  exact h.send (AF.scales_one_iff.mpr
    ⟨x.deck.into_exact F ok (Eventually.of_forall fun i => (k i).exact),fun X =>
      tendsto_nhds_unique (U.ranked_transfers _ _) (tendsto_const_nhds.congr fun i =>
        ((k i).len_eq X).symm)⟩)

end Ore

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
