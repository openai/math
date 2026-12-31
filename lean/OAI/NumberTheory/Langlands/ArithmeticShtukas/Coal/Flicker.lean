module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bake
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! Coal batteries and outgoing ray. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Coal

open LatticeModifications PIT
open scoped Ac

variable {B : Bench} {Y : B.N} {a : Coal Y}

lemma Good.one (h : a.Good B.rank) :
    B.rank a.source = 1 ∧ B.rank a.target = 1 :=
  ⟨h.rotor.rank,(B.rank_tensor ..).trans (by rw [h.rank,one_mul]; exact h.rotor.rank)⟩

lemma Good.expose (h : a.Good B.rank) :
    ∃ g : Coin B Y, Exposes g a.ray := by
  obtain ⟨i⟩ := B.iso (B.rank_unit.trans h.one.1.symm)
  obtain ⟨o⟩ := B.iso (h.one.2.trans B.rank_unit.symm)
  exact ⟨_,i.hom,o.hom,rfl,i.hom_isIso,o.hom_isIso⟩

lemma Good.turned (h : a.Good B.rank) {g : Coin B Y} (e : Exposes g a.ray) :
    TurnedVia g a.p :=
  ⟨h.rank,a.x,h.rotor,e⟩

section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {X Z : N} (G : Palet N C) (a : Coal X) (f : Mor X Z)

lemma Good.send {a : Coal X} {r} (h : a.Good r) (f : Mor X Z) :
    (a.send f).Good r :=
  ⟨h.rank,h.rotor⟩

lemma ray_send :
    (a.send f).ray = a.ray ≫ₐ f ▷ₐ _ := by
  dsimp [ray,send,Supply.Insert.through]
  strings

lemma ray_lands {H : G.Cut X} (e : G.plume a ≤ G.wr H a.F) :
    G.map a.ray ⊤ ≤ G.wr H a.target := by
  apply (G.through_swell a.p a.x).trans
  exact (G.map_mono _ (G.wr_mono e)).trans (G.assoc_wr_wr ..).eq.le

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Coal
