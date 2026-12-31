module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Inserter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.PackWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcBasic

/-! Plug through a rewind is fired by a Tape. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open CategoryTheory.Langlands

open LatticeModifications PIT Supply

open scoped Ac

variable {I : Type} {M : Machine I} {i : I} {E : M.N i}

private theorem atom
    {x y : Atom (M.N i) Grade} (h : x.g = y.g) (d : IsoA (x.aux ⊗ₒ E) y.aux)
    (z : (M.bench i).Arr (tUnit _) E) :
    ∃ f : Ent (M.R i) (M.bench i).A x y,
      plug (M.bench i) _ z ≫ₐ (M.bench i).F.map (M.turn i E x y h d) = f.eval := by
  cases x; cases y; cases h
  refine ⟨Ent.ofEq _ _ rfl (plug _ _ z ≫ₐ (M.bench i).F.map d.hom), ?_⟩
  simp only [Machine.turn, tMap_aid, Mor.seq_aid, Ent.ofEq, Ent.eval]
  rw [← Mor.seq_assoc, ← tSwapRight_assoc, Mor.seq_assoc,
    ← Mor.seq_assoc _ (IsoA.inv _), IsoA.hom_inv, Mor.aid_seq, AF.map_seq,
    ← Mor.seq_assoc]
  erw [plug_swap, Car.act_regrade, Car.act_pure]
  rw [Active.wr_seq, Active.wr_passive]

theorem plug_fire {p q : Pkt (M.N i) Grade}
    {k : Mor (M.wire i p ⊗ₒ E) (M.wire i q)}
    (r : M.Rewinds i p q E k) (z : (M.bench i).Arr (tUnit _) E) :
    ∃ f, M.fire i f = plug (M.bench i) _ z ≫ₐ (M.bench i).F.map k := by
  obtain ⟨e,r⟩ := r
  choose h d hd using r
  choose f hf using fun j => atom (h j) (d j) z
  refine ⟨Mat.rows _ f, ((M.bench i).F.mapBipro (M.wireBipro i p)).ext_out fun j => ?_⟩
  change (M.bench i).F.map (M.into i p j) ≫ₐ _ = (M.bench i).F.map (M.into i p j) ≫ₐ _
  rw [Machine.into_fire_rows, ← Mor.seq_assoc, plug_nat, Mor.seq_assoc,
    ← AF.map_seq, hd, AF.map_seq, ← Mor.seq_assoc, hf]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
