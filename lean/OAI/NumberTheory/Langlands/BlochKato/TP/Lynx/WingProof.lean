module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WingAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.ClawsLaw
public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Marked.Book
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Pay
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WingTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Ones

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price

private def sealOf {X : Type} {D : Room k (Set.univ : Set X)} {p : Tensor.Price X ℚ}
    (cost : Quote p D) : Seal p D where
  m := Quote.marks
  sep := fun F z i j => (Quote.marks_eqAt F z i j).symm
  quote_eq := fun F a => cost F _ (Quote.marks_eqAt F) a

public theorem wing_of (claws : Claws) : Wing := by
  intro X p hp C _ _ _ _ _ x y w ne pos full A _ _ Z hz ρ
  obtain ⟨D, cost, ⟨m⟩, -⟩ := claws hp ne pos full
  exact m.plain (sealOf cost) hp (fun F h => price_ones_le hp.toWeakLaw h) hz ρ

public theorem chime_of (claws : Claws) (hr : TwoPositions.Realization)
    [PhaseAPI] : Chime := by
  intro X p hp C _ _ _ _ _ x y w ne pos full
  obtain ⟨D, cost, -, occ⟩ := claws hp ne pos full
  exact (sealOf cost).compatible hr occ

public theorem amber_of (claws : Claws) : Amber := by
  classical
  intro X p hp x y ne I _ F
  let P := insert x (insert y (Finset.univ.biUnion (fun i => (Quote.marks F i).support)))
  have on (i) : (Quote.marks F i).On P :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))
  have pos : 0 < p.width .trivial P + 1 := add_pos_of_nonneg_of_pos (hp.width_nonneg P) one_pos
  refine ⟨_, inv_pos.mpr pos, ?_⟩
  intro C _ _ _ _ _ w hw full
  obtain ⟨D, cost, ⟨m⟩, -⟩ := claws hp ne hw full
  exact m.cushion (sealOf cost) (P := P) (by simp [P]) (by simp [P]) on pos (le_add_of_nonneg_right zero_le_one)

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
