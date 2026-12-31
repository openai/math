module

public import OAI.NumberTheory.Langlands.PairingTransport
public import OAI.NumberTheory.Langlands.Tile.Hide

/-!
# Pairing estimates against the low tile erasure

Change to the quasi-additive tile coordinates which make erasure into a
subgroup reading, hence can compute pairings via the two-chain method
with error independent of suffix size.
-/

public section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

namespace Expose

variable {W C : Type} [AddCommGroup W] [AddCommGroup C] (E : Expose W C)

theorem erase_relabel :
    E.erase.comap E.equiv.symm =
      Reading.coset (AddMonoidHom.snd C E.tap.ker).ker := by
  ext x y
  rw [Reading.part_comap, Partn.same_comap, Reading.coset_same]
  change (E.equiv (E.equiv.symm x)).2 = (E.equiv (E.equiv.symm y)).2 ↔ x.2 - y.2 = 0
  simp [sub_eq_zero]

theorem quasiLoss_equiv [Finite W] [Finite C] :
    quasiLoss E.equiv ≤ 2 * quasiLoss E.plug := by
  suffices hi : quasiLoss E.equiv.symm ≤ quasiLoss E.plug from
    (quasiLoss_symm_le E.equiv.symm).trans (by gcongr)
  rw [quasiLoss_eq, quasiLoss_eq]
  refine logSize_mono ?_
  rintro _ ⟨x,y,rfl⟩
  refine ⟨x.1,y.1,?_⟩
  change E.plug (x.1+y.1) - E.plug x.1 - E.plug y.1 =
    ((x.2 : W)+y.2 + E.plug (x.1+y.1)) -
      (x.2 + E.plug x.1) - (y.2 + E.plug y.1)
  abel

end Expose
namespace Tile

open LinearAlgebra.Langlands

variable {R P S ι : Type} [CommRing R] [CommRing P] [CommRing S]
  [Finite R] [Fintype ι] (T : Tile R P S)
  {c : ι → R} {κ : Type} [Finite κ]

theorem quasiLoss_plug (hc : PrimitiveVec (T.top ∘ c)) :
    quasiLoss (T.expose κ hc).plug ≤ Nat.card κ * T.loss := by
  let := Fintype.ofFinite κ
  have hi : quasiLoss (T.lift c) ≤ T.loss := by
    have h := quasiLoss_comp_le T.sec (colMap c)
    rw [quasiLoss_additive, mul_zero, add_zero] at h
    exact h
  change quasiLoss (fun x : κ → P => fun i => T.lift c (x i)) ≤ _
  rw [quasiLoss_pi (fun _ => T.lift c), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  gcongr

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable {b : Book (κ → ι → R) X}

theorem pairing_erase (hp : TwoChainPages) [Finite P] (h : b.Sparse)
    (hc : PrimitiveVec (T.top ∘ c))
    {D : ℝ} (hd : digitLoss (κ → ι → R) ≤ D) (hl : Nat.card κ * T.loss ≤ D)
    {r : Reading (κ → ι → R)} {B : Body (κ → ι → R)}
    (hr : r.hideCost B ≤ 17 * D) :
    |pairing (b (T.erase κ c).negPoint) (b r.point) +
      b.rate * ((T.col c).copies κ).drift B| ≤
      relabelConst * b.rate * (D + Real.sqrt (D * (Nat.card κ * Real.log (Nat.card P)))) := by
  have he := T.erase_hideCost κ hc
  rw [← T.erase_hidden κ hc]
  rw [T.erase_eq κ hc] at he ⊢
  refine h.pairing_relabel hp _ _ (T.expose κ hc).erase_relabel hd ?_ ?_ hr
  · apply (T.expose κ hc).quasiLoss_equiv.trans
    exact mul_le_mul_of_nonneg_left ((T.quasiLoss_plug hc).trans hl) (by norm_num)
  · linear_combination he + 17 * hl

end Tile
end OAI.NumberTheory.Langlands
