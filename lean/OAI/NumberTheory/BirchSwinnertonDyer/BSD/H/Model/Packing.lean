module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cube

/-! Tapes read in the cube of a fixed integral basis. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter NumberField

namespace BSD.H.Model
open P2 P2.Count

variable {σ : Scale}
variable {K ι : Type} [Field K] [NumberField K]
variable (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) [NeZero n]

lemma card_letter : Nat.card (Letter K n) = n ^ Module.finrank ℚ K := by
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,card_idx]

lemma exists_read (z : Letter K n) : ∃ x, InCube b n x ∧ stamp K n x = z := by
  obtain ⟨x,hx,y,h⟩ := InCube.exists_mod b n (NeZero.pos _) (readLetter K n z)
  have e := (stamp_eq_zero ..).mpr (show ∃ y, readLetter K n z - x = n • y from
    ⟨y,h.trans (nsmul_eq_mul ..).symm⟩)
  rw [map_sub,stamp_readLetter,sub_eq_zero] at e
  exact ⟨x,hx,e.symm⟩

def cubeRead (z : Letter K n) := (exists_read b n z).choose

lemma cubeRead_mem (z) : InCube b n (cubeRead b n z) := (exists_read b n z).choose_spec.1

@[simp] lemma stamp_cubeRead (z) : stamp K n (cubeRead b n z) = z :=
  (exists_read b n z).choose_spec.2

lemma cubeRead_injective : Function.Injective (cubeRead b n) :=
  Function.LeftInverse.injective (stamp_cubeRead b n)

lemma cubeRead_stamp {x} (hx : InCube b n x) :
    cubeRead b n (stamp K n x) = x := by
  let y := cubeRead b n (stamp K n x)
  obtain ⟨z,hz⟩ := (stamp_eq_zero K n (y-x)).mp (by rw [map_sub,sub_eq_zero]; exact stamp_cubeRead ..)
  exact (cubeRead_mem b n _).unique hx ⟨z,hz.trans (nsmul_eq_mul ..)⟩

variable (c : Coords σ) (N : Radix σ)

abbrev cubeReadList (i) (z : spool K c N i) : c i → 𝓞 K :=
  fun j => cubeRead b _ (z j)

@[simp] lemma pack_cubeReadList (i z) : pack K c N i (cubeReadList b c N i z) = z :=
  funext fun _ => stamp_cubeRead ..

lemma cubeRead_cost : cost σ (fun i z => unpack K c N i z - cubeReadList b c N i z) = 0 := by
  obtain ⟨C,hC⟩ := InCube.bound b (coef K).toLinearMap.toAddMonoidHom
  have h := cost_carry K c N (cubeReadList b c N) C (Eventually.of_forall fun i z j k =>
    hC _ _ (cubeRead_mem b _ _) k)
  change cost σ (fun i z => unpack K c N i (pack K c N i (cubeReadList b c N i z)) -
    cubeReadList b c N i z) = 0 at h
  simpa only [pack_cubeReadList] using h

variable (p : Nat.Primes) (x : ℝ)

abbrev cubeDigit (i) (z : spool K c N i) : digits K c p x i :=
  pack K c _ i (cubeReadList b c N i z)

open CountCat

lemma cubeDigit_rep : Rep (digit K c N p x) (cubeDigit b c N p x) := by
  apply (digit_rep ..).congr
  have h := (cost_map_le σ _ (fun i => pack K c (pRadix σ p x) i)).trans
    (cubeRead_cost b c N).le
  exact le_antisymm (by simpa only [map_sub] using! h) zero_le

end BSD.H.Model

end OAI.NumberTheory.BirchSwinnertonDyer
