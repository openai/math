module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Valid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Density.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Ray primes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof

open Common
open Nat (Primes)

open Filter Topology
variable [Palette]

theorem often : ∀ᶠ q in cofinite, Sound q := refE.eventually_goodAt

private lemma conjugate_mem (g t : GalAbs ℚ) : t * g * t⁻¹ ∈ gSub ↔ g ∈ gSub := by
  rw [← gChar_eq_one, ← gChar_eq_one, map_mul,map_mul,map_inv,
    mul_comm (gChar t), mul_inv_cancel_right]

theorem exists_inert (S : Finset Primes) : ∃ q ∉ S, IsInert q := by
  have h : ∀ᶠ g in 𝓝 qbarConj, g ∉ gSub := gSub.isClosed.isOpen_compl.mem_nhds conj_not_mem
  have n : ∀ᶠ q in cofinite, q ∉ S := by simp
  obtain ⟨q,⟨t,ht⟩,h1,h2⟩ :=
    ((P1.Density.frequent h).and_eventually (n.and often)).exists
  exact ⟨q,h1,h2,(conjugate_mem ..).not.mp ht⟩

theorem catch_prime {d : ℕ} [NeZero d] {a : Gauss ℤ} (ha : MainAt d a) :
    ∃ (w : FPlace gField) (π : Gauss ℤ), Sailing w π ∧ ¬ w.p.val ∣ d ∧
      gCast (ZMod d) π = gCast _ a := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨g,hg,rfl⟩ := chip_onto b
  have mem : ∀ᶠ x in 𝓝 g, x ∈ gSub := gSub.isOpen.mem_nhds hg
  have lc := (IsLocallyConstant.iff_eventually_eq _).mp (lc_betaMod d) g
  have hgt : ∀ᶠ q : Primes in cofinite, d < q.val :=
    Subtype.val_injective.tendsto_cofinite.eventually
      (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop d)
  obtain ⟨q,⟨t,hf,e⟩,hq,gt⟩ :=
    ((P1.Density.frequent (mem.and lc)).and_eventually (often.and hgt)).exists
  have hd := Nat.not_dvd_of_pos_of_lt (NeZero.pos d) gt
  rw [conjugate_mem] at hf
  rw [betaMod_conjugate _ _ hf] at e
  have k := key_split hq (fun i => i.frob hf) hd
  obtain ⟨w, hw, f⟩ : ∃ w : FPlace gField, w.p = q ∧ key d w.arithFrob = betaMod d g := by
    rw [← e]
    by_cases ht : t ∈ gSub
    · rw [skewU_pos ht]
      exact ⟨_,p_sheet ..,k.1⟩
    rw [skewU_neg ht]
    exact ⟨_,p_sheet ..,k.2⟩
  subst q
  obtain ⟨π,hπ⟩ := exists_sailing w hq
  refine ⟨w,π,hπ,hd,?_⟩
  rw [hb, val_chip, ← f]
  exact (hπ.betaMod hd).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof
