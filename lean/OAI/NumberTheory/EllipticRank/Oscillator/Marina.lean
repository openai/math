module
public import OAI.NumberTheory.RankCircuits.Archive.Record
public import OAI.NumberTheory.EllipticRank.Oscillator.Pier

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Butterfly ScaleSeq

theorem dice_card : hcard (Dice addrBits) = addrPow := by
  unfold addrPow
  standardize; simp

instance : Testable (Dice addrBits) := by rw [testable_iff_card,dice_card]; trop

variable (z : Archive)

theorem addr_dense :
    (hcard (Dice addrBits) : ℝˢ) / (hcard (Addr z.E) : ℝˢ) =ₐ[z.main.G.v] 1 := by
  rw [dice_card]
  have e := addrExact z.E
  rw [show (1:ℝˢ) = hcard (Addr z.E) / (hcard (Addr z.E) : ℝˢ) from (div_self (by trop)).symm,
    AlmostEq,← sub_div]
  trop [addrExact z.E,active_card z.E,arch_card z.E]

theorem marina_wide :
    hcard (Addr z.E) ≤ scratchCopies ∧
    (hcard (Addr z.E) : ℝˢ) / scratchCopies =ₐ[z.main.G.v] 0 := by
  have l : (hcard (Addr z.E) : ℝˢ) ≺ₐ[z.main.G.v] scratchCopies := by
    trop [addrExact z.E,active_card z.E,arch_card z.E]
  constructor
  · have e : (hcard (Addr z.E) : ℝˢ) ≤ scratchCopies := by trop
    standardize with e; exact_mod_cast e
  · trop

theorem marina_short :
    ∃ d : ℕˢ, z.main.G.Mod d ∧ scratchCopies ≤ 2^d := by
  refine ⟨SlackN 649999995, by trop, ?_⟩
  have a : Slack 649999996 ≤ (SlackN 649999995 : ℝˢ) * hlog 2 := by trop [hlog_two]
  have b : (scratchCopies : ℝˢ) ≤ hexp (Slack 649999996) := scratchCopies_bounds.2
  standardize with a b
  have c := b.trans (Real.exp_le_exp.mpr a)
  push_cast at c
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at c
  exact_mod_cast c

theorem hasInclusion :
    ∃ (f : Dice addrBits ⟶ᵢ Addr z.E) (g : Addr z.E ⟶ᵢ Dice addrBits),
      ∀ x, g (f x) = x := by
  have e : (hcard (Dice addrBits) : ℝˢ) ≤ (hcard (Addr z.E) : ℝˢ) := by
    rw [dice_card]; exact (addrExact z.E).1
  generalize Addr z.E = A at *
  -- finiteness supplied below
  standardize with e
  norm_cast at e
  have : Finite A := Nat.finite_of_card_ne_zero (Ne.symm (ne_of_lt ((Nat.card_pos).trans_le e)))
  let := Fintype.ofFinite A
  simp only [Nat.card_eq_fintype_card] at e
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  exact ⟨f,Function.invFun f,Function.leftInverse_invFun f.injective⟩

abbrev Outer := z.Spect ×ᵢ Radix ×ᵢ Facade z.E

@[internal] def berth : HEquiv z.main.coords (Addr z.E ×ᵢ Scratch ×ᵢ z.Outer) :=
  ★(⟨fun ((v,u,((b,w,s),d)),a) => ((u,b,w),s,v,d,a),
    fun ((u,b,w),s,v,d,a) => ((v,u,((b,w,s),d)),a),
    fun _ => rfl,fun _ => rfl⟩)

def marina : Pier z.main addrBits (Addr z.E) (Scratch ×ᵢ z.Outer) where
  loc := z.berth
  send := z.hasInclusion.choose
  back := z.hasInclusion.choose_spec.choose
  read_send := z.hasInclusion.choose_spec.choose_spec
  short := by trop
  dense := z.addr_dense

end OAI.NumberTheory.RankCircuits.Archive
