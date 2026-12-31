module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Path
public import OAI.NumberTheory.Langlands.TensorMeasured
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Compiling finitely many words to paths on a common gate -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Gate

open scoped Ac
open Filter

variable {N I L : Ac.{0}} [Tensor N] [Tensor I] [Tensor L]
  {i : TFun N I} {l : TFun N L}

instance : Preorder (Gate l) where
  le a b := ∃ (f : Mor a.U b.U) (g : Mor b.V a.V), a.arrow = l.map f ≫ₐ b.arrow ≫ₐ l.map g
  le_refl a := ⟨aid _,aid _,by simp⟩
  le_trans a b c := by
    rintro ⟨f,g,h⟩ ⟨p,q,k⟩
    exact ⟨f ≫ₐ p,q ≫ₐ g,by rw [h,k]; simp⟩

private def plus (a b : Gate l) : Gate l where
  U := bip a.U b.U
  V := bip a.V b.V
  arrow :=
    (l.map bip.fst ≫ₐ a.arrow ≫ₐ l.map bip.inl) +
    (l.map bip.snd ≫ₐ b.arrow ≫ₐ l.map bip.inr)

private theorem left (a b : Gate l) : a ≤ plus a b := by
  refine ⟨bip.inl,bip.fst,?_⟩
  dsimp [plus]
  rw [← Mor.seq_assoc,Mor.seq_add,
    ← Mor.seq_assoc (l.map bip.inl), ← l.map_seq,bip.inl_fst,l.map_aid,Mor.aid_seq,
    ← Mor.seq_assoc (l.map bip.inl), ← l.map_seq,bip.inl_snd,l.map_zero,
    Mor.zero_seq,add_zero,Mor.seq_assoc,← l.map_seq]
  simp

private theorem right (a b : Gate l) : b ≤ plus a b := by
  refine ⟨bip.inr,bip.snd,?_⟩
  dsimp [plus]
  rw [← Mor.seq_assoc,Mor.seq_add,
    ← Mor.seq_assoc (l.map bip.inr), ← l.map_seq,bip.inr_fst,l.map_zero,Mor.zero_seq,
    ← Mor.seq_assoc (l.map bip.inr), ← l.map_seq,bip.inr_snd,l.map_aid,
    Mor.aid_seq,zero_add,Mor.seq_assoc,← l.map_seq]
  simp

instance : Nonempty (Gate l) := ⟨⟨0,0,0⟩⟩
instance : IsDirectedOrder (Gate l) := ⟨fun a b => ⟨_,left a b,right a b⟩⟩

theorem compiles {X Y} (p : Word i l X Y) :
    ∀ᶠ g : Gate l in atTop, ∃ s, Compiles g s p := by
  induction p with
  | act f => exact .of_forall fun _ => ⟨.act f,fun _ => rfl⟩
  | add p q h k =>
    filter_upwards [h,k] with g ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s.add t,fun r => congrArg₂ _ (hs r) (ht r)⟩
  | seq p q h k =>
    filter_upwards [h,k] with g ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s.seq t,fun r => congrArg₂ _ (hs r) (ht r)⟩
  | @low X Y p =>
    filter_upwards [eventually_ge_atTop (⟨X,Y,p⟩ : Gate l)] with g ⟨f,v,h⟩
    change p = _ at h
    refine ⟨.seq (.act (i.map f)) (.seq .gate (.act (i.map v))),?_⟩
    intro _ _ r
    change r.active.cast (i.map f) ≫ₐ r.low.cast g.arrow ≫ₐ
      r.active.cast (i.map v) = r.low.cast p
    rw [h]
    simp only [Arm.cast_seq,Arm.cast_map]

theorem exists_pos [Abel N] [Measured N] [TensorMeasured N] {P : Gate l → Prop}
    (h : ∀ᶠ g in atTop, P g) : ∃ g, 0 < len N g.V ∧ P g := by
  obtain ⟨a,h⟩ := eventually_atTop.mp h
  let b : Gate l := ⟨0,tUnit _,0⟩
  refine ⟨_,?_,h _ (left a b)⟩
  change 0 < len N (bip a.V (tUnit _))
  rw [Length.bip,len_tUnit]
  exact add_pos_of_nonneg_of_pos ((len _).nonneg _) zero_lt_one

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Gate
