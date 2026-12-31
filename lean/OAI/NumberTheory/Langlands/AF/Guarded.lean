module

public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Preserving subobjects on a generator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D : Ac} {H K : AF C D} {X Y X' Y' T : C}

def Guarded [Abel C] [Abel D] (a : Mor (H X) (K X)) : Prop :=
  ∀ s, a.Sends (H.sub s) (K.sub s)

namespace Guarded

def Square (a : Mor (H X) (K X)) (b : Mor (H Y) (K Y)) (f : Mor X Y) : Prop :=
  H.map f ≫ₐ b = a ≫ₐ K.map f

def block (a : Mor (H X) (K X)) (b : Mor (H Y) (K Y)) : Mor (H (bip X Y)) (K (bip X Y)) :=
  (H.bipIso X Y).hom ≫ₐ bip.map a b ≫ₐ (K.bipIso X Y).inv

variable {a : Mor (H X) (K X)} {b : Mor (H Y) (K Y)} {z : Mor (H T) (K T)}

theorem block_fst : Square (block a b) a fst := by
  rw [Square, block, Mor.seq_assoc, Mor.seq_assoc]
  simp

theorem block_snd : Square (block a b) b snd := by
  rw [Square, block, Mor.seq_assoc, Mor.seq_assoc]
  simp

theorem Square.seq {g : Mor T X} {f : Mor X Y}
    (h : Square z a g) (k : Square a b f) : Square z b (g ≫ₐ f) := by
  rw [Square, map_seq, map_seq, Mor.seq_assoc, k, ← Mor.seq_assoc, h, Mor.seq_assoc]

theorem block_in {f : Mor T (bip X Y)}
    (h : Square z a (f ≫ₐ fst)) (k : Square z b (f ≫ₐ snd)) :
    Square z (block a b) f := by
  unfold Square
  apply (K.bipIso X Y).hom_isIso.cancel_right.mp
  apply bip.ext_in
  · simp only [Mor.seq_assoc, bipIso_hom_fst]
    rw [← block_fst, ← Mor.seq_assoc, ← map_seq, h, map_seq]
  · simp only [Mor.seq_assoc, bipIso_hom_snd]
    rw [← block_snd, ← Mor.seq_assoc, ← map_seq, k, map_seq]

theorem Square.pair {a' : Mor (H X') (K X')} {b' : Mor (H Y') (K Y')}
    {f : Mor X X'} {g : Mor Y Y'}
    (h : Square a a' f) (k : Square b b' g) :
    Square (block a b) (block a' b') (bip.map f g) := by
  apply block_in
  · rw [map_fst]
    exact block_fst.seq h
  · rw [map_snd]
    exact block_snd.seq k

variable [Abel C] [Abel D] (eH : H.Exact) (eK : K.Exact) {f : Mor X Y}

include eH eK

theorem of_monic (hb : Guarded b) (hf : f.Monic) (sq : Square a b f) : Guarded a := by
  intro s
  have h := Mor.sends_iff_push.mp (hb (f.push s))
  rw [eH.sub_push, eK.sub_push, ← Mor.seq_push, sq, Mor.seq_push] at h
  exact Mor.sends_iff_push.mpr ((eK.map_monic hf).push_le_push.mp h)

theorem of_epic (ha : Guarded a) (hf : f.Epic) (sq : Square a b f) : Guarded b := by
  intro s
  have h := Mor.sends_iff_pull.mp (ha (f.pull s))
  rw [eH.sub_pull, eK.sub_pull, ← Mor.seq_pull, ← sq, Mor.seq_pull] at h
  exact Mor.sends_iff_pull.mpr ((eH.map_epic hf).pull_le_pull.mp h)

end Guarded

end OAI.NumberTheory.Langlands.AF
