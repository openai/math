module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.DeskBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Stack factorization for the secant criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

section
variable {K C : Ac} [Abel C] [Measured C] (F : AF K C) {X Y Z : K}

private theorem rk_projections (f : Mor (F X) (F (bip Y Z))) :
    (len C).rk f ≤ (len C).rk (f ≫ₐ F.map bip.fst) + (len C).rk (f ≫ₐ F.map bip.snd) := by
  have e : ((f ≫ₐ F.map bip.fst) ≫ₐ F.map bip.inl) + ((f ≫ₐ F.map bip.snd) ≫ₐ F.map bip.inr)
      = f := by
    rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_add, F.map_bip_total, Mor.seq_aid]
  exact ((congrArg (len C).rk e).ge.trans ((len C).rk_add_le ..)).trans
    (add_le_add ((len C).rk_seq_le_left ..) ((len C).rk_seq_le_left ..))

end

namespace Desk

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}

def residueRank (P : Desk t) (f : P.arr X Y) := (len H.C).rk (P.res.map f)

structure Stack (f : P.arr X Y) (g : P.arr X Z) where
  R : K
  A : P.arr X R
  x : P.arr R Y
  y : P.arr R Z
  first : A ≫ₐ x = f
  second : A ≫ₐ y = g
  upper : G.rank R ≤ G.rank X
  lower : G.rank R ≤ P.residueRank x + P.residueRank y

theorem stack [G.Sound] [H.Sound] (h : P.Charted) (f : P.arr X Y) (g : P.arr X Z) :
    Nonempty (Stack f g) := by
  let u : P.arr X (bip Y Z) := (f ≫ₐ P.ob.map bip.inl) + (g ≫ₐ P.ob.map bip.inr)
  obtain ⟨c⟩ := h.column (P.ink.map u).range
  have e : (u ≫ₐ c.b) ≫ₐ c.e = u := (Mor.seq_assoc ..).trans (c.project u le_rfl)
  refine ⟨⟨c.R, u ≫ₐ c.b, c.e ≫ₐ P.ob.map bip.fst, c.e ≫ₐ P.ob.map bip.snd,
    ?_, ?_, ?_, ?_⟩⟩
  · rw [← Mor.seq_assoc _ c.e, e]
    unfold u
    rw [Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc, ← P.ob.map_seq, ← P.ob.map_seq]
    simp
  · rw [← Mor.seq_assoc _ c.e, e]
    unfold u
    rw [Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc, ← P.ob.map_seq, ← P.ob.map_seq]
    simp
  · rw [← c.len_range, ← G.len_eq]
    exact (len G.C).rk_le_src _
  · have hm : P.res.map c.e ≫ₐ P.res.map c.b = aid _ := by
      rw [← P.res.map_seq, c.split, P.res.map_aid]
    rw [← rank_eq t, ← H.len_eq, ← (len H.C).rk_monic (split_monic hm), residueRank,
      residueRank, P.res.map_seq, P.res.map_seq, P.res.map_map, P.res.map_map]
    exact rk_projections H.F _

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
