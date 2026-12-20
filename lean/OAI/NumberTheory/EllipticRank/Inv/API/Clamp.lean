module

public import OAI.NumberTheory.EllipticRank.Inv.API.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

namespace Block
variable {P : Ports} {A B : Block α P} {d : ℝ}

theorem Clamp.bounded (h : A.Clamp d) : A.t.Bounded d := h.2

theorem clamp_nil : (nil : Block α P).Clamp d :=
  ⟨fun i => Empty.elim i, Test.bounded_zero⟩

theorem Clamp.prod (h : A.Clamp d) (k : B.Clamp d) : (A.prod B).Clamp d :=
  ⟨by rintro (i|i); exact h.1 i; exact k.1 i,
    Test.bounded_add.mpr ⟨Test.bounded_pull.mpr h.bounded,Test.bounded_pull.mpr k.bounded⟩⟩

theorem clamp_pi [Fintype ι] {X : ι → Block α P} (h : ∀ i, (X i).Clamp d) :
    (pi X).Clamp d :=
  ⟨fun i => (h i.1).1 _, Test.bounded_sum.mpr fun i _ => Test.bounded_pull.mpr (h i).bounded⟩

end Block

theorem Ctx.clamp_tap {P : Ports} (c : Ctx α) {V : Type} (a : ℝ) (f : c.Ω → V) {d}
    (hd : 0 ≤ d) (ha : a ≤ d) : (c.tap (P := P) a f).Clamp d :=
  ⟨fun _ => (abs_zero.trans_le hd), Test.bounded_exact.mpr ha⟩

namespace Bundle
variable {g : Grid} {C : Catalog g} {P : Ports} {X K I : Shape g} {d : ℝ}

theorem clamp_proj (x : Bundle C (K.prod I)) (s a : ℝ)
    (hs : |s| ≤ d) (ha : a ≤ d) :
    (x.proj (P := P) s a).Clamp d :=
  ⟨fun _ => hs, Test.bounded_exact.mpr ha⟩

theorem clamp_read (x : Bundle C X) (a : ℝ) {V : Type} (f : X.Label → V)
    (hd : 0 ≤ d) (ha : a ≤ d) : (x.read (P := P) a f).Clamp d :=
  Ctx.clamp_tap _ _ _ hd ha

theorem clamp_diff (x y : Bundle C X) (hd : 1 ≤ d) :
    (x.diff (P := P) y).Clamp d :=
  clamp_read _ _ _ (zero_le_one.trans hd) hd

end Bundle

end OAI.NumberTheory.EllipticRank.Gems
