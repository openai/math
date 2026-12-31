module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Sb.Prod

/-!
# Degree and retractions
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac

variable {R : Arith} {A B : R.Bundle}

theorem Integral.d_retract_sup {f : Mor A.gen B.gen} {g : Mor B.gen A.gen}
    (hf : A.Integral B f) (hg : B.Integral A g) (e : f ≫ₐ g = aid _) (X : A.Cut)
    {Y : B.Cut} (h : Y ≤ g.ker) :
    B.d (f.push X ⊔ Y) = A.d X + B.d Y := by
  have hp : g.push Y = ⊥ := bot_unique (Mor.push_le_iff.mpr (by rwa [Mor.pull_bot]))
  have hk : f.pull g.ker = ⊥ := by rw [← Mor.ker_seq, e, Mor.ker_aid]
  apply le_antisymm
  · have hi : (f.push X ⊔ Y) ⊓ g.ker = Y := by
      rw [sup_comm, sup_inf_assoc_of_le _ h, ← Mor.push_inf_pull, hk]
      simp
    have := hg.exchange (f.push X ⊔ Y) ⊥
    rwa [d_bot, add_zero, sup_bot_eq, Mor.push_sup, ← Mor.seq_push, hp, sup_bot_eq, e,
      Mor.aid_push, Mor.pull_bot, hi] at this
  · have := hf.exchange X Y
    rwa [bot_unique ((f.pull_mono h).trans hk.le), inf_bot_eq, d_bot, add_zero] at this

theorem Integral.d_retract {f : Mor A.gen B.gen} {g : Mor B.gen A.gen}
    (hf : A.Integral B f) (hg : B.Integral A g) (e : f ≫ₐ g = aid _) (X : A.Cut) :
    B.d (f.push X) = A.d X := by
  simpa using hf.d_retract_sup hg e X bot_le

variable (A B)

theorem d_map_iso (e : IsoA A.obj B.obj) (X : A.Cut) :
    B.d ((A.map B e.hom).push X) = A.d X :=
  (integral_map A B _).d_retract (integral_map B A e.inv) (A.mapIso B e).hom_inv X

theorem d_prod (X : A.Cut) (Y : B.Cut) :
    (A.bip B).d (X.prod Y) = A.d X + B.d Y := by
  have h₁ : A.Integral (A.bip B) bip.inl := ⟨_, map_inl ..⟩
  have h₂ : B.Integral (A.bip B) bip.inr := ⟨_, map_inr ..⟩
  have e : X.prod Y = bip.inl.push X ⊔ bip.inr.push Y :=
    eq_of_forall_ge_iff fun _ => by rw [Sb.prod_le, sup_le_iff, Mor.push_le_iff, Mor.push_le_iff]
  rw [e, h₁.d_retract_sup ⟨_, map_fst ..⟩ (bip.inl_fst ..),
    h₂.d_retract ⟨_, map_snd ..⟩ (bip.inr_snd ..)]
  rw [Mor.push_le_iff, ← Mor.ker_seq, bip.inr_fst, Mor.ker_zero]
  exact le_top

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
