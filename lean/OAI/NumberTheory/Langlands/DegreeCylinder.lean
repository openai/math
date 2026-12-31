module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.DegreeReverse

/-!
# Cylinder degree formula on all cuts in an ambient category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  {P : IndepPair L M N} {D : Degree L} {E : Degree M} {H : Degree N}

theorem LeftLower.eq_of_tiltUpper (h : P.LeftLower D E H)
    (hu : ∀ J, P.TiltUpper D E H J []) (a : L) :
    H (P.left a) = D a * ↑(rk (⊤ : M)) + E ⊤ * ↑(rk a) := by
  have hp : P.PinUpper D E H a a :=
    pinUpper_of_tilt fun _ => hu _
  refine le_antisymm hp.left_le ?_
  by_cases ha : D a = ⊥
  · by_cases hb : 0 < rk (⊤ : M)
    · rw [ha, EReal.bot_mul_coe_of_pos hb, EReal.bot_add]
      exact bot_le
    have hz : (⊤ : M) = ⊥ := (eq_of_le_of_rk_ge bot_le (by simpa using hb)).symm
    rw [← P.rect_top a, hz]
    simp
  · exact h a ha

end IndepPair

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Ambient R] (A B : R.Bundle)

theorem tiltUpper (J : CutTilt A.Cut) (K : CutTilt B.Cut) :
    (Sb.pair A.gen B.gen).TiltUpper A.degree B.degree (A.tensor B).degree J K := by
  have hu : ∀ {D E H}, A.Perturbation B D E H → D.CallUpper E H := by
    rintro _ _ _ ⟨_, _, _, h, hf, hg, rfl, rfl, rfl⟩
    exact A.callUpper_tilt B h hf hg
  refine hu ((A.stable_perturbation B).cylinders ?_ J K)
  exact ⟨_, _, _, .nil, by simp, by simp, (tilt_nil ..).symm,
    (tilt_nil ..).symm, (tilt_nil ..).symm⟩

theorem degree_left (X : A.Cut) :
    (A.tensor B).degree ((Sb.pair A.gen B.gen).left X) =
      A.degree X * ↑(Ranked.rk (⊤ : B.Cut)) + B.degree ⊤ * ↑(Ranked.rk X) :=
  (A.rectRule B).leftLower.eq_of_tiltUpper (fun _ => A.tiltUpper B _ _) X

theorem degree_right (Y : B.Cut) :
    (A.tensor B).degree ((Sb.pair A.gen B.gen).right Y) =
      B.degree Y * ↑(Ranked.rk (⊤ : A.Cut)) + A.degree ⊤ * ↑(Ranked.rk Y) :=
  (A.rectRule B).swap.leftLower.eq_of_tiltUpper (fun _ => (A.tiltUpper B _ _).swap) Y

end ArithmeticIntersections.Arith.Bundle

end OAI.NumberTheory.Langlands
