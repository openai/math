module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Test
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Spec

/-!
# Exact upgrades by saturation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet C08.Approx

/-- Any epi splits after amplification. -/
def EpiLift (C : Sheet) [C.Tensor] [C.Length] : Prop :=
  ∀ f : C.Arr, f.Epi →
  ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ (g :ₒ f.tgt * S ⟶ f.src * S) ∧
    (f * S.id) ⊚ g = (f.tgt * S).id

def ColComm {C : Sheet} [C.Tensor] [C.Rectangle] {B H : C.Ob}
    (d : (B * B * H).End) : Prop :=
  Commute ((Slot.test₁ B H).op d) ((Slot.test₂ B H).op d)

/-- Saturated form of ApproxComm. -/
def ExactComm (C : Sheet) [C.Tensor] [C.Length] [C.Rectangle] : Prop :=
  ∀ (G : Type) [MetricSpace G] [CompactSpace G] [Group G], Bi G →
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (I : Type) [Fintype I] [Nonempty I], ∃ α : ℝ, 0 < α ∧
  ∀ (X : C.Ob) (p : I → (X * X).End) (k : I → G),
    0 < X.rk → CompleteOrthogonalIdempotents p → Flat δ α X p k →

  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (n : J ↪ ℕ) (v : J → G)
    (S H : C.Ob) (d : (X * S * (X * S) * H).End),
    S.rk = 1 ∧ H.rk = 1 ∧ Reads ε X p k n v S H d ∧
    ColComm d ∧ ColComm ((Slot.revTest _ _).op d)

end OAI.NumberTheory.BSD.RADCOM.Split
