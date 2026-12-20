module
public import OAI.NumberTheory.BSD.Cat.Joint
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.Cat.JointFun
import OAI.NumberTheory.BSD.C03.Slope.HN

/-!
# Joint generation and slopes
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC} {ι : Type*} {B : A.Bundle} {D : ι → A.Bundle}

theorem jointEpi_fiber [Finite ι] (f : ∀ i, D i ⟶ᵦ B)
    (h : JointEpi (fun i => (f i).obj)) : JointEpi (fun i => (f i).fiber) :=
  h.link (fun i => (D i).link) B.link (fun i => (f i).comm)

theorem jointMono_fiber [Finite ι] (f : ∀ i, B ⟶ᵦ D i)
    (h : JointMono (fun i => (f i).obj)) : JointMono (fun i => (f i).fiber) :=
  h.link B.link (fun i => (D i).link) (fun i => (f i).comm)

theorem jointMono_of_fiber (f : ∀ i, B ⟶ᵦ D i)
    (h : JointMono (fun i => (f i).fiber)) : JointMono (fun i => (f i).obj) := by
  intro U hU
  have h0 := h (B.generic U) (fun i => (B.generic_mono (hU i)).trans_eq (f i).generic_ker)
  exact B.free U (by rw [← B.len_generic, h0, Obj.Cut.len_bot])

variable {s : ℝ}

theorem slopesGE_of_jointEpi (hD : ∀ i, (D i).SlopesGE s)
    {f : ∀ i, (D i).fiber ⟶ₒ B.fiber}
    (hint : ∀ i, (D i).Integral B (f i))
    (hf : JointEpi f) : B.SlopesGE s :=
  B.weak_eq_top.mp <| hf _ fun i => (hint i).range_le_weak (hD i)

theorem slopesLE_of_jointMono (hD : ∀ i, (D i).SlopesLE s)
    {f : ∀ i, B.fiber ⟶ₒ (D i).fiber}
    (hint : ∀ i, B.Integral (D i) (f i))
    (hf : JointMono f) : B.SlopesLE s :=
  B.strict_eq_bot.mp <| hf _ fun i => (hint i).strict_le_ker (hD i)

end OAI.NumberTheory.BSD.AC.Bundle
