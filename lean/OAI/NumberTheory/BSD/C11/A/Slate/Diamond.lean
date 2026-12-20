module

public import OAI.NumberTheory.BSD.C11.A.Slate.LawSpec
import OAI.NumberTheory.BSD.Prob.Degree.Law

/-!
# Rectangle rules for bundle-law variance

Mass, mean, and the modular diamond identity; comparison
to the visible call.
-/

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C11.Slate.LawSpec

variable {G : Stage} [G.Tensor] [G.Full] {X : G.Obj} {ι : Type}
variable {S : Slate X ι} {β : Set.Ioc (0:ℝ) 1}
variable (hs : S.LawSpec β)
variable (w : Word X ι) (x : QCol w.axis)
variable {a b : w.obj.Cut} (ha : (S.col w).base.reg a)
  (hb : (S.col w).base.reg b)
include hs ha hb

public lemma diamond (h : let D := (S.col w).base.probe x
      D.d a + D.d b = D.d (a ⊓ b) + D.d (a ⊔ b)) :
    S.bLaw w x (a ⊓ b) a = S.bLaw w x b (a ⊔ b) := by
  obtain ⟨_, _, _, H, hi, -, m, -, e⟩ := hs.model w x
  let D := (S.col w).base.probe x
  have h₁ := D.reg_inf ha hb
  have h₂ := D.reg_sup ha hb
  rw [e _ _ h₁ ha inf_le_left, e _ _ hb h₂ le_sup_right, hi.inf, hi.sup]
  apply H.lawBetween_diamond_eq (m _ ha).1 (m _ hb).1
  rw [← hi.inf, ← hi.sup, (m _ ha).2, (m _ hb).2, (m _ h₁).2, (m _ h₂).2]
  exact h

variable (hab : a ≤ b)
include hab

public lemma mass : (S.bLaw w x a b).mass = len b - len a := by
  obtain ⟨_, _, _, _, hi, hc, m, -, e⟩ := hs.model w x
  rw [e a b ha hb hab, hc.mass_lawBetween (m _ ha).1 (hi.mono hab) (m _ hb).1,
    hi.len_eq, hi.len_eq, one_mul, one_mul]

public lemma mean : (S.bLaw w x a b).mean =
    ((S.col w).base.probe x).d b - ((S.col w).base.probe x).d a := by
  obtain ⟨_, _, _, _, hi, hc, m, -, e⟩ := hs.model w x
  rw [e a b ha hb hab, hc.mean_lawBetween (m _ ha).1 (hi.mono hab) (m _ hb).1,
    (m _ ha).2, (m _ hb).2]

public lemma call_le (t : ℝ) :
    ((S.col w).base.probe x).callBetween a b t ≤ (S.bLaw w x a b).call t := by
  obtain ⟨_, _, _, H, hi, hc, m, -, e⟩ := hs.model w x
  rw [e a b ha hb hab, hc.call_lawBetween (m _ ha).1 (hi.mono hab) (m _ hb).1]
  refine Degree.callBetween_le _ ha hab fun c hc h₁ h₂ => ?_
  have h := H.le_callBetween (m _ hc).1 (hi.mono h₁) (hi.mono h₂) t
  rwa [(m _ hc).2, (m _ ha).2, hi.len_eq, hi.len_eq, one_mul, one_mul] at h

end OAI.NumberTheory.BSD.C11.Slate.LawSpec
