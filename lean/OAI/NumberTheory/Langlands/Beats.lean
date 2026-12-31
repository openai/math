module

public import OAI.NumberTheory.Langlands.Prism.JBill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Series.CopiesSync
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver.Pulse
public import OAI.NumberTheory.Langlands.Search.LocalCompartmentPlus.LocalPlus
public import OAI.NumberTheory.Langlands.ResonanceBridge
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! # Through repetition to the compartment -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Receiver Search

section
variable {L M N : Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N]
    {r : RankHom L M} {D : Degree L} {E : Degree M} {F : Degree N}
    {H : Score M → Score N}

public lemma RankHom.Detects.beats (h : r.Detects D E) (hb : Beats H E F) :
    Beats (fun x => H (r.mapScore x)) D F := by
  intro f hf
  dsimp only
  rw [(h.add_score hf).hn]
  exact hb _ (hf.mapScore r)
end

variable {I : Type*} [Finite I] {J : Type} {n : J → ℝ} {R : AR n} {σ : R.Stationary}
    {v : J} {X Y : R.C}

private lemma adjusts {P : R.Room σ v X} {f : Score (Sb (R.gen X))} {D} {a b}
    (hf : f.InRange a b) (hab : a ≤ b)
    (h : P.prism.Adjusts (R.degree X) (n v) (P.prism.send f) D) (x) :
    D x = R.d X x + ↑(n v * (a * rk x + R.bill v X (f.addConst (-a)) x)) := by
  have hg := hf.addConst (-a)
  rw [add_neg_cancel] at hg
  rw [h, P.prism.J_bill hf hab, P.prism_bill hg.bounded hg.1]
  rfl

variable {N : Type} [CompleteLattice N] [Ranked N]
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {o : Z} {Q : Prism N o}
    {F : Degree N} {Λ : ℝ}

public lemma Search.LocalCompartmentPlus.charged {P : R.Room σ v Y} {H} {T}
    (c : LocalCompartmentPlus Λ (R.degree Y) F H (n v) P.prism Q T)
    {f : Score (Sb (R.gen Y))} (hf : f.Bounded) :
    ∃ E F', P.prism.Adjusts (R.degree Y) (n v) (P.prism.send f) E ∧
      Q.Adjusts F (n v) (Q.send (H f)) F' ∧ Beats H E F' := by
  rw [← c.send hf]
  apply c.joint_hn
  obtain ⟨b,hb,hf⟩ := hf.exists_inRange
  exact ⟨b,P.prism.send_mem hf⟩

namespace ArithmeticIntersections.First.Series

variable (S : Series I X Y)

local notation "r" => up (S.map R.gen)

public lemma charged
    {B : R.Room σ v X} {P : R.Room σ v Y} {H} {T}
    (c : LocalCompartmentPlus Λ (R.degree Y) F H (n v) P.prism Q T)
    {f : Score (Sb (R.gen X))} (hf : f.Bounded)
    {D} (hd : B.prism.Adjusts (R.degree X) (n v) (B.prism.send f) D) :
    ∃ F', Q.Adjusts F (n v) (Q.send (H ((r).mapScore f))) F' ∧
      Beats (fun x => H ((r).mapScore x)) D F' := by
  obtain ⟨E,F',he,hq,hb⟩ := c.charged (hf.mapScore r)
  refine ⟨_,hq, RankHom.Detects.beats ?_ hb⟩
  obtain ⟨b,hb,hg⟩ := hf.exists_inRange
  have hl : -b ≤ b := by linarith
  refine S.detects_bill R (hf.addConst _) (adjusts hg hl hd) ?_
  rw [RankHom.mapScore_addConst]
  exact adjusts (hg.mapScore r) hl he

end ArithmeticIntersections.First.Series
end OAI.NumberTheory.Langlands
