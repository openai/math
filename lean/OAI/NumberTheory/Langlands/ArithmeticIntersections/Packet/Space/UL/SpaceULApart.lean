module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ULApart

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL

open Filter Topology

variable {I : Type} {U : UFrame I} {S : I → Space} {T : Space}
  (Q : UL U S T) {a b : Mat} {x : T.pred a} {y : T.pred b}

theorem exists_apart (h : Apart x y) :
    ∃ p q, Q.cls p = x ∧ Q.cls q = y ∧ ∀ i, Apart (p i) (q i) := by
  obtain ⟨p,rfl⟩ := Q.surj x
  obtain ⟨q,rfl⟩ := Q.surj y
  obtain ⟨f,g,hf,hg,d⟩ := h.rename_family Q.small p q
  exact ⟨_,_,(Q.cls_smul f p).trans hf,(Q.cls_smul g q).trans hg,d⟩

theorem recover_apart (h : Apart x y)
    (a₁ a₂ : ∀ i, (S i).Gauge) :
    ∃ p q, Q.cls p = x ∧ Q.cls q = y ∧ (∀ i, Apart (p i) (q i)) ∧
      Tendsto (fun i => a₁ i (p i)) U.f (𝓝 (Q.gauge a₁ x)) ∧
      Tendsto (fun i => a₂ i (q i)) U.f (𝓝 (Q.gauge a₂ y)) := by
  obtain ⟨p,rfl,hp⟩ := (Q.gauge_ul a₁).recover x
  obtain ⟨q,rfl,hq⟩ := (Q.gauge_ul a₂).recover y
  obtain ⟨f,g,hf,hg,d⟩ := h.rename_family Q.small p q
  exact ⟨_,_,(Q.cls_smul f p).trans hf,(Q.cls_smul g q).trans hg,d,
    by simpa, by simpa⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL
