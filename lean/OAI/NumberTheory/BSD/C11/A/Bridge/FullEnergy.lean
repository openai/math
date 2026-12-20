module

public import OAI.NumberTheory.BSD.C11.A.Bridge.Full
public import OAI.NumberTheory.BSD.C05.Flags.Push
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.Prob.Energy.Probe

/-!
# Energy transfer through an embedding full on regular cuts
-/

public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Degree.FullEmbedding

variable {L M : Type*} [RankLat L] [RankLat M]
variable {D : Degree L} {E : Degree M} {f : L → M}
variable (h : D.FullEmbedding E f)
include h

lemma simple_pushF {P} (hP : D.Simple P) : E.Simple (pushF f P) := by
  refine ⟨hP.simple.pushF h.embed.toPush, fun t => ?_⟩
  rw [h.embed.toPush.cut_pushF, h.reg]
  exact hP.reg _

lemma simple_surj {Q} (hQ : E.Simple Q) :
    ∃ P, D.Simple P ∧ pushF f P = Q := by
  choose g hg using fun t => h.surj (hQ.reg t)
  have eq : f ∘ g = cut Q := funext hg
  have htot : total (Obj (F M)) = total L :=
    (congrArg HeckeWeil.AR.len h.embed.top.symm).trans (h.len ⊤)
  have tail : tailLen g = tailLen (cut Q) := by
    funext t
    simp only [tailLen, htot, ← hg, h.len]
  have q := isFil_cut Q
  have ig : IsFil g := by
    refine ⟨fun s t hst => h.le_iff.mp ?_, fun t => ?_, ?_⟩
    · rw [hg, hg]
      exact q.anti hst
    · rw [h.isometry.isEmbedding.isInducing.continuousWithinAt_iff, eq]
      exact q.left t
    · rw [tail]
      exact q.tail
  obtain ⟨P,hP⟩ := exists_cut (X := F L) g ig
  refine ⟨P, ⟨?_, fun t => ?_⟩, cut_ext fun t => ?_⟩
  · refine Set.Finite.of_finite_image ?_ h.isometry.injective.injOn
    rw [hP, ← Set.range_comp, eq]
    exact hQ.simple
  · rw [hP, ← h.reg, hg]
    exact hQ.reg _
  · rw [h.embed.toPush.cut_pushF, hP, hg]

lemma spread (P) : E.spread (pushF f P) = D.spread P := by
  have hl : layer E.d (pushF f P) = layer D.d P := by
    funext t
    rw [layer, layer, h.embed.toPush.cut_pushF, h.d, h.top_deg]
  simp only [Degree.spread, ShaFiniteness.spread, hl]

lemma obj (P) : E.obj (pushF f P) = D.obj P := by
  rw [Degree.obj, Degree.obj, h.spread, h.embed.toGrade.size_pushF_sq, one_mul]

lemma bound_iff {b} : E.Bound b ↔ D.Bound b := by
  refine ⟨fun hb P hP => ?_, fun hb Q hQ => ?_⟩
  · rw [← h.obj]
    exact hb _ (h.simple_pushF hP)
  · obtain ⟨P,hP,rfl⟩ := h.simple_surj hQ
    rw [h.obj]
    exact hb _ hP

lemma finite_iff : E.Finite ↔ D.Finite := exists_congr fun _ => h.bound_iff

lemma energy : E.energy = D.energy := by
  refine congrArg sSup ?_
  ext
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    obtain ⟨P,hP,rfl⟩ := h.simple_surj hQ
    exact ⟨P,hP,(h.obj P).symm⟩
  · rintro ⟨P,hP,rfl⟩
    exact ⟨_, h.simple_pushF hP, h.obj P⟩

lemma supports {P} (hP : D.Supports P) : E.Supports (pushF f P) := by
  intro Q hQ
  obtain ⟨R,hR,rfl⟩ := h.simple_surj hQ
  rw [h.embed.pair_pushF, one_mul, h.spread]
  exact hP R hR

lemma probe (hf : D.Finite) : E.probe = pushF f D.probe := by
  refine ((h.supports hf.supports).eq_probe ?_).symm
  rw [h.energy, h.embed.toGrade.size_pushF_sq, one_mul, hf.size_sq]

end OAI.NumberTheory.BSD.Degree.FullEmbedding
