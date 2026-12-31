module

public import OAI.NumberTheory.Langlands.Orch

/-! # Sound comparisons -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A C D : Ac.{0}} [Tensor A]

lemma from_orch {s : ActionA C A} (h : s.Coherent) :
    ∃ S : Orch C A, ∃ u : S.Sound, s = S.action u := by
  refine ⟨s.orch,sound h,?_⟩
  have go (g : ∀ {X Y a b}, Mor X Y → Mor a b → Mor (s X a) (s Y b)) (e : @g = @s.map)
      (p q r t u v) :
      s = ⟨⟨s.obj,@g,p,q,r,t⟩,s.assoc,u,s.unit,v⟩ := by
    subst g
    rfl
  unfold Orch.action
  apply go
  funext X Y a b f g
  change s.map f (aid _) ≫ₐ s.map (aid _) g = _
  rw [← s.map_seq, Mor.seq_aid, Mor.aid_seq]

lemma Coherent.of_all {s : ActionA C A} (h : s.Coherent)
    {t : ActionA D A} {i : AF C D}
    (m : s.ModData t i) (e : ∀ y, ∃ x, Nonempty (IsoA (i x) y)) : t.Coherent := by
  apply coherent_of_ext
  intro f g α β hh
  ext y
  obtain ⟨x,⟨j⟩⟩ := e y
  apply ((f.iso j).hom_isIso.cancel_left).mp
  rw [AF.iso_hom, AT.natural, AT.natural, hh (i x) ((h.on x).map m.promote)]

open Orch

variable {S : Orch C A} {T : Orch D A} {s : S.Sound} {t : T.Sound}
  {i : AF C D}

def ModData.soundBridge (m : (S.action s).ModData (T.action t) i) :
    S.Bridge T i where
  square a := ⟨⟨fun x => m.move x a, fun f => by
    have h := m.natural f (aid a)
    rw [action_aid,action_aid] at h
    exact h⟩⟩
  map f x := by
    have h := m.natural (aid x) f
    rw [AF.map_aid, action_aid_left, action_aid_left] at h
    exact h
  assoc a b x := by
    have h := m.assoc x a b
    erw [action_aid, ← Mor.seq_assoc] at h
    exact h.symm
  unit x := (Mor.seq_aid _).trans (m.unit x).symm

end OAI.NumberTheory.Langlands.ActionA
