module

public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.PhaseClauses
import OAI.Geometry.PlaneColoring.Sixfold.WheelCandidate
import OAI.Geometry.PlaneColoring.Fan.ColorSetSemantics
import OAI.Geometry.PlaneColoring.Fan.Phase
import OAI.Geometry.PlaneColoring.Cover.FourfoldDust

/-!
# The projection clauses
-/

open OAI.Tactic

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

lemma palette_surjective : Function.Surjective palette :=
  fun p => ⟨mask p, palette_mask p⟩

lemma letter_iff {p : Mask} : letter p ↔ 2 ≤ (palette p).card ∧ (palette p).card ≤ 3 := by
  rw [palette_card]
  rfl

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

@[expose]
def sample : Sample (stage l i) where
  toData := T.data
  target _ p q := T.H.Letter T.x (palette p) ∧ T.proj (palette p) = palette q

private lemma letter_of {p} (hp : T.H.Letter T.x (palette p)) : letter p :=
  letter_iff.mpr ⟨(T.world.blocker hp).card_ge, (T.world.blocker hp).card_le⟩

private lemma projects_of {p q} (hp : T.H.Letter T.x (palette p))
    (he : T.proj (palette p) = palette q) : projects p q := by
  have h := T.law _ hp
  rw [he] at h
  exact ⟨T.letter_of hp, T.letter_of h.2.1, (Mask.subset_iff ..).mpr h.1⟩

private lemma eligible_of {a d t} (h : T.possible d t a) : a ∈ T.world.letters := by
  obtain ⟨p,hp,rfl⟩ := h
  exact T.world.mem_letters.mpr (T.law _ hp.letter).2

private lemma may_valid {p d t} (h : T.possible d t (palette p)) : letter p :=
  letter_iff.mpr (T.world.letter_size (T.eligible_of h))

private lemma pick_total (d t) : ∃ q, letter q ∧ T.atLetter d t = palette q := by
  obtain ⟨q,he⟩ := palette_surjective (T.atLetter d t)
  exact ⟨q, T.may_valid ⟨_,T.f.cluster T.x d t,he.symm⟩, he.symm⟩

private lemma pick_iff (d t) (P : Palette → Prop) :
    P (T.atLetter d t) ↔ ∃ q, (letter q ∧ P (palette q)) ∧ T.atLetter d t = palette q := by
  constructor
  · intro h; obtain ⟨q,hq,he⟩ := T.pick_total d t
    exact ⟨q, ⟨hq,he ▸ h⟩, he⟩
  · rintro ⟨q, ⟨_, h⟩, he⟩
    rwa [he]

lemma sample_rules : SampleRules T.sample where
  prev := T.data_rules

  minimal p _ := by
    change (¬ palette p ∈ T.world.letters) ↔ ¬ T.H.Letter T.x (palette p) ∨ _
    rw [T.world.mem_letters]
    constructor
    · intro hn
      by_cases hp : T.H.Letter T.x (palette p)
      · obtain ⟨q,he⟩ := palette_surjective (T.proj (palette p))
        have hmin := (T.law _ hp).2
        rw [← he] at hmin
        have ne : p ≠ q := by rintro rfl; exact hn hmin
        exact .inr ⟨q, ⟨T.projects_of hp he.symm,ne⟩, hmin.1⟩
      exact .inl hp
    · rintro (hn|⟨q, ⟨⟨_,_,hs⟩,ne⟩, hq⟩) hp
      · exact hn hp.1
      · exact ne (palette_injective (hp.2 _ hq ((Mask.subset_iff ..).mp hs)).symm)
  target_total p _ := by
    constructor
    · intro hp
      obtain ⟨q,he⟩ := palette_surjective (T.proj (palette p))
      exact ⟨q, T.projects_of hp he.symm, hp, he.symm⟩
    · rintro ⟨_, _, h⟩
      exact h.1
  target_unique p q r ne _ hq hr := ne (palette_injective (hq.2.symm.trans hr.2))
  target_eligible p q _ h := by
    apply T.world.mem_letters.mpr
    rw [← h.2]
    exact (T.law _ h.1).2
  target_self p _ hp :=
    ⟨(T.world.mem_letters.mp hp).1, T.world.proj_min (T.world.mem_letters.mp hp)⟩

  may_exact d t q _ := by
    constructor
    · rintro ⟨a,ha,he⟩
      obtain ⟨p,rfl⟩ := palette_surjective a
      exact ⟨p, T.projects_of ha.letter he, ha, ha.letter, he⟩
    · rintro ⟨p,_,hp,h⟩
      exact ⟨_,hp,h.2⟩
  may_eligible d t q _ := T.eligible_of

  unanimous_def d t c hc _ := by
    change ¬ (∀ p, T.possible d t p → color c ∈ p) ↔ _
    simp only [Mask.has_iff, hc, true_and]
    push Not
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨q,rfl⟩ := palette_surjective p
      exact ⟨q,⟨T.may_valid hp,h⟩,hp⟩
    · rintro ⟨q,⟨_,h⟩,hp⟩; exact ⟨_,hp,h⟩
  unanimous_core d t c _ h p hp := by
    change Cluster _ _ _ _ _ at hp
    exact (T.law p hp.letter).1 (h _ ⟨p,hp,rfl⟩)
  sample_pick d t p q _ hp hx := by
    have he : palette p = T.f.sample T.x d t := Schema.Exactly.eq hx
    exact (congrArg T.proj he.symm).trans hp.2
  pick_may d t q _ h := ⟨_, T.f.cluster T.x d t, h⟩
  pick_total d t _ := T.pick_total d t

  here_def d t c hc _ := by
    simp only [Mask.has_iff,hc,true_and]
    exact T.pick_iff d t (fun p => color c ∈ p)
  here_neg d t c hc _ := by
    simp only [Mask.has_iff,hc,true_and]
    exact T.pick_iff d t (fun p => color c ∉ p)
  here_sub d t c _ h := (T.law _ (T.f.cluster T.x d t).letter).1 h
