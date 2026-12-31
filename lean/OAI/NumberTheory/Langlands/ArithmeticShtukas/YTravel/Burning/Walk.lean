module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
# The root gap through a walk

For one visibility face F. Need kindling (backing) for this face on all covering decks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
open LatticeModifications Pair Supply Oriel PIT Emission XP _root_.CategoryTheory DG Filter
open scoped Ac

open Travel

variable [Serre.Available.{0}] {I : Type} {L : Ac.{0}} [Tensor L]
    {U : UFrame I} {S : Theme I} {x : Years L S}
    {b : x.Buttons} {s : ℕ → ℕ} {A : S.Patch} {t : Narrow x}
    {F H : Face} {β : TempoBand U}

structure Burning (U : UFrame I) (b : x.Buttons) (s : ℕ → ℕ)
    (A : S.Patch) (t : Narrow x) (F H : Face) : Prop where
  aligned : Aligned U b s t F
  kindled {d : Deck U} {m : S.Records} :
    d.Under H → d.Covers F → A.OK d m → Kindled U b s t F m

namespace Burning
variable (z : Burning U b s A t F H) (h : x.Ground β b s A F H)
include z h

omit [Serre.Available] in
lemma station {d g m} (i : ((A.sector U F H).zone β).Station d g m) :
    Kindled U b s t F m := by
  refine z.kindled ((h.era.under i.toLayout).mono i.pal.2).toUnder ?_ i.works
  intro a k
  obtain ⟨_,l,_,e⟩ := i.small a k
  rw [← e]
  exact l.1

variable [Theme.GrowLaw] [WhAPI] [BureauAPI] [TileAPI] [RootAPI]
    {c : Seal.Mode} (l : (bareDepot L c).BasicLaw)
    (hc : c.up) {y : ℚ} (y0 : 0 ≤ y)
include l hc y0

private lemma tile {i j : S.Pad U} {m}
    (e : ((A.sector U F H).zone β).Tile i j m) :
    Carries (rootGap U b s c t F i.data y) (rootGap U b s c t F j.data y)
      ((bareDepot L c).walk x A F H i j) := by
  have g := h.step l e
  have src := z.station h e.src
  have tgt := z.station h e.tgt
  have d := z.station h e.station
  have a := carries_incl hc y0 g.left src d z.aligned
  have k := carries_incl hc y0 g.right tgt d z.aligned
  have := g.iso
  have f := a.comp k.symm
  rw [← g.eq,Category.assoc,IsIso.hom_inv_id,Category.comp_id] at f
  exact f

lemma walk {i j : S.Pad U} (hi : A.Fits β F H i) (hj : A.Fits β F H j)
    (tempo : i.tempo ≤ j.tempo) :
    Carries (rootGap U b s c t F i.data y) (rootGap U b s c t F j.data y)
      ((bareDepot L c).walk x A F H i j) := by
  refine Tram.Road.rec (motive := fun i j f _ =>
    Carries (rootGap U b s c t F i.data y) (rootGap U b s c t F j.data y) f)
    (edge := fun e => ?_) (refl := fun _ => .id)
    (symm := ?_) (trans := ?_)
    ((h.tracks l).road hi hj tempo)
  · rw [← (h.tracks l).edge e]
    exact z.tile h l hc y0 e
  · intro i j f _ _ _ p
    exact p.symm
  · intro i j k f g _ _ p q
    exact p.comp q

end Burning

end OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel
