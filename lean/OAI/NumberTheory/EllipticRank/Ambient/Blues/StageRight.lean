module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Audition

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open DeskTheory

namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)
  {B : P.Shape} (x : P.Ore B)

/-- Line at a listening map on a physical floor. -/
abbrev voiced (f : B.Hom S) : (P.floor x).Ω → F.Line :=
  F.replay ∘ P.hear x f

lemma voiced_record (f : B.Hom S) (a) :
    F.record (F.voiced x f a) = P.hear x f a :=
  F.record_replay _

variable {x}

/-- Identify an active constituent. As in Audition. -/
lemma active {k g} {l : Flyer P.toScenery}
    (m : Projects x (F.lot k) g)
    (stamp : l.Print (P.item k).sku P.tix) (cover : P.Curtained)
    (j : F.T) :
    ∃ (i : (P.floor x).I)
      (s : P.theater.P.flow.Sym ((P.floor x).desk i) → P.Satchel.Label)
      (h : Function.Injective s),
      l.Released (r := P.shard) ⟨_,s,h⟩ ∧
      ∀ a t, F.voiced x ((F.spool a).comp g) t j =
        P.album (s ((P.floor x).sym i t)) a := by
  obtain ⟨i,s,h,d,e⟩ := P.tuner (m.trans (F.projects_pocket _ j))
  exact ⟨i,s,h, Flyer.release cover stamp d, fun a t =>
    (F.replay_spool a _ j).trans (congrArg (P.album · a) (congrFun e t))⟩

end Production.Panel

namespace Flyer
variable {z : Scenery} {r : Shard} {l : Flyer z}
    {p : z.Demo r}

lemma Released.linear (h : l.Released p) (i)
    (span : ∀ j ≠ i, l.span (.inl j) = 0) (u) :
    l.flicker (p.signal u) =
      z.sing (z.album (p.signal u) (.inr 0)) -
      z.play (l.A i) (z.sing (z.album (p.signal u) (.inl i))) := by
  rw [Flyer.flicker, Finset.sum_eq_single i]
  · intro j _ ne
    rw [h.zero (span j ne),map_zero,map_zero]
  · simp
