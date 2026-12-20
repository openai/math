module
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Cue
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Released
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Headroom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open Gate Gems DeskTheory Real

namespace Production.Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)

open FQ
variable {R : z.Shape} {x : z.Ore R} {k : z.U} {g : R.Hom p.Sock}
    {f : Flyer z.toScenery}

/-- Project one ticket and select one spool: get timbre and range with strict fold saving. -/
lemma released_blend (m : Projects x (p.lot k) g)
    (print : f.Print (z.item k).sku z.tix) (cover : z.Curtained)
    (a : z.Path) :
    p.Blend (z.floor x) (z.n * (f.span a - z.fold))
      (p.replay ∘ z.hear x ((p.spool a).comp g)) := by
  let line := p.replay ∘ z.hear x ((p.spool a).comp g)
  suffices h : ∀ j, (∀ t, z.Range (z.n * (f.span a - z.fold)) (line t j))
      ∧ z.Timbre (z.floor x) (fun t => line t j) from
    ⟨fun t j => (h j).1 t, fun j => (h j).2⟩
  intro j
  obtain ⟨i,h,k,t,e⟩ := z.tuner (m.trans (p.projects_pocket _ j))
  have l := Flyer.release cover print t
  have b (t) : line t j = z.album (h ((z.floor x).sym i t)) a :=
    (p.replay_spool a _ j).trans (congrArg (z.album · a) (congrFun e t))
  simp only [b]
  exact ⟨fun t => l.span a _, Scenery.timbre_of
    (i := i) (f := fun u => z.album (h u) a) (z.hue_album l.tone a)⟩
