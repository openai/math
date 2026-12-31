module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Frozen

/-!
# At a fiber
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
namespace Mate
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)
variable {D : Ac} [Abel D] {Y : D} [Ranked (Sb Y)]

def StableSites (a : MDS X) (f : RankMono (Sb X) (Sb Y)) (S : Set Station) :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (s : Stencil a.w ι), (∀ i, s.pt i ∈ Station.s '' S) →
    (a.tiles s).Persists f

structure Fiber (m : Mate b) (f : RankMono (Sb X) (Sb Y)) (S : Set Station) : Prop where
  band (x) : (b.band.pre x).Persists f
  many : S.Infinite
  v : StableSites m.v f S
  h : StableSites m.h f S

lemma fiber_id {S} (many : S.Infinite) : m.Fiber (.id _) S where
  band _ := Shutter.split _
  many := many
  v _ _ _ _ _ := Shutter.split _
  h _ _ _ _ _ := Shutter.split _

namespace Fiber
variable {m} {f : RankMono (Sb X) (Sb Y)} {S} (g : m.Fiber f S)

include g

lemma flip {P Q} (p : P ∈ S) (q : Q ∈ S) (ne : P.s ≠ Q.s) (x) :
    (m.h.flip ne x).Persists f := by
  rw [MDS.flip_eq]
  refine g.h _ ?_ _
  rintro (_|_)
  · exact ⟨P,p,rfl⟩
  · exact ⟨Q,q,rfl⟩

def geo : BaseGeo Y where
  age u := f (b.age u)
  mono := f.monotone.comp b.mono
  freq := b.freq
  positive := b.positive
  band := {
    pre := fun x => (g.band x).after
    mono := fun _ _ le => ⟨f.monotone (b.band.mono le).1,f.monotone (b.band.mono le).2⟩
    bot := by ext <;> simp
    top := by ext <;> simp
  }
  keeps _ _ := (g.band _).keeps (b.keeps ..)

lemma box (i u) : g.geo.box i u = f (b.box i u) := by
  let l := b.band.compat i.hi i.lo
  have bin := (g.band i.hi).both (g.band i.lo).compl l.compl_right
  have p : (b.band.bin i).Persists f := bin
  rw [BaseGeo.box, inf_comm,BaseGeo.box,inf_comm (b.age _),
    p.map_inf (b.band.keeps (fun _ => b.keeps ..) _),
    Line.bin_lit,Line.bin_lit,(g.band i.hi).map_inf l.2]
  rfl

end Fiber

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
