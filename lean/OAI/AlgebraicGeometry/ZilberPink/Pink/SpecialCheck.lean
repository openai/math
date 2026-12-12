module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentCoverSystem

/-!
# Alternative reading of specials by subdatum connected domains
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace System
open scoped AG
variable (s : System) (D : Datum) (K : D.Level)

lemma special_connected (E : Datum) (f : E.Hom D) (x : E.X) (a : D.P.af) :
    s.Special D K (((s.S D K).proj a ∘ f.map) '' connectedComponent x) := by
  let n : PointedDomain := ⟨E,x⟩
  let m : PointedDomain := ⟨D,f.map x⟩
  let g : n.Hom m := f.toPointedDomain n.pt mem_connectedComponent
  obtain ⟨i,p,e⟩ := s.exists_lane_pane m K a
  rw [← @Subtype.range_val _ (connectedComponent x), ← range_comp]
  change s.Special m.D K (range (s.lane m K a ∘ g.onDom))
  rw [← e, Function.comp_assoc,range_comp,p.sp]
  exact ⟨_,g,rfl⟩

lemma special_iff_connected (Z) :
    s.Special D K Z ↔ ∃ (E : Datum) (f : E.Hom D) (_ : f.Emb) (x : E.X) (a : D.P.af),
      Z = ((s.S D K).proj a ∘ f.map) '' connectedComponent x := by
  constructor
  · rintro ⟨e,z,rfl⟩
    obtain ⟨⟨b,x⟩,rfl⟩ := (s.S e.D e.K).quotient.surjective z
    rw [Function.uncurry,Space.component,image_image]
    exact ⟨_,e.f,e.emb,x,_, congrArg (fun g => g '' connectedComponent x)
      (funext (e.proj s b))⟩
  · rintro ⟨E,f,_,x,a,rfl⟩
    exact s.special_connected ..

end System
