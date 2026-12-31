module

public import OAI.NumberTheory.Langlands.EN.Compass.CompassGeo
import OAI.NumberTheory.Langlands.TitsMap

/-! # Specialization between parallel geometries -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.EN.Compass

variable {K : LabelKit} {G H : Geo K}

def Maps (C : Compass G) (D : Compass H) (S : Solar G H) : Prop :=
  ∀ A t, S (C.line A t) = D.line A t

theorem maps_map (C : Compass G) (S : Solar G H) (h) : C.Maps (C.map S h) S := fun _ _ => rfl

namespace Maps

variable {C : Compass G} {D : Compass H} {S : Solar G H} {A : Lab K}

theorem image (h : C.Maps D S) {x : State G A} (hx : C.Parallel x) :
    D.Parallel (S x) ∧ ∀ t, S (slide (C.line A) x t) = slide (D.line A) (S x) t := by
  have hd : dist (D.line A 1) (D.line A 0) = 1 * dist (C.line A 1) (C.line A 0) := by
    rw [D.zero, ← h, S.norm, C.zero, one_mul]
  have k := (C.isLine A).map_parallel (D.isLine A)
    (fun x y => by rw [one_mul]; exact S.dist_le x y) hd (h A) hx
  exact ⟨k.1,k.2.2⟩

def solar (h : C.Maps D S) : Solar C.geo D.geo where
  app x := ⟨S x.1,(h.image x.2).1⟩
  norm x := S.norm x.1
  dist_le x y := S.dist_le x.1 y.1
  map_push e x := Subtype.ext (S.map_push e x.1)
  map_tens x y := Subtype.ext (S.map_tens x.1 y.1)
  map_warm x t := Subtype.ext ((h.image x.2).2 t)

theorem embed_solar (h : C.Maps D S) (x : State C.geo A) :
    D.embed (h.solar x) = S (C.embed x) := rfl

end Maps
end OAI.NumberTheory.Langlands.EN.Compass
