module

public import OAI.NumberTheory.Langlands.DG.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace PreShape.Hom

variable {K L M : PreShape}

theorem ext {f g : K.Hom L} (o : ∀ i, f.obj i = g.obj i)
    (m : ∀ {i j} (a : K.edge i j), f.map a ≍ g.map a) : f = g := by
  obtain ⟨⟨fo,fm⟩,_⟩ := f
  obtain ⟨⟨go,gm⟩,_⟩ := g
  cases show fo = go from funext o
  cases show @fm = @gm from funext fun _ => funext fun _ => Chain.ext fun a => eq_of_heq (m a)
  rfl

theorem arrow (f : K.Hom L) {i j} {a : K.edge i j} (h : K.Arrow a) :
    L.Arrow (f.map a) where
  deg := f.map.deg h.deg
  d := by rw [f.map.d,h.d,map_zero]
  eps := (f.map_eps _).trans h.eps
  delta := by
    rw [f.map_delta,h.delta,map_add,HomData.duoMap_join,HomData.duoMap_join,f.map_point,f.map_point]

/-- Embedding. -/
def Mono (f : K.Hom L) : Prop := Function.Injective f.obj ∧
  ∀ i j, Function.Injective (@f.map i j)

abbrev idData (K : PreShape) : K.HomData K where
  obj i := i
  map := .id _

theorem duoMap_id {i j} (x : K.duo i j) : (idData K).duoMap x = x := by
  induction x using Gr.duo_induction with
  | zero => exact map_zero _
  | join => rw [HomData.duoMap_join]; rfl
  | add _ _ h k => rw [map_add,h,k]

abbrev id (K : PreShape) : K.Hom K where
  toHomData := idData K
  map_point _ := rfl
  map_eps _ := rfl
  map_delta _ := (duoMap_id _).symm

variable (g : L.Hom M) (f : K.Hom L)

abbrev compData : K.HomData M where
  obj i := g.obj (f.obj i)
  map := g.map.comp f.map

theorem duoMap_comp {i j} (x : K.duo i j) :
    (compData g f).duoMap x = g.duoMap (f.duoMap x) := by
  induction x using Gr.duo_induction with
  | zero => rw [map_zero,map_zero,map_zero]
  | join => rw [HomData.duoMap_join,HomData.duoMap_join,HomData.duoMap_join]; rfl
  | add _ _ h k => rw [map_add,h,k,map_add,map_add]

abbrev comp : K.Hom M where
  toHomData := compData g f
  map_point i := (congrArg g.map (f.map_point i)).trans (g.map_point _)
  map_eps _ := (g.map_eps _).trans (f.map_eps _)
  map_delta x := (g.map_delta (f.map x)).trans (by rw [f.map_delta,duoMap_comp])

end PreShape.Hom
end OAI.NumberTheory.Langlands.DG
