module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower

/-!
# Linear coherent categories

Scalars act compatibly with tensor and the generic functor.
As usual, use a single instance per field and category. With a Coh
built over a fixed generic sheet by `O : Over G`, inference might
not find the instance of `G.Linear K` from `O.coh.Linear K` since
`O.coh.G` reduces to `G`. There, provide the desired action on `G`
first; make sure the `Linear` instance on `O.coh` simply stores this
action (for the diamond to work at instance transparency).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

class Linear (W : Coh) (K : Type*) [Field K] where
  [c : W.C.Linear K]
  [g : W.G.Linear K]
  [c_compatible : W.C.Compatible K]
  [g_compatible : W.G.Compatible K]
  [η_linear : W.η.Linear K]

attribute [instance_reducible] Linear.c Linear.g
attribute [instance] Linear.c Linear.g Linear.c_compatible Linear.g_compatible Linear.η_linear

variable (W : Coh) (K L : Type*) [Field K] [Field L] [Algebra K L]

class Tower [W.Linear K] [W.Linear L] : Prop where
  c : W.C.Tower K L
  g : W.G.Tower K L

attribute [instance] Tower.c Tower.g

variable [W.Linear L]

@[instance_reducible]
def restrictLinear : W.Linear K :=
  let := W.C.restrictLinear K L
  let := W.G.restrictLinear K L
  let := W.C.tower_restrictLinear K L
  let := W.G.tower_restrictLinear K L
  { c_compatible := Sheet.Tower.compatible _ _ L
    g_compatible := Sheet.Tower.compatible _ _ L
    η_linear := Sheet.Tower.mapLinear _ L _ }

lemma tower_restrictLinear :
    letI := W.restrictLinear K L
    W.Tower K L := by
  let := W.restrictLinear K L
  exact ⟨W.C.tower_restrictLinear K L, W.G.tower_restrictLinear K L⟩

variable {W} {V : Coh} [W.Strict] [V.Strict]

class Map.Linear (F : Map W V) (k : Type*) [Field k] [W.Linear k] [V.Linear k] : Prop where
  c : F.c.Linear k
  g : F.g.Linear k

attribute [instance] Map.Linear.c Map.Linear.g

lemma Tower.mapLinear [V.Linear L] [V.Linear K] [W.Linear K] [W.Tower K L] [V.Tower K L]
    (F : Map W V) [F.Linear L] : F.Linear K where
  c := Sheet.Tower.mapLinear K L _
  g := Sheet.Tower.mapLinear K L _

end OAI.NumberTheory.BSD.RADCOM.Coh
