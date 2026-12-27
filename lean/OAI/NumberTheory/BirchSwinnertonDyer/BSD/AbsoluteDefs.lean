module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesLevel

/-! Absolute places. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace Place

variable {K : Type} [Field K] [NumberField K] [Places K]

instance : TopologicalSpace (Place K) := ⊥
instance : DiscreteTopology (Place K) := ⟨rfl⟩
instance : MeasurableSpace (Place K) := ⊤

instance : BorelSpace (Place K) := ⟨borel_eq_top_of_discrete.symm⟩

end Place

namespace P2

namespace Level

/-- Restriction of places via inclusion. -/
def below {F L : Level} (h : F ≤ L) (w : Place L) : Place F :=
  letI : Algebra F L := (incl h).toAlgebra
  w.below F

end Level

/-- Place on the algebraic closure of the rationals, with its underlying rational place,
its (compatible) restrictions to all finite Galois levels, and its normalized absolute
value (complex modulus, respectively `p ^ (-1 : ℤ)` on `p` for a place over `p`). -/
structure AbsPlace where
  base : Place ℚ
  abs : AbsoluteValue Qbar ℝ
  res : (F : Level) → Place F
  below : ∀ F, (res F).below ℚ = base
  abs_coe : ∀ {F : Level} (x : F), abs x = ‖algebraMap F (res F).Completion x‖

namespace AbsPlace

attribute [simp] below

instance : TopologicalSpace AbsPlace := TopologicalSpace.induced res inferInstance
instance : MeasurableSpace AbsPlace := borel _
instance : BorelSpace AbsPlace := ⟨rfl⟩

lemma continuous_res (F : Level) : Continuous (fun w : AbsPlace => w.res F) :=
  (continuous_apply F).comp continuous_induced_dom


lemma continuous_base : Continuous base := by
  obtain ⟨F⟩ := (inferInstance : Nonempty Level)
  have h : base = fun w : AbsPlace => (w.res F).below ℚ := funext fun w => (below w F).symm
  rw [h]
  exact (continuous_of_discreteTopology (f := Place.below ℚ)).comp (continuous_res F)

@[ext (iff := false)]
lemma ext {x y : AbsPlace} (h : ∀ F, x.res F = y.res F) : x = y := by
  have ha : x.abs = y.abs := by
    ext t
    obtain ⟨F, hF⟩ := Level.exists_mem t
    let t' : F := ⟨t, hF⟩
    change x.abs t' = y.abs t'
    rw [x.abs_coe, y.abs_coe, h]
  obtain ⟨F⟩ := (inferInstance : Nonempty Level)
  have hb : x.base = y.base := by rw [← x.below F, h, below]
  cases x; cases y
  congr
  exact funext h

lemma isEmbedding_res : Topology.IsEmbedding res :=
  ⟨⟨rfl⟩, fun _ _ h => ext (congrFun h)⟩

instance : T2Space AbsPlace := isEmbedding_res.t2Space

end AbsPlace
end P2
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
