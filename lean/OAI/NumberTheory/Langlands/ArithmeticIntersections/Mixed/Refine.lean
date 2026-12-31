module

public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace

/-!
# Profile relabeling along field towers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {F K : GField}

/-- Pull back a profile on a finite Galois field to a larger such field. -/
def refineSlot (h : F ≤ K) (f : Profile F.G) : Profile K.G :=
  f.pull ⟨GField.res h, continuous_of_discreteTopology⟩

@[simp]
theorem refineSlot_apply (h : F ≤ K) (f : Profile F.G) (z : TimeGroup K.G) :
    refineSlot h f z = f (z.1, GField.res h z.2) := rfl

@[simp]
theorem refineSlot_mass (h : F ≤ K) (f : Profile F.G) :
    (refineSlot h f).mass = f.mass := f.mass_pull _ (GField.surjective_res h)

@[simp]
theorem refineSlot_moment (h : F ≤ K) (f : Profile F.G) :
    (refineSlot h f).moment = f.moment := f.moment_pull _ (GField.surjective_res h)

@[simp]
theorem refineSlot_refl (h : F ≤ F) (f : Profile F.G) :
    refineSlot h f = f := by
  ext; simp

@[simp]
theorem refineSlot_refineSlot {L : GField} (h : F ≤ K) (k : K ≤ L) (f : Profile F.G) :
    refineSlot k (refineSlot h f) = refineSlot (h.trans k) f := by
  ext; simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
