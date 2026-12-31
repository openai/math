module

public import OAI.NumberTheory.Langlands.VerdierDef
public import OAI.NumberTheory.Langlands.DG.Hull
public import OAI.NumberTheory.Langlands.DG.Kill
public import OAI.NumberTheory.Langlands.TriCat.Thick
import OAI.NumberTheory.Langlands.DG.Quasi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Enhanced quotient by objects: construction and API.
-/

open CategoryTheory Limits

theorem Shape.Marks.qff {K : Shape} (M : K.Marks) (D : DGCat) :
    (M.incl.pull D).QFF :=
  fun _ _ => Chain.quasiIso_of_bijective _ (M.bijective _ _)

namespace DGCat

variable (C : DGCat.{0}) (neg : C.Obj → Prop)

/-- Small stable quotient by the objects of a class. -/
def quot : DGCat.{0} := (C.bar.kill neg).hull

instance : Stable (C.quot neg) :=
  inferInstanceAs (Stable (C.bar.kill neg).hull)

/-- The quotient enhanced functor. -/
def quotient : Enh C (C.quot neg) :=
  (((C.bar.zeros neg).incl).pull _).obj (C.bar.kill neg).ι

theorem quotient_kills (X) (h : neg X) : IsZero ((C.quotient neg).ob X) :=
  Shape.killed (C.bar.kill neg).ι X h

variable [MoritaLaw]

theorem quotient_gen : (C.quot neg).Generates (C.quotient neg).ob :=
  (C.bar.kill neg).hull_gen

theorem quotient_mono : (C.quotient neg).barMap.Mono := by
  erw [quotient,Shape.Hom.pull_barMap]
  exact (C.bar.kill neg).hull_mono

theorem quotient_qff (T : DGCat) [Stable T] : ((C.quotient neg).pre T).QFF := by
  erw [quotient,DGCat.Obj.pull_pre]
  exact ((C.bar.zeros neg).qff T).comp ((C.bar.kill neg).hull_trivFib T).2.1

theorem quotient_desc {T : DGCat} [Stable T] (F : Enh C T)
    (h : ∀ X, neg X → IsZero (F.ob X)) :
    ∃ G : Enh (C.quot neg) T, G.comp (C.quotient neg) = F := by
  obtain ⟨G,e⟩ := ((C.bar.kill neg).hull_trivFib T).obj_surjective (Shape.promoteKill F h)
  refine ⟨G,?_⟩
  change G.comp _ = _ at e
  unfold quotient quot
  rw [← DGCat.Obj.pull_comp,e]
  exact (C.bar.zeros neg).pull_promote F ((C.bar.holds_zeros neg F).mpr h)

end DGCat

/-- Roof theorem. -/
class RoofLaw : Prop extends MoritaLaw where
  fractions (C : DGCat.{0}) [Stable C] (neg : C.Obj → Prop) :
    Fractions (C.triCat.thick neg) (C.quotient neg).h

namespace DGCat

variable [RoofLaw] (C : DGCat.{0}) [Stable C] (neg : C.Obj → Prop)

theorem quotient_verdier_thick :
    IsVerdier (C.triCat.thick neg) (C.quotient neg) where
  toFractions := RoofLaw.fractions C neg
  full T := (C.quotient_qff neg T).full
  faithful T := (C.quotient_qff neg T).faithful
  desc := by
    intro T _ F h
    obtain ⟨G,rfl⟩ := C.quotient_desc neg F
      (fun X hX => h X (C.triCat.le_thick neg X hX))
    exact ⟨G,⟨.refl _⟩⟩

theorem quotient_verdier (h : C.triCat.Thick neg) : IsVerdier neg (C.quotient neg) := by
  simpa only [h.thick_eq] using C.quotient_verdier_thick neg

theorem quotient_essSurj : (C.quotient neg).h.EssSurj :=
  (RoofLaw.fractions C neg).essSurj

end DGCat
end OAI.NumberTheory.Langlands.DG
