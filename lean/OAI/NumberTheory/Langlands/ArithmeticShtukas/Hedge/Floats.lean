module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Fins
public import OAI.NumberTheory.Langlands.PointRestrict
public import OAI.NumberTheory.Langlands.Prime

/-!
# Placement compatibility from finite point census
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

def FinPrint.At (y : FinPrint K) (v : FinPlace F) : Prop :=
  ∀ a, y.abv (ι.emb ι.finite a) = (v : Place F).abv a

def float (s : Set (FinPrint K)) (v : FinPlace F) : Set (ZF K ι) :=
  {z | z.1.toAdd = Real.log v.q ∧ ∃ y ∈ s, y.At ι v ∧ ZF.subtype K ι z ∈ y.D}

variable [Stabilizers K]

theorem FinPrint.at_iff (x : PlacePt K) (v : FinPlace F) :
    (read x).At ι v ↔ x.place ι = v :=
  ⟨fun h => Place.ext fun a => (x.abv_emb ι a).symm.trans (h a),
   fun h a => (x.abv_emb ι a).trans (by rw [h])⟩

theorem FinPrint.mem {ι : ClosureHom ℚ F} (x : PlacePt K) (v : FinPlace F)
    (hx : x.place ι = v) : read x ∈ fins K :=
  ⟨x, v.restrict (algebraMap ℚ F), by rw [← x.restrict_rational ι, hx]; rfl, rfl⟩

theorem frobs_eq : frobs K ι = float (K := K) ι (fins K) := by
  ext v z; constructor
  · rintro ⟨h, x, hx, hm⟩
    exact ⟨h, _, FinPrint.mem x v hx, (FinPrint.at_iff ..).mpr hx, hm⟩
  · rintro ⟨h, _, ⟨x, _, _, rfl⟩, hx, hm⟩
    exact ⟨h, x, (FinPrint.at_iff ..).mp hx, hm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
