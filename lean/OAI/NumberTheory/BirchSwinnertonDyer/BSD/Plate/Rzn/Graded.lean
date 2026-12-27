module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.QDG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Galois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Tensor

/-!
# Slicing realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ
open scoped Topology

namespace Rzn


variable {A B C : DG}
  [Module ℚ A] [A.Linear ℚ] [Module ℚ B] [B.Linear ℚ] [Module ℚ C] [C.Linear ℚ]

/-- All part projections on this realization are morphisms. -/
structure Graded (X : Rzn A) : Prop where
  part (i : ℤ) : X.Hom X (A.partLinear ℚ i) ⊤

variable {X : Rzn A} {Y : Rzn B} {Z : Rzn C} {l : Filter (GalAbs ℚ)}

namespace Graded

theorem stable_slice (h : X.Graded) (i : ℤ) :
    X.Stable (A.sliceSubmodule ℚ i) ⊤ := by
  rw [← A.range_partLinear]
  exact (h.part i).range

theorem exists_slice (h : X.Graded) (i : ℤ) :
    ∃ Y : Rzn (A.slice i), Y.Hom X (A.sliceIn ℚ i) ⊤ :=
  ⟨X.sub _ (h.stable_slice i).of_top, (h.stable_slice i).hom_subtype _⟩

/-- Slicing a realization by degree. -/
def slice (h : X.Graded) (i : ℤ) : Rzn (A.slice i) :=
  (h.exists_slice i).choose

theorem hom_in (h : X.Graded) (i : ℤ) :
    (h.slice i).Hom X (A.sliceIn ℚ i) l :=
  (h.exists_slice i).choose_spec.of_top

theorem hom_proj (h : X.Graded) (i : ℤ) :
    X.Hom (h.slice i) (A.sliceProjLinear ℚ i) l := by
  apply (h.hom_in i).cancel_inj (A.sliceIn_injective ℚ i)
  exact (h.part i).of_top

theorem acts (h : X.Graded) {G} (ha : X.Acts G) (i) :
    (h.slice i).Acts G :=
  ha.of_inj (h.hom_in i) (A.sliceIn_injective ℚ i)

theorem rationalF (h : X.Graded) (hf : X.RationalF) (i) :
    (h.slice i).RationalF :=
  hf.of_inj (h.hom_in (l := ⊤) i) (A.sliceIn_injective ℚ i)

theorem realGood (h : X.Graded) (hr : X.RealGood) (i) :
    (h.slice i).RealGood :=
  hr.of_inj (h.hom_in i) (A.sliceIn_injective ℚ i)

theorem piece (h : X.Graded) (i) : (h.slice i).Piece X :=
  (h.hom_in i).piece_inj (A.sliceIn_injective ..)

theorem isRealOp (h : X.Graded) {f : A.Hom A} (hr : X.IsRealOp f.overQ) (i) :
    (h.slice i).IsRealOp (f.sliceQ i) := by
  obtain ⟨c,hc⟩ := h.realGood ⟨_,hr⟩ i
  have he : c = f.sliceQ i := by
    ext x : 1
    apply A.sliceIn_injective ℚ i
    exact DFunLike.congr_fun ((h.hom_in i).real_comm hc hr) x
  exact he ▸ hc

theorem slice_eq (h : X.Graded) (i : ℤ)
    {Y : Rzn (A.slice i)} (hy : Y.Hom X (A.sliceIn ℚ i) ⊤) :
    h.slice i = Y := by
  apply Hom.id_eq
  exact hy.cancel_inj (A.sliceIn_injective ..) (h.hom_in i)

end Graded

theorem Hom.sliceMapQ {k : ℤ} {f : A.Hom B k} (hf : X.Hom Y f.overQ l)
    (hx : X.Graded) (hy : Y.Graded) (i j : ℤ) (h : i + k = j) :
    (hx.slice i).Hom (hy.slice j) (f.sliceMapQ i j h) l :=
  (hy.hom_in j).cancel_inj (B.sliceIn_injective ..) (hf.comp (hx.hom_in i))

theorem Hom.sliceQ {f : A.Hom B} (hf : X.Hom Y f.overQ l)
    (hx : X.Graded) (hy : Y.Graded) (i : ℤ) :
    (hx.slice i).Hom (hy.slice i) (f.sliceQ i) l :=
  hf.sliceMapQ hx hy _ _ _

theorem Hom.slice_id {Y : Rzn A} (hf : X.Hom Y LinearMap.id l)
    (hx : X.Graded) (hy : Y.Graded) (i : ℤ) :
    (hx.slice i).Hom (hy.slice i) LinearMap.id l :=
  (hy.hom_in i).cancel_inj (A.sliceIn_injective ..) (hf.comp (hx.hom_in i))

theorem Pair.sliceProdQ {p : A.Pair B C} (hp : X.Pair Y Z p.overQ l)
    (hx : X.Graded) (hy : Y.Graded) (hz : Z.Graded)
    (i j k : ℤ) (h : i+j = k) :
    (hx.slice i).Pair (hy.slice j) (hz.slice k) (p.sliceProdQ i j k h) l :=
  (hp.compl₁₂ (hx.hom_in i) (hy.hom_in j)).cancel_inj
    (hz.hom_in k) (C.sliceIn_injective ..) (fun _ _ => rfl)

end Rzn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
