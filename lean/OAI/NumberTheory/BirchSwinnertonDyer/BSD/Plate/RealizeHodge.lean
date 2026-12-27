module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Hom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Accessor

/-!
# Hodge structure in realizations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

theorem realize_H_eq :
    (D.realize b).H = (D.MHS (arch b)).comap ((D.pt (arch b)).inflate ℂ) := by
  exact (D.loom_realize b).weave.mh

theorem mem_realize_W (i x) :
    x ∈ (D.realize b).H.W i ↔
    (D.pt (arch b)).inflate ℂ x ∈ (D.MH (arch b)).W i := by
  rw [D.realize_H_eq b]
  exact Iff.rfl

theorem mem_realize_F (i x) :
    x ∈ (D.realize b).H.F i ↔
    (D.pt (arch b)).inflate ℂ x ∈ (D.MH (arch b)).F i := by
  rw [D.realize_H_eq b]
  exact Iff.rfl

theorem mem_realize_G (i x) :
    x ∈ (D.realize b).H.G i ↔
    (D.pt (arch b)).inflate ℂ x ∈ (D.MH (arch b)).G i := by
  rw [D.realize_H_eq b]
  exact Iff.rfl

theorem mem_realizeN_W (n i x) :
    x ∈ (D.realizeN b n).H.W i ↔
    ((D.pt (arch b)).inflateN ℂ n x).val ∈ (D.MH (arch b)).W i := by
  rw [coe_inflateN, ← D.mem_realize_W b]
  exact (((D.graded_realize b).hom_in (l := ⊤) n).mem_W
    (DG.sliceIn_injective ..) i x).symm

theorem mem_realizeN_F (n i x) :
    x ∈ (D.realizeN b n).H.F i ↔
    ((D.pt (arch b)).inflateN ℂ n x).val ∈ (D.MH (arch b)).F i := by
  rw [coe_inflateN, ← D.mem_realize_F b]
  exact (((D.graded_realize b).hom_in (l := ⊤) n).mem_F
    (DG.sliceIn_injective ..) i x).symm

theorem mem_realizeN_G (n i x) :
    x ∈ (D.realizeN b n).H.G i ↔
    ((D.pt (arch b)).inflateN ℂ n x).val ∈ (D.MH (arch b)).G i := by
  rw [coe_inflateN, ← D.mem_realize_G b]
  exact (((D.graded_realize b).hom_in (l := ⊤) n).mem_G
    (DG.sliceIn_injective ..) i x).symm

end Dia

namespace QP

variable (X : QP R) (b : R →+* Qbar)

theorem realize_H_eq :
    (X.realize b).H = (X.MHS (arch b)).comap (inflate (X.pt (arch b)) ℂ) :=
  (Dia.of X).realize_H_eq b

theorem mem_realize_W (i x) :
    x ∈ (X.realize b).H.W i ↔
    inflate (X.pt (arch b)) ℂ x ∈ (X.MH (arch b)).W i :=
  (Dia.of X).mem_realize_W b i x

theorem mem_realize_F (i x) :
    x ∈ (X.realize b).H.F i ↔
    inflate (X.pt (arch b)) ℂ x ∈ (X.MH (arch b)).F i :=
  (Dia.of X).mem_realize_F b i x

theorem mem_realize_G (i x) :
    x ∈ (X.realize b).H.G i ↔
    inflate (X.pt (arch b)) ℂ x ∈ (X.MH (arch b)).G i :=
  (Dia.of X).mem_realize_G b i x

theorem mem_realizeN_W (n i x) :
    x ∈ (X.realizeN b n).H.W i ↔
    (inflateN (X.pt (arch b)) ℂ n x).val ∈ (X.MH (arch b)).W i :=
  (Dia.of X).mem_realizeN_W b n i x

theorem mem_realizeN_F (n i x) :
    x ∈ (X.realizeN b n).H.F i ↔
    (inflateN (X.pt (arch b)) ℂ n x).val ∈ (X.MH (arch b)).F i :=
  (Dia.of X).mem_realizeN_F b n i x

theorem mem_realizeN_G (n i x) :
    x ∈ (X.realizeN b n).H.G i ↔
    (inflateN (X.pt (arch b)) ℂ n x).val ∈ (X.MH (arch b)).G i :=
  (Dia.of X).mem_realizeN_G b n i x

namespace Estimates

theorem f_bot {n i : ℤ} (h : n < i) : (X.realizeN b n).F i = ⊥ := by
  apply bot_unique
  intro x hx
  exact (injective_iff_map_eq_zero _).mp (inflateN_injective (X.pt (arch b)) ℂ n) x
    (Subtype.ext ((X.MH_bounds _).f_bot h (DG.mem_slice.mp (inflateN _ ℂ n x).2)
      ((X.mem_realizeN_F b n i x).mp hx)))

theorem f_zero (n) : (X.realizeN b n).F 0 = ⊤ := by
  refine top_unique fun x _ => (X.mem_realizeN_F b n 0 x).mpr ?_
  rw [(X.MH_bounds _).f_top]
  trivial

theorem w_bot {n i : ℤ} (h : i < n) : (X.realizeN b n).H.W i = ⊥ := by
  apply bot_unique
  intro x hx
  exact (injective_iff_map_eq_zero _).mp (inflateN_injective (X.pt (arch b)) ℂ n) x
    (Subtype.ext ((X.MH_bounds _).w_bot h (DG.mem_slice.mp (inflateN _ ℂ n x).2)
      ((X.mem_realizeN_W b n i x).mp hx)))

theorem w_le (n) : (X.realizeN b n).H.W (2*n) = ⊤ :=
  top_unique fun x _ => (X.mem_realizeN_W b n _ x).mpr
    ((X.MH_bounds _).w_top le_rfl (DG.mem_slice.mp (inflateN _ ℂ n x).2))

theorem pure (n) (h : X.Proj) : (X.realizeN b n).H.IsPure n := by
  intro i
  split
  next hi =>
    exact top_unique fun x _ => (X.mem_realizeN_W b n i x).mpr
      (X.MH_projBound _ h hi (DG.mem_slice.mp (inflateN _ ℂ n x).2))
  next hi => exact w_bot X b (lt_of_not_ge hi)

end Estimates

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
