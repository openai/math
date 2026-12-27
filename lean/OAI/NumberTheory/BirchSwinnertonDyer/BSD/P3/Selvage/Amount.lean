module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-!
# Total cohomology length

Triangle inequalities for long exact sequences. Also: total amount of
a cone from a cohomology LES with that map first (or second).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

public section
noncomputable section
namespace BSD.P3.Selvage
open SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable (L : Len C ℝ≥0∞) {X Y Z : CochainComplex C ℤ}

@[expose] def amount (X : CochainComplex C ℤ) : ℝ≥0∞ :=
  ∑' n, L (X.homology n)

lemma len_le_amount (X : CochainComplex C ℤ) (n : ℤ) :
    L (X.homology n) ≤ amount L X :=
  ENNReal.le_tsum (f := fun i => L (X.homology i)) n

lemma amount_eq {n : ℤ} (h : ∀ m, m ≠ n → X.ExactAt m) :
    amount L X = L (X.homology n) :=
  tsum_eq_single n (fun m hm => L.len_of_isZero (h m hm).isZero_homology)

lemma amount_zero (h : X.Acyclic) : amount L X = 0 :=
  (amount_eq L (n := 0) fun m _ => h m).trans (L.len_of_isZero (h _).isZero_homology)

lemma amount_iso (e : X ≅ Y) : amount L X = amount L Y :=
  tsum_congr fun n => L.len_iso (HomologicalComplex.homologyMapIso e n)

lemma amount_qi (f : X ⟶ Y) [QuasiIso f] : amount L X = amount L Y :=
  tsum_congr fun n => L.len_of_isIso (HomologicalComplex.homologyMap f n)

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma amount_les₁ (s : ComplexLES f g) :
    amount L X ≤ amount L Z + amount L Y := by
  unfold amount
  rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun n => L (Z.homology n)), ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum (fun n =>
    L.len_le_of_exact (s.exact₁' _ n (sub_add_cancel n 1)).exact)

lemma amount_les₂ (s : ComplexLES f g) :
    amount L Y ≤ amount L X + amount L Z := by
  unfold amount
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum (fun n => L.len_le_of_exact (s.exact₂ n).exact)

lemma amount_les₃ (s : ComplexLES f g) :
    amount L Z ≤ amount L Y + amount L X := by
  unfold amount
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => L (X.homology n)), ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum (fun n => L.len_le_of_exact (s.exact₃ n).exact)

private lemma ker {A B D : C} {a : A ⟶ B} {b : B ⟶ D} (h : ExactPair a b) :
    L.rk a = L (kernel b) := by
  have e : imageSubobject a = kernelSubobject b :=
    h.sc.exact_iff_image_eq_kernel.mp h.exact
  rw [← L.size_imageSubobject, e, L.size_kernelSubobject]

private lemma cok {A B D : C} {a : A ⟶ B} {b : B ⟶ D} (h : ExactPair a b) :
    L.rk b = L (cokernel a) := by
  have : Mono (cokernel.desc a b h.zero) :=
    h.sc.exact_iff_mono_cokernel_desc.mp h.exact
  rw [← L.rk_of_mono (cokernel.desc a b h.zero),
    ← L.rk_epi_comp (cokernel.π a) (cokernel.desc ..), cokernel.π_desc]

private lemma chain {A B D E F : C} {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F}
    (hab : ExactPair a b) (hbc : ExactPair b c) (hcd : ExactPair c d) :
    L D = L (cokernel a) + L (kernel d) := by
  rw [← cok L hab, ← ker L hcd]
  exact (L.rk_add_rk hbc.exact).symm

open _root_.CochainComplex CochainComplex HomologicalComplex

lemma cone_length (f : X ⟶ Y) (n : ℤ) :
    L ((mappingCone f).homology n) =
      L (cokernel (homologyMap f n)) + L (kernel (homologyMap f (n+1))) :=
  let s := mappingCone.les f
  chain L (s.exact₂ n) (s.exact₃ n) (s.exact₁ n)

lemma amount_cone_left (s : ComplexLES f g) :
    amount L (mappingCone f) = amount L Z :=
  tsum_congr fun n => (cone_length L f n).trans
    (chain L (s.exact₂ n) (s.exact₃ n) (s.exact₁ n)).symm

lemma amount_cone_right (s : ComplexLES f g) :
    amount L (mappingCone g) = amount L X :=
  Eq.trans (tsum_congr fun n => (cone_length L g n).trans
    (chain L (s.exact₃ n) (s.exact₁ n) (s.exact₂ (n+1))).symm)
    ((Equiv.addRight (1 : ℤ)).tsum_eq (fun n => L (X.homology n)))

lemma ker_le_amount (f : X ⟶ Y) (n : ℤ) :
    L (kernel (homologyMap f n)) ≤ amount L (mappingCone f) := by
  apply le_trans _ (len_le_amount L _ (n-1))
  rw [cone_length, sub_add_cancel]
  exact le_add_self

end BSD.P3.Selvage

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
