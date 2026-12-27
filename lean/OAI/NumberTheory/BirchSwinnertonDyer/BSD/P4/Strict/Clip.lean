module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
import Mathlib.Algebra.Homology.Double

/-!
# Local conditions at H¹

Refine the canonical truncation ≤ 1 by a given subobject of H¹,
taking only the preimage of the subobject in degree 1.

Used as the finite leg in `Socket` (strict Selmer complexes).
See also the short-exact sequence criterion below,
for varying the coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {A : Type*} [Category* A] [Abelian A]

variable {P : CochainComplex A ℤ} {N : A} (r : N ⟶ P.homology 1)

open SharedCat

namespace Clip

def quotient : P.truncLE 1 ⟶ (single A _ 1).obj (cokernel r) :=
  Reduce.proj P 1 ≫ (single A _ 1).map (cokernel.π r)

end Clip

/-- Refine the canonical truncation ≤ 1 by r. -/
def Clip : CochainComplex A ℤ := kernel (Clip.quotient r)

namespace Clip

/-- Inclusion into the truncation. -/
def inc : Clip r ⟶ P.truncLE 1 := kernel.ι _

/-- Inclusion into P. -/
def ι : Clip r ⟶ P := inc r ≫ P.ιTruncLE 1

instance : Mono (inc r) :=
  inferInstanceAs (Mono (kernel.ι (quotient r)))

instance : Mono (ι r) := by
  have : Mono (P.ιTruncLE 1) := by unfold CochainComplex.ιTruncLE; infer_instance
  unfold ι
  infer_instance

private lemma above {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f] [Y.IsStrictlyLE 1] :
    X.IsStrictlyLE 1 :=
  (isStrictlyLE_iff ..).mpr fun i hi =>
    (Y.isZero_of_isStrictlyLE 1 i hi).of_mono (f.f i)

instance : (Clip r).IsStrictlyLE 1 := above (inc r)

private lemma seq : IsSES (inc r) (quotient r) := by
  have : Epi (quotient r) := by
    apply epi_of_epi_f
    intro i
    obtain rfl | hi := eq_or_ne i 1
    · rw [quotient, Reduce.proj, comp_f, comp_f, upperEdge_f, single_map_f_self, single_map_f_self]
      infer_instance
    · exact (isZero_single_obj_X _ _ _ i hi).epi _
  exact IsSES.kernel _

private lemma zeroH (i : ℤ) (hi : i < 1) :
    IsZero (((single A (ComplexShape.up ℤ) 1).obj (cokernel r)).homology i) :=
  (exactAt_single_obj _ 1 _ i hi.ne).isZero_homology

private lemma monoH (i : ℤ) (hi : i ≤ 1) : Mono (homologyMap (inc r) i) :=
  ((seq r).exact₁' (i-1) i (by omega)).mono_iff.mpr
    ((zeroH r _ (by omega)).eq_of_src ..)

lemma isIsoH (i : ℤ) (hi : i < 1) : IsIso (homologyMap (ι r) i) := by
  have := monoH r i hi.le
  have : Epi (homologyMap (inc r) i) :=
    ((seq r).exact₂ i).epi_iff.mpr ((zeroH r i hi).eq_of_tgt ..)
  have : IsIso (homologyMap (inc r) i) := isIso_of_mono_of_epi _
  have := P.quasiIsoAt_ιTruncLE 1 i hi.le
  rw [ι, homologyMap_comp]
  infer_instance

instance : Mono (homologyMap (ι r) 1) := by
  have := monoH r 1 le_rfl
  rw [ι, homologyMap_comp]
  infer_instance

lemma pair : ExactPair (homologyMap (ι r) 1) (cokernel.π r) := by
  refine ((seq r).exact₂ 1).of_iso (Iso.refl _) (asIso (homologyMap (P.ιTruncLE 1) 1))
    (singleObjHomologySelfIso ..) (by simp [ι, homologyMap_comp]) ?_
  rw [quotient, homologyMap_comp, Category.assoc, singleObjHomologySelfIso_hom_naturality,
    Reduce.homologyMap_proj_assoc, asIso_hom]

section
variable [Mono r]

/-- The prescribed H¹. -/
def isoH : (Clip r).homology 1 ≅ N :=
  (pair r).isKernel.conePointUniqueUpToIso (ExactPair.cokernel r).isKernel

@[reassoc]
lemma isoH_hom_r : (isoH r).hom ≫ r = homologyMap (ι r) 1 :=
  (pair r).isKernel.conePointUniqueUpToIso_hom_comp (ExactPair.cokernel r).isKernel
    WalkingParallelPair.zero

end

variable {X : CochainComplex A ℤ}

lemma thru (g : X ⟶ P) (u : X.homology 1 ⟶ N) (h : u ≫ r = homologyMap g 1) :
    CochainComplex.truncLEMap g 1 ≫ quotient r = 0 := by
  rw [quotient, ← Category.assoc, Reduce.proj_naturality, Category.assoc, ← Functor.map_comp, ← h,
    Category.assoc, cokernel.condition, comp_zero, Functor.map_zero, comp_zero]

variable [X.IsStrictlyLE 1]

/-- Universal property for maps out of complexes in degrees ≤ 1. -/
def lift (g : X ⟶ P) (u : X.homology 1 ⟶ N) (h : u ≫ r = homologyMap g 1) :
    X ⟶ Clip r :=
  inv (X.ιTruncLE 1) ≫ kernel.lift _ _ (thru r g u h)

@[reassoc]
lemma lift_ι (g : X ⟶ P) (u : X.homology 1 ⟶ N) (h : u ≫ r = homologyMap g 1) :
    lift r g u h ≫ ι r = g := by
  unfold lift ι inc Clip
  rw [Category.assoc, kernel.lift_ι_assoc, CochainComplex.ιTruncLE_naturality,
    IsIso.inv_hom_id_assoc]

private lemma isoBelow (i : ℤ) (hi : i < 1) : IsIso ((P.ιTruncLE 1).f i) := by
  have h : (ComplexShape.up ℤ).Rel i (i+1) := rfl
  let U : CochainComplex A ℤ := double (𝟙 (P.X i)) h
  have : U.IsStrictlyLE 1 :=
    (isStrictlyLE_iff ..).mpr fun j hj => isZero_double_X _ _ _ (by omega) (by omega)
  let g : U ⟶ P :=
    mkHomFromDouble h (by omega) (𝟙 _) (P.d _ _) (by simp) (by simp)
  have : IsIso (g.f i) := by
    simp only [g, mkHomFromDouble_f₀, Category.comp_id]
    infer_instance
  have : Epi ((P.ιTruncLE 1).f i) := by
    have e := CochainComplex.ιTruncLE_naturality g 1
    have : Epi ((CochainComplex.truncLEMap g 1).f i ≫ (P.ιTruncLE 1).f i) := by
      rw [← comp_f, e, comp_f]
      infer_instance
    exact epi_of_epi ((CochainComplex.truncLEMap g 1).f i) _
  have : Mono ((P.ιTruncLE 1).f i) := by unfold CochainComplex.ιTruncLE; infer_instance
  exact isIso_of_mono_of_epi _

lemma isIso_f (i : ℤ) (hi : i < 1) : IsIso ((ι r).f i) := by
  have : IsIso ((inc r).f i) :=
    ((seq r).f i).isIso_f_iff.mpr (isZero_single_obj_X _ _ _ i hi.ne)
  have := isoBelow (P := P) i hi
  rw [ι, comp_f]
  infer_instance

/-- At the top: epimorphic on cohomology plus epimorphic one term back. -/
private lemma epi_top {Y : CochainComplex A ℤ} [Y.IsStrictlyLE 1]
    (g : X ⟶ Y) (hg : Epi (g.f 0)) (hg' : Epi (homologyMap g 1)) :
    Epi (g.f 1) := by
  refine Preadditive.epi_of_cancel_zero _ ?_
  intro R x hx
  have h : Y.d 0 1 ≫ x = 0 := by
    rw [← cancel_epi (g.f 0), Hom.comm_assoc, hx, comp_zero, comp_zero]
  have : Y.coclassOf 1 x h = 0 := by
    rw [← cancel_epi (homologyMap g 1), ← cancel_epi (X.upperπ 1),
      upperπ_map_assoc, upperπ_coclassOf, hx, comp_zero, comp_zero]
  rw [← upperπ_coclassOf Y 1 x h, this, comp_zero]

variable {Q : CochainComplex A ℤ} {M : A} {r} {s : M ⟶ Q.homology 1}
  [Mono r] [Mono s]

@[reassoc]
lemma isoH_natural {u : P ⟶ Q} {a : Clip r ⟶ Clip s} {f : N ⟶ M}
    (ha : a ≫ ι s = ι r ≫ u) (hf : f ≫ s = r ≫ homologyMap u 1) :
    homologyMap a 1 ≫ (isoH s).hom = (isoH r).hom ≫ f := by
  rw [← cancel_mono s, Category.assoc, isoH_hom_r, Category.assoc, hf,
    isoH_hom_r_assoc, ← homologyMap_comp, ha, homologyMap_comp]

private lemma epi {u : P ⟶ Q} {a : Clip r ⟶ Clip s} {f : N ⟶ M}
    (ha : a ≫ ι s = ι r ≫ u) (hf : f ≫ s = r ≫ homologyMap u 1)
    (hu : Epi u) (he : Epi f) : Epi a := by
  have below (i : ℤ) (hi : i < 1) : Epi (a.f i) := by
    have := isIso_f r i hi
    have := isIso_f s i hi
    rw [← epi_comp_iff_of_isIso (a.f i) ((ι s).f i), ← comp_f, ha, comp_f]
    infer_instance
  apply epi_of_epi_f
  intro i
  rcases lt_trichotomy i 1 with h | rfl | h
  · exact below i h
  · apply epi_top _ (below _ (by decide))
    rw [← epi_comp_iff_of_isIso _ (isoH s).hom, isoH_natural ha hf]
    infer_instance
  · exact ((Clip s).isZero_of_isStrictlyLE 1 i h).epi _

omit [Mono r] in
/-- Criterion to clip a short exact sequence.
On the prescribed subobjects assume pullback on the left,
and epi on the right. Don't assume short exact on H¹! -/
lemma ses {R : CochainComplex A ℤ} {L : A} {t : L ⟶ R.homology 1} [Mono t]
    {u : P ⟶ Q} {v : Q ⟶ R} {a : Clip r ⟶ Clip s} {b : Clip s ⟶ Clip t}
    {f : N ⟶ M} {g : M ⟶ L}
    (ha : a ≫ ι s = ι r ≫ u) (hb : b ≫ ι t = ι s ≫ v)
    (hf : IsPullback f r s (homologyMap u 1))
    (hg : g ≫ t = s ≫ homologyMap v 1) (he : Epi g)
    (h : IsSES u v) :
    IsSES a b := by
  have hu := h.mono
  have hab : a ≫ b = 0 := by
    rw [← cancel_mono (ι t), Category.assoc, hb, ← Category.assoc, ha,
      Category.assoc, h.zero, comp_zero, zero_comp]
  have hmono : Mono (a ≫ ι s) := by rw [ha]; infer_instance
  refine ⟨⟨hab, ?_⟩, mono_of_mono a (ι s), epi hb hg h.epi he⟩
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  change kernel.ι b ≫ cokernel.π a = 0
  -- Kernel lifts to P by SES, then to Clip by pullback on H¹.
  have := above (kernel.ι b)
  let x : kernel b ⟶ P :=
    h.lift (kernel.ι b ≫ ι s) (by rw [Category.assoc, ← hb, kernel.condition_assoc, zero_comp])
  have hx : x ≫ u = kernel.ι b ≫ ι s := h.lift_f ..
  have w : (homologyMap (kernel.ι b) 1 ≫ (isoH s).hom) ≫ s =
      homologyMap x 1 ≫ homologyMap u 1 := by
    rw [Category.assoc, isoH_hom_r, ← homologyMap_comp, ← homologyMap_comp, hx]
  let y : kernel b ⟶ Clip r := lift r x _ (hf.lift_snd _ _ w)
  have hy : y ≫ a = kernel.ι b := by
    rw [← cancel_mono (ι s), Category.assoc, ha, ← Category.assoc, lift_ι, hx]
  rw [← hy, Category.assoc, cokernel.condition, comp_zero]

end Clip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
