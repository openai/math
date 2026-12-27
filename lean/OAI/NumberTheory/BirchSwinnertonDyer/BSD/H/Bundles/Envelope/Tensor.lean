module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Seed.Bundles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rational
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Transport

/-!
# Tensor on the heart

Use the regular extension theorem. In checking the hypothesis on
short exact sequences, kernel size/weight is known already from the
sharp degree on generic kernels. After extending, extend the
tensor-weight formula with first factor a bundle, by presentation;
this then implies flatness of bundles.
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open SharedCat

/-! ### Weight as dual number and numerical criterion -/

def mulW (x y : Weight) : Weight :=
  toLex (rankPart x * rankPart y, degreePart x * rankPart y + rankPart x * degreePart y)

lemma weight_ext {x y : Weight} (h : rankPart x = rankPart y) (k : degreePart x = degreePart y) :
    x = y := ofLex.injective (Prod.ext h k)

lemma mulW_add (x y z : Weight) : mulW (x + y) z = mulW x z + mulW y z := by
  apply weight_ext <;> simp [rankPart,degreePart,mulW]
  all_goals ring

lemma numerical {C : Type*} [Category* C] [Abelian C] (L : Len C Weight)
    (h : L.Faithful) (S : ShortComplex C) :
    S.ShortExact ↔ L.rk S.f = L S.X₁ ∧ L.rk S.g = L S.X₃ ∧ L S.X₂ = L S.X₁ + L S.X₃ := by
  have hc (w : Weight) : AddLECancellable w := Contravariant.AddLECancellable
  constructor
  · intro hs
    have := hs.mono_f
    have := hs.epi_g
    exact ⟨L.rk_of_mono _,L.rk_of_epi _,L.len_shortExact hs⟩
  · rintro ⟨a,b,c⟩
    refine {mono_f := (L.rk_eq_len_source_iff h _ (hc _)).mp a
            epi_g := (L.rk_eq_len_target_iff h _ (hc _)).mp b
            exact := S.exact_iff_image_eq_kernel.mpr ?_}
    refine L.eq_of_le_of_size_le h (Subobject.image_le_kernel_iff.mpr S.zero) ?_ (hc _)
    rw [L.size_imageSubobject, ← (hc (L.rk S.g)).add_le_add_iff_right]
    rw [L.size_kernel_add_rk,a,b,c]


variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}


namespace Interval

/-- Weight of a generic cut, used on rational cuts. -/
def cutW (A : Interval s) (x : Subobject A.g) := toLex (size x, A.dg.val x)

end Interval

namespace Seed

variable (K : Seed s) {A B : Interval s}

lemma wt_j (A : Interval s) : K.weight (K.j.obj A) = A.cutW ⊤ :=
  weight_ext ((K.rank_eq _).trans (size_top A.g).symm) (K.deg_j A)

lemma wt_kernel (f : A ⟶ B) : K.weight (kernel (K.j.map f)) = A.cutW (Interval.kerSet f) := by
  rw [← K.weight.len_iso (PreservesKernel.iso K.j _), wt_j]
  refine weight_ext ?_ (Interval.d_kernel f)
  change size (⊤ : Subobject (kernel f).g) = size (Interval.kerSet f)
  rw [size_top]
  exact (len_iso (PreservesKernel.iso (Interval.generic s) f)).trans
    (size_kernelSubobject _).symm

variable [MonoidalCategory G] [SymmetricCategory G] [TensorExact G]
    [F.Braided]
    [Length.Complete G] [Fact s.Framed]

lemma cut_tensor (A C : Interval s) {x} (hx : A.dg.Rat x) :
    (A ⊗ C).cutW (x.tensor ⊤) = mulW (A.cutW x) (C.cutW ⊤) :=
  weight_ext ((A.frame C).size_l x) ((A.frame C).val_l hx)

lemma wt_j_tensor (A C : Interval s) :
    K.weight (K.j.obj (A ⊗ C)) = mulW (K.weight (K.j.obj A)) (K.weight (K.j.obj C)) := by
  rw [wt_j, wt_j, wt_j, ← cut_tensor A C A.dg.rat_top, Subobject.tensor_top_top]

lemma rk_j_tensor (f : A ⟶ B) (C : Interval s) :
    K.weight.rk (K.j.map (f ▷ C)) =
      mulW (K.weight.rk (K.j.map f)) (K.weight (K.j.obj C)) := by
  have ker : Interval.kerSet (f ▷ C) = (Interval.kerSet f).tensor ⊤ :=
    Subobject.kernel_whiskerRight ((Interval.generic s).map f) C.g
  apply add_left_cancel (a := K.weight (kernel (K.j.map (f ▷ C))))
  rw [K.weight.len_kernel_add_rk, wt_j_tensor,
    ← K.weight.len_kernel_add_rk (K.j.map f), mulW_add, wt_kernel, wt_kernel, ker,
    cut_tensor A C (Interval.rat_kerSet f), K.wt_j C]

theorem tensor_condition : Regular.TensorCondition K.j := by
  intro A S h
  rw [numerical K.weight K.faithful] at h ⊢
  dsimp only [ShortComplex.map,tensorRight,Functor.flip,curriedTensor] at h ⊢
  rw [rk_j_tensor, rk_j_tensor, wt_j_tensor, wt_j_tensor, wt_j_tensor,
    h.1,h.2.1,h.2.2,mulW_add]
  exact ⟨rfl,rfl,rfl⟩

/-! ### Extension -/

def agreement : Regular.Agreement K.j (Interval.generic s) K.η where
  iso _ := Iso.refl _
  nat {A B} f := by
    change (Interval.generic s).map f ≫ 𝟙 _ = 𝟙 _ ≫ K.η.map (K.j.map f)
    rw [Category.comp_id,Category.id_comp]
    exact (K.η_j f).symm

/-- Simultaneously extend tensor, basis inclusion structure,
and generic fiber functor structure. -/
@[no_expose] noncomputable def extension :
    Regular.Plus K.j (Interval.generic s) K.η K.agreement :=
  (Regular.lift_tensor _ _ _ K.agreement (fun _ _ => K.span) K.tensor_condition).some

instance : MonoidalCategory K.C := K.extension.monoidal
instance : SymmetricCategory K.C := K.extension.symmetric
instance : TensorRightExact K.C := K.extension.rightExact
instance : K.j.Braided := K.extension.braided
instance : K.η.Braided := K.extension.braidedF

open Functor.LaxMonoidal Functor.Monoidal

lemma unit : ε K.η ≫ K.η.map (ε K.j) = 𝟙 _ := by
  rw [K.extension.unit]
  exact Category.id_comp (𝟙 _)

lemma mul (A B : Interval s) :
    μ K.η (K.j.obj A) (K.j.obj B) ≫ K.η.map (μ K.j A B) = 𝟙 _ := by
  have e : (𝟙 (K.η.obj (K.j.obj A)) ⊗ₘ 𝟙 (K.η.obj (K.j.obj B))) ≫
        μ K.η (K.j.obj A) (K.j.obj B) ≫ K.η.map (μ K.j A B) = 𝟙 _ :=
    (K.extension.mul _ _).trans (Category.id_comp (𝟙 _))
  rw [id_tensorHom_id,Category.id_comp] at e
  exact e

variable {K} {X Y : K.C}

lemma Bundle.tensor (hX : Bundle X) (hY : Bundle Y) : Bundle (X ⊗ Y) := by
  obtain ⟨A,⟨i⟩⟩ := hX.exists_iso
  obtain ⟨B,⟨j⟩⟩ := hY.exists_iso
  exact (K.bundle_j _).sub ((i ⊗ᵢ j) ≪≫ μIso K.j A B).hom

lemma wt_tensor_bundles (hX : Bundle X) (hY : Bundle Y) :
    K.weight (X ⊗ Y) = mulW (K.weight X) (K.weight Y) := by
  obtain ⟨A,⟨i⟩⟩ := hX.exists_iso
  obtain ⟨B,⟨j⟩⟩ := hY.exists_iso
  rw [K.weight.len_iso ((i ⊗ᵢ j) ≪≫ μIso K.j A B),
    K.weight.len_iso i,K.weight.len_iso j,K.wt_j_tensor]

lemma mono_tensor_bundle {Z} (hX : Bundle X) (hY : Bundle Y) (f : X ⟶ Z) [Mono f] :
    Mono (f ▷ Y) := by
  apply (hX.tensor hY).mono
  have m : Mono (K.η.map f ▷ K.η.obj Y ≫ μ K.η _ _) := by infer_instance
  rw [μ_natural_left] at m
  -- cancel iso on left
  rw [← IsIso.inv_hom_id_assoc (μ K.η X Y) (K.η.map (f ▷ Y))]
  infer_instance

/-- Tensor weight with a bundle, by presentation as a difference of bundles. -/
lemma wt_tensor (hY : Bundle Y) (X : K.C) :
    K.weight (X ⊗ Y) = mulW (K.weight X) (K.weight Y) := by
  obtain ⟨A,p,hp⟩ := K.cover X
  have hj := K.bundle_j A
  have hk := hj.sub (kernel.ι p)
  let S := ShortComplex.mk _ _ (kernel.condition p)
  have hs : S.ShortExact := .mk' (ShortComplex.exact_kernel p)
    (inferInstanceAs (Mono (kernel.ι p))) hp
  have h := ((tensorRight Y).preservesFiniteColimits_iff_forall_exact_map_and_epi).mp
    inferInstance S hs
  have t : (S.map (tensorRight Y)).ShortExact :=
    .mk' h.1 (mono_tensor_bundle hk hY (kernel.ι p)) h.2
  have w : K.weight (K.j.obj A ⊗ Y) = K.weight (kernel p ⊗ Y) + K.weight (X ⊗ Y) :=
    K.weight.len_shortExact t
  rw [wt_tensor_bundles hj hY, wt_tensor_bundles hk hY,
    ← K.weight.len_kernel_add_len p, mulW_add] at w
  exact (add_left_cancel w).symm

lemma Bundle.flat (hY : Bundle Y) : TensorFlat Y := by
  have : PreservesFiniteLimits (tensorRight Y) := by
    rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
    intro S hs
    let T := S.map (tensorRight Y)
    have w : K.weight T.X₂ = K.weight T.X₁ + K.weight T.X₃ := by
      change K.weight (S.X₂ ⊗ Y) = K.weight (S.X₁ ⊗ Y) + K.weight (S.X₃ ⊗ Y)
      rw [wt_tensor hY,wt_tensor hY,wt_tensor hY,K.weight.len_shortExact hs,mulW_add]
    obtain ⟨h,hg⟩ := ((tensorRight Y).preservesFiniteColimits_iff_forall_exact_map_and_epi).mp
      inferInstance S hs
    change Epi T.g at hg
    rw [← K.weight.rk_add_rk (S := T) h,K.weight.rk_of_epi T.g] at w
    exact ⟨h,(K.weight.rk_eq_len_source_iff K.faithful T.f Contravariant.AddLECancellable).mp
      (add_right_cancel w)⟩
  exact ⟨preservesFiniteLimits_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight Y).symm, this⟩

lemma deg_tensor (hX : Bundle X) (Y : K.C) :
    K.deg (X ⊗ Y) = K.rank X * K.deg Y + K.deg X * K.rank Y := by
  rw [deg_iso (β_ X Y), mul_comm _ (K.deg Y), mul_comm (K.deg X), ← rank_eq, ← rank_eq]
  exact congrArg degreePart (wt_tensor hX Y)

instance [Linear ℚ G] : Linear ℚ K.C := ratLinear (by
  intro n hn Z
  obtain ⟨A,p,hp⟩ := K.cover Z
  have : Mono (n • 𝟙 (K.j.obj A)) := by
    apply (K.bundle_j A).mono
    rw [K.η.map_nsmul,K.η.map_id]
    have := isIso_nsmul_id n hn (K.η.obj (K.j.obj A))
    infer_instance
  have := K.weight.isIso_of_mono_of_len_le K.faithful
    (n • 𝟙 (K.j.obj A)) le_rfl Contravariant.AddLECancellable
  have : Epi (n • 𝟙 Z) :=
    epi_of_epi_fac (show p ≫ (n • 𝟙 Z) = (n • 𝟙 _) ≫ p by
      rw [Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.comp_id,Category.id_comp])
  exact K.weight.isIso_of_epi_of_len_le K.faithful _ le_rfl Contravariant.AddLECancellable)

lemma Neutral.tensor (hX : Neutral X) (hY : Neutral Y) : Neutral (X ⊗ Y) := by
  obtain ⟨A,⟨i⟩⟩ := hX.1.exists_iso
  obtain ⟨B,⟨j⟩⟩ := hY.1.exists_iso
  apply Neutral.of_iso ((i ⊗ᵢ j) ≪≫ μIso K.j A B)
  obtain ⟨a,b⟩ := (K.neutral_j A).mp (Neutral.of_iso i.symm hX)
  obtain ⟨c,d⟩ := (K.neutral_j B).mp (Neutral.of_iso j.symm hY)
  exact (K.neutral_j _).mpr ⟨(A.d_mul B).trans (by rw [a,c]; simp),
    (A.frame B).no_pos b d⟩

variable (K)

lemma neutral_unit [Length.Multiplicative G] : Neutral (𝟙_ K.C) := by
  let I := 𝟙_ (Interval s)
  apply Neutral.of_iso (εIso K.j)
  have d : I.d = 0 := by
    have h := I.d_mul I
    change (𝟙_ (Interval s) ⊗ I).d = I.d * len (𝟙_ G) + len (𝟙_ G) * I.d at h
    rw [len_unit,Interval.d_iso (λ_ I),mul_one,one_mul] at h
    simpa using h.symm
  refine (K.neutral_j I).mpr ⟨d,fun x => ?_⟩
  have eq : x.tensor (⊤ : Subobject I.g) = Subobject.tensor (⊤ : Subobject I.g) x := by
    change Subobject (𝟙_ G) at x
    have e : (λ_ (𝟙_ G)).hom = (ρ_ (𝟙_ G)).hom := by monoidal
    change x.tensor (⊤ : Subobject (𝟙_ G)) = Subobject.tensor (⊤ : Subobject (𝟙_ G)) x
    apply Subobject.push_injective (λ_ (𝟙_ G)).hom
    rw [Subobject.push_top_tensor_leftUnitor,e,Subobject.push_tensor_top_rightUnitor]
  have h := (I.frame I).rect x x
  rw [← eq,inf_idem] at h
  have e := ((I.frame I).size_l x).symm.trans h
  by_cases z : size x = 0
  · rw [size_eq_zero.mp z,Degree.bot]
    exact le_rfl
  · rw [size_eq_size_top.mp (mul_left_cancel₀ z e).symm, ← I.coe_d,d]

/-- This completes all arithmetic axioms. -/
@[instance_reducible]
def over [Length.Multiplicative G] [Linear ℚ G] : OverArith K.asFiberCat where
  iLinearC := inferInstanceAs (Linear ℚ K.C)
  iMonoidalCategoryC := inferInstanceAs (MonoidalCategory K.C)
  iSymmetricCategoryC := inferInstanceAs (SymmetricCategory K.C)
  iBraided := inferInstanceAs K.η.Braided
  iηLim := inferInstanceAs (PreservesFiniteLimits K.η)
  iηColim := inferInstanceAs (PreservesFiniteColimits K.η)
  iTensorC := inferInstanceAs (TensorRightExact K.C)
  degFn := K.deg
  deg_shortExact := deg_short_exact
  deg_pos_torsion X h n := lt_of_not_ge fun h' => n (isZero_of_deg h h')
  largest_torsion := K.largest
  bundle_cover X := by
    obtain ⟨A,p,hp⟩ := K.cover X
    exact ⟨_,K.bundle_j A,p,hp⟩
  tensor_bundle _ _ := Bundle.tensor
  bundle_left X h := (Bundle.flat h).leftLim
  bundle_right X h := (Bundle.flat h).rightLim
  deg_tensor X Y h := deg_tensor h Y
  deg_bounded _ := Bundle.bounded
  degree_usc _ := Bundle.usc
  tensor_neutral _ _ := Neutral.tensor
  neutral_unit := K.neutral_unit
  torsionSize _ := torsion_size

end Seed
end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
