module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.Additivity
public import Mathlib.RingTheory.Nilpotent.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.DetMatrix
import Mathlib.Tactic.LinearCombination

/-!
# Relative torsion for paired complexes

This is acyclic log torsion *relative to* the original pairing differential.
That is: contract the volume line using the actual differential and a second time
using the basic differential, and take the difference. Since the latter complex
is just split pairs, its contraction is the same as swapping lanes between even
and odd slots. We develop the relative theory and its functoriality in terms of
such swaps.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Paired
variable {C E : Type*} [Category C] [Preadditive C] [Category E] [Preadditive E]
  {R S : ZMod 2 → C} (s : Sums R) (t : Sums S)

/-- Identify the even and odd slots by matching echoes and heads. -/
def slotSwap : (s 0).pt ⟶ (s 1).pt :=
  (s 1).lift (s 0).snd (s 0).fst

@[reassoc (attr := simp)] lemma slotSwap_fst : slotSwap s ≫ (s 1).fst = (s 0).snd :=
  (s 1).lift_fst ..

@[reassoc (attr := simp)] lemma slotSwap_snd : slotSwap s ≫ (s 1).snd = (s 0).fst :=
  (s 1).lift_snd ..

@[reassoc (attr := simp)] lemma inl_slotSwap : (s 0).inl ≫ slotSwap s = (s 1).inr := by
  apply (s 1).hom_ext
  · erw [Category.assoc, slotSwap_fst, BinaryBicone.inl_snd, BinaryBicone.inr_fst]
  · erw [Category.assoc, slotSwap_snd, BinaryBicone.inl_fst, BinaryBicone.inr_snd]

@[reassoc (attr := simp)] lemma inr_slotSwap : (s 0).inr ≫ slotSwap s = (s 1).inl := by
  apply (s 1).hom_ext
  · erw [Category.assoc, slotSwap_fst, BinaryBicone.inr_snd, BinaryBicone.inl_fst]
  · erw [Category.assoc, slotSwap_snd, BinaryBicone.inr_fst, BinaryBicone.inl_snd]

instance : IsIso (slotSwap s) := by
  refine ⟨(s 0).lift (s 1).snd (s 1).fst, ?_, ?_⟩
  · apply (s 0).hom_ext
    · erw [Category.assoc, Category.id_comp, BinSum.lift_fst, slotSwap_snd]
    · erw [Category.assoc, Category.id_comp, BinSum.lift_snd, slotSwap_fst]
  · apply (s 1).hom_ext
    · erw [Category.assoc, Category.id_comp, slotSwap_fst, BinSum.lift_snd]
    · erw [Category.assoc, Category.id_comp, slotSwap_snd, BinSum.lift_fst]

@[reassoc] lemma slotSwap_naturality (f : ∀ i, R i ⟶ S i) :
    slotSwap s ≫ (s 1).map (t 1) (f (1-1)) (f 1) =
      (s 0).map (t 0) (f (0-1)) (f 0) ≫ slotSwap t := by
  apply (t 1).hom_ext
  · erw [Category.assoc, Category.assoc, BinSum.map_fst, slotSwap_fst_assoc, slotSwap_fst,
      BinSum.map_snd]
    rfl
  · erw [Category.assoc, Category.assoc, BinSum.map_snd, slotSwap_snd_assoc, slotSwap_snd,
      BinSum.map_fst]
    rfl

lemma map_slotSwap (F : C ⥤ E) [F.Additive] :
    F.map (slotSwap s) = slotSwap (R := fun i => F.obj (R i)) (fun i => (s i).image F) :=
  BinSum.image_lift ..

@[reassoc] lemma Pair.slotSwap_comm {X Y : Pair C (ZMod 2)} (s : Sums X.R) (t : Sums Y.R)
    (f : X ⟶ Y) :
    slotSwap s ≫ (complexMap' s t f).f 1 = (complexMap' s t f).f 0 ≫ slotSwap t :=
  slotSwap_naturality s t f.f

end BSD.P3.Paired

open BSD.P3.Paired

variable {C E : Type*} [Category C] [Abelian C] [Category E] [Abelian E]
  {P : ObjectProperty C} {Q : ObjectProperty E}
  {X Y Z : Pair C (ZMod 2)}

namespace CategoryTheory.ObjectProperty.StrictAcyclic
open _root_.CategoryTheory.ObjectProperty

lemma map_pair [Q.IsClosedUnderIsomorphisms] {F : C ⥤ E} [F.Additive]
    (h : P.StrictAcyclic X.complex) (hf : P.ExactInto Q F) :
    Q.StrictAcyclic (X.map F).complex :=
  (h.map hf).of_iso (X.complexCompare' _ F (std _))

end CategoryTheory.ObjectProperty.StrictAcyclic

namespace BSD.SharedCat.Det

variable (D : Det P)

/-- Acyclic relative torsion (only meaningfully defined for strict acyclic). -/
def rel (X : Pair C (ZMod 2)) : ℝ :=
  D.torsion X.complex + D.iso (slotSwap (std X.R))

lemma shift_rel (w : C → ℝ) (X : Pair C (ZMod 2)) :
    (D.shift w).rel X = D.rel X := by
  unfold rel
  rw [shift_iso, shift_torsion]
  unfold Pair.complex
  rw [X.complex'_X, X.complex'_X]
  linear_combination

lemma rel_eq [P.IsClosedUnderIsomorphisms] (X : Pair C (ZMod 2))
    (h : P.StrictAcyclic X.complex) (s : Sums X.R) :
    D.rel X = D.torsion (X.complex' s) + D.iso (slotSwap s) :=
  D.torsion_add_iso_iso (X.changeSums (std X.R) s) h (slotSwap (std X.R)) (slotSwap s)
    (Pair.slotSwap_comm _ _ (𝟙 X))

lemma rel_iso [P.IsClosedUnderIsomorphisms] (e : X ≅ Y)
    (h : P.StrictAcyclic X.complex) :
    D.rel X = D.rel Y :=
  D.torsion_add_iso_iso (Pair.complexMapIso' (std _) (std _) e) h (slotSwap (std X.R))
    (slotSwap (std Y.R)) (Pair.slotSwap_comm _ _ e.hom)

lemma rel_map (D : Det Q) [Q.IsClosedUnderIsomorphisms]
    {F : C ⥤ E} [F.Additive] (h : P.StrictAcyclic X.complex) (hf : P.ExactInto Q F) :
    D.rel (X.map F) = (D.pullback hf).rel X := by
  let sf := fun i => (std X.R i).image F
  unfold rel
  rw [← D.torsion_map h hf, pullback_iso]
  have hIso : IsIso (F.map (slotSwap (std X.R))) := inferInstance
  refine Eq.symm (@torsion_add_iso_iso _ _ _ _ D _ _ _ (X.complexCompare' (std _) F (std _))
    (h.map hf) (F.map (slotSwap (std X.R))) (slotSwap (std (X.map F).R)) hIso _ ?_)
  rw [map_slotSwap]
  exact slotSwap_naturality sf (std (X.map F).R) fun _ => 𝟙 _

lemma rel_ses (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : ∀ i, P.SES (((Pair.complexFunctor C _).map f).f i)
      (((Pair.complexFunctor C _).map g).f i))
    (hx : P.StrictAcyclic X.complex) (hy : P.StrictAcyclic Y.complex)
    (hz : P.StrictAcyclic Z.complex) :
    D.rel Y = D.rel X + D.rel Z :=
  D.torsion_add_iso_ses (Pair.complexMap' (std _) (std _) f)
    (Pair.complexMap' (std _) (std _) g) s hx hy hz
    (slotSwap (std X.R)) (slotSwap (std Y.R)) (slotSwap (std Z.R))
    (Pair.slotSwap_comm ..) (Pair.slotSwap_comm ..)

end BSD.SharedCat.Det

namespace BSD.BinSum

variable {A B : C} (s : BinSum A B)

lemma ses_inl [P.IsClosedUnderBinaryProducts] (a : P A) (b : P B) :
    P.SES s.inl s.snd := by
  refine ⟨a, ?_, b, by simp, ShortComplex.Splitting.shortExact ?_⟩
  · exact P.prop_of_isLimit_binaryFan s.isBilimit.isLimit a b
  · exact ⟨s.fst, s.inr, by exact s.inl_fst, by exact s.inr_snd, s.total⟩

lemma ses_inr [P.IsClosedUnderBinaryProducts] (a : P A) (b : P B) :
    P.SES s.inr s.fst :=
  s.swap.ses_inl b a

end BSD.BinSum

namespace BSD.SharedCat.Det

variable (D : Det P) [P.IsClosedUnderBinaryProducts] [P.ContainsZero]

lemma iso_slotSwap {R : ZMod 2 → C} (lanes : ∀ i, P (R i)) (s : Sums R) :
    D.iso (slotSwap s) = D.ses (s 1).inl (s 1).snd - D.ses (s 0).inl (s 0).snd := by
  have h₀ := (s 0).ses_inl (lanes _) (lanes _)
  have h₁ := (s 1).ses_inl (lanes _) (lanes _)
  have h₁' := (s 1).ses_inr (lanes _) (lanes _)
  erw [D.toPreDet.iso_middle (X' := R (0-1)) (Z' := R 0) h₀ h₁' (𝟙 _) _ (𝟙 _) ?_ ?_,
    D.toPreDet.iso_id h₀.left, D.toPreDet.iso_id h₀.right, add_zero, zero_add,
    D.ses_symm h₁' h₁ (by simp) (by simp)]
  · erw [inl_slotSwap, Category.id_comp]
  · erw [slotSwap_fst, Category.comp_id]

variable [P.IsClosedUnderIsomorphisms]

lemma rel_eq_ses (X : Pair C (ZMod 2)) (h : P.StrictAcyclic X.complex)
    (lanes : ∀ i, P (X.R i)) (s : Sums X.R) :
    D.rel X = D.torsion (X.complex' s) -
      (D.ses (s 0).inl (s 0).snd - D.ses (s 1).inl (s 1).snd) := by
  rw [D.rel_eq X h s, D.iso_slotSwap lanes]
  linear_combination

/-! ### Pivots -/

open Blocks

variable {R : ZMod 2 → C}

private lemma basic_sq₀ (s : Sums R) :
    (s 0).snd ≫ (s 1).inl = ((basic R).complex' (basic_isDiff R) s).d 0 1 := by
  refine Eq.trans ?_ ((basic R).complex'_d _ s 0).symm
  simp only [d, block', BinSum.mat, basic_a, zero_comp, basic_p, Category.id_comp,
    BinSum.desc_right, basic_b, basic_c, BinSum.desc_left, comp_zero, BinSum.lift_left,
    Category.assoc]
  erw [eqToHom_refl, Category.id_comp]
  rfl

private lemma basic_sq₁ (s : Sums R) :
    (s 1).snd ≫ (s 0).inl = ((basic R).complex' (basic_isDiff R) s).d 1 0 := by
  refine Eq.trans ?_ ((basic R).complex'_d _ s 1).symm
  simp only [d, block', BinSum.mat, basic_a, zero_comp, basic_p, Category.id_comp,
    BinSum.desc_right, basic_b, basic_c, BinSum.desc_left, comp_zero, BinSum.lift_left,
    Category.assoc]
  erw [eqToHom_refl, Category.id_comp]
  rfl

omit [P.ContainsZero] in
lemma strict_basic (lanes : ∀ i, P (R i)) (s : Sums R) :
    P.StrictAcyclic ((basic R).complex' (basic_isDiff R) s) :=
  .of_ses₂ _ ((s 0).ses_inl (lanes _) (lanes _)) ((s 1).ses_inl (lanes _) (lanes _))
    (basic_sq₀ _) (basic_sq₁ _)

omit [P.ContainsZero] in
lemma torsion_basic (lanes : ∀ i, P (R i)) (s : Sums R) :
    D.torsion ((basic R).complex' (basic_isDiff R) s) =
      D.ses (s 0).inl (s 0).snd - D.ses (s 1).inl (s 1).snd :=
  D.torsion_eq _ ((s 0).ses_inl (lanes _) (lanes _)) ((s 1).ses_inl (lanes _) (lanes _))
    (basic_sq₀ _) (basic_sq₁ _)

lemma rel_eq_sub (X : Pair C (ZMod 2)) (h : P.StrictAcyclic X.complex)
    (lanes : ∀ i, P (X.R i)) (s : Sums X.R) :
    D.rel X = D.torsion (X.complex' s) -
      D.torsion ((basic X.R).complex' (basic_isDiff _) s) := by
  rw [D.rel_eq_ses X h lanes s, D.torsion_basic lanes]

omit [P.ContainsZero] in
lemma strict_of_pivot (X : Pair C (ZMod 2)) [∀ i, IsIso (X.blocks.p i)]
    (lanes : ∀ i, P (X.R i)) :
    P.StrictAcyclic X.complex :=
  (strict_basic lanes (std _)).of_iso (X.pivotIso _)

lemma rel_eq_pivot (X : Pair C (ZMod 2)) [∀ i, IsIso (X.blocks.p i)]
    (lanes : ∀ i, P (X.R i)) :
    D.rel X = D.iso (X.blocks.p 1) - D.iso (X.blocks.p 0) := by
  let s := std X.R
  rw [D.rel_eq_sub X (strict_of_pivot X lanes) lanes s,
    D.torsion_iso (X.pivotIso s) (strict_basic lanes s)]
  have diag (i : ZMod 2) :
      D.iso ((X.pivotIso s).hom.f i) = D.iso (X.blocks.p (i-1)) := by
    rw [X.pivotIso_hom_f, X.pivot_eq, D.toPreDet.iso_auto
      ((s i).ses_inr (lanes _) (lanes _)) (𝟙 _) _ (X.blocks.p (i-1)) (by simp) (by simp),
      D.toPreDet.iso_id (lanes _), zero_add]
  rw [diag, diag]
  rfl

lemma rel_of_nilpotent [P.IsClosedUnderKernels] (X : Pair C (ZMod 2))
    (h : ∀ i, IsNilpotent (show End _ from X.blocks.p i - 𝟙 _))
    (lanes : ∀ i, P (X.R i)) :
    P.StrictAcyclic X.complex ∧ D.rel X = 0 := by
  have hi (i) : IsIso (X.blocks.p i) := by
    rw [← add_sub_cancel (𝟙 _) (X.blocks.p i)]
    exact (isUnit_iff_isIso _).mp (h i).isUnit_one_add
  refine ⟨strict_of_pivot X lanes, ?_⟩
  have van (i) : D.iso (X.blocks.p i) = 0 := by
    rw [← add_sub_cancel (𝟙 _) (X.blocks.p i)]
    exact D.toPreDet.iso_unipotent (lanes _) _ (h i)
  rw [D.rel_eq_pivot X lanes, van, van, sub_self]

end BSD.SharedCat.Det

end OAI.NumberTheory.BirchSwinnertonDyer
