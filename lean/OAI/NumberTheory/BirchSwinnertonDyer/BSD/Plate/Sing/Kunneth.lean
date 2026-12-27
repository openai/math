module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pair.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.dual.DualTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
# Künneth by cubical chains

External cups over a field or (if free integral Betti) any ring.
One space finite type. Pair version later.
-/

open Function DG Shape

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  {R : Type} [CommRing R]

private theorem outerWith_q (p : M →+ N →+ P) (a : Raw X M) (b : Raw Y N) :
    outerWith X Y p (q X M a) (q Y N b) =
      q (X × Y) P ((aw X Y).dualMap P (dual.outerWith (Ch X) (Ch Y) p a b)) := by
  rw [outerWith_eq,pull_q,pull_q,cupWith_q]
  congr 1
  refine dualOver.ext fun z => ?_
  rw [rCupWith_apply,Hom.dualMap_apply]
  refine (map_aw X Y (dual.outerWith (Ch X) (Ch Y) p a b).val.toAddMonoidHom _
    (fun x y => ?_) z).symm
  exact dual.outerWith_tmul ..

theorem bEval_bOuterWith_cross (p : M →+ N →+ P) (a : Betti X M) (b : Betti Y N)
    (x : (Ch X).H) (y : (Ch Y).H) :
    bEval _ P (bOuterWith X Y p a b) (cross.H x y) =
      p (bEval X M a x) (bEval Y N b y) := by
  obtain ⟨a,ha,rfl⟩ := exists_bQ_cl a
  obtain ⟨b,hb,rfl⟩ := exists_bQ_cl b
  obtain ⟨x,hx,rfl⟩ := (Ch X).exists_cl x
  obtain ⟨y,hy,rfl⟩ := (Ch Y).exists_cl y
  rw [bEval_bQ_cl,bEval_bQ_cl,Hom.H_cl,Hom.H_cl,Pair.H_cl,Pair.H_cl]
  have hz := ((aw X Y).dualMap P).cycle ((dual.outerWith (Ch X) (Ch Y) p).cycle ha hb)
  rw [DG.cl_congr (outerWith_q p a b) (hy := (q _ P).cycle hz), bEval_cl_q _ hz,
    Hom.dualMap_apply,aw_cross,dual.outerWith_tmul]

theorem bEval_bOuter_cross (a : Betti X R) (b : Betti Y R)
    (x : (Ch X).H) (y : (Ch Y).H) :
    bEval _ R (bOuter X Y R a b) (cross.H x y) =
      bEval X R a x * bEval Y R b y := by
  have e : bOuter X Y R = bOuterWith X Y .mul := rfl
  rw [e, bEval_bOuterWith_cross]; rfl


variable (X Y) in
theorem outerWith_bilinear (p : M →+ N →+ P) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R P]
    (hl : ∀ (r : R) x y, p (r • x) y = r • p x y)
    (hr : ∀ (r : R) x y, p x (r • y) = r • p x y) :
    (outerWith X Y p).Bilinear R :=
  (cupWith_bilinear _ p R hl hr).comp
    (pull_linear continuous_fst M R) (pull_linear continuous_snd N R)

section
variable (X Y)

abbrev outerMR (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (Co X M).Pair (Co Y R) (Co (X × Y) M) :=
  outerWith X Y (AddMonoidHom.smul.flip : M →+ R →+ M)

abbrev outerRM (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    (Co X R).Pair (Co Y M) (Co (X × Y) M) :=
  outerWith X Y (AddMonoidHom.smul : R →+ M →+ M)

variable (M R)

theorem outerMR_self : outerMR X Y R R = outer X Y R :=
  congrArg (outerWith X Y) (AddMonoidHom.ext fun _ => AddMonoidHom.ext fun _ => mul_comm ..)

theorem outerRM_self : outerRM X Y R R = outer X Y R := rfl

variable [Module R M]

theorem outerMR_bilinear : (outerMR X Y M R).Bilinear R :=
  outerWith_bilinear X Y _ R (fun _ _ _ => smul_comm _ _ _) (fun _ _ _ => mul_smul ..)

variable {M} in
theorem outerRM_bilinear (M : Type) [AddCommGroup M] [Module R M] :
    (outerRM X Y R M).Bilinear R :=
  outerWith_bilinear X Y _ R (fun _ _ _ => mul_smul ..) (fun _ _ _ => smul_comm _ _ _)

private theorem kunneth_iff_dual :
    (dual.outer (Ch X) (Ch Y) M R).Kunneth R ↔
      (outerMR X Y M R).Kunneth R := by
  have qi := (q_qi (X × Y) M).comp ((aw_he X Y).dualMap R M).qi
  refine Pair.kunneth_congr_QI _ _ _
    (q_linear X M R) (q_linear Y R R) (q_qi X M) (q_qi Y R)
    (dual.outer_bilinear ..) (outerMR_bilinear ..) qi ?_
  exact fun a b => (outerWith_q _ a b).symm

end

namespace FiniteType
variable (hy : FiniteType Y) (X M R)
include hy

section
variable (K : Type) [Field K]

theorem kunnethMR [Module K M] : (outerMR X Y M K).Kunneth K := by
  have := hy.homology
  exact (kunneth_iff_dual X Y M K).mp (dual.outer_kunneth ..)

theorem kunneth : (outer X Y K).Kunneth K := by
  rw [← outerMR_self]
  exact hy.kunnethMR X K K
end

section
variable [Module.Free ℤ (Betti Y ℤ)]

theorem kunnethMR_free [Module R M] : (outerMR X Y M R).Kunneth R := by
  have := hy.homology
  have := hy.free_iff.mp inferInstance
  exact (kunneth_iff_dual X Y M R).mp (dual.outer_kunneth_free ..)

theorem kunneth_free : (outer X Y R).Kunneth R := by
  rw [← outerMR_self]
  exact hy.kunnethMR_free X R R
end
end FiniteType

/-! ## Symmetry -/

theorem bPull_swap_bOuterWith (p : M →+ N →+ P) (a : Betti X M) (b : Betti Y N) :
    bPull continuous_swap P (bOuterWith X Y p a b) =
      (bOuterWith Y X p.flip).flip a b := by
  induction a using DG.induction with
  | add _ _ ha ha' => simp only [map_add,AddMonoidHom.add_apply,ha,ha']
  | deg i a ha =>
    rw [bPull_bOuterWith,Pair.flip_left _ ha,bOuterWith_eq]
    change bCupWith (Y × X) p (bPull continuous_snd M a) (bPull continuous_fst N b) = _
    rw [bCupWith_comm_left p ((bPull continuous_snd M).deg ha)]
    simp

theorem bPull_swap_bOuter (a : Betti X R) (b : Betti Y R) :
    bPull continuous_swap R (bOuter X Y R a b) = (bOuter Y X R).flip a b := by
  have e : (AddMonoidHom.mul (R := R)).flip = .mul := by ext; exact mul_comm ..
  unfold bOuter outer
  rw [bPull_swap_bOuterWith,e]

variable (X Y M) in
theorem bPull_swap_bijective : Bijective (bPull (continuous_swap (X := X) (Y := Y)) M) := by
  have aux {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (a : Betti (X × Y) M) :
      bPull continuous_swap M (bPull continuous_swap M a) = a := by
    rw [bPull_bPull]
    show bPull continuous_id M a = _
    rw [bPull_id]; rfl
  exact ⟨LeftInverse.injective aux, RightInverse.surjective aux⟩

variable (X Y M R) in
theorem kunnethRM_iff [Module R M] :
    (outerRM X Y R M).Kunneth R ↔ (outerMR Y X M R).Kunneth R := by
  refine Iff.trans ?_ Pair.kunneth_flip_iff
  refine Pair.kunneth_congr .id .id _ (outerRM_bilinear ..) (outerMR_bilinear ..).flip
    bijective_id bijective_id (bPull_swap_bijective Y X M) ?_
  intro a b
  rw [Pair.H_flip, LinearMap.id_apply, LinearMap.id_apply]
  unfold outerRM outerMR
  rw [bPull_swap_bOuterWith]

variable (X Y R) in
theorem kunneth_comm : (outer X Y R).Kunneth R ↔ (outer Y X R).Kunneth R := by
  rw [← outerRM_self X Y R, kunnethRM_iff, outerMR_self]

namespace FiniteType

variable (hx : FiniteType X) (Y)
include hx

section
variable (K : Type) [Field K]

theorem kunneth_left : (outer X Y K).Kunneth K :=
  (kunneth_comm ..).mpr (hx.kunneth Y K)

theorem kunnethRM (M : Type) [AddCommGroup M] [Module K M] :
    (outerRM X Y K M).Kunneth K :=
  (kunnethRM_iff ..).mpr (hx.kunnethMR Y M K)
end

variable (R) [Module.Free ℤ (Betti X ℤ)]

theorem kunneth_left_free : (outer X Y R).Kunneth R :=
  (kunneth_comm ..).mpr (hx.kunneth_free Y R)

theorem kunnethRM_free (M : Type) [AddCommGroup M] [Module R M] :
    (outerRM X Y R M).Kunneth R :=
  (kunnethRM_iff ..).mpr (hx.kunnethMR_free Y M R)

theorem free_prod_left [Module.Free ℤ (Betti Y ℤ)] : Module.Free ℤ (Betti (X × Y) ℤ) :=
  Module.Free.of_equiv (LinearEquiv.ofBijective _ (hx.kunneth_left_free Y ℤ).bijective_tensor)

end FiniteType

variable (X) [Module.Free ℤ (Betti X ℤ)] [Module.Free ℤ (Betti Y ℤ)] in
theorem FiniteType.free_prod (hy : FiniteType Y) : Module.Free ℤ (Betti (X × Y) ℤ) :=
  Module.Free.of_equiv (LinearEquiv.ofBijective _ (hy.kunneth_free X ℤ).bijective_tensor)

/-! ## Products -/

variable (X) in
theorem bOuter_bOne_left (b : Betti Y R) :
    bOuter X Y R (bOne X R) b = bPull continuous_snd R b := by
  rw [bOuter_eq,bPull_bOne,bOne_bCup]

variable (Y) in
theorem bOuter_bOne_right (a : Betti X R) :
    bOuter X Y R a (bOne Y R) = bPull continuous_fst R a := by
  rw [bOuter_eq,bPull_bOne,bCup_bOne]

variable (X Y R) in
theorem bOuter_bOne : bOuter X Y R (bOne X R) (bOne Y R) = bOne _ R := by
  rw [bOuter_bOne_left,bPull_bOne]

variable (a : Betti X R) {b : Betti Y R} {c : Betti X R} {i j : ℤ}

theorem bCup_bOuter_left (hb : (Betti Y R).Deg i b) (c : Betti X R) (d) :
    bCup _ R (bOuter X Y R a b) (bOuter X Y R c d) =
      bOuter X Y R (bCup X R a ((Betti X R).par i c)) (bCup Y R b d) := by
  rw [bOuter_eq,bOuter_eq,bOuter_eq,bPull_bCup,bPull_bCup,
    bCup_assoc,← bCup_assoc (bPull continuous_snd R b),
    bCup_comm_left ((bPull continuous_snd R).deg hb)]
  simp [bCup_assoc]

theorem bCup_bOuter_right (b : Betti Y R) (hc : (Betti X R).Deg j c) (d) :
    bCup _ R (bOuter X Y R a b) (bOuter X Y R c d) =
      bOuter X Y R (bCup X R a c) (bCup Y R ((Betti Y R).par j b) d) := by
  rw [bOuter_eq,bOuter_eq,bOuter_eq,bPull_bCup,bPull_bCup,
    bCup_assoc,← bCup_assoc (bPull continuous_snd R b),
    bCup_comm_right _ ((bPull continuous_fst R).deg hc)]
  simp [bCup_assoc]

theorem bCup_bOuter (hb : (Betti Y R).Deg i b) (hc : (Betti X R).Deg j c) (d) :
    bCup _ R (bOuter X Y R a b) (bOuter X Y R c d) =
      tw (i*j) (bOuter X Y R (bCup X R a c) (bCup Y R b d)) := by
  rw [bCup_bOuter_left a hb,hc.par]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
