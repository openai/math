module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-!
Relative Künneth via the long exact sequence.
-/

namespace DG

variable {R : Type} [CommRing R]
  {A B C D A' B' C' : DG}
  [Module R A] [Module R B] [Module R C] [Module R D]
  [A.Linear R] [B.Linear R] [C.Linear R] [D.Linear R]
  {i j k i' j' k' : ℤ}

open tensor

variable (D) in
theorem LES.tensorLeft [Module.Flat R D] {f : A.Hom B i} {g : B.Hom C j} {h : C.Hom A k}
    (s : LES f g h) (hf : f.Linear R) (hg : g.Linear R) (hh : h.Linear R) :
    LES (mapLeft R D f hf) (mapLeft R D g hg) (mapLeft R D h hh) where
  left := exact_mapLeft D _ _ s.left
  middle := exact_mapLeft D _ _ s.middle
  right := exact_mapLeft D _ _ s.right

private theorem liftTensor_sq
    {f : A.Hom B i} {f' : A'.Hom B' i'} {p : A.Pair D A'} {q : B.Pair D B'}
    (hf : f.Linear R) (hp : p.Balanced R) (hq : q.Balanced R)
    (sq : ∀ a d, f' (p a d) = q (f a) d) (z) :
    f' (p.liftTensor hp z) = q.liftTensor hq (mapLeft R D f hf z) := by
  induction z using tensor.induction with
  | tmul => simp [sq]
  | add _ _ u v => simp only [map_add,u,v]

theorem Pair.kunneth_of_les
    [Module R A'] [Module R B'] [Module R C'] [A'.Linear R] [B'.Linear R] [C'.Linear R]
    [Module.Flat R D.H]
    {f : A.H.Hom B.H i} {g : B.H.Hom C.H j} {h : C.H.Hom A.H k}
    {f' : A'.H.Hom B'.H i'} {g' : B'.H.Hom C'.H j'} {h' : C'.H.Hom A'.H k'}
    {p : A.Pair D A'} {q : B.Pair D B'} {r : C.Pair D C'}
    (s : LES f g h) (s' : LES f' g' h')
    (hf : f.Linear R) (hg : g.Linear R) (hh : h.Linear R)
    (hp : p.Bilinear R) (hq : q.Kunneth R) (hr : r.Kunneth R)
    (ef : ∀ a d, f' (p.H a d) = q.H (f a) d)
    (eg : ∀ b d, g' (q.H b d) = r.H (g b) d)
    (eh : ∀ c d, h' (r.H c d) = p.H (h c) d) :
    p.Kunneth R :=
  ⟨hp, (s.tensorLeft D.H hf hg hh).bijective_left s' _
    (q.H.liftTensor hq.bilinear.H.balanced)
    (r.H.liftTensor hr.bilinear.H.balanced)
    (liftTensor_sq hf _ _ ef) (liftTensor_sq hg _ _ eg) (liftTensor_sq hh _ _ eh)
    hq.bijective hr.bijective⟩

end DG

namespace Sing

open DG

variable {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  {f : A → X}

theorem kunneth_rel_of_flat
    {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    {R : Type} [CommRing R] [Module R M] [Module R N] [Module R P]
    [Module.Flat R (Betti Y N)]
    (hf : Continuous f) (p : M →+ N →+ P)
    (hr : (relOuterWith hf Y p).Bilinear R)
    (hx : (outerWith X Y p).Kunneth R)
    (ha : (outerWith A Y p).Kunneth R) :
    (relOuterWith hf Y p).Kunneth R := by
  let hy := continuous_id (X := Y)
  refine Pair.kunneth_of_les (pull hf M).fiber_les (pull (hf.prodMap hy) P).fiber_les
    (bRelOut_linear hf M R) (bPull_linear hf M R) (bRelIn_linear hf M R)
    hr hx ha (bRelOut_bRelOuterWith hf p) ?_
    (fun a b => (bRelOuterWith_bRelIn hf p a b).symm)
  intro a b
  have h := bPull_prod_bOuterWith hf hy p a b
  rw [bPull_id] at h
  exact h

abbrev relOuterMR (hf : Continuous f) (Y : Type) [TopologicalSpace Y]
    (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (Rel hf M).Pair (Co Y R) (Rel (hf.prodMap (continuous_id (X := Y))) M) :=
  relOuterWith hf Y AddMonoidHom.smul.flip

abbrev relOuterRM (hf : Continuous f) (Y : Type) [TopologicalSpace Y]
    (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    (Rel hf R).Pair (Co Y M) (Rel (hf.prodMap (continuous_id (X := Y))) M) :=
  relOuterWith hf Y AddMonoidHom.smul

section
variable (hf : Continuous f) (Y : Type) [TopologicalSpace Y]

theorem relOuterMR_bilinear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (relOuterMR hf Y M R).Bilinear R :=
  relOuterWith_bilinear hf Y _ R (fun _ _ _ => smul_comm _ _ _) (fun _ _ _ => mul_smul ..)

theorem relOuterRM_bilinear (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    (relOuterRM hf Y R M).Bilinear R :=
  relOuterWith_bilinear hf Y _ R (fun _ _ _ => mul_smul ..) (fun _ _ _ => smul_comm _ _ _)

variable (R : Type) [CommRing R]

theorem relOuterMR_self : relOuterMR hf Y R R = relOuter hf Y R :=
  congrArg (relOuterWith hf Y) (AddMonoidHom.ext fun _ => AddMonoidHom.ext fun _ => mul_comm ..)

theorem relOuterRM_self : relOuterRM hf Y R R = relOuter hf Y R := rfl
end

namespace FiniteType

section
variable (hy : FiniteType Y) (hf : Continuous f)
include hy

theorem kunneth_relMR (M K : Type) [AddCommGroup M] [Field K] [Module K M] :
    (relOuterMR hf Y M K).Kunneth K :=
  kunneth_rel_of_flat hf _ (relOuterMR_bilinear hf Y M K)
    (hy.kunnethMR X M K) (hy.kunnethMR A M K)

theorem kunneth_rel (K : Type) [Field K] :
    (relOuter hf Y K).Kunneth K := by
  rw [← relOuterMR_self]
  exact hy.kunneth_relMR hf K K

variable [Module.Free ℤ (Betti Y ℤ)]

theorem kunneth_relMR_free (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (relOuterMR hf Y M R).Kunneth R := by
  have := hy.free_self R
  exact kunneth_rel_of_flat hf _ (relOuterMR_bilinear hf Y M R)
    (hy.kunnethMR_free X M R) (hy.kunnethMR_free A M R)

theorem kunneth_rel_free (R : Type) [CommRing R] :
    (relOuter hf Y R).Kunneth R := by
  rw [← relOuterMR_self]
  exact hy.kunneth_relMR_free hf R R
end

section
variable (hx : FiniteType X) (ha : FiniteType A) (hf : Continuous f)
  (Y : Type) [TopologicalSpace Y]
include hx ha

theorem kunneth_relRM (K M : Type) [Field K] [AddCommGroup M] [Module K M] :
    (relOuterRM hf Y K M).Kunneth K :=
  kunneth_rel_of_flat hf _ (relOuterRM_bilinear hf Y K M)
    (hx.kunnethRM Y K M) (ha.kunnethRM Y K M)

theorem kunneth_rel_left (K : Type) [Field K] :
    (relOuter hf Y K).Kunneth K := by
  rw [← relOuterRM_self]
  exact hx.kunneth_relRM ha hf Y K K

end
end FiniteType

/-! ## Products -/

variable (hf : Continuous f) {R : Type} [CommRing R]

variable (Y) in
theorem bRelOuter_bOne (a : RelBetti hf R) :
    bRelOuter hf Y R a (bOne Y R) =
      bRelPull _ hf continuous_fst continuous_fst (fun _ => rfl) R a := by
  rw [bRelOuter_eq,bPull_bOne,bRelCup_bOne]

variable (a : RelBetti hf R) {b : Betti Y R} {c : Betti X R} {i j : ℤ}

theorem bRelCup_bRelOuter_left (hb : (Betti Y R).Deg i b) (c : Betti X R) (d) :
    bRelCup _ R (bRelOuter hf Y R a b) (bOuter X Y R c d) =
      bRelOuter hf Y R (bRelCup hf R a ((Betti X R).par i c)) (bCup Y R b d) := by
  rw [bRelOuter_eq,bOuter_eq,bRelOuter_eq,bRelPull_bRelCup,bPull_bCup,
    bRelCup_assoc,← bCup_assoc (bPull continuous_snd R b),
    bCup_comm_left ((bPull continuous_snd R).deg hb)]
  simp [bRelCup_assoc,bCup_assoc]

theorem bRelCup_bRelOuter_right (b : Betti Y R) (hc : (Betti X R).Deg j c) (d) :
    bRelCup _ R (bRelOuter hf Y R a b) (bOuter X Y R c d) =
      bRelOuter hf Y R (bRelCup hf R a c) (bCup Y R ((Betti Y R).par j b) d) := by
  rw [bRelOuter_eq,bOuter_eq,bRelOuter_eq,bRelPull_bRelCup,bPull_bCup,
    bRelCup_assoc,← bCup_assoc (bPull continuous_snd R b),
    bCup_comm_right _ ((bPull continuous_fst R).deg hc)]
  simp [bRelCup_assoc,bCup_assoc]

theorem bRelCup_bRelOuter (hb : (Betti Y R).Deg i b) (hc : (Betti X R).Deg j c) (d) :
    bRelCup _ R (bRelOuter hf Y R a b) (bOuter X Y R c d) =
      tw (i*j) (bRelOuter hf Y R (bRelCup hf R a c) (bCup Y R b d)) := by
  rw [bRelCup_bRelOuter_left hf a hb,hc.par]
  simp

end Sing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
