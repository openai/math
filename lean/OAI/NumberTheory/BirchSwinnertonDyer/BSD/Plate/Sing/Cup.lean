module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Support

@[expose] public noncomputable section

/-!
# Cup product with supports
Internal: `kRightWith`, `kLeftWith`, `kCupWith`.
External: `kOuterWith`.

All are DG pairings restricted from ordinary cup product on cochains;
they induce cohomology products via `.H`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

open Function Set Topology Filter

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' : Type} [CommRing R] [CommRing R']
  {f : X → Y} {g : Y → Z}
  {F G H : Filter X}

theorem supp_cupWith (p : M →+ N →+ L) (a : Co X M) (b : Co X N) :
    supp (cupWith X p a b) ⊆ supp a ∩ supp b :=
  fun _ h => ⟨fun ha => h (ha.cupWith_left p b), fun hb => h (hb.cupWith_right p a)⟩

theorem supp_cup (a b : Co X R) :
    supp (cup X R a b) ⊆ supp a ∩ supp b :=
  supp_cupWith ..

theorem supp_outerWith (p : M →+ N →+ L) (a : Co X M) (b : Co Y N) :
    supp (outerWith X Y p a b) ⊆ supp a ×ˢ supp b := by
  rw [outerWith_eq]
  exact (supp_cupWith _ _ _).trans (inter_subset_inter (supp_pull _ _) (supp_pull _ _))

theorem supp_outer (a : Co X R) (b : Co Y R) :
    supp (outer X Y R a b) ⊆ supp a ×ˢ supp b :=
  supp_outerWith ..

/-- Both factors have support conditions. -/
def kCupWith (h : H ≤ F ⊔ G) (p : M →+ N →+ L) :
    DG.Pair (KCo F M) (KCo G N) (KCo H L) :=
  (cupWith X p).restrict _ _ _ fun a ha b hb =>
    mem_KSub.mpr ((eventually_sup.mpr
      ⟨(mem_KSub.mp ha).mono fun _ ha => ha.cupWith_left p b,
       (mem_KSub.mp hb).mono fun _ hb => hb.cupWith_right p a⟩).filter_mono h)

/-- Action from the right: the left factor has support condition. -/
def kRightWith (F : Filter X) (p : M →+ N →+ L) :
    DG.Pair (KCo F M) (Co X N) (KCo F L) :=
  ((cupWith X p).comp (kι F M) (Co X N).id).codRestrict _ fun a b =>
    mem_KSub.mpr ((kEventually a).mono fun _ h => h.cupWith_left p b)

/-- Action from the left: the right factor has support condition. -/
def kLeftWith (F : Filter X) (p : M →+ N →+ L) :
    DG.Pair (Co X M) (KCo F N) (KCo F L) :=
  ((cupWith X p).comp (Co X M).id (kι F N)).codRestrict _ fun a b =>
    mem_KSub.mpr ((kEventually b).mono fun _ h => h.cupWith_right p a)

@[simp] theorem coe_kCupWith (h : H ≤ F ⊔ G) (p : M →+ N →+ L)
    (a : KCo F M) (b : KCo G N) :
    (kCupWith h p a b : Co X L) = cupWith X p a b := rfl

abbrev kCup (h : H ≤ F ⊔ G) (R : Type) [CommRing R] :
    DG.Pair (KCo F R) (KCo G R) (KCo H R) :=
  kCupWith h .mul

theorem coe_kCup (h : H ≤ F ⊔ G) (a : KCo F R) (b : KCo G R) :
    (kCup h R a b : Co X R) = cup X R a b := rfl

@[simp] theorem coe_kRightWith (p : M →+ N →+ L)
    (a : KCo F M) (b : Co X N) :
    (kRightWith F p a b : Co X L) = cupWith X p a b := rfl

abbrev kRight (F : Filter X) (R : Type) [CommRing R] :
    DG.Pair (KCo F R) (Co X R) (KCo F R) :=
  kRightWith F .mul

theorem coe_kRight (F : Filter X) (a : KCo F R) (b : Co X R) :
    (kRight F R a b : Co X R) = cup X R a b := rfl

@[simp] theorem coe_kLeftWith (p : M →+ N →+ L)
    (a : Co X M) (b : KCo F N) :
    (kLeftWith F p a b : Co X L) = cupWith X p a b := rfl

abbrev kLeft (F : Filter X) (R : Type) [CommRing R] :
    DG.Pair (Co X R) (KCo F R) (KCo F R) :=
  kLeftWith F .mul

theorem coe_kLeft (F : Filter X) (a : Co X R) (b : KCo F R) :
    (kLeft F R a b : Co X R) = cup X R a b := rfl

theorem kCupWith_bilinear (h : H ≤ F ⊔ G) (p : M →+ N →+ L)
    (R : Type) [CommRing R] [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (kCupWith h p).Bilinear R :=
  (cupWith_bilinear _ _ _ hl hr).restrict _ _ _ _

theorem kCupWith_smul_bilinear (h : H ≤ F ⊔ G) (R M : Type) [CommRing R]
    [AddCommGroup M] [Module R M] :
    (kCupWith h (.smul : R →+ M →+ M)).Bilinear R :=
  kCupWith_bilinear _ _ _ smul_assoc (fun r a b => smul_comm a r b)

theorem kCup_bilinear (h : H ≤ F ⊔ G) (R : Type) [CommRing R] :
    (kCup h R).Bilinear R :=
  kCupWith_smul_bilinear _ R R

theorem kRightWith_bilinear (F : Filter X) (p : M →+ N →+ L)
    (R : Type) [CommRing R] [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (kRightWith F p).Bilinear R :=
  ((cupWith_bilinear _ _ _ hl hr).comp (kι_linear _ _ _) (DG.id_linear _ _)).codRestrict _ _

theorem kRightWith_smul_bilinear (F : Filter X) (R M : Type) [CommRing R]
    [AddCommGroup M] [Module R M] :
    (kRightWith F (.smul : R →+ M →+ M)).Bilinear R :=
  kRightWith_bilinear _ _ _ smul_assoc (fun r a b => smul_comm a r b)

theorem kRight_bilinear (F : Filter X) (R : Type) [CommRing R] :
    (kRight F R).Bilinear R :=
  kRightWith_smul_bilinear _ R R

theorem kLeftWith_bilinear (F : Filter X) (p : M →+ N →+ L)
    (R : Type) [CommRing R] [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (kLeftWith F p).Bilinear R :=
  ((cupWith_bilinear _ _ _ hl hr).comp (DG.id_linear _ _) (kι_linear _ _ _)).codRestrict _ _

theorem kLeftWith_smul_bilinear (F : Filter X) (R M : Type) [CommRing R]
    [AddCommGroup M] [Module R M] :
    (kLeftWith F (.smul : R →+ M →+ M)).Bilinear R :=
  kLeftWith_bilinear _ _ _ smul_assoc (fun r a b => smul_comm a r b)

theorem kLeft_bilinear (F : Filter X) (R : Type) [CommRing R] :
    (kLeft F R).Bilinear R :=
  kLeftWith_smul_bilinear _ R R

/-! ## Operations in cohomology -/

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem kι_kCupWith_H (h : H ≤ F ⊔ G) (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : (KCo G N).H) :
    (kι H L).H ((kCupWith h p).H a b) =
      bCupWith X p ((kι F M).H a) ((kι G N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp

theorem kCoeff_kCupWith_H (h : H ≤ F ⊔ G) (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L') (he : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : (KCo F M).H) (b : (KCo G N).H) :
    (kCoeff H w).H ((kCupWith h p).H a b) =
      (kCupWith h p').H ((kCoeff F u).H a) ((kCoeff G v).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; apply DG.cl_congr; ext; exact coeff_cupWith p p' u v w he ..

theorem kι_kRightWith_H (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : Betti X N) :
    (kι F L).H ((kRightWith F p).H a b) =
      bCupWith X p ((kι F M).H a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp

theorem kCoeff_kRightWith_H (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L') (he : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : (KCo F M).H) (b : Betti X N) :
    (kCoeff F w).H ((kRightWith F p).H a b) =
      (kRightWith F p').H ((kCoeff F u).H a) (bCoeff X v b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; apply DG.cl_congr; ext; exact coeff_cupWith p p' u v w he ..

theorem kι_kLeftWith_H (p : M →+ N →+ L)
    (a : Betti X M) (b : (KCo F N).H) :
    (kι F L).H ((kLeftWith F p).H a b) =
      bCupWith X p a ((kι F N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp

theorem kCoeff_kLeftWith_H (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L') (he : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : Betti X M) (b : (KCo F N).H) :
    (kCoeff F w).H ((kLeftWith F p).H a b) =
      (kLeftWith F p').H (bCoeff X u a) ((kCoeff F v).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; apply DG.cl_congr; ext; exact coeff_cupWith p p' u v w he ..

section
variable {F' G' H' : Filter Y}

theorem kPull_kCupWith_H (hf : Continuous f)
    (h : H ≤ F ⊔ G) (h' : H' ≤ F' ⊔ G')
    (tF : Tendsto f F F') (tG : Tendsto f G G') (tH : Tendsto f H H')
    (p : M →+ N →+ L) (a : (KCo F' M).H) (b : (KCo G' N).H) :
    (kPull hf tH L).H ((kCupWith h' p).H a b) =
      (kCupWith h p).H ((kPull hf tF M).H a) ((kPull hf tG N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; apply DG.cl_congr; ext; exact pull_cupWith hf p ..

theorem kPull_kRightWith_H (hf : Continuous f) (tF : Tendsto f F F')
    (p : M →+ N →+ L) (a : (KCo F' M).H) (b : Betti Y N) :
    (kPull hf tF L).H ((kRightWith F' p).H a b) =
      (kRightWith F p).H ((kPull hf tF M).H a) (bPull hf N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; apply DG.cl_congr; ext; exact pull_cupWith hf p ..

theorem kPull_kLeftWith_H (hf : Continuous f) (tF : Tendsto f F F')
    (p : M →+ N →+ L) (a : Betti Y M) (b : (KCo F' N).H) :
    (kPull hf tF L).H ((kLeftWith F' p).H a b) =
      (kLeftWith F p).H (bPull hf M a) ((kPull hf tF N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; apply DG.cl_congr; ext; exact pull_cupWith hf p ..

end

section
variable {F' G' H' : Filter X}

theorem kIncl_kCupWith_H (h : H ≤ F ⊔ G) (h' : H' ≤ F' ⊔ G')
    (hF : F' ≤ F) (hG : G' ≤ G) (hH : H' ≤ H) (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : (KCo G N).H) :
    (kIncl hH L).H ((kCupWith h p).H a b) =
      (kCupWith h' p).H ((kIncl hF M).H a) ((kIncl hG N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; rfl

theorem kIncl_kRightWith_H (hF : F' ≤ F) (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : Betti X N) :
    (kIncl hF L).H ((kRightWith F p).H a b) =
      (kRightWith F' p).H ((kIncl hF M).H a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; rfl

theorem kIncl_kLeftWith_H (hF : F' ≤ F) (p : M →+ N →+ L)
    (a : Betti X M) (b : (KCo F N).H) :
    (kIncl hF L).H ((kLeftWith F p).H a b) =
      (kLeftWith F' p).H a ((kIncl hF N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; rfl

theorem kRightWith_kι_H (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : (KCo G N).H) :
    (kRightWith F p).H a ((kι G N).H b) =
      (kCupWith (le_sup_left (a := F) (b := G)) p).H a b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; rfl

theorem kLeftWith_kι_H (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : (KCo G N).H) :
    (kLeftWith G p).H ((kι F M).H a) b =
      (kCupWith (le_sup_right (a := F) (b := G)) p).H a b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; rfl

end

theorem kRightWith_bCnst (p : M →+ N →+ L) (a : (KCo F M).H) (b : N) :
    (kRightWith F p).H a (bCnst X N b) = (kCoeff F (p.flip b)).H a := by
  induction a using DG.H_induction
  simp [← cl_cnst]
  apply DG.cl_congr; ext; exact cupWith_cnst_right ..

theorem kLeftWith_bCnst (p : M →+ N →+ L) (a : M) (b : (KCo F N).H) :
    (kLeftWith F p).H (bCnst X M a) b = (kCoeff F (p a)).H b := by
  induction b using DG.H_induction
  simp [← cl_cnst]
  apply DG.cl_congr; ext; exact cupWith_cnst_left ..

@[simp] theorem kRight_bCnst (a : (KCo F R).H) (b : R) :
    (kRight F R).H a (bCnst X R b) = b • a := by
  have e : AddMonoidHom.mul.flip b = AddMonoidHom.mul b :=
    DFunLike.ext _ _ fun _ => mul_comm ..
  rw [kRight, kRightWith_bCnst, e]
  exact kCoeff_scale_H ..

@[simp] theorem kLeft_bCnst (a : R) (b : (KCo F R).H) :
    (kLeft F R).H (bCnst X R a) b = a • b := by
  rw [kLeft, kLeftWith_bCnst]; exact kCoeff_scale_H ..

@[simp] theorem kRight_bOne (a : (KCo F R).H) :
    (kRight F R).H a (bOne X R) = a := by simp [bOne]

@[simp] theorem kLeft_bOne (b : (KCo F R).H) :
    (kLeft F R).H (bOne X R) b = b := by simp [bOne]

section assoc
variable (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c))
include h

theorem kRightWith_assoc (a : (KCo F M).H) (b : Betti X N) (c : Betti X L) :
    (kRightWith F r).H ((kRightWith F p).H a b) c =
      (kRightWith F t).H a (bCupWith X s b c) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  induction c using DG.H_induction
  simp; apply DG.cl_congr; ext; exact cupWith_assoc p r s t h ..

theorem kLeftWith_assoc (a : Betti X M) (b : Betti X N) (c : (KCo F L).H) :
    (kLeftWith F r).H (bCupWith X p a b) c =
      (kLeftWith F t).H a ((kLeftWith F s).H b c) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  induction c using DG.H_induction
  simp; apply DG.cl_congr; ext; exact cupWith_assoc p r s t h ..

theorem kMiddleWith_assoc (a : Betti X M) (b : (KCo F N).H) (c : Betti X L) :
    (kRightWith F r).H ((kLeftWith F p).H a b) c =
      (kLeftWith F t).H a ((kRightWith F s).H b c) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  induction c using DG.H_induction
  simp; apply DG.cl_congr; ext; exact cupWith_assoc p r s t h ..

end assoc

theorem kRight_assoc (a : (KCo F R).H) (b c : Betti X R) :
    (kRight F R).H ((kRight F R).H a b) c =
      (kRight F R).H a (bCup X R b c) :=
  kRightWith_assoc _ _ _ _ mul_assoc a b c

theorem kLeft_assoc (a b : Betti X R) (c : (KCo F R).H) :
    (kLeft F R).H (bCup X R a b) c =
      (kLeft F R).H a ((kLeft F R).H b c) :=
  kLeftWith_assoc _ _ _ _ mul_assoc a b c

theorem kMiddle_assoc (a : Betti X R) (b : (KCo F R).H) (c : Betti X R) :
    (kRight F R).H ((kLeft F R).H a b) c =
      (kLeft F R).H a ((kRight F R).H b c) :=
  kMiddleWith_assoc _ _ _ _ mul_assoc a b c

/-! ## External product -/

variable {T : Filter Y} {U : Filter (X × Y)}

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem comap_outside (f : X → Y) (s : Set Y) :
    comap f (outside s) = outside (f ⁻¹' s) := comap_principal

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem outside_prod (s : Set X) (t : Set Y) :
    outside (s ×ˢ t) = (outside s).coprod (outside t) := by
  rw [Filter.coprod, comap_outside, comap_outside, ← outside_inter]
  rfl

/-- External cup product with both support conditions. -/
def kOuterWith (h : U ≤ F.coprod T) (p : M →+ N →+ L) :
    DG.Pair (KCo F M) (KCo T N) (KCo U L) :=
  (kCupWith (F := comap Prod.fst F) (G := comap Prod.snd T) h p).comp
    (kPull continuous_fst tendsto_comap M) (kPull continuous_snd tendsto_comap N)

@[simp] theorem coe_kOuterWith (h : U ≤ F.coprod T) (p : M →+ N →+ L)
    (a : KCo F M) (b : KCo T N) :
    (kOuterWith h p a b : Co (X × Y) L) = outerWith X Y p a b := rfl

theorem kOuterWith_bilinear (h : U ≤ F.coprod T) (p : M →+ N →+ L)
    (R : Type) [CommRing R] [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (kOuterWith h p).Bilinear R :=
  (kCupWith_bilinear _ p R hl hr).comp (kPull_linear _ _ _ _) (kPull_linear _ _ _ _)

theorem kOuterWith_eq_H (h : U ≤ F.coprod T) (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : (KCo T N).H) :
    (kOuterWith h p).H a b =
      (kCupWith (F := comap Prod.fst F) (G := comap Prod.snd T) h p).H
        ((kPull continuous_fst tendsto_comap M).H a)
        ((kPull continuous_snd tendsto_comap N).H b) := by simp [kOuterWith]

theorem kι_kOuterWith_H (h : U ≤ F.coprod T) (p : M →+ N →+ L)
    (a : (KCo F M).H) (b : (KCo T N).H) :
    (kι U L).H ((kOuterWith h p).H a b) =
      bOuterWith X Y p ((kι F M).H a) ((kι T N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp

theorem kCoeff_kOuterWith_H (h : U ≤ F.coprod T) (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L') (he : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : (KCo F M).H) (b : (KCo T N).H) :
    (kCoeff U w).H ((kOuterWith h p).H a b) =
      (kOuterWith h p').H ((kCoeff F u).H a) ((kCoeff T v).H b) := by
  rw [kOuterWith_eq_H, kOuterWith_eq_H, kCoeff_kCupWith_H _ p p' u v w he,
    kPull_kCoeff_H, kPull_kCoeff_H]

theorem kPull_kOuterWith_H {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    {f : X' → X} {g : Y' → Y} (hf : Continuous f) (hg : Continuous g)
    {F' : Filter X'} {T' : Filter Y'} {U' : Filter (X' × Y')}
    (h : U ≤ F.coprod T) (h' : U' ≤ F'.coprod T')
    (tF : Tendsto f F' F) (tT : Tendsto g T' T) (tU : Tendsto (Prod.map f g) U' U)
    (p : M →+ N →+ L) (a : (KCo F M).H) (b : (KCo T N).H) :
    (kPull (hf.prodMap hg) tU L).H ((kOuterWith h p).H a b) =
      (kOuterWith h' p).H ((kPull hf tF M).H a) ((kPull hg tT N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; apply DG.cl_congr; ext; exact pull_prod_outerWith hf hg ..

theorem kIncl_kOuterWith_H {F' : Filter X} {T' : Filter Y} {U' : Filter (X × Y)}
    (h : U ≤ F.coprod T) (h' : U' ≤ F'.coprod T')
    (hF : F' ≤ F) (hT : T' ≤ T) (hU : U' ≤ U)
    (p : M →+ N →+ L) (a : (KCo F M).H) (b : (KCo T N).H) :
    (kIncl hU L).H ((kOuterWith h p).H a b) =
      (kOuterWith h' p).H ((kIncl hF M).H a) ((kIncl hT N).H b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp; rfl

abbrev kOuter (h : U ≤ F.coprod T) (R : Type) [CommRing R] :=
  kOuterWith h (.mul : R →+ R →+ R)

theorem coe_kOuter (h : U ≤ F.coprod T) (a : KCo F R) (b : KCo T R) :
    (kOuter h R a b : Co (X × Y) R) = outer X Y R a b := rfl

theorem kOuter_bilinear (h : U ≤ F.coprod T) (R : Type) [CommRing R] :
    (kOuter h R).Bilinear R :=
  kOuterWith_bilinear _ _ _ smul_assoc (fun r a b => smul_comm a r b)

variable (X Y)

abbrev compactOuterWith (p : M →+ N →+ L) :
    DG.Pair (CoCompact X M) (CoCompact Y N) (CoCompact (X × Y) L) :=
  kOuterWith coprod_cocompact.ge p

abbrev compactOuter (R : Type) [CommRing R] :=
  compactOuterWith X Y (.mul : R →+ R →+ R)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
