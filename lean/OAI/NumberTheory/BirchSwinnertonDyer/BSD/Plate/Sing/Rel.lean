module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.RelCo

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-! Relative cohomology. -/

variable {A B C X Y Z : Type}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : A → X} {g : B → Y} {h : C → Z}
variable {i : A → B} {x : X → Y} {j : B → C} {y : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

/-- Cohomology of X relative to A. -/
abbrev RelBetti (hf : Continuous f) (M : Type) [AddCommGroup M] :=
  (Rel hf M).H

theorem RelBetti_GE (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (RelBetti hf M).GE 0 :=
  (Rel_GE hf M).H

abbrev bRelIn (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (Betti A M).Hom (RelBetti hf M) 1 :=
  (relIn hf M).H

abbrev bRelOut (hf : Continuous f) (M : Type) [AddCommGroup M] :
    (RelBetti hf M).Hom (Betti X M) :=
  (relOut hf M).H

theorem bRelIn_linear (hf : Continuous f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (bRelIn hf M).Linear R :=
  (relIn_linear hf M R).H

theorem bRelOut_linear (hf : Continuous f) (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (bRelOut hf M).Linear R :=
  (relOut_linear hf M R).H

section
variable (hf : Continuous f) (hg : Continuous g)
variable (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))

include sq in
theorem bPull_square (M : Type) [AddCommGroup M] (a : Betti Y M) :
    bPull hf M (bPull hx M a) = bPull hi M (bPull hg M a) := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (pull_square hf hg hi hx sq M ..)

/-- Pullback on relative cohomology for a commuting square. -/
abbrev bRelPull (M : Type) [AddCommGroup M] :
    (RelBetti hg M).Hom (RelBetti hf M) :=
  (relPull hf hg hi hx sq M).H

@[simp] theorem bRelPull_id (M : Type) [AddCommGroup M] :
    bRelPull hf hf continuous_id continuous_id (fun _ => rfl) M = (RelBetti hf M).id := by
  simp [bRelPull,relPull_id]

theorem bRelPull_bRelPull (hh : Continuous h)
    (hj : Continuous j) (hy : Continuous y) (sq' : ∀ t, y (g t) = h (j t))
    (a : RelBetti hh M) :
    bRelPull hf hg hi hx sq M (bRelPull hg hh hj hy sq' M a) =
      bRelPull hf hh (hj.comp hi) (hy.comp hx) (by intro; simp [sq,sq']) M a := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (relPull_relPull ..)

theorem bRelPull_bRelIn (a : Betti B M) :
    bRelPull hf hg hi hx sq M (bRelIn hg M a) = bRelIn hf M (bPull hi M a) := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (relPull_relIn ..)

theorem bRelOut_bRelPull (a : RelBetti hg M) :
    bRelOut hf M (bRelPull hf hg hi hx sq M a) = bPull hx M (bRelOut hg M a) := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (relOut_relPull ..)

theorem bRelPull_congr {i' : A → B} {x' : X → Y}
    (hi' : Continuous i') (hx' : Continuous x') (sq' : ∀ t, x' (f t) = g (i' t))
    (M : Type) [AddCommGroup M] (e : ∀ t, i t = i' t) (e' : ∀ z, x z = x' z) :
    bRelPull hf hg hi hx sq M = bRelPull hf hg hi' hx' sq' M := by
  cases funext e; cases funext e'; rfl

theorem bRelPull_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (bRelPull hf hg hi hx sq M).Linear R :=
  (relPull_linear hf hg hi hx sq M R).H

end

variable (hf : Continuous f)

abbrev bRelCoeff (u : M →+ N) : (RelBetti hf M).Hom (RelBetti hf N) :=
  (relCoeff hf u).H

@[simp] theorem bRelCoeff_id (M : Type) [AddCommGroup M] :
    bRelCoeff hf (.id M) = (RelBetti hf M).id := by simp [bRelCoeff,relCoeff_id]

theorem bRelCoeff_bRelCoeff (u : N →+ L) (v : M →+ N) (a : RelBetti hf M) :
    bRelCoeff hf u (bRelCoeff hf v a) = bRelCoeff hf (u.comp v) a := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (relCoeff_relCoeff ..)

@[simp] theorem bRelCoeff_zero :
    bRelCoeff hf (0 : M →+ N) = 0 := by simp [bRelCoeff,relCoeff_zero]

theorem bRelCoeff_add (u v : M →+ N) :
    bRelCoeff hf (u+v) = bRelCoeff hf u + bRelCoeff hf v := by simp [bRelCoeff,relCoeff_add]

theorem bRelCoeff_scale [Module R M] (r : R) (a : RelBetti hf M) :
    bRelCoeff hf (AddMonoidHom.smul r) a = r • a := by
  induction a using DG.H_induction
  simp only [← DG.cl_smul, DG.Hom.H_cl]
  exact DG.cl_congr (relCoeff_scale ..)

theorem bRelCoeff_semilinear [Module R M] [Module R' N] (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) a, u (r • a) = σ r • u a) :
    (bRelCoeff hf u).Semilinear σ :=
  (relCoeff_semilinear hf u σ h).H

theorem bRelCoeff_linear (u : M →+ N) (R : Type) [CommRing R] [Module R M] [Module R N]
    (h : ∀ (r : R) a, u (r • a) = r • u a) :
    (bRelCoeff hf u).Linear R :=
  (relCoeff_linear hf u R h).H

theorem bRelPull_bRelCoeff (hg : Continuous g)
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))
    (u : M →+ N) (a : RelBetti hg M) :
    bRelPull hf hg hi hx sq N (bRelCoeff hg u a) =
      bRelCoeff hf u (bRelPull hf hg hi hx sq M a) := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (relPull_relCoeff ..)

theorem bRelCoeff_bRelIn (u : M →+ N) (a : Betti A M) :
    bRelCoeff hf u (bRelIn hf M a) = bRelIn hf N (bCoeff A u a) := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (relCoeff_relIn ..)

theorem bRelOut_bRelCoeff (u : M →+ N) (a : RelBetti hf M) :
    bRelOut hf N (bRelCoeff hf u a) = bCoeff X u (bRelOut hf M a) := by
  induction a using DG.H_induction
  simp only [DG.Hom.H_cl]
  exact DG.cl_congr (relOut_relCoeff ..)

/-- Cup relative × absolute → relative. -/
abbrev bRelCupWith (p : M →+ N →+ L) :
    DG.Pair (RelBetti hf M) (Betti X N) (RelBetti hf L) :=
  (relCupWith hf p).H

theorem bRelPull_bRelCupWith (hg : Continuous g)
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))
    (p : M →+ N →+ L) (a : RelBetti hg M) (b : Betti Y N) :
    bRelPull hf hg hi hx sq L (bRelCupWith hg p a b) =
      bRelCupWith hf p (bRelPull hf hg hi hx sq M a) (bPull hx N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relPull_relCupWith ..)

theorem bRelCupWith_bRelIn (p : M →+ N →+ L) (a : Betti A M) (b : Betti X N) :
    bRelCupWith hf p (bRelIn hf M a) b = bRelIn hf L (bCupWith A p a (bPull hf N b)) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relCupWith_relIn ..)

theorem bRelOut_bRelCupWith (p : M →+ N →+ L) (a : RelBetti hf M) (b : Betti X N) :
    bRelOut hf L (bRelCupWith hf p a b) = bCupWith X p (bRelOut hf M a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOut_relCupWith ..)

theorem bRelCupWith_bCnst (p : M →+ N →+ L) (a : RelBetti hf M) (t : N) :
    bRelCupWith hf p a (bCnst X N t) = bRelCoeff hf (p.flip t) a := by
  induction a using DG.H_induction
  simp only [← cl_cnst, DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relCupWith_cnst ..)

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem bRelCoeff_bRelCupWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b))
    (a : RelBetti hf M) (b : Betti X N) :
    bRelCoeff hf w (bRelCupWith hf p a b) =
      bRelCupWith hf p' (bRelCoeff hf u a) (bCoeff X v b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relCoeff_relCupWith hf p p' u v w h ..)

theorem bRelCupWith_assoc (p : M →+ N →+ M') (r : M' →+ L →+ L')
    (s : N →+ L →+ N') (t : M →+ N' →+ L')
    (h : ∀ a b c, r (p a b) c = t a (s b c))
    (a : RelBetti hf M) (b : Betti X N) (c : Betti X L) :
    bRelCupWith hf r (bRelCupWith hf p a b) c =
      bRelCupWith hf t a (bCupWith X s b c) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  induction c using DG.H_induction
  simp only [DG.Pair.H_cl]
  exact DG.cl_congr (relCupWith_assoc hf p r s t h ..)

theorem bRelCupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (bRelCupWith hf p).Bilinear R :=
  (relCupWith_bilinear hf p R hl hr).H

/-- Cup relative × absolute → relative. -/
abbrev bRelCup (R : Type) [CommRing R] :
    DG.Pair (RelBetti hf R) (Betti X R) (RelBetti hf R) :=
  (relCup hf R).H

theorem bRelPull_bRelCup (hg : Continuous g)
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ t, x (f t) = g (i t))
    (a : RelBetti hg R) (b : Betti Y R) :
    bRelPull hf hg hi hx sq R (bRelCup hg R a b) =
      bRelCup hf R (bRelPull hf hg hi hx sq R a) (bPull hx R b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relPull_relCup ..)

theorem bRelCup_bRelIn (a : Betti A R) (b : Betti X R) :
    bRelCup hf R (bRelIn hf R a) b = bRelIn hf R (bCup A R a (bPull hf R b)) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relCup_relIn ..)

theorem bRelOut_bRelCup (a : RelBetti hf R) (b : Betti X R) :
    bRelOut hf R (bRelCup hf R a b) = bCup X R (bRelOut hf R a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOut_relCup ..)

theorem bRelCoeff_bRelCup (u : R →+* R') (a : RelBetti hf R) (b : Betti X R) :
    bRelCoeff hf u.toAddMonoidHom (bRelCup hf R a b) =
      bRelCup hf R' (bRelCoeff hf u.toAddMonoidHom a) (bCoeff X u.toAddMonoidHom b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relCoeff_relCup ..)

theorem bRelCup_assoc (a : RelBetti hf R) (b c : Betti X R) :
    bRelCup hf R (bRelCup hf R a b) c = bRelCup hf R a (bCup X R b c) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  induction c using DG.H_induction
  simp only [DG.Pair.H_cl]
  exact DG.cl_congr (relCup_assoc ..)

theorem bRelCup_bilinear (R : Type) [CommRing R] :
    (bRelCup hf R).Bilinear R :=
  (relCup_bilinear hf R).H

@[simp] theorem bRelCup_bCnst (a : RelBetti hf R) (r : R) :
    bRelCup hf R a (bCnst X R r) = r • a := by
  induction a using DG.H_induction
  simp only [← cl_cnst, ← DG.cl_smul, DG.Pair.H_cl]
  exact DG.cl_congr (relCup_cnst ..)

@[simp] theorem bRelCup_bOne (a : RelBetti hf R) :
    bRelCup hf R a (bOne X R) = a := by simp [bOne]

/-! External cup. -/

section
variable (Y' : Type) [TopologicalSpace Y']

/-- External bCup: (X,A) × Y. -/
abbrev bRelOuterWith (p : M →+ N →+ L) :
    DG.Pair (RelBetti hf M) (Betti Y' N) (RelBetti (hf.prodMap (continuous_id (X := Y'))) L) :=
  (relOuterWith hf Y' p).H

abbrev bRelOuter (R : Type) [CommRing R] :
    DG.Pair (RelBetti hf R) (Betti Y' R) (RelBetti (hf.prodMap (continuous_id (X := Y'))) R) :=
  (relOuter hf Y' R).H

theorem bRelOuterWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (bRelOuterWith hf Y' p).Bilinear R :=
  (relOuterWith_bilinear hf Y' p R hl hr).H

theorem bRelOuter_bilinear (R : Type) [CommRing R] :
    (bRelOuter hf Y' R).Bilinear R :=
  (relOuter_bilinear hf Y' R).H

end

theorem bRelOuterWith_eq (p : M →+ N →+ L) (a : RelBetti hf M) (b : Betti Y N) :
    bRelOuterWith hf Y p a b =
      bRelCupWith _ p (bRelPull _ hf continuous_fst continuous_fst (fun _ => rfl) M a)
        (bPull continuous_snd N b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOuterWith_eq ..)

theorem bRelOuter_eq (a : RelBetti hf R) (b : Betti Y R) :
    bRelOuter hf Y R a b =
      bRelCup _ R (bRelPull _ hf continuous_fst continuous_fst (fun _ => rfl) R a)
        (bPull continuous_snd R b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOuter_eq ..)

theorem bRelOuterWith_bRelIn (p : M →+ N →+ L) (a : Betti A M) (b : Betti Y N) :
    bRelOuterWith hf Y p (bRelIn hf M a) b =
      bRelIn (hf.prodMap continuous_id) L (bOuterWith A Y p a b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOuterWith_relIn ..)

theorem bRelOuter_bRelIn (a : Betti A R) (b : Betti Y R) :
    bRelOuter hf Y R (bRelIn hf R a) b =
      bRelIn (hf.prodMap continuous_id) R (bOuter A Y R a b) := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOuter_relIn ..)

theorem bRelOut_bRelOuterWith (p : M →+ N →+ L) (a : RelBetti hf M) (b : Betti Y N) :
    bRelOut (hf.prodMap continuous_id) L (bRelOuterWith hf Y p a b) =
      bOuterWith X Y p (bRelOut hf M a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOut_relOuterWith ..)

theorem bRelOut_bRelOuter (a : RelBetti hf R) (b : Betti Y R) :
    bRelOut (hf.prodMap continuous_id) R (bRelOuter hf Y R a b) =
      bOuter X Y R (bRelOut hf R a) b := by
  induction a using DG.H_induction
  induction b using DG.H_induction
  simp only [DG.Hom.H_cl, DG.Pair.H_cl]
  exact DG.cl_congr (relOut_relOuter ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
