module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.EZ.EZ

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
## Graded commutativity

A natural bilinear homotopy commuting cup factors.
-/

namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

-- Evaluate EZ homotopy against reversed external product.
private def rev (p : M →+ N →+ L) :
    (S.raw M).Pair (S.raw N) ((S.prod S).raw L) :=
  (rCupWith _ p).comp (rPull .snd _) (rPull .fst _)

private theorem rev_diag (p : M →+ N →+ L) (a : S.raw M) (b x) :
    rev p a b (mapCh .diag x) = rCupWith S p a b x := by
  rw [← rPull_apply, rev, DG.Pair.comp_apply, rPull_rCupWith,rPull_rPull,rPull_rPull]
  change rCupWith _ _ (rPull .id _ _) (rPull .id _ _) _ = _
  simp

private theorem rev_cross (p : M →+ N →+ L) {a : S.raw M} {i}
    (ha : (S.raw M).Deg i a) (b x y) :
    rev p a b (crossCh x y) = p (a y) (b (S.ch.par i x)) := by
  induction y using DG.induction with
  | add _ _ h k => simp [h,k]
  | deg j y hy =>
    have e : rev p a b (crossCh x y) = p (a y) (b (S.ch.par j x)) :=
      EZ.rev_cross (Cup.pair p a b) x hy
    rw [e]
    by_cases h : j = -i
    · rw [h,DG.par_neg]
    · simp [ha.dual_zero hy h]

private theorem rev_diagLift (p : M →+ N →+ L) (a : S.raw M) (b x) :
    rev p a b (diagLift crossCh x) = (rCupWith S p.flip).flip a b x := by
  induction a using DG.induction with
  | add _ _ h k => simp [h,k]
  | deg i a ha =>
    rw [diagLift_apply, DG.Pair.flip_left _ ha, rCupWith_apply]
    refine map_Δ (rev p a b).val.toAddMonoidHom _ _ (fun x y => ?_) _
    change rev p a b (crossCh x y) = p (a y) (((S.raw N).par i b) x)
    rw [rev_cross p ha,DG.dualOver.par_apply]

/-- Commutation homotopy on ordinary cochains. -/
@[no_expose]
def rCommK (S : Shape X) (p : M →+ N →+ L) : S.raw M →+ S.raw N →+ S.raw L :=
  biHom (fun a b => DG.dualOver.pre L EZ.K.toIntLinearMap EZ.deg_K (rev p a b))
    (by simp) (by simp)

private theorem rCommK_apply (p : M →+ N →+ L) (a : S.raw M) (b x) :
    rCommK S p a b x = rev p a b (EZ.K x) := rfl

theorem deg_rCommK (p : M →+ N →+ L) {a : S.raw M} {b} {i j}
    (ha : (S.raw M).Deg i a) (hb : (S.raw N).Deg j b) :
    (S.raw L).Deg (i+j-1) (rCommK S p a b) :=
  DG.dualOver.pre_ofDeg EZ.K.toIntLinearMap EZ.deg_K ((rev p).deg ha hb)

theorem rCommK_homotopy (p : M →+ N →+ L) (a : S.raw M) (b) :
    rCupWith S p a b - (rCupWith S p.flip).flip a b =
      (S.raw L).d (rCommK S p a b) +
        (rCommK S p ((S.raw M).d a) b +
          rCommK S p ((S.raw M).odd a) ((S.raw N).d b)) := by
  ext x
  simp only [DG.dualOver.sub_apply,DG.dualOver.add_apply,DG.dualOver.d_apply,rCommK_apply]
  rw [← DG.dualOver.add_apply _ _ (EZ.K x), ← DG.Pair.d_apply,
    DG.dualOver.d_apply, EZ.d_K,map_sub,map_sub,rev_diag,rev_diagLift]
  abel

theorem rPull_rCommK (hf : S.Map T f) (p : M →+ N →+ L) (a : T.raw M) (b) :
    rPull hf L (rCommK T p a b) = rCommK S p (rPull hf M a) (rPull hf N b) := by
  ext x
  rw [rPull_apply,rCommK_apply,rCommK_apply,EZ.K_natural,← rPull_apply]
  simp only [rev,DG.Pair.comp_apply,rPull_rCupWith,rPull_rPull]

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem rCoeff_rCommK (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (a : S.raw M) (b) :
    rCoeff S w (rCommK S p a b) = rCommK S p' (rCoeff S u a) (rCoeff S v b) := by
  ext x
  rw [rCoeff_apply,rCommK_apply,rCommK_apply,← rCoeff_apply]
  simp only [rev,DG.Pair.comp_apply,rCoeff_rCupWith p p' u v w h,rPull_rCoeff]

private theorem biDesc (p : M →+ N →+ L) (u : M →+ M') (v : N →+ N')
    (su : Function.Surjective u) (sv : Function.Surjective v)
    (h : ∀ a, u a = 0 → ∀ b, p a b = 0)
    (k : ∀ b, v b = 0 → ∀ a, p a b = 0) :
    ∃ r : M' →+ N' →+ L, ∀ a b, r (u a) (v b) = p a b := by
  obtain ⟨i,hi⟩ := su.hasRightInverse
  obtain ⟨j,hj⟩ := sv.hasRightInverse
  let f a b := p (i a) (j b)
  have e a b : f (u a) (v b) = p a b := by
    have h := h (i (u a) - a) (by rw [map_sub,hi,sub_self]) (j (v b))
    have k := k (j (v b) - b) (by rw [map_sub,hj,sub_self]) a
    simp only [map_sub,AddMonoidHom.sub_apply,sub_eq_zero] at h k
    exact h.trans k
  refine ⟨biHom f ?_ ?_, e⟩
  · refine su.forall.mpr fun _ => su.forall.mpr fun _ => sv.forall.mpr fun _ => ?_
    simp only [← map_add, e]
    simp
  · refine su.forall.mpr fun _ => sv.forall.mpr fun _ => sv.forall.mpr fun _ => ?_
    simp only [← map_add, e]

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem rZeroNear.rCommK_left (p : M →+ N →+ L) {x} {a : S.raw M} (ha : rZeroNear x a) (b) :
    rZeroNear x (rCommK S p a b) :=
  ha.of_on fun _ h => by simp only [rPull_rCommK,h,map_zero,AddMonoidHom.zero_apply]

theorem rZeroNear.rCommK_right (p : M →+ N →+ L) {x} {b : S.raw N} (hb : rZeroNear x b) (a) :
    rZeroNear x (rCommK S p a b) :=
  hb.of_on fun _ h => by simp only [rPull_rCommK,h,map_zero]

theorem exists_cCommK (S : Shape X) (p : M →+ N →+ L) :
    ∃ k : S.co M →+ S.co N →+ S.co L,
      ∀ a b, k (S.cq M a) (S.cq N b) = S.cq L (rCommK S p a b) :=
  biDesc (biHom (fun a b => S.cq L (rCommK S p a b)) (by simp) (by simp))
    _ _ (cq_surjective _ _) (cq_surjective _ _)
    (fun _ h _ => cq_eq_zero.mpr fun x => (cq_eq_zero.mp h x).rCommK_left p _)
    (fun _ h _ => cq_eq_zero.mpr fun x => (cq_eq_zero.mp h x).rCommK_right p _)

def cCommK (S : Shape X) (p : M →+ N →+ L) : S.co M →+ S.co N →+ S.co L :=
  (exists_cCommK S p).choose

@[simp] theorem cCommK_cq (p : M →+ N →+ L) (a b) :
    cCommK S p (S.cq M a) (S.cq N b) = S.cq L (rCommK S p a b) :=
  (exists_cCommK S p).choose_spec ..

theorem cCupWith_flip_cq (p : M →+ N →+ L) (a b) :
    (cCupWith S p).flip (S.cq N b) (S.cq M a) = S.cq L ((rCupWith S p).flip b a) := by
  induction b using DG.induction with
  | add _ _ h k => simp [h,k]
  | deg i b hb => rw [DG.Pair.flip_left _ ((S.cq N).deg₀ hb), DG.Pair.flip_left _ hb]; simp

theorem deg_cCommK (p : M →+ N →+ L) {a : S.co M} {b} {i j}
    (ha : (S.co M).Deg i a) (hb : (S.co N).Deg j b) :
    (S.co L).Deg (i+j-1) (cCommK S p a b) := by
  obtain ⟨_,da,rfl⟩ := (S.cq M).lift_deg₀ ha (cq_surjective _ _ _)
  obtain ⟨_,db,rfl⟩ := (S.cq N).lift_deg₀ hb (cq_surjective _ _ _)
  rw [cCommK_cq]
  exact DG.Hom.deg₀ _ (deg_rCommK p da db)

theorem cCommK_homotopy (p : M →+ N →+ L) (a : S.co M) (b) :
    cCupWith S p a b - (cCupWith S p.flip).flip a b =
      (S.co L).d (cCommK S p a b) +
        (cCommK S p ((S.co M).d a) b +
          cCommK S p ((S.co M).odd a) ((S.co N).d b)) := by
  induction a using co_induction
  induction b using co_induction
  simp only [cCupWith_cq,cCupWith_flip_cq,DG.Hom.odd_apply₀,DG.Hom.d_apply₀,
    cCommK_cq,← map_sub,← map_add,rCommK_homotopy]

theorem cPull_cCommK (hf : S.CMap T f) (p : M →+ N →+ L) (a : T.co M) (b) :
    cPull hf L (cCommK T p a b) = cCommK S p (cPull hf M a) (cPull hf N b) := by
  induction a using co_induction
  induction b using co_induction
  simp [rPull_rCommK]

theorem cCoeff_cCommK (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (a : S.co M) (b) :
    cCoeff S w (cCommK S p a b) = cCommK S p' (cCoeff S u a) (cCoeff S v b) := by
  induction a using co_induction
  induction b using co_induction
  simp [rCoeff_rCommK p p' u v w h]

end Shape

variable {X Y Z : Type} {n : ℕ}
variable {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

/-- Homotopy commuting cup products. -/
def commKWith (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) :
    Co X M →+ Co X N →+ Co X L :=
  Shape.cCommK (space X) p

@[simp] theorem commKWith_q (p : M →+ N →+ L) (a : Raw X M) (b) :
    commKWith X p (q X M a) (q X N b) = q X L (Shape.rCommK _ p a b) :=
  Shape.cCommK_cq p a b

theorem deg_commKWith (p : M →+ N →+ L) {a : Co X M} {b} {i j}
    (ha : (Co X M).Deg i a) (hb : (Co X N).Deg j b) :
    (Co X L).Deg (i+j-1) (commKWith X p a b) :=
  Shape.deg_cCommK p ha hb

theorem commKWith_homotopy (p : M →+ N →+ L) (a : Co X M) (b) :
    cupWith X p a b - (cupWith X p.flip).flip a b =
      (Co X L).d (commKWith X p a b) +
        (commKWith X p ((Co X M).d a) b +
          commKWith X p ((Co X M).odd a) ((Co X N).d b)) :=
  Shape.cCommK_homotopy p a b

theorem pull_commKWith (hf : Continuous f) (p : M →+ N →+ L) (a : Co Y M) (b) :
    pull hf L (commKWith Y p a b) = commKWith X p (pull hf M a) (pull hf N b) :=
  Shape.cPull_cCommK (space_cMap hf) p a b

theorem coeff_commKWith (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (a : Co X M) (b) :
    coeff X w (commKWith X p a b) = commKWith X p' (coeff X u a) (coeff X v b) :=
  Shape.cCoeff_cCommK p p' u v w h a b

theorem zeroNear.commKWith_left (p : M →+ N →+ L) {x : X} {a}
    (ha : zeroNear x a) (b) :
    zeroNear x (commKWith X p a b) := by
  obtain ⟨v,h,k⟩ := zeroNear_iff.mp ha
  exact zeroNear_iff.mpr ⟨v,h,by rw [pull_commKWith,k,map_zero]; rfl⟩

theorem zeroNear.commKWith_right (p : M →+ N →+ L) {x : X} {b}
    (hb : zeroNear x b) (a) :
    zeroNear x (commKWith X p a b) := by
  obtain ⟨v,h,k⟩ := zeroNear_iff.mp hb
  exact zeroNear_iff.mpr ⟨v,h,by rw [pull_commKWith,k,map_zero]⟩

def commK (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    Co X R →+ Co X R →+ Co X R :=
  commKWith X .mul

theorem deg_commK {a b : Co X R} {i j}
    (ha : (Co X R).Deg i a) (hb : (Co X R).Deg j b) :
    (Co X R).Deg (i+j-1) (commK X R a b) :=
  deg_commKWith _ ha hb

private theorem flip_mul : (AddMonoidHom.mul (R := R)).flip = .mul := by
  ext a b
  exact mul_comm ..

theorem commK_homotopy (a b : Co X R) :
    cup X R a b - (cup X R).flip a b =
      (Co X R).d (commK X R a b) +
        (commK X R ((Co X R).d a) b +
          commK X R ((Co X R).odd a) ((Co X R).d b)) := by
  simpa only [cup,commK,flip_mul] using commKWith_homotopy .mul a b

theorem pull_commK (hf : Continuous f) (a b : Co Y R) :
    pull hf R (commK Y R a b) = commK X R (pull hf R a) (pull hf R b) :=
  pull_commKWith hf _ a b

theorem coeff_commK (u : R →+* R') (a b : Co X R) :
    coeff X u.toAddMonoidHom (commK X R a b) =
      commK X R' (coeff X u.toAddMonoidHom a) (coeff X u.toAddMonoidHom b) := by
  unfold commK
  have e := coeff_commKWith .mul .mul u.toAddMonoidHom u.toAddMonoidHom u.toAddMonoidHom (map_mul u) a b
  exact e

@[simp] theorem commK_smul_left (r : R) (a b : Co X R) :
    commK X R (r • a) b = r • commK X R a b := by
  simpa only [commK,coeff_scale,coeff_id,DG.id_apply] using
    (coeff_commKWith .mul .mul (.smul r) (.id _) (.smul r) (fun _ _ => (mul_assoc ..).symm) a b).symm

@[simp] theorem commK_smul_right (r : R) (a b : Co X R) :
    commK X R a (r • b) = r • commK X R a b := by
  simpa only [commK,coeff_scale,coeff_id,DG.id_apply] using
    (coeff_commKWith .mul .mul (.id _) (.smul r) (.smul r) (fun _ _ => mul_left_comm ..) a b).symm

theorem zeroNear.commK_left {x : X} {a : Co X R} (ha : zeroNear x a) (b) :
    zeroNear x (commK X R a b) := ha.commKWith_left _ b

theorem zeroNear.commK_right {x : X} {b : Co X R} (hb : zeroNear x b) (a) :
    zeroNear x (commK X R a b) := hb.commKWith_right _ a

theorem bCupWith_flip (X : Type) [TopologicalSpace X] (p : M →+ N →+ L) :
    (bCupWith X p.flip).flip = bCupWith X p := by
  unfold bCupWith
  symm
  rw [← DG.Pair.H_flip]
  ext a b
  obtain ⟨a,ha,rfl⟩ := (Co X M).exists_cl a
  obtain ⟨b,hb,rfl⟩ := (Co X N).exists_cl b
  rw [DG.Pair.H_cl,DG.Pair.H_cl,DG.cl_eq,commKWith_homotopy]
  simp [ha.eq,hb.eq]

@[simp] theorem bCup_flip (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] :
    (bCup X R).flip = bCup X R := by
  have h := bCupWith_flip X (AddMonoidHom.mul (R := R))
  rw [flip_mul] at h
  exact h

theorem bCupWith_comm_left (p : M →+ N →+ L) {a : Betti X M} {i}
    (ha : (Betti X M).Deg i a) (b) :
    bCupWith X p a b = bCupWith X p.flip ((Betti X N).par i b) a := by
  rw [← DG.Pair.flip_left _ ha, bCupWith_flip]

theorem bCupWith_comm_right (p : M →+ N →+ L) {b : Betti X N} {j} (a)
    (hb : (Betti X N).Deg j b) :
    bCupWith X p a b = bCupWith X p.flip b ((Betti X M).par j a) := by
  rw [← DG.Pair.flip_right _ hb, bCupWith_flip]

theorem bCupWith_comm (p : M →+ N →+ L) {a : Betti X M} {b} {i j}
    (ha : (Betti X M).Deg i a) (hb : (Betti X N).Deg j b) :
    bCupWith X p a b = tw (i*j) (bCupWith X p.flip b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, bCupWith_flip]

theorem bCup_comm_left {a : Betti X R} {i} (ha : (Betti X R).Deg i a) (b) :
    bCup X R a b = bCup X R ((Betti X R).par i b) a := by
  rw [← DG.Pair.flip_left _ ha, bCup_flip]

theorem bCup_comm_right {b : Betti X R} {j} (a) (hb : (Betti X R).Deg j b) :
    bCup X R a b = bCup X R b ((Betti X R).par j a) := by
  rw [← DG.Pair.flip_right _ hb, bCup_flip]

theorem bCup_comm {a b : Betti X R} {i j}
    (ha : (Betti X R).Deg i a) (hb : (Betti X R).Deg j b) :
    bCup X R a b = tw (i*j) (bCup X R b a) := by
  rw [← DG.Pair.flip_deg _ ha hb, bCup_flip]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
