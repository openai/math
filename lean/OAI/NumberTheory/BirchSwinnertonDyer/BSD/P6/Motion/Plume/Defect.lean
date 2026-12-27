module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Plume.Divided
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Molt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Plume

open CategoryTheory

section Identity
variable {C : Type*} [Category C] [Preadditive C]
variable (B : Bimod C) {J N : C} {a : B.Hom J J} {b : B.Hom N N}

private def defect (x : B.Hom J J) (f : J ⟶ J) :=
  B.post x f - B.pre f x

/-- The divided difference identity in a bimodule; composition in
diagrammatic order. J,N are repetitions by jet and (jet,node)
respectively; e is the idempotent, F is the polynomial matrix applied
to the operator, U is the operator repeated; L,R are row and column
of basis polynomials applied to the operator. The other maps are
scalar gates. -/
private theorem identity
    {e F : J ⟶ J} {L : N ⟶ J} {R : J ⟶ N}
    {H T U : N ⟶ N} {A i : J ⟶ N} {D w : N ⟶ J}
    (source : B.pre e a = a)
    (target : B.post a e = a)
    (hH : B.Equivar H b b)
    (hT : B.Equivar T b b)
    (hD : B.Equivar D b a)
    (hw : B.Equivar w b a)
    (hA : A ≫ L = F)
    (hD' : R ≫ D = F)
    (hi : i ≫ L = e)
    (hw' : R ≫ w = e)
    (comm : (H ≫ T) - (T ≫ H) = (w ≫ A) - (D ≫ i))
    (row : (H ≫ T) ≫ L = U ≫ H ≫ L)
    (col : R ≫ T ≫ H = (R ≫ U) ≫ H) :
    defect B a F = B.pre R (B.post (defect B b U) (H ≫ L)) := by
  calc
    _ = B.pre R (B.post b (((H ≫ T) - (T ≫ H)) ≫ L)) := by
      rw [comm, Preadditive.sub_comp, Category.assoc, Category.assoc, hA, hi,
        B.post_sub, hw.post, hD.post, B.pre_sub, ← B.comp_pre, ← B.comp_pre, hw', hD',
        target, ← B.pre_post, source]
      rfl
    _ = _ := by
      have e' : B.pre R (B.post b ((T ≫ H) ≫ L)) =
          B.pre R (B.post (B.pre U b) (H ≫ L)) := by
        rw [(hT.comp hH).post, ← B.comp_pre, col, B.comp_pre, ← hH.post, B.comp_pre, B.pre_post]
      rw [Preadditive.sub_comp, B.post_sub, B.pre_sub, row, ← B.post_post, e',
        ← B.pre_sub, ← B.sub_post]
      rfl

end Identity

@[expose] public section

section Tile
variable {R : Type*} {X J K W : Type}

def tile (m : Matrix J K (Matrix X X R)) : Matrix (X × J) (X × K) R :=
  .of fun i j => m i.2 j.2 i.1 j.1

private theorem tile_mul [Ring R] [Fintype X] [Fintype K]
    (m : Matrix J K (Matrix X X R)) (n : Matrix K W (Matrix X X R)) :
    tile m * tile n = tile (m * n) := by
  ext i j
  simp only [tile, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  exact Finset.sum_comm

private theorem tile_sub [Ring R] (a b : Matrix J K (Matrix X X R)) :
    tile a - tile b = tile (a - b) := rfl

end Tile

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol Polynomial

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
variable {W : C} {D I : Type} {A : Base W I}
variable {J K : I → Log.Shape}

variable {lo hi : ℝ}

/-- Node budget varying by row. -/
structure Panel (A : Base W I) (lo hi : ℝ) where
  width : 1 ≤ hi - lo
  order : I → ℕ
  moderate : Moderate A.u (fun i => order i)

def Panel.nodes (P : Panel A lo hi) (i : I) : Nodes lo hi (P.order i) :=
  (Nodes.exists (by linarith [P.width]) _).some

abbrev Panel.shape (P : Panel A lo hi) (J : I → Log.Shape) (i : I) :=
  J i * (.of (Fin (P.order i+1)))

theorem Panel.size (P : Panel A lo hi) (h : A.Static J) : A.Static (P.shape J) := by
  suffices hz : A.Static (fun i => .of (Fin (P.order i+1))) from h.mul hz
  unfold Base.Static MSize ScaledMSize
  simp only [scale_zero, div_one]
  change Moderate _ (fun i => (Fintype.card (Fin (P.order i + 1)) : ℝ))
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  exact P.moderate.add (.const _ _)

abbrev Script (J : I → Log.Shape) := ∀ i, Matrix (J i) (J i) ℝ[X]

/-- Controlled family of polynomial matrices on a panel. -/
structure Test (P : Panel A lo hi) (p : Script J) : Prop where
  degree (i j k) : (p i j k).natDegree ≤ P.order i
  bound : ∃ m : I → ℝ, Moderate A.u m ∧
    ∀ i j k, ∀ x ∈ Set.Icc lo hi, |(p i j k).eval x| ≤ m i

theorem Panel.unit (P : Panel A lo hi) (J : I → Log.Shape) : Test P (1 : Script J) := by
  refine ⟨fun i j k => ?_, _, Moderate.const _ 1, fun i j k x _ => ?_⟩ <;>
    by_cases h : j = k <;> simp [Matrix.one_apply, h]

private abbrev Samples (J K : I → Log.Shape) := ∀ i, Matrix (J i) (K i) ℝ

private def Tame (A : Base W I) (z : Samples J K) :=
  ∃ m : I → ℝ, Moderate A.u m ∧ ∀ i j k, |z i j k| ≤ m i

variable {P : Panel A lo hi} {p : Script J}

private theorem up (hp : Test P p) :
    Tame A (J := P.shape J) (fun i => (P.nodes i).ascend (p i)) := by
  obtain ⟨m,hm,h⟩ := hp.bound
  exact ⟨m,hm,fun i _ _ => h i _ _ _ ((P.nodes i).mem _)⟩

private theorem down (hp : Test P p) :
    Tame A (K := P.shape J) (fun i => (P.nodes i).descend (p i)) := by
  obtain ⟨m,hm,h⟩ := hp.bound
  exact ⟨m,hm,fun i _ _ => h i _ _ _ ((P.nodes i).mem _)⟩

private theorem fine (hp : Test P p) :
    Tame A (J := P.shape J) (K := P.shape J)
      (fun i => (P.nodes i).coeff (p i)) := by
  obtain ⟨m,hm,h⟩ := hp.bound
  refine ⟨_, (hm.abs.add (.const _ 1)).mul ((Moderate.const _ 4).mul
    ((P.moderate.add (.const _ 1)).pow 3)), fun i j k => ?_⟩
  apply dd_bound (hp.degree ..) P.width (by positivity) _ ((P.nodes i).mem _) ((P.nodes i).mem _)
  intro x hx
  exact (h _ _ _ _ hx).trans (by linarith [le_abs_self (m i)])

private theorem tau (P : Panel A lo hi) (J : I → Log.Shape) :
    Tame A (J := P.shape J) (K := P.shape J)
      (fun i => (P.nodes i).diag (J i)) := by
  refine ⟨_, Moderate.const _ (|lo| + |hi|), fun i j k => ?_⟩
  simp only [Nodes.diag, Matrix.diagonal_apply]
  split
  · obtain ⟨_,_⟩ := (P.nodes i).mem j.2
    cases le_total 0 ((P.nodes i).pt j.2) with
    | inl h => rw [abs_of_nonneg h]; linarith [le_abs_self hi, abs_nonneg lo]
    | inr h => rw [abs_of_nonpos h]; linarith [neg_le_abs lo, abs_nonneg hi]
  · simp only [abs_zero]; positivity

variable [CostCat C] {V : A.FCat D} (G : EdgeKit W D)

private def repeatOp (h : A.Static J) (u : V ⟶ V) : A.copies h V ⟶ A.copies h V :=
  (A.scalarRight.kron D).fmap u (𝟙 _)

private theorem repeatOp_mat (h : A.Static J) (u : V ⟶ V) (x : I × D) :
    (repeatOp h u).mat x = tile (repeatDiag (J x.1) (u.mat x)) := by
  ext i j
  change u.mat x i.1 j.1 * (1 : Matrix (J x.1) (J x.1) (End W)) i.2 j.2 =
    (repeatDiag (J x.1) (u.mat x)) i.2 j.2 i.1 j.1
  rw [Matrix.one_apply, repeatDiag, Matrix.diagonal_apply]
  split
  · exact mul_one _
  · exact mul_zero _

variable [CostLinear ℝ C]

private theorem gate (a : (G.raw A).Hom V V) (h : A.Static J) (k : A.Static K)
    {z : Samples J K} (hz : Tame A z) :
    ∃ g : A.copies k V ⟶ A.copies h V,
      (G.raw A).Equivar g (G.copies k a) (G.copies h a) ∧
      ∀ x, g.mat x = tile (raise (Matrix (V.n x) (V.n x) (End W)) (z x.1)) := by
  obtain ⟨m,hm,hz⟩ := hz
  refine ⟨_, (G.tensorRaw A.scalarRight).square (.id _ a)
    (G.band (A := A.scalar) k h (fun i => z i) hm hz), fun x => ?_⟩
  ext i j
  change (1 : Matrix (V.n x) (V.n x) (End W)) i.1 j.1 *
      algebraMap ℝ (End W) (z x.1 i.2 j.2) =
    algebraMap ℝ (Matrix (V.n x) (V.n x) (End W)) (z x.1 i.2 j.2) i.1 j.1
  rw [Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  split
  · exact one_mul _
  · exact zero_mul _

/-- Packed polynomial equivariance, given control of the family of
basis-polynomial evaluations. -/
theorem intertwine
    (a : (G.raw A).Hom V V) {e u : V ⟶ V}
    (hs : (G.raw A).pre e a = a) (ht : (G.raw A).post a e = a)
    (hu : (G.raw A).Equivar u a a)
    (s : ∀ x, Synthesis _ (e.mat x) (u.mat x))
    (h : A.Static J) (hp : Test P p)
    (L : A.copies (P.size h) V ⟶ A.copies h V)
    (R : A.copies h V ⟶ A.copies (P.size h) V)
    (mL : ∀ x, L.mat x = tile ((s x).row (P.nodes x.1) (J x.1)))
    (mR : ∀ x, R.mat x = tile ((s x).col (P.nodes x.1) (J x.1))) :
    ∃ f : A.copies h V ⟶ A.copies h V,
      (G.raw A).Equivar f (G.copies h a) (G.copies h a) ∧
      ∀ x, f.mat x = tile ((s x).form (p x.1)) := by
  have k := P.size h
  obtain ⟨H,hH,mH⟩ := gate G a k k (fine hp)
  obtain ⟨T,hT,mT⟩ := gate G a k k (tau P J)
  obtain ⟨asc,_,masc⟩ := gate G a k h (up hp)
  obtain ⟨d,hd,md⟩ := gate G a h k (down hp)
  obtain ⟨i,_,mi⟩ := gate G a k h (up (P.unit J))
  obtain ⟨w,hw,mw⟩ := gate G a h k (down (P.unit J))
  have mf x : (asc ≫ L).mat x = tile ((s x).form (p x.1)) := by
    rw [FMat.Hom.comp_mat, MF.mul_apply, masc, mL, tile_mul,
      (s x).row_ascend _ _ (hp.degree _)]
  refine ⟨_, ?_, mf⟩
  apply sub_eq_zero.mp
  have hu' : defect (G.raw A) (G.copies k a) (repeatOp k u) = 0 :=
    sub_eq_zero.mpr ((G.tensorRaw A.scalarRight).square hu (.id ..))
  refine (identity (G.raw A) (e := repeatOp h e) (U := repeatOp k u)
    (A := asc) (i := i) (R := R)
    ?_ ?_ hH hT hd hw rfl ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · unfold repeatOp EdgeKit.copies
    rw [← (G.tensorRaw A.scalarRight).pre, hs, Bimod.id_pre]
  · unfold repeatOp EdgeKit.copies
    rw [← (G.tensorRaw A.scalarRight).post, ht, Bimod.post_id]
  · refine FMat.Hom.ext (MF.ext fun x => ?_)
    rw [mf, FMat.Hom.comp_mat, MF.mul_apply, md, mR, tile_mul,
      (s x).descend_col _ _ (hp.degree _)]
  · refine FMat.Hom.ext (MF.ext fun x => ?_)
    rw [FMat.Hom.comp_mat, MF.mul_apply, mL, mi, tile_mul, repeatOp_mat,
      (s x).row_ascend _ _ ((P.unit J).degree _)]
    exact congrArg tile ((s x).form_one _)
  · refine FMat.Hom.ext (MF.ext fun x => ?_)
    rw [FMat.Hom.comp_mat, MF.mul_apply, mw, mR, tile_mul, repeatOp_mat,
      (s x).descend_col _ _ ((P.unit J).degree _)]
    exact congrArg tile ((s x).form_one _)
  · refine FMat.Hom.ext (MF.ext fun x => ?_)
    simp only [FMat.Hom.comp_mat, FMat.Hom.sub_mat, MF.mul_apply, MF.sub_apply,
      mH, mT, mw, masc, md, mi]
    rw [tile_mul, tile_mul, tile_mul, tile_mul, tile_sub, tile_sub]
    exact congrArg tile ((P.nodes x.1).comm _ (p x.1))
  · refine FMat.Hom.ext (MF.ext fun x => ?_)
    simp only [FMat.Hom.comp_mat, MF.mul_apply, mH, mT, mL]
    rw [repeatOp_mat, tile_mul, tile_mul, tile_mul, tile_mul]
    exact congrArg tile ((s x).row_move _ _ (hp.degree _))
  · refine FMat.Hom.ext (MF.ext fun x => ?_)
    simp only [FMat.Hom.comp_mat, MF.mul_apply, mH, mT, mR]
    rw [repeatOp_mat, tile_mul, tile_mul, tile_mul, tile_mul]
    exact congrArg tile ((s x).col_move _ _ (hp.degree _))
  · rw [hu', Bimod.zero_post, Bimod.pre_zero]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Plume
