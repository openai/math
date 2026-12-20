module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Family
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame

/-!
# Full faithfulness

A natural transformation between families of vector bundle sections
comes from a unique bundle morphism.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R : Type} [CommRing A] [CommRing R]
variable {Y : Space A} {ι m n : Type}

namespace Mat

section

variable {K L : Type*} [CommRing K] [CommRing L] [Fintype m] [DecidableEq m]

/-- Standard basis column. -/
def vecOne (K : Type*) [CommRing K] (i : m) : Matrix m Unit K :=
  (1 : Matrix m m K).submatrix id fun _ => i

omit [Fintype m] in
lemma map_vecOne {F : Type*} [FunLike F K L] [RingHomClass F K L] (f : F) (i : m) :
    (vecOne K i).map f = vecOne L i :=
  congrArg (fun a => Matrix.submatrix a id (fun _ => i)) (Mat.map_one f)

lemma mul_vecOne (a : Matrix n m K) (i : m) (j : n) :
    (a * vecOne K i) j () = a j i :=
  Matrix.ext_iff.mpr (Matrix.mul_one a) j i

lemma ext_vecOne {a b : Matrix n m K} (h : ∀ i, a * vecOne K i = b * vecOne K i) : a = b :=
  Matrix.ext fun j i => by rw [← mul_vecOne a, ← mul_vecOne b, h]

omit [DecidableEq m] in
lemma ext_vec {a b : Matrix n m K} (h : ∀ x : Matrix m Unit K, a * x = b * x) : a = b := by
  classical
  exact ext_vecOne fun _ => h _

lemma sum_vecOne (x : Matrix m Unit K) : ∑ i, x i () • vecOne K i = x := by
  ext
  simp [Matrix.sum_apply, vecOne, Matrix.one_apply]

/-- Matrix by columns. -/
def ofCols (c : m → Matrix n Unit K) : Matrix n m K :=
  Matrix.of fun j i => c i j ()

lemma ofCols_mul_vecOne (c : m → Matrix n Unit K) (i : m) :
    ofCols c * vecOne K i = c i :=
  Matrix.ext fun _ _ => mul_vecOne _ _ _

lemma ofCols_mul {f : K →+* L} (u : Matrix m Unit K →ₛₗ[f] Matrix n Unit L)
    (x : Matrix m Unit K) :
    ofCols (fun i => u (vecOne K i)) * x.map f = u x := by
  rw [← sum_vecOne (x.map f), Matrix.mul_sum]
  simp_rw [Matrix.map_apply, Matrix.mul_smul, ofCols_mul_vecOne, ← u.map_smulₛₗ]
  rw [← _root_.map_sum, sum_vecOne]

end
end Mat

section

variable (D : ι → Type) [∀ i, CommRing (D i)] [∀ i, IsLocalRing (D i)]

abbrev LR.overProduct (i : ι) : LR (∀ i, D i) :=
  (LR.self (D i)).restrict (Pi.evalRingHom D i)

lemma ff_pt_product : (pt (∀ i, D i)).FF := by
  have h := FF.spec_pi (LR.overProduct D)
  exact Space.FF.iso h (Spec.ptIso (∀ i, D i)).symm

end

/-- Reduce a grid test on `Y` to a grid test on some frameable `pt R`. -/
@[elab_as_elim]
theorem Grid.induction_fiber
    {motive : ∀ (S : ι → LR A) (T), Grid S T → (∀ i, Y (S i)) → Prop}
    (step : ∀ (R : Type) [CommRing R], (pt R).FF → ∀ (q : FiberPt Y R)
      (S : ι → LR R) (T : LR R) (g : Grid S T),
      motive _ _ (g.restrict q.φ) (fun i => q.test (S i)))
    (S T) (g : Grid S T) (x) : motive S T g x := by
  induction S using LR.induction_familySelf with
  | step D φ =>
    induction T, g using Grid.induction_ringHom with
    | step T f =>
      have h := step _ (ff_pt_product D) (.grid x) (LR.overProduct D)
        ((LR.self T).restrict f) ⟨f, fun _ => rfl⟩
      let S := fun i => (LR.self (D i)).restrict (φ i)
      change motive S _ (Grid.ofRingHom S f) (fun i => Y.map (.proj S i) x) at h
      simp_rw [map_proj] at h
      exact h

def FiberPt.now [IsLocalRing R] (q : FiberPt Y R) : Y.Fn →+* R :=
  (Fn.eval (q.test (LR.self R))).toRingHom

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

namespace Bundle

open Mat

variable {V : Bundle Y m} {W : Bundle Y n} {a : Matrix n m Y.Fn}

lemma mem_of_every_fiber
    (h : ∀ (R : Type) [CommRing R], (pt R).FF → ∀ q : FiberPt Y R,
      a.map q.ev ∈ (q.vb V).hom (q.vb W)) :
    a ∈ V.hom W := by
  rw [mem_hom_grid]
  intro ι S T g x
  induction S, T, g, x using Grid.induction_fiber with
  | step R hff q S T g =>
    rw [q.map_test]
    exact mem_hom_grid.mp (h R hff q) g (fun _ => ())

lemma vecOne_sect (Y : Space A) (i : m) :
    vecOne Y.Fn i ∈ (free Y m).sects := by
  rw [mem_sects]
  intro _ t
  rw [map_vecOne, map_vecOne, free_act, Matrix.one_mul]

lemma fromFree_of_vecOne (h : ∀ i, a * vecOne Y.Fn i ∈ W.sects) :
    a ∈ (free Y m).hom W := by
  rw [mem_from_free]
  intro _ t
  refine ext_vecOne fun i => ?_
  have hi := mem_sects.mp (h i) t
  rwa [Matrix.map_mul, Matrix.map_mul, map_vecOne, map_vecOne, ← Matrix.mul_assoc] at hi

lemma mem_of_maps_sections (hff : Y.FF)
    (h : ∀ s ∈ V.sects, a * s ∈ W.sects) :
    a ∈ V.hom W := by
  obtain ⟨e, he⟩ := hff V
  rw [← Matrix.mul_one a, ← he.mul_inv, ← Matrix.mul_assoc]
  refine mul_mem (fromFree_of_vecOne fun i => ?_) he.inv_mem
  rw [Matrix.mul_assoc]
  exact h _ (mul_mem he.mem (vecOne_sect Y i))

section

variable [IsLocalRing R]

/-- Coordinates on sections over a local fiber. -/
def coords (V : Bundle Y m) (q : FiberPt Y R) :
    V.fam q ≃ₗ[R] Matrix m Unit R :=
  .ofBijective _ ((q.vb V).Γeval_bijective (.pt R))

lemma coords_apply (q : FiberPt Y R) (s : V.fam q) :
    coords V q s = s.val.map (Fn.eval (show pt R (LR.self R) from ())) := rfl

lemma coords_map (q : FiberPt Y R) (ha : a ∈ V.hom W) (s : V.fam q) :
    coords W q ((famMap ha).app q s) =
      a.map q.now * coords V q s := by
  rw [coords_apply, famMap_val, Matrix.map_mul]
  rfl

end

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma ext_fiber_local {b : Matrix n m Y.Fn}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (q : FiberPt Y R),
      a.map q.now = b.map q.now) :
    a = b := by
  apply Mat.fn_ext
  intro R x
  induction R, x using Space.induction_point with
  | step R φ x =>
    exact h R ⟨φ, x⟩

lemma famMap_inj (ha : a ∈ V.hom W) {b} (hb : b ∈ V.hom W)
    (h : famMap ha = famMap hb) : a = b := by
  apply ext_fiber_local
  intro R _ _ q
  refine ext_vec fun x => ?_
  obtain ⟨s, rfl⟩ := (coords V q).surjective x
  rw [← coords_map q ha, h, coords_map]

variable (u : V.fam.Hom W.fam)

section

variable [IsLocalRing R]

private def localMap (q : FiberPt Y R) :
    Matrix m Unit R →ₗ[R] Matrix n Unit R :=
  (coords W q).toLinearMap ∘ₗ u.app q ∘ₗ (coords V q).symm.toLinearMap

private def localMat (q : FiberPt Y R) : Matrix n m R :=
  ofCols fun i => localMap u q (vecOne R i)

private lemma localMat_mul (q : FiberPt Y R) (s : V.fam q) :
    localMat u q * coords V q s = coords W q (u.app q s) := by
  calc
    _ = localMap u q (coords V q s) := ofCols_mul (localMap u q) (coords V q s)
    _ = _ := by
      change coords W q (u.app q ((coords V q).symm (coords V q s))) = _
      rw [LinearEquiv.symm_apply_apply]

end

private def mat : Matrix n m Y.Fn :=
  Mat.fn fun x => localMat u (.of x)

private lemma now_mat [IsLocalRing R] (q : FiberPt Y R) :
    (mat u).map q.now = localMat u q :=
  congrArg (localMat (R := R) u) (FiberPt.of_value q)

private lemma ev_mat_mul (q : FiberPt Y R) (s : V.fam q) :
    (mat u).map q.ev * s.val = (u.app q s).val := by
  apply Mat.fn_ext
  intro S x
  induction S using LR.induction_self with
  | step S f =>
    rw [Matrix.map_mul]
    change (mat u).map (q.map f).now * coords V (q.map f) (V.fam.map q f s) =
      coords W (q.map f) (W.fam.map q f (u.app q s))
    rw [now_mat, localMat_mul, u.natural]

private lemma mat_mem : mat u ∈ V.hom W := by
  refine mem_of_every_fiber fun _ _ hff q => mem_of_maps_sections hff fun s hs => ?_
  have h := ev_mat_mul u q ⟨s, hs⟩
  exact h.symm ▸ (u.app q ⟨s, hs⟩).property

/-- Fullness. -/
lemma famMap_surj : ∃ a, ∃ ha : a ∈ V.hom W, famMap ha = u := by
  refine ⟨mat u, mat_mem u, LinFam.Hom.ext _ _ fun q s => ?_⟩
  exact Subtype.ext (ev_mat_mul u q s)

end Bundle

end OAI.NumberTheory.BSD.RADCOM.AG
