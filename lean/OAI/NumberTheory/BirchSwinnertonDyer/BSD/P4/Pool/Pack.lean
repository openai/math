module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.PackImpl


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P3.Vol
variable {C : Context} (P : Pool C)
local notation "Ω" => AlgebraicClosure ℚ
local notation "Sect" => LocallyConstant ArchSector ℂ

noncomputable def alphaHom (P : Pool C) (x : Ω) :
    (Raw.unit C.R.A).rational ⟶ (Raw.unit C.R.A).rational := by
  exact Packed.alphaHom P x

variable (C) in
lemma shows_alphaHom (x : Ω) :
    C.R.W.plotAQ.Shows (Budget.basic 0)
      (fun P => C.R.paletteAQ.live P.supp)
      (fun P : Pool C => alphaHom P x) := by
  exact Packed.shows_alphaHom C x

noncomputable def thetaHom (P : Pool C) (x : Sect) :
    (Raw.unit C.R.A).real ⟶ (Raw.unit C.R.A).real := by
  exact Packed.thetaHom P x

variable (C) in
lemma shows_thetaHom (x : Sect) :
    (archPlot C.R.W.arch).Shows (Budget.basic 0)
      (fun P => C.R.paletteReal.live P.supp)
      (fun P : Pool C => thetaHom P x) := by
  exact Packed.shows_thetaHom C x

noncomputable def psi (V : Primary) (i : V.obj.ι) :
    (P.D V).real ⟶ (Raw.unit C.R.A).real := by
  exact Packed.psi P V i

variable (C) in
lemma shows_psi (V : Primary) (i : V.obj.ι) :
    (archPlot C.R.W.arch).Shows (Budget.basic 0)
      (fun P => C.R.paletteReal.live P.supp)
      (fun P : Pool C => psi P V i) := by
  exact Packed.shows_psi C V i

noncomputable def psiInv (V : Primary) (i : V.obj.ι) :
    (Raw.unit C.R.A).real ⟶ (P.D V).real := by
  exact Packed.psiInv P V i

variable (C) in
lemma shows_psiInv (V : Primary) (i : V.obj.ι) :
    (archPlot C.R.W.arch).Shows (Budget.basic 0)
      (fun P => C.R.paletteReal.live P.supp)
      (fun P : Pool C => psiInv P V i) := by
  exact Packed.shows_psiInv C V i

lemma alphaHom_one : alphaHom P 1 = 𝟙 _ := by
  exact Packed.alphaHom_one P

lemma alphaHom_add (x y) :
    alphaHom P (x + y) = alphaHom P x + alphaHom P y := by
  exact Packed.alphaHom_add P x y

lemma alphaHom_mul (x y) :
    alphaHom P (x * y) = alphaHom P y ≫ alphaHom P x := by
  exact Packed.alphaHom_mul P x y

lemma alphaHom_smul (r : ℚ) (x) :
    alphaHom P (r • x) = r • alphaHom P x := by
  exact Packed.alphaHom_smul P r x

lemma thetaHom_one : thetaHom P 1 = 𝟙 _ := by
  exact Packed.thetaHom_one P

lemma thetaHom_add (x y) :
    thetaHom P (x + y) = thetaHom P x + thetaHom P y := by
  exact Packed.thetaHom_add P x y

lemma thetaHom_mul (x y) :
    thetaHom P (x * y) = thetaHom P y ≫ thetaHom P x := by
  exact Packed.thetaHom_mul P x y

lemma thetaHom_smul (r : ℝ) (x) :
    thetaHom P (r • x) = r • thetaHom P x := by
  exact Packed.thetaHom_smul P r x

lemma thetaHom_eval (x) :
    thetaHom P (ArchSector.eval x) = (alphaHom P x).toReal := by
  exact Packed.thetaHom_eval P x

lemma psiInv_psi (V : Primary) (i j) :
    psiInv P V i ≫ psi P V j = if i = j then (𝟙 _) else 0 := by
  exact Packed.psiInv_psi P V i j

lemma sum_psi_psiInv (V : Primary) :
    ∑ i, psi P V i ≫ psiInv P V i = 𝟙 _ := by
  exact Packed.sum_psi_psiInv P V

lemma dmap_psi (V W : Primary) (f : V.obj.GeoMap W.obj) (i) :
    (P.dmap V W f).real ≫ psi P W i =
    ∑ j, psi P V j ≫ thetaHom P ((f.label i j).map fun z : ℤ => (z : ℂ)) := by
  exact Packed.dmap_psi P V W f i

@[expose] section

/-- Unary action, bundled as algebra homomorphism. -/
def alphaMap (P : Pool C) :
    Ω →ₐ[ℚ] End (Raw.unit C.R.A).rational :=
  AlgHom.ofLinearMap
    { toFun := P.alphaHom
      map_add' := P.alphaHom_add
      map_smul' := P.alphaHom_smul }
    P.alphaHom_one P.alphaHom_mul

lemma alphaMap_apply (x) :
    (P.alphaMap x).coeHom = P.alphaHom x := rfl

/-- Action on matrix entries. -/
def alpha (P : Pool C) :
    Ω →ₐ[ℚ] C.R.W.AQ :=
  AlgHom.ofLinearMap
    { toFun x := (P.alphaHom x).matrix () ()
      map_add' x y := by rw [alphaHom_add]; rfl
      map_smul' r x := by rw [alphaHom_smul]; rfl }
    (by
      change (P.alphaHom 1).matrix () () = _
      rw [alphaHom_one]
      exact map_one C.R.W.aAQ)
    (by
      intro x y
      change (P.alphaHom (x * y)).matrix () () = _
      rw [alphaHom_mul, Proj.Hom.matrix_comp, Matrix.mul_apply]
      let : Unique ((Raw.unit C.R.A).rational).shape := inferInstanceAs (Unique Unit)
      rw [Fintype.sum_unique]; rfl)

lemma alphaHom_matrix (x) :
    (P.alphaHom x).matrix () () = P.alpha x := rfl

lemma alpha_mem (x) : P.alpha x ∈ C.R.paletteAQ.live P.supp :=
  (shows_alphaHom C x).over P () ()

/-- Unary action, bundled as algebra homomorphism. -/
def thetaMap (P : Pool C) :
    Sect →ₐ[ℝ] End (Raw.unit C.R.A).real :=
  AlgHom.ofLinearMap
    { toFun := P.thetaHom
      map_add' := P.thetaHom_add
      map_smul' := P.thetaHom_smul }
    P.thetaHom_one P.thetaHom_mul

lemma thetaMap_apply (x) :
    (P.thetaMap x).coeHom = P.thetaHom x := rfl

/-- Action on matrix entries. -/
def theta (P : Pool C) :
    Sect →ₐ[ℝ] End C.R.W.arch :=
  AlgHom.ofLinearMap
    { toFun x := (P.thetaHom x).matrix () ()
      map_add' x y := by rw [thetaHom_add]; rfl
      map_smul' r x := by rw [thetaHom_smul]; rfl }
    (by
      change (P.thetaHom 1).matrix () () = _
      rw [thetaHom_one]
      exact map_one (C.R.W.archAQ.comp C.R.W.aAQ))
    (by
      intro x y
      change (P.thetaHom (x * y)).matrix () () = _
      rw [thetaHom_mul, Proj.Hom.matrix_comp, Matrix.mul_apply]
      let : Unique ((Raw.unit C.R.A).real).shape := inferInstanceAs (Unique Unit)
      rw [Fintype.sum_unique]; rfl)

lemma thetaHom_matrix (x) :
    (P.thetaHom x).matrix () () = P.theta x := rfl

lemma theta_mem (x) : P.theta x ∈ C.R.paletteReal.live P.supp :=
  (shows_thetaHom C x).over P () ()

lemma theta_eval (x) :
    P.theta (ArchSector.eval x) = C.R.W.archAQ (P.alpha x) := by
  rw [← thetaHom_matrix, thetaHom_eval]; rfl

lemma thetaHom_int (n : ℤ) :
    P.thetaHom n = n • (𝟙 _) := by
  rw [← thetaHom_one, ← thetaMap_apply, ← thetaMap_apply]
  exact congrArg End.coeHom
    ((congrArg P.thetaMap (zsmul_one n).symm).trans (map_zsmul _ _ _))

section Coordinates

variable (V : Primary) {X : Raw (End C.R.W.arch)}

/-- Joint monicity of Betti rows. -/
lemma psi_ext {f g : X ⟶ (P.D V).real}
    (h : ∀ i, f ≫ P.psi V i = g ≫ P.psi V i) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← P.sum_psi_psiInv V,
      Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [← Category.assoc, h]

lemma psiInv_ext {f g : (P.D V).real ⟶ X}
    (h : ∀ i, P.psiInv V i ≫ f = P.psiInv V i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← P.sum_psi_psiInv V,
      Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [Category.assoc, h]

@[reassoc] lemma through_psi (f : V.obj.ι → (X ⟶ (Raw.unit C.R.A).real)) (j) :
    (∑ i, f i ≫ P.psiInv V i) ≫ P.psi V j = f j := by
  simp only [Preadditive.sum_comp, Category.assoc, psiInv_psi]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

@[reassoc] lemma psiInv_through (f : V.obj.ι → ((Raw.unit C.R.A).real ⟶ X)) (j) :
    P.psiInv V j ≫ ∑ i, P.psi V i ≫ f i = f j := by
  simp only [Preadditive.comp_sum, ← Category.assoc, psiInv_psi]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

end Coordinates

lemma psiInv_dmap (V W : Primary) (f : V.obj.GeoMap W.obj) (j : V.obj.ι) :
    P.psiInv V j ≫ (P.dmap V W f).real =
      ∑ i, P.thetaHom ((f.label i j).map fun z : ℤ => (z : ℂ)) ≫ P.psiInv W i := by
  refine P.psi_ext W fun i => ?_
  rw [Category.assoc, dmap_psi]
  rw [P.psiInv_through V (fun j => P.thetaHom ((f.label i j).map fun z : ℤ => (z : ℂ))),
      P.through_psi W (fun i => P.thetaHom ((f.label i j).map fun z : ℤ => (z : ℂ)))]

lemma psiInv_dmap_psi (V W : Primary) (f : V.obj.GeoMap W.obj) (j i) :
    P.psiInv V j ≫ (P.dmap V W f).real ≫ P.psi W i =
      P.thetaHom ((f.label i j).map fun z : ℤ => (z : ℂ)) := by
  rw [dmap_psi]
  exact P.psiInv_through V (fun j => P.thetaHom ((f.label i j).map fun z : ℤ => (z : ℂ))) j

variable {V W : Primary} (f : V ⟶ W)

private lemma theta_label (i j) :
    P.thetaHom ((f.hom.geo.label i j).map fun z : ℤ => (z : ℂ)) =
      f.hom.matrix i j • (𝟙 _) :=
  P.thetaHom_int _

lemma mapD_psi (i) :
    (P.mapD f).real ≫ P.psi W i =
      ∑ j, f.hom.matrix i j • P.psi V j := by
  rw [mapD, dmap_psi]
  simp only [theta_label, Preadditive.comp_zsmul, Category.comp_id]

lemma psiInv_mapD (j) :
    P.psiInv V j ≫ (P.mapD f).real =
      ∑ i, f.hom.matrix i j • P.psiInv W i := by
  rw [mapD, psiInv_dmap]
  simp only [theta_label, Preadditive.zsmul_comp, Category.id_comp]

lemma psiInv_mapD_psi (j i) :
    P.psiInv V j ≫ (P.mapD f).real ≫ P.psi W i =
      f.hom.matrix i j • (𝟙 _) := by rw [mapD, psiInv_dmap_psi, theta_label]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
