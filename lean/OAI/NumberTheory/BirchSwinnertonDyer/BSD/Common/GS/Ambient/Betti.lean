module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationExact
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Betti homology at sectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient

open _root_.CategoryTheory CategoryTheory P4 Pool Log Module

open scoped TensorProduct

def betti : Sound ℂ where
  space X _ := ModuleCat.of ℂ (ℂ ⊗[ℤ] X.lattice)
  map f := f.onLattice.baseChange ℂ
  id X _ x := by rw [id_onLattice,LinearMap.baseChange_id]; rfl
  comp f g x := by rw [comp_onLattice,LinearMap.baseChange_comp]; rfl
  kernel h := by
    exact ⟨Flat.lTensor_preserves_injective_linearMap _
        (injective_onLattice _ (fun r => (h r).1)),
      Flat.lTensor_exact ℂ (exact_onLattice _ _ (fun r => (h r).1)
        (fun r => (h r).2))⟩
  period X _ := X.lattice.subtype.liftBaseChange ℂ
  natural {X Y} _ _ f x := by
    change ℂ ⊗[ℤ] X.lattice at x
    induction x with
    | tmul => rw [LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul,map_smul]; rfl
    | add _ _ ha hb => simp only [map_add,ha,hb]

section
variable (V : GS ℚ) [V.IsSplitSemiAV]

def beat : Basis V.primary.obj.ι ℂ (betti.space (V.bc (algebraMap ℚ ℂ))) :=
  Algebra.TensorProduct.basis ℂ V.cofBasis


lemma period_beat (i) :
    betti.period _ (beat V i) = V.emptyMotive.perCol i := by
  change V.betti.subtype.liftBaseChange ℂ ((Algebra.TensorProduct.basis ℂ V.cofBasis) i) = _
  rw [Algebra.TensorProduct.basis_apply,LinearMap.liftBaseChange_tmul,one_smul]
  exact V.cofBasis_apply i

variable {V} {W : GS ℚ} [W.IsSplitSemiAV]

lemma beat_matrix (f : V.HomOver W ℂ) :
    LinearMap.toMatrix (beat V) (beat W) (betti.map f) =
      f.bettiMat.map (algebraMap ℤ ℂ) := by
  have h := f.onLattice.toMatrix_baseChange ℂ V.cofBasis W.cofBasis
  rw [f.toMatrix_onLattice] at h
  exact h

end

open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {G H : GS K} (a : Ambient ℚ G) (b : Ambient ℚ H)
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

  (σ : K →ₐ[ℚ] ℂ)


def light (x : ℂ) : LocallyConstant ArchSector ℂ where
  toFun γ := if γ.emb.comp j = σ then x else 0
  isLocallyConstant := by
    let c := Field.powerBasisOfFiniteOfSeparable ℚ K
    convert (ArchSector.eval (j c.gen)).isLocallyConstant.comp
      (fun z => if z = σ c.gen then x else 0) using 1
    funext γ
    have e : γ.emb.comp j = σ ↔ (γ.emb.comp j) c.gen = σ c.gen :=
      ⟨by intro h; rw [h], fun h => c.algHom_ext h⟩
    change (if _ then _ else _) = (if _ then _ else _)
    simp only [e]
    rfl

lemma light_apply (x γ) : light j σ x γ =
    if γ.emb.comp j = σ then x else 0 := rfl

def prism : Timbre ℂ (Raw.unit C.R.A).real where
  scalar := AddMonoidHom.mk' (fun x => P.thetaHom (light j σ x))
    (fun x y => by
      rw [← thetaHom_add]
      congr 1
      apply LocallyConstant.ext; intro γ
      change light j σ _ γ = light j σ x γ + light j σ y γ
      simp only [light_apply]; split <;> simp)
  mul x y := by
    change P.thetaHom _ ≫ P.thetaHom _ = P.thetaHom _
    rw [← thetaHom_mul]
    congr 1
    apply LocallyConstant.ext; intro γ
    change light j σ y γ * light j σ x γ = light j σ _ γ
    simp only [light_apply]; split
    · rw [mul_comm]
    simp


lemma prism_theta (x : ℂ) (z : LocallyConstant ArchSector ℂ) (y : ℂ)
    (h : ∀ γ : ArchSector, γ.emb.comp j = σ → z γ = y) :
    (prism P j σ).scalar x ≫ P.thetaHom z = (prism P j σ).scalar (x*y) := by
  change P.thetaHom _ ≫ _ = P.thetaHom _
  rw [← thetaHom_mul]
  congr 1
  apply LocallyConstant.ext; intro γ
  change z γ * light j σ x γ = light j σ _ γ
  simp only [light_apply]
  split
  · rw [h γ ‹_›,mul_comm]
  rw [mul_zero]

lemma prism_scale (x k) :
    (prism P j σ).scalar x ≫ ((color P j).scalar k).toReal =
      (prism P j σ).scalar (x * σ k) := by
  change _ ≫ (P.alphaHom (j k)).toReal = _
  rw [← thetaHom_eval]
  apply prism_theta
  rintro γ rfl; rfl

lemma prism_orth (τ : K →ₐ[ℚ] ℂ) (h : σ ≠ τ) :
    (prism P j σ).scalar 1 ≫ (prism P j τ).scalar 1 = 0 := by
  have e (γ) (g : (ArchSector.emb γ).comp j = σ) :
      light j τ 1 γ = 0 := by rw [light_apply,g,ite_eq_right h]
  exact (prism_theta P j σ 1 _ _ e).trans (by rw [mul_zero,map_zero])

lemma prism_sum [Fintype (K →ₐ[ℚ] ℂ)] :
    ∑ τ, (prism P j τ).scalar 1 = 𝟙 _ := by
  change ∑ τ, P.thetaHom (light j τ 1) = _
  rw [← thetaHom_sum, ← P.thetaHom_one]
  congr 1
  apply LocallyConstant.ext; intro γ

  change LocallyConstant.evalₐ ℝ γ (∑ τ, light j τ 1) = 1
  rw [map_sum]
  change ∑ τ, light j τ 1 γ = 1
  simp [light_apply]

section
variable (V : GS ℚ) [V.IsSplitSemiAV]

def beam (τ : K →ₐ[ℚ] ℂ) :=
  Inlet.basis (beat V) (prism P j τ) (P.psiInv V.primary)

lemma beam_beat (i) :
    (beam P j V σ).col (beat V i) =
      (prism P j σ).scalar 1 ≫ P.psiInv V.primary i :=
  Inlet.basis_basis ..

lemma beam_free : Inlet.Free (beam P j V) :=
  Inlet.free_frame _ _ _ _ (fun _ => beam_beat P j _ V)
    (P.psiInv_psi _) (prism_orth P j)

lemma beam_spans : Inlet.Spans (beam P j V) :=
  Inlet.spans_frame _ _ _ _ (fun _ => beam_beat P j _ V)
    (P.sum_psi_psiInv _) (prism_sum P j)


variable {V} {W : GS ℚ} [W.IsSplitSemiAV]

lemma label (g : V.HomOver W K) (γ : ArchSector) (h : γ.emb.comp j = σ) (i n) :
    (g.mapOver j).geoCof.label i n γ = (g.mapOver σ).bettiMat i n := by
  change (((g.mapOver j).mapOver γ.gal.toAlgHom).mapOver qbarComplex).bettiMat i n = _
  rw [NatHom.mapOver_mapOver,NatHom.mapOver_mapOver,← h]; rfl

lemma beam_geo (g : V.HomOver W K) (x) :
    (beam P j V σ).col x ≫ (geoD P j g).real =
      (beam P j W σ).col (betti.map (g.mapOver σ) x) := by
  apply Inlet.from_basis (F := (beam P j V σ).comp (geoD P j g).real)
    (G := (beam P j W σ).pre (betti.map (g.mapOver σ))) (beat V) _ x
  intro n
  change (beam P j V σ).col _ ≫ _ =
    (beam P j W σ).col (betti.map (g.mapOver σ) (beat V n))
  rw [beam_beat,Category.assoc,geoD,psiInv_dmap,beam,Inlet.basis_col,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc,prism_theta P j σ 1 _ (↑((g.mapOver σ).bettiMat i n)), one_mul,
      ← LinearMap.toMatrix_apply,beat_matrix, Matrix.map_apply]
  · rfl
  · intro γ h; exact congrArg Int.cast (label j σ g γ h i n)
end


lemma beam_read (V : GS ℚ) [V.IsSplitSemiAV] (x u) :
    (beam P j V σ).col x ≫ (P.projJ V.emptyMotive.primary).real ≫
      ((P.lie V.emptyMotive).row u).toReal =
      (prism P j σ).scalar (V.lieDualOver ℂ u (betti.period _ x)) := by
  rw [lie_row_toReal,projJ_archLie_row]
  refine Inlet.from_basis (F := (beam P j V σ).comp (P.period _ u))
    (G := Inlet.covector _ ((V.lieDualOver ℂ u).comp (betti.period _))) (beat V) ?_ x
  intro n
  change (beam P j V σ).col _ ≫ P.period _ u =
    (prism P j σ).scalar (V.lieDualOver ℂ u (betti.period _ (beat V n)))
  rw [beam_beat,Category.assoc,P.psiInv_period,period_beat]
  exact (prism_theta P j σ 1 _ (V.lieDualOver ℂ u (V.emptyMotive.perCol n))
    (fun _ _ => rfl)).trans (by rw [one_mul])


def complex : Playback P j betti (Raw.baseChange C.R.W.archAQ) where
  tone := prism P j
  scale := prism_scale P j
  input := beam P j
  free := beam_free P j
  geo g τ := beam_geo P j τ g
  read V _ τ := beam_read P j τ V

theorem complex_complete : (complex P j).Complete := beam_spans P j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
