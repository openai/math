module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All

/-! # Evaluating geometric homomorphisms on Tate modules -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Abelian BSD BSD.Common CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

variable {A B C : GS K}

def onT (p : Nat.Primes) (f : A.HomOver B Ω) :
    A.Tp p →ₗ[ℤ_[p]] B.Tp p :=
  Tate.map f.onBase

variable (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

def onV : A.HomOver B Ω →+ (A.VpC p →ₗ[ℂ] B.VpC p) where
  toFun f := ((onT p f).baseChange ℚ_[p]).baseChange ℂ
  map_zero' := by
    rw [show onT p (0 : A.HomOver B Ω) = 0 from rfl,
      LinearMap.baseChange_zero, LinearMap.baseChange_zero]
  map_add' f g := by
    rw [show onT p (f + g) = onT p f + onT p g from rfl,
      LinearMap.baseChange_add, LinearMap.baseChange_add]

/-- Evaluation after scalar extension ℤ → ℂ and ℚₚ → ℂ. -/
def evalGeom : Room A B Ω ℂ →ₗ[ℂ] (A.VpC p →ₗ[ℂ] B.VpC p) :=
  (onV p).toIntLinearMap.liftBaseChange ℂ

lemma evalGeom_tmul (z : ℂ) (f : A.HomOver B Ω) :
    evalGeom p (z ⊗ₜ f) = z • onV p f := rfl

lemma onV_base (f : A ⟶ B) :
    onV p (f.baseChange Ω) = f.onVpC p := rfl

lemma onV_comp (f : A.HomOver B Ω) (g : B.HomOver C Ω) :
    onV p (f ≫ g) = onV p g ∘ₗ onV p f := by
  change (((onT p g).comp (onT p f)).baseChange ℚ_[p]).baseChange ℂ = _
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  rfl

lemma evalGeom_post (x : Room A B Ω ℂ) (g : B ⟶ C) :
    evalGeom p (tcomp (coreMap Ω ℂ g) x) =
      g.onVpC p ∘ₗ evalGeom p x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add, e, f, LinearMap.comp_add]
  | tmul =>
    rw [coreMap, tcomp_tmul, evalGeom_tmul, evalGeom_tmul, onV_comp, onV_base,
      LinearMap.comp_smul, one_mul]

def col (t : A.Tp p) : A.VpC p :=
  1 ⊗ₜ (1 ⊗ₜ t)

@[elab_as_elim]
lemma col_induction {P : A.VpC p → Prop} (x)
    (col : ∀ t, P (col p t)) (add : ∀ u v, P u → P v → P (u + v))
    (smul : ∀ (z : ℂ) u, P u → P (z • u)) : P x := by
  rename' col => b
  have zero : P 0 := by simpa [col] using b 0
  induction x using _root_.TensorProduct.inductionOn with
  | add => exact add _ _ ‹_› ‹_›
  | tmul z x =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ u v => rw [TensorProduct.tmul_add]; exact add _ _ u v
    | tmul w y =>
      rw [show w ⊗ₜ[ℤ_[p]] y = w • ((1 : ℚ_[p]) ⊗ₜ y) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
        ← TensorProduct.smul_tmul, ← mul_one (w • z), ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact smul _ _ (b y)

lemma onV_col (f : A.HomOver B Ω) (t : A.Tp p) :
    onV p f (col p t) = col p (onT p f t) := rfl

lemma ρ_col (g) (t : A.Tp p) :
    A.ρVC p g (col p t) = col p (A.ρT p g t) := rfl

lemma onV_gal (f : A.HomOver B Ω) (g : Galois K) (x : A.VpC p) :
    onV p (f.gal g) (A.ρVC p g x) = B.ρVC p g (onV p f x) := by
  induction x using col_induction p with
  | add _ _ e f => simp only [map_add, e, f]
  | smul _ _ e => simp only [map_smul, e]
  | col t =>
    rw [ρ_col, onV_col, onV_col, ρ_col]
    exact congrArg _ (Tate.ext fun _ => f.gal_naturality _ _)

lemma evalGeom_gal (u : Room A B Ω ℂ) (g : Galois K) (x : A.VpC p) :
    evalGeom p (galRoom A B Ω ℂ g u) (A.ρVC p g x) =
      B.ρVC p g (evalGeom p u x) := by
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add, LinearMap.add_apply, e, f]
  | tmul =>
    rw [galRoom_tmul, evalGeom_tmul, evalGeom_tmul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, onV_gal]

section
variable [NumberField K] [A.IsAV] [B.IsAV]
variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

private lemma onV_move (i : Ω →ₐ[K] AlgebraicClosure L)
    (f : A.HomOver B L) (x : A.VpC p) :
    B.resVpC p i (onV p (f.mapOver (GalAbs.embedding i)) x) =
      f.onVpC p (A.resVpC p i x) := by
  induction x using col_induction p with
  | add _ _ e f => simp only [map_add,e,f]
  | smul _ _ e => simp only [map_smul,e]
  | col t =>
    have h : B.resTp p i (onT p (f.mapOver (GalAbs.embedding i)) t) =
        f.onTp p (A.resTp p i t) := by
      refine Tate.ext fun k => ?_
      have e := (f.mapOver (GalAbs.embedding i)).mapOver_naturality i (t k)
      have eq : i.comp (GalAbs.embedding i) = IsScalarTower.toAlgHom K L _ :=
        AlgHom.ext (GalAbs.embedding_commutes i)
      rw [GS.NatHom.mapOver_mapOver, eq] at e
      exact e.symm
    exact congrArg (col p) h

local notation "AL" => A.bc (algebraMap K L)
local notation "BL" => B.bc (algebraMap K L)

private lemma evalGeom_move (i : Ω →ₐ[K] AlgebraicClosure L)
    (u : Room A B L ℂ) (x : A.VpC p) :
    B.resVpC p i (evalGeom p (move (GalAbs.embedding i) u) x) =
      ((AL).vpcHom BL p u) (A.resVpC p i x) := by
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e f =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, e,f, map_add]; rfl
  | tmul z f =>
    change _ = ((AL).vpcHom BL p (z ⊗ₜ f)).toLinearMap _
    rw [move_tmul, evalGeom_tmul, GS.vpcHom_tmul, LinearMap.smul_apply,
      map_smul, onV_move, LinearMap.smul_apply]

private lemma evalGeom_move_inj (i : Ω →ₐ[K] AlgebraicClosure L)
    (x y : Room A B L ℂ)
    (h : evalGeom p (move (GalAbs.embedding i) x) =
      evalGeom p (move (GalAbs.embedding i) y)) : x = y := by
  have : NumberField L := NumberField.of_module_finite K L
  apply ((AL).vpcHom_bijective BL p).injective
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun t => ?_)
  obtain ⟨t, rfl⟩ := (A.resVpC p i).surjective t
  exact (evalGeom_move p i x t).symm.trans
    (by rw [h]; exact evalGeom_move p i y t)

lemma evalGeom_inj :
    Function.Injective (evalGeom p : Room A B Ω ℂ →ₗ[ℂ] _) := by
  intro x y h
  obtain ⟨F,hF,t⟩ := descent_all A B ℂ
  obtain ⟨i,e⟩ := GalAbs.embedding_surjective F.val
  rw [← e] at t
  obtain ⟨x,rfl⟩ := t x
  obtain ⟨y,rfl⟩ := t y
  rw [evalGeom_move_inj p i x y h]

open scoped RepNotation in
private lemma lift_hom (i : Ω →ₐ[K] AlgebraicClosure L)
    (f : A.VpC p →ₗ[ℂ] B.VpC p)
    (h : ∀ σ x, f (A.ρVC p (GalAbs.restrict i σ) x) =
      B.ρVC p (GalAbs.restrict i σ) (f x)) :
    f ∈ (evalGeom p).range := by
  have : NumberField L := NumberField.of_module_finite K L
  let φ := (GalAbs.restrict i).toMonoidHom
  let u : (A.ρVC p).pull φ →ᵣ (B.ρVC p).pull φ :=
    ⟨f,fun σ => LinearMap.ext (h σ)⟩
  let v := (B.resVpC p i).toIntertwiningMap.comp
    (u.comp (A.resVpC p i).symm.toIntertwiningMap)
  obtain ⟨y, hy⟩ := ((AL).vpcHom_bijective BL p).surjective v
  refine ⟨move (GalAbs.embedding i) y, LinearMap.ext fun x => ?_⟩
  apply (B.resVpC p i).injective
  refine (evalGeom_move p i y x).trans ?_
  rw [hy]
  exact congrArg (fun t => B.resVpC p i (f t)) ((A.resVpC p i).symm_apply_apply _)

lemma hit (H : Subgroup (Galois K)) (ho : IsOpen (H : Set (Galois K)))
    (f : A.VpC p →ₗ[ℂ] B.VpC p)
    (h : ∀ σ ∈ H, ∀ x, f (A.ρVC p σ x) = B.ρVC p σ (f x)) :
    f ∈ (evalGeom p).range := by
  obtain ⟨F,hF,rfl⟩ := fixing_exists H ho
  obtain ⟨i,e⟩ := GalAbs.embedding_surjective F.val
  apply lift_hom p i f
  intro σ
  apply h
  intro x
  simpa only [e] using! GalAbs.restrict_embedding i σ x

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
