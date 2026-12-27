module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Equalize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Gauge
public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Mask

/-! Rational pair coincidence rank transfer. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Delta Log P4 P4.Invariant P3 P3.Vol

attribute [-simp] End.one_def End.mul_def

variable {B : Basin} {p : Nat.Primes}
variable {X Y : SWallet B}
variable {I J κ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Channels
attribute [local instance] purse

variable {K : Type} [Field K] [NumberField K]

section

open scoped Classical

def beta (K : Type) [Field K] [NumberField K] : Module.Basis (E K) ℚ K :=
  (Module.finBasis ℚ K).reindex (Fintype.equivFinOfCardEq (AlgHom.card ℚ K ℂ)).symm

private lemma inverse (b : Module.Basis (E K) ℚ K) (i j : E K) :
    ∑ k, i (b k) * j (b.traceDual k) = if i = j then 1 else 0 := by
  let m : Mat (E K) ℂ := Matrix.of (fun i k => i (b k))
  let n : Mat (E K) ℂ := Matrix.of (fun k j => j (b.traceDual k))
  have h : n * m = 1 := by
    ext k l : 2
    simp only [Matrix.mul_apply, m, n, Matrix.of_apply, ← map_mul,
      ← trace_eq_sum_embeddings, b.trace_traceDual_mul]
    simp [Matrix.one_apply, eq_comm]
  simpa [Matrix.mul_apply, m, n, Matrix.one_apply] using
    Matrix.ext_iff.mpr (mul_eq_one_comm.mp h) i j

variable {A : Type*} [Ring A] [Algebra ℚ A]
variable (f g : K × ℚ →ₐ[ℚ] A)

/-- Rational coincidence. -/
def overlap := ∑ k, f (beta K k,0) * g ((beta K).traceDual k,0)

variable [Algebra ℂ A]

lemma overlap_spec :
    overlap f g = ∑ i, ringlet f i * ringlet g i := by
  simp_rw [overlap, ringlet_resolve f, ringlet_resolve g, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, inverse]
  simp

lemma ringlet_pairs (h : ∀ x y, Commute (f x) (g y)) :
    OrthogonalIdempotents (fun i => ringlet f i * ringlet g i) := by
  have c i j : Commute (ringlet f i) (ringlet g j) :=
    ringlet_central f _ (fun x => (ringlet_central g _ (fun y => (h x y).symm) _).symm) _
  refine ⟨fun i => ((ringlets f).idem i).mul_of_commute (c ..) ((ringlets g).idem i),?_⟩
  intro i j ne
  rw [(c j i).symm.mul_mul_mul_comm, (ringlets f).ortho ne, zero_mul]

end

/-! ## Realization rank test -/

variable [Algebra ℚ_[p] ℂ]

def sea : Mat I ℚ_[p] →+* Mat I ℂ := (algebraMap ℚ_[p] ℂ).mapMatrix

private lemma linear_rank {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (b : Module.Basis I ℚ_[p] V) (f : Module.End ℚ_[p] V) :
    (sea (LinearMap.toMatrix b b f)).rank = (LinearMap.toMatrix b b f).rank := by
  let e := b.baseChange ℂ
  have h : LinearMap.toMatrix e e (f.baseChange ℂ) = sea (LinearMap.toMatrix b b f) := by
    ext i j
    change _ = algebraMap _ _ (LinearMap.toMatrix b b f i j)
    simp [e,LinearMap.toMatrix_apply, ← Algebra.algebraMap_eq_smul_one]
  rw [← h,Matrix.rank_eq_finrank_range_toLin _ e e,Matrix.toLin_toMatrix,
    Matrix.rank_eq_finrank_range_toLin _ b b,Matrix.toLin_toMatrix]
  have hc : f.baseChange ℂ =
      f.range.subtype.baseChange ℂ ∘ₗ f.rangeRestrict.baseChange ℂ := by
    rw [← LinearMap.baseChange_comp]; rfl
  rw [hc,LinearMap.range_comp_of_range_eq_top,LinearMap.finrank_range_of_inj,
    Module.finrank_baseChange]
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)
  · exact LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective _
      (LinearMap.range_eq_top.mp f.range_rangeRestrict))

lemma sea_rank (a : Mat I ℚ_[p]) : (sea a).rank = a.rank := by
  let b := Pi.basisFun ℚ_[p] I
  obtain ⟨f,rfl⟩ := (LinearMap.toMatrix b b).surjective a
  exact linear_rank b f

def vf (n : Needle p (forget X) I) : End X →+* Mat I (B.R.F p) :=
  n.encode.comp ((SWallet.free B).mapEndRingHom X)

def veil (B : Basin) : Mat I ℚ_[p] →+* Mat I (B.R.F p) :=
  (algebraMap _ _).mapMatrix

variable (d : Datum B)

scoped instance paneQQ {P : Probe} [P.Saturated] (Z : FlagBan ℂ P) :
    Algebra ℚ (End Z) := Algebra.compHom _ (algebraMap ℚ ℂ)

abbrev raise : End X →ₐ[ℚ] Pane d X := ((turns d).mapEndRingHom X).toRatAlgHom

lemma glaze_raise (f : End X) :
    glaze (raise d f) = 2 * Lat.Hom.rank ((watch B).map f.coeHom) := by
  change (Ban.rk (Ban.Hom.complex (((turn d ⋙ FlagBan.U _ _).map f.coeHom)))).toReal = _
  rw [turn_U, Ban.rk_complex, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  congr 1
  exact Ban.rk_toReal_eq_dim_image ((watch B).obj X).finite _

lemma watch_rank (n : Needle p (forget X) I) (f : End X) (m : Mat I ℚ_[p])
    (h : vf n f = veil B m) :
    Lat.Hom.rank ((watch B).map f.coeHom) = ((sea m).rank : ℝ) := by
  rw [sea_rank]
  exact n.rank _ _ ((n.reads_iff ..).mpr h)

variable {A : Type*} [Ring A] [Algebra ℚ A]

abbrev view (r : A →ₐ[ℚ] End X) : A →ₐ[ℚ] Pane d X := (raise d).comp r
abbrev proofprint (s : A →ₐ[ℚ] Mat I ℚ_[p]) : A →ₐ[ℚ] Mat I ℂ :=
  sea.toRatAlgHom.comp s

/-- Ordinary and arithmetic models agree in tower basis. -/
def Linked (n : Needle p (forget X) I) (r : A →ₐ[ℚ] End X) (s : A →ₐ[ℚ] Mat I ℚ_[p]) : Prop :=
  ∀ x, vf n (r x) = veil B (s x)

omit [Algebra ℚ_[p] ℂ] in
lemma Linked.read {n : Needle p (forget X) I} {r : A →ₐ[ℚ] End X} {s}
    (h : Linked n r s) (x) :
    n.Reads ((SWallet.free B).map (r x).coeHom) (s x) :=
  (n.reads_iff ..).mpr (h x)

variable {f g : K × ℚ →ₐ[ℚ] End X} {r s : K × ℚ →ₐ[ℚ] Mat I ℚ_[p]}
variable {n : Needle p (forget X) I}

lemma agreement (hf : Linked n f r) (hg : Linked n g s)
    (hc : ∀ x y, Commute (f x) (g y)) (hm : ∀ x y, Commute (r x) (s y)) :
    ((∑ i, glaze (ringlet (view d f) i * ringlet (view d g) i) : ℝ) : ℂ) =
      2 * ∑ i, Matrix.trace (ringlet (proofprint r) i * ringlet (proofprint s) i) := by
  have o := ringlet_pairs (view d f) (view d g) (fun x y => (hc x y).map (raise d))
  have o' := ringlet_pairs (proofprint r) (proofprint s) (fun x y => (hm x y).map sea)
  rw [← (weight_glaze (turns_finite ..)).sum o, ← Matrix.trace_sum,
    Mask.trace_proj o'.isIdempotentElem_sum, ← overlap_spec, ← overlap_spec]
  have a : overlap (view d f) (view d g) = raise d (overlap f g) := by
    unfold overlap; simp only [map_sum, map_mul]; rfl
  have b : overlap (proofprint r) (proofprint s) = sea (overlap r s) := by
    unfold overlap; simp only [map_sum, map_mul]; rfl
  have c : vf n (overlap f g) = veil B (overlap r s) := by
    simp only [overlap, map_sum, map_mul, hf _, hg _]
  rw [a, b, glaze_raise, watch_rank _ _ _ c]
  push_cast
  rfl

variable (r) in
/-- Ordinary channel trace m (rank). -/
def Uniform (m : ℝ) := ∀ i, Matrix.trace (ringlet (proofprint r) i) = (m : ℂ)

lemma agreement_solo (hf : Linked n f r) {m : ℝ} (hm : Uniform r m) :
    ∑ i, glaze (ringlet (view d f) i) = 2 * (Fintype.card (E K) * m) := by
  have h := agreement d hf hf (fun x y => (Commute.all x y).map _)
    (fun x y => (Commute.all x y).map _)
  simp_rw [((ringlets _).idem _).eq, hm _, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact_mod_cast h

/-- An occurrence. -/
structure Voter (B : Basin) {p : Nat.Primes} {I : Type} [Fintype I] [DecidableEq I]
    {K : Type} [Field K] [NumberField K] (r : K × ℚ →ₐ[ℚ] Mat I ℚ_[p]) where
  X : SWallet B
  n : Needle p (forget X) I
  f : K × ℚ →ₐ[ℚ] End X
  linked : Linked n f r
  U : Set ℝ
  here : n.Local U

abbrev Voter.vote (a : Voter B r) (i : E K) := ringlet (view d a.f) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket
