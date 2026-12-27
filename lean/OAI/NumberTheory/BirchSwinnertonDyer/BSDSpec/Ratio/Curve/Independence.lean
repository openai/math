module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Witness
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Period independence

Apply the witness theorem for elliptic period ratios and the scalar
orbit for absolute periods.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve

open Abelian NumberField
open BSD.P5.Ratio BSD.Common

variable {K : Type} [Field K] (A : Curve K)

/-! ## Ratios -/

private def ec : EC K := ⟨A.toAV,A.dim_eq_one⟩

private lemma periodAt (σ : K →+* ℂ) {z} (hz : z ∈ (A.bc σ).grid) :
    PeriodAt A.ec A.b σ z := by
  have h : (A.bc σ).vec z ∈ (A.bc σ).toGS.lattice := hz
  rw [vec_eq, bc_b] at h
  exact h

private lemma axes (w : RealPlace K) :
    ∃ (σ : K →+* ℂ) (u : ℝ), (starRingEnd ℂ).comp σ = σ ∧ u ≠ 0 ∧
      (u : ℂ) ∈ (A.bc σ).grid ∧
      (u : ℂ) * CShape A w * Complex.I ∈ (A.bc σ).grid := by
  let R := A.realFiber w
  refine ⟨(algebraMap ℝ ℂ).comp (realMap w), R.width,
    RingHom.ext (fun _ => Complex.conj_ofReal _), R.width_pos.ne', ?_⟩
  rw [← bc_bc]
  refine ⟨R.width_complex, ?_⟩
  change (_ : ℂ) * (R.slope : ℂ) * Complex.I ∈ _
  rw [← Complex.ofReal_mul,width_slope]
  exact R.rise_mem

variable [NumberField K]

private lemma witness (w : RealPlace K) : RatioWitness (A.shape w) := by
  obtain ⟨_, _, h, ne, p, p'⟩ := A.axes w
  exact ⟨K, inferInstance, inferInstance, _, _, _, _, h, ne, A.periodAt _ p, A.periodAt _ p'⟩

private lemma independent {ι : Type} [Finite ι] (w : ι → RealPlace K)
    (hn : ∀ _ : ι, ¬CM A.spec) (hd : Pairwise fun i j => ¬A.rel (w i) (w j)) :
    AlgebraicIndependent ℚ (fun i => A.shape (w i)) := by
  have irr {x} (h : ¬IsRat x) : Irrational x := by
    rintro ⟨q,hq⟩
    exact h ⟨q,hq.symm⟩
  refine AI _ (fun i => A.witness _) ?_ ?_ ?_
  · exact fun i => irr ((A.cm_shape _).not.mp (hn i))
  · exact fun _ _ h => irr (fun hr => hd h ((A.rel_iff ..).mpr (.inr hr)))
  · exact fun _ _ h => irr (fun hr => hd h ((A.rel_iff ..).mpr (.inl hr)))

private lemma cast_ai {ι : Type} (f : ι → ℝ) (h : AlgebraicIndependent ℚ f) :
    AlgebraicIndependent Qbar (fun i => (f i : ℂ)) := by
  let g := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have e : (fun i => (f i : ℂ)) = g ∘ f := rfl
  rw [e]
  exact (h.map' g.injective).algebraicClosure

public lemma rep_independent {S : Set (RealPlace K)} (h : Representatives A.spec S) :
    AlgebraicIndependent Qbar (fun u : S => CShape A u) := by
  have H := A.independent (fun u : S => u.val) (A.rep_noncm h) (fun u w => A.rep_distinct h u w)
  exact cast_ai _ H

private lemma alg_scaled {x y : ℝ} (hx : IsAlgebraic ℚ x) (hy : Scaled ℚ y x) :
    IsAlgebraic ℚ y := by
  obtain ⟨r,_,rfl⟩ := Scaled.rat_iff.mp hy
  apply IsAlgebraic.mul _ hx
  exact isAlgebraic_ratCast ..

public lemma cm (w : RealPlace K) (b : (real A.spec w).LieBasis 1) (s : ℝ) (hs : Frame b s) :
    (CM A.spec ↔ IsRat (s ^ 2)) ∧ (CM A.spec ↔ IsAlgebraic ℚ s) := by
  have h : Scaled ℚ s (A.shape w) := (A.realFiber w).slope_of_frame hs
  constructor
  · rw [A.cm_shape w]
    exact ⟨fun ha => ha.of_scaled (h.pow 2), fun ha => ha.of_scaled (h.symm.pow 2)⟩
  refine ⟨fun hc => alg_scaled (A.cm_algebraic w hc) h, fun ha => ?_⟩
  by_contra hc
  have i := A.independent (fun _ : Unit => w) (fun _ => hc)
    (fun _ _ e => (e (Subsingleton.elim ..)).elim)
  exact i.transcendental () (alg_scaled ha h.symm)

/-! ## Weight separates the base value from the ratios -/

open IntermediateField in
public lemma transcendence : Transcendental (relatives A.spec) (v A.spec : ℂ) := by
  obtain ⟨_⟩ := BSD.Places.nonempty K
  obtain ⟨k, le, hr, ht⟩ := restored A.toAV (by rw [A.dim_eq_one]; decide)
  let L : IntermediateField Qbar ℂ := extendScalars le
  have incl (w : RealPlace K) : CShape A w ∈ L := by
    obtain ⟨σ, u, _, ne, h, h'⟩ := A.axes w
    let x := (A.bc σ).vec u
    have hx : x ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr (by exact_mod_cast ne)
    have hz : (CShape A w * Complex.I) • x ∈ (A.bc σ).toGS.lattice := by
      unfold x
      rw [← map_smul, smul_eq_mul, mul_comm _ (u : ℂ), ← mul_assoc]
      exact h'
    have hi : Complex.I ∈ k :=
      le (mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic)
    change _ ∈ k
    simpa using k.div_mem (hr σ x _ hx h hz) hi
  have le : relatives A.spec ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact (A.relative_scaled x).mem L
      (prod_mem fun w _ => pow_mem (incl w) _)
  have h : Transcendental (relatives A.spec) (A.toAV.period : ℂ) :=
    fun h => ht (IsAlgebraic.tower_top_of_subalgebra_le (show
      (relatives A.spec).toSubalgebra ≤ L.toSubalgebra from le) h)
  intro he
  obtain ⟨q, _, eq⟩ := Scaled.rat_iff.mp A.v_scaled.symm
  apply h
  rw [eq]
  push_cast
  exact (isAlgebraic_ratCast ..).mul he

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve
