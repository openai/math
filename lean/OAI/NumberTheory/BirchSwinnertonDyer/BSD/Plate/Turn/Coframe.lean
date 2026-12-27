module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn.Bidegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complex coframes

A coframe is a complex coordinate system (on the tangent space). For
finite index `ι` this is equivalent to being a basis of the blue
covectors. See `Coframe.covBasis` and `Coframe.frame`: corresponding
bases of the space of all complex covectors, and of the real space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn

open Complex Module Blade
open scoped ComplexConjugate

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (J : Turn E) (K : Turn F) {l m : Cov E}
variable {ι : Type} {z : ι → Cov E}

/-- Complex coordinates (typically with `ι` finite). -/
structure Coframe (J : Turn E) (z : ι → Cov E) : Prop where
  blue (i) : J.Blue (z i)
  bijective : Function.Bijective (LinearMap.pi z)

variable {J K}

lemma blue_iff_pi : (∀ i, J.Blue (z i)) ↔ J.Respects (std _) (LinearMap.pi z) :=
  ⟨fun h x => funext fun i => h i x, fun h i x => congrFun (h x) i⟩

lemma coframe_of_equiv {e : E ≃ₗ[ℝ] (ι → ℂ)} (h : J.Respects (std _) e.toLinearMap) :
    J.Coframe (fun i => (LinearMap.proj i).comp e.toLinearMap) :=
  ⟨blue_iff_pi.mpr h,e.bijective⟩

lemma coframe_pi (ι : Type) : (std (ι → ℂ)).Coframe (fun i => LinearMap.proj i) :=
  ⟨fun _ _ => rfl,Function.bijective_id⟩

lemma exists_coframe (J : Turn E) [FiniteDimensional ℝ E] :
    ∃ z : Fin (finrank ℝ E / 2) → Cov E, J.Coframe z := by
  obtain ⟨_,h⟩ := J.exists_coords
  exact ⟨_,coframe_of_equiv h⟩

namespace Coframe
variable (h : J.Coframe z)
include h

lemma comp {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (hb : Function.Bijective f) :
    K.Coframe (fun i => (z i).comp f) :=
  ⟨fun i => (h.blue i).comp hf, h.bijective.comp hb⟩

/-- Complex coordinate isomorphism. -/
def equiv : E ≃ₗ[ℝ] (ι → ℂ) := LinearEquiv.ofBijective _ h.bijective

lemma respects : J.Respects (std _) h.equiv.toLinearMap := blue_iff_pi.mp h.blue

@[simp] lemma equiv_apply (x i) : h.equiv x i = z i x := rfl

lemma ext_elem {x y} (e : ∀ i, z i x = z i y) : x = y :=
  h.equiv.injective (funext e)

/-- Dual complex frame. -/
def vec (i : ι) : E := by
  classical
  exact h.equiv.symm (fun j => if i = j then 1 else 0)

@[simp] lemma apply_vec [DecidableEq ι] (i j) :
    z i (h.vec j) = if j = i then 1 else 0 := by
  rw [← h.equiv_apply,vec,LinearEquiv.apply_symm_apply]
  split_ifs <;> rfl

lemma bar : (-J).Coframe (fun i => barCov (z i)) := by
  have hc : Function.Bijective (fun x : ι → ℂ => fun i => conj (x i)) :=
    Function.Involutive.bijective (by intro x; funext i; exact starRingEnd_self_apply _)
  exact ⟨fun i => (h.blue i).bar.flip,hc.comp h.bijective⟩

lemma bar_vec (i) : h.bar.vec i = h.vec i := by
  classical
  refine h.bar.ext_elem (fun j => ?_)
  rw [h.bar.apply_vec,barCov_apply,h.apply_vec]
  split <;> simp

variable [Finite ι]

lemma finite : FiniteDimensional ℝ E := Module.Finite.equiv h.equiv.symm

lemma finrank_eq : finrank ℝ E = 2 * Nat.card ι := by
  cases nonempty_fintype ι
  rw [h.equiv.finrank_eq,finrank_pi_fintype]; simp [Nat.card_eq_fintype_card,mul_comm]

lemma finrank_div : finrank ℝ E / 2 = Nat.card ι := by rw [h.finrank_eq]; omega

end Coframe

lemma exists_basis_of_dual [Finite ι]
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (dim : finrank k V = Nat.card ι) (v : ι → V) (w : ι → V →ₗ[k] k)
    (dual : ∀ [DecidableEq ι] (i j : ι), w i (v j) = if i = j then 1 else 0) :
    ∃ b : Basis ι k V, ∀ i, b i = v i ∧ b.coord i = w i := by
  classical
  cases nonempty_fintype ι
  have hv : LinearIndependent k v := by
    refine Fintype.linearIndependent_iff.mpr (fun c e i => ?_)
    simpa [dual] using congrArg (w i) e
  let b := Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' (by rw [dim,Nat.card_eq_fintype_card])).ge
  have hb (i) : b i = v i := by simp [b]
  refine ⟨b,fun i => ⟨hb i,b.ext (fun j => ?_)⟩⟩
  rw [Basis.coord_apply,b.repr_self,Finsupp.single_apply,hb,dual]
  simp [eq_comm]

namespace Coframe
variable [Finite ι] (h : J.Coframe z)
include h

lemma exists_frame : ∃ b : Basis (ι ⊕ ι) ℝ E, ∀ i,
    b i = Sum.elim h.vec (fun j => J.i (h.vec j)) i ∧
    b.coord i = Sum.elim (fun j => reLm.comp (z j)) (fun j => imLm.comp (z j)) i := by
  have := h.finite
  apply exists_basis_of_dual (by rw [h.finrank_eq,Nat.card_sum,two_mul])
  intro _ i j
  classical
  cases i <;> cases j <;> simp [h.blue _ _,eq_comm]
  all_goals split_ifs <;> simp

/-- Real basis dual to real/imaginary parts. -/
def frame : Basis (ι ⊕ ι) ℝ E := h.exists_frame.choose

@[simp] lemma frame_inl (i) : h.frame (.inl i) = h.vec i :=
  (h.exists_frame.choose_spec _).1
@[simp] lemma frame_inr (i) : h.frame (.inr i) = J.i (h.vec i) :=
  (h.exists_frame.choose_spec _).1

lemma frame_repr_inl (x i) : h.frame.repr x (.inl i) = (z i x).re :=
  LinearMap.congr_fun (h.exists_frame.choose_spec _).2 x

lemma frame_repr_inr (x i) : h.frame.repr x (.inr i) = (z i x).im :=
  LinearMap.congr_fun (h.exists_frame.choose_spec _).2 x

lemma exists_covBasis : ∃ b : Basis (ι ⊕ ι) ℂ (Cov E), ∀ i,
    b i = Sum.elim z (fun j => barCov (z j)) i ∧
    b.coord i = Sum.elim (fun j => J.plus (h.vec j)) (fun j => J.minus (h.vec j)) i := by
  have := h.finite
  apply exists_basis_of_dual (by rw [finrank_cov,h.finrank_eq,Nat.card_sum,two_mul])
  intro _ i j
  classical
  cases i <;> cases j <;> simp [(h.blue _).blue, (h.blue _).red,
    (h.blue _).bar.blue, (h.blue _).bar.red]

/-- Basis of complex covectors by the frame and its conjugate. -/
def covBasis : Basis (ι ⊕ ι) ℂ (Cov E) := h.exists_covBasis.choose

lemma covBasis_apply (i) : h.covBasis i = Sum.elim z (fun j => barCov (z j)) i :=
  (h.exists_covBasis.choose_spec _).1

@[simp] lemma covBasis_inl (i) : h.covBasis (.inl i) = z i := h.covBasis_apply _
@[simp] lemma covBasis_inr (i) : h.covBasis (.inr i) = barCov (z i) := h.covBasis_apply _

lemma coord_inl (i) : h.covBasis.coord (.inl i) = J.plus (h.vec i) :=
  (h.exists_covBasis.choose_spec _).2

lemma coord_inr (i) : h.covBasis.coord (.inr i) = J.minus (h.vec i) :=
  (h.exists_covBasis.choose_spec _).2

lemma repr_inl (l i) : h.covBasis.repr l (.inl i) = J.blue l (h.vec i) :=
  LinearMap.congr_fun (h.coord_inl _) _

lemma repr_inr (l i) : h.covBasis.repr l (.inr i) = J.red l (h.vec i) :=
  LinearMap.congr_fun (h.coord_inr _) _

lemma linearIndependent : LinearIndependent ℂ z := by
  rw [show z = h.covBasis ∘ Sum.inl from funext fun _ => (h.covBasis_inl _).symm]
  exact h.covBasis.linearIndependent.comp _ Sum.inl_injective

end Coframe

namespace Coframe
variable [Fintype ι] (h : J.Coframe z)
include h

lemma sum_blue (hl : J.Blue l) : ∑ i, l (h.vec i) • z i = l := by
  simpa [-Basis.sum_repr,Fintype.sum_sum_type,h.repr_inl,h.repr_inr,hl.blue,hl.red]
    using h.covBasis.sum_repr l

lemma sum_red (hl : J.Red l) : ∑ i, l (h.vec i) • barCov (z i) = l := by
  simpa only [h.bar_vec] using h.bar.sum_blue hl.flip

lemma sum_act (x) : ∑ i, J.act (z i x) (h.vec i) = x := by
  simpa [-Basis.sum_repr,Fintype.sum_sum_type,h.frame_repr_inl,h.frame_repr_inr,act_formula,Finset.sum_add_distrib]
    using h.frame.sum_repr x

end Coframe

open Submodule

lemma span_z_le (hz : ∀ i, J.Blue (z i)) : span ℂ (Set.range z) ≤ J.blues :=
  span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hz i)

lemma Coframe.span [Finite ι] (h : J.Coframe z) : span ℂ (Set.range z) = J.blues := by
  cases nonempty_fintype ι
  refine le_antisymm (span_z_le h.blue) (fun l hl => ?_)
  rw [← h.sum_blue hl]
  exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (subset_span ⟨i,rfl⟩))

lemma finrank_blues (J : Turn E) [FiniteDimensional ℝ E] :
    finrank ℂ J.blues = finrank ℝ E / 2 := by
  obtain ⟨z,h⟩ := J.exists_coframe
  rw [← h.span,finrank_span_eq_card h.linearIndependent,Fintype.card_fin]

section Criterion
variable [FiniteDimensional ℝ E] [Finite ι]

lemma coframe_of_ext (hz : ∀ i, J.Blue (z i)) (dim : finrank ℝ E / 2 = Nat.card ι)
    (ext : ∀ x y, (∀ i, z i x = z i y) → x = y) : J.Coframe z := by
  cases nonempty_fintype ι
  have inj : Function.Injective (LinearMap.pi z) := fun _ _ h => ext _ _ (congrFun h)
  refine ⟨hz,inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  rw [finrank_pi_fintype]
  simpa [mul_comm,dim,Nat.card_eq_fintype_card] using J.twice.symm

lemma coframe_iff_span : J.Coframe z ↔ LinearIndependent ℂ z ∧ span ℂ (Set.range z) = J.blues := by
  refine ⟨fun h => ⟨h.linearIndependent,h.span⟩,?_⟩
  rintro ⟨hi,hs⟩
  cases nonempty_fintype ι
  apply coframe_of_ext
  · intro i
    rw [← mem_blues,← hs]
    exact subset_span ⟨i,rfl⟩
  · rw [← J.finrank_blues, ← hs,finrank_span_eq_card hi,Nat.card_eq_fintype_card]
  · intro x y h
    have le : J.blues ≤ LinearMap.ker (Blade.vec x - Blade.vec y) := by
      rw [← hs,span_le]
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i))
    obtain ⟨w,hw⟩ := J.exists_coframe
    exact hw.ext_elem fun i => sub_eq_zero.mp (LinearMap.mem_ker.mp (le (hw.blue i)))

lemma coframe_of_linearIndependent (hz : ∀ i, J.Blue (z i))
    (dim : finrank ℝ E / 2 = Nat.card ι) (hi : LinearIndependent ℂ z) : J.Coframe z := by
  cases nonempty_fintype ι
  refine coframe_iff_span.mpr ⟨hi,Submodule.eq_of_le_of_finrank_eq (span_z_le hz) ?_⟩
  rw [finrank_span_eq_card hi,J.finrank_blues,dim,Nat.card_eq_fintype_card]

lemma coframe_iff_basis (hz : ∀ i, J.Blue (z i)) :
    J.Coframe z ↔ ∃ b : Basis (ι ⊕ ι) ℂ (Cov E), ∀ i, b i = Sum.elim z (fun j => barCov (z j)) i := by
  refine ⟨fun h => ⟨_,h.covBasis_apply⟩,?_⟩
  rintro ⟨b,h⟩
  cases nonempty_fintype ι
  refine coframe_of_linearIndependent hz ?_ ?_
  · rw [← finrank_cov,finrank_eq_card_basis b,Fintype.card_sum,Nat.card_eq_fintype_card]; omega
  · rw [show z = b ∘ Sum.inl from funext fun i => (h (.inl i)).symm]
    exact b.linearIndependent.comp _ Sum.inl_injective

end Criterion

/-! ### Standard complex vector space -/

section Standard
variable [Module ℂ E] [IsScalarTower ℝ ℂ E] [Finite ι]

lemma coframe_basis (b : Basis ι ℂ E) :
    (std E).Coframe (fun i => (b.coord i).restrictScalars ℝ) :=
  ⟨fun _ => blue_std _,b.equivFun.bijective⟩

lemma coframe_basis_vec (b : Basis ι ℂ E) (i) : (coframe_basis b).vec i = b i := by
  classical
  refine (coframe_basis b).ext_elem fun j => ?_
  rw [(coframe_basis b).apply_vec]
  change _ = b.coord j (b i)
  rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

lemma Coframe.exists_basis (h : (std E).Coframe z) :
    ∃ b : Basis ι ℂ E, z = fun i => (b.coord i).restrictScalars ℝ := by
  obtain ⟨f,hf⟩ := respects_std_iff.mp h.respects
  have hb : Function.Bijective f := by
    change Function.Bijective (f.restrictScalars ℝ)
    rw [← hf]; exact h.bijective
  let e := LinearEquiv.ofBijective f hb
  refine ⟨Basis.ofEquivFun e,funext fun i => LinearMap.ext fun x => ?_⟩
  rw [← h.equiv_apply]
  change h.equiv.toLinearMap x i = (Basis.ofEquivFun e).repr x i
  rw [hf, Basis.ofEquivFun_repr_apply]
  rfl

end Standard

lemma Coframe.prod {κ : Type} {w : κ → Cov F} (hz : J.Coframe z) (hw : K.Coframe w) :
    (J.prod K).Coframe (Sum.elim
      (fun i => (z i).comp (LinearMap.fst ℝ E F))
      (fun i => (w i).comp (LinearMap.snd ℝ E F))) := by
  refine ⟨?_,fun x y h => ?_,?_⟩
  · rintro (i|i)
    · exact (hz.blue i).comp (respects_fst J K)
    · exact (hw.blue i).comp (respects_snd J K)
  · exact Prod.ext (hz.ext_elem fun i => congrFun h (.inl i)) (hw.ext_elem fun i => congrFun h (.inr i))
  · intro v
    obtain ⟨x,hx⟩ := hz.bijective.2 (v ∘ Sum.inl)
    obtain ⟨y,hy⟩ := hw.bijective.2 (v ∘ Sum.inr)
    refine ⟨(x,y),funext ?_⟩
    rintro (i|i)
    · exact congrFun hx i
    · exact congrFun hy i

lemma Coframe.comp_vec (h : J.Coframe z) {f : F →ₗ[ℝ] E} (hf : K.Respects J f)
    (hb : Function.Bijective f) (i) : f ((h.comp hf hb).vec i) = h.vec i := by
  classical
  exact h.ext_elem fun _ => ((h.comp hf hb).apply_vec ..).trans (h.apply_vec ..).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn
