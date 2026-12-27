module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.SkyAlg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.OrbitCost
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.Connected

/-! Three-wire trick for tangency. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Matrix

section Costs
open scoped Matrix.Norms.Operator Topology
open Filter

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem path_to_unit (g : Matrix α α ℂ) (h : IsUnit g) :
    ∃ s, IsPreconnected s ∧ (∀ x ∈ s, IsUnit x) ∧ 1 ∈ s ∧ g ∈ s := by
  let f := fun z : ℂ => 1 - z • (1-g)
  let t := {z | IsUnit (f z)}
  have hbad : tᶜ.Finite := by
    refine ((1-g).finite_spectrum.preimage inv_injective.injOn).subset ?_
    intro z hz
    change ¬ IsUnit (f z) at hz
    have hn : z ≠ 0 := by intro h; simp [f,h] at hz
    apply spectrum.mem_iff.mpr
    intro hu
    have hh := ((isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ _)).mul hu
    rw [← Algebra.smul_def,smul_sub,Algebra.algebraMap_eq_smul_one,smul_inv_smul₀ hn] at hh
    exact hz hh
  have ht : IsPreconnected t :=
    compl_compl t ▸ (hbad.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  exact ⟨f '' t, ht.image f (by unfold f; fun_prop), by rintro _ ⟨_,hx,rfl⟩; exact hx,
    ⟨0,by simp [t,f],by simp [f]⟩,
    ⟨1,by simpa [t,f] using h,by simp [f]⟩⟩

/-- Global (not uniform in g) elementary displacement control. -/
theorem elementary_bound (g : Matrix α α ℂ) (h : IsUnit g) :
    ∃ C : ℝ, ∀ c B, ElementaryCost c B → c g ≤ C * B := by
  let p (x : Matrix α α ℂ) := ∃ C : ℝ, ∀ c B, ElementaryCost c B → c x ≤ C * B
  have localp : ∀ᶠ x in 𝓝 1, p x := by
    filter_upwards [elementary_bound_eventually ℂ α] with x hx
    refine ⟨2 * (Fintype.card α : ℝ)^2 * ‖x-1‖, fun c B hc => ?_⟩
    exact (hx.2 c B hc).trans_eq (by ring)
  have step (x y : Matrix α α ℂ) (hx : IsUnit x) (hy : IsUnit y)
      (hs : p (x⁻¹*y)) (hp : p x) : p y := by
    obtain ⟨D,hD⟩ := hs
    obtain ⟨C,hC⟩ := hp
    refine ⟨C+D,fun c B hc => ?_⟩
    have he := hc.mul _ _ hx ((SqMat.inv hx).mul hy)
    rw [← mul_assoc,SqMat.mul_inv hx,one_mul] at he
    rw [add_mul]
    exact he.trans (add_le_add (hC c B hc) (hD c B hc))
  obtain ⟨s,hs,hu,h1,hg⟩ := path_to_unit g h
  refine (hs.induction₂ (fun x y => p x ↔ p y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) h1 hg).mp localp.self_of_nhds
  intro x hx
  have hi := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (SqMat.det (hu x hx)))
  have hxy : Tendsto (fun y => x⁻¹*y) (𝓝[s] x) (𝓝 1) := by
    rw [← SqMat.inv_mul (hu x hx)]
    exact tendsto_const_nhds.mul continuousWithinAt_id
  have hyx : Tendsto (fun y => y⁻¹*x) (𝓝[s] x) (𝓝 1) := by
    simpa [SqMat.inv_mul (hu x hx)] using hi.continuousWithinAt.tendsto.mul
      (tendsto_const_nhds (x:=x))
  filter_upwards [self_mem_nhdsWithin,hxy.eventually localp,hyx.eventually localp] with y hy hxy hyx
  exact ⟨step x y (hu x hx) (hu y hy) hxy,step y x (hu y hy) (hu x hx) hyx⟩

end Costs

namespace Triad

open Twin Boost
open Complex (I)

abbrev Q := P ⊕ Fin 2

@[expose] def left (f : Matrix P P ℝ) : Matrix Q Q ℝ := blockSum f 1

@[expose] def right (f : Matrix P P ℝ) : Matrix Q Q ℝ :=
  reindex (Equiv.sumAssoc ..).symm (Equiv.sumAssoc ..).symm (blockSum 1 f)

@[expose] def swap : Q ≃ Q where
  toFun := Sum.elim (Sum.elim Sum.inr (fun i => .inl (.inr i))) (fun i => .inl (.inl i))
  invFun := Sum.elim (Sum.elim Sum.inr (fun i => .inl (.inr i))) (fun i => .inl (.inl i))
  left_inv := by rintro ((_|_)|_) <;> rfl
  right_inv := by rintro ((_|_)|_) <;> rfl

@[expose] def S : Matrix Q Q ℝ := (1 : Matrix Q Q ℝ).submatrix swap.symm id

private def tr : Q ≃ Fin 3 × Fin 2 where
  toFun := Sum.elim (Sum.elim (Prod.mk 0) (Prod.mk 1)) (Prod.mk 2)
  invFun z := ![Sum.inl (Sum.inl z.2), Sum.inl (Sum.inr z.2), Sum.inr z.2] z.1
  left_inv := by rintro ((_|_)|_) <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

private abbrev Three := Matrix (Fin 3) (Fin 3) ℂ

private def real (A : Three) : Matrix Q Q ℝ := (rMat A).submatrix tr tr

private theorem real_mul (A B : Three) : real (A*B) = real A * real B := by
  simp only [real,rMat_mul,submatrix_mul_equiv]

private def first (g : Two) : Three :=
  !![g 0 0,g 0 1,0; g 1 0,g 1 1,0; 0,0,1]

private def last (g : Two) : Three :=
  !![1,0,0; 0,g 0 0,g 0 1; 0,g 1 0,g 1 1]

private def flip : Three := !![0,0,1; 0,1,0; 1,0,0]

private theorem p0 (i j : Fin 2) : rMul 0 i j = 0 := by simp
private theorem p1 (i j : Fin 2) : rMul 1 i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by simp

private theorem real_first (g : Two) : real (first g) = left (mat g) := by
  ext ((i|i)|i) ((j|j)|j)
  exacts [rfl,rfl,p0 i j,rfl,rfl,p0 i j,p0 i j,p0 i j,p1 i j]

private theorem real_last (g : Two) : real (last g) = right (mat g) := by
  ext ((i|i)|i) ((j|j)|j)
  exacts [p1 i j,p0 i j,p0 i j,p0 i j,rfl,rfl,p0 i j,rfl,rfl]

private theorem real_flip : real flip = S := by
  ext ((i|i)|i) ((j|j)|j) <;> simp [S,swap,one_apply]
  exacts [p0 i j,p0 i j,p1 i j,p0 i j,p1 i j,p0 i j,p1 i j,p0 i j,p0 i j]

private def c : Two := !![-2,-I; -3*I,2]
private def d : Two := !![1,-1-I; -1+I,3]
private def d' : Two := !![3,1+I; 1-I,1]

private theorem cc : c*c=1 := by
  simp [c,one_fin_two]
  norm_num [Complex.ext_iff]
private theorem dd : d'*d=1 := by
  simp [d',d,one_fin_two]
  norm_num [Complex.ext_iff]

private def b : Three := !![1,-1-I,0; 2*I,3-3*I,I;1+I,-3*I,1+I]

private theorem prod : last (m (1-I) I) * first d = b := by
  simp [last,first,d,m,b]
  norm_num [Complex.ext_iff]

private theorem link : first c * b = b * flip := by
  simp [first,c,b,flip]
  norm_num [Complex.ext_iff]

private theorem two : (2:ℂ) ∈ gauss := natCast_mem gauss 2
private theorem three : (3:ℂ) ∈ gauss := natCast_mem gauss 3

private theorem gauss_c (i j) : c i j ∈ gauss := by
  fin_cases i <;> fin_cases j
  exacts [gauss.neg_mem two,gauss.neg_mem gauss_I,
    gauss.mul_mem (gauss.neg_mem three) gauss_I,two]

private theorem gauss_d (i j) : d i j ∈ gauss := by
  fin_cases i <;> fin_cases j
  exacts [gauss.one_mem,gauss.sub_mem (gauss.neg_mem gauss.one_mem) gauss_I,
    gauss.add_mem (gauss.neg_mem gauss.one_mem) gauss_I,three]

private theorem gauss_d' (i j) : d' i j ∈ gauss := by
  fin_cases i <;> fin_cases j
  exacts [three,gauss.add_mem gauss.one_mem gauss_I,gauss.sub_mem gauss.one_mem gauss_I,gauss.one_mem]

private theorem trans {g f : Two} (h : f*g=1) :
    ∃ p : Two, IsUnit p ∧ lab p = mat g := by
  refine ⟨fᵀ, SqMat.unit_left (v:=gᵀ) (by rw [← transpose_mul,h,transpose_one]), ?_⟩
  rw [lab_mat,inv_eq_left_inv (show gᵀ * fᵀ=1 by rw [← transpose_mul,h,transpose_one]),
    transpose_transpose]

@[expose] def γ := lab (rep (shrunk parabolic))

theorem trick :
    ∃ p q : Two, IsUnit p ∧ IsUnit q ∧ GridIso (lab p) 0 0 ∧ GridIso (lab q) 0 0 ∧
      left (lab p) * (right γ * left (lab q)) = (right γ * left (lab q)) * S := by
  obtain ⟨p,hp,ep⟩ := trans cc
  obtain ⟨q,hq,eq⟩ := trans dd
  refine ⟨p,q,hp,hq,?_⟩
  rw [ep,eq]
  refine ⟨iso_mat gauss_c gauss_c cc,iso_mat gauss_d gauss_d' dd,?_⟩
  rw [γ,lab,parabolic_labels,← mat,← real_first,← real_last,← real_first,← real_flip,
    ← real_mul (last _),prod,← real_mul,← real_mul,link]

theorem iso_left {f : Matrix P P ℝ} (hf : GridIso f 0 0) :
    GridIso (left f) 0 0 := .block hf (.one _)

theorem iso_right {f : Matrix P P ℝ} (hf : GridIso f 0 0) :
    GridIso (right f) 0 0 := .reindex _ (.block (.one _) hf)

end Triad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
