module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass.Cube

/-!
# Diagonalizing joint tests, and computing their mass
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
open BSD.Common.Hodge

variable {p : Nat.Primes}

open Mass MvPolynomial

variable {ι J K : Type} [Fintype ι] [Fintype J] [DecidableEq J]
    {a : ι → Marker.Ori} {k : ℕ}

omit [Fintype ι] [DecidableEq J] in
private lemma matrix_bound {A : Matrix J J (Cp p)} (hA : ∀ i j, V 0 (A i j))
    {x} {s : ℝ} (hx : ∀ i, V s (x i)) (i) : V s (A.mulVec x i) := by
  exact V.sum fun j _ => by simpa using (hA i j).mul (hx j)

/-- Measure a lattice diagonal in the coordinates of matrix `A`. -/
private lemma matrix_mass
    {τ : J → (ι →₀ ℕ)} (h : Indexing a k τ)
    {A B : Matrix J J (Cp p)} (hinv : A*B=1) (hA : ∀ i j, V 0 (A i j)) (hB : ∀ i j, V 0 (B i j))
    {s : J → ℝ} (hs : ∀ i, 0 ≤ s i)
    {L : Mlat p ι}
    (hL : ∀ x, (∀ i, V 0 (x i)) →
      (buildBox τ x ∈ L ↔ ∀ i, V (s i) (A.mulVec x i))) (d) :
    mass a d k L =
      (∑ i, max ((k : ℝ)*d - s i) 0) / ((k : ℝ) * boxCount a k) := by
  refine mass_diag s (A.mulVecLin.comp (readBox p τ)) ?_ ?_ ?_
  · intro f hf r
    rw [h.read_floor hf]
    change (∀ i, V r (A.mulVec (readBox p τ f) i)) ↔ _
    refine ⟨fun hf => ?_, fun hf => matrix_bound hA hf⟩
    have he := matrix_bound hB hf
    rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hinv,Matrix.one_mulVec] at he
    exact he
  · intro f hf
    rw [mem_diag]
    exact (hL (readBox p τ f) (fun i => (valp_nonneg p).mpr (hf.1.2 (τ i)))).mp
      (by rw [h.build_read hf.1]; exact hf.2)
  · intro x hx
    have hx' : ∀ i, V (s i) (x i) := mem_diag.mp hx
    have hy := matrix_bound hB (fun i => (hx' i).mono (hs i))
    have eq : A.mulVec (B.mulVec x) = x := by rw [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec]
    refine ⟨_,⟨h.build_mem (fun i => (valp_nonneg p).mp (hy i)),
      (hL _ hy).mpr (by rw [eq]; exact hx')⟩,?_⟩
    rw [LinearMap.comp_apply,h.read_build]
    exact eq

variable [NormedField K] [IsUltrametricDist K]

/-- A finite family of tests can be diagonalized by an integral change of
coordinates over the embedded subfield, yielding both the exact lattice over K
and the truncated mass over Cp. -/
theorem gauss_diagonal (e : K →+* Cp p) (he : ∀ x, ‖e x‖ = ‖x‖)
    {N : Numbering ι J} (hN : N.Exact a k)
    {α : Type} [Finite α] (g : α → Gauss p ι) (c : α → ι → K)
    (hc : ∀ t i, ((g t).disc i).Near (e (c t i))) :
    ∃ (A B : Matrix J J K) (s : J → ℝ),
      A * B = 1 ∧ (∀ i j, ‖A i j‖ ≤ 1) ∧ (∀ i j, ‖B i j‖ ≤ 1) ∧
      (∀ i, 0 ≤ s i) ∧
      (∀ x, (∀ i, ‖x i‖ ≤ 1) →
        ((∀ t, (g t).Feasible a k N (c t) x) ↔
          ∀ i, ↑(s i) ≤ valp p (A.mulVec x i))) ∧
      ∀ d, mass a d k (gaussLat g k) =
        (∑ i, max ((k : ℝ) * d - s i) 0) / ((k : ℝ) * boxCount a k) := by
  let := Fintype.ofFinite α
  let w (tj : α × J) := k*(g tj.1).price a - (g tj.1).weight N tj.2
  let b (tj : α × J) := N.read (g tj.1).rev (c tj.1) tj.2
  obtain ⟨A,B,s,hinv,hA,hB,hs,H⟩ := diagonal e w b
  have ev (x) : valp p (e x) = valp p x := by
    change negLogNorm p (e x) = negLogNorm p x
    unfold negLogNorm; rw [he]
  have unit (x) : V 0 (e x) ↔ ‖x‖ ≤ 1 := by rw [V,ev]; exact valp_nonneg p
  refine ⟨A,B,s,hinv, fun i j => (unit _).mp (hA i j), fun i j => (unit _).mp (hB i j),
    hs, ?_, ?_⟩
  · intro x hx
    specialize H (e ∘ x) (fun i => (unit _).mpr (hx i))
    simp only [V,dot_map,ev,Prod.forall] at H
    exact H
  let τ := expIdx N.idx
  have hi : Indexing a k τ := indexing_expIdx _ (fun i => by rw [← hN i,Nat.floor_natCast])
  have hi' : A.map e * B.map e = 1 := by
    ext i j
    rw [← e.map_matrix_mul, hinv]
    simp [Matrix.one_apply, apply_ite]
  refine matrix_mass hi hi' hA hB hs ?_
  intro x hx
  refine Iff.trans ?_ (H x hx)
  rw [gaussLat,Submodule.mem_iInf, Prod.forall]
  refine forall_congr' fun t => ?_
  have hm (j) : dot e (b (t,j)) x = (N.read (g t).rev (e ∘ c t)).mulVec x j := by
    simp [dot,b,Matrix.mulVec,dotProduct, Numbering.read, Numbering.coeff]
  simp_rw [hm]
  refine Iff.trans ?_ (feasible_iff N (g t) (e ∘ c t) hN (hc t) x).symm
  change (∀ z ∈ _, V _ (eval z (buildBox τ x))) ↔ _
  simp [buildBox,eval_monomial,Finsupp.prod_fintype,τ,expIdx_apply,Numbering.pow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
