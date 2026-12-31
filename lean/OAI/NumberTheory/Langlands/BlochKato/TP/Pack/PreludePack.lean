module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Restriction of scalars on the catalyst

One carrier for a whole family of conjugates. Block matrix formalism,
also for generating and detecting on the catalyst.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pack

open Matrix Module

variable {I R S D : Type} {E : S → Type} [Fintype I] [DecidableEq I]
    [CommRing R] [∀ s, CommRing (E s)] [∀ s, Algebra R (E s)]
    (b : Basis I R (∀ s, E s))

/-- Pack coefficient matrices in blocks. -/
def mat : ((s : S) → Matrix D D (E s)) →ₗ[R] Matrix (D × I) (D × I) R where
  toFun A := of fun i j => Algebra.leftMulMatrix b (fun s => A s i.1 j.1) i.2 j.2
  map_add' A B := by
    ext i j
    exact congrArg (fun m => m i.2 j.2)
      (map_add (Algebra.leftMulMatrix b) (fun s => A s i.1 j.1) (fun s => B s i.1 j.1))
  map_smul' c A := by
    ext i j
    exact congrArg (fun m => m i.2 j.2)
      (map_smul (Algebra.leftMulMatrix b) c (fun s => A s i.1 j.1))

theorem mat_apply (A : (s : S) → Matrix D D (E s)) (i j : D × I) :
    mat b A i j = Algebra.leftMulMatrix b (fun s => A s i.1 j.1) i.2 j.2 := rfl

theorem mat_one [DecidableEq D] : mat b (D := D) 1 = 1 := by
  ext ⟨d,i⟩ ⟨e,j⟩
  by_cases h : d = e
  · subst e
    simp only [mat_apply, Pi.one_apply, Matrix.one_apply, ite_true]
    rw [show (fun s => (1 : E s)) = 1 from rfl, map_one]
    simp [Matrix.one_apply]
  · simp only [mat_apply, Pi.one_apply, Matrix.one_apply, ite_eq_right h]
    rw [show (fun s => (0 : E s)) = 0 from rfl, map_zero]
    simp [h]

omit [DecidableEq I] in
def vec : ((s : S) → D → E s) ≃ₗ[R] (D × I → R) where
  toFun v i := b.equivFun (fun s => v s i.1) i.2
  map_add' v w := funext fun i => congrFun
    (map_add b.equivFun (fun s => v s i.1) (fun s => w s i.1)) i.2
  map_smul' c v := funext fun i => congrFun
    (map_smul b.equivFun c (fun s => v s i.1)) i.2
  invFun v s d := b.equivFun.symm (fun j => v (d,j)) s
  left_inv v := funext fun s => funext fun d =>
    congrFun (b.equivFun.symm_apply_apply (fun s => v s d)) s
  right_inv v := funext fun i => congrFun (b.equivFun.apply_symm_apply (fun j => v (i.1,j))) i.2

omit [DecidableEq I] in
theorem vec_apply (v : (s : S) → D → E s) (i : D × I) :
    vec b v i = b.equivFun (fun s => v s i.1) i.2 := rfl

variable [Fintype D]

theorem mulVec (A : (s : S) → Matrix D D (E s)) (v : (s : S) → D → E s) :
    mat b A *ᵥ vec b v = vec b (fun s => A s *ᵥ v s) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mat_apply, vec_apply]
  rw [Fintype.sum_prod_type, show (fun s => ∑ d, A s i.1 d * v s d) =
    ∑ d, (fun s => A s i.1 d) * (fun s => v s d) by ext; simp, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun d _ => congrFun
    (Algebra.leftMulMatrix_mulVec_repr b (fun s => A s i.1 d) (fun s => v s d)) i.2

theorem mat_mul (A B : (s : S) → Matrix D D (E s)) :
    mat b (A * B) = mat b A * mat b B := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨v,h⟩ := (vec b).surjective (Pi.single j 1)
  rw [← h, ← mulVec_mulVec, mulVec, mulVec, mulVec]
  simp

theorem sumDiag (A : (s : S) → Matrix D D (E s)) :
    Rotor.sumDiag (mat b A) = Algebra.leftMulMatrix b (fun s => (A s).trace) := by
  rw [show (fun s => (A s).trace) = ∑ d, fun s => A s d d by ext; simp [trace], map_sum]
  ext
  rw [Matrix.sum_apply]
  rfl

variable {K : Type} [Fintype S] [DecidableEq D]
    (U : (s : S) → K → Matrix D D (E s))

omit [DecidableEq D] in
private theorem spanning (h : ∀ s, Submodule.span (E s) (Set.range (U s)) = ⊤) :
    ∃ n, ∃ g : Fin n → K, ∀ s, Submodule.span (E s) (Set.range (fun i => U s (g i))) = ⊤ := by
  choose t ht he using fun s =>
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp
      (show (Submodule.span (E s) (Set.range (U s))).FG by
        rw [h]; exact Module.Finite.fg_top)
  let T := (s : S) × (t s)
  choose f hf using fun (x : T) => ht x.1 x.2.property
  let e := Fintype.equivFin T
  refine ⟨_, fun i => f (e.symm i), fun s => top_unique ?_⟩
  rw [← h s, he s]
  refine Submodule.span_mono fun x hx => ?_
  refine ⟨e ⟨s, x, hx⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hf ⟨s,x,hx⟩

/-- Lift a finite generating sample to two-sided generation on the catalyst. -/
theorem awake (h : ∀ s, Submodule.span (E s) (Set.range (U s)) = ⊤) :
    let A k := mat b (fun s => U s k)
    ∃ n, ∃ (g : Fin n → K)
      (B : Fin n → Matrix I ((D × I) × D) R) (C : Fin n → Matrix ((D × I) × D) I R),
      ∑ i, Rotor.gCount (A (g i)) * B i = 1 ∧
        ∑ i, C i * Rotor.dCount (A (g i)) = 1 := by
  intro A
  obtain ⟨n,g,hg⟩ := spanning U h
  let δ (s : S) (r t : D) : Matrix D D (E s) :=
    of fun u v => if u = r ∧ v = t then 1 else 0
  choose c hc using fun s r t =>
    (Submodule.mem_span_range_iff_exists_fun (E s)).mp
      (show δ s r t ∈ Submodule.span (E s) (Set.range (fun i => U s (g i))) by
        rw [hg]; trivial)
  let w r t i s := c s r t i
  let a u v i s := U s (g i) u v
  let L := Algebra.leftMulMatrix b
  have hsum r t u v : ∑ i, w r t i * a u v i = if u = r ∧ v = t then 1 else 0 := by
    funext s
    have := congrArg (fun M => M u v) (hc s r t)
    simpa [Matrix.sum_apply, δ, w, a, apply_ite (fun x : Π s, E s => x s)] using this
  have hentry r t u v j k :
      ∑ i, L (w r t i * a u v i) j k =
      if u = r ∧ j = k ∧ v = t then 1 else 0 := by
    rw [← Matrix.sum_apply, ← map_sum, hsum]
    by_cases h1 : u = r
    · by_cases h2 : v = t
      · simp [h1,h2,Matrix.one_apply]
      · simp [h2]
    · simp [h1]
  refine ⟨n,g,fun i => of fun j x => L (w x.1.1 x.2 i) j x.1.2,
    fun i => of fun x k => L (w x.2 x.1.1 i) x.1.2 k, ?_, ?_⟩
  · ext ⟨⟨u,j⟩,v⟩ ⟨⟨r,k⟩,t⟩
    simp only [Matrix.sum_apply, Matrix.one_apply, Prod.mk.injEq, and_assoc, ← hentry]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [mul_comm, map_mul]
    rfl
  · ext ⟨⟨t,j⟩,r⟩ ⟨⟨v,k⟩,u⟩
    rw [Matrix.sum_apply]
    refine Eq.trans ?_ ((hentry r t u v j k).trans ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      rfl
    · rw [Matrix.one_apply]
      exact if_congr (by grind) rfl rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Pack
