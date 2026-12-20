module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Realize
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Block
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Exact

/-! Upper triangular shape produces the two-step filtration. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

open scoped Kronecker
open ModSh

variable {r : ℕ}

lemma Upper.one : Upper (X:=X) (r:=r) 1 1 := by
  use 0
  simp

lemma Upper.mul {a a' : Matrix (Fin 2) (Fin 2) X.Raw} {b b' : Matrix (Out r) (Out r) X.Raw}
    (h : Upper a b) (h' : Upper a' b') : Upper (a*a') (b*b') := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, one_mul,
    ← Matrix.mul_kronecker_mul]
  exact ⟨_, rfl⟩

private def incl (p : X) :
    Fn X (Fin r) p →ₗ[X.𝒪 p] Fn X (Out r) p where
  toFun s := Sum.elim s 0
  map_add' _ _ := funext fun a ↦ by cases a <;> simp
  map_smul' _ _ := funext fun a ↦ by cases a <;> simp

private def project (p : X) :
    Fn X (Out r) p →ₗ[X.𝒪 p] (Fin r → Fn X (Fin 2) p) where
  toFun s i j := s (.inr (j, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma linAt_apply {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n X.Raw) (p : X) (v : Fn X n p) (i) :
    linAt p A v i = ∑ j,
      HMul.hMul (α := X.𝒪 p) (β := X.𝒪 p) (γ := X.𝒪 p) (A i j p) (v j) := rfl

variable {U : Fin 3 → X.Opens} {g : Fin 3 → Matrix (Out r) (Out r) X.Raw}
    {a : Fin 3 → Matrix (Fin 2) (Fin 2) X.Raw}
lemma filtration
    (cg : Cocycle U g) (ca : Cocycle U a) (hc : ∀ p, ∃ i, p ∈ U i)
    (up : ∀ i, Upper (a i) (g i)) :
    ∃ (u : (Fn X (Fin r)).Hom (cg.bundle hc))
      (v : (cg.bundle hc).Hom (ModSh.pi fun _ : Fin r ↦ ca.bundle hc)),
      ModSh.ShortExact u v := by
  have h (i) : Upper (w a i) (w g i) := by
    fin_cases i
    · exact Upper.one
    · exact (up _).mul (up _)
    · exact up _
  refine ⟨⟨incl, Sheets.map_of_regAt ?_⟩, ⟨project, Sheets.map_of_regAt ?_⟩, ?_⟩
  · intro p s rs
    obtain ⟨i, hp⟩ := hc p
    obtain ⟨d, e⟩ := h i
    let t := fun y ↦ incl y (s y)
    have eq : coeff (w g i) t = t := by
      rw [e]
      funext y k
      rw [coeff, linAt_apply, Fintype.sum_sum_type]
      cases k <;> simp [t, incl, one_apply, ite_apply, ite_mul, mul_ite]
    apply (cg.bundle_regAt hc hp).mpr
    rw [eq]
    refine regAt_pi_iff.mpr ?_
    rintro (k|k)
    · exact regAt_pi_iff.mp rs k
    · exact X.𝒪.self.regAt_zero _
  · intro p s rs
    obtain ⟨i, hp⟩ := hc p
    obtain ⟨d, e⟩ := h i
    refine regAt_pi_iff.mpr fun j ↦ (ca.bundle_regAt hc hp).mpr (regAt_pi_iff.mpr fun k ↦ ?_)
    convert regAt_pi_iff.mp ((cg.bundle_regAt hc hp).mp rs) (.inr (k, j)) using 1
    rw [e]
    funext y
    dsimp only [coeff]
    rw [linAt_apply, linAt_apply, Fintype.sum_sum_type]
    simp [Fintype.sum_prod_type, project,
      kroneckerMap_apply, one_apply, ite_apply, ite_mul, mul_ite]
  · refine ⟨fun p s t eq ↦ funext fun i ↦ congrFun eq (.inl i), fun p s ↦ ?_, fun p t ↦ ?_⟩
    · refine ⟨fun eq ↦ ⟨fun i ↦ s (.inl i), funext ?_⟩, by rintro ⟨_, rfl⟩; rfl⟩
      rintro (i|⟨j, i⟩)
      · rfl
      · exact (congrFun (congrFun eq i) j).symm
    · exact ⟨Sum.elim 0 (fun ji ↦ t ji.2 ji.1), rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
