module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Analytic implicit function near a simple root
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Polynomial Topology Filter
open scoped ContDiff

lemma span_inv {d : ℂ} (h : d ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℂ d).IsInvertible := by
  let e : ℂ ≃L[ℂ] ℂ :=
    { toFun := (· * d)
      invFun := (· * d⁻¹)
      left_inv := fun z ↦ by dsimp; rw [mul_assoc, mul_inv_cancel₀ h, mul_one]
      right_inv := fun z ↦ by dsimp; rw [mul_assoc, inv_mul_cancel₀ h, mul_one]
      map_add' := fun _ _ ↦ add_mul ..
      map_smul' := fun _ _ ↦ mul_assoc .. }
  exact ⟨e, rfl⟩

variable {A : Type} [CommRing A]

lemma solves_poly (f : A[X]) (p : A →+* ℂ) (z : ℂ)
    (h : eval₂ p z f = 0) (hd : eval₂ p z (derivative f) ≠ 0) :
    ∃ (n : ℕ) (d : Fin n → A) (ψ : (Fin n → ℂ) → ℂ),
      AnalyticAt ℂ ψ (p ∘ d) ∧
      ∀ᶠ v in 𝓝 (p ∘ d, z), ∀ q : A →+* ℂ, q ∘ d = v.1 →
        (eval₂ q v.2 f = 0 ↔ ψ (q ∘ d) = v.2) := by
  let n := f.natDegree + 1
  let d (i : Fin n) := f.coeff i
  let F (v : (Fin n → ℂ) × ℂ) := ∑ i, v.1 i * v.2 ^ (i : ℕ)
  let c := p ∘ d
  have heq (q : A →+* ℂ) (y : ℂ) : eval₂ q y f = F (q ∘ d, y) := by
    rw [eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]; rfl
  have f0 : F (c, z) = 0 := (heq p z).symm.trans h
  have cd : ContDiffAt ℂ ω F (c, z) := by unfold F; fun_prop
  have n0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have has : HasDerivAt (fun y ↦ F (c, y)) (eval₂ p z (derivative f)) z := by
    simp only [c, ← heq, eval₂_eq_eval_map, ← derivative_map]
    exact (f.map p).hasDerivAt _
  have inv : (fderiv ℂ F (c, z) ∘L .inr ..).IsInvertible := by
    rw [((cd.differentiableAt n0).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right c z)).unique has.hasFDerivAt]
    exact span_inv hd
  refine ⟨n, d, cd.implicitFunction n0 inv,
    (cd.contDiffAt_implicitFunction n0 inv).analyticAt, ?_⟩
  filter_upwards [cd.eventually_apply_eq_iff_implicitFunction n0 inv] with v hv q e
  rw [heq, e, Prod.mk.eta, ← f0]
  exact hv

namespace Simple

variable {B : Type} [CommRing B] [Algebra A B] (P : StandardEtalePresentation A B)

@[expose] public def Lifts (p : A →+* ℂ) (q : B →+* ℂ) := q.comp (algebraMap A B) = p

variable {p : A →+* ℂ} {q : B →+* ℂ}

lemma valid (e : Lifts p q) :
    eval₂ p (q P.x) P.f = 0 ∧
    eval₂ p (q P.x) P.g ≠ 0 ∧
    eval₂ p (q P.x) (derivative P.f) ≠ 0 := by
  let := p.toAlgebra
  let h := P.hasMap.map (⟨q, DFunLike.congr_fun e⟩ : B →ₐ[A] ℂ)
  exact ⟨h.1, h.2.ne_zero, h.isUnit_derivative_f.ne_zero⟩

lemma lifts_ext (e : Lifts p q) {r} (i : Lifts p r) (h : q P.x = r P.x) : q = r := by
  let := p.toAlgebra
  let q' : B →ₐ[A] ℂ := ⟨q, DFunLike.congr_fun e⟩
  let r' : B →ₐ[A] ℂ := ⟨r, DFunLike.congr_fun i⟩
  have : q' = r' := P.hom_ext h
  exact congrArg AlgHom.toRingHom this

lemma lifts (z : ℂ) (h : eval₂ p z P.f = 0) (g : eval₂ p z P.g ≠ 0) :
    ∃ q : B →+* ℂ, Lifts p q ∧ q P.x = z := by
  let := p.toAlgebra
  let φ := P.P.lift z ⟨h, isUnit_iff_ne_zero.mpr g⟩
  let r := φ.comp P.equivRing.toAlgHom
  refine ⟨r.toRingHom, RingHom.ext r.commutes, ?_⟩
  change φ (P.equivRing P.x) = _
  rw [P.equivRing_x]
  exact P.P.lift_X ..

lemma formula (b : B) :
    ∃ (n : ℕ) (f : A[X]), ∀ {p q}, Lifts p q →
      q b = eval₂ p (q P.x) f / (eval₂ p (q P.x) P.g)^n := by
  obtain ⟨f, n, eq⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x b
  refine ⟨n, f, fun {p q} e ↦ ?_⟩
  let := p.toAlgebra
  let r : B →ₐ[A] ℂ := ⟨q, DFunLike.congr_fun e⟩
  rw [eq_div_iff (pow_ne_zero _ (valid P e).2.1)]
  change r b * (aeval (r P.x) P.g)^n = aeval (r P.x) _
  rw [aeval_algHom, AlgHom.comp_apply, AlgHom.comp_apply, ← map_pow, ← map_mul, eq]

variable {X : Type*} [TopologicalSpace X]

/-- Local branch for solving a standard étale equation. -/
public structure Root (x : X) (p : X → A →+* ℂ) (z : ℂ) where
  U : Set X
  V : Set ℂ
  ou : IsOpen U
  ov : IsOpen V
  xu : x ∈ U
  zv : z ∈ V
  lifts : ∀ y ∈ U, ∃ q : B →+* ℂ, Lifts (p y) q ∧ q P.x ∈ V
  n : ℕ
  d : Fin n → A
  ψ : (Fin n → ℂ) → ℂ
  solve : ∀ y ∈ U, AnalyticAt ℂ ψ (p y ∘ d) ∧
    ∀ q : B →+* ℂ, Lifts (p y) q → q P.x ∈ V → q P.x = ψ (p y ∘ d)

public lemma root {x : X} (p : X → A →+* ℂ)
    (e : Lifts (p x) q)
    (cont : ∀ a, ContinuousAt (fun y ↦ p y a) x) :
    Nonempty (Root P x p (q P.x)) := by
  let z := q P.x
  obtain ⟨f, g, h⟩ := valid P e
  obtain ⟨n, d, ψ, an, sol⟩ := solves_poly _ _ _ f h
  let D y := p y ∘ d
  have c : ContinuousAt D x := continuousAt_pi.mpr fun i ↦ cont _
  have ψx : ψ (D x) = z := (sol.self_of_nhds _ rfl).mp f
  have st : ∀ᶠ v : X × ℂ in 𝓝 (x, z), eval₂ (p v.1) v.2 P.f = 0 ↔ ψ (D v.1) = v.2 := by
    filter_upwards [((c.comp continuousAt_fst).prodMk_nhds continuousAt_snd).eventually sol]
      with v hv
    exact hv _ rfl
  obtain ⟨U, V, ou, xu, ov, zv, rel⟩ := mem_nhds_prod_iff'.mp st
  change AnalyticAt ℂ ψ (D x) at an
  have t : ContinuousAt (fun y ↦ ψ (D y)) x := an.continuousAt.comp c
  have cg : ContinuousAt (fun y ↦ eval₂ (p y) (ψ (D y)) P.g) x := by
    simp only [eval₂_eq_sum_range]
    exact tendsto_finsetSum _ fun _ _ ↦ (cont _).mul (t.pow _)
  have nz := cg.eventually_ne (y := 0) (by rwa [ψx])
  obtain ⟨W, sub, o, w⟩ := mem_nhds_iff.mp (((nz.and
    (t.eventually (ov.eventually_mem (show ψ (D x) ∈ V from ψx.symm ▸ zv)))).and
    (c.eventually an.eventually_analyticAt)).and (ou.eventually_mem xu))
  refine ⟨⟨W, V, o, ov, w, zv, ?_, n, d, ψ, ?_⟩⟩
  · intro y hy
    obtain ⟨⟨⟨gn, vin⟩, _⟩, uin⟩ := sub hy
    obtain ⟨r, er, eq⟩ := lifts P _ ((rel (a := (y, _)) ⟨uin, vin⟩).mpr rfl) gn
    exact ⟨r, er, eq.symm ▸ vin⟩
  · intro y hy
    obtain ⟨⟨_, an⟩, uin⟩ := sub hy
    exact ⟨an, fun r er vin ↦ ((rel (a := (y, _)) ⟨uin, vin⟩).mp (valid P er).1).symm⟩
variable {P} {x : X} {p : X → A →+* ℂ} {z : ℂ}
variable (R : Root P x p z)

@[expose] public def Root.branch (y : X) (q : B →+* ℂ) :=
  y ∈ R.U ∧ Lifts (p y) q ∧ q P.x ∈ R.V

lemma Root.value {y : X} (h : R.branch y q) :
    q P.x = R.ψ (p y ∘ R.d) := (R.solve _ h.1).2 _ h.2.1 h.2.2

public lemma Root.unique {y : X} (h : R.branch y q) {r} (hr : R.branch y r) :
    q = r :=
  lifts_ext P h.2.1 hr.2.1 ((R.value h).trans (R.value hr).symm)

public lemma Root.analytic {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {g : Y → X} {s : Y → B →+* ℂ} {y : Y}
    (e : ∀ᶠ t in 𝓝 y, R.branch (g t) (s t))
    (a : ∀ b, AnalyticAt ℂ (fun t ↦ p (g t) b) y) (b : B) :
    AnalyticAt ℂ (fun t ↦ s t b) y := by
  let D t := p (g t) ∘ R.d
  have az : AnalyticAt ℂ (fun t ↦ s t P.x) y := by
    have ψ : AnalyticAt ℂ R.ψ (D y) := (R.solve _ e.self_of_nhds.1).1
    refine (ψ.comp (analyticAt_pi_iff.mpr fun i ↦ a _)).congr ?_
    filter_upwards [e] with t ht
    exact (R.value ht).symm
  obtain ⟨n, f, eq⟩ := formula P b
  have h (r : A[X]) : AnalyticAt ℂ (fun t ↦ eval₂ (p (g t)) (s t P.x) r) y := by
    simp only [eval₂_eq_sum_range]
    exact Finset.analyticAt_fun_sum _ fun _ _ ↦ (a _).mul (az.pow _)
  refine ((h f).div ((h P.g).pow n) (pow_ne_zero _ (valid P e.self_of_nhds.2.1).2.1)).congr ?_
  filter_upwards [e] with t ht
  exact (eq ht.2.1).symm

public lemma Root.continuous {Y : Type*} [TopologicalSpace Y]
    {g : Y → X} {s : Y → B →+* ℂ} {y : Y}
    (e : ∀ᶠ t in 𝓝 y, R.branch (g t) (s t))
    (a : ∀ b, ContinuousAt (fun t ↦ p (g t) b) y) (b : B) :
    ContinuousAt (fun t ↦ s t b) y := by
  let D t := p (g t) ∘ R.d
  have az : ContinuousAt (fun t ↦ s t P.x) y := by
    have ψ : ContinuousAt R.ψ (D y) := (R.solve _ e.self_of_nhds.1).1.continuousAt
    refine (ψ.comp (continuousAt_pi.mpr fun i ↦ a _)).congr ?_
    filter_upwards [e] with t ht
    exact (R.value ht).symm
  obtain ⟨n, f, eq⟩ := formula P b
  have h (r : A[X]) : ContinuousAt (fun t ↦ eval₂ (p (g t)) (s t P.x) r) y := by
    simp only [eval₂_eq_sum_range]
    exact tendsto_finsetSum _ fun _ _ ↦ (a _).mul (az.pow _)
  refine ((h f).div ((h P.g).pow n) (pow_ne_zero _ (valid P e.self_of_nhds.2.1).2.1)).congr ?_
  filter_upwards [e] with t ht
  exact (eq ht.2.1).symm

end Simple
end OAI.AlgebraicGeometry.Langlands.Betti
