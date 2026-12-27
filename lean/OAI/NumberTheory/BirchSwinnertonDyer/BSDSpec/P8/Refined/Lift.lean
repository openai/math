module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.StatementsBMCMain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Refined.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import Mathlib.RepresentationTheory.Maschke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The reduced norm for real group algebras

We prove well-definedness, injectivity, and existence of
lifts of positive packets.

Well-definedness follows immediately by taking determinants.
To test triviality, we first pass from irreducibles to all complex
representations (determinants depend on the character and are
multiplicative in direct sums; we argue via traces to simplify
basis issues). Then use the result for semisimple real algebras.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.P8.Refined

open Matrix BSD.Common

/-! ## Stabilization -/

section

variable {R : Type} [Ring R] {n m : ℕ}

private abbrev enlarge (x : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
  fromBlocks x 0 0 1

private lemma next_class (x : GLn R n) :
    ∃ y : GLn R (n + 1), kClass x = kClass y := by
  let z : (Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R)ˣ :=
    ⟨enlarge x.val, enlarge x⁻¹.val,
      by simp [enlarge, fromBlocks_multiply, fromBlocks_one],
      by simp [enlarge, fromBlocks_multiply, fromBlocks_one]⟩
  let e : Matrix (Fin (n + 1)) (Fin (n + 1)) R ≃+* _ :=
    reindexRingEquiv R (finSumFinEquiv (m := n) (n := 1)).symm
  exact ⟨Units.mapEquiv e.symm.toMulEquiv z,
    Quot.sound (.stabilize _ _ (e.apply_symm_apply z.val))⟩

private lemma later (x : GLn R n) (h : n ≤ m) :
    ∃ y : GLn R m, kClass x = kClass y := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ m _ ih =>
    obtain ⟨y, e⟩ := ih
    obtain ⟨z, f⟩ := next_class y
    exact ⟨z, e.trans f⟩

variable [Algebra ℝ R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : R →ₐ[ℝ] Matrix ι ι ℂ)

private lemma enlarge_det (x : Matrix (Fin n) (Fin n) R) :
    (flat ρ (enlarge x)).det = (flat ρ x).det := by
  let e := (Equiv.sumProdDistrib (Fin n) (Fin 1) ι).symm
  let F : Matrix (Fin 1) (Fin 1) R := 1
  have z : (flat ρ (enlarge x)).submatrix e e =
      fromBlocks (flat ρ x) 0 0 (flat ρ F) := by
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩)
    · rfl
    · change ρ 0 a b = 0; simp
    · change ρ 0 a b = 0; simp
    · rfl
  rw [← det_submatrix_equiv_self e, z, det_fromBlocks_zero₂₁,
    show flat ρ F = 1 from map_one _, det_one, mul_one]

private def stable : KOne R → ℂˣ :=
  Quot.lift (fun x => detTest ρ x.2) (by
    rintro _ _ (⟨x, y, h⟩ | ⟨x, y, h⟩)
    · rw [← ab_one, map_mul, map_inv, mul_inv_eq_one] at h
      exact congrArg (Abelianization.lift (detTest ρ)) h
    · apply Units.ext
      change (flat ρ x.val).det = (flat ρ y.val).det
      rw [← enlarge_det, show enlarge x.val = _ from h.symm]
      exact det_submatrix_equiv_self (finSumFinEquiv.prodCongr (Equiv.refl _)) (flat ρ y.val))

public lemma stable_eq {x : GLn R n} {y : GLn R m} (h : kClass x = kClass y) :
    detTest ρ x = detTest ρ y :=
  congrArg (stable ρ) h

end

/-! ## Traces and determinants -/

section
variable {ι κ υ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype υ] [DecidableEq υ]

private def roots (x : Matrix ι ι ℂ) := (toLin' x).charpoly.roots

private lemma moments (x : Matrix ι ι ℂ) (n : ℕ) :
    ((roots x).map (· ^ n)).sum = (x ^ n).trace := by
  rw [roots, ← BSD.Common.trace_pow, ← toLin'_pow, trace_toLin'_eq]

private lemma prod_roots (x : Matrix ι ι ℂ) :
    (roots x).prod = x.det := by
  rw [← LinearMap.det_toLin']
  simpa [roots] using (det_aeval (toLin' x) Polynomial.X).symm

private lemma det_congr {x : Matrix ι ι ℂ} {y : Matrix κ κ ℂ}
    (h : ∀ n : ℕ, (x ^ n).trace = (y ^ n).trace) : x.det = y.det := by
  rw [← prod_roots, ← prod_roots]
  exact congrArg _ (eq_of_power_sums (fun n => by rw [moments, moments, h]))

private lemma det_sum {x : Matrix ι ι ℂ} {y : Matrix κ κ ℂ} {z : Matrix υ υ ℂ}
    (h : ∀ n : ℕ, (z ^ n).trace = (x ^ n).trace + (y ^ n).trace) :
    z.det = x.det * y.det := by
  rw [← prod_roots, ← prod_roots, ← prod_roots, ← Multiset.prod_add]
  exact congrArg _ (eq_of_power_sums (fun n => by rw [
    Multiset.map_add, Multiset.sum_add, moments, moments, moments, h]))

private lemma det_zero_trace {x : Matrix ι ι ℂ}
    (h : ∀ n : ℕ, (x ^ n).trace = 0) : x.det = 1 := by
  rw [← prod_roots, show roots x = 0 from
    eq_of_power_sums (fun n => by simp [moments, h]), Multiset.prod_zero]

variable {R : Type} [Ring R] [Algebra ℝ R]

private lemma flat_trace (x : Matrix ι ι R)
    (ρ : R →ₐ[ℝ] Matrix κ κ ℂ) (n : ℕ) :
    ((flat ρ x) ^ n).trace = ∑ i, (ρ ((x ^ n) i i)).trace := by
  rw [← map_pow, trace, Fintype.sum_prod_type]
  rfl

end

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]

open scoped MonoidAlgebra

public lemma trace_block (τ : Representation ℂ G V) (g : G) :
    (block τ (MonoidAlgebra.of ℝ G g)).trace = τ.character g := by
  simp [block, Representation.character]
  exact (LinearMap.trace_eq_matrix_trace _ (Module.finBasis ℂ V) _).symm

variable {n m : ℕ}

/-- Compare determinant with another representation, given as
a test to matrices, using just agreement of characters. -/
public lemma nrd_via {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : GLn ℝ[G] n) (τ : Representation ℂ G V)
    (ρ : ℝ[G] →ₐ[ℝ] Matrix ι ι ℂ)
    (h : ∀ g : G, τ.character g = (ρ (MonoidAlgebra.of ℝ G g)).trace) :
    nrd x τ = (flat ρ x.val).det := by
  have e (z : ℝ[G]) : (block τ z).trace = (ρ z).trace := by
    induction z using MonoidAlgebra.induction_on with
    | of => rw [trace_block, h]
    | add _ _ a b => rw [map_add, map_add, trace_add, trace_add, a, b]
    | smul _ _ a => rw [map_smul, map_smul, trace_smul, trace_smul, a]
  change (flat (block τ) x.val).det = _
  exact det_congr (fun n => by simp only [flat_trace, e])

public lemma nrd_class {x : GLn ℝ[G] n} {y : GLn ℝ[G] m} (h : kClass x = kClass y)
    (τ : Representation ℂ G V) : nrd x τ = nrd y τ :=
  congrArg Units.val (stable_eq (block τ) h)

private lemma nrd_sum (x : GLn ℝ[G] n) {S T U : FiniteRep ℂ G}
    (h : (S.ρ.prod T.ρ).Equiv U.ρ) :
    nrd x U.ρ = nrd x S.ρ * nrd x T.ρ := by
  have e (z : ℝ[G]) : (block U.ρ z).trace = (block S.ρ z).trace + (block T.ρ z).trace := by
    induction z using MonoidAlgebra.induction_on with
    | of =>
      rw [trace_block, trace_block, trace_block, ← Representation.char_iso h,
        Representation.character_prod, Pi.add_apply]
    | add _ _ a b =>
      rw [map_add, map_add, map_add, trace_add, trace_add, trace_add, a, b, add_add_add_comm]
    | smul _ _ a =>
      rw [map_smul, map_smul, map_smul, trace_smul, trace_smul, trace_smul, a, smul_add]
  change (flat (block U.ρ) x.val).det =
    (flat (block S.ρ) x.val).det * (flat (block T.ρ) x.val).det
  exact det_sum (fun _ => by simp only [flat_trace, e, Finset.sum_add_distrib])

private lemma nrd_nil [Subsingleton V] (x : GLn ℝ[G] n)
    (τ : Representation ℂ G V) : nrd x τ = 1 := by
  have e (z : ℝ[G]) : (block τ z).trace = 0 := by
    induction z using MonoidAlgebra.induction_on with
    | of => rw [trace_block, τ.character_subsingleton, Pi.zero_apply]
    | add _ _ a b => rw [map_add, trace_add, a, b, add_zero]
    | smul _ _ a => rw [map_smul, trace_smul, a, smul_zero]
  change (flat (block τ) x.val).det = _
  exact det_zero_trace (fun _ => by simp [flat_trace, e])

/-! ## Kernel -/

variable [Finite G]

private lemma at_stage (x y : GLn ℝ[G] n)
    (h : ∀ Z : FiniteRep ℂ G, Z.ρ.IsIrreducible → nrd x Z.ρ = nrd y Z.ρ) :
    kClass x = kClass y := by
  have all (Z : FiniteRep ℂ G) : nrd x Z.ρ = nrd y Z.ρ := by
    induction Z using FiniteRep.induction with
    | zero _ _ => rw [nrd_nil, nrd_nil]
    | irr Z hz => exact h Z hz
    | prod _ _ _ g a b => rw [nrd_sum x g, nrd_sum y g, a, b]
  refine Quot.sound (.comm x y (determinant_test _ ?_))
  intro i _ _ ρ
  let τ : Representation ℂ G (i → ℂ) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp (ρ.toMonoidHom.comp (MonoidAlgebra.of ℝ G))
  have t (g : G) : τ.character g = (ρ (MonoidAlgebra.of ℝ G g)).trace :=
    Matrix.trace_toLin'_eq _
  have c : detTest ρ x = detTest ρ y := Units.ext <| calc
    _ = nrd x τ := (nrd_via x τ ρ t).symm
    _ = nrd y τ := all (FiniteRep.of τ)
    _ = _ := nrd_via y τ ρ t
  rw [← detTest_val, map_mul, map_inv, c, mul_inv_cancel, Units.val_one]

public theorem sound : NormOK G := by
  intro n m x y
  refine ⟨fun h _ _ _ _ τ _ => nrd_class h τ, fun h => ?_⟩
  obtain ⟨x', a⟩ := later x (le_max_left n m)
  obtain ⟨y', b⟩ := later y (le_max_right n m)
  rw [a, b]
  exact at_stage x' y' (fun Z i => by rw [← nrd_class a, ← nrd_class b, h _ i])

end BSDSpec.P8.Refined

/-!
## Lifting positive packets to K₁

Only positivity on symplectic characters is needed by the
classical norm theorem. For the refined BSD application we have
positivity on all real characters; we give a direct argument in
that case. Choose compatible d-th roots of the packet (d the
degree); then lift to a group algebra element scalar by those
roots on each block. Fourier inversion gives reality and uniqueness
of that element. Its K₁ class is independent of root choices, by
the injectivity proved earlier.
-/

namespace BSDSpec.P8.Refined

open Matrix BSD.Common
open scoped MonoidAlgebra ComplexConjugate ComplexOrder

variable {G : Type} [Group G] [Finite G]

private lemma roots_compat (z : Irr G → ℂ)
    (sym : ∀ r, conj (z r) = z (star r))
    (pos : ∀ r, star r = r → 0 ≤ z r) :
    ∃ w : Irr G → ℂ, (∀ r, conj (w r) = w (star r)) ∧
      (∀ r, w r ^ r.d = z r) := by
  have one (r : Irr G) :
      ∃ u : ℂ, (star r = r → conj u = u) ∧ u ^ r.d = z r := by
    by_cases h : star r = r
    · have p := (Complex.nonneg_iff.mp (pos r h)).1
      refine ⟨((z r).re ^ ((r.d : ℝ)⁻¹) : ℝ), fun _ => Complex.conj_ofReal _, ?_⟩
      rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow p r.d_pos.ne']
      exact Complex.conj_eq_iff_re.mp (by rw [sym, h])
    · obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (z r) r.d_pos
      exact ⟨u, fun k => (h k).elim, e⟩
  choose u c p using one
  let f := Fintype.equivFin (Irr G)
  let := LinearOrder.lift' _ f.injective
  refine ⟨fun r => if r ≤ star r then u r else conj (u (star r)), fun r => ?_, fun r => ?_⟩ <;>
    beta_reduce
  · rw [star_star]
    rcases lt_trichotomy (star r) r with h | h | h
    · simp [h.le, h.not_ge]
    · simp [h, c r h]
    · simp [h.le, h.not_ge]
  · split
    · exact p _
    · rw [← map_pow, ← Irr.d_star r, p, sym, star_star]

private def β (x : ℝ[G]) (g : G) : ℂ :=
  Nat.card G * (x.coeff g⁻¹ : ℂ)

private def frame (r : Irr G) : ℝ[G] →ₐ[ℝ] r.Mat :=
  MonoidAlgebra.lift _ _ _ r.matrix

private lemma bridge (r : Irr G) (x : ℝ[G]) :
    r.fourier (β x) = frame r x := by
  let := Fintype.ofFinite G
  have k : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Irr.fourier_apply, frame, MonoidAlgebra.lift_apply,
    Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => ?_)
  rw [β, smul_smul, inv_mul_cancel_left₀ k]
  change algebraMap ℝ ℂ (x.coeff g⁻¹) • _ = _
  rw [algebraMap_smul]
  rfl

private lemma joint {x y : ℝ[G]}
    (h : ∀ r, frame r x = frame r y) : x = y := by
  have k : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have e : β x = β y :=
    Irr.fourier_injective fun r => by rw [bridge, bridge, h]
  ext g
  have t := congrFun e g⁻¹
  rw [β, β, inv_inv] at t
  exact Complex.ofReal_injective (mul_left_cancel₀ k t)

private lemma real_scalar (w : Irr G → ℂ)
    (h : ∀ r, conj (w r) = w (star r)) :
    ∃ x : ℝ[G], ∀ r, frame r x = w r • 1 := by
  let a : ∀ r : Irr G, r.Mat := fun r => w r • 1
  let f := Irr.fourierEquiv.symm a
  have real (g : G) : conj (f g) = f g := by
    unfold f
    rw [Irr.fourierEquiv_symm_apply, map_sum]
    let e : Irr G ≃ Irr G := ⟨star, star, star_star, star_star⟩
    refine Fintype.sum_equiv e _ _ (fun r => ?_)
    simp [a, e, h]
  let x : ℝ[G] := ⟨Finsupp.equivFunOnFinite.symm
    (fun g => (Nat.card G : ℝ)⁻¹ * (f g⁻¹).re)⟩
  have b : β x = f := by
    funext g
    have k : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp [β, x, k, Complex.conj_eq_iff_re.mp (real g)]
  exact ⟨x, fun r => by
    rw [← bridge, b]
    exact congrFun (Irr.fourierEquiv.apply_symm_apply a) r⟩

private lemma witness (z : Irr G → ℂ)
    (ne : ∀ r, z r ≠ 0) (sym : ∀ r, conj (z r) = z (star r))
    (pos : ∀ r, star r = r → 0 ≤ z r) :
    ∃ x : ℝ[G]ˣ, ∀ r, (frame r x).det = z r := by
  obtain ⟨w, c, p⟩ := roots_compat z sym pos
  have nw (r : Irr G) : w r ≠ 0 :=
    fun h => ne r (by rw [← p, h, zero_pow r.d_pos.ne'])
  obtain ⟨x, e⟩ := real_scalar w c
  obtain ⟨y, u⟩ := real_scalar (fun r => (w r)⁻¹) (fun r => by rw [map_inv₀, c])
  have l : x * y = 1 := joint fun r => by
    rw [map_mul, e, u, map_one, smul_mul_smul_comm, mul_inv_cancel₀ (nw r), one_smul, one_mul]
  have m : y * x = 1 := joint fun r => by
    rw [map_mul, u, e, map_one, smul_mul_smul_comm, inv_mul_cancel₀ (nw r), one_smul, one_mul]
  refine ⟨⟨x, y, l, m⟩, fun r => ?_⟩
  change (frame r x).det = z r
  rw [e, det_smul, det_one, mul_one, Fintype.card_fin, p]

public theorem packet_lift (z : Irr G → ℂ)
    (ne : ∀ r, z r ≠ 0) (sym : ∀ r, conj (z r) = z (star r))
    (pos : ∀ r, star r = r → 0 ≤ z r) :
    ∃ a : KOne ℝ[G],
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ G V) (i : τ.IsIrreducible), HasNorm a τ (z (Irr.of τ i)) := by
  obtain ⟨u, e⟩ := witness z ne sym pos
  refine ⟨kClass (spot (0 : Fin 1) u), ?_⟩
  intro V _ _ _ τ i n x h
  let r := Irr.of τ i
  have t (g : G) : τ.character g = (frame r (MonoidAlgebra.of ℝ G g)).trace := by
    simp [frame, r]
  rw [nrd_class h, nrd_via _ τ (frame r) t, flat_spot, e]

public theorem packet_unique (a b : KOne ℝ[G])
    (h : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ G V), τ.IsIrreducible →
        ∃ c, HasNorm a τ c ∧ HasNorm b τ c) : a = b := by
  obtain ⟨⟨n, x⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨⟨m, y⟩, rfl⟩ := Quot.exists_rep b
  apply (sound x y).mpr
  intro V _ _ _ τ i
  obtain ⟨c, hx, hy⟩ := h τ i
  rw [hx x rfl, hy y rfl]

end BSDSpec.P8.Refined

end OAI.NumberTheory.BirchSwinnertonDyer
