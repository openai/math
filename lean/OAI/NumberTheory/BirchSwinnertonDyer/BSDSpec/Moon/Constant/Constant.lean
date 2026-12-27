module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.ColourLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegreeImpl.LocalDegreeImpl
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Base case over finite fields. Single factor; order counts roots. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
namespace BSDSpec.Moon.Constant

open Trace Abelian

/-! ## Orders -/

private noncomputable def entry (q : ℕ) (z s : ℂ) : ℂ :=
  1 - z * (q : ℂ) ^ (-s)

private lemma step (q : ℕ) (hq : 1 < q) (z s : ℂ) :
    AnalyticAt ℂ (entry q z) s ∧
      analyticOrderAt (entry q z) s = if z = (q : ℂ) ^ s then 1 else 0 := by
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast hq.bot_lt.ne'
  have diff (t : ℂ) := (((hasDerivAt_id' t).neg.const_cpow (.inl h)).const_mul z).const_sub 1
  have ha : AnalyticAt ℂ (entry q z) s :=
    Differentiable.analyticAt (fun t => (diff t).differentiableAt) s
  have e : entry q z s = 0 ↔ z = (q : ℂ) ^ s := by
    rw [entry, sub_eq_zero, Complex.cpow_neg, ← div_eq_mul_inv, eq_div_iff, one_mul, eq_comm]
    simp [Complex.cpow_def_of_ne_zero h]
  refine ⟨ha, ?_⟩
  split_ifs with he
  · apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (e.mpr he)
    have hlog : Complex.log (q : ℂ) ≠ 0 := fun hz => by
      have : (q : ℂ) = 1 := by rw [← Complex.exp_log h, hz, Complex.exp_zero]
      exact hq.ne' (by exact_mod_cast this)
    rw [show deriv (entry q z) s = _ from (diff s).deriv, he]
    simp [Complex.cpow_def_of_ne_zero h, hlog]
  · exact ha.analyticOrderAt_eq_zero.mpr (mt e.mp he)

private noncomputable def total (q : ℕ) (M : Multiset ℂ) (s : ℂ) :=
  (M.map fun z => entry q z s).prod

private lemma order_total (q : ℕ) (hq : 1 < q) (M : Multiset ℂ) (s : ℂ) :
    AnalyticAt ℂ (total q M) s ∧
      analyticOrderAt (total q M) s = M.count ((q : ℂ) ^ s) := by
  induction M using Multiset.induction_on with
  | empty =>
    rw [show total q 0 = fun _ => 1 by ext; simp [total]]
    simp
    exact ⟨analyticAt_const, analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero⟩
  | @cons z M ih =>
    obtain ⟨ha, hb⟩ := step q hq z s
    rw [show total q (z ::ₘ M) = entry q z * total q M by ext; simp [total]]
    refine ⟨ha.mul ih.1, ?_⟩
    rw [analyticOrderAt_mul ha ih.1, hb, ih.2, add_comm, Multiset.count_cons]
    simp [eq_comm]

variable {X : Scheme.{0}} {Λ : Factors X} {w : ℕ}

private lemma edge_sub (X : Scheme.{0}) [Subsingleton X] [Nonempty X] (w : ℕ) :
    edge X w = (w : ℝ) / 2 := by
  have : topologicalKrullDim X = 0 :=
    (Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints).trans
      (Order.krullDim_eq_zero (α := X))
  simp [edge, dim, this]

private lemma orders [FiniteTypeZ X] [Subsingleton X] (hg : Good Λ w) (x : CP X) :
    HasOrders Λ w (fun s => (Λ x).count ((x.q : ℂ) ^ s)) := by
  let : Unique (CP X) := ⟨⟨x⟩, fun _ => Subsingleton.elim ..⟩
  refine ⟨?_, invLocal Λ x, fun s _ => order_total _ x.one_lt _ _,
    fun s _ => ⟨(hasSum_unique _).summable, hasProd_unique _⟩⟩
  obtain ⟨-, _, -, h⟩ := hg
  have : Nonempty X := ⟨x⟩
  rw [edge_sub]
  intro s hs
  refine Multiset.count_eq_zero.mpr fun hmem => hs ?_
  have mono : StrictMono (fun a : ℝ => (x.q : ℝ) ^ a) :=
    fun _ _ hab => Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast x.one_lt) hab
  apply mono.injective
  exact (Complex.norm_natCast_cpow_of_pos x.pos s).symm.trans ((h x).norm _ hmem (RingHom.id _))

/-! ## Invariants and roots -/

open _root_.Representation Representation
variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

private lemma invariants {G : Type} [Group G] [TopologicalSpace G]
    {V : Rho G} (hs : V.Semisimple) (hw : Soft ℓ V)
    (g : G) (hdense : DenseRange (fun n : ℕ => g ^ n)) :
    (V.roots g).count 1 = V.invDim := by
  have fixed (x : V) (hx : V.ρ g x = x) : x ∈ V.ρ.invariants := by
    intro t
    refine hdense.induction_on t (hw.isClosed_fixed x) ?_
    intro n
    show V.ρ (g^n) x = x
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, Module.End.mul_apply, hx, ih]
  let i : (trivial ℂ G V.ρ.invariants).IntertwiningMap V.ρ :=
    ⟨V.ρ.invariants.subtype, fun t => LinearMap.ext fun x => (x.property t).symm⟩
  obtain ⟨p, hp⟩ := IsSemisimpleRepresentation.leftInverse hs i Subtype.val_injective
  rw [Rho.roots, Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, Rho.invDim]
  suffices Module.End.maxGenEigenspace (V.ρ g) 1 = V.ρ.invariants by rw [this]
  ext x
  rw [Module.End.mem_maxGenEigenspace, one_smul]
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      have : x = 0 := by simpa using hn
      rw [this]; exact zero_mem _
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at hn
      let y : V.ρ.invariants := ⟨V.ρ g x - x, ih _ hn⟩
      have : y = 0 := by
        rw [← hp y]
        change p (V.ρ g x - x) = 0
        rw [map_sub, p.comm]
        exact sub_self _
      exact fixed x (sub_eq_zero.mp (congrArg Subtype.val this))
  · exact fun hx => ⟨1, by simpa [sub_eq_zero] using hx g⟩

/-! ## Geometric Frobenius -/

private lemma geometric (K : Type) [Field K] [Finite K] :
    ∃ σ : Galois K, (∀ a, σ a ^ Nat.card K = a) ∧ DenseRange (fun n : ℕ => σ ^ n) := by
  let := Fintype.ofFinite K
  let τ : Galois K := FiniteField.frobeniusAlgEquivOfAlgebraic K _
  obtain ⟨d, hd, hτ⟩ := BSD.LocalDegreeImpl.finite_degree_iso K (AlgebraicClosure K)
  let e := MulEquiv.ofBijective d hd
  let h := e.toEquiv.toHomeomorphOfContinuousClosed d.continuous d.continuous.isClosedMap
  have he : e.symm BSD.ZHat.gen = τ := by rw [← hτ]; exact e.symm_apply_apply _
  refine ⟨τ⁻¹, fun a => ?_, ?_⟩
  · have : τ (τ⁻¹ a) = a := τ.apply_symm_apply _
    rw [Nat.card_eq_fintype_card]
    exact (congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic K _) _).symm.trans this
  · convert! inv_surjective.denseRange.comp (e.symm.surjective.denseRange.comp
      BSD.ZHat.denseRange_pow_gen h.symm.continuous) continuous_inv using 1
    funext n
    exact (show τ⁻¹ ^ n = (e.symm (BSD.ZHat.gen ^ n))⁻¹ by rw [map_pow, he, inv_pow])

variable {K : Type} [Field K] {η : Spec (.of K) ⟶ X} {V : Rho (Galois K)}

private lemma geometric_lift [Subsingleton X] {σ : Galois K}
    (hσ : ∀ a, σ a ^ Nat.card K = a) (x : X) :
    Lift η x (Nat.card K) σ := by
  let R := AlgebraicClosure K
  let j := Spec.map (CommRingCat.ofHom (algebraMap K R)) ≫ η
  refine ⟨R, R, _, inferInstance, inferInstance, inferInstance, _,
    Algebra.id R, inferInstance, j, RingHom.id _,
    σ.toRingEquiv.toRingHom, σ.toRingEquiv.toRingHom, ?_,
    Subsingleton.elim .., fun _ => rfl, fun _ => rfl, fun r => ?_⟩
  · exact show Spec.map (𝟙 _) ≫ j = j by simp
  · exact (map_pow (IsLocalRing.residue R) (σ r) _).symm.trans (congrArg _ (hσ r))

private lemma count_twist [Finite K] (hw : Weak ℓ V.char)
    (σ : Galois K) (hd : DenseRange (fun n : ℕ => σ ^ n))
    (q : ℕ) (hc : cyclo K ℓ σ = (q : ℂ)⁻¹) (j : ℕ) :
    (V.roots σ).count ((q : ℂ) ^ j) = tateDim V ℓ j := by
  let χ := cyclo K ℓ ^ j
  have hh : Weak ℓ (V.twist χ).char :=
    (((cyclo_weak K ℓ).pow j).mul hw).congr fun g => (V.char_twist χ g).symm
  rw [tateDim, ← invariants (V.twist χ).semisimple_ss hh.soft_ss σ hd, Rho.roots_ss, Rho.roots_twist]
  have ne : χ σ ≠ 0 := ((Group.isUnit σ).map χ).ne_zero
  have : χ σ * (q : ℂ) ^ j = 1 := by
    have e : χ σ = ((q : ℂ) ^ j)⁻¹ := by simp [χ, hc]
    rw [e] at ne ⊢
    exact inv_mul_cancel₀ (by simpa using ne)
  rw [← this]
  exact (Multiset.count_map_eq_count' _ _ (fun _ _ => mul_left_cancel₀ ne) _).symm

public lemma solved (goal : LiftGoal) [Finite K] [IsIso η]
    (hne : ringChar K ≠ ℓ)
    (hg : Good Λ w)
    (hw : Weak ℓ V.char)
    (hu : ∀ x : CP X, Unram η V x)
    (hΛ : fiber η V = Λ) :
    Verdict Λ w V ℓ := by
  have h : Model η := Base.model (.inl ⟨inferInstance, inferInstance⟩)
  have := h.ft
  have : Subsingleton X := (inv η).isOpenEmbedding.injective.subsingleton
  let x := (CP.sole K).map η
  have : Nonempty X := ⟨x⟩
  have eq : x.q = Nat.card K := (CP.q_open ..).trans (CP.q_spec ..)
  obtain ⟨σ, hf, hd⟩ := geometric K
  have lift : Lift η x x.q σ := by rw [eq]; exact geometric_lift hf x.val
  refine ⟨_, orders hg x, ?_, fun j hj => ?_⟩
  · intro h
    exact (not_finite K).elim
  · have e : (edge X w : ℂ) = j := by rw [edge_sub, hj]; push_cast; ring
    rw [← hΛ, (goal η h x).2 _ (hu x) σ lift, eq, e, Complex.cpow_natCast]
    refine count_twist hw σ hd _ ?_ j
    rw [eq] at lift
    refine lift.cyclo_eq ?_
    obtain ⟨i, -⟩ := Spec.map_surjective (x.fromCP ≫ inv η)
    let : Algebra K (X.residueField x) := i.hom.toAlgebra
    rwa [← Algebra.ringChar_eq K (X.residueField x)]

end BSDSpec.Moon.Constant

end OAI.NumberTheory.BirchSwinnertonDyer
