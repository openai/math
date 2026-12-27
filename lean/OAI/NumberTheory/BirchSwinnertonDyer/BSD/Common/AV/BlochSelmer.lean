module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Yawl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.StrictLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochGood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Strict Selmer calculation on the Bloch coefficient

Application of the length calculation, using split and Kummer
classes from the prescribed markings. Also: local exponents
including crystalline cancellation; volume formula conditioned
on finiteness; and the primary finiteness criterion.

See also `P4.Relative.Arithmetic`, discharging finiteness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P4 Strict _root_.CategoryTheory CategoryTheory Function
open Module hiding Finite Injective
open scoped _root_.Matrix BSD.ModuleTop

variable (A : AV ℚ) [A.BlochSetup]
variable {p : Nat.Primes} {S : Finset Nat.Primes}
local notation "R" => ℤ_[p]
local notation "V" => GS.cof A.G
local notation "I" => Fin A.rank

lemma gSmall (g : ∀ q ∉ S, A.GoodAt (ratPlace q)) (hp : p ∈ S) : (V).Small S p :=
  Coeff.Small.of_good hp (fun q hq => G_goodAt (g q hq))

lemma gSmall_ex (p : Nat.Primes) : ∃ S, p ∈ S ∧ (V).Small S p := by
  obtain ⟨S, g, h⟩ := (A.eventually_off_good.and (Filter.eventually_ge_atTop {p})).exists
  have hp : p ∈ S := h (Finset.mem_singleton_self _)
  exact ⟨S, hp, A.gSmall g hp⟩

lemma gFlow : (V).Flow where
  fixed := A.G.cof_noCrisFixed
  h0 := A.G.cof_h0
  skeletal p := by
    obtain ⟨_, hp, h⟩ := A.gSmall_ex p
    exact (Coeff.skeletal_iff_three hp h).mpr
      (BlochArithmetic.bloch_three hp _ A _ (A.G.bark h)).1

lemma g_frost_iff (p : Nat.Primes) : (V).Frost p ↔ Finite (A.ShaPrimary p) := by
  obtain ⟨_, hp, h⟩ := A.gSmall_ex p
  exact (A.gFlow.frost_iff' hp h).trans (A.yawl_two_iff hp h)

lemma bow_marking (i) (p : Nat.Primes) (σ : GalAbs ℚ) :
    (A.marking i).bow p σ = (A.mark i).diff p (Pi.single (A.markIdx i) 1) σ := by
  have e : (A.marking i).star p = Pi.single (A.markIdx i) 1 := by
    funext j
    change ((A.marking i).lift j : ℤ_[p]) = _
    rw [marking_lift]; simp [Pi.single_apply]
  apply (A.marking i).inj_rep
  rw [Marking.bow_spec, e]
  change _ = (A.mark i).ι.matrix.castInt ℤ_[p] *ᵥ _
  rw [OneMotive.ι_matrix, OneMotive.castInt_inclMat, OneMotive.mulVec_inclMat, OneMotive.incl_diff]
  rfl

section
variable (hp : p ∈ S) (h : (GS.cof A.G).Small S p)
local notation "s" => A.G.yawl h
local notation "M" => Coeff.repS V h

abbrev gXi : A.MarkIdx → (s).Kh 1 :=
  fun i => Marking.xi (A.marking i) A.gFlow hp h

local notation "ξ" => gXi A hp h

lemma xi_split : (s).Split (ξ ∘ Sum.inl) := by
  refine Marking.split (Y := A.G.primary) A.gFlow hp h (fun i => A.marking (.inl i)) ((V).archBasis p A.basisPlus) (fun i => ?_)
  refine CRep.Z1.ext fun σ => ?_
  erw [CRep.coboundary_apply, (V).archBasis_apply p A.basisPlus i, bow_marking, mark_diff_inl]
  rfl

lemma xi_kummer (i) :
    (A.G.yawlIso hp h ((s).kn 1 ((ξ) i))).val = A.G.kummer p ((A.mark i).point ()) := by
  refine (congrArg ((M).inflateH1 (A.G.bark h)) ((A.marking i).xi_kn A.gFlow hp h)).trans ?_
  erw [(M).inflateH1_mk (A.G.bark h), eq_comm, A.G.kummer_eq_mk_iff]
  convert (A.mark i).diff_single_isKummer p () using 1
  funext σ
  change A.G.tateCofEquiv p ((A.marking i).prow _ _ _ (GalRam.proj ℚ S σ)) = _
  rw [Marking.prow_apply, bow_marking]

abbrev postGrid : (I → R) →ₗ[R] (s).Nh 1 :=
  ((s).kn 1).comp (nailgun p (ξ ∘ Sum.inr))

private lemma nsmul_symm {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module R X] [Module R Y] (e : X ≃ₗ[R] Y) (f : Z →+ Y)
    (m : ℕ) (x : X) (z : Z) (h : e x = f (m • z)) :
    x = m • e.symm (f z) :=
  e.injective (by rw [h, map_nsmul, map_nsmul, LinearEquiv.apply_symm_apply])

lemma postGrid_nail (i : I) :
    A.postGrid hp h (nail p i) = (2 : ℕ) • A.yawl_post hp h i := by
  rw [postGrid, LinearMap.comp_apply, pound, comp_apply]
  refine nsmul_symm (A.G.yawlIso hp h) (A.G.moor p) _ _ (A.liftJetty i) ?_
  exact Subtype.ext ((A.xi_kummer hp h _).trans (by rw [GS.moor_val, mark_point_inr]; rfl))

lemma marks_indep_inj : Injective (nailgun p ξ) :=
  Foredeck.joint_inj (A.G.regular_yawl hp h) ξ (A.xi_split hp h)
    (A.yawl_inj hp h _ 2 (by decide) (A.postGrid_nail hp h))

lemma strict_exponent [Finite (A.ShaPrimary p)] :
    (s).Stamp ξ (A.selIndex ∅ p) := by
  obtain ⟨f, k, e⟩ := A.yawl_one hp h
  refine Foredeck.joint_stamp (A.G.regular_yawl hp h) ξ (A.xi_split hp h)
    (A.yawl_two hp h).1 (A.gFlow.three hp h)
    (k.cost (A.postGrid hp h) 2 (by decide) (fun i => by rw [postGrid_nail, map_nsmul, e])) ?_
  let e3 := (s).ckThree.symm.trans (s).cnThree
  rw [selIndex_empty, val_selBeta, Nat.card_fin, A.G.alog_real h, (A.yawl_two hp h).2,
    alog_congr p e3.toEquiv, (A.yawl_three hp h).2]
  unfold alog
  abel

end

lemma marks_indep (p : Nat.Primes) :
    LinearIndependent ℚ_[p] (fun i => (A.marking i).z p) := by
  obtain ⟨_, hp, h⟩ := A.gSmall_ex p
  exact indep_inj (A.marks_indep_inj hp h) (A.gFlow.unfurl_inj hp h)
    (fun i => (congrArg _ (pound _ i)).trans ((A.marking i).xi_unfurl A.gFlow hp h))

/-- `m` is the Selmer index via strict classes/cost and changes of finite
local determinants (`IsSelmerIndex`). The condition in the complex
is also the completed bounded Kummer image (`GS.kelp_eq`). -/
abbrev IsSelIndex (S : Finset Nat.Primes) (p : Nat.Primes) (m : ℤ) :=
  IsSelmerIndex S p A.marking (A.selBasis p) m

lemma isSelIndex_of (g : ∀ p ∉ S, A.GoodAt (ratPlace p))
    (p : Nat.Primes) [Finite (A.ShaPrimary p)] :
    A.IsSelIndex S p (A.selIndex S p) := by
  have hp := Finset.mem_insert_self p S
  have h := A.gSmall (fun q hq => g q (fun k => hq (Finset.mem_insert_of_mem k))) hp
  refine ⟨A.gFlow, h, _, A.strict_exponent hp h, ?_⟩
  have k : (insert p S).filter (· ∈ S) = S := by ext; simp
  change _ = _ - ∑ q ∈ insert p S, (V).buoyFee p S (A.selBasis p) q
  rw [selIndex_sum, selIndex_empty, Finset.sum_congr rfl (A.buoyFee_g h g),
    ← Finset.sum_filter, k, Finset.sum_neg_distrib]
  abel

lemma tprod_selIndex [Finite A.Sha] (S : Finset Nat.Primes) :
    ∏' p : Nat.Primes, (p : ℝ) ^ A.selIndex S p = (A.selFactor S : ℝ) := by
  have h := (hasSum_rat_log _ (A.selFactor_pos S)).exp
  rw [← Real.exp_eq_exp_ℝ, Real.exp_log (by exact_mod_cast A.selFactor_pos S)] at h
  refine (h.congr_fun (fun p => ?_)).tprod_eq
  have := p.prop.pos
  rw [comp_apply, selIndex_eq, ← Real.log_zpow, Real.exp_log (by positivity)]

omit [A.BlochSetup] in
private lemma euler_product (S : Finset Nat.Primes) :
    ((‖A.euler.DS S 0‖ * ‖(GS.Gm ℚ).euler.DS S 0‖ ^ A.rank : ℝ) : ℂ) =
      A.euler.DS S 0 * (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) ^ A.rank := by
  have b : (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) = (GS.Gm ℚ).euler.DS S 0 :=
    Finset.prod_congr rfl (fun p _ => (D_zero_Gm p).symm)
  rw [b, ← norm_pow, ← norm_mul, Euler.DS, Euler.DS,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp_rw [← selEuler_eq]
  rw [← Rat.cast_prod, Complex.norm_ratCast,
    abs_of_pos (by exact_mod_cast Finset.prod_pos (fun i _ => A.selEuler_pos i)),
    Complex.ofReal_ratCast]

theorem punctured_volume_G [Finite A.Sha] {S : Finset Nat.Primes} (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    (∀ p, A.IsSelIndex S p (A.selIndex S p)) ∧
    A.perG.det ≠ 0 ∧
    HasFiniteSupport (A.selIndex S) ∧
    ((|A.perG.det| * ∏' p : Nat.Primes, (p : ℝ) ^ A.selIndex S p : ℝ) : ℂ) =
      A.B * A.euler.DS S 0 * (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) ^ A.rank := by
  refine ⟨fun p => A.isSelIndex_of g p, A.det_perG_ne_zero, A.finite_selIndex S, ?_⟩
  rw [tprod_selIndex, mul_comm, A.sel_factor_volume_good g, mul_assoc, mul_assoc,
    ← A.euler_product S, Complex.ofReal_mul]

lemma strict_volume_G [Finite A.Sha] :
    |A.perG.det| * (∏' p : Nat.Primes, (p : ℝ) ^ A.selIndex ∅ p) =
      (A.period * A.regulator * Nat.card A.Sha) / (A.torsCount * (A.dual.torsCount : ℝ)) := by
  rw [tprod_selIndex, selFactor, selBase, Finset.prod_empty, mul_one, Rat.cast_mul,
    Rat.cast_natCast, mul_comm, A.selBeta_mul_det]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
