module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral

/-!
# The auxiliary fiber and the two angular integrals

This develops the compact representation from `Tree.API.Core.Compact`,
including both the finite fiber algebra used in compressing operators
back to the graviton sector, and the angular generators.

* Vector Schwartz functions, inner product, rotations `R`.
* `spike s` embeds a scalar function into corner `s`, with the
  corresponding leg flips. `embed` is half the sum; `liftPair`
  precomposes with graviton-pair projection.
* Torus/Weyl/block-swap symmetries on the spikes. If an observation is
  invariant under these, it sees each spike as half `liftPair`;
  this gives the adjunction `ip_drop` on invariant vectors.
* `Admissible` operator and `compress`.
* Tame generators, weak differentiation.
* Angular averages `A`: symmetries and Legendre equation.

The averaged rotation `A` is even. Scalar Taylor estimates through the
fourth derivative, uniform for observations bounded by a Schwartz
seminorm, give the remainder estimates. Thus both singular integrals
converge, with loss at most eight. Algebraic properties of the operators
(both symmetry and adjointness) descend from equality of weak
bi-angular matrix elements at all angle pairs, since Casimirs themselves
are second Taylor coefficients.

Provides `MainAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix RealArith

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped FastComplex
open Spin

attribute [local irreducible] spn

section

/-! ## Inner product -/

def coord (i : Fi) (F : FibFn) : PairFn := fun C ↦ F C i

def size (F : FibFn) : ℝ := √(∑ i, norm2 (coord i F) ^ 2)

variable {F G : FibFn} {f g : PairFn}

theorem tame_coord (i) : TameOp 0 (coord i) :=
  tame_post (ContinuousLinearMap.proj i : Fib →L[ℂ] ℂ)

theorem rapid_coord (hF : Rapid F) (i) : Rapid (coord i F) := rapid_pi_iff.mp hF i

theorem size_nonneg (F) : 0 ≤ size F := Real.sqrt_nonneg _

theorem size_sq (F) : size F ^ 2 = ∑ i, norm2 (coord i F) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem size_le (F) : size F ≤ ∑ i, norm2 (coord i F) := by
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ ↦ norm2_nonneg _)
  rw [size_sq, pow_two, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i ↦ norm2 (coord i F)) (fun _ _ ↦ norm2_nonneg _) hi)
      (norm2_nonneg _)

theorem size_csmul (F) (c : ℂ) : size (c • F) = ‖c‖ * size F := by
  simp only [size, show ∀ i, coord i (c • F) = c • coord i F from fun _ ↦ rfl, norm2_smul,
    mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem size_smul (F) (c : ℝ) : size (c • F) = |c| * size F := by
  rw [← Complex.coe_smul, size_csmul, Complex.norm_real, Real.norm_eq_abs]

theorem ip_conj (F G) : conj (ip F G) = ip G F := by
  rw [ip, ip, ← integral_conj]
  exact integral_congr_ae (.of_forall fun C ↦ by
    dsimp only
    rw [← Complex.star_def, ← star_dotProduct])

section

variable [SchAPI]

theorem ip_sum (hF : Rapid F) (hG : Rapid G) :
    ip F G = ∑ i, ip2 (coord i F) (coord i G) := by
  unfold ip dotProduct
  rw [integral_finsetSum]
  · rfl
  · intro i _
    exact ((rapid_coord hF i).conj.mul (rapid_coord hG i)).integrable

theorem ip_self (hF : Rapid F) : ip F F = ↑(size F ^ 2) := by
  simp only [ip_sum hF hF, ip2_self, size_sq, Complex.ofReal_sum]

theorem obs_ip (hF : Rapid F) : CRapObs (ip F) :=
  (cRapObs_sum (s := Finset.univ) fun i _ ↦
    (cRapObs_ip2 (rapid_coord hF i)).comp (tame_coord i).toCRapOp).congr
    (fun _ hG ↦ (ip_sum hF hG).symm)

theorem obs_ip' (hG : Rapid G) : RapObs (fun F ↦ ip F G) :=
  ((obs_ip hG).toRapObs.post Complex.conjCLE.toContinuousLinearMap).congr
    (fun _ _ ↦ ip_conj ..)

theorem ip_le (hF : Rapid F) (hG : Rapid G) :
    ‖ip F G‖ ≤ size F * size G := by
  rw [ip_sum hF hG]
  refine (norm_sum_le_of_le _ (fun i _ ↦ (rapid_coord hF i).ip2_le (rapid_coord hG i))).trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg _) (size_nonneg _))
  rw [mul_pow, size_sq, size_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

theorem size_le_of_ip (hF : Rapid F) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ ⦃H⦄, Rapid H → ‖ip H F‖ ≤ size H * a) :
    size F ≤ a := by
  have e := h hF
  rw [ip_self hF, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), sq] at e
  rcases (size_nonneg F).eq_or_lt with he|hp
  · exact he ▸ ha
  · exact le_of_mul_le_mul_left e hp

theorem size_add (hF : Rapid F) (hG : Rapid G) :
    size (F+G) ≤ size F + size G := by
  apply size_le_of_ip (hF.add hG) (add_nonneg (size_nonneg _) (size_nonneg _))
  intro H hH
  rw [(obs_ip hH).add hF hG, mul_add]
  exact norm_add_le_of_le (ip_le hH hF) (ip_le hH hG)

theorem size_eq (hF : Rapid F) (hG : Rapid G) (h : ip F F = ip G G) :
    size F = size G :=
  (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    (Complex.ofReal_injective (by rw [← ip_self hF, ← ip_self hG, h]))

theorem size_est : ∃ C, 0 < C ∧ ∀ ⦃F⦄, Rapid F → size F ≤ C * spn (Module.finrank ℝ Pr + 1) F := by
  obtain ⟨C,hC,h⟩ := norm2_est (E := Pr)
  refine ⟨∑ _ : Fi, C, Finset.sum_pos (fun _ _ ↦ hC) Finset.univ_nonempty, fun F hF ↦ ?_⟩
  rw [Finset.sum_mul]
  exact (size_le F).trans <| Finset.sum_le_sum fun i _ ↦
    (h (rapid_coord hF i)).trans (mul_le_mul_of_nonneg_left (hF.spn_pi i _) hC.le)

end

/-! ## Smooth action -/

abbrev FM := Matrix Fi Fi ℂ

def rotRaw (d : Bool) (q : V 4) (C : Pr) : Pr :=
  flips (false,d) (mix (flips (false,d) C) (qmat q))

def repRaw (d : Bool) (q : V 4) : FM :=
  blocks (fun b ↦ if b = d then 1 else Spin.sym 8 (qmat q))

theorem lin_blocks : Lin blocks where
  map_add M N := by
    apply Matrix.ext; intro i k
    by_cases h : i.1 = k.1 <;> simp [blocks_apply, h]
  map_smul t M := by
    apply Matrix.ext; intro i k
    by_cases h : i.1 = k.1 <;> simp [blocks_apply, h]

theorem lin_qmat : Lin qmat :=
  ⟨qmat_add, fun t q ↦ by rw [qmat_smul, Complex.coe_smul]⟩

theorem bil_rotRaw (d) : Bil (rotRaw d) :=
  (bil_mix.flip.pre lin_qmat (lin_flips _)).post (lin_flips _)

theorem smooth_repRaw (d) : ContDiff ℝ ∞ (repRaw d) := by
  refine lin_blocks.contDiff.comp (contDiff_pi.mpr (fun b ↦ ?_))
  by_cases h : b = d
  · simpa only [ite_eq_left h] using (contDiff_const (c := (1 : CM (8+1))))
  · simpa only [ite_eq_right h] using contDiff_sym_qmat 8

theorem continuous_rot (d C) : Continuous (fun p ↦ rot d p C) :=
  ((bil_rotRaw d).left C).continuous.comp continuous_subtype_val

theorem continuous_rep (d) : Continuous (rep d) :=
  (smooth_repRaw d).continuous.comp continuous_subtype_val

theorem continuous_R (d) (hF : Continuous F) (C) :
    Continuous (fun p ↦ R d p F C) :=
  (bil_mulVec.contDiff (n := ∞)).continuous.comp
    ((continuous_rep d).prodMk (hF.comp
      (continuous_rot d C)))

theorem ortho_rot (d p) : Ortho (rot d p) :=
  ⟨lin_rot d p, pairing_rot d p⟩

theorem ip_R_R (d p F G) :
    ip (R d p F) (R d p G) = ip F G := by
  unfold ip
  conv_rhs => rw [← (ortho_rot d p).integral]
  simp only [R, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, rep_unitary, one_mulVec]

theorem ip_R (d p F G) :
    ip (R d p F) G = ip F (R d p⁻¹ G) := by
  rw [← ip_R_R d p F, ← R_mul, mul_inv_cancel, R_one]

theorem tame_matrix (M : FM) : TameOp 0 (fun (F : FibFn) C ↦ M *ᵥ F C) :=
  tame_post M.mulVecLin.toContinuousLinearMap

section

variable [SchAPI]

theorem rapAt_R {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {q : P → S3} (hq : ContDiff ℝ ∞ (fun x ↦ (q x).1))
    (d) (hF : Rapid F) (p : P) :
    RapAt (fun x ↦ R d (q x) F) p :=
  rapAt_bilin (rapAt_pre (.const hF p) (fun x ↦ lin_rot d (q x))
    (fun C ↦ ((bil_rotRaw d).left C).contDiff.comp hq) (ortho_rot ..).injective)
    bil_mulVec.bounded.toContinuousLinearMap ((smooth_repRaw d).comp hq)

theorem uTame_R (d) : UTame 0 (R d) := by
  have hm : UTame 0 (fun p (F : FibFn) C ↦ rep d p *ᵥ F C) := by
    apply UTame.of_cRapOp (fun p ↦ (tame_matrix _).toCRapOp)
    let L : FM →L[ℝ] Fib →L[ℝ] Fib := bil_mulVec.bounded.toContinuousLinearMap
    obtain ⟨b,hb⟩ := (isCompact_range
      (L.continuous.comp (continuous_rep d)).norm).bddAbove
    exact fun n ↦ ⟨b, fun p _ hF ↦ (hF.spn_post (L (rep d p)) n).trans
      (mul_le_mul_of_nonneg_right (hb (Set.mem_range_self p)) (spn_nonneg ..))⟩
  exact hm.comp (uTame_ortho (ortho_rot d))

theorem rapid_R (d p) (hF : Rapid F) : Rapid (R d p F) :=
  (uTame_R d).rapid p hF

theorem op_R (d p) : RapOp (R d p) := ((uTame_R d).cOp p).toRapOp

theorem size_R (d p) (hF : Rapid F) : size (R d p F) = size F :=
  size_eq (rapid_R d p hF) hF (ip_R_R ..)

end

theorem ortho_flipB : Ortho flipB := ortho_flips _

theorem ip_Swap_Swap (F G) : ip (Swap F) (Swap G) = ip F G := by
  unfold ip
  conv_rhs => rw [← ortho_flipB.integral]
  exact integral_congr_ae (.of_forall fun C ↦ sum_crossBlock
    (fun i ↦ conj (F (flipB C) i) * G (flipB C) i))

theorem ip_Swap (F G) : ip (Swap F) G = ip F (Swap G) := by
  rw [← ip_Swap_Swap (Swap F), Swap_Swap]

theorem tame_Swap [SchAPI] : TameOp 0 Swap :=
  tame_pi_iff.mpr fun i ↦ (tame_coord (crossBlock i)).comp ortho_flipB.tame

/-! ## Spike functions -/

/-- One corner of the finite fiber, value obtained by leg flips. -/
def spike (s : Signs) (f : PairFn) : FibFn :=
  fun C ↦ Pi.single (corner s) (f (flips s C))

theorem spike_apply (s f C i) :
    spike s f C i = if i = corner s then f (flips s C) else 0 :=
  Pi.single_apply ..

theorem embed_eq (f) : embed f = (2:ℝ)⁻¹ • ∑ s, spike s f := by
  funext C i
  simp only [Pi.smul_apply, Finset.sum_apply, spike_apply, embed, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [div_eq_inv_mul]

theorem tame_drop : TameOp 0 dropPair :=
  (tame_coord (corner noFlips)).op_smul 2

theorem ip_spike (s f F) :
    ip (spike s f) F = ip2 f (fun C ↦ F (flips s C) (corner s)) := by
  unfold ip ip2
  conv_rhs => rw [← (ortho_flips s).integral]
  simp [dotProduct, spike_apply, apply_ite (conj : ℂ → ℂ), ite_mul]

theorem ip_spike_drop (f F) :
    ip2 f (dropPair F) = (2:ℝ) • ip (spike noFlips f) F := by
  rw [ip_spike, Complex.real_smul, Complex.ofReal_ofNat]
  exact ip2_smul_right ..

theorem Swap_spike (s f) :
    Swap (spike s f) = spike (s.1, !s.2) f := by
  have h (C) : flips s (flipB C) = flips (s.1, !s.2) C := by
    rcases s with ⟨a, _|_⟩
    · rfl
    · exact Prod.ext rfl (flip_flip _)
  funext C i
  rw [Swap, swapFib, spike_apply, spike_apply, ← crossBlock_corner, h]
  simp only [Involutive.eq_iff crossBlock_crossBlock]

section

variable [SchAPI]

theorem tame_spike (s) : TameOp 0 (spike s) :=
  (tame_post (ContinuousLinearMap.single ℂ (fun _ : Fi ↦ ℂ) (corner s))).comp
    (ortho_flips s).tame

theorem tame_embed : TameOp 0 embed :=
  ((tame_sum (s := Finset.univ) fun s _ ↦ tame_spike s).op_smul
    ((2:ℝ)⁻¹ : ℝ)).congr (fun f _ ↦ by rw [Complex.coe_smul, embed_eq f])

theorem tame_lift : TameOp 0 liftPair := tame_embed.comp tame_project

theorem rapid_spike (hf : Rapid f) (s) : Rapid (spike s f) :=
  (tame_spike s).rapid hf

theorem rapid_embed (hf : Rapid f) : Rapid (embed f) := tame_embed.rapid hf

theorem rapid_lift (hf : Rapid f) : Rapid (liftPair f) := tame_lift.rapid hf

theorem size_spike (hf : Rapid f) (s) : size (spike s f) = norm2 f := by
  apply (sq_eq_sq₀ (size_nonneg _) (norm2_nonneg _)).mp
  apply Complex.ofReal_injective
  rw [← ip_self (rapid_spike hf s), ip_spike, ← ip2_self]
  simp [spike_apply]

theorem obs_embed {o : FibFn → ℂ} (ho : RapObs o) (hf : Rapid f) :
    o (embed f) = (2:ℝ)⁻¹ • ∑ s, o (spike s f) := by
  have r : ∀ s ∈ Finset.univ, Rapid (spike s f) := fun s _ ↦ rapid_spike hf s
  rw [embed_eq, ho.smul _ (rapid_sum r), ho.sum r]

theorem op_embed {T : FibOp} (hT : RapOp T) (hf : Rapid f) :
    T (embed f) = (2:ℝ)⁻¹ • ∑ s, T (spike s f) := by
  have r : ∀ s ∈ Finset.univ, Rapid (spike s f) := fun s _ ↦ rapid_spike hf s
  rw [embed_eq, hT.smul _ (rapid_sum r), hT.sum r]

end

/-! ## Action on spikes

`rep_move`: when a corner coefficient has unit modulus,
unitarity already determines that entire column.
-/

private theorem rep_move {d p i k z}
    (he : rep d p i k = z) (hz : ‖z‖ = 1) (w : ℂ) :
    rep d p *ᵥ Pi.single k w = Pi.single i (z * w) := by
  have hu : ∑ m, ‖rep d p m k‖ ^ 2 = 1 := by
    have E := congrArg (fun M : FM ↦ M k k) (rep_unitary d p)
    apply Complex.ofReal_injective
    simpa only [mul_apply, conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      one_apply_eq, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] using E
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), he, hz, one_pow,
    add_eq_right, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hu
  rw [mulVec_single]
  funext l
  change rep d p l k * w = _
  rw [Pi.single_apply]
  split
  · subst l; rw [he]
  · rename_i hne
    have h := hu l (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ l⟩)
    rw [sq_eq_zero_iff, norm_eq_zero] at h
    rw [h, zero_mul]

def sector (s : Signs) := xor s.1 s.2

def pole (s : Signs) : Fin 2 := if s.1 then 1 else 0

theorem spin_corner (p : S3) (s t : Signs) :
    S3.spin 8 p (corner t).2 (corner s).2 = qmat p.1 (pole t) (pole s) ^ 8 := by
  simp only [corner, pole]
  split <;> split
  · exact S3.spin_last_last ..
  · exact S3.spin_last_zero ..
  · exact S3.spin_zero_last ..
  · exact S3.spin_zero_zero ..

theorem rep_corner (d p t s) :
    rep d p (corner t) (corner s) =
      if sector t = sector s then
        if sector t = d then (if t = s then 1 else 0)
        else qmat p.1 (pole t) (pole s) ^ 8
      else 0 := by
  rw [rep, blocks_apply]
  change (if sector t = sector s then block d p (sector t) (corner t).2 (corner s).2 else 0) = _
  split
  · rename_i h
    unfold block
    split
    · rw [one_apply]
      simp only [show (corner t).2 = (corner s).2 ↔ t = s from
        ⟨fun e ↦ corner_injective (Prod.ext h e), fun e ↦ e ▸ rfl⟩]
    · rw [spin_corner]
  · rfl

def legAngles (d : Bool) (u : ℝ) : ℝ × ℝ := (u, if d then u else -u)

def slotAngles (s : Signs) (d : Bool) (u : ℝ) := signsAct s (legAngles d u)

theorem rot_turn (d u C) : rot d (turn u) C = phases (legAngles d u) C := by
  cases d; exact rot_turn_x ..; exact rot_turn_y ..

theorem rep_turn_corner (d u s) :
    rep d (turn u) (corner s) (corner s) =
      character weights (slotAngles s d u) := by
  rw [rep_corner, qmat_turn]
  rcases s with ⟨_|_,_|_⟩ <;> cases d <;>
    simp [pole, sector, character, weights, slotAngles, legAngles, signsAct, ← cis_nat_mul]
    <;> congr 1 <;> rarith

theorem R_turn_spike (d u s f) :
    R d (turn u) (spike s f) =
      spike s (twist weights (slotAngles s d u) f) := by
  funext C
  rw [R, spike, rep_move (rep_turn_corner ..) (norm_character ..), rot_turn, flips_phases]
  rfl

theorem weight_spike (hf : Charged weights f) (s) : WeightZero (spike s f) :=
  fun d u ↦ by rw [R_turn_spike, hf]

theorem exists_slotAngles (s) (t : ℝ × ℝ) :
    ∃ a b, t = slotAngles s false a + slotAngles s true b := by
  let u := signsAct s t
  have he : t = signsAct s u := (signsAct_signsAct ..).symm
  rw [he]
  refine ⟨(u.1 - u.2)/2, (u.1 + u.2)/2, ?_⟩
  simp only [slotAngles, signsAct, legAngles, Bool.false_eq_true, ↓reduceIte, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> unfold signAct <;> split <;> rarith

theorem spike_twist (s t f) :
    ∃ a b, spike s (twist weights t f) =
      R false (turn a) (R true (turn b) (spike s f)) := by
  obtain ⟨a,b,rfl⟩ := exists_slotAngles s t
  exact ⟨a,b,by rw [R_turn_spike, R_turn_spike, twist_add]⟩

theorem rep_j_corner (s : Signs) :
    rep false j (corner s.swap) (corner s) = 1 := by
  rw [rep_corner, qmat_ab]
  rcases s with ⟨_|_,_|_⟩ <;>
    norm_num [sector, pole, mat2_10, mat2_01]

theorem charged_even₁ (hf : Charged weights f) (a b) : f (-a,b) = f (a,b) := by
  simpa [phases, phase_pi, phase_zero, character_weights, show (-1:ℂ)^4=1 by norm_num]
    using hf.phases_eq (π,0) (a,b)

theorem R_j_spike (hf : Charged weights f) (s) :
    R false j (spike s f) = spike s.swap (exchange f) := by
  funext C
  rw [R, spike, rep_move (rep_j_corner s) (norm_one), one_mul, rot_j_x, flips,
    (lin_mirror _).map_neg, charged_even₁ hf]
  rfl

theorem signs_sum {M : Type*} [AddCommMonoid M] (g : Signs → M) :
    ∑ s, g s = g (false,false) + g (false,true) + g (true,false) + g (true,true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ac_rfl

section

variable [SchAPI]

theorem Swap_embed (hf : Rapid f) : Swap (embed f) = embed f := by
  rw [op_embed tame_Swap.toRapOp hf, embed_eq, signs_sum, signs_sum]
  simp only [Swap_spike, Bool.not_true, Bool.not_false]
  ac_rfl

theorem R_j_embed (hf : Rapid f) (hc : Charged weights f) :
    R false j (embed f) = embed (exchange f) := by
  rw [op_embed (op_R ..) hf, embed_eq, signs_sum, signs_sum]
  simp only [R_j_spike hc, Prod.swap_prod_mk]
  ac_rfl

theorem weight_embed (hf : Rapid f) (hc : Charged weights f) :
    WeightZero (embed f) := by
  intro d u
  rw [op_embed (op_R ..) hf, embed_eq]
  simp only [weight_spike hc _ d u]

theorem invariant_embed (hf : Rapid f) (hc : Charged weights f) (he : exchange f = f) :
    Invariant (embed f) := by
  have hx : R false j (embed f) = embed f := by rw [R_j_embed hf hc, he]
  refine ⟨weight_embed hf hc, Swap_embed hf, ?_⟩
  rintro (_|_)
  · exact hx
  · rw [← Swap_embed hf, R_swap, Bool.not_true, hx]

theorem invariant_lift (hf : Rapid f) : Invariant (liftPair f) :=
  invariant_embed (rapid_project hf) (charged_project hf.continuous) (exchange_project _)

/-! ## Invariant observations

Torus invariance already sees the charged part of a spike. Adding
`R_x(j)`, on a sum or a symmetric slot we can also symmetrize.
This suffices to replace `liftPair` with `embed`.

With `Swap` too, every spike gives the same observation on a projected
input. In particular on the principal spike we can project at will,
and half the sum is twice that spike.
-/

structure BiFixed (o : FibFn → ℂ) : Prop extends RapObs o where
  turn_fixed ⦃F : FibFn⦄ : Rapid F → ∀ d u, o (R d (turn u) F) = o F
  weyl_fixed ⦃F : FibFn⦄ : Rapid F → o (R false j F) = o F

structure FullFixed (o : FibFn → ℂ) : Prop extends BiFixed o where
  swap_fixed ⦃F : FibFn⦄ : Rapid F → o (Swap F) = o F

variable {o : FibFn → ℂ}

namespace BiFixed

theorem spike_ch (h : BiFixed o) (hf : Rapid f) (s) :
    o (spike s (projectCh f)) = o (spike s f) := by
  refine (twirl_projectAs weights).obs (h.toRapObs.comp (tame_spike s).toRapOp) hf ?_
  intro t
  obtain ⟨a,b,e⟩ := spike_twist s t f
  rw [e, h.turn_fixed (rapid_R _ _ (rapid_spike hf s)), h.turn_fixed (rapid_spike hf s)]

theorem spike_exchange (h : BiFixed o) (hf : Rapid f) (s : Signs) :
    o (spike s.swap (exchange f)) = o (spike s f) := by
  rw [← h.spike_ch (rapid_exchange hf), ← h.spike_ch hf,
    projectCh_exchange, ← R_j_spike (charged_projectCh hf.continuous)]
  exact h.weyl_fixed (rapid_spike (rapid_projectCh hf) s)

theorem embed_ch (h : BiFixed o) (hf : Rapid f) : o (embed (projectCh f)) = o (embed f) := by
  rw [obs_embed h.toRapObs (rapid_projectCh hf), obs_embed h.toRapObs hf]
  simp only [h.spike_ch hf]

theorem embed_exchange (h : BiFixed o) (hf : Rapid f) :
    o (embed (exchange f)) = o (embed f) := by
  rw [← h.embed_ch (rapid_exchange hf), ← h.embed_ch hf, projectCh_exchange,
    ← R_j_embed (rapid_projectCh hf) (charged_projectCh hf.continuous)]
  exact h.weyl_fixed (rapid_embed (rapid_projectCh hf))

private theorem sym {p : PairFn → ℂ} (hp : RapObs p) (hf : Rapid f)
    (he : p (exchange f) = p f) :
    p (symmetrize f) = p f := by
  have e : symmetrize f = (2:ℝ)⁻¹ • (f + exchange f) := by
    rw [symmetrize, ← Complex.coe_smul ((2:ℝ)⁻¹), Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [e, hp.smul _ (hf.add (rapid_exchange hf)), hp.add hf (rapid_exchange hf),
    he, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem lift_eq (h : BiFixed o) (hf : Rapid f) :
    o (liftPair f) = o (embed f) :=
  (sym (h.toRapObs.comp tame_embed.toRapOp) (rapid_projectCh hf)
    (h.embed_exchange (rapid_projectCh hf))).trans (h.embed_ch hf)

end BiFixed

namespace FullFixed

theorem spike_eq (h : FullFixed o) (hf : Rapid f) (s) :
    o (spike s f) = o (spike noFlips f) := by
  have e {g} (hg : Rapid g) (b) : o (spike (b,true) g) = o (spike (b,false) g) := by
    simpa only [Swap_spike, Bool.not_false] using h.swap_fixed (rapid_spike hg (b,false))
  have a : o (spike (true,false) f) = o (spike noFlips f) := by
    rw [← h.spike_exchange hf (true,false)]
    exact (e (rapid_exchange hf) false).trans (h.spike_exchange hf noFlips)
  rcases s with ⟨_|_,_|_⟩
  · rfl
  · exact e hf false
  · exact a
  · exact (e hf true).trans a

theorem lift_spike (h : FullFixed o) (hf : Rapid f) :
    o (liftPair f) = (2:ℝ) • o (spike noFlips f) := by
  rw [h.lift_eq hf, obs_embed h.toRapObs hf]
  conv_lhs => enter [2,2,s]; rw [h.spike_eq hf s]
  rw [signs_sum]
  module

end FullFixed

theorem fixed_ip (hF : Rapid F) (hi : Invariant F) : FullFixed (ip F) where
  toRapObs := (obs_ip hF).toRapObs
  turn_fixed G _ d u :=
    (congrArg (fun H ↦ ip H (R d (turn u) G)) (hi.weight d u).symm).trans (ip_R_R ..)
  weyl_fixed G _ := by
    simpa only [hi.weyl] using ip_R_R false j F G
  swap_fixed G _ := by
    simpa only [hi.swap] using ip_Swap_Swap F G

theorem ip_drop (hf : Rapid f) (hF : Rapid F) (hi : Invariant F) :
    ip2 f (dropPair F) = ip (liftPair f) F := by
  rw [ip_spike_drop, ← ip_conj F, ← ip_conj F (liftPair f),
    (fixed_ip hF hi).lift_spike hf, Complex.real_smul, Complex.real_smul, map_mul,
    Complex.conj_ofReal]

omit [SchAPI] in
theorem lift_project (hf : Rapid f) : liftPair (project f) = liftPair f := by
  rw [liftPair, project_project hf.continuous]; rfl

omit [SchAPI] in
theorem rapid_drop (hF : Rapid F) : Rapid (dropPair F) := tame_drop.rapid hF

theorem project_drop (hF : Rapid F) (hi : Invariant F) :
    project (dropPair F) = dropPair F := by
  apply ip2_ext (rapid_project (rapid_drop hF)) (rapid_drop hF)
  intro f hf
  rw [← ip2_project hf (rapid_drop hF),
    ip_drop (rapid_project hf) hF hi, ip_drop hf hF hi, lift_project hf]

theorem ip_lift (hf : Rapid f) (hg : Rapid g) :
    ip (liftPair f) (liftPair g) = ip2 f (project g) := by
  rw [← ip_drop hf (rapid_lift hg) (invariant_lift hg), liftPair, dropPair_embed]

theorem size_lift (hf : Rapid f) : size (liftPair f) ≤ norm2 f := by
  refine le_trans (b := norm2 (project f)) ?_ (norm2_project hf)
  apply le_of_sq_le_sq _ (norm2_nonneg _)
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [← ip_self (rapid_lift hf), ip_lift hf hf, ← ip2_self, ip2_project hf (rapid_project hf),
    project_project hf.continuous]

end

/-! ## Pair symmetries

Any scalar operator commuting with orthogonal total-preserving changes
of variables (and projection) acts componentwise on the fiber,
still commuting with the rotations. Use this for chirps and SFT.
-/

structure CommonSym (K : PairOp) : Prop extends CRapOp K where
  comm_project ⦃f : PairFn⦄ : Rapid f → K (project f) = project (K f)
  comm_ortho ⦃L : Pr → Pr⦄ : Ortho L → (∀ C, total (L C) = total C) →
    ∀ ⦃f⦄, Rapid f → K (fun C ↦ f (L C)) = fun C ↦ K f (L C)

def amplify (K : PairOp) : FibOp := fun F C i ↦ K (coord i F) C

theorem commonSym_pairChirp [SchAPI] (x) : CommonSym (pairChirp x) where
  toCRapOp := cRapOp_pairChirp x
  comm_project _ _ := (project_pairChirp ..).symm
  comm_ortho _ _ h f _ := funext fun C ↦ by simp only [pairChirp, h]

theorem commonSym_SFT [SchAPI] : CommonSym SFT where
  toCRapOp := tame_SFT.toCRapOp
  comm_project _ hf := (project_SFT hf).symm
  comm_ortho _ h _ f _ := h.SFT_comp f

namespace CommonSym

variable {K : PairOp}

theorem amp (h : CommonSym K) : RapOp (amplify K) :=
  rapOp_pi_iff.mpr fun i ↦ h.toRapOp.comp (tame_coord i).toRapOp

theorem drop (h : CommonSym K) (hF : Rapid F) :
    K (dropPair F) = dropPair (amplify K F) :=
  h.csmul 2 (rapid_coord hF (corner noFlips))

theorem spike_amp (h : CommonSym K) (hf : Rapid f) (s) :
    amplify K (spike s f) = spike s (K f) := by
  funext C i
  unfold amplify coord
  simp only [spike_apply]
  by_cases hi : i = corner s
  · simp only [ite_eq_left hi]
    exact congrFun (h.comm_ortho (ortho_flips s) (total_flips s) hf) C
  · simp only [ite_eq_right hi]
    exact congrFun h.toRapOp.zero C

variable [SchAPI]

theorem embed_amp (h : CommonSym K) (hf : Rapid f) :
    amplify K (embed f) = embed (K f) := by
  rw [op_embed h.amp hf, embed_eq]
  simp only [h.spike_amp hf]

theorem lift (h : CommonSym K) (hf : Rapid f) :
    liftPair (K f) = amplify K (liftPair f) := by
  unfold liftPair
  rw [h.embed_amp (rapid_project hf), h.comm_project hf]

theorem amp_R (h : CommonSym K) (d p) (hF : Rapid F) :
    amplify K (R d p F) = R d p (amplify K F) := by
  funext C i
  let f j := fun D ↦ F (rot d p D) j
  have hr j : Rapid (f j) := (ortho_rot d p).rapid (rapid_coord hF j)
  have e : coord i (R d p F) = ∑ j, rep d p i j • f j :=
    funext fun D ↦ by rw [Finset.sum_apply]; rfl
  rw [amplify, e, h.toRapOp.sum (fun j _ ↦ (hr j).smul (rep d p i j)), Finset.sum_apply]
  rw [R, mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [h.csmul _ (hr j), Pi.smul_apply]
  exact congrArg ((rep d p i j) * ·) (congrFun
    (h.comm_ortho (ortho_rot d p) (total_rot d p) (rapid_coord hF j)) C)

end CommonSym

/-! ## Compression theorem -/

structure Admissible (T : FibOp) : Prop extends CRapOp T where
  invariant ⦃F : FibFn⦄ : Rapid F → Invariant F → Invariant (T F)
  adjoint ⦃F G : FibFn⦄ : Rapid F → Rapid G → ip (T F) G = ip F (T G)
  comm ⦃S : FibOp⦄ : RapOp S →
    (∀ d p ⦃F⦄, Rapid F → S (R d p F) = R d p (S F)) →
    ∀ ⦃F⦄, Rapid F → T (S F) = S (T F)

theorem tame_compress [SchAPI] {T : FibOp} {k : ℕ} (h : TameOp k T) :
    TameOp k (compress T) := by
  rw [← zero_add k]
  exact tame_drop.comp (h.comp tame_lift)

namespace Admissible

variable [SchAPI] {T : FibOp}

theorem compress_common {K : PairOp} (h : Admissible T)
    (hK : CommonSym K) (hf : Rapid f) :
    compress T (K f) = K (compress T f) := by
  unfold compress
  rw [hK.lift hf, h.comm hK.amp (fun d p _ ↦ hK.amp_R d p) (rapid_lift hf),
    hK.drop (h.rapid (rapid_lift hf))]

theorem pair (h : Admissible T) : IsPairOp (compress T) where
  toCRapOp := tame_drop.toCRapOp.comp (h.toCRapOp.comp tame_lift.toCRapOp)
  project_in _ hf := by rw [compress, lift_project hf]; rfl
  project_out _ hf := project_drop (h.rapid (rapid_lift hf))
    (h.invariant (rapid_lift hf) (invariant_lift hf))
  chirp x _ hf := h.compress_common (commonSym_pairChirp x) hf
  sft _ hf := h.compress_common commonSym_SFT hf

theorem form_eq (h : Admissible T) (hf : Rapid f) (hg : Rapid g) :
    form (compress T) f g = ip (liftPair g) (T (liftPair f)) :=
  ip_drop hg (h.rapid (rapid_lift hf))
    (h.invariant (rapid_lift hf) (invariant_lift hf))

theorem herm (h : Admissible T) : Hermitian (compress T) := by
  intro f g hf hg
  rw [h.form_eq hf hg, h.form_eq hg hf, ip_conj, h.adjoint (rapid_lift hg) (rapid_lift hf)]

/-- Only spike one side; useful when just the principal spike is a
quasimode. -/
theorem form_spike (h : Admissible T) (hf : Rapid f) (hg : Rapid g) :
    form (compress T) f g = (2:ℝ) • ip (liftPair g) (T (spike noFlips f)) := by
  rw [h.herm hf hg, form, compress, ip_spike_drop,
    Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
    ip_conj, h.adjoint (rapid_lift hg) (rapid_spike hf _)]

end Admissible

/-! ## Generators -/

def tip (r : ℝ) : V 4 := quat 0 ((1/2 : ℂ) * cis r)

def field (d : Bool) (r : ℝ) : Pr → Pr := rotRaw d (tip r)

def spinField (d : Bool) (r : ℝ) : FM :=
  fderiv ℝ (repRaw d) oneQ (tip r)

theorem lin_field (d r) : Lin (field d r) := (bil_rotRaw d).right _

theorem tip_eq (r) : tip r = Real.cos r • tip 0 + Real.sin r • tip (π/2) := by
  change uncurry quat (0, _) = Real.cos r • uncurry quat (0, 1 / 2 * cis 0) +
    Real.sin r • uncurry quat (0, 1 / 2 * cis (π/2))
  rw [← lin_quat.map_smul, ← lin_quat.map_smul, ← lin_quat.map_add,
    cis_zero, cis_pi_div_two, cis_def, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, Complex.real_smul]
  congr 2
  ring

theorem deriv_arc (r) : HasDerivAt (fun t ↦ (arc t r).1) (tip r) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).div_const 2
  have ha : HasDerivAt (fun t ↦ (Real.cos (t/2) : ℂ)) 0 0 := by
    simpa using h.cos.ofReal_comp
  have hb : HasDerivAt (fun t ↦ (Real.sin (t/2) : ℂ)) (1/2) 0 := by
    simpa using h.sin.ofReal_comp
  exact lin_quat.clm.hasFDerivAt.comp_hasDerivAt _
    (ha.prodMk (hb.mul_const (cis r)))

theorem deriv_rot (d r C) :
    HasDerivAt (fun t ↦ rot d (arc t r) C) (field d r C) 0 :=
  ((bil_rotRaw d).left C).clm.hasFDerivAt.comp_hasDerivAt _ (deriv_arc r)

theorem deriv_rep (d r) :
    HasDerivAt (fun t ↦ rep d (arc t r)) (spinField d r) 0 := by
  have e := ((smooth_repRaw d).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (deriv_arc r)
  rw [arc_zero] at e
  exact e

theorem gen_eq (d r) (hF : Rapid F) (C) :
    gen d r F C = spinField d r *ᵥ F C + fderiv ℝ F C (field d r C) := by
  have h := (hF.differentiable _).hasFDerivAt.comp_hasDerivAt _ (deriv_rot d r C)
  have e := ((bil_mulVec.bounded.hasFDerivAt _).comp_hasDerivAt _
    ((deriv_rep d r).prodMk h)).deriv
  simp only [IsBoundedBilinearMap.deriv_apply, Function.comp_apply, uncurry, arc_zero,
    rep_one, rot_one, one_mulVec] at e
  exact e.trans (add_comm ..)

theorem gen_split (d r) (hF : Rapid F) :
    gen d r F = Real.cos r • gen d 0 F + Real.sin r • gen d (π/2) F := by
  funext C
  simp only [Pi.add_apply, Pi.smul_apply, gen_eq _ _ hF, field, spinField]
  rw [tip_eq r, (bil_rotRaw d).add_left, (bil_rotRaw d).smul_left, (bil_rotRaw d).smul_left]
  simp only [map_add, map_smul, add_mulVec, smul_mulVec]
  module

variable [SchAPI]

theorem tame_gen (d r) : TameOp 2 (gen d r) :=
  (((tame_matrix (spinField d r)).mono (Nat.zero_le _)).op_add
    (lin_field d r).tame_field).congr (fun _ hF ↦ (funext (gen_eq _ _ hF)).symm)

theorem rapid_gen (d r) (hF : Rapid F) : Rapid (gen d r F) :=
  (tame_gen d r).rapid hF

theorem uTame_gen (d) : UTame 2 (gen d) := by
  have hc (r) : ‖(Real.cos r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one r
  have hs (r) : ‖(Real.sin r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one r
  apply (((tame_gen d 0).const.op_smul_bdd hc).op_add
    ((tame_gen d (π/2)).const.op_smul_bdd hs)).congr
  intro r F hF
  rw [Complex.coe_smul, Complex.coe_smul, ← gen_split _ _ hF]

theorem tame_genSq (d r) : TameOp 4 (genSq d r) :=
  (tame_gen d r).comp (tame_gen d r)

theorem tame_Cas (d) : TameOp 4 (Cas d) :=
  ((tame_genSq d 0).op_add (tame_genSq d (π/2))).op_neg

theorem rapid_Cas (d) (hF : Rapid F) : Rapid (Cas d F) :=
  (tame_Cas d).rapid hF

theorem genSq_split (d r) (hF : Rapid F) :
    genSq d r F + genSq d (r + π/2) F = -Cas d F := by
  have hr := rapid_gen d 0 hF
  have hs := rapid_gen d (π/2) hF
  have e (t) : genSq d t F =
      Real.cos t • (Real.cos t • genSq d 0 F + Real.sin t • gen d 0 (gen d (π/2) F))
      + Real.sin t • (Real.cos t • gen d (π/2) (gen d 0 F) + Real.sin t • genSq d (π/2) F) := by
    rw [genSq, gen_split _ _ (rapid_gen d t hF), gen_split d t hF,
      (tame_gen d 0).add (hr.smul _) (hs.smul _), (tame_gen d _).add (hr.smul _) (hs.smul _),
      (tame_gen d _).smul _ hr, (tame_gen d _).smul _ hs, (tame_gen d _).smul _ hr,
      (tame_gen d _).smul _ hs]
    rfl
  rw [e, e (r+π/2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Cas, neg_neg]
  conv_rhs =>
    rw [← one_smul ℝ (_ + _), ← Real.cos_sq_add_sin_sq r]
  module

/-! ## Weak differentiation -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {o : FibFn → E}

omit [SchAPI] in
private theorem smooth_curry {f : ℝ → ℝ → V 4}
    (h : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ f p.1 p.2)) (r) :
    ContDiff ℝ ∞ (fun t ↦ f t r) :=
  h.comp (contDiff_id.prodMk (contDiff_const (c := r)))

omit [SchAPI] in
theorem smooth_meridian (r) : ContDiff ℝ ∞ (fun t ↦ (arc t r).1) :=
  smooth_curry (f := fun t u ↦ (arc t u).1) contDiff_arc r

theorem rapAt_arc (d r) (hF : Rapid F) (t) :
    RapAt (fun t ↦ R d (arc t r) F) t :=
  rapAt_R (q := fun t ↦ arc t r) (smooth_meridian r) d hF t

theorem smooth_arc (ho : RapObs o) (d r) (hF : Rapid F) :
    ContDiff ℝ ∞ (fun t ↦ o (R d (arc t r) F)) :=
  contDiff_iff_contDiffAt.mpr (fun t ↦ ho.smooth_param (rapAt_arc d r hF t))

theorem deriv_arc_zero (ho : RapObs o) (d r) (hF : Rapid F) :
    deriv (fun t ↦ o (R d (arc t r) F)) 0 = o (gen d r F) :=
  ho.fderiv_param (rapAt_arc d r hF 0) 1

theorem deriv_obs_arc (ho : RapObs o) (d r) (hF : Rapid F) :
    deriv (fun t ↦ o (R d (arc t r) F)) =
      fun t ↦ o (R d (arc t r) (gen d r F)) := by
  funext t
  have h := deriv_arc_zero (ho.comp (op_R d (arc t r))) d r hF
  simp -proj only [← R_mul, ← arc_add] at h
  rw [deriv_comp_const_add (fun u ↦ o (R d (arc u r) F)), add_zero] at h
  exact h

theorem second_arc (ho : RapObs o) (d r) (hF : Rapid F) :
    iteratedDeriv 2 (fun t ↦ o (R d (arc t r) F)) =
      fun t ↦ o (R d (arc t r) (genSq d r F)) := by
  rw [iteratedDeriv_succ', deriv_obs_arc ho d r hF, iteratedDeriv_one]
  exact deriv_obs_arc ho d r (rapid_gen d r hF)

theorem fourth_arc (ho : RapObs o) (d r) (hF : Rapid F) :
    iteratedDeriv 4 (fun t ↦ o (R d (arc t r) F)) =
      fun t ↦ o (R d (arc t r) (genSq d r (genSq d r F))) := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_obs_arc ho d r hF,
    deriv_obs_arc ho d r (rapid_gen d r hF)]
  exact second_arc ho d r ((tame_genSq d r).rapid hF)

/-! ## The angular average -/

omit [SchAPI] [CompleteSpace E] in
theorem integral_arc_shift (t u) (f : S3 → E) :
    ∫ r, f (arc t (r+u)) ∂angle = ∫ r, f (arc t r) ∂angle :=
  integral_angle_add ((arc_periodic t).comp f) u

omit [SchAPI] [CompleteSpace E] in
theorem integral_arc_inv (t) (f : S3 → E) :
    ∫ r, f ((arc t r)⁻¹) ∂angle = ∫ r, f (arc t r) ∂angle := by
  simpa only [arc_add_pi, arc_neg] using integral_arc_shift t π f

theorem rapInt_R (d t) (hF : Rapid F) :
    RapInt (fun r ↦ R d (arc t r) F) angle :=
  ((uTame_R d).pre _).rapInt hF fun C ↦
    ((continuous_R d hF.continuous C).comp
      (continuous_arc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable

theorem uTame_A (d) : UTame 0 (A d) :=
  ((uTame_R d).pre (uncurry arc)).integrate
    (fun t _ hF ↦ (rapInt_R d t hF).meas)

theorem rapid_A (d t) (hF : Rapid F) : Rapid (A d t F) := (uTame_A d).rapid _ hF

theorem op_A (d t) : RapOp (A d t) := ((uTame_A d).cOp t).toRapOp

theorem obs_A (ho : RapObs o) (d t) (hF : Rapid F) :
    o (A d t F) = ∫ r, o (R d (arc t r) F) ∂angle :=
  ho.integral (rapInt_R d t hF)

theorem map_A {T : FibOp} (h : RapOp T) (d t) (hF : Rapid F) :
    T (A d t F) = fun C ↦ ∫ r, T (R d (arc t r) F) C ∂angle :=
  h.integral_apply (rapInt_R d t hF)

theorem commute_A {T : FibOp} (h : RapOp T) (d t) (hF : Rapid F)
    (hc : ∀ p, T (R d p F) = R d p (T F)) :
    T (A d t F) = A d t (T F) := by
  rw [map_A h d t hF]
  simp only [hc]
  rfl

omit [SchAPI] in
theorem continuous_A (hF : Continuous F) (d C) :
    Continuous (fun t ↦ A d t F C) := by
  have h : Continuous (uncurry (fun t r ↦ R d (arc t r) F C)) :=
    (continuous_R d hF C).comp continuous_arc
  obtain ⟨s,hs,ha⟩ := aeCompact_angle
  have e := continuous_parametric_integral_of_continuous (μ := angle) h hs
  rw [Measure.restrict_eq_self_of_ae_mem ha] at e
  exact e

omit [SchAPI] in
theorem A_zero (d F) : A d 0 F = F := by
  funext C
  simp -proj [A]

theorem lim_A {I : Type} {L : Filter I} [L.NeBot] {t : I → ℝ} {x : I → FibFn} {u}
    (d) (ht : Tendsto t L (𝓝 u)) (hx : RapLim x L F) :
    RapLim (fun i ↦ A d (t i) (x i)) L (A d u F) :=
  ((uTame_A d).pre t).lim hx fun C ↦
    ((continuous_A hx.rapid.continuous d C).tendsto u).comp ht

theorem ip_A (d t) (hF : Rapid F) (hG : Rapid G) :
    ip (A d t F) G = ip F (A d t G) := by
  rw [obs_A (obs_ip' hG) d t hF, obs_A (obs_ip hF).toRapObs d t hG]
  simp only [ip_R d _ F G]
  exact integral_arc_inv t (fun p ↦ ip F (R d p G))

theorem size_A (d t) (hF : Rapid F) : size (A d t F) ≤ size F := by
  apply size_le_of_ip (rapid_A d t hF) (size_nonneg _)
  intro H hH
  rw [obs_A (obs_ip hH).toRapObs d t hF]
  have h (r) : ‖ip H (R d (arc t r) F)‖ ≤ size H * size F :=
    (ip_le hH (rapid_R _ _ hF)).trans (by rw [size_R _ _ hF])
  simpa using norm_integral_le_of_norm_le_const (μ := angle) (.of_forall h)

theorem swap_A (d t) (hF : Rapid F) :
    Swap (A d t F) = A (!d) t (Swap F) := by
  rw [map_A tame_Swap.toRapOp d t hF]
  funext C
  simp only [A, R_swap, Bool.not_not]

theorem R_A (d p t) (hF : Rapid F) :
    R (!d) p (A d t F) = A d t (R (!d) p F) :=
  commute_A (op_R ..) _ _ hF (fun _ ↦ (R_comm ..).symm)

theorem A_comm (d t u) (hF : Rapid F) :
    A d t (A (!d) u F) = A (!d) u (A d t F) :=
  commute_A (op_A ..) _ _ hF (fun _ ↦ (R_A _ _ _ hF).symm)

theorem R_turn_A (d d' u t) (hF : Rapid F) :
    R d' (turn u) (A d t F) = A d t (R d' (turn u) F) := by
  have : d' = d ∨ d' = (!d) := by cases d <;> cases d' <;> decide
  rcases this with rfl|rfl
  · rw [map_A (op_R ..) _ _ hF]
    simp -proj only [← R_mul, turn_arc]
    simp -proj only [R_mul]
    exact funext fun C ↦ integral_arc_shift t (2*u) (fun p ↦ R d' p (R d' (turn u) F) C)
  · exact R_A _ _ _ hF

theorem R_j_A (d d' t) (hF : Rapid F) :
    R d' j (A d t F) = A d t (R d' j F) := by
  have : d' = d ∨ d' = (!d) := by cases d <;> cases d' <;> decide
  rcases this with rfl|rfl
  · rw [map_A (op_R ..) _ _ hF]
    simp -proj only [← R_mul, j_arc]
    simp -proj only [R_mul]
    exact funext fun C ↦ integral_angle_neg (fun r ↦ R d' (arc t r) (R d' j F) C)
  · exact R_A _ _ _ hF

theorem WeightZero.avg (h : WeightZero F) (hF : Rapid F) (d t) :
    WeightZero (A d t F) :=
  fun d' u ↦ by rw [R_turn_A _ _ _ _ hF, h]

omit [SchAPI] in
theorem A_neg (d t F) : A d (-t) F = A d t F := by
  funext C
  simp only [A, arc_neg]
  exact integral_arc_inv t (fun p ↦ R d p F C)

/-! ## Radial differential equation -/

namespace WeightZero

omit [SchAPI] in
theorem ip_bitorus (h : WeightZero F) (k : WeightZero G) (d a b p) :
    ip F (R d (turn a * p * turn b) G) = ip F (R d p G) := by
  rw [R_mul, k, R_mul]
  conv_lhs => enter [1]; rw [← h d a]
  exact ip_R_R ..

omit [SchAPI] in
theorem ip_R_of_height (h : WeightZero F) (k : WeightZero G)
    (d) {p q} (he : height p = height q) :
    ip F (R d p G) = ip F (R d q G) := by
  obtain ⟨a,b,rfl⟩ := exists_turn_of_height he
  exact h.ip_bitorus k ..

theorem ip_meridian (h : WeightZero F) (k : WeightZero G)
    (hF : Rapid F) (hG : Rapid G) (d t r) :
    ip F (A d t G) = ip F (R d (arc t r) G) := by
  have e (u) : ip F (R d (arc t u) G) = ip F (R d (arc t r) G) :=
    h.ip_R_of_height k _ (by rw [height_arc, height_arc])
  rw [obs_A (obs_ip hF).toRapObs _ _ hG]
  exact (integral_congr_ae (.of_forall e)).trans (by simp)

theorem ip_smooth (h : WeightZero F) (k : WeightZero G)
    (hF : Rapid F) (hG : Rapid G) (d) :
    ContDiff ℝ ∞ (fun t ↦ ip F (A d t G)) := by
  rw [funext (fun t ↦ h.ip_meridian k hF hG d t 0)]
  exact smooth_arc (obs_ip hF).toRapObs _ _ hG

/-- Radial Casimir equation. On the RHS a single meridian suffices,
so an approximate eigen-equation on just `G` gives an approximate
scalar Legendre equation. -/
theorem radial (h : WeightZero F) (k : WeightZero G)
    (hF : Rapid F) (hG : Rapid G) (d) {t} (ht : t ∈ Set.Ioo 0 π) :
    iteratedDeriv 2 (fun u ↦ ip F (A d u G)) t +
      Real.cot t • deriv (fun u ↦ ip F (A d u G)) t =
      -ip F (R d (arc t 0) (Cas d G)) := by
  have ho := (obs_ip hF).toRapObs
  rw [funext (fun u ↦ h.ip_meridian k hF hG d u 0), second_arc ho d 0 hG,
    ← perp_diff (fun p ↦ ip F (R d p G)) (h.ip_bitorus k d) ht
      (((smooth_arc ho d 0 hG).of_le (by decide)).contDiffAt)]
  have ho' := ho.comp (op_R d (arc t 0))
  have r u := (tame_genSq d u).rapid hG
  simp -proj only [R_mul]
  rw [second_arc ho' d _ hG]
  dsimp only
  rw [arc_zero, R_one, ← ho'.add (r _) (r _),
    Cas, ho'.neg ((r _).add (r _)), neg_neg]

end WeightZero
end

/-! ## Weak differentiation of angular averages -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem iterated_avg {g : ℝ → ℝ → E}
    (h : ContDiff ℝ ∞ (uncurry g)) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ ∫ r, g t r ∂angle) x =
      ∫ r, iteratedDeriv k (fun t ↦ g t r) x ∂angle := by
  obtain ⟨s,hs,ha⟩ := aeCompact_angle
  have e := iteratedFDeriv_setIntegral_compact (μ := angle) (m := k) (x := x) hs
    (f := g) (fun _ _ ↦ (h.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  rw [Measure.restrict_eq_self_of_ae_mem ha] at e
  simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
  rw [e]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.toContinuousLinearEquiv.integral_comp_comm
    _).symm

section

variable [CompleteSpace E] [SchAPI] {o : FibFn → E} {F : FibFn}

/-- Joint angular smoothness. -/
theorem smooth_az (ho : RapObs o) (d) (hF : Rapid F) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ o (R d (arc p.1 p.2) F)) :=
  contDiff_iff_contDiffAt.mpr fun p ↦
    ho.smooth_param (rapAt_R (q := uncurry arc) contDiff_arc d hF p)

theorem smooth_avg (ho : RapObs o) (d) (hF : Rapid F) :
    ContDiff ℝ ∞ (fun t ↦ o (A d t F)) := by
  obtain ⟨s,hs,ha⟩ := aeCompact_angle
  simp only [obs_A ho d _ hF]
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact contDiff_iff_contDiffAt.mpr fun t ↦ contDiffAt_setIntegral_compact hs
    (fun _ _ ↦ (smooth_az ho d hF).contDiffAt) (by decide)

theorem iter_avg (ho : RapObs o) (d) (hF : Rapid F) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ o (A d t F)) x =
      ∫ r, iteratedDeriv k (fun t ↦ o (R d (arc t r) F)) x ∂angle := by
  simp only [obs_A ho d _ hF]
  exact iterated_avg (g := fun t r ↦ o (R d (arc t r) F)) (smooth_az ho d hF) k x

omit [SchAPI] in
private theorem shift_aux {f : ℝ → ℝ → E} {a : ℝ → E} {v : E}
    (hf : ContDiff ℝ ∞ (uncurry f)) (ha : ContDiff ℝ ∞ a)
    (he : ∀ t u, a t = ∫ r, f t (r+u) ∂angle)
    (hd : ∀ r, iteratedDeriv 2 (fun t ↦ f t r) 0 +
      iteratedDeriv 2 (fun t ↦ f t (r+π/2)) 0 = -v)
    :
    v = (-2:ℝ) • iteratedDeriv 2 a 0 := by
  let g t r := f t (r+π/2)
  have hg : ContDiff ℝ ∞ (uncurry g) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  have e : a + a = fun t ↦ ∫ r, f t r + g t r ∂angle := by
    funext t
    rw [integral_add, Pi.add_apply]
    · exact congrArg₂ _ (by simpa only [add_zero] using he t 0) (he t _)
    · exact aeCompact_angle.integrable (hf.continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id))
    · exact aeCompact_angle.integrable (hg.continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id))
  have dd (r) : iteratedDeriv 2 (fun t ↦ f t r + g t r) 0 = -v := by
    have h u : ContDiffAt ℝ (↑(2:ℕ)) (fun t ↦ f t u) 0 :=
      ((hf.of_le (by decide)).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    exact (iteratedDeriv_add (h r) (h _)).trans (hd r)

  have h : ContDiffAt ℝ (↑(2:ℕ)) a 0 := (ha.of_le (by decide)).contDiffAt
  rw [neg_smul, two_smul, ← iteratedDeriv_add h h, e,
    iterated_avg (g := fun t r ↦ f t r + g t r) (hf.add hg)]
  simp [dd]

/-- The second Taylor coefficient. Shift azimuth by π/2,
add the resulting equal integrals, and differentiate. -/
theorem cas_eq (ho : RapObs o) (d) (hF : Rapid F) :
    o (Cas d F) = (-2:ℝ) • iteratedDeriv 2 (fun t ↦ o (A d t F)) 0 := by
  refine shift_aux (f := fun t r ↦ o (R d (arc t r) F))
    (smooth_az ho d hF) (smooth_avg ho d hF) (fun t u ↦ ?_) (fun r ↦ ?_)
  · rw [obs_A ho d _ hF]
    exact (integral_arc_shift t u (fun p ↦ o (R d p F))).symm
  · have r' u := (tame_genSq d u).rapid hF
    simp only [second_arc ho d _ hF, arc_zero, R_one]
    rw [← ho.add (r' _) (r' _), genSq_split d r hF, ho.neg (rapid_Cas d hF)]

end

/-! ## Even Taylor estimates -/

theorem even_deriv_zero {f : ℝ → E} (he : ∀ x, f (-x) = f x) :
    deriv f 0 = 0 := by
  have e := deriv_comp_neg f 0
  rw [neg_zero, funext he] at e
  have z : (2:ℝ) • deriv f 0 = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact e
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

section

variable {f : ℝ → E} {t C D : ℝ}

private theorem step {g : ℝ → E} (hb : ∀ x ∈ Set.Icc 0 t, ‖g x‖ ≤ C)
    (hf : ∀ x, HasDerivAt f (g x) x) {x} (hx : x ∈ Set.Icc 0 t) :
    ‖f x - f 0‖ ≤ C * t := by
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ ↦ (hf x).hasDerivWithinAt)
    (fun x hx ↦ hb x (Set.Ico_subset_Icc_self hx)) x hx
  rw [sub_zero] at e
  exact e.trans (mul_le_mul_of_nonneg_left hx.2 ((norm_nonneg _).trans (hb x hx)))

private theorem even_step {g h : ℝ → E}
    (hb : ∀ x ∈ Set.Icc 0 t, ‖h x‖ ≤ C)
    (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x)
    (he : ∀ x, f (-x) = f x)
    {x} (hx : x ∈ Set.Icc 0 t) :
    ‖f x - f 0‖ ≤ C * t^2 := by
  have hz := (hf 0).deriv.symm.trans (even_deriv_zero he)
  rw [sq, ← mul_assoc]
  exact step (fun _ hy ↦ by simpa only [hz, sub_zero] using step hb hg hy) hf hx

variable (hf : ContDiff ℝ ∞ f)
include hf

private theorem d_iter (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) x).hasDerivAt

private theorem d_base (x : ℝ) : HasDerivAt f (iteratedDeriv 1 f x) x := by
  simpa only [iteratedDeriv_zero] using d_iter hf 0 x

variable (he : ∀ x, f (-x) = f x) (ht : 0 ≤ t)
include he ht

theorem even_two (hb : ∀ x, ‖iteratedDeriv 2 f x‖ ≤ C) :
    ‖f t - f 0‖ ≤ C * t^2 :=
  even_step (fun x _ ↦ hb x) (d_base hf) (d_iter hf 1) he ⟨ht,le_rfl⟩

theorem even_four (hb : ∀ x, ‖iteratedDeriv 4 f x‖ ≤ C)
    (hd : ‖iteratedDeriv 2 f 0‖ ≤ D) :
    ‖f t - f 0 - (Real.sin t ^ 2 / 2) • iteratedDeriv 2 f 0‖ ≤
      (C + 2*D) * t^4 := by
  let v := iteratedDeriv 2 f 0
  have he₂ (x) : iteratedDeriv 2 f (-x) = iteratedDeriv 2 f x := by
    have e := iteratedDeriv_comp_neg 2 f x
    rw [funext he, show (-1:ℝ)^2 = 1 by norm_num, one_smul] at e
    exact e.symm
  let g x := f x - (Real.sin x^2 / 2) • v
  let g' x := iteratedDeriv 1 f x - (Real.sin x * Real.cos x) • v
  let g'' x := iteratedDeriv 2 f x - (1 - 2 * Real.sin x^2) • v
  have d (x) : HasDerivAt g (g' x) x := by
    have h := ((Real.hasDerivAt_sin x).pow 2).div_const 2
    have s : HasDerivAt (fun x ↦ Real.sin x^2 / 2) (Real.sin x * Real.cos x) x := by
      convert! h using 1
      norm_num; rarith
    exact (d_base hf x).sub (s.smul_const v)
  have d' (x) : HasDerivAt g' (g'' x) x := by
    have s : HasDerivAt (fun x ↦ Real.sin x * Real.cos x) (1 - 2 * Real.sin x ^ 2) x := by
      convert! ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)) using 1
      rarith [Real.sin_sq_add_cos_sq x]
    exact (d_iter hf 1 x).sub (s.smul_const v)
  have bd (x) (hx : x ∈ Set.Icc 0 t) : ‖g'' x‖ ≤ (C+2*D)*t^2 := by
    dsimp only [g'']
    rw [sub_smul, one_smul, ← sub_add, add_mul]
    apply norm_add_le_of_le
    · exact even_step (fun u _ ↦ hb u) (d_iter hf 2) (d_iter hf 3) he₂ hx
    · have hx' := ((Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg hx.1]; exact hx.2 : |x| ≤ t))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_right_comm 2 D]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hx').1
        (abs_le.mp hx').2) (by norm_num)) hd (norm_nonneg _) (by positivity)
  rw [sub_right_comm, show f 0 = g 0 by simp [g], show t ^ 4 = t^2*t^2 by ring, ← mul_assoc]
  exact even_step bd d d' (fun x ↦ by simp [g, he]) ⟨ht,le_rfl⟩

end

variable [SchAPI] {F G : FibFn}

/-! ## Seminorm estimates -/

private theorem spn_via_obs {n : ℕ} {B : ℝ}
    (h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {o : FibFn → E}, RapObs o →
      (∀ ⦃H⦄, Rapid H → ‖o H‖ ≤ spn n H) → ‖o F‖ ≤ B) :
    spn n F ≤ B := by
  apply SpBound.spn_le
  intro i hi x
  let c := (1 + ‖x‖)^n
  have ho : RapObs (fun H : FibFn ↦ c • iteratedFDeriv ℝ i H x) :=
    ((rapObs_eval x).comp (rapOp_iter i)).op_smul c
  have hc : ‖c‖ = c := Real.norm_of_nonneg (by unfold c; positivity)
  have e := h ho (fun H hH ↦ by
    rw [norm_smul, hc]
    exact hH.bound n i hi x)
  rwa [norm_smul, hc] at e

theorem rapid_rem (d t) (hF : Rapid F) : Rapid (remainderOp d t F) :=
  ((rapid_A d t hF).sub hF).add ((rapid_Cas d hF).smul _)

private theorem uTame_genSq (d) : UTame 4 (genSq d) :=
  (uTame_gen d).comp (uTame_gen d)

omit [SchAPI] in
private theorem avg_norm [CompleteSpace E] {g : ℝ → E} {B : ℝ} (h : ∀ r, ‖g r‖ ≤ B) :
    ‖∫ r, g r ∂angle‖ ≤ B := by
  simpa using norm_integral_le_of_norm_le_const (μ := angle) (.of_forall h)

/-- Quadratic estimate before subtraction, quartic after. -/
theorem rem_est (d) (n : ℕ) : ∃ C D, 0 < C ∧ 0 < D ∧
    ∀ ⦃t⦄, 0 ≤ t → ∀ ⦃F⦄, Rapid F →
      spn n (A d t F - F) ≤ C * spn (n+4) F * t^2 ∧
      spn n (remainderOp d t F) ≤ D * spn (n+8) F * t^4 := by
  have u := ((uTame_R d).pre (uncurry arc)).comp ((uTame_genSq d).pre Prod.snd)
  obtain ⟨C,hC,h₂⟩ := u.tame n
  obtain ⟨D,hD,h₄⟩ := (u.comp ((uTame_genSq d).pre Prod.snd)).tame n
  refine ⟨C, D+2*C, hC, by positivity, fun t ht F hF ↦ ?_⟩
  have second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {o : FibFn → E} (ho : RapObs o) (hb : ∀ ⦃H⦄, Rapid H → ‖o H‖ ≤ spn n H) (x) :
      ‖iteratedDeriv 2 (fun t ↦ o (A d t F)) x‖ ≤ C * spn (n+4) F := by
    rw [iter_avg ho d hF]
    apply avg_norm
    intro r
    rw [second_arc ho d r hF]
    exact (hb (u.rapid (x,r) hF)).trans (h₂ (x,r) hF)
  constructor
  · apply spn_via_obs
    intro E _ _ _ o ho hb
    rw [ho.sub (rapid_A _ _ hF) hF]
    simpa only [A_zero] using
      even_two (smooth_avg ho d hF) (fun x ↦ congrArg o (A_neg ..)) ht (second ho hb)
  · apply spn_via_obs
    intro E _ _ _ o ho hb
    have b₂ := (second ho hb 0).trans
      (mul_le_mul_of_nonneg_left (hF.spn_mono (by omega : n+4 ≤ n+8)) hC.le)
    have b₄ (x) : ‖iteratedDeriv 4 (fun t ↦ o (A d t F)) x‖ ≤ D * spn (n+8) F := by
      rw [iter_avg ho d hF]
      apply avg_norm
      intro r
      rw [fourth_arc ho d r hF]
      exact (hb (u.rapid (x,r) ((uTame_genSq d).rapid r hF))).trans (h₄ (x,r) hF)
    have h := even_four (smooth_avg ho d hF) (fun x ↦ congrArg o (A_neg ..)) ht b₄ b₂
    rw [remainderOp, ho.add ((rapid_A d t hF).sub hF) ((rapid_Cas d hF).smul _),
      ho.sub (rapid_A d t hF) hF, ho.smul _ (rapid_Cas d hF), cas_eq ho d hF, smul_smul,
      show Real.sin t ^ 2 / 4 * -2 = -(Real.sin t ^ 2 / 2) by rarith, neg_smul,
      ← sub_eq_add_neg, add_mul, mul_assoc 2]
    simpa only [A_zero] using h

/-! ## Families with an order of vanishing

We work on `[0,π/2]`. For `Main` the bracket is visibly of fourth
order by the Taylor estimate. For `Cone`, the bracket is also a
sum of remainders plus a product of two second order factors.
After the singular factor `csc³` both are still order one.
-/

abbrev quarter := Set.Icc (0:ℝ) (π/2)

structure Vanish (k loss : ℕ) (T : ℝ → FibOp) : Prop where
  op (t : ℝ) : CRapOp (T t)
  cont {t : ℝ} : Real.sin t ≠ 0 →
    ∀ {u : ℝ → FibFn} {v}, RapLim u (𝓝 t) v →
      RapLim (fun x ↦ T x (u x)) (𝓝 t) (T t v)
  bound (n : ℕ) : ∃ C, 0 < C ∧ ∀ ⦃t⦄, t ∈ quarter →
    ∀ ⦃F⦄, Rapid F → spn n (T t F) ≤ C * spn (n+loss) F * t^k

omit [SchAPI] in
private theorem op_scale {T : FibOp} (h : CRapOp T) (c : ℝ) :
    CRapOp (fun F ↦ c • T F) :=
  (h.op_smul c).congr (fun _ _ ↦ Complex.coe_smul ..)

namespace Vanish

variable {k l m n : ℕ} {S T : ℝ → FibOp}

omit [SchAPI] in
theorem congr (h : Vanish k l S) (e : ∀ t ⦃F⦄, Rapid F → S t F = T t F) :
    Vanish k l T where
  op t := (h.op t).congr (e t)
  cont ht _ _ hu := by
    rw [← e _ hu.rapid]
    exact (h.cont ht hu).congr (hu.eventually.mono fun x hx ↦ e x hx)
  bound i := by
    obtain ⟨C,hC,h⟩ := h.bound i
    exact ⟨C,hC,fun t ht _ hF ↦ e _ hF ▸ h ht hF⟩

omit [SchAPI] in
theorem plus (h : Vanish k l S) (h' : Vanish k l T) :
    Vanish k l (fun t F ↦ S t F + T t F) where
  op t := (h.op t).op_add (h'.op t)
  cont ht _ _ hu := (h.cont ht hu).add (h'.cont ht hu)
  bound i := by
    obtain ⟨C,hC,b⟩ := h.bound i
    obtain ⟨D,hD,b'⟩ := h'.bound i
    refine ⟨C+D,add_pos hC hD, fun t ht F hF ↦ ?_⟩
    refine (((h.op t).rapid hF).spn_add ((h'.op t).rapid hF) i).trans ?_
    rw [add_mul, add_mul]; exact add_le_add (b ht hF) (b' ht hF)

omit [SchAPI] in
theorem comp (h : Vanish k l S) (h' : Vanish m n T) :
    Vanish (k+m) (l+n) (fun t F ↦ S t (T t F)) where
  op t := (h.op t).comp (h'.op t)
  cont ht _ _ hu := h.cont ht (h'.cont ht hu)
  bound i := by
    obtain ⟨C,hC,b⟩ := h.bound i
    obtain ⟨D,hD,b'⟩ := h'.bound (i+l)
    refine ⟨C*D,mul_pos hC hD, fun t ht F hF ↦ ?_⟩
    refine (b ht ((h'.op t).rapid hF)).trans ?_
    grw [b' ht hF]
    · rw [add_assoc, pow_add]
      exact le_of_eq (by ring)
    · exact pow_nonneg ht.1 _

theorem sing (h : Vanish 4 l T) {b : ℝ} (hb : 0 < b) :
    Vanish 1 l (fun t F ↦ (b / Real.sin t ^ 3) • T t F) where
  op t := op_scale (h.op t) _
  cont {t} ht _ _ hu := (h.cont ht hu).smul
    (tendsto_const_nhds.div ((Real.continuous_sin.tendsto t).pow 3) (pow_ne_zero _ ht))
  bound i := by
    obtain ⟨C,hC,c⟩ := h.bound i
    refine ⟨b * (π/2)^3 * C, by positivity, fun t ht F hF ↦ ?_⟩
    rcases ht.1.eq_or_lt with he|hp
    · subst t; simp
    have hs := Real.mul_le_sin ht.1 ht.2
    have hs' : 0 < Real.sin t := lt_of_lt_of_le (by positivity) hs
    have hb' : t ≤ π/2 * Real.sin t := by
      calc t = π/2 * (2/π * t) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    have sn := spn_nonneg (i+l) F
    rw [((h.op t).rapid hF).spn_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ b / Real.sin t ^ 3 * (C * spn (i+l) F * t^4) :=
        mul_le_mul_of_nonneg_left (c ht hF) (by positivity)
      _ ≤ _ := by
        rw [pow_succ t 3]
        grw [pow_le_pow_left₀ hp.le hb' 3]
        rw [pow_one]
        apply le_of_eq
        field_simp

theorem ang (d) : Vanish 0 0 (A d) where
  op := (uTame_A d).cOp
  cont _ _ _ hu := lim_A d tendsto_id hu
  bound n := by
    obtain ⟨C,hC,h⟩ := (uTame_A d).tame n
    exact ⟨C,hC,fun t _ _ hF ↦ by rw [pow_zero, mul_one]; exact h t hF⟩

theorem diff (d) : Vanish 2 4 (fun t F ↦ A d t F - F) where
  op t := ((ang d).op t).op_sub tame_id.toCRapOp
  cont ht _ _ hu := ((ang d).cont ht hu).sub hu
  bound n := by
    obtain ⟨C,D,hC,_,h⟩ := rem_est d n
    exact ⟨C,hC,fun _ ht _ hF ↦ (h ht.1 hF).1⟩

theorem rem (d) : Vanish 4 8 (remainderOp d) where
  op t := ((diff d).op t).op_add (op_scale (tame_Cas d).toCRapOp _)
  cont {t} ht _ _ hu := ((diff d).cont ht hu).add
    (((tame_Cas d).toRapOp.lim hu).smul (((Real.continuous_sin.tendsto t).pow 2).div_const 4))
  bound n := by
    obtain ⟨C,D,_,hD,h⟩ := rem_est d n
    exact ⟨D,hD,fun _ ht _ hF ↦ (h ht.1 hF).2⟩

theorem main : Vanish 1 8 mainDensity :=
  (((ang false).comp (rem true)).plus ((ang true).comp (rem false))).sing (by norm_num)

theorem cone : Vanish 1 8 coneDensity := by
  apply sing _ (by norm_num)
  refine (((rem false).plus (rem true)).plus ((diff false).comp (diff true))).congr ?_
  intro t F hF
  rw [(op_A _ _).sub (rapid_A true t hF) hF, remainderOp, remainderOp, smul_add]
  abel

variable (h : Vanish 1 l T)
include h

omit [SchAPI] in
theorem continuous_on (hF : Rapid F) (x) :
    ContinuousOn (fun t ↦ T t F x) quarter := by
  intro t ht
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    obtain ⟨C,_,b⟩ := h.bound 0
    have e {t} (ht : t ∈ quarter) : ‖T t F x‖ ≤ C * spn (0+l) F * t := by
      simpa only [pow_one] using (((h.op t).rapid hF).norm_le 0 x).trans (b ht hF)
    have z : T 0 F x = 0 := by simpa using e ht
    unfold ContinuousWithinAt
    dsimp only
    rw [z]
    apply squeeze_zero_norm' (a := fun t ↦ C * spn (0+l) F * t)
      (mem_of_superset self_mem_nhdsWithin fun _ ht ↦ e ht)
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [id_eq,mul_zero] using (continuous_id.tendsto (0:ℝ)).const_mul (C * spn (0+l) F)
  · have hs := lt_of_lt_of_le (show 0 < 2 / π * t by positivity) (Real.mul_le_sin hp.le ht.2)
    exact ((rapObs_eval x).lim (h.cont hs.ne' (.const hF))).mono_left nhdsWithin_le_nhds

omit [SchAPI] in
theorem uniform (n) : ∃ C, ∀ ⦃t⦄, t ∈ quarter →
    ∀ ⦃F⦄, Rapid F → spn n (T t F) ≤ C * spn (n+l) F := by
  obtain ⟨C,hC,b⟩ := h.bound n
  refine ⟨C * (π/2), fun _ ht _ hF ↦ (b ht hF).trans ?_⟩
  rw [pow_one, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hC.le) (spn_nonneg ..)

omit [SchAPI] in
theorem integral (hF : Rapid F) : RapInt (fun t ↦ T t F) (volume.restrict (Set.Ioc 0 (π/2))) where
  rapid := .of_forall fun t ↦ (h.op t).rapid hF
  meas x := ((h.continuous_on hF x).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc
  bound n := by
    obtain ⟨C,b⟩ := h.uniform n
    exact ⟨_,integrable_const _, (ae_restrict_mem measurableSet_Ioc).mono
      (fun _ ht ↦ b (Set.Ioc_subset_Icc_self ht) hF)⟩

theorem tame : TameOp l (fun F x ↦ ∫ t in (0:ℝ)..π/2, T t F x) := by
  simp only [intervalIntegral.integral_of_le (show 0 ≤ π/2 by positivity)]
  refine .of_bound (fun _ hF ↦ (h.integral hF).rapid_integral) ?_ ?_ ?_
  · intro F G hF hG
    funext x
    rw [Pi.add_apply, ← integral_add ((h.integral hF).integrable_apply x)
      ((h.integral hG).integrable_apply x)]
    exact integral_congr_ae (.of_forall fun t ↦ congrFun ((h.op t).add hF hG) x)
  · intro c F hF
    funext x
    rw [Pi.smul_apply, ← integral_smul]
    exact integral_congr_ae (.of_forall fun t ↦ congrFun ((h.op t).csmul c hF) x)
  · intro n
    obtain ⟨C,b⟩ := h.uniform n
    refine ⟨(volume.restrict (Set.Ioc 0 (π/2))).real Set.univ * C, fun F hF ↦ ?_⟩
    rw [mul_assoc]
    exact spn_integral_le (h.integral hF) ((ae_restrict_mem measurableSet_Ioc).mono
      (fun _ ht ↦ b (Set.Ioc_subset_Icc_self ht) hF))

end Vanish

/-! ## Symmetries via weak meridian averages

Every observation of the result is determined by its *bi-angular
coefficient*, the two-parameter curve obtained by applying the two
averaged rotations and then observing. Either ordering of the colors
works. We implement the principle for arbitrary complete real normed
target `E`.
-/

section Scalars

def biArc (o : FibFn → E) (F : FibFn) (d : Bool) (x y : ℝ) : E :=
  o (A d x (A (!d) y F))

private def casVal (f : ℝ → E) : E :=
  (-2:ℝ) • iteratedDeriv 2 f 0

private def remVal (t : ℝ) (f : ℝ → E) : E :=
  f t - f 0 + (Real.sin t ^ 2 / 4) • casVal f

private def mainVal (t : ℝ) (B : ℝ → ℝ → E) : E :=
  (4 / Real.sin t ^ 3) • (remVal t (B t) + remVal t (fun x ↦ B x t))

private def coneVal (t : ℝ) (B : ℝ → ℝ → E) : E :=
  (8 / Real.sin t ^ 3) • (B t t - B 0 0 + (Real.sin t ^ 2 / 4) •
    (casVal (fun x ↦ B x 0) + casVal (B 0)))

variable [CompleteSpace E] {o : FibFn → E}

private theorem obs_rem (ho : RapObs o) (hF : Rapid F) (d t) :
    o (remainderOp d t F) = remVal t (fun x ↦ o (A d x F)) := by
  rw [remainderOp, ho.add ((rapid_A d t hF).sub hF) ((rapid_Cas d hF).smul _),
    ho.sub (rapid_A d t hF) hF, ho.smul _ (rapid_Cas _ hF), cas_eq ho _ hF]
  simp [remVal, A_zero, casVal]

omit [CompleteSpace E] in
theorem obs_main_density (ho : RapObs o) (hF : Rapid F) (t) :
    o (mainDensity t F) = (4 / Real.sin t ^ 3) •
      (o (A false t (remainderOp true t F)) + o (A true t (remainderOp false t F))) := by
  have h₁ := rapid_A false t (rapid_rem true t hF)
  have h₂ := rapid_A true t (rapid_rem false t hF)
  rw [mainDensity, ho.smul _ (h₁.add h₂), ho.add h₁ h₂]

omit [CompleteSpace E] in
theorem obs_cone_density (ho : RapObs o) (hF : Rapid F) (t) :
    o (coneDensity t F) = (8 / Real.sin t ^ 3) •
      (o (A false t (A true t F)) - o F + (Real.sin t ^ 2 / 4) •
        (o (Cas false F) + o (Cas true F))) := by
  have r := rapid_A false t (rapid_A true t hF)
  have s := (rapid_Cas false hF).add (rapid_Cas true hF)
  rw [coneDensity, ho.smul _ ((r.sub hF).add (s.smul _)), ho.add (r.sub hF) (s.smul _),
    ho.sub r hF, ho.smul _ s, ho.add (rapid_Cas _ hF) (rapid_Cas _ hF)]

private theorem obs_main_val (ho : RapObs o) (hF : Rapid F) (d t) :
    o (mainDensity t F) = mainVal t (biArc o F d) := by
  have h : o (A d t (remainderOp (!d) t F)) = remVal t (biArc o F d t) :=
    obs_rem (ho.comp (op_A d t)) hF (!d) t
  have g : o (A (!d) t (remainderOp d t F)) = remVal t (fun x ↦ biArc o F d x t) := by
    rw [obs_rem (ho.comp (op_A (!d) t)) hF d t]
    simp only [biArc, A_comm d _ _ hF]
  rw [obs_main_density ho hF, mainVal, ← h, ← g]
  cases d
  · rfl
  · rw [add_comm]; rfl

private theorem obs_cone_val (ho : RapObs o) (hF : Rapid F) (d t) :
    o (coneDensity t F) = coneVal t (biArc o F d) := by
  rw [obs_cone_density ho hF, coneVal]
  unfold biArc casVal
  simp only [A_zero, ← cas_eq ho _ hF]
  cases d
  · rfl
  · rw [show A false t (A true t F) = _ from A_comm false t t hF,
      add_comm (o (Cas false F))]; rfl

theorem obs_main (ho : RapObs o) (hF : Rapid F) :
    o (Main F) = ∫ t in (0:ℝ)..π/2, o (mainDensity t F) := by
  unfold Main
  simp only [intervalIntegral.integral_of_le (show 0 ≤ π/2 by positivity)]
  exact ho.integral (Vanish.main.integral hF)

theorem obs_cone (ho : RapObs o) (hF : Rapid F) :
    o (Cone F) = ∫ t in (0:ℝ)..π/2, o (coneDensity t F) := by
  unfold Cone
  simp only [intervalIntegral.integral_of_le (show 0 ≤ π/2 by positivity)]
  exact ho.integral (Vanish.cone.integral hF)

end Scalars

/-! ## Admissibility -/

private structure Angular (T : FibOp) : Prop extends CRapOp T where
  transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {o p : FibFn → E} : RapObs o → RapObs p →
    ∀ {F G}, Rapid F → Rapid G → ∀ {d d'},
      biArc o F d = biArc p G d' → o (T F) = p (T G)

theorem tame_main : TameOp 8 Main := Vanish.main.tame

theorem tame_cone : TameOp 8 Cone := Vanish.cone.tame

private theorem angular_main : Angular Main where
  toCRapOp := tame_main.toCRapOp
  transfer := by
    intro _ _ _ _ _ _ ho hp _ _ hF hG d d' h
    rw [obs_main ho hF, obs_main hp hG]
    simp only [obs_main_val ho hF d, obs_main_val hp hG d', h]

private theorem angular_cone : Angular Cone where
  toCRapOp := tame_cone.toCRapOp
  transfer := by
    intro _ _ _ _ _ _ ho hp _ _ hF hG d d' h
    rw [obs_cone ho hF, obs_cone hp hG]
    simp only [obs_cone_val ho hF d, obs_cone_val hp hG d', h]

section

variable {T S : FibOp}

private theorem Angular.intertwine (h : Angular T) (hS : RapOp S) {d d'}
    (h₁ : ∀ t ⦃F⦄, Rapid F → S (A d t F) = A d' t (S F))
    (h₂ : ∀ t ⦃F⦄, Rapid F → S (A (!d) t F) = A (!d') t (S F))
    (hF : Rapid F) :
    S (T F) = T (S F) := by
  funext x
  refine h.transfer ((rapObs_eval x).comp hS) (rapObs_eval x)
    hF (hS.rapid hF) (d := d) (d' := d') ?_
  funext t u
  rw [biArc, biArc, h₁ t (rapid_A _ _ hF), h₂ u hF]

private theorem Angular.comm (h : Angular T) (hS : RapOp S)
    (hc : ∀ d t ⦃F⦄, Rapid F → S (A d t F) = A d t (S F))
    (hF : Rapid F) :
    S (T F) = T (S F) :=
  h.intertwine hS (hc false) (hc _) hF

private theorem Angular.admissible (h : Angular T) : Admissible T where
  toCRapOp := h.toCRapOp
  invariant _ hF hi := by
    constructor
    · intro d u
      rw [h.comm (op_R d (turn u)) (fun d' t _ ↦ R_turn_A d' d u t) hF, hi.weight]
    · rw [h.intertwine tame_Swap.toRapOp
        (fun t _ ↦ swap_A false t) (fun t _ ↦ swap_A true t) hF, hi.swap]
    · intro d
      rw [h.comm (op_R d j) (fun d' t _ ↦ R_j_A d' d t) hF, hi.weyl]
  adjoint _ _ hF hG := by
    refine h.transfer (obs_ip' hG) (obs_ip hF).toRapObs hF hG (d := false) (d' := false) ?_
    funext t u
    rw [biArc, biArc, ip_A _ _ (rapid_A _ _ hF) hG, ip_A _ _ hF (rapid_A _ _ hG),
      A_comm false _ _ hG]
  comm _ hS hc _ hF :=
    (h.comm hS (fun d t _ hG ↦ commute_A hS d t hG (fun p ↦ hc d p hG)) hF).symm

end

theorem admissible_main : Admissible Main := angular_main.admissible

theorem admissible_cone : Admissible Cone := angular_cone.admissible

/-! ## Provider -/

theorem mainAPI : MainAPI where
  liftPair_tame := tame_lift
  dropPair_tame := tame_drop
  main_tame := tame_main
  mainOp_tame := tame_compress tame_main
  lift_invariant _ := invariant_lift
  main_invariant := admissible_main.invariant
  ip_main := admissible_main.adjoint
  ip_drop _ _ := ip_drop
  pair_mainOp := admissible_main.pair
  herm_mainOp := admissible_main.herm
  rapid_density t := (Vanish.main.op t).rapid
  density_bound n := by
    obtain ⟨C,hC,h⟩ := Vanish.main.bound n
    exact ⟨C,hC,fun t ht F hF ↦ by rw [mul_right_comm]; simpa using h ht hF⟩
  continuous_density _ := Vanish.main.continuous_on

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.Spec.mainAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Spec
