module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.NormEstimates.Absorption
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Packet
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.AngularCalculusInRealm
public import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realm X ι}

section

/-! ## Slot derivative -/

@[simp] theorem Realm.mem_slot (R : Realm X ι) {q i} : i ∈ R.slot q ↔ R.lev i = q := by
  simp [slot]

namespace Packet

variable (p : Packet R)

theorem D_mul (q i a b) :
    p.D q i (a * b) = p.D₀ q i a * b + a * p.D q i b := by
  simp only [D_apply, R.d_mul, mul_add, Finset.sum_add_distrib, D₀_apply,
    Finset.sum_mul, Finset.mul_sum, mul_smul_comm, mul_assoc, mul_left_comm a]
  abel

variable {q : ℕ}

theorem D₀_free {a} (ha : R.free q a) (i) : p.D₀ q i a = 0 := by
  rw [p.D₀_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [ha.d_eq_zero (R.mem_slot.mp hj).ge, mul_zero]

theorem D_free_mul {a} (ha : R.free q a) (i b) :
    p.D q i (a * b) = a * p.D q i b := by
  rw [p.D_mul, p.D₀_free ha, zero_mul, zero_add]

theorem freqVec_zero (q) : p.freqVec q 0 = p.ξ q := by simp [freqVec]

theorem Here.zero_mode {p : Packet R} (h : p.Here p.b) : p.Mode p.b 0 := by
  have hw : 0 ≤ p.width p.b :=
    (zero_le_one.trans (R.one_le_rate p.b)).trans (h.valid.width_gt h.mem).le
  exact ⟨fun _ => cInt.zero_mem, by simpa, fun _ _ => rfl, Or.inl rfl⟩

theorem Here.xi_lower {p : Packet R} (h : p.Here p.b) (x θ) :
    p.freq p.b ≤ ‖R.ve x θ (p.ξ p.b)‖ := by
  rw [← freqVec_zero]
  exact h.valid.lower h.mem h.zero_mode x θ

namespace Here
variable {p} (h : p.Here q)
include h

theorem freq_pos : 0 < p.freq q := h.valid.freq_pos h.mem

theorem xi : Fixed (p.ξ q) := h.valid.fixed_ξ h.mem

theorem k {i} (hi : i ∈ R.slot q) : Fixed (p.k i) :=
  h.valid.fixed_k i (by rw [R.mem_slot.mp hi]; exact h.mem)

theorem rate_lt : R.rate q < p.C :=
  (h.valid.width_gt h.mem).trans_le (h.valid.width_le h.mem)

theorem fast (hfast : p.b < q) : p.D q = p.D₀ q := by
  funext i
  apply LinearMap.ext
  intro a
  simp [D_eq, h.valid.fast h.mem hfast]

theorem freq_real (m x θ) :
    star (R.ve x θ (p.freqVec q m)) = R.ve x θ (p.freqVec q m) := by
  simp only [freqVec, map_add, map_sum, map_smul, star_add, star_sum, h.xi.real]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [star_smul, (h.k hi).real]
  simp

theorem freq_free (m) : R.freeV 0 (p.freqVec q m) := by
  intro i
  simp only [freqVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  exact (h.xi.free i).add (Realm.free_sum fun _ hj => ((h.k hj).free i).smul _)

theorem map_D (L : R.Op)
    (hd : ∀ j ∈ R.slot q, ∀ a, L (R.d j a) = R.d j (L a))
    (hm : ∀ {v}, Fixed v → ∀ i a, L (v i * a) = v i * L a)
    (i a) : L (p.D q i a) = p.D q i (L a) := by
  rw [D_apply, D_apply, map_add, map_smul, hm h.xi, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hm (h.k hj), hd j hj]

theorem d_D (j i a) : R.d j (p.D q i a) = p.D q i (R.d j a) := by
  apply h.map_D _ (fun _ _ => R.d_comm _ _)
  intro v hv r b
  rw [R.d_mul, (hv.free r).d_eq_zero (Nat.zero_le _), zero_mul, zero_add]

theorem commute (i j a) : p.D q i (p.D q j a) = p.D q j (p.D q i a) :=
  h.map_D _ (fun _ _ _ => (h.d_D ..).symm)
    (fun hv i => p.D_free_mul ((hv.free i).mono (Nat.zero_le q)) _) _ _

theorem part_D (b s i a) :
    R.part b s (p.D q i a) = p.D q i (R.part b s a) :=
  R.part_comm _ _ _ (fun _ _ _ => (h.d_D ..).symm) a

theorem P_D (i a) : R.P (p.D q i a) = p.D q i (R.P a) := by
  apply h.map_D _ (fun _ _ => R.P_d _)
  intro v hv r b
  apply R.via
  intro T hT t ht θ
  rw [map_mul (R.eval ..), R.eval_P _ hT ht, R.eval_P _ hT ht, Tube.prim, Tube.prim]
  refine Eq.trans ?_ (intervalIntegral_const_mul (R.alongMul b hT ht θ) _)
  refine intervalIntegral_congr fun s hs => ?_
  rw [map_mul, mul_left_comm]
  have hst := (hv.tube hT (Tube.sub ht hs) θ).trans (hv.tube hT ht θ).symm
  exact congrArg (· * _) (congrFun hst r)

theorem grad_closed (a) : ClosedFor (p.D q) (grad (p.D q) a) :=
  fun i j => h.commute i j a

end Here

end Packet

/-! ## Commuting a symbol operation -/

variable {D : Vec R.Op} (L : R.Op)

theorem vec_grad (h : ∀ i a, L (D i a) = D i (L a)) (a) :
    vec L (grad D a) = grad D (L a) :=
  funext fun i => h i a

theorem map_divergence (h : ∀ i a, L (D i a) = D i (L a)) (v) :
    L (div D v) = div D (vec L v) := by
  simp only [div_apply, map_sum, h, vec_apply]

theorem vec_mulVec {M : Mat R.A} (h : ∀ i j a, L (M i j * a) = M i j * L a) (v) :
    vec L (M *ᵥ v) = M *ᵥ vec L v := by
  funext i
  simp only [vec_apply, Matrix.mulVec, dotProduct, map_sum, h]

end

open Realm

/-! ## Detail calculus

Working at a single slot. The unknown class `Z` for a slot diagonal problem
is "in detail" and divergence-free. The residual should be `ClosedFor`;
at fast slots this allows also arbitrary means.
-/

variable {p : Packet R} {q : ℕ}

namespace ClosedFor

variable {D : Vec R.Op} {x y : Vec R.A}

theorem zero : ClosedFor D 0 := fun _ _ => by simp

theorem add (hx : ClosedFor D x) (hy : ClosedFor D y) :
    ClosedFor D (x + y) := fun i j => by
  simp only [Pi.add_apply, map_add, hx i j, hy i j]

theorem sub (hx : ClosedFor D x) (hy : ClosedFor D y) :
    ClosedFor D (x - y) := fun i j => by
  simp only [Pi.sub_apply, map_sub, hx i j, hy i j]

theorem map (hx : ClosedFor D x) (L : R.Op) (h : ∀ i a, L (D i a) = D i (L a)) :
    ClosedFor D (vec L x) := fun i j => by
  rw [vec_apply, vec_apply, ← h, ← h, hx]

end ClosedFor

namespace Packet

theorem grad_split (a) :
    grad (p.D q) a = cI • (a • p.ξ q) + grad (p.D₀ q) a := by
  funext i
  rw [grad_apply, D_eq, mul_comm]
  rfl

/-- Divergence-free vectors in a detail. -/
structure Z (p : Packet R) (q : ℕ) (x : Vec R.A) : Prop where
  proj : vec (p.proj q) x = x
  sol : div (p.D q) x = 0

theorem Z.zero : p.Z q 0 := ⟨map_zero _, map_zero _⟩

theorem Z.sub {x y} (hx : p.Z q x) (hy : p.Z q y) : p.Z q (x - y) :=
  ⟨by rw [map_sub, hx.proj, hy.proj], by rw [map_sub, hx.sol, hy.sol, sub_self]⟩

theorem Z.free {x} (hx : p.Z q x) : R.freeV (q + 1) x :=
  hx.proj ▸ fun _ => R.free_part _ _ _

theorem Z.map {x} (hx : p.Z q x) (L : R.Op)
    (hd : ∀ i a, L (R.d i a) = R.d i (L a))
    (hD : ∀ i a, L (p.D q i a) = p.D q i (L a)) : p.Z q (vec L x) := by
  constructor
  · suffices vec (p.proj q) (vec L x) = vec L (vec (p.proj q) x) by rwa [hx.proj] at this
    exact funext fun i => R.part_comm _ _ L (fun i _ => hd i) (x i)
  · rw [← map_divergence L hD, hx.sol, map_zero]

theorem Z.prim {x} (hx : p.Z q x) (h : p.Here q) : p.Z q (vec R.P x) :=
  hx.map _ (R.P_d) h.P_D

theorem proj_leaf {a} (ha : R.free (p.b + 1) a) : p.proj p.b a = a := by
  simpa only [proj, part, ↓reduceIte] using R.cut_free ha

theorem proj_leafV {x} (hx : R.freeV (p.b + 1) x) : vec (p.proj p.b) x = x :=
  funext fun i => proj_leaf (hx i)

theorem proj_fast (hf : p.b < q) {a} (ha : R.free (q + 1) a) :
    p.proj q a = a - R.cut q a := by
  rw [proj, part, ite_eq_right hf.ne', LinearMap.sub_apply, R.cut_free ha]

theorem proj_fastV (hf : p.b < q) {x} (hx : R.freeV (q + 1) x) :
    vec (p.proj q) x = x - vec (R.cut q) x :=
  funext fun i => proj_fast hf (hx i)

theorem proj_zero (hf : p.b < q) {a} (ha : R.free q a) : p.proj q a = 0 := by
  rw [proj_fast hf (ha.mono q.le_succ), R.cut_free ha, sub_self]

theorem proj_mul {a} (ha : R.free q a) (b) : p.proj q (a * b) = a * p.proj q b := by
  rw [proj, part]
  split <;> simp only [LinearMap.sub_apply, R.cut_mul ha, R.cut_mul (ha.mono q.le_succ), mul_sub]

namespace Here
variable (h : p.Here q)
include h

theorem proj_proj (a) : p.proj q (p.proj q a) = p.proj q a := by
  rw [proj, R.part_part h.mem.left h.mem.left, ite_eq_left rfl]

theorem proj_D (i a) : p.proj q (p.D q i a) = p.D q i (p.proj q a) :=
  h.part_D ..

theorem proj_projV (x) : vec (p.proj q) (vec (p.proj q) x) = vec (p.proj q) x :=
  funext fun i => h.proj_proj (x i)

theorem fast_free (hf : p.b < q) {a} (ha : R.free q a) (i) :
    p.D q i a = 0 := by
  rw [h.fast hf, p.D₀_free ha]

theorem closed_remainder {r} (hr : R.freeV (q + 1) r) :
    ClosedFor (p.D q) (r - vec (p.proj q) r) := by
  rcases h.mem.left.eq_or_lt with e | hf
  · subst q
    rw [proj_leafV hr, sub_self]
    exact .zero
  rw [proj_fastV hf hr, sub_sub_cancel]
  intro i j
  simp only [vec_apply, h.fast_free hf (R.free_cut _ _)]

end Here
end Packet

/-! ## Frame algebra

Use the same identities on symbol and point levels.
-/

omit [Scale] in
theorem dot_transpose {A : Type} [CommRing A] (a : Vec A) (F : Mat A) (b : Vec A) :
    a ⬝ᵥ Fᵀ *ᵥ b = F *ᵥ a ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem dot_norm_le (a b : Vec 𝓒) : ‖a ⬝ᵥ b‖ ≤ ‖a‖ * ‖b‖ :=
  norm_dotProduct_ultra ..

attribute [scoped trop_rule] dot_norm_le norm_star Matrix.norm_transpose norm_matMul_le
  norm_mulVec_le

theorem cre_star_mul_nonneg (z : 𝓒) : 0 ≤ cre (star z * z) := by
  rw [cre_mul, cre_star, cim_star, neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem cre_star_mul_norm (z : 𝓒) : ‖cre (star z * z)‖ = ‖z‖ ^ 2 := by
  have h := norm_eq_max (star z * z)
  rw [star_eq_iff.mp (by rw [star_mul, star_star]), norm_zero, max_eq_left (norm_nonneg _)] at h
  rw [← h, norm_mul, norm_star, sq]

theorem star_dot_nonneg (v : Vec 𝓒) : 0 ≤ cre (star v ⬝ᵥ v) := by
  rw [dotProduct, map_sum]
  exact Finset.sum_nonneg fun _ _ => cre_star_mul_nonneg _

@[scoped trop_rule] theorem norm_star_vec_le (v : Vec 𝓒) : ‖star v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (norm_star (v i)).le.trans (norm_le_pi_norm _ _)

theorem star_dot_norm (v : Vec 𝓒) : ‖cre (star v ⬝ᵥ v)‖ = ‖v‖ ^ 2 := by
  refine le_antisymm (by trop) ?_
  rw [← Real.le_sqrt (norm_nonneg _) (norm_nonneg _),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _), ← cre_star_mul_norm, dotProduct, map_sum]
  exact norm_mono (cre_star_mul_nonneg _) (Finset.single_le_sum
    (f := fun j => cre (star (v j) * v j))
    (fun _ _ => cre_star_mul_nonneg _) (Finset.mem_univ i))

section
omit [Scale]
variable {A : Type} [CommRing A]

/-- Frame / cofactor / Gram. -/
structure Triad (F C G : Mat A) : Prop where
  gram : G = Fᵀ * F
  left : Cᵀ * F = 1

namespace Triad
variable {F C G : Mat A} (h : Triad F C G)
include h

theorem right : F * Cᵀ = 1 := mul_eq_one_comm.mp h.left

theorem dual : Fᵀ * C = 1 := by
  simpa using congrArg Matrix.transpose h.left

theorem dual' : C * Fᵀ = 1 := by
  simpa using congrArg Matrix.transpose h.right

theorem co_gram : C * G = F := by rw [h.gram, ← mul_assoc, h.dual', one_mul]

theorem gram_inv : G * (Cᵀ * C) = 1 := by
  rw [h.gram, mul_assoc, ← mul_assoc F, h.right, one_mul, h.dual]

theorem recover (a) : Cᵀ *ᵥ F *ᵥ a = a := by
  rw [Matrix.mulVec_mulVec, h.left, Matrix.one_mulVec]

theorem recover_dual (d) : Fᵀ *ᵥ C *ᵥ d = d := by
  rw [Matrix.mulVec_mulVec, h.dual, Matrix.one_mulVec]

theorem pair (a b) : F *ᵥ a ⬝ᵥ C *ᵥ b = a ⬝ᵥ b := by
  rw [← dot_transpose, h.recover_dual]

theorem pair_gram (a b) : a ⬝ᵥ G *ᵥ b = F *ᵥ a ⬝ᵥ F *ᵥ b := by
  rw [h.gram, ← Matrix.mulVec_mulVec, dot_transpose]

end Triad
end

namespace Packet.Framed

variable {n : Frame R} (hn : p.Framed q n)
include hn

theorem mono {r} (le : q ≤ r) : p.Framed r n :=
  { hn with freeF := hn.freeF.mono le, freeB := hn.freeB.mono le }

theorem succ : p.Framed (q + 1) n := hn.mono q.le_succ

theorem freeG : R.freeM q n.G := hn.freeF.transpose.mul hn.freeF

theorem freeC : R.freeM q n.C := hn.freeF.adjugate.transpose

theorem free_act {x} (hx : R.freeV q x) : R.freeV q (n.act x) :=
  (hn.freeG.mulVec hx).add (hn.freeB.mulVec hx.prim)

theorem det_sym : n.F.det = 1 :=
  A.ext fun x θ => by rw [eval_det, hn.det, map_one]

theorem triad : Triad n.F n.C n.G := by
  refine ⟨rfl, ?_⟩
  rw [Frame.C, Matrix.transpose_transpose, adj_mul_cancel hn.det_sym]

variable (x : X) (θ : Θ ι)

theorem point : Triad (R.me x θ n.F) (R.me x θ n.C) (R.me x θ n.G) := by
  constructor
  · rw [hn.triad.gram, map_mul, me_transpose]
  · rw [← me_transpose, ← map_mul, hn.triad.left, map_one]

theorem sizeC : ‖R.me x θ n.C‖ ≤ p.C ^ 2 := by
  rw [Frame.C, me_transpose, me_adjugate, Matrix.norm_transpose]
  exact (norm_adjugate_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (hn.sizeF ..) _)

theorem sizeG : ‖R.me x θ n.G‖ ≤ p.C ^ 2 := by
  rw [(hn.point x θ).gram]
  trop [hn.sizeF x θ]

theorem lower (a) : ‖a‖ ≤ p.C ^ 2 * ‖R.me x θ n.F *ᵥ a‖ := by
  trop [hn.sizeC x θ, congrArg norm ((hn.point x θ).recover a)]

theorem lower_dual (d) : ‖d‖ ≤ p.C * ‖R.me x θ n.C *ᵥ d‖ := by
  trop [hn.sizeF x θ, congrArg norm ((hn.point x θ).recover_dual d)]

theorem elliptic (d) (hd : star d = d) :
    let k := R.me x θ n.C *ᵥ d
    ‖k ⬝ᵥ k‖ = ‖k‖ ^ 2 := by
  rw [Frame.C, me_transpose, me_adjugate]
  trop [(hn.sector x θ).dual_lower d hd]

theorem energy (a) :
    ‖R.me x θ n.F *ᵥ a‖ ^ 2 ≤ ‖cre (star a ⬝ᵥ R.me x θ n.G *ᵥ a)‖ := by
  rw [(hn.point x θ).gram]
  exact (hn.sector x θ).lower a

/-- Complex conjugation in label coordinates preserves physical size. -/
theorem conjugate (a) : ‖R.me x θ n.F *ᵥ star a‖ = ‖R.me x θ n.F *ᵥ a‖ := by
  have h a := hn.energy x θ a
  simp_rw [(hn.point x θ).pair_gram] at h
  have h' := h (star a)
  rw [star_star] at h'
  trop [h a, h']

end Packet.Framed

/-! ## Closedness of through-slot symbols and `Z` -/

theorem Realm.continuous_d (i) : Continuous (R.d i) :=
  ((R.d i).mkContinuous _ fun a => R.norm_d a i).continuous

theorem Realm.isClosed_free : IsClosed {a | R.free q a} := by
  simp_rw [R.free_iff, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_d i) continuous_const

theorem Realm.isClosed_freeV : IsClosed {x | R.freeV q x} := by
  simp_rw [freeV, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_free.preimage
    (show Continuous (fun x : Vec R.A => x i) from continuous_apply i)

namespace Packet

theorem continuous_D (i) : Continuous (p.D q i) := by
  change Continuous fun a => p.D q i a
  simp_rw [D_apply]
  exact (continuous_const.smul (continuous_const.mul continuous_id)).add
    (continuous_finsetSum _ fun j _ => continuous_const.mul (Realm.continuous_d j))

theorem continuous_proj : Continuous (p.proj q) := by
  refine ((p.proj q).mkContinuous 1 fun a => ?_).continuous
  rw [one_mul]
  exact norm_le (norm_nonneg a) fun x => R.at_part (eval_norm_le a x) _ _

theorem isClosed_Z : IsClosed {x | p.Z q x} := by
  have e x : p.Z q x ↔ vec (p.proj q) x = x ∧ div (p.D q) x = 0 :=
    ⟨fun h => ⟨h.proj, h.sol⟩, fun h => ⟨h.1, h.2⟩⟩
  simp_rw [e, ofPred_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_pi fun i => continuous_proj.comp (continuous_apply i))
      continuous_id
  · simp_rw [div_apply]
    exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_D i).comp
      (continuous_apply i)) continuous_const

end Packet

/-! ## Tube estimates -/

variable {T : Tube X} {t s : 𝓡}

namespace Tube

theorem mem (ht : t ∈ T.I) (hs : s ∈ Icc T.o t) : s ∈ T.I := (T.interval t ht).2 hs

theorem now (ht : t ∈ T.I) : t ∈ Icc T.o t := ⟨le ht, le_rfl⟩

theorem past (ht : t ∈ T.I) (hs : s ∈ uIcc T.o t) : s ∈ Icc T.o t := by
  rwa [uIcc_of_le (le ht)] at hs

theorem Weight.less (w : T.Weight) (ht : t ∈ T.I) (hs : s ∈ Icc T.o t) : w.w s ≤ w.w t :=
  w.mono (mem ht hs) ht hs.2

theorem kernel_le (ht : t ∈ T.I) (hs : s ∈ Icc T.o t) :
    ‖T.δ t s * T.speed s‖ ≤ 1 := by
  trop [T.δ_le t ht s hs, T.speed_le s (mem ht hs)]

end Tube

/-- Absorb a tube-weighted estimate on any index family with uniform
bound (the latter need not have the right price). -/
theorem absorb {w : T.Weight} {Y : Type} (t : Y → 𝓡) (g : Y → ℝ)
    (ht : ∀ y, t y ∈ T.I) (bounded : ∃ K, ∀ y, g y ≤ K)
    {δ M : ℝ} (hd : δ ∈ Ioo 0 1) (hm : 0 ≤ M)
    (improve : ∀ B, M ≤ B → (∀ y, g y ≤ B * w.w (t y)) →
      ∀ y, g y ≤ δ * (B * w.w (t y))) :
    ∀ y, g y ≤ M * w.w (t y) := by
  have htst : AbsorptionTest (fun B => ∀ y, g y ≤ B * w.w (t y)) :=
    .all fun y => (AbsorptionTest.bound _).scaleRight (w.pos _ (ht y)).le
  apply htst.absorb
  · obtain ⟨K, h⟩ := bounded
    refine ⟨max K 0 / w.w T.o, fun y => ((h y).trans (le_max_left _ 0)).trans ?_⟩
    trop [w.pos _ T.start, w.mono T.start (ht y) (Tube.le (ht y)), le_max_right K 0]
  · intro B gt h
    refine ⟨δ * B, mul_lt_of_lt_one_left (hm.trans_lt gt) hd.2, ?_⟩
    simpa only [mul_assoc] using improve _ gt.le h

/-! ## Moving coefficient -/

theorem Moves.deriv {f g : R.A} (h : Moves f g) (hT : T ∈ R.tubes)
    (ht : t ∈ T.I) (θ) (hs : s ∈ uIcc T.o t) :
    HasDerivWithinAt (fun r => R.eval (T.path r) θ f)
      (T.speed s * R.eval (T.path s) θ g) (uIcc T.o t) s := by
  have n := (T.speed_ni.mul (R.along g hT θ)).mono (Tube.sub ht)
  have d := hasDerivWithinAt_intervalIntegral ordConnected_uIcc n left_mem_uIcc hs
  exact (d.add_const (R.eval (T.path T.o) θ f)).congr_of_mem
    (fun r hr => sub_eq_iff_eq_add.mp (h T hT r (Tube.sub ht hr) θ)) hs

theorem Moves.product {f g : R.A} (h : Moves f g) (a) :
    R.P (f * a + g * R.P a) = f * R.P a := by
  apply R.via
  intro T hT t ht θ
  -- Transport each primitive value with the kernel to final time.
  let Y s := T.δ t s * R.eval (T.path s) θ (R.P a)
  have ny : NearlyInternalOn Y (uIcc T.o t) :=
    ((T.δ_ni _ ht).mono (fun _ => Tube.past ht)).mul
      ((R.along _ hT θ).mono (Tube.sub ht))
  have prim s (hs : s ∈ uIcc T.o t) :
      Y s = intervalIntegral T.o s fun r => T.δ t r * T.speed r * R.eval (T.path r) θ a := by
    have hs' := Tube.sub ht hs
    dsimp only [Y]
    rw [R.eval_P a hT hs', Tube.prim]
    refine (intervalIntegral_const_mul (R.alongMul a hT hs' θ) _).symm.trans ?_
    refine intervalIntegral_congr fun r hr => ?_
    rw [← mul_assoc, ← mul_assoc,
      T.chain t ht s (Tube.past ht hs) r (Tube.past hs' hr)]
  have nf := (R.along f hT θ).mono (Tube.sub ht)
  rw [map_mul, R.eval_P _ hT ht, Tube.prim]
  refine (intervalIntegral_eq_sub (nf.mul ny) ?_).trans ?_
  · intro s hs
    have dy := (hasDerivWithinAt_intervalIntegral ordConnected_uIcc (R.alongMul a hT ht θ)
      left_mem_uIcc hs).congr_of_mem prim hs
    have d := (h.deriv hT ht θ hs).mul dy
    rw [map_add, map_mul, map_mul]
    refine d.congr_deriv ?_
    dsimp [Y]
    ring
  · rw [prim _ left_mem_uIcc, intervalIntegral_same, mul_zero, sub_zero,
      prim _ right_mem_uIcc, R.eval_P a hT ht, Tube.prim]

theorem moving_matrix {H J : Mat R.A} (h : ∀ i j, Moves (H i j) (J i j)) (x) :
    vec R.P (H *ᵥ x + J *ᵥ vec R.P x) = H *ᵥ vec R.P x := by
  funext i
  simp only [vec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun j _ => (h i j).product _

/-! ## Estimating a primitive -/

namespace Realm
variable (R)

theorem kernel_ve (hT : T ∈ R.tubes) (ht : t ∈ T.I) (θ x) :
    NearlyInternalOn (fun s => (T.δ t s * T.speed s) • R.ve (T.path s) θ x) (uIcc T.o t) :=
  .pi fun i => R.alongMul (x i) hT ht θ

theorem ve_prim (hT : T ∈ R.tubes) (ht : t ∈ T.I) (θ x) :
    R.ve (T.path t) θ (vec R.P x) =
      intervalIntegral T.o t fun s => (T.δ t s * T.speed s) • R.ve (T.path s) θ x :=
  funext fun i => (R.eval_P (x i) hT ht θ).trans
    (intervalIntegral_clm (kernel_ve R hT ht θ x) (ContinuousLinearMap.proj i))

/-- Estimate against a fixed test, say a matrix or a linear form. -/
theorem prim_test {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [NormedSpace 𝓒 E] [IsScalarTower 𝓡 𝓒 E]
    (hT : T ∈ R.tubes) (ht : t ∈ T.I) (L : Vec 𝓒 →ₗ[𝓒] E)
    {θ x B} (h : ∀ s ∈ Icc T.o t, ‖L (R.ve (T.path s) θ x)‖ ≤ B) :
    ‖L (R.ve (T.path t) θ (vec R.P x))‖ ≤ B := by
  let M := (L.restrictScalars 𝓡).toContinuousLinearMap
  have ni := R.kernel_ve hT ht θ x
  change ‖M _‖ ≤ B
  rw [R.ve_prim hT ht, ← intervalIntegral_clm ni M]
  refine norm_intervalIntegral_le_short (ni.clm M) (T.length _ ht) ?_
  intro s hs
  change ‖L _‖ ≤ B
  rw [map_smul]
  have hs' := Tube.past ht hs
  exact um_smul_left (Tube.kernel_le ht hs') (h s hs')

theorem prim_le (hT : T ∈ R.tubes) (ht : t ∈ T.I) {θ x B}
    (h : ∀ s ∈ Icc T.o t, ‖R.ve (T.path s) θ x‖ ≤ B) :
    ‖R.ve (T.path t) θ (vec R.P x)‖ ≤ B :=
  R.prim_test hT ht LinearMap.id h

end Realm

/-! ## Weighted prices -/

namespace Tube.Weight.Cost

variable {w : T.Weight} {x y : Vec R.A} {M K : ℝ}

theorem nonneg (hx : w.Cost x M) : 0 ≤ M :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hx _ T.start 0)) (w.pos _ T.start)

theorem mono (hx : w.Cost x M) (h : M ≤ K) : w.Cost x K :=
  fun t ht θ => (hx t ht θ).trans (mul_le_mul_of_nonneg_right h (w.pos _ ht).le)

theorem add (hx : w.Cost x M) (hy : w.Cost y M) : w.Cost (x + y) M := by
  intro t ht θ
  rw [map_add]
  trop [hx t ht θ, hy t ht θ]

theorem sub (hx : w.Cost x M) (hy : w.Cost y M) : w.Cost (x - y) M := by
  intro t ht θ
  rw [map_sub]
  trop [hx t ht θ, hy t ht θ]

theorem prim (hx : w.Cost x M) (hT : T ∈ R.tubes) : w.Cost (vec R.P x) M :=
  fun _ ht _ => R.prim_le hT ht fun _ hs =>
    (hx _ (Tube.mem ht hs) _).trans (mul_le_mul_of_nonneg_left (w.less ht hs) hx.nonneg)

theorem cut (hx : w.Cost x M) (q) : w.Cost (vec (R.cut q) x) M := by
  intro t ht θ
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hx.nonneg (w.pos t ht).le)).mpr fun i =>
    R.at_cut (a := x i) (x := T.path t) (fun η => ?_) q θ
  exact (norm_le_pi_norm (R.ve (T.path t) η x) i).trans (hx t ht η)

end Tube.Weight.Cost

theorem Packet.Framed.cost_act {n} (hn : p.Framed q n) (hp : 1 < p.C)
    (hT : T ∈ R.tubes) {w : T.Weight} {x M} (hx : w.Cost x M) :
    w.Cost (n.act x) (p.C ^ 2 * M) := by
  intro t ht θ
  rw [Frame.act_apply, map_add, ve_mulVec, ve_mulVec]
  trop [hp, hn.sizeG (T.path t) θ, hn.sizeB (T.path t) θ, hx t ht θ,
    hx.prim hT t ht θ, hx.nonneg, w.pos t ht]

/-! ## Fiber restrictions -/

namespace Fiber

variable (f : Fiber p q T) {θ : Θ ι}

theorem mem : f.center ∈ f.circle := fun _ _ => rfl

theorem recenter (hθ : θ ∈ f.circle) : (mk θ : Fiber p q T).circle = f.circle :=
  Set.ext fun _ =>
    ⟨fun h i hi => (h i hi).trans (hθ i hi), fun h i hi => (h i hi).trans (hθ i hi).symm⟩

theorem shift (hθ : θ ∈ f.circle) {i} (hi : R.lev i = q) (r : 𝓡) :
    θ + r • axis i ∈ f.circle := by
  intro j hj
  have ne : j ≠ i := fun e => hj (e ▸ hi)
  simp [axis, ne, hθ j hj]

theorem matrix {A} (ha : R.freeM q A) (hθ : θ ∈ f.circle) :
    f.me t θ A = f.me t f.center A :=
  freeM_iff.mp ha _ _ _ fun i hi => hθ i hi.ne

theorem fixed (hT : T ∈ R.tubes) (ht : t ∈ T.I) (θ) {v} (hv : Fixed v) :
    f.ve t θ v = f.ve T.o f.center v :=
  (hv.tube hT ht θ).trans (hv.free.eq _ _ _ fun _ hi => (Nat.not_lt_zero _ hi).elim)

theorem ve_xi (h : p.Here q) (hT : T ∈ R.tubes) (ht : t ∈ T.I) (θ) :
    f.ve t θ (p.ξ q) = f.xi :=
  f.fixed hT ht θ h.xi

theorem xi_ne (e : Fiber p p.b T) (hp : p.Valid) : e.xi ≠ 0 := by
  have h : p.Here p.b := ⟨hp, le_rfl, hp.b_lt⟩
  exact norm_pos_iff.mp (h.freq_pos.trans_le (h.xi_lower ..))

theorem real_xi (h : p.Here q) : star f.xi = f.xi := h.xi.real _ _

theorem bernstein {a B} {i} (hi : R.lev i = q) (hθ : θ ∈ f.circle)
    (ha : ∀ η ∈ f.circle, ‖f.ev t η a‖ ≤ B) :
    ‖f.ev t θ (R.d i a)‖ ≤ R.rate q * B := by
  simpa only [hi] using R.axis_d i (fun r => ha _ (f.shift hθ hi r))

/-- Bound on the fiber at one time. -/
def Bound (t : 𝓡) (x : Vec R.A) (B : ℝ) := ∀ θ ∈ f.circle, ‖f.ve t θ x‖ ≤ B

theorem bound_norm (t x) : f.Bound t x ‖x‖ := fun _ _ => R.norm_ve_le ..

variable {f} {x : Vec R.A} {B K : ℝ}

theorem Bound.mono (hx : f.Bound t x B) (h : B ≤ K) : f.Bound t x K :=
  fun _ hθ => (hx _ hθ).trans h

theorem Bound.nonneg (hx : f.Bound t x B) : 0 ≤ B := (norm_nonneg _).trans (hx _ f.mem)

theorem Bound.deriv (hx : f.Bound t x B) {i} (hi : R.lev i = q) :
    f.Bound t (vec (R.d i) x) (R.rate q * B) := by
  intro θ hθ
  refine (pi_norm_le_iff_of_nonneg (by trop [R.one_le_rate q, hx.nonneg])).mpr fun j => ?_
  exact f.bernstein (a := x j) hi hθ fun η hη =>
    (norm_le_pi_norm (f.ve t η x) j).trans (hx η hη)

variable {a b : R.A}

theorem d_congr (h : ∀ θ ∈ f.circle, f.ev t θ a = f.ev t θ b)
    {i} (hi : R.lev i = q) (hθ : θ ∈ f.circle) :
    f.ev t θ (R.d i a) = f.ev t θ (R.d i b) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← norm_le_zero_iff]
  simpa using f.bernstein (a := a - b) (B := 0) hi hθ
    (fun η hη => by rw [map_sub, h η hη, sub_self, norm_zero])

theorem Line.grad₀ {i k} (line : f.Line i k) (ha : R.free (q + 1) a)
    (ht : t ∈ T.I) (hθ : θ ∈ f.circle) :
    f.ve t θ (grad (p.D₀ q) a) = f.ev t θ (R.d i a) • k :=
  funext fun j => (line.eq t ht θ hθ _ ha j).trans (mul_comm ..)

theorem Line.ve_grad {i k} (line : f.Line i k) (h : p.Here q) (hT : T ∈ R.tubes)
    (ha : R.free (q + 1) a) (ht : t ∈ T.I) (hθ : θ ∈ f.circle) :
    f.ve t θ (grad (p.D q) a) = (cI * f.ev t θ a) • f.xi + f.ev t θ (R.d i a) • k := by
  rw [Packet.grad_split, map_add, map_smul, ve_smul, line.grad₀ ha ht hθ,
    f.ve_xi h hT ht, smul_smul]

theorem Line.kills {i k} (line : f.Line i k) (h : p.Here q) (hT : T ∈ R.tubes)
    (ht : t ∈ T.I) {b} (hb : b ⬝ᵥ f.xi = 0) (hk : b ⬝ᵥ k = 0) :
    f.Kills t b := by
  intro θ hθ a ha
  change b ⬝ᵥ f.ve t θ (grad (p.D q) a) = 0
  simp [line.ve_grad h hT ha ht hθ, hb, hk]

open Matrix in
theorem Travels.compare {L : Set 𝓡} {γ : ℝ} {l : ℕ} {n : Frame R} (h : f.Travels n L γ)
    (hn : p.Framed l n)
    {r} (hr : r ∈ T.I ∩ L) (ht : t ∈ T.I ∩ L) (hθ : θ ∈ f.circle) (k) :
    ‖f.me t θ n.C *ᵥ k‖ ≤ γ * ‖f.me r θ n.C *ᵥ k‖ := by
  let A := f.me r θ n.F * (f.me t θ n.C)ᵀ
  have eq : f.me t θ n.C *ᵥ k = Aᵀ *ᵥ f.me r θ n.C *ᵥ k := by
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec,
      (hn.point _ _).recover_dual]
  rw [eq]
  trop [h r hr t ht θ hθ]

end Fiber

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
