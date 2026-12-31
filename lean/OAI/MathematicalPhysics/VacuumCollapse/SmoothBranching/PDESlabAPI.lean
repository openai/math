module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Sobolev balls on time slabs: embeddings and smooth convergence

One-stop import for the main slab calculus API. This file:

* Adds a few `CBall` lemmas.
* `CBall.hFull`: joint bounds give full slab bounds at the same order.
* `HMixed.cBall`: mixed bounds give joint bounds through order `k` if `k+6 ≤ m`.
* `TendsCOn.shrinks_hFull`, `TendsCOn.good_hFull`: smooth convergence gives
  vanishing (if limit zero) and boundedness (always) in full norm.
* `Shrinks.hFull_tendsCOn`: converse with loss of six derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Filter Topology Set
open scoped ContDiff FastInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k j m : ℕ} {r b : ℝ}

namespace PDE

/-! ## Classical balls -/

section

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {t : Set F}

theorem CBall.comp {f : E → F} {g : F → G} (hg : CBall k t g b)
    (hf : CBall k s f r) (hst : MapsTo f s t) :
    CBall k s (g ∘ f) (k.factorial * b * max 1 r ^ k) := by
  have hb := hg.nonneg
  refine ⟨by positivity,
    fun x hx => (hg.contDiffAt _ (hst hx)).comp x (hf.contDiffAt x hx), fun x hx => ?_⟩
  apply (jnorm_comp (hg.contDiffAt _ (hst hx)) (hf.contDiffAt x hx)).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hg.bound _ (hst hx)) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (by positivity) (max_le_max_left _ (hf.bound x hx)) _)
    (by positivity) (by positivity)

theorem CBall.smul' {f : E → ℝ} {g : E → F} (hf : CBall k s f r) (hg : CBall k s g b) :
    CBall k s (f • g) (2 ^ k * r * b) := by
  have hr := hf.nonneg
  have hb := hg.nonneg
  refine ⟨by positivity,
    fun x hx => (hf.contDiffAt x hx).smul (hg.contDiffAt x hx), fun x hx => ?_⟩
  apply (jnorm_smul (hf.contDiffAt x hx) (hg.contDiffAt x hx)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound x hx) (by positivity))
    (hg.bound x hx) (jnorm_nonneg ..) (by positivity)

end

section
open SmoothBranching.Extensions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)} {f : (ι → ℝ) → E}

theorem CBall.pds (hf : CBall m s f r) (l : List ι) (hm : k + l.length ≤ m) :
    CBall k s (pds l f) r := by
  refine ⟨hf.nonneg, fun x hx => (hf.contDiffAt x hx).pds l (by exact_mod_cast hm),
    fun x hx => ?_⟩
  exact (jnorm_pds ((hf.contDiffAt x hx).of_le (by exact_mod_cast hm))).trans
    ((hf.lower hm).bound x hx)

theorem CBall.pd (hf : CBall (k + 1) s f r) (i : ι) : CBall k s (SmoothBranching.pd i f) r :=
  hf.pds [i] le_rfl

theorem CBall.of_pd (hb : 0 ≤ b) (hf : ∀ x ∈ s, ‖f x‖ ≤ b)
    (hd : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (h : ∀ i, CBall k s (SmoothBranching.pd i f) r) :
    CBall (k + 1) s f (max b (Fintype.card ι * r)) := by
  refine ⟨le_sup_of_le_left hb, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact contDiffAt_succ_of_pd (hd x hx) fun i => (h i).contDiffAt x hx
  · apply (jnorm_succ_le_of_pd (fun i => (h i).contDiffAt x hx)).trans
    apply max_le_max (hf x hx)
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ (fun i _ => (h i).bound x hx)

end

end PDE

open PDE

variable {I J K : Set ℝ} {u : V 4 → E} {t : ℝ}

namespace PDE

theorem CBall.slice' {s : Set (V 4)} {T : Set (V 3)} (hu : CBall m s u r)
    (h : MapsTo (tx t) T s) : CBall m T (slice u t) r := by
  let L := (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ _)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖tx 0 x‖ ≤ _
    rw [norm_tx, norm_zero, one_mul, max_eq_right (norm_nonneg x)]
  have e (x) : L x + tx t 0 = tx t x := by
    change tx 0 x + _ = _
    rw [← tx_add, zero_add, add_zero]
  have e' : slice u t = fun x => u (L x + tx t 0) := by
    funext x; rw [e]; rfl
  rw [e']
  refine ((hu.comp_add_right (tx t 0)).comp_clm_of_le_one L hL).restrict ?_
  intro x hx
  change L x + tx t 0 ∈ s
  rw [e]
  exact h hx

theorem CBall.slice (hu : CBall m (slab I) u r) (ht : t ∈ I) :
    CBall m univ (slice u t) r :=
  hu.slice' fun _ _ => ht

/-! ## Infimal radii and ball instances -/

theorem HSlab.of_forall_gt (h : ∀ R > r, HSlab m I u R) : HSlab m I u r :=
  ⟨le_of_forall_gt_imp_ge_of_dense fun R hR => (h R hR).nonneg,
    (h _ (lt_add_one r)).continuousOn,
    fun t ht => HBall.of_forall_gt fun R hR => (h R hR).ball t ht⟩

theorem HMixed.of_forall_gt (h : ∀ R > r, HMixed m k I u R) : HMixed m k I u r :=
  ⟨fun i hi => HSlab.of_forall_gt fun R hR => (h R hR).jet i hi,
    (h _ (lt_add_one r)).diff⟩

instance : AttainsZero (HSlab (E := E) m I) where
  at_zero := HSlab.of_forall_gt

instance : AttainsZero (HMixed (E := E) m k I) where
  at_zero := HMixed.of_forall_gt

instance : SMulBallLike (HSlab (E := E) m I) where
  smul := HSlab.smul

instance : SMulBallLike (HMixed (E := E) m k I) where
  smul := HMixed.smul

/-! ## From classical to Sobolev -/

theorem CBall.hSlab (hu : CBall m (slab I) u r) (hp : PerOn I u) :
    HSlab m I u (2 ^ m * r) :=
  ⟨mul_nonneg (by positivity) hu.nonneg,
    hu.contDiffOn.continuousOn, fun t ht => (hu.slice ht).hBall (hp t ht)⟩

theorem CBall.hMixed (hu : CBall m (slab I) u r) (hI : IsOpen I)
    (hp : PerOn I u) (hk : k ≤ m) : HMixed m k I u (2 ^ m * r) := by
  induction k generalizing u m with
  | zero => exact hMixed_zero.mpr (hu.hSlab hp)
  | succ k ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero k hk)
    | succ m =>
      refine (hMixed_succ_of_open hI).mpr ⟨hu.hSlab hp,
        fun y hy => (hu.contDiffAt y hy).differentiableAt (by simp), ?_⟩
      exact (ih (hu.pd 0) (hp.pd hI 0) (Nat.le_of_succ_le_succ hk)).mono
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ m)) hu.nonneg)

theorem CBall.hFull (hu : CBall m (slab I) u r) (hI : IsOpen I) (hp : PerOn I u) :
    HFull m I u (2 ^ m * r) :=
  hu.hMixed hI hp (Nat.sub_le ..)

theorem CBall.of_slabReps (hu : CBall m (slabReps K) u r) (hI : IsOpen I)
    (hp : PerOn I u) (hIK : I ⊆ K) : CBall m (slab I) u r := by
  refine hu.of_translates fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_reduce4 x
  refine ⟨_, ?_, (hp.eventuallyEq hI hx n).symm⟩
  rw [← hn]
  exact reduce4_mem_slabReps (slab_mono hIK hx)

theorem PerOn.exists_cBall (hp : PerOn I u) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hc : ∀ y ∈ slab K, ContDiffAt ℝ m u y) :
    ∃ r, CBall m (slab I) u r := by
  obtain ⟨_, h⟩ := PDE.exists_cBall (isCompact_slabReps hK) fun y hy => hc y hy.1
  exact ⟨_, h.of_slabReps hI hp hIK⟩

theorem PerOn.exists_hFull (hp : PerOn I u) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hc : ∀ y ∈ slab K, ContDiffAt ℝ m u y) : ∃ r, HFull m I u r := by
  obtain ⟨_, h⟩ := hp.exists_cBall hI hK hIK hc
  exact ⟨_, h.hFull hI hp⟩

/-! ## From Sobolev to classical -/

theorem HSlab.cBall (hu : HSlab m I u r) (hI : IsOpen I) (hm : 2 ≤ m) :
    CBall 0 (slab I) u (embConst * r) :=
  CBall.of_continuousOn (isOpen_slab hI) (mul_nonneg embConst_pos.le hu.nonneg)
    hu.continuousOn fun _ hy => hu.norm_le hm hy

section
open scoped RealArith

variable [FiniteDimensional ℝ E]

theorem HMixed.cBall (hu : HMixed m k I u r) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    CBall k (slab I) u (4 ^ k * embConst * r) := by
  induction k generalizing u m with
  | zero =>
    rw [pow_zero, one_mul]
    exact hu.hSlab.cBall hI (by omega)
  | succ k ih =>
    have he := mul_nonneg embConst_pos.le hu.nonneg
    apply (CBall.of_pd he (fun _ hy => hu.hSlab.norm_le (by omega) hy)
      (hu.diff 0 (Nat.succ_pos k))
      (fun i => ih (hu.pd hI hk i) (by omega))).mono
    apply max_le
    · rw [mul_assoc]
      exact le_mul_of_one_le_left he (one_le_pow₀ (by rarith))
    · rw [Fintype.card_fin, Nat.cast_ofNat, pow_succ']
      rarith

theorem HMixed.contDiffOn (hu : HMixed m k I u r) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    ContDiffOn ℝ k u (slab I) :=
  (hu.cBall hI hk).contDiffOn

theorem HFull.cBall (hu : HFull m I u r) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    CBall k (slab I) u (4 ^ k * embConst * r) :=
  (HMixed.lower hu le_rfl (Nat.le_sub_of_add_le hk)).cBall hI hk

theorem HFull.contDiffOn (hu : HFull m I u r) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    ContDiffOn ℝ k u (slab I) :=
  (hu.cBall hI hk).contDiffOn

end

end PDE

/-! ## Asymptotic estimates -/

variable {ι : Type*} {l : Filter ι} {d : ι → ℝ} {U : ι → V 4 → E}

namespace PDE

theorem Shrinks.m_lower (hu : Shrinks (HMixed m k I) l U) {n : ℕ}
    (hn : n ≤ m) (hj : j ≤ k) : Shrinks (HMixed n j I) l U :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.lower hn hj)

theorem Shrinks.f_lower (hu : Shrinks (HFull m I) l U) (hk : k ≤ m) :
    Shrinks (HFull k I) l U :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.lower hk)

theorem Shrinks.m_restrict (hu : Shrinks (HMixed m k I) l U) (h : J ⊆ I) :
    Shrinks (HMixed m k J) l U :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.restrict h)

theorem OK.c_hFull (hu : OK (CBall m (slab I)) l U d) (hI : IsOpen I)
    (hp : ∀ᶠ i in l, PerOn I (U i)) : OK (HFull m I) l U d :=
  hu.imp_mul (pow_pos (n := m) zero_lt_two) (hp.mono fun _ hi _ hf => hf.hFull hI hi)

theorem Shrinks.c_hFull (hu : Shrinks (CBall m (slab I)) l U) (hI : IsOpen I)
    (hp : ∀ᶠ i in l, PerOn I (U i)) : Shrinks (HFull m I) l U :=
  hu.imp_mul (pow_pos (n := m) zero_lt_two) (hp.mono fun _ hi _ hf => hf.hFull hI hi)

private theorem emb_mul_pos (k : ℕ) : 0 < 4 ^ k * embConst :=
  mul_pos (by positivity) embConst_pos

variable [FiniteDimensional ℝ E]

theorem OK.m_cBall (hu : OK (HMixed m k I) l U d) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    OK (CBall k (slab I)) l U d :=
  hu.imp_mul (emb_mul_pos k) (Eventually.of_forall fun _ _ hf => hf.cBall hI hk)

theorem Shrinks.m_cBall (hu : Shrinks (HMixed m k I) l U) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    Shrinks (CBall k (slab I)) l U :=
  hu.imp_mul (emb_mul_pos k) (Eventually.of_forall fun _ _ hf => hf.cBall hI hk)

theorem OK.f_cBall (hu : OK (HFull m I) l U d) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    OK (CBall k (slab I)) l U d :=
  hu.imp_mul (emb_mul_pos k) (Eventually.of_forall fun _ _ hf => hf.cBall hI hk)

theorem Shrinks.f_cBall (hu : Shrinks (HFull m I) l U) (hI : IsOpen I) (hk : k + 6 ≤ m) :
    Shrinks (CBall k (slab I)) l U :=
  hu.imp_mul (emb_mul_pos k) (Eventually.of_forall fun _ _ hf => hf.cBall hI hk)

/-! ## Smooth convergence -/

theorem Shrinks.hFull_tendsCOn (hu : Shrinks (HFull m I) l U)
    (hI : IsOpen I) (hk : k + 6 ≤ m) : TendsCOn k l U 0 (slab I) :=
  (hu.f_cBall hI hk).cBall_tendsCOn (isOpen_slab hI)

end PDE

variable {n : ℕ∞ω}

namespace TendsCOn

theorem perOn [l.NeBot] (hu : TendsCOn n l U u (slab I))
    (hp : ∀ᶠ i in l, PerOn I (U i)) : PerOn I u :=
  fun t ht x a => tendsto_nhds_unique_of_eventuallyEq
    ((hu (tx t _) ht).tendsto_apply tendsto_const_nhds)
    ((hu (tx t _) ht).tendsto_apply tendsto_const_nhds)
    (hp.mono fun _ hi => hi t ht x a)

theorem eventually_perOn_sub (hu : TendsCOn n l U u (slab I))
    (hp : ∀ᶠ i in l, PerOn I (U i)) : ∀ᶠ i in l, PerOn I (U i - u) := by
  rcases l.eq_or_neBot with rfl | h
  · exact eventually_bot
  · exact hp.mono fun _ hi => hi.sub (hu.perOn hp)

theorem good_cBall_slab (hu : TendsCOn n l U u (slab J)) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, PerOn I (U i)) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hKJ : K ⊆ J) :
    Good (CBall m (slab I)) l U :=
  ((hu.mono (inter_subset_left.trans (slab_mono hKJ))).good_cBall hm
    (isCompact_slabReps hK)).imp (hp.mono fun _ hi _ hf => hf.of_slabReps hI hi hIK)

theorem shrinks_cBall_slab (hu : TendsCOn n l U 0 (slab J)) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, PerOn I (U i)) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hKJ : K ⊆ J) :
    Shrinks (CBall m (slab I)) l U :=
  ((hu.mono (inter_subset_left.trans (slab_mono hKJ))).shrinks_cBall hm
    (isCompact_slabReps hK)).imp (hp.mono fun _ hi _ hf => hf.of_slabReps hI hi hIK)

theorem shrinks_cBall_slab_sub (hu : TendsCOn n l U u (slab J)) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, PerOn I (U i)) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hKJ : K ⊆ J) :
    Shrinks (CBall m (slab I)) l (fun i => U i - u) :=
  hu.sub_limit.shrinks_cBall_slab hm
    ((hu.mono (slab_mono (hIK.trans hKJ))).eventually_perOn_sub hp) hI hK hIK hKJ

theorem good_hFull (hu : TendsCOn n l U u (slab J)) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, PerOn I (U i)) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hKJ : K ⊆ J) :
    Good (HFull m I) l U :=
  (hu.good_cBall_slab hm hp hI hK hIK hKJ).c_hFull hI hp

theorem shrinks_hFull (hu : TendsCOn n l U 0 (slab J)) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, PerOn I (U i)) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hKJ : K ⊆ J) :
    Shrinks (HFull m I) l U :=
  (hu.shrinks_cBall_slab hm hp hI hK hIK hKJ).c_hFull hI hp

theorem shrinks_hFull_sub (hu : TendsCOn n l U u (slab J)) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, PerOn I (U i)) (hI : IsOpen I) (hK : IsCompact K)
    (hIK : I ⊆ K) (hKJ : K ⊆ J) :
    Shrinks (HFull m I) l (fun i => U i - u) :=
  hu.sub_limit.shrinks_hFull hm
    ((hu.mono (slab_mono (hIK.trans hKJ))).eventually_perOn_sub hp) hI hK hIK hKJ

end TendsCOn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
