module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Sobolev bounds and smooth convergence

Bridge `CBall` / `HBall` / `TendsCOn`. In particular:

* `TendsCOn.shrinks_cBall`, `Shrinks.cBall_tendsCOn`: vanishing in
  `CBall` amounts to compact smooth convergence to zero (with usual
  domain provisos);
* `TendsCOn.good_hBall`, `TendsCOn.shrinks_hBall`: for periodic
  functions, smooth convergence gives boundedness, and convergence to
  zero gives vanishing, in the corresponding Sobolev norm;
* `Shrinks.hBall_tendsCOn`: converse with loss of two derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Filter Topology Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k m : ℕ} {n : ℕ∞ω} {ι : Type*} {l : Filter ι} {d : ι → ℝ}

namespace PDE

local notation "X" => Fin 3 → ℝ

variable {f : X → E} {r : ℝ} {u : ι → X → E}

instance : SMulBallLike (HBall (E := E) m) where
  smul := HBall.smul

instance : AttainsZero (HBall (E := E) m) where
  at_zero := HBall.of_forall_gt

theorem Shrinks.h_lower (hu : Shrinks (HBall m) l u) (hk : k ≤ m) : Shrinks (HBall k) l u :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.lower hk)

theorem CBall.of_cube (hf : CBall m cube f r) (hp : IsPeriodic f) : CBall m univ f r := by
  refine hf.of_translates fun x _ => ?_
  obtain ⟨a, ha⟩ := exists_mem_cube_add x
  exact ⟨_, ha, Eventually.of_forall fun z => (hp z a).symm⟩

theorem IsPeriodic.exists_cBall (hp : IsPeriodic f) (hf : ContDiff ℝ m f) :
    ∃ r, CBall m univ f r := by
  obtain ⟨r, hr⟩ := PDE.exists_cBall isCompact_cube fun _ _ => hf.contDiffAt
  exact ⟨r, hr.of_cube hp⟩

theorem CBall.hBall (hf : CBall m univ f r) (hp : IsPeriodic f) : HBall m f (2 ^ m * r) :=
  hBall_of_iteratedFDeriv hp hf.contDiff fun _ hi x => hf.norm_iteratedFDeriv_le hi (mem_univ x)

theorem OK.c_hBall (hu : OK (CBall m univ) l u d) (hp : ∀ᶠ i in l, IsPeriodic (u i)) :
    OK (HBall m) l u d :=
  hu.imp_mul (pow_pos (n := m) zero_lt_two) (hp.mono fun _ hi _ hf => hf.hBall hi)

theorem Shrinks.c_hBall (hu : Shrinks (CBall m univ) l u) (hp : ∀ᶠ i in l, IsPeriodic (u i)) :
    Shrinks (HBall m) l u :=
  hu.imp_mul (pow_pos (n := m) zero_lt_two) (hp.mono fun _ hi _ hf => hf.hBall hi)

variable [FiniteDimensional ℝ E]

private theorem emb_c_pos (k : ℕ) : 0 < 3 ^ k * embConst :=
  mul_pos (pow_pos (by norm_num) _) embConst_pos

theorem HBall.cBall (hf : HBall m f r) (hk : k + 2 ≤ m) :
    CBall k univ f (3 ^ k * embConst * r) := by
  refine ⟨mul_nonneg (emb_c_pos k).le hf.nonneg, fun _ _ => (hf.contDiff hk).contDiffAt,
    fun x _ => jnorm_le_iff.mpr fun i hi => ?_⟩
  have him := (Nat.add_le_add_right hi 2).trans hk
  rw [mul_assoc]
  exact (hf.norm_iteratedFDeriv_le him x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg embConst_pos.le hf.nonneg))

theorem OK.h_cBall (hu : OK (HBall m) l u d) (hk : k + 2 ≤ m) :
    OK (CBall k univ) l u d :=
  hu.imp_mul (emb_c_pos k) (Eventually.of_forall fun _ _ hf => hf.cBall hk)

theorem Shrinks.h_cBall (hu : Shrinks (HBall m) l u) (hk : k + 2 ≤ m) :
    Shrinks (CBall k univ) l u :=
  hu.imp_mul (emb_c_pos k) (Eventually.of_forall fun _ _ hf => hf.cBall hk)

end PDE

open PDE

section Smooth
open Extensions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
  {u : ι → E → F} {s : Set E} {x : E}

theorem PDE.Shrinks.cBall_tendsCAt (hu : Shrinks (CBall k s) l u) (hs : s ∈ 𝓝 x) :
    TendsCAt k l u 0 x := by
  refine ⟨contDiffAt_const, ?_, ?_⟩
  · intro _ hk _
    filter_upwards [tendsto_fst.eventually (hu 1 zero_lt_one),
      tendsto_snd.eventually hs] with z hz hx
    exact (hz.contDiffAt _ hx).of_le hk
  · intro j hj
    rw [iteratedFDeriv_zero, Pi.zero_apply]
    apply Metric.nhds_basis_closedBall.tendsto_right_iff.mpr
    intro ε hε
    filter_upwards [tendsto_fst.eventually (hu ε hε),
      tendsto_snd.eventually hs] with z hz hx
    exact mem_closedBall_zero_iff.mpr (hz.norm_iteratedFDeriv_le (Nat.cast_le.mp hj) hx)

theorem PDE.Shrinks.cBall_tendsCOn (hu : Shrinks (CBall k s) l u) (hs : IsOpen s) :
    TendsCOn k l u 0 s :=
  fun _ hx => hu.cBall_tendsCAt (hs.mem_nhds hx)

theorem TendsCOn.sub_limit (hu : TendsCOn n l u f s) :
    TendsCOn n l (fun i => u i - f) 0 s := by
  rw [← sub_self f]
  exact hu.sub (g := fun _ => f) (fun _ hx => (hu _ hx).contDiffAt.tendsCAt)

theorem TendsCOn.of_sub {v : ι → E → F} (h : TendsCOn n l (fun i => u i - v i) 0 s)
    (hv : TendsCOn n l v f s) : TendsCOn n l u f s := by
  have : TendsCOn n l (fun i => (u i - v i) + v i) (0 + f) s := h.add hv
  simpa only [sub_add_cancel, zero_add] using this

theorem TendsCOn.of_sub_limit (h : TendsCOn n l (fun i => u i - f) 0 s)
    (hf : ∀ x ∈ s, ContDiffAt ℝ n f x) : TendsCOn n l u f s :=
  h.of_sub (fun x hx => (hf x hx).tendsCAt)

theorem TendsCOn.shrinks_cBall (hu : TendsCOn n l u 0 s) (hk : k ≤ n) (hs : IsCompact s) :
    Shrinks (CBall k s) l u := by
  intro ε hε
  have h : ∀ᶠ i in l, ∀ j ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (u i) x‖ < ε := by
    apply (eventually_all_finite (finite_Iic k)).mpr
    intro j hj
    have t := hu.tendstoUniformlyOn_jet hs ((Nat.cast_le.mpr (show j ≤ k from hj)).trans hk)
    rw [iteratedFDeriv_zero] at t
    simpa only [Pi.zero_apply, dist_zero_left] using Metric.tendstoUniformlyOn_iff.mp t ε hε
  filter_upwards [(hu.eventually_contDiffAt hs hk (by simp)).all_of_nhdsSet, h] with i hi hi'
  exact ⟨hε.le, hi, fun x hx => jnorm_le_iff.mpr fun j hj => (hi' j hj x hx).le⟩

theorem TendsCOn.shrinks_cBall_sub (hu : TendsCOn n l u f s) (hk : k ≤ n) (hs : IsCompact s) :
    Shrinks (CBall k s) l (fun i => u i - f) :=
  hu.sub_limit.shrinks_cBall hk hs

theorem TendsCOn.good_cBall (hu : TendsCOn n l u f s) (hk : k ≤ n) (hs : IsCompact s) :
    Good (CBall k s) l u :=
  ((hu.shrinks_cBall_sub hk hs).good.add
    (good_cBall_const hs fun x hx => (hu x hx).contDiffAt.of_le hk)).congr
    (Eventually.of_forall fun _ => sub_add_cancel ..)

end Smooth

local notation "X" => Fin 3 → ℝ

variable {f : X → E} {u : ι → X → E}

theorem PDE.Shrinks.hBall_tendsCOn [FiniteDimensional ℝ E]
    (hu : Shrinks (HBall m) l u) (hk : k + 2 ≤ m) :
    TendsCOn k l u 0 univ :=
  (hu.h_cBall hk).cBall_tendsCOn isOpen_univ

theorem TendsCOn.isPeriodic [l.NeBot] (hu : TendsCOn n l u f univ)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : IsPeriodic f := fun x a =>
  tendsto_nhds_unique_of_eventuallyEq
    ((hu _ trivial).tendsto_apply tendsto_const_nhds)
    ((hu _ trivial).tendsto_apply tendsto_const_nhds)
    (hp.mono fun _ hi => hi x a)

theorem TendsCOn.good_cBall_per (hu : TendsCOn n l u f univ) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : Good (CBall m univ) l u :=
  ((hu.mono (subset_univ cube)).good_cBall hm isCompact_cube).imp
    (hp.mono fun _ hi _ hf => hf.of_cube hi)

theorem TendsCOn.shrinks_cBall_per (hu : TendsCOn n l u 0 univ) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : Shrinks (CBall m univ) l u :=
  ((hu.mono (subset_univ cube)).shrinks_cBall hm isCompact_cube).imp
    (hp.mono fun _ hi _ hf => hf.of_cube hi)

theorem TendsCOn.good_hBall (hu : TendsCOn n l u f univ) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : Good (HBall m) l u :=
  (hu.good_cBall_per hm hp).c_hBall hp

theorem TendsCOn.shrinks_hBall (hu : TendsCOn n l u 0 univ) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : Shrinks (HBall m) l u :=
  (hu.shrinks_cBall_per hm hp).c_hBall hp

theorem TendsCOn.eventually_isPeriodic_sub (hu : TendsCOn n l u f univ)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : ∀ᶠ i in l, IsPeriodic (u i - f) := by
  rcases l.eq_or_neBot with rfl | h
  · exact eventually_bot
  · exact hp.mono fun _ hi => hi.sub (hu.isPeriodic hp)

theorem TendsCOn.shrinks_cBall_per_sub (hu : TendsCOn n l u f univ) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : Shrinks (CBall m univ) l (fun i => u i - f) :=
  hu.sub_limit.shrinks_cBall_per hm (hu.eventually_isPeriodic_sub hp)

theorem TendsCOn.shrinks_hBall_sub (hu : TendsCOn n l u f univ) (hm : m ≤ n)
    (hp : ∀ᶠ i in l, IsPeriodic (u i)) : Shrinks (HBall m) l (fun i => u i - f) :=
  hu.sub_limit.shrinks_hBall hm (hu.eventually_isPeriodic_sub hp)

variable [FiniteDimensional ℝ E] {r : ℝ}

theorem PDE.HBall.shrinks_truncate (hf : HBall m f r) :
    Shrinks (HBall m) atTop (fun N => truncate N f - f) :=
  fun _ => hf.eventually_truncate

theorem PDE.HBall.tendsCOn_truncate (hf : HBall m f r) (hk : k + 2 ≤ m) :
    TendsCOn k atTop (fun N => truncate N f) f univ :=
  (hf.shrinks_truncate.hBall_tendsCOn hk).of_sub_limit fun _ _ => (hf.contDiff hk).contDiffAt

theorem PDE.IsPeriodic.tendsCOn_truncate (hp : IsPeriodic f)
    (hf : ContDiff ℝ (↑(k + 2 : ℕ)) f) :
    TendsCOn k atTop (fun N => truncate N f) f univ := by
  obtain ⟨_, h⟩ := hp.exists_hBall hf
  exact h.tendsCOn_truncate le_rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
