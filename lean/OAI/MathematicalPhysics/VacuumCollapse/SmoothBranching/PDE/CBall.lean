module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Shrinks

/-!
# Uniform `C^k` balls

Uniform bounds on classical derivatives, interoperable with big-O and
vanishing estimates (`OK`, `Shrinks`) as well as Sobolev balls and compact
convergence (in the downstream bridge modules).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

@[expose] public section

open Extensions

open Filter Topology Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform `C^k` ball using ordinary (not within-set) derivatives. -/
structure CBall (k : ℕ) (s : Set E) (f : E → F) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  contDiffAt (x : E) (hx : x ∈ s) : ContDiffAt ℝ k f x
  bound (x : E) (hx : x ∈ s) : jnorm k f x ≤ r

variable {k j : ℕ} {f g : E → F} {s t : Set E} {r b : ℝ} {x : E}

namespace CBall

theorem mono (hf : CBall k s f r) (h : r ≤ b) : CBall k s f b :=
  ⟨hf.nonneg.trans h, hf.contDiffAt, fun x hx => (hf.bound x hx).trans h⟩

theorem lower (hf : CBall k s f r) (h : j ≤ k) : CBall j s f r :=
  ⟨hf.nonneg, fun x hx => (hf.contDiffAt x hx).of_le (Nat.cast_le.mpr h),
    fun x hx => (jnorm_mono h).trans (hf.bound x hx)⟩

theorem restrict (hf : CBall k s f r) (h : t ⊆ s) : CBall k t f r :=
  ⟨hf.nonneg, fun x hx => hf.contDiffAt x (h hx), fun x hx => hf.bound x (h hx)⟩

theorem congr_nhds (hf : CBall k s f r) (h : ∀ x ∈ s, g =ᶠ[𝓝 x] f) : CBall k s g r :=
  ⟨hf.nonneg, fun x hx => (hf.contDiffAt x hx).congr_of_eventuallyEq (h x hx),
    fun x hx => (jnorm_congr (h x hx)).le.trans (hf.bound x hx)⟩

theorem congr (hf : CBall k s f r) (hs : IsOpen s) (h : EqOn g f s) : CBall k s g r :=
  hf.congr_nhds fun _ hx => h.eventuallyEq_of_mem (hs.mem_nhds hx)

theorem contDiffOn (hf : CBall k s f r) : ContDiffOn ℝ k f s :=
  fun x hx => (hf.contDiffAt x hx).contDiffWithinAt

theorem contDiff (hf : CBall k univ f r) : ContDiff ℝ k f :=
  contDiffOn_univ.mp hf.contDiffOn

theorem norm_le (hf : CBall k s f r) (hx : x ∈ s) : ‖f x‖ ≤ r :=
  (norm_le_jnorm k f x).trans (hf.bound x hx)

theorem norm_iteratedFDeriv_le (hf : CBall k s f r) (h : j ≤ k) (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ r :=
  jnorm_le_iff.mp (hf.bound x hx) _ h

theorem of_forall_gt (h : ∀ b > r, CBall k s f b) : CBall k s f r := by
  obtain ⟨b, hb⟩ := exists_gt r
  exact ⟨le_of_forall_gt_imp_ge_of_dense fun _ he => (h _ he).nonneg,
    (h b hb).contDiffAt, fun x hx =>
      le_of_forall_gt_imp_ge_of_dense fun _ he => (h _ he).bound x hx⟩

theorem of_contDiffOn (hs : IsOpen s) (hr : 0 ≤ r) (hf : ContDiffOn ℝ k f s)
    (h : ∀ x ∈ s, jnorm k f x ≤ r) : CBall k s f r :=
  ⟨hr, fun _ hx => hf.contDiffAt (hs.mem_nhds hx), h⟩

theorem of_continuousOn (hs : IsOpen s) (hr : 0 ≤ r) (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ‖f x‖ ≤ r) : CBall 0 s f r :=
  of_contDiffOn hs hr (by rwa [Nat.cast_zero, contDiffOn_zero]) fun x hx =>
    jnorm_zero.le.trans (h x hx)

theorem const (k : ℕ) (s : Set E) (a : F) : CBall k s (fun _ => a) ‖a‖ :=
  ⟨norm_nonneg _, fun _ _ => contDiffAt_const, fun _ _ => (jnorm_const ..).le⟩

theorem zero : CBall k s (0 : E → F) 0 :=
  (const k s 0).mono norm_zero.le

theorem add (hf : CBall k s f r) (hg : CBall k s g b) : CBall k s (f + g) (r + b) :=
  ⟨add_nonneg hf.nonneg hg.nonneg, fun x hx => (hf.contDiffAt x hx).add (hg.contDiffAt x hx),
    fun x hx => (jnorm_add (hf.contDiffAt x hx) (hg.contDiffAt x hx)).trans
      (add_le_add (hf.bound x hx) (hg.bound x hx))⟩

theorem neg (hf : CBall k s f r) : CBall k s (-f) r :=
  ⟨hf.nonneg, fun x hx => (hf.contDiffAt x hx).neg,
    fun x hx => jnorm_neg.le.trans (hf.bound x hx)⟩

theorem sub (hf : CBall k s f r) (hg : CBall k s g b) : CBall k s (f - g) (r + b) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem smul (hf : CBall k s f r) (a : ℝ) : CBall k s (a • f) (|a| * r) :=
  ⟨mul_nonneg (abs_nonneg _) hf.nonneg, fun x hx => (hf.contDiffAt x hx).const_smul a,
    fun x hx => (jnorm_const_smul a (hf.contDiffAt x hx)).le.trans
      (mul_le_mul_of_nonneg_left (hf.bound x hx) (abs_nonneg _))⟩

instance : AddBallLike (CBall (F := F) k s) where
  mono := mono
  nonneg := nonneg
  zero := zero
  add := add
  neg := neg

instance : SMulBallLike (CBall (F := F) k s) where
  smul := smul

instance : AttainsZero (CBall (F := F) k s) where
  at_zero := of_forall_gt

theorem comp_add_right (hf : CBall k s f r) (a : E) :
    CBall k ((· + a) ⁻¹' s) (fun z => f (z + a)) r :=
  ⟨hf.nonneg, fun x hx => (hf.contDiffAt (x + a) hx).comp x
    (contDiffAt_id.add contDiffAt_const),
    fun x hx => (jnorm_comp_add_right k f a x).le.trans (hf.bound _ hx)⟩

theorem of_singleton (hr : 0 ≤ r) (h : ∀ x ∈ s, CBall k {x} f r) : CBall k s f r :=
  ⟨hr, fun x hx => (h x hx).contDiffAt x rfl, fun x hx => (h x hx).bound x rfl⟩

theorem singleton (hf : CBall k s f r) (hx : x ∈ s) : CBall k {x} f r :=
  hf.restrict (singleton_subset_iff.mpr hx)

/-- Propagate bounds, patching together translates. -/
theorem of_translates (hf : CBall k s f r)
    (h : ∀ x ∈ t, ∃ a, x + a ∈ s ∧ g =ᶠ[𝓝 x] fun z => f (z + a)) : CBall k t g r := by
  refine of_singleton hf.nonneg fun x hx => ?_
  obtain ⟨a, ha, he⟩ := h x hx
  exact ((hf.comp_add_right a).singleton ha).congr_nhds
    (by simpa only [mem_singleton_iff, forall_eq] using he)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem comp_clm (hf : CBall k s f r) (L : G →L[ℝ] E) :
    CBall k (L ⁻¹' s) (fun z => f (L z)) (max 1 ‖L‖ ^ k * r) := by
  have hb : 0 ≤ max 1 ‖L‖ ^ k := pow_nonneg (zero_le_one.trans (le_max_left ..)) _
  exact ⟨mul_nonneg hb hf.nonneg,
    fun x hx => (hf.contDiffAt (L x) hx).comp x L.contDiff.contDiffAt,
    fun x hx => (jnorm_comp_clm L (hf.contDiffAt (L x) hx)).trans
      (mul_le_mul_of_nonneg_left (hf.bound _ hx) hb)⟩

theorem comp_clm_of_le_one (hf : CBall k s f r) (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1) :
    CBall k (L ⁻¹' s) (fun z => f (L z)) r := by
  simpa only [max_eq_left hL, one_pow, one_mul] using hf.comp_clm L

theorem clm (hf : CBall k s f r) (L : F →L[ℝ] G) :
    CBall k s (fun z => L (f z)) (‖L‖ * r) :=
  ⟨mul_nonneg (norm_nonneg _) hf.nonneg,
    fun x hx => (hf.contDiffAt x hx).continuousLinearMap_comp L,
    fun x hx => (jnorm_clm_comp L (hf.contDiffAt x hx)).trans
      (mul_le_mul_of_nonneg_left (hf.bound x hx) (norm_nonneg _))⟩

theorem clm_of_le (hf : CBall k s f r) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ b) :
    CBall k s (fun z => L (f z)) (b * r) :=
  (hf.clm L).mono (mul_le_mul_of_nonneg_right hL hf.nonneg)

theorem clm_of_le_one (hf : CBall k s f r) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) :
    CBall k s (fun z => L (f z)) r :=
  (hf.clm_of_le L hL).mono (one_mul r).le

theorem fderiv (hf : CBall (k + 1) s f r) : CBall k s (fderiv ℝ f) r :=
  ⟨hf.nonneg, fun x hx => (hf.contDiffAt x hx).fderiv_right (Nat.cast_succ k).ge,
    fun x hx => jnorm_fderiv_le.trans (hf.bound x hx)⟩

theorem of_fderiv (hd : CBall k s (_root_.fderiv ℝ f) r)
    (hs : IsOpen s) (hf : DifferentiableOn ℝ f s) (h : ∀ x ∈ s, ‖f x‖ ≤ r) :
    CBall (k + 1) s f r := by
  refine of_contDiffOn hs hd.nonneg ?_ fun x hx => ?_
  · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨hf, by simp, hd.contDiffOn⟩
  · rw [jnorm_succ']
    exact max_le (h x hx) (hd.bound x hx)

theorem prodMk (hf : CBall k s f r) {g : E → G} (hg : CBall k s g b) :
    CBall k s (fun z => (f z, g z)) (max r b) :=
  ⟨hf.nonneg.trans (le_max_left ..),
    fun x hx => (hf.contDiffAt x hx).prodMk (hg.contDiffAt x hx),
    fun x hx => (jnorm_prodMk (hf.contDiffAt x hx) (hg.contDiffAt x hx)).le.trans
      (max_le_max (hf.bound x hx) (hg.bound x hx))⟩

theorem fst {p : E → F × G} (hf : CBall k s p r) : CBall k s (fun z => (p z).1) r :=
  ⟨hf.nonneg, fun x hx => (hf.contDiffAt x hx).fst,
    fun x hx => (le_max_left ..).trans
      ((jnorm_prod (hf.contDiffAt x hx)).ge.trans (hf.bound x hx))⟩

theorem snd {p : E → F × G} (hf : CBall k s p r) : CBall k s (fun z => (p z).2) r :=
  ⟨hf.nonneg, fun x hx => (hf.contDiffAt x hx).snd,
    fun x hx => (le_max_right ..).trans
      ((jnorm_prod (hf.contDiffAt x hx)).ge.trans (hf.bound x hx))⟩

variable {ι : Type*} [Fintype ι] {W : ι → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  {p : E → ∀ i, W i}

theorem apply (hf : CBall k s p r) (i : ι) : CBall k s (fun z => p z i) r :=
  ⟨hf.nonneg, fun x hx => contDiffAt_pi.mp (hf.contDiffAt x hx) i,
    fun x hx => (jnorm_apply (hf.contDiffAt x hx) i).trans (hf.bound x hx)⟩

theorem pi' (hr : 0 ≤ r) (h : ∀ i, CBall k s (fun z => p z i) r) : CBall k s p r := by
  have hc : ∀ x ∈ s, ContDiffAt ℝ k p x :=
    fun x hx => contDiffAt_pi.mpr fun i => (h i).contDiffAt x hx
  exact ⟨hr, hc, fun x hx => (jnorm_pi_le_iff (hc x hx) hr).mpr fun i => (h i).bound x hx⟩

theorem pi [Nonempty ι] (h : ∀ i, CBall k s (fun z => p z i) r) : CBall k s p r := by
  inhabit ι
  exact pi' (h default).nonneg h

end CBall

theorem exists_cBall (hs : IsCompact s) (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) :
    ∃ r, CBall k s f r := by
  have hc : ContinuousOn (jnorm k f) s :=
    fun x hx => (hf x hx).continuousAt_jnorm.continuousWithinAt
  obtain ⟨r, hr⟩ := hs.bddAbove_image hc
  exact ⟨max 0 r, le_max_left .., hf,
    fun x hx => (hr ⟨x, hx, rfl⟩).trans (le_max_right ..)⟩

variable {ι : Type*} {l : Filter ι} {d : ι → ℝ} {u : ι → E → F}

theorem good_cBall_const (hs : IsCompact s) (hf : ∀ x ∈ s, ContDiffAt ℝ k f x) :
    Good (CBall k s) l (fun _ => f) := by
  obtain ⟨_, hr⟩ := exists_cBall hs hf
  exact OK.of_bound (Eventually.of_forall fun _ => hr)

theorem OK.c_lower (hu : OK (CBall k s) l u d) (h : j ≤ k) : OK (CBall j s) l u d :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.lower h)

theorem Shrinks.c_lower (hu : Shrinks (CBall k s) l u) (h : j ≤ k) :
    Shrinks (CBall j s) l u :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.lower h)

theorem OK.c_restrict (hu : OK (CBall k s) l u d) (h : t ⊆ s) : OK (CBall k t) l u d :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.restrict h)

theorem Shrinks.c_restrict (hu : Shrinks (CBall k s) l u) (h : t ⊆ s) :
    Shrinks (CBall k t) l u :=
  hu.imp (Eventually.of_forall fun _ _ hf => hf.restrict h)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
