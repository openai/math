module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tests
public import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Propagation of finite access

Helper lemmas for composing the finite strips used throughout U.
- Parameter-dependent contraction
- Small/first-derivative estimates
- `Hits.solve` to join a strip with prescribed incoming momentum
- `Hits.step` for taking one more step
- Disk access
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Filter Metric Set
open scoped Topology ContDiff

/-! ## Parameter-dependent contraction -/

namespace U

open Classical in
/-- A fixed point in a specified set if one exists. -/
def fixedIn {F : Type*} [Zero F] (K : Set F) (f : F → F) : F :=
  if h : ∃ y ∈ K, f y = y then h.choose else 0

/-- Choose a fixed point for each parameter, if possible. -/
def fixed {E F : Type*} [Zero F] (K : Set F) (f : E × F → F) (x : E) : F :=
  fixedIn K fun y => f (x, y)

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {K : Set F} {f : E × F → F} {x : E} {c : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem fixed_eq_of_unique {y : F} (hy : y ∈ K) (he : f (x, y) = y)
    (hu : ∀ z ∈ K, f (x, z) = z → z = y) :
    fixed K f x = y := by
  have h : ∃ y ∈ K, f (x, y) = y := ⟨y, hy, he⟩
  rw [fixed, fixedIn, dite_eq_left h]
  exact hu _ h.choose_spec.1 h.choose_spec.2

private theorem norm_comp_inr_le (A : E × F →L[ℝ] F) :
    ‖A ∘L .inr ℝ E F‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    change ‖A (0, v)‖ ≤ _
    simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using A.le_opNorm (0, v)

private theorem has_fixed (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hc : c < 1)
    (hf : ∀ y ∈ K, f (x, y) ∈ K ∧ DifferentiableAt ℝ f (x, y) ∧ ‖fderiv ℝ f (x, y)‖ ≤ c) :
    ∃! y : F, y ∈ K ∧ f (x, y) = y := by
  have hc' : 0 ≤ c := (norm_nonneg _).trans (hf _ hne.choose_spec).2.2
  have hl : LipschitzOnWith ⟨c, hc'⟩ (fun y => f (x, y)) K :=
    hcv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun y => fderiv ℝ f (x, y) ∘L .inr ℝ E F)
      (fun y hy => ((hf y hy).2.1.hasFDerivAt.comp y
        (hasFDerivAt_prodMk_right x y)).hasFDerivWithinAt)
      (fun y hy => NNReal.coe_le_coe.mp ((norm_comp_inr_le _).trans (hf y hy).2.2))
  let g : K → K := fun y => ⟨f (x, y), (hf y y.2).1⟩
  have hg : ContractingWith ⟨c, hc'⟩ g :=
    ⟨hc, fun y z => hl y.2 z.2⟩
  have := hne.to_subtype
  have := hK.isComplete.completeSpace_coe
  exact ⟨(hg.fixedPoint g).1, ⟨(hg.fixedPoint g).2, congrArg Subtype.val hg.fixedPoint_isFixedPt⟩,
    fun y hy => congrArg Subtype.val (hg.fixedPoint_unique (x := ⟨y, hy.1⟩) (Subtype.ext hy.2))⟩

/-- Joint contraction bound gives the *same* bound on the implicit derivative,
by max norm. -/
theorem norm_fderiv_le_of_fixed {p : E → F}
    (he : (fun z => f (z, p z)) =ᶠ[𝓝 x] p)
    (hf : DifferentiableAt ℝ f (x, p x)) (hp : DifferentiableAt ℝ p x)
    (hc : ‖fderiv ℝ f (x, p x)‖ < 1) :
    ‖fderiv ℝ p x‖ ≤ ‖fderiv ℝ f (x, p x)‖ := by
  have he' := hf.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hp.hasFDerivAt)
  have he'' := (he'.congr_of_eventuallyEq he.symm).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  let w := fderiv ℝ p x v
  have hw : w = fderiv ℝ f (x, p x) (v, w) :=
    congrArg (fun A : E →L[ℝ] F => A v) he''
  have h : ‖w‖ ≤ ‖fderiv ℝ f (x, p x)‖ * max ‖v‖ ‖w‖ :=
    (congrArg norm hw).le.trans (ContinuousLinearMap.le_opNorm _ _)
  rcases le_or_gt ‖w‖ ‖v‖ with hl | hl
  · rw [max_eq_left hl] at h; exact h
  · rw [max_eq_right hl.le] at h
    exact (h.not_gt (mul_lt_of_lt_one_left ((norm_nonneg _).trans_lt hl) hc)).elim

variable [CompleteSpace E] [CompleteSpace F] {k : ℕ∞ω}

/-- A contraction in the joint variables (derivative norm at most `c < 1`),
sending a compact convex window to the interior. All checks only at the
specified parameter; we get the fixed-point identity on a neighborhood.
-/
theorem fixed_contraction (hk : k ≠ 0)
    (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hc : c < 1)
    (hf : ∀ y ∈ K, f (x, y) ∈ interior K ∧
      ContDiffAt ℝ k f (x, y) ∧ ‖fderiv ℝ f (x, y)‖ ≤ c) :
    fixed K f x ∈ K ∧
    ContDiffAt ℝ k (fixed K f) x ∧
    ‖fderiv ℝ (fixed K f) x‖ ≤ c ∧
    ∀ᶠ z in 𝓝 x, f (z, fixed K f z) = fixed K f z := by
  obtain ⟨y, ⟨hy, he⟩, hu⟩ := has_fixed hK hne hcv hc (f := f) (x := x) fun z hz =>
    ⟨interior_subset (hf z hz).1, (hf z hz).2.1.differentiableAt hk, (hf z hz).2.2⟩
  have hy' : y ∈ interior K := he ▸ (hf y hy).1
  obtain ⟨_, hd, hb⟩ := hf y hy
  have hdf := hd.differentiableAt hk
  have hc' := hb.trans_lt hc
  let g : E × F → F := fun z => z.2 - f z
  have hg : ContDiffAt ℝ k g (x, y) := contDiffAt_snd.sub hd
  have hg0 : g (x, y) = 0 := sub_eq_zero.mpr he.symm
  have hi : (fderiv ℝ g (x, y) ∘L .inr ℝ E F).IsInvertible := by
    have hdg : fderiv ℝ g (x, y) = ContinuousLinearMap.snd ℝ E F - fderiv ℝ f (x, y) :=
      (hasFDerivAt_snd.sub hdf.hasFDerivAt).fderiv
    rw [hdg]
    exact ⟨.ofUnit (Units.oneSub _ ((norm_comp_inr_le _).trans_lt hc')), rfl⟩
  let p := hg.implicitFunction hk hi
  have hp : ContDiffAt ℝ k p x := hg.contDiffAt_implicitFunction hk hi
  have hpx : p x = y := hg.implicitFunction_apply_self hk hi
  have hpe : ∀ᶠ z in 𝓝 x, f (z, p z) = p z :=
    (hg.eventually_apply_implicitFunction hk hi).mono fun _ hz =>
      (sub_eq_zero.mp (hz.trans hg0)).symm
  have hpu : ∀ᶠ z in 𝓝 x, ∀ w ∈ K, f (z, w) = w → w = p z := by
    apply hK.eventually_forall_of_forall_eventually
    intro w hw
    by_cases hw' : w = y
    · subst w
      exact (hg.eventually_apply_eq_iff_implicitFunction hk hi).mono fun _ he' hf' =>
        (he'.mp ((sub_eq_zero.mpr hf'.symm).trans hg0.symm)).symm
    have hg' : ContinuousAt g (x, w) := continuousAt_snd.sub (hf w hw).2.1.continuousAt
    have hw0 : g (x, w) ≠ 0 := fun h => hw' (hu w ⟨hw, (sub_eq_zero.mp h).symm⟩)
    exact (hg'.eventually_ne hw0).mono fun _ h he' => (h (sub_eq_zero.mpr he'.symm)).elim
  have hpm : ∀ᶠ z in 𝓝 x, p z ∈ K :=
    hp.continuousAt (mem_interior_iff_mem_nhds.mp (hpx.symm ▸ hy'))
  have hp' : fixed K f =ᶠ[𝓝 x] p :=
    (hpm.and (hpe.and hpu)).mono fun _ h => fixed_eq_of_unique h.1 h.2.1 h.2.2
  have hfp := hp.congr_of_eventuallyEq hp'
  have e : (fun z => f (z, fixed K f z)) =ᶠ[𝓝 x] fixed K f :=
    (hp'.and hpe).mono fun z h => by dsimp only; rw [h.1]; exact h.2
  rw [← hp'.self_of_nhds.trans hpx] at hy hdf hc' hb
  exact ⟨hy, hfp, (norm_fderiv_le_of_fixed e hdf (hfp.differentiableAt hk) hc').trans hb, e⟩

end U

/-! ## Small and first-derivative estimates -/

section bounds
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k k' : ℕ} {K K' : Set E} {f g : E → F} {x : E} {ε δ : ℝ}

theorem small_of_bound (hlt : δ < ε) (h : ∀ x ∈ K, CBound k f x δ) : Small k K ε f := by
  obtain ⟨c, h₁, h₂⟩ := exists_between hlt
  exact ⟨c, h₂, mem_nhdsSet_iff_forall.mpr fun x hx => (h x hx).eventually h₁⟩

namespace Small

theorem exists_bound (h : Small k K ε f) : ∃ δ < ε, ∀ x ∈ K, CBound k f x δ := by
  obtain ⟨δ, hlt, h⟩ := h
  exact ⟨δ, hlt, fun x hx => (h.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds⟩

theorem bound (h : Small k K ε f) (hx : x ∈ K) : CBound k f x ε :=
  let ⟨_, hlt, hb⟩ := h.exists_bound
  (hb _ hx).mono hlt.le

theorem norm_lt (h : Small k K ε f) (hx : x ∈ K) : ‖f x‖ < ε :=
  let ⟨_, hlt, hb⟩ := h.exists_bound
  (hb _ hx).norm_le.trans_lt hlt

theorem mono (h : Small k K ε f) (hle : ε ≤ δ) : Small k K δ f :=
  let ⟨_, hlt, hb⟩ := h
  ⟨_, hlt.trans_le hle, hb⟩

theorem of_le (h : Small k K ε f) (hle : k' ≤ k) : Small k' K ε f :=
  let ⟨_, hlt, hb⟩ := h
  ⟨_, hlt, hb.mono fun _ hx => hx.of_le hle⟩

theorem subset (h : Small k K ε f) (hs : K' ⊆ K) : Small k K' ε f :=
  let ⟨_, hlt, hb⟩ := h
  ⟨_, hlt, hb.filter_mono (nhdsSet_mono hs)⟩

theorem congr (h : Small k K ε f) (he : g =ᶠ[𝓝ˢ K] f) : Small k K ε g :=
  let ⟨_, hlt, hb⟩ := h.exists_bound
  small_of_bound hlt fun _ hx => (hb _ hx).congr (he.filter_mono (nhds_le_nhdsSet hx))

theorem zero (h : 0 < ε) : Small k K ε (fun _ => (0 : F)) :=
  small_of_bound h fun _ _ => CBound.zero

end Small

theorem cBound_one (hd : ContDiffAt ℝ 1 f x) (hv : ‖f x‖ ≤ ε) (hb : ‖fderiv ℝ f x‖ ≤ ε) :
    CBound 1 f x ε := by
  refine ⟨hd, ?_⟩
  rintro (_ | j) hj
  · rw [norm_iteratedFDeriv_zero]; exact hv
  · have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hj)
    subst j
    rw [norm_iteratedFDeriv_one]; exact hb

namespace U

/-- Derivative bound (without the value bound of `CBound`). -/
structure DOne (f : E → F) (x : E) (c : ℝ) : Prop where
  cd : ContDiffAt ℝ 1 f x
  bound : ‖fderiv ℝ f x‖ ≤ c

namespace DOne

theorem diff (h : DOne f x ε) : DifferentiableAt ℝ f x :=
  h.cd.differentiableAt one_ne_zero

theorem nonneg (h : DOne f x ε) : 0 ≤ ε := (norm_nonneg _).trans h.bound

theorem mono (h : DOne f x ε) (hle : ε ≤ δ) : DOne f x δ := ⟨h.cd, h.bound.trans hle⟩

theorem cb (h : DOne f x ε) (hv : ‖f x‖ ≤ ε) : CBound 1 f x ε :=
  cBound_one h.cd hv h.bound

theorem of (h : CBound 1 f x ε) : DOne f x ε :=
  ⟨h.contDiffAt, h.norm_fderiv_le le_rfl⟩

protected theorem id (x : E) : DOne id x 1 :=
  ⟨contDiffAt_id, by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le⟩

theorem add (hf : DOne f x ε) (hg : DOne g x δ) :
    DOne (fun y => f y + g y) x (ε + δ) := by
  refine ⟨hf.cd.add hg.cd, ?_⟩
  rw [fderiv_fun_add hf.diff hg.diff]
  exact (norm_add_le _ _).trans (add_le_add hf.bound hg.bound)

theorem sub (hf : DOne f x ε) (hg : DOne g x δ) :
    DOne (fun y => f y - g y) x (ε + δ) := by
  refine ⟨hf.cd.sub hg.cd, ?_⟩
  rw [fderiv_fun_sub hf.diff hg.diff]
  exact (norm_sub_le _ _).trans (add_le_add hf.bound hg.bound)

theorem comp {g : F → G} (hg : DOne g (f x) δ) (hf : DOne f x ε) :
    DOne (fun y => g (f y)) x (δ * ε) := by
  refine ⟨hg.cd.comp x hf.cd, ?_⟩
  rw [fderiv_fun_comp x hg.diff hf.diff]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hg.bound hf.bound (norm_nonneg _) hg.nonneg)

theorem prod {g : E → G} (hf : DOne f x ε) (hg : DOne g x ε) :
    DOne (fun y => (f y, g y)) x ε := by
  refine ⟨hf.cd.prodMk hg.cd, ?_⟩
  rw [(hf.diff.hasFDerivAt.prodMk hg.diff.hasFDerivAt).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ hf.nonneg fun v =>
    max_le ((fderiv ℝ f x).le_of_opNorm_le hf.bound v)
      ((fderiv ℝ g x).le_of_opNorm_le hg.bound v)

theorem fst {f : E → F × G} (hf : DOne f x ε) : DOne (fun y => (f y).1) x ε := by
  refine ⟨hf.cd.fst, ?_⟩
  rw [hf.diff.hasFDerivAt.fst.fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ hf.nonneg fun v =>
    (le_max_left _ _).trans ((fderiv ℝ f x).le_of_opNorm_le hf.bound v)

theorem snd {f : E → F × G} (hf : DOne f x ε) : DOne (fun y => (f y).2) x ε := by
  refine ⟨hf.cd.snd, ?_⟩
  rw [hf.diff.hasFDerivAt.snd.fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ hf.nonneg fun v =>
    (le_max_right _ _).trans ((fderiv ℝ f x).le_of_opNorm_le hf.bound v)

theorem pullCB {g : F → G} (hf : DOne f x ε) (hg : CBound 1 g (f x) δ) (he : 1 ≤ ε) :
    CBound 1 (fun y => g (f y)) x (δ * ε) :=
  ((of hg).comp hf).cb (hg.norm_le.trans (le_mul_of_one_le_right hg.nonneg he))

theorem pull {g : F → G} (hf : DOne f x 1) (hg : CBound 1 g (f x) δ) :
    CBound 1 (fun y => g (f y)) x δ := by
  simpa only [mul_one] using hf.pullCB hg le_rfl

end DOne
end U
end bounds

namespace U

/-! ## The one-step lemma -/

theorem compact_target : IsCompact target := isCompact_closedBall _ _
theorem convex_target : Convex ℝ target := convex_closedBall _ _
theorem zero_mem_target : 0 ∈ target := mem_closedBall_self (by positivity)
theorem mem_target {z : Q} : z ∈ target ↔ ‖z‖ ≤ 1 / 100 := mem_closedBall_zero_iff

theorem compact_window : IsCompact window := (isCompact_closedBall _ _).prod compact_target
theorem convex_window : Convex ℝ window := (convex_closedBall _ _).prod convex_target
theorem zero_mem_window : 0 ∈ window := ⟨mem_closedBall_self (by positivity), zero_mem_target⟩

theorem norm_le_window {z : P4} (hz : z ∈ window) : ‖z‖ ≤ 11 / 1000 :=
  max_le (mem_closedBall_zero_iff.mp hz.1) ((mem_target.mp hz.2).trans (by norm_num))

theorem hitTol_pos : 0 < hitTol := by unfold hitTol; positivity

private theorem aim_mem {z w h : Q} (hz : z ∈ target) (hw : w ∈ target) (hh : ‖h‖ ≤ hitTol) :
    (w + h, z) ∈ window :=
  ⟨mem_closedBall_zero_iff.mpr (((norm_add_le w h).trans
    (add_le_add (mem_target.mp hw) hh)).trans (by norm_num [hitTol])), hz⟩

/-- Verify the contraction at one point, writing the right side as
`A e₂ - e₁ - R(w+e₁,z)`. -/
private theorem rhs_contracts
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {A : Q →L[ℝ] Q} (hA : ‖A‖ ≤ 4)
    {R : P4 → Q} (hR0 : ‖R 0‖ ≤ 1 / 10000)
    (hR : ∀ x ∈ window, DOne R x (86 / 100))
    {z w : B → Q} {e : B → P4} {b : B}
    (hz : DOne z b 1) (hw : DOne w b 1)
    (hez : z b ∈ target) (hew : w b ∈ target)
    (he : CBound 1 e b hitTol) :
    let f y := A (e y).2 - (e y).1 - R (w y + (e y).1, z y)
    f b ∈ interior target ∧ ContDiffAt ℝ 1 f b ∧ ‖fderiv ℝ f b‖ ≤ 87 / 100 := by
  intro f
  let g y := (w y + (e y).1, z y)
  have hP := ((he.snd.clm A).mono (mul_le_mul_of_nonneg_right hA hitTol_pos.le)).sub he.fst
  have hm : g b ∈ window := aim_mem hez hew he.fst.norm_le
  have hg : DOne g b (1 + hitTol) :=
    (hw.add (DOne.of he.fst)).prod (hz.mono (le_add_of_nonneg_right hitTol_pos.le))
  have hd : DOne f b (87 / 100) :=
    ((DOne.of hP).sub ((hR _ hm).comp hg)).mono (by norm_num [hitTol])
  refine ⟨?_, hd.cd, hd.bound⟩
  have h := convex_window.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hR x hx).diff) (fun x hx => (hR x hx).bound) zero_mem_window hm
  rw [sub_zero] at h
  have hv := h.trans (mul_le_mul_of_nonneg_left (norm_le_window hm) (by positivity))
  have hv' := (norm_add_le _ _).trans (add_le_add hv hR0)
  rw [sub_add_cancel] at hv'
  exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr
    (((norm_sub_le _ _).trans (add_le_add hP.norm_le hv')).trans_lt (by norm_num [hitTol]))))

private theorem fixed_eqn {A : Q →L[ℝ] Q} (hi : Function.Injective A) {p : P4 → Q}
    {w z : Q} {e y : P4} (he : e = y - (w, 0))
    (hf : A e.2 - e.1 - (A (p (w + e.1, z)) - (w + e.1)) = w) :
    y = (w + e.1, p (w + e.1, z)) := by
  have h : A e.2 = A (p (w + e.1, z)) := by
    rw [sub_sub, sub_eq_iff_eq_add, ← add_assoc, add_sub_cancel] at hf
    exact hf
  have he' := congrArg Prod.snd he
  rw [Prod.snd_sub, sub_zero] at he'
  exact Prod.ext (by rw [he]; exact (add_sub_cancel _ _).symm) (he'.symm.trans (hi h))

variable {D : Set (Rn 2)} {ε ε' δ δ' : ℝ} {F : PC 2 → P4}

/-- Compose the strip of `Hits` with one incoming momentum prescription,
keeping the actual solution position as a function of free and target
coordinates. Its derivative norm is at most one. -/
theorem Hits.solve {p : P4 → Q} (h : Hits D ε hitTol F) (hp : Incoming p) :
    ∃ (b : Rn 2 × Q → Rn 2) (x : Rn 2 × Q → Q),
      Small 1 (D ×ˢ target) ε b ∧
      ∀ y ∈ D ×ˢ target, (x y, y.2) ∈ window ∧ DOne x y 1 ∧
        ∀ᶠ z in 𝓝 y, F (z.1, b z) = (x z, p (x z, z.2)) := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨A, hi, hA, hA0, hp⟩ := hp
  let R z := A (p z) - z.1
  have hR0 : ‖R 0‖ ≤ 1 / 10000 := by simpa only [R, Prod.fst_zero, sub_zero] using hA0
  have hR (z : P4) (hz : z ∈ window) : DOne R z (86 / 100) :=
    let h := (hp.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
    ⟨h.1, h.2⟩
  let e z := F (z.1, a z) - (z.2, 0)
  let f (u : (Rn 2 × Q) × Q) :=
    let v := e (u.1.1, u.2)
    A v.2 - v.1 - R (u.2 + v.1, u.1.2)
  let w := fixed target f
  have hc : (87 : ℝ) / 100 < 1 := by norm_num
  have hw (y) (hy : y ∈ D ×ˢ target) :
      w y ∈ target ∧ DOne w y (87 / 100) ∧ ∀ᶠ z in 𝓝 y, f (z, w z) = w z := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := fixed_contraction one_ne_zero compact_target
      ⟨0, zero_mem_target⟩ convex_target hc (f := f) (x := y) (fun v hv =>
        let d := DOne.id (y, v)
        (rhs_contracts hA hR0 hR d.fst.snd d.snd hy.2 hv
          ((d.fst.fst.prod d.snd).pull (g := e) (he.bound ⟨hy.1, hv⟩)) : _))
    exact ⟨h₁, ⟨h₂, h₃⟩, h₄⟩
  let j y := (y.1, w y)
  have dj (y) (hy : y ∈ D ×ˢ target) : DOne j y 1 :=
    (DOne.id y).fst.prod ((hw y hy).2.1.mono hc.le)
  have hj (y) (hy : y ∈ D ×ˢ target) : j y ∈ D ×ˢ target := ⟨hy.1, (hw y hy).1⟩
  refine ⟨fun y => a (j y), fun y => w y + (e (j y)).1, ?_, ?_⟩
  · obtain ⟨_, hlt, hb⟩ := ha.exists_bound
    exact small_of_bound hlt fun y hy => (dj y hy).pull (hb _ (hj y hy))
  intro y hy
  obtain ⟨hwy, hd, hf⟩ := hw y hy
  have hv := ((dj y hy).pull (g := e) (he.bound (hj y hy))).fst
  refine ⟨aim_mem hy.2 hwy hv.norm_le, (hd.add (DOne.of hv)).mono (by norm_num [hitTol]), ?_⟩
  exact hf.mono fun z hz => fixed_eqn hi rfl hz

theorem Hits.step {L : P4 → P4} (h : Hits D ε hitTol F) (hl : Step δ L) :
    Hits D ε δ (L ∘ F) := by
  obtain ⟨p, P, hp, hP, hl⟩ := hl
  obtain ⟨b, x, hb, hx⟩ := h.solve hp
  refine ⟨b, hb, ?_⟩
  obtain ⟨s, hlt, hs⟩ := hP.exists_bound
  have hs0 := (hs 0 zero_mem_window).nonneg
  have hlt' : s < δ := by linarith only [hs0, hlt]
  apply small_of_bound hlt'
  intro y hy
  obtain ⟨hm, hd, he⟩ := hx y hy
  have hd' := hd.prod (DOne.id y).snd
  have hcb := ((CBound.zero (F := Q)).prodMk (hd'.pull (hs _ hm))).mono
    (max_le hs0 le_rfl)
  apply hcb.congr
  have hp' := hd'.cd.continuousAt.eventually (hl.filter_mono (nhds_le_nhdsSet hm))
  refine (he.and hp').mono fun z h => ?_
  change L (F (z.1, b z)) - (z.2, 0) = (0, P (x z, z.2))
  have h' : L (x z, p (x z, z.2)) = (z.2, P (x z, z.2)) := h.2
  rw [h.1, h', Prod.mk_sub_mk, sub_self, sub_zero]

theorem Hits.mono (h : Hits D ε δ F) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    Hits D ε' δ' F :=
  let ⟨a, ha, he⟩ := h
  ⟨a, ha.mono hε, he.mono hδ⟩

/-! ## Disk access -/

/-- If we can hit the arc with small aiming data (and $C^1$ accuracy),
we can hit it from disks. -/
theorem diskAccess_of_aim {T box : PC 2 → PC 2} {γ : ℝ → PC 2} {r : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hr : 0 < r)
    (h : ∀ η > 0, ∃ n : ℕ, 0 < n ∧ ∃ a : Rn 2 × ℝ → Rn 2,
      ∀ y ∈ closedBall 0 δ ×ˢ closedBall 0 r,
        CBound 1 a y (δ / 3) ∧
        CBound 1 (fun z => T^[n] (box (z.1, a z)) - γ z.2) y η) :
    DiskAccess T box δ γ := by
  refine ⟨r, hr, fun η hη => ?_⟩
  obtain ⟨n, hn, a, ha⟩ := h η hη
  refine ⟨n, hn, fun e he => ?_⟩
  -- Solve e(k(t)) = (d(t), a(d(t),t)).
  let K := closedBall (0 : Rn 2) δ
  let p w := e w - (0, w)
  let f (z : ℝ × Rn 2) := a ((p z.2).1, z.1) - (p z.2).2
  let k := fixed K f
  refine ⟨k, fun t ht => ?_⟩
  have hs : δ / 3 < δ := by linarith only [hδ]
  have hs' : δ / 3 + δ / 3 < δ := by linarith only [hδ]
  have hm (w) (hw : w ∈ K) : (p w).1 ∈ K :=
    mem_closedBall_zero_iff.mpr ((he w hw).fst.norm_le.trans hs.le)
  have hs1 := hs.le.trans hδ'
  have hf (w) (hw : w ∈ K) : CBound 1 f (t, w) (δ / 3 + δ / 3) := by
    have d := DOne.id (t, w)
    have dp := d.snd.pull (g := p) (he w hw)
    have dj := ((DOne.of dp.fst).mono hs1).prod d.fst
    exact (dj.pull (ha ((p w).1, t) ⟨hm w hw, ht⟩).1).sub dp.snd
  obtain ⟨hk, hkd, hkb, hfix⟩ := fixed_contraction one_ne_zero (isCompact_closedBall _ _)
    (nonempty_closedBall.mpr hδ.le) (convex_closedBall _ _) (hs'.trans_le hδ') (f := f)
    (x := t) fun w hw =>
    let hb := hf w hw
    ⟨mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.mpr (hb.norm_le.trans_lt hs'))),
      hb.contDiffAt, hb.norm_fderiv_le le_rfl⟩
  change ∀ᶠ s in 𝓝 t, f (s, k s) = k s at hfix
  have hdk : DOne k t δ := ⟨hkd, hkb.trans hs'.le⟩
  have hkv : ‖k t‖ < δ := hfix.self_of_nhds ▸ (hf _ hk).norm_le.trans_lt hs'
  refine ⟨hkv, hdk.cb hkv.le, ?_⟩
  have hid : ∀ᶠ s in 𝓝 t, e (k s) = ((p (k s)).1, a ((p (k s)).1, s)) := by
    refine hfix.mono fun s he' => Prod.ext (sub_zero _).symm ?_
    exact ((sub_eq_iff_eq_add.mp he').trans (add_sub_cancel (k s) (e (k s)).2)).symm
  have dp := (hdk.mono hδ').pull (g := p) (he _ hk)
  have dj := ((DOne.of dp.fst).mono hs1).prod (DOne.id t)
  obtain ⟨hav, hao⟩ := ha ((p (k t)).1, t) ⟨hm _ hk, ht⟩
  constructor
  · rw [hid.self_of_nhds]
    exact (max_le dp.fst.norm_le hav.norm_le).trans_lt hs
  · exact (dj.pull hao).congr (hid.mono fun s hs =>
      congrArg (fun z => T^[n] (box z) - γ s) hs)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U
