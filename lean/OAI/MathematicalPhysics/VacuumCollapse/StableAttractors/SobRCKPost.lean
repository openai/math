module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Smooth Nemytskii maps on CKSpace

Postcomposition on the space of bounded Cᵏ jets (functions and their axis derivatives
on the interior of a set, extended continuously to the closure of the interior).
See also `Sob.R.CKEval` for an application to currying.

* `CKBd.succ`: recursive constructor of such jets from first derivatives.
  With the product and chain rules, this quickly gives boundedness results
  `CKBd.clm_apply`, `CKBd.post` (arbitrary domain).
* `CKSpace.post_cont`, `CKSpace.hasFDerivAt_post`, `CKSpace.cAt_post`:
  over relatively compact domains (finitely many axes; Banach target),
  local `C^{k+m}` regularity of the outer function gives local `C^m` regularity
  of postcomposition (in the `CAt` sense). Key trick: to verify the formula for
  the derivative (in the function space), test against mere *value* evaluations.
  These separate points by jet uniqueness, so identities e.g. from FTC lift off
  these probes (`hasFDerivAt_of_probes`; needs continuity of the candidate derivative,
  hence the separate continuity stage). Then bootstrap in m.
* `CKSpace.iterated_post_bound` quantifies this.

Other tools: differentiation/restriction operator `CKSpace.crop` and convergence
criteria `CKSpace.tendsto_jet_zero`, `CKSpace.tendsto_jet_succ`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive
open Filter Set Topology

variable {E ι F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {s : Set E} {k : ℕ} {u : E → F} {r : ℝ}

namespace CKSpace

variable {j : ℕ} {t : Set E}

private theorem crop_bd (u : CKSpace k s F) (w : List ι)
    (hj : j + w.length ≤ k) (ht : interior t ⊆ interior s) :
    CKBd j (u.jet w) t ‖u‖ :=
  CKBd.of_jet (norm_nonneg _) (fun v => u.jet (v ++ w))
    (fun _ _ => rfl)
    (fun _ _ => (u.good.continuousOn _).mono (closure_mono ht))
    (fun i v hv x hx => u.good.deriv i (v ++ w) (by rw [List.length_append]; omega) x (ht hx))
    (fun _ _ _ _ => u.bound _ _)

/-- Differentiate and/or restrict CK jets. Use empty word for restriction/lowering only. -/
public def crop (w : List ι) (hj : j + w.length ≤ k) (ht : interior t ⊆ interior s) :
    CKSpace k s F →L[ℝ] CKSpace j t F :=
  have h (u : CKSpace k s F) {x} (hx : x ∈ interior t) :=
    (u.crop_bd w hj ht).rep (subset_closure hx)
  LinearMap.mkContinuous
    { toFun := fun u => ckRep j (u.jet w) t
      map_add' := fun _ _ => ext fun _ hx => by simp [↓h _ hx]
      map_smul' := fun _ _ => ext fun _ hx => by simp [↓h _ hx] }
    1 fun u => (u.crop_bd w hj ht).norm_le.trans (one_mul _).symm.le

public theorem norm_crop (w : List ι) (hj : j + w.length ≤ k) (ht : interior t ⊆ interior s) :
    ‖crop (F := F) w hj ht‖ ≤ 1 := by
  simp only [crop]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

public theorem crop_val (u : CKSpace k s F) (w : List ι)
    (hj : j + w.length ≤ k) (ht : interior t ⊆ interior s)
    {x} (hx : x ∈ closure (interior t)) :
    (crop w hj ht u).val x = u.jet w x :=
  (u.crop_bd w hj ht).rep hx

/-- First partial (loses one level). -/
public abbrev firstCrop (i : ι) : CKSpace (k+1) s F →L[ℝ] CKSpace k s F :=
  crop [i] le_rfl .rfl

public theorem firstCrop_line (u : CKSpace (k+1) s F) (i : ι)
    (x) (hx : x ∈ interior s) :
    HasLineDerivAt ℝ u.val ((firstCrop i u).val x) x (axis E i) := by
  rw [firstCrop, crop_val _ _ _ _ (subset_closure hx)]
  exact u.good.deriv i [] (Nat.zero_lt_succ _) x hx

end CKSpace

omit [Axes E ι] in
private theorem post_line {f : F → G} {x v : E} {y : F}
    (hf : CAt (k+1 : ℕ) f (u x)) (hu : HasLineDerivAt ℝ u y x v) :
    HasLineDerivAt ℝ (fun x => f (u x)) (fderiv ℝ f (u x) y) x v :=
  (hf.diff (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ hu (by simp)

namespace CKBd

public theorem base (hr : 0 ≤ r)
    (hu : ContinuousOn u (closure (interior s)))
    (hw : ∀ x ∈ interior s, ‖u x‖ ≤ r) : CKBd 0 u s r :=
  of_jet hr (fun _ => u) (fun _ _ => rfl) (fun _ _ => hu)
    (fun _ _ h => (Nat.not_lt_zero _ h).elim) (fun _ _ => hw)

/-- Build a bounded jet given one-less-differentiable first partials. -/
public theorem succ (hr : 0 ≤ r)
    (hu : ContinuousOn u (closure (interior s)))
    (hw : ∀ x ∈ interior s, ‖u x‖ ≤ r)
    (v : ι → E → F) (hv : ∀ i, CKBd k (v i) s r)
    (hd : ∀ i x, x ∈ interior s → HasLineDerivAt ℝ u (v i x) x (axis E i)) :
    CKBd (k+1) u s r := by
  choose V hV he using hv
  let J (w : List ι) := match w.reverse with
    | [] => u
    | i :: b => (V i).jet b.reverse
  have hj (w i) : J (w ++ [i]) = (V i).jet w := by simp [J]
  refine of_jet hr J (fun _ _ => rfl) ?_ ?_ ?_
  · intro w _
    cases w using List.reverseRecOn
    · exact hu
    · rw [hj]; exact (V _).good.continuousOn _
  · intro i w h x hx
    cases w using List.reverseRecOn with
    | nil =>
      change HasLineDerivAt ℝ u ((V i).val x) _ _
      rw [← he i (subset_closure hx)]
      exact hd i _ hx
    | append_singleton w j =>
      rw [hj, ← List.cons_append, hj]
      exact (V j).good.deriv _ _ (by simpa using h) x hx
  · intro w _ x hx
    cases w using List.reverseRecOn
    · exact hw x hx
    · rw [hj]; exact ((V _).bound _ _).trans (hV _)

private theorem directions (h : CKBd (k+1) u s r) :
    ∃ v : ι → E → F, (∀ i, CKBd k (v i) s r) ∧
      ∀ i x, x ∈ interior s → HasLineDerivAt ℝ u (v i x) x (axis E i) := by
  obtain ⟨U, hU, he⟩ := h
  refine ⟨fun i => U.jet [i], fun i => (U.crop_bd [i] le_rfl .rfl).mono hU, fun i x hx => ?_⟩
  exact (U.good.deriv i [] (Nat.zero_lt_succ _) x hx).congr_of_eventuallyEq
    ((isOpen_interior.eventually_mem hx).mono fun _ hy => he (subset_closure hy))

public theorem clm_apply {f : E → F →L[ℝ] G} {b : ℝ}
    (hf : CKBd k f s b) (hu : CKBd k u s r) :
    CKBd k (fun x => f x (u x)) s (2^k * b * r) := by
  have hb := hf.nonneg
  have hr := hu.nonneg
  have hw {n : ℕ} {f : E → F →L[ℝ] G} {u} (hf : CKBd n f s b) (hu : CKBd n u s r)
      (x) (hx : x ∈ interior s) : ‖f x (u x)‖ ≤ 2^n * b * r := by
    calc
      _ ≤ b * r := (f x).le_of_opNorm_le_of_le (hf.norm_apply_le (subset_closure hx))
        (hu.norm_apply_le (subset_closure hx))
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  induction k generalizing f u with
  | zero =>
    exact base (by positivity)
      (hf.continuousOn.clm_apply hu.continuousOn) (hw hf hu)
  | succ k ih =>
    obtain ⟨df, hdf, df_line⟩ := hf.directions
    obtain ⟨du, hdu, du_line⟩ := hu.directions
    refine succ (by positivity)
      (hf.continuousOn.clm_apply hu.continuousOn) (hw hf hu)
      (fun i x => df i x (u x) + f x (du i x)) ?_ ?_
    · intro i
      exact ((ih (hdf i) (hu.lower (Nat.le_succ _))).add
        (ih (hf.lower (Nat.le_succ _)) (hdu i))).mono (le_of_eq (by ring))
    · intro i x hx
      simpa only [HasLineDerivAt, zero_smul, add_zero] using
        HasDerivAt.clm_apply (df_line i x hx) (du_line i x hx)

/-- Boundedness after postcomposition; linear in the outer derivative bound. -/
public theorem post {f : F → G} {J : ℝ}
    (hu : CKBd k u s r) (hJ : 0 ≤ J)
    (hf : ∀ x ∈ closure (interior s), CAt k f (u x))
    (hb : ∀ x ∈ interior s, ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i f (u x)‖ ≤ J) :
    CKBd k (fun x => f (u x)) s ((2 ^ k * (1+r)) ^ k * J) := by
  have hr := hu.nonneg
  have hw (n : ℕ) : 1 ≤ 2 ^ n * (1+r) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by simpa using hr)
  induction k generalizing G with
  | zero =>
    exact base (by positivity)
      (fun x hx => (hf x hx).continuousAt.comp_continuousWithinAt (hu.continuousOn x hx))
      (fun x hx => by simpa using hb x hx 0 le_rfl)
  | succ k ih =>
    obtain ⟨du, hdu, du_line⟩ := hu.directions
    refine succ (by positivity)
      (fun x hx => (hf x hx).continuousAt.comp_continuousWithinAt (hu.continuousOn x hx)) ?_
      (fun i x => fderiv ℝ f (u x) (du i x)) ?_ ?_
    · intro x hx
      refine le_trans ?_ (le_mul_of_one_le_left hJ (one_le_pow₀ (hw _)))
      simpa using hb x hx 0 (Nat.zero_le _)
    · intro i
      have ht := ih (G := F →L[ℝ] G) (f := fderiv ℝ f)
        (hu.lower (Nat.le_succ _))
        (fun x hx => (hf x hx).fderiv_c (by simp))
        (fun x hx i hi => by rw [norm_iteratedFDeriv_fderiv]; exact hb x hx _ (by omega))
      refine (ht.clm_apply (hdu i)).mono ?_
      calc
        _ ≤ 2 ^ (k+1) * ((2 ^ (k+1) * (1+r)) ^ k * J) * (1+r) := by
          have : (2 : ℝ)^k ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
          have : r ≤ 1+r := by simp
          gcongr ?_ * ((?_ * _) ^ _ * _) * ?_
        _ = _ := by rw [pow_succ' (_ * (1+r))]; ac_rfl
    · intro i x hx
      exact post_line (hf x (subset_closure hx)) (du_line i x hx)

end CKBd

namespace CKSpace

/-- Postcompose the value function and repackage; `post_val` gives the required hypotheses. -/
@[expose] public def post (f : F → G) (u : CKSpace k s F) : CKSpace k s G :=
  ckRep k (fun x => f (u.val x)) s

public theorem post_bound {f : F → G} {J : ℝ} (u : CKSpace k s F)
    (hf : ∀ x ∈ closure (interior s), CAt k f (u.val x))
    (hJ : 0 ≤ J)
    (hb : ∀ x ∈ interior s, ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i f (u.val x)‖ ≤ J) :
    ‖post f u‖ ≤ (2 ^ k * (1+‖u‖)) ^ k * J :=
  (u.ckBd.post hJ hf hb).norm_le

/-- Pointwise application as a bounded bilinear map between jet spaces. -/
public def app : CKSpace k s (F →L[ℝ] G) →L[ℝ] CKSpace k s F →L[ℝ] CKSpace k s G := by
  let A (f : CKSpace k s (F →L[ℝ] G)) (u : CKSpace k s F) :=
    ckRep k (fun x => f.val x (u.val x)) s
  have h (f u x) (hx : x ∈ interior s) : (A f u).val x = _ :=
    (f.ckBd.clm_apply u.ckBd).rep (subset_closure hx)
  refine (LinearMap.mk₂ ℝ A ?_ ?_ ?_ ?_).mkContinuous₂ (2^k)
    (fun f u => (f.ckBd.clm_apply u.ckBd).norm_le)
  all_goals exact fun _ _ _ => ext fun _ hx => by simp [h _ _ _ hx]

public theorem app_val (f : CKSpace k s (F →L[ℝ] G)) (u : CKSpace k s F)
    {x} (hx : x ∈ closure (interior s)) :
    (app f u).val x = f.val x (u.val x) :=
  (f.ckBd.clm_apply u.ckBd).rep hx

public theorem app_norm :
    ‖app (s := s) (k := k) (F := F) (G := G)‖ ≤ 2 ^ k := by
  simp only [app]
  exact LinearMap.mkContinuous₂_norm_le _ (by positivity) _

public theorem norm_jet_succ (u : CKSpace (k+1) s F) (hr : 0 ≤ r)
    (hv : ∀ x ∈ interior s, ‖u.val x‖ ≤ r) (hd : ∀ i, ‖firstCrop i u‖ ≤ r) :
    ‖u‖ ≤ r := by
  have h : CKBd (k+1) u.val s r := .succ hr u.continuousOn hv _
    (fun i => (firstCrop i u).ckBd.mono (hd i)) u.firstCrop_line
  rw [← ext (h.rep.mono subset_closure)]
  exact h.norm_le

variable {α : Type*} {l : Filter α}

public theorem tendsto_jet_zero {v : α → CKSpace 0 s F} {u}
    (hu : ∀ ε > 0, ∀ᶠ a in l, ∀ x ∈ interior s, ‖(v a - u).val x‖ ≤ ε) :
    Tendsto v l (𝓝 u) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
  filter_upwards [hu ε hε] with a ha
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine norm_le_of_interior _ hε.le fun w hw => ?_
  simp only [nonpos_iff_eq_zero, List.length_eq_zero_iff] at hw
  exact hw ▸ ha

/-- Convergence criterion: uniform on values (interior suffices), plus jet convergence one
level down for the first partials. -/
public theorem tendsto_jet_succ [Finite ι] {v : α → CKSpace (k+1) s F} {u}
    (hu : ∀ ε > 0, ∀ᶠ a in l, ∀ x ∈ interior s, ‖(v a - u).val x‖ ≤ ε)
    (hd : ∀ i, Tendsto (fun a => firstCrop i (v a)) l (𝓝 (firstCrop i u))) :
    Tendsto v l (𝓝 u) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
  filter_upwards [hu ε hε, eventually_all.mpr
    (fun i => Metric.tendsto_nhds.mp (hd i) ε hε)] with a ha hd
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine norm_jet_succ _ hε.le ha fun i => ?_
  rw [map_sub, ← dist_eq_norm]
  exact (hd i).le

end CKSpace

variable (hs : IsCompact (closure (interior s))) {f : F → G}
include hs

public theorem CKOn.post (hu : CKOn k u s)
    (hf : ∀ x ∈ closure (interior s), CAt k f (u x)) :
    CKOn k (fun x => f (u x)) s := by
  obtain ⟨_, hu⟩ := hu
  have h : ∀ᶠ J : ℝ in atTop, ∀ i : ℕ, i ≤ k →
      ∀ x ∈ interior s, ‖iteratedFDeriv ℝ i f (u x)‖ ≤ J := by
    apply (finite_Iic k).eventually_all.mpr
    intro i hi
    have hi : i ≤ k := hi
    have hc : ContinuousOn (fun x => iteratedFDeriv ℝ i f (u x)) (closure (interior s)) :=
      fun x hx => ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hi))
        |>.comp_continuousWithinAt (hu.continuousOn x hx)
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hc
    exact (eventually_ge_atTop B).mono fun _ hJ x hx => (hB x (subset_closure hx)).trans hJ
  obtain ⟨_, h, h0⟩ := (h.and (eventually_ge_atTop 0)).exists
  exact (hu.post h0 hf (fun x hx i hi => h i hi x hx)).ckOn

namespace CKSpace

variable {u : CKSpace k s F}

public theorem post_val (hf : ∀ x ∈ closure (interior s), CAt k f (u.val x))
    {x} (hx : x ∈ closure (interior s)) :
    (post f u).val x = f (u.val x) :=
  (u.ckBd.ckOn.post hs hf).rep hx

public theorem eventually_value {p : F → Prop}
    (h : ∀ x ∈ closure (interior s), ∀ᶠ y in 𝓝 (u.val x), p y) :
    ∀ᶠ v in 𝓝 u, ∀ x ∈ closure (interior s), p (v.val x) := by
  obtain ⟨δ, hδ, hsub⟩ := (hs.image_of_continuousOn u.continuousOn)
    |>.exists_thickening_subset_open (t := interior {y | p y}) isOpen_interior (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (h x hx))
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv x hx
  exact interior_subset (hsub (Metric.mem_thickening_iff.mpr
    ⟨_, mem_image_of_mem _ hx, (dist_jet_le v u [] x).trans_lt hv⟩))

private abbrev lo : CKSpace (k+1) s F →L[ℝ] CKSpace k s F :=
  crop [] (Nat.le_succ k) .rfl

private theorem eventually_c {n : ℕ} (h : ∀ x ∈ closure (interior s), CAt n f (u.val x)) :
    ∀ᶠ v in 𝓝 u, ∀ x ∈ closure (interior s), CAt n f (v.val x) :=
  eventually_value hs fun x hx => (h x hx).ev_nat

private theorem post_c0 (h : ∀ x ∈ closure (interior s), CAt k f (u.val x)) (hr : 0 < r) :
    ∀ᶠ v in 𝓝 u, ∀ x ∈ interior s, ‖(post f v - post f u).val x‖ ≤ r := by
  have hc : ∀ y ∈ u.val '' closure (interior s), ContinuousAt f y := by
    rintro _ ⟨x, hx, rfl⟩; exact (h x hx).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp
    ((hs.image_of_continuousOn u.continuousOn).uniformContinuousAt_of_continuousAt f hc
      (Metric.dist_mem_uniformity hr))
  filter_upwards [Metric.ball_mem_nhds u hδ, eventually_c hs h] with v hv h' x hx
  rw [val_sub, Pi.sub_apply, post_val hs h (subset_closure hx),
    post_val hs h' (subset_closure hx), ← dist_eq_norm, dist_comm]
  exact (show dist _ _ < r from hd ((dist_jet_le u v [] x).trans_lt
    (by rwa [dist_comm])) (mem_image_of_mem _ (subset_closure hx))).le

variable [Finite ι]

/-- Continuity of postcomposition on jets. -/
public theorem post_cont (h : ∀ x ∈ closure (interior s), CAt k f (u.val x)) :
    ContinuousAt (post f) u := by
  induction k generalizing G with
  | zero => exact tendsto_jet_zero fun _ => post_c0 hs h
  | succ k ih =>
    refine tendsto_jet_succ (fun _ => post_c0 hs h) (fun i => ?_)
    -- Continuity in first derivatives: apply induction hypothesis to Df.
    have hl {v : CKSpace (k+1) s F}
        (hv : ∀ x ∈ closure (interior s), CAt (k+1 : ℕ) f (v.val x))
        (x) (hx : x ∈ closure (interior s)) : CAt k (fderiv ℝ f) ((lo v).val x) := by
      rw [lo, crop_val _ _ _ _ hx]
      exact (hv x hx).fderiv_c (by simp)
    have hc := (ih (hl h)).comp lo.continuous.continuousAt
    apply ((app.continuous.continuousAt.comp hc).clm_apply
      (firstCrop i).continuous.continuousAt).congr
    filter_upwards [eventually_c hs h] with v hv
    -- Check identity ∂i(post f v) = post Df (lo v) (∂i v) pointwise.
    refine Eq.symm (ext fun x hx => ((post f v).firstCrop_line i x hx).unique ?_)
    have hxc := subset_closure hx
    dsimp only [Function.comp_apply]
    rw [app_val _ _ hxc, post_val hs (hl hv) hxc, lo, crop_val _ _ _ _ hxc]
    exact (post_line (hv x hxc) (v.firstCrop_line i x hx)).congr_of_eventuallyEq
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => post_val hs hv (subset_closure hy))

end CKSpace
omit hs

/-- Lift differentiability to a Banach target using any point-separating probes.
Continuity of the candidate differential suffices; the map itself need not be
known continuous. -/
public theorem hasFDerivAt_of_probes {x : F} {D : F → F →L[ℝ] G}
    {A : Type} [CompleteSpace G] [CompleteSpace H] (p : A → G →L[ℝ] H)
    (sep : ∀ v w, (∀ a, p a v = p a w) → v = w)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt D y)
    (hd : ∀ᶠ y in 𝓝 x, ∀ a, HasFDerivAt (fun z => p a (f z)) ((p a).comp (D y)) y) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.and (hd.and (hc.self_of_nhds.eventually (Metric.ball_mem_nhds _ hε))))
  filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
  let y (t : ℝ) := AffineMap.lineMap x z t
  have hy (t) : HasDerivAt y (z-x) t := AffineMap.hasDerivAt_lineMap
  let g t := D (y t) (z-x)
  have hb (t) (ht : t ∈ uIcc (0 : ℝ) 1) : y t ∈ Metric.ball x δ := by
    rw [uIcc_of_le zero_le_one] at ht
    exact (convex_ball x δ).lineMap_mem (Metric.mem_ball_self hδ) hz ht
  have hg : ContinuousOn g (uIcc 0 1) := fun t ht =>
    (((hsub (hb t ht)).1.comp (hy t).continuousAt).clm_apply continuousAt_const)
      |>.continuousWithinAt
  -- Probe to establish the exact increment formula.
  have he : (∫ t in (0 : ℝ)..1, g t) = f z - f x := by
    refine sep _ _ fun a => ?_
    rw [← (p a).intervalIntegral_comp_comm hg.intervalIntegrable, map_sub]
    have hd' : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => p a (f (y t))) (p a (g t)) t :=
      fun t ht => ((hsub (hb t ht)).2.1 a).comp_hasDerivAt t (hy t)
    simpa [y] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
      ((p a).continuous.comp_continuousOn hg).intervalIntegrable
  -- Bound its remainder directly in the target norm.
  have hle (t) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖g t - D x (z-x)‖ ≤ ε * ‖z-x‖ := by
    have hv : ‖D (y t) - D x‖ < ε := by
      rw [← dist_eq_norm]
      exact (hsub (hb t (uIoc_subset_uIcc ht))).2.2
    exact (D (y t) - D x).le_of_opNorm_le hv.le _
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [intervalIntegral.integral_sub hg.intervalIntegrable intervalIntegrable_const, he] at hint
  simpa using hint

/-- Specialization of `hasFDerivAt_of_probes` to curves. -/
public theorem hasDerivAt_of_probes
    {A : Type} [CompleteSpace G] [CompleteSpace H] (p : A → G →L[ℝ] H)
    (sep : ∀ v w, (∀ a, p a v = p a w) → v = w)
    {f g : ℝ → G} {t : ℝ} (hc : ∀ᶠ y in 𝓝 t, ContinuousAt g y)
    (hd : ∀ᶠ y in 𝓝 t, ∀ a, HasDerivAt (fun z => p a (f z)) (p a (g y)) y) :
    HasDerivAt f (g t) t := by
  apply hasFDerivAt_of_probes (D := fun y => ContinuousLinearMap.toSpanSingleton ℝ (g y))
    p sep
  · exact hc.mono fun _ hy => ContinuousLinearMap.toSpanSingletonCLE.continuousAt.comp hy
  · exact hd.mono fun y hy a => (hy a).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun r => ((p a).map_smul r (g y)).symm)

namespace CKSpace
include hs

variable [Finite ι] [CompleteSpace G] {u : CKSpace k s F}

/-- The derivative of postcomposition is multiplication by the jet obtained by
postcomposing with the derivative. Both postcomposition steps are justified by `post_val`. -/
public theorem hasFDerivAt_post
    (hf : ∀ x ∈ closure (interior s), CAt (k+1 : ℕ) f (u.val x)) :
    HasFDerivAt (post f) (app (post (fderiv ℝ f) u)) u := by
  refine hasFDerivAt_of_probes (D := fun v => app (post (fderiv ℝ f) v))
    (fun x : interior s => eval [] (x : E))
    (fun _ _ h => ext fun x hx => h ⟨x, hx⟩) ?_ ?_
  · filter_upwards [eventually_c hs hf] with v hv
    exact app.continuous.continuousAt.comp
      (post_cont hs fun x hx => (hv x hx).fderiv_c (by simp))
  filter_upwards [eventually_c hs hf] with v hv
  rintro ⟨x, hx⟩
  have hxc := subset_closure hx
  refine (((hv x hxc).diff (by simp)).hasFDerivAt.comp v (eval [] x).hasFDerivAt)
    |>.congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun w => ?_
    change _ = (app _ w).val x
    rw [app_val _ _ hxc, post_val hs (fun y hy => (hv y hy).fderiv_c (by simp)) hxc]
    rfl
  · filter_upwards [eventually_c hs hv] with w hw
    exact post_val hs (fun y hy => (hw y hy).lower (by simp)) hxc

private theorem ev_deriv_post {n : ℕ}
    (hf : ∀ x ∈ closure (interior s), CAt (k+n.succ : ℕ) f (u.val x)) :
    ∀ᶠ v in 𝓝 u, HasFDerivAt (post f) ((app ∘ post (fderiv ℝ f)) v) v :=
  (eventually_c hs hf).mono fun _ hv => hasFDerivAt_post hs fun x hx =>
    (hv x hx).lower (by exact_mod_cast (show k+1 ≤ k+n.succ by omega))

private theorem cAt_post_nat {n : ℕ}
    (hf : ∀ x ∈ closure (interior s), CAt (k+n : ℕ) f (u.val x)) :
    CAt n (post f) u := by
  induction n generalizing G with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_, eventually_c hs hf, fun _ hv =>
      (post_cont hs hv).continuousWithinAt⟩
  | succ n ih =>
    have hc := ih (fun x hx => (hf x hx).fderiv_c (by exact_mod_cast le_refl (k+n+1)))
    rw [Nat.cast_succ]
    exact .succ_of_hasFDerivAt (ev_deriv_post hs hf) (app.contDiff.contDiffAt.comp _ hc)

/-- Smooth postcomposition on CK spaces over relatively compact domains. -/
public theorem cAt_post {m : ℕ∞}
    (hf : ∀ x ∈ closure (interior s), CAt (k + m) f (u.val x)) :
    CAt m (post f) u := by
  cases m with
  | top =>
    exact contDiffAt_infty.mpr fun n =>
      cAt_post_nat (n := n) hs (fun x hx => (hf x hx).lower (by simp))
  | coe m =>
    exact cAt_post_nat hs (fun x hx => (hf x hx).lower (by simp))

/-- Quantitative companion to `cAt_post`: only orders n through n+k of the outer function
need be controlled to estimate the n-th derivative. -/
public theorem iterated_post_bound (n : ℕ) {J : ℝ} (hJ : 0 ≤ J)
    (hf : ∀ x ∈ closure (interior s), CAt (k+n : ℕ) f (u.val x))
    (hb : ∀ x ∈ interior s, ∀ i : ℕ, n ≤ i → i ≤ k+n →
      ‖iteratedFDeriv ℝ i f (u.val x)‖ ≤ J) :
    ‖iteratedFDeriv ℝ n (post f) u‖ ≤ (2 ^ k)^n * ((2 ^ k * (1+‖u‖))^k * J) := by
  induction n generalizing G with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul]
    exact post_bound u hf hJ (fun x hx i => hb x hx i (Nat.zero_le _))
  | succ n ih =>
    have hd (x) (hx : x ∈ closure (interior s)) :=
      (hf x hx).fderiv_c (l := (k+n : ℕ)) (by exact_mod_cast le_refl (k+n+1))
    have he : fderiv ℝ (post f) =ᶠ[𝓝 u] app ∘ post (fderiv ℝ f) :=
      (ev_deriv_post hs hf).mono fun _ hv => hv.fderiv
    rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ n).eq_of_nhds,
      app.iteratedFDeriv_comp_left (cAt_post_nat hs hd) le_rfl, pow_succ', mul_assoc]
    refine (app.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul app_norm (ih hd ?_) (norm_nonneg _) (by positivity))
    intro x hx i hi hi'
    rw [norm_iteratedFDeriv_fderiv]; exact hb x hx _ (by omega) (by omega)

end CKSpace

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
