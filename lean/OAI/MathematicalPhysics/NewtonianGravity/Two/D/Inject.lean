module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.DSpec
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Trop.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Pass
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Restriction to univalent branches

A refinement for interpreting a return branch as a true embedding on
its whole source, not just locally. The input hypothesis `Supply`
doesn't require that for its tokens. But we can arrange it without
losing this hypothesis (assuming the physical realization predicate
allows restriction).

The idea is to request a little extra domain, and then trim the domain
of the token step down to an appropriate neighborhood of the thinner
tube's footprint. The key: in soft coordinates, any two points of that
tube with equal images must be extremely close, since on-plane it
has a good planar approximation, and off-plane there are C² bounds.
Then a local injectivity estimate applies (the derivative preserves
the form, so its inverse too is controlled).

The trimmed source is the image by χ of a sufficiently thin open tube
(over a slightly oversized disk). We restrict the section domain too,
to this source together with its image; we ensure these will overlap,
so we get connectedness of both the source and the section.

The main result is `Supply.restrict`; `Trim.Restriction` is a summary
of what we retain.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D
namespace Trim

open Symp Metric Set Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Two.Fast

/-! ## A quantitative local separation estimate -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Set E} {x y : E} {N : ℝ}

lemma convex_pre (L : E →L[ℝ] F) {U : Set F} (h : Convex ℝ U) :
    Convex ℝ (L ⁻¹' U) :=
  h.linear_preimage L.toLinearMap

lemma lip {f : E → F} (hc : Convex ℝ A)
    (hf : ∀ x ∈ A, CBound 1 f x N) (hx : x ∈ A) (hy : y ∈ A) :
    ‖f x - f y‖ ≤ N * ‖x - y‖ :=
  hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).contDiffAt.differentiableAt (by decide))
    (fun z hz => (hf z hz).norm_fderiv_le le_rfl) hy hx

variable {Ω : Bil E} [FiniteDimensional ℝ E]

def factor (Ω : Bil E) : ℝ :=
  ‖ContinuousLinearMap.inverse Ω‖ * ‖Ω‖

lemma control {L : E →L[ℝ] E} (hs : IsSymp Ω) (hp : Preserves Ω Ω L) (x : E) :
    ‖x‖ ≤ factor Ω * ‖L‖ * ‖L x‖ := by
  have hadj : ‖spAdj Ω Ω L‖ ≤ factor Ω * ‖L‖ := by
    rw [spAdj, factor, mul_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [ContinuousLinearMap.opNorm_flip]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans (by rw [ContinuousLinearMap.opNorm_flip])
  exact (congrArg _ (hp.spAdj_apply hs x)).symm.trans_le
    ((spAdj Ω Ω L).le_of_opNorm_le hadj _)

lemma separation {f : E → E} (hc : Convex ℝ A)
    (hf : ∀ x ∈ A, CBound 2 f x N)
    (hs : IsSymp Ω) (hp : Preserves Ω Ω (fderiv ℝ f y))
    (hN : 1 < N) (hn : factor Ω ≤ N)
    (hx : x ∈ A) (hy : y ∈ A)
    (hd : ‖x - y‖ < 1 / N ^ 3) (eq : f x = f y) :
    x = y := by
  let L := fderiv ℝ f y
  let B := A ∩ closedBall y ‖x - y‖
  have hb : Convex ℝ B := hc.inter (convex_closedBall ..)
  have h : ‖f x - f y - L (x - y)‖ ≤ N * ‖x - y‖ * ‖x - y‖ := by
    refine hb.norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hf z hz.1).contDiffAt.differentiableAt (by decide)) (fun z hz => ?_)
      ⟨hy, mem_closedBall_self (norm_nonneg _)⟩ ⟨hx, (dist_eq_norm x y).le⟩
    exact (lip hc (fun a ha => (hf a ha).fderiv) hz.1 hy).trans
      (mul_le_mul_of_nonneg_left ((dist_eq_norm z y).symm.trans_le hz.2) (by est [hN]))
  rw [eq, sub_self, zero_sub, norm_neg] at h
  have hl : ‖L‖ ≤ N := (hf y hy).norm_fderiv_le (by decide)
  have hi := control (L := L) hs hp (x - y)
  have : ¬0 < ‖x - y‖ := by trop [hN, hn, hd, h, hl, hi, norm_nonneg L, norm_nonneg (L (x - y))]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (not_lt.mp this))

end

/-! ## Planar separation -/

variable {q : Job} {R : Rate} {K θ : ℝ} {w : Impl}

/-- An inverse Lipschitz constant of the soft map on the disk. -/
def Lower (q : Job) (C : ℝ) : Prop :=
  ∀ x ∈ q.disk, ∀ y ∈ q.disk, ‖x - y‖ ≤ C * ‖q.model.T x - q.model.T y‖

lemma exists_lower (q : Job) : ∃ C : ℝ, 0 ≤ C ∧ Lower q C := by
  have h : IsChart (std 2) (std 2) q.model.T 1 := U.Soft.isChart_T ..
  have hk : IsCompact (q.model.T '' q.disk) :=
    (isCompact_closedBall ..).image h.analytic.continuous
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    ((h.symm (isSymp_std 2)).contDiff.locallyLipschitz.locallyLipschitzOn)
  refine ⟨C, C.2, fun x hx y hy => ?_⟩
  simpa only [Equiv.symm_apply_apply] using hC.norm_sub_le
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

lemma planar_separation (hw : w.Witness q R K θ)
    (hq : 1 ≤ q.high) {C : ℝ} (hc : 0 ≤ C) (hl : Lower q C)
    (herr : C * R.err K ≤ 1 / 2)
    {x y} (hx : x ∈ q.disk) (hy : y ∈ q.disk) :
    ‖x - y‖ ≤ 2 * C * ‖Size.plane.proj‖ * ‖w.P (pcUp x) - w.P (pcUp y)‖ := by
  let f := planar w.P
  have h₁ : ‖(f x - q.model.T x) - (f y - q.model.T y)‖ ≤ R.err K * ‖x - y‖ :=
    (lip (convex_closedBall ..) (fun _ hz => (hw.bounds.plane.bound hz).of_le hq) hx hy :)
  rw [sub_sub_sub_comm] at h₁
  have h₂ : ‖x - y‖ ≤ 2 * C * ‖f x - f y‖ := by
    est [hc, hl x hx y hy, h₁, herr]
  rw [mul_assoc]
  apply h₂.trans (mul_le_mul_of_nonneg_left _ (by est [hc]))
  simpa only [map_sub] using! Size.plane.proj.le_opNorm (w.P (pcUp x) - w.P (pcUp y))

lemma symp (hw : w.Witness q R K θ) (hr : 1 ≤ R.low) {x}
    (hx : x ∈ q.tube R K) :
    Preserves (std 3) (std 3) (fderiv ℝ w.P x) := by
  obtain ⟨A, h⟩ := hw.coords
  obtain ⟨c, hc, hp⟩ := h.preserves
  have hp₁ := hp.self_of_nhdsSet _ (h.sub hx)
  have hp₂ := hp.self_of_nhdsSet _ (h.image hx)
  have diff {x} (hx : x ∈ A) := (h.smooth.self_of_nhdsSet _ hx).differentiableAt (by simp)
  have d := ((hw.bounds.bound.bound hx).of_le hr).contDiffAt.differentiableAt (by decide)
  have ds := (hw.valid.analytic _ (hw.src hx)).differentiableAt (by simp)
  have e : w.token.step ∘ w.χ =ᶠ[𝓝 x] w.χ ∘ w.P :=
    hw.intertwine.filter_mono (nhds_le_nhdsSet hx)
  apply (preserves_smul_iff hc.ne').mp
  apply hp₂.of_comp_left
  rw [← fderiv_comp x (diff (h.image hx)) d, ← e.fderiv_eq,
    fderiv_comp x ds (diff (h.sub hx))]
  exact (hw.valid.preserves _ (hw.src hx)).comp hp₁

lemma near_flat {x : PC 3} : ‖x - pcUp (pcSplit x).1‖ ≤
    ‖pcSplit.symm.toContinuousLinearMap‖ * ‖(pcSplit x).2‖ := by
  have e : pcSplit (x - pcUp (pcSplit x).1) = (0, (pcSplit x).2) := by
    rw [map_sub, pcSplit_up]; exact Prod.ext (sub_self _) (sub_zero _)
  have n : ‖pcSplit (x - pcUp (pcSplit x).1)‖ ≤ ‖(pcSplit x).2‖ := by
    rw [e]
    exact max_le (norm_zero.trans_le (norm_nonneg _)) le_rfl
  exact (congrArg _ (pcSplit.symm_apply_apply _)).symm.trans_le
    (pcSplit.symm.toContinuousLinearMap.le_opNorm_of_le n)

/-! ## Univalence estimate -/

open Real (exp)

/-- Regime for univalence. `N` at scale K will be `exp (R.C * K)`. -/
structure Large (q : Job) (R : Rate) (K N : ℝ) : Prop where
  k : 0 ≤ K
  big : 16 ≤ N
  factor : factor (std 3) ≤ N
  flat : ‖pcSplit.symm.toContinuousLinearMap‖ ≤ N
  plane : ∃ C : ℝ, 0 ≤ C ∧ Lower q C ∧ C * R.err K ≤ 1 / 2 ∧
    ‖pcUp‖ * (2 * C * ‖Size.plane.proj‖) ≤ N

lemma large (q : Job) (hr : R.Ok) :
    ∀ᶠ K in atTop, Large q R K (exp (R.C * K)) := by
  have he : Tendsto R.err atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hr.h_pos))
  have ht := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr.C_pos)
  have ht' (a) := ht.eventually (eventually_ge_atTop a)
  obtain ⟨C, hc, hl⟩ := exists_lower q
  filter_upwards [eventually_ge_atTop 0, ht' 16, ht' (factor (std 3)),
    ht' ‖pcSplit.symm.toContinuousLinearMap‖, ht' (‖pcUp‖ * (2 * C * ‖Size.plane.proj‖)),
    (he.const_mul C).eventually_le_const (show C * 0 < 1 / 2 by est)]
    with K hk hb hf hs hp he
  exact ⟨hk, hb, hf, hs, C, hc, hl, he, hp⟩

lemma univalent (hw : w.Witness q R K θ)
    (hq : 1 ≤ q.high) (hr : 2 ≤ R.low)
    (hl : Large q R K (exp (R.C * K))) :
    InjOn w.P ({x ∈ q.tube R K | ‖(pcSplit x).2‖ ≤ 1 / exp (R.C * K) ^ 8}) := by
  let N := exp (R.C * K)
  change Large _ _ _ N at hl
  have hN := hl.big
  have pos : 0 ≤ N := by est [hN]
  have hc : Convex ℝ (q.tube R K) :=
    convex_pre pcSplit.toContinuousLinearMap ((convex_closedBall ..).prod (convex_closedBall ..))
  have hb := hw.bounds.bound.of_le hr
  have hp {z} (hz : z ∈ q.disk) : pcUp z ∈ q.tube R K := by
    rw [Job.tube, mem_preimage, pcSplit_up]
    exact ⟨hz, mem_closedBall_self (Real.exp_pos _).le⟩
  have side {x : PC 3} (hx : x ∈ q.tube R K) (hx' : ‖(pcSplit x).2‖ ≤ 1 / N ^ 8) :
      ‖x - pcUp (pcSplit x).1‖ ≤ 1 / N ^ 7 ∧
      ‖w.P x - w.P (pcUp (pcSplit x).1)‖ ≤ 1 / N ^ 6 := by
    have h : ‖x - pcUp (pcSplit x).1‖ ≤ 1 / N ^ 7 :=
      near_flat.trans ((mul_le_mul hl.flat hx' (norm_nonneg _) pos).trans (by trop [hN]))
    exact ⟨h, (lip hc (fun _ hz => (hb.bound hz).of_le (by decide)) hx (hp hx.1)).trans
      ((mul_le_mul_of_nonneg_left h pos).trans (by change N * _ ≤ _; trop [hN]))⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ e
  have hd := symp hw ((by decide : 1 ≤ 2).trans hr) hy
  refine separation hc (fun _ hz => hb.bound hz) (isSymp_std _) hd
    (show 1 < N by est [hN]) hl.factor hx hy ?_ e
  let a := (pcSplit x).1
  let b := (pcSplit y).1
  obtain ⟨x₁, x₂⟩ := side hx hx'
  obtain ⟨y₁, y₂⟩ := side hy hy'
  have gap : ‖w.P (pcUp a) - w.P (pcUp b)‖ ≤ 2 / N ^ 6 := by
    rw [e] at x₂
    have h := norm_sub_le_norm_sub_add_norm_sub (w.P (pcUp a)) (w.P y) (w.P (pcUp b))
    rw [norm_sub_rev] at x₂
    exact h.trans ((add_le_add x₂ y₂).trans (by est))
  have base : ‖pcUp a - pcUp b‖ ≤ N * (2 / N ^ 6) := by
    obtain ⟨C, hC, hl, he, hn⟩ := hl.plane
    rw [← map_sub]
    apply (pcUp.le_opNorm_of_le (planar_separation hw hq hC hl he hx.1 hy.1)).trans
    rw [← mul_assoc]
    exact mul_le_mul hn gap (norm_nonneg _) pos
  rw [norm_sub_rev] at y₁
  have h := (norm_sub_le_norm_sub_add_norm_sub x (pcUp a) y).trans (add_le_add x₁
    ((norm_sub_le_norm_sub_add_norm_sub _ (pcUp b) _).trans (add_le_add base y₁)))
  exact h.trans_lt (by change _ < 1 / N ^ 3; trop [hN])

/-! ## Restricting to a connected, relatively compact branch -/

public structure Restriction {d : ℕ} (S S' : Section d) : Prop where
  step_eq : S'.step = S.step
  src_sub : S'.src ⊆ S.src
  cut_sub : closure S'.cut ⊆ S.cut
  cut_compact : IsCompact (closure S'.cut)
  src_conn : IsConnected S'.src
  cut_conn : IsConnected S'.cut
  injOn : S'.src.InjOn S'.step

variable {U V : Set (PC 3)}

/-- Open, symmetric, connected in space and in the plane. -/
structure Zone (U : Set (PC 3)) : Prop where
  open' : IsOpen U
  refl : MapsTo pcRefl U U
  conn {d : ℕ} (s : Size d) : IsConnected (s.up ⁻¹' U)

lemma Zone.image (h : Zone U) {f : PC 3 → PC 3}
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (hd : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible)
    (hr : ∀ x ∈ U, f (pcRefl x) = pcRefl (f x)) (hi : U.InjOn f) :
    Zone (f '' U) where
  open' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← ((hf x hx).hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr (hd x hx).surjective)]
    exact mem_map.mpr (mem_of_superset (h.open'.mem_nhds hx) (subset_preimage_image _ _))
  refl := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.refl hx, hr x hx⟩
  conn s := by
    have hc : ContinuousOn f U := fun _ hx => (hf _ hx).continuousAt.continuousWithinAt
    cases s
    case space => exact (h.conn .space).image f hc
    case plane =>
      let s := Size.plane
      have e : s.up ⁻¹' (f '' U) = (s.proj ∘ f ∘ s.up) '' (s.up ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨x, hx, e⟩
          have fixed : pcRefl x = x := hi (h.refl hx) hx (by rw [hr x hx, e]; exact pcRefl_up _)
          exact ⟨s.proj x, show s.up _ ∈ U from (s.up_proj_refl fixed).symm ▸ hx,
            by simp only [Function.comp_apply, s.up_proj_refl fixed, e, s.proj_up]⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨s.up x, hx, (up_planar (hr _ hx)).symm⟩
      rw [e]
      exact (h.conn s).image _ (s.proj.continuous.comp_continuousOn
        (hc.comp s.up.continuous.continuousOn (fun _ hx => hx)))

lemma Zone.union (h : Zone U) (g : Zone V) {x} (hx : pcRefl x = x) (hm : x ∈ U ∩ V) :
    Zone (U ∪ V) where
  open' := h.open'.union g.open'
  refl := fun _ hx => Or.imp (fun hy => h.refl hy) (fun hy => g.refl hy) hx
  conn s := (h.conn s).union ⟨s.proj x, show s.up _ ∈ U ∩ V from (s.up_proj_refl hx).symm ▸ hm⟩
    (g.conn s)

def trimmed (t : Token) (U : Set (PC 3)) :=
  { t with src := U, cut := U ∪ t.step '' U }

lemma restrict {t : Token} (ht : t.Valid) (h : Zone U)
    (hu : U ⊆ V) (hv : V ⊆ t.src) (hk : IsCompact V)
    (hi : U.InjOn t.step)
    (overlap : ∃ x ∈ U ∩ t.step '' U, pcRefl x = x) :
    let t' := trimmed t U
    t'.Valid ∧ ∀ {d : ℕ} (s : Size d), Restriction (t.slice s) (t'.slice s) := by
  intro t'
  have hs := hu.trans hv
  have hr := fun x hx => ht.refl x (hs hx)
  have ha := fun x hx => ht.analytic x (hs hx)
  have hp := fun x hx => ht.preserves x (hs hx)
  obtain ⟨x, hx, hf⟩ := overlap
  have hc : Zone t'.cut := h.union (h.image (fun x hx => (ha x hx).of_le le_top)
    (fun x hx => (hp x hx).isInvertible (isSymp_std _)) hr hi) hf hx
  have ht' : t'.Valid := ⟨hc.open', h.open', subset_union_left, hc.refl, h.refl,
    fun _ hx => .inr ⟨_, hx, rfl⟩, hr, ha, hp, ht.δ_pos⟩
  let K := V ∪ t.step '' V
  have hK : IsCompact K := hk.union (hk.image_of_continuousOn
    (fun _ hx => (ht.analytic _ (hv hx)).continuousAt.continuousWithinAt))
  have sub : K ⊆ t.cut := union_subset (hv.trans ht.src_sub)
    (MapsTo.image_subset (fun _ hx => ht.maps (hv hx)))
  refine ⟨ht', fun s => ?_⟩
  have map : MapsTo s.up (closure (t'.slice s).cut) K :=
    closure_minimal (preimage_mono (show t'.cut ⊆ K from union_subset_union hu (image_mono hu)))
      (hK.isClosed.preimage s.up.continuous)
  refine ⟨rfl, preimage_mono hs, fun _ hz => sub (map hz),
    (hK.image s.proj.continuous).of_isClosed_subset isClosed_closure
      (fun z hz => ⟨_, map hz, s.proj_up z⟩),
    h.conn s, hc.conn s, fun a ha b hb e => ?_⟩
  have e' := congrArg s.up e
  rw [ht'.up_step ha, ht'.up_step hb] at e'
  exact s.up_injective (hi ha hb e')

def domain (q : Job) (R : Rate) (K : ℝ) :=
  pcSplit ⁻¹' (ball 0 q.radius ×ˢ ball 0 (1 / exp (R.C * K) ^ 8))

lemma domain_zone (hq : q.Ok) (R K) : Zone (domain q R K) where
  open' := (isOpen_ball.prod isOpen_ball).preimage pcSplit.continuous
  refl := by
    intro x hx
    rw [domain, mem_preimage, pcSplit_refl]
    exact ⟨hx.1, mem_ball_zero_iff.mpr ((norm_neg _).trans_lt (mem_ball_zero_iff.mp hx.2))⟩
  conn s := by
    have hc : Convex ℝ (domain q R K) :=
      convex_pre pcSplit.toContinuousLinearMap ((convex_ball ..).prod (convex_ball ..))
    refine (convex_pre s.up hc).isConnected ⟨0, ?_⟩
    change s.up 0 ∈ domain q R K
    rw [map_zero, domain, mem_preimage, map_zero]
    exact ⟨mem_ball_self hq.pos, mem_ball_self
      (one_div_pos.mpr (pow_pos (Real.exp_pos _) _))⟩

lemma domain_sub (hl : Large q R K (exp (R.C * K))) :
    domain q R K ⊆ q.tube R K := by
  have e : exp (-R.C * K) = (exp (R.C * K))⁻¹ := by rw [neg_mul, Real.exp_neg]
  intro z hz
  exact ⟨ball_subset_closedBall hz.1, closedBall_subset_closedBall
    (by rw [e]; trop [hl.big]) (ball_subset_closedBall hz.2)⟩

def short (w : Impl) (q : Job) (R : Rate) (K : ℝ) :=
  trimmed w.token (w.χ '' domain q R K)

/-- Use precisely the image of that open tube as the source. -/
lemma restrict_impl (hq : q.Ok) (hq' : 1 ≤ q.high) (hr : 2 ≤ R.low)
    (hw : w.Witness q R K θ)
    (hl : Large q R K (exp (R.C * K))) (hbig : R.err K + ‖q.model.T 0‖ ≤ q.radius) :
    (short w q R K).Valid ∧
      ∀ {d : ℕ} (s : Size d), Restriction (w.token.slice s) ((short w q R K).slice s) := by
  have sub := domain_sub hl
  have eq {z} (hz : z ∈ domain q R K) := hw.intertwine.self_of_nhdsSet _ (sub hz)
  have cp : IsCompact (q.tube R K) := pcSplit.toHomeomorph.isCompact_preimage.mpr
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  obtain ⟨A, h⟩ := hw.coords
  obtain ⟨c, hc, hp⟩ := h.preserves
  have hs := sub.trans h.sub
  have refl := h.refl.self_of_nhdsSet
  have zone := (domain_zone hq R K).image
    (fun _ hz => (h.smooth.self_of_nhdsSet _ (hs hz)).of_le (by decide))
    (fun _ hz => (hp.self_of_nhdsSet _ (hs hz)).isInvertible ((isSymp_std _).smul hc.ne'))
    (fun _ hz => refl _ (hs hz)) (h.injOn.mono hs)
  apply restrict hw.valid zone (image_mono sub) hw.src.image_subset
    (cp.image_of_continuousOn (fun _ hz =>
      (h.smooth.self_of_nhdsSet _ (h.sub hz)).continuousAt.continuousWithinAt))
  · have hi : (domain q R K).InjOn w.P := (univalent hw hq' hr hl).mono
      (by exact fun _ hz => ⟨sub hz, (mem_ball_zero_iff.mp hz.2).le⟩)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [eq hx, eq hy] at e
    exact congrArg w.χ (hi hx hy (h.injOn (h.image (sub hx)) (h.image (sub hy)) e))
  · have mem {x} (hx : ‖x‖ < q.radius) : pcUp x ∈ domain q R K := by
      rw [domain, mem_preimage, pcSplit_up]
      exact ⟨mem_ball_zero_iff.mpr hx, mem_ball_self (one_div_pos.mpr (pow_pos (Real.exp_pos _) _))⟩
    let z := pcUp 0
    have hz : z ∈ domain q R K := mem (norm_zero.trans_lt hq.pos)
    have fixed : pcRefl (w.χ z) = w.χ z := (refl _ (hs hz)).symm.trans (congrArg w.χ (pcRefl_up _))
    have hf : pcRefl (w.χ (w.P z)) = w.χ (w.P z) := by
      rw [← eq hz, ← hw.valid.refl _ (hw.src (sub hz)), fixed]
    have hy := h.image (sub hz)
    have pf := h.injOn (h.symm hy) hy ((refl _ hy).trans hf)
    refine ⟨_, ⟨⟨w.P z, ?_, rfl⟩, w.χ z, ⟨z, hz, rfl⟩, eq hz⟩, hf⟩
    rw [← Size.plane.up_proj_refl pf]
    exact mem (lt_of_le_of_lt (norm_le_norm_sub_add _ (q.model.T 0))
      ((add_lt_add_left (hw.bounds.plane.norm_lt (mem_closedBall_self hq.pos.le)) _).trans_le hbig))

/-! ## Enlarging the request and restricting -/

def bigger (q : Job) :=
  { q with radius := max (q.radius + 1) (1 + ‖q.model.T 0‖), high := q.high + 1 }

def thinner (R : Rate) (l : ℕ) := { R with C := 9 * R.C, low := l }

lemma rad (q : Job) : q.radius < (bigger q).radius :=
  (lt_add_one _).trans_le (le_max_left ..)

lemma disk (q : Job) : q.disk ⊆ (bigger q).disk :=
  closedBall_subset_closedBall (rad q).le

lemma ok (h : q.Ok) : (bigger q).Ok :=
  ⟨h.valid, h.pos.trans (rad q), fun _ _ hx => disk q (h.covers _ hx)⟩

lemma shrink {l : ℕ} (hlow : R.low = l + 2)
    (hw : w.Witness (bigger q) R K θ)
    (hl : Large (bigger q) R K (exp (R.C * K)))
    (ht : (short w (bigger q) R K).Valid) :
    Impl.Witness { w with token := short w (bigger q) R K } q (thinner R l) K θ := by
  have eq : exp ((thinner R l).C * K) = exp (R.C * K) ^ 9 := by
    rw [← Real.exp_nat_mul]
    congr 1
    change 9 * R.C * K = _
    rw [mul_assoc]; norm_num
  have hsub : q.tube (thinner R l) K ⊆ domain (bigger q) R K := by
    intro x hx
    exact ⟨closedBall_subset_ball (rad q) hx.1, closedBall_subset_ball
      (by rw [neg_mul, Real.exp_neg, eq]; trop [hl.big]) hx.2⟩
  have sub := hsub.trans (domain_sub hl)
  have hlo : l ≤ R.low := hlow.symm ▸ Nat.le_add_right _ _
  obtain ⟨A, h⟩ := hw.coords
  exact ⟨ht, ⟨A, {h with sub := sub.trans h.sub, image := fun _ hx => h.image (sub hx)}⟩,
    { hw.bounds with
      plane := (hw.bounds.plane.subset (disk q)).of_le (Nat.le_succ _)
      normal := (hw.bounds.normal.subset (disk q)).of_le hlo
      bound := ((hw.bounds.bound.subset sub).of_le hlo).mono (by rw [eq]; trop [hl.big]) },
    fun x hx => ⟨x, hsub hx, rfl⟩, hw.intertwine.filter_mono (nhdsSet_mono sub),
    hw.δ_eq, hw.target⟩

end Trim

open Trim Filter

/-- Preserve supply while restricting to connected, relatively compact
univalent branches (both dimensions). -/
public theorem Supply.restrict {av bv : Token → Prop} (ha : Supply av)
    (hb : ∀ t t', av t → t'.Valid →
      (∀ {d : ℕ} (s : Size d), Restriction (t.slice s) (t'.slice s)) → bv t') :
    Supply bv := by
  intro l
  obtain ⟨R, hR, hlow, hs⟩ := ha (l + 2)
  refine ⟨thinner R l, ⟨hR.h_pos, hR.E_pos, mul_pos (by norm_num) hR.C_pos⟩, rfl, fun q hq => ?_⟩
  refine ((hs _ (ok hq)).and_eventually (large (bigger q) hR)).mono ?_
  rintro K ⟨h, hl⟩ θ hθ
  obtain ⟨w, hw, hv⟩ := h θ hθ
  have he : R.err K ≤ 1 := Real.exp_le_one_iff.mpr (by est [hl.k, hR.h_pos])
  obtain ⟨ht, hr⟩ := restrict_impl (ok hq) (Nat.succ_pos _) (by omega) hv hl
    ((add_le_add_left he _).trans (le_max_right ..))
  exact ⟨_, hb _ _ hw ht hr, shrink hlow hv hl ht⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.D
