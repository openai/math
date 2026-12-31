module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.RecutSplit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Constructing a Cauchy temporal function

A direct construction by adding smooth boosts and using compact minimal elements.
The regularity parameter lets us also complete a C¹ spacelike strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.Temp

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.Lor
open scoped ContDiff Matrix Topology

variable {M : Mfd 4} {g : Lor M} {U S : Set M} {x : M}

/-!
## Smooth temporal extension on compacts

In a globally hyperbolic region we want a smooth Cauchy temporal function vanishing
on a given acausal spacelike piece. This file supplies the basic compact lemma: fix
a compact and a causally convex protected set. A localized boost improving any point
of the compact outside the protected set is possible. In fact a minimal persistent
defect (compact bad set in a past cone) is eliminated by a local past cone bump,
itself cut off where boosting is already possible. This is convenient for building
a steep temporal function by induction along any causally convex compact exhaustion;
no auxiliary continuous time is needed.

-/

section

variable {m : ℕ∞ω} {D Z K : Set M} {f F : M → ℝ} {r : ℝ}

abbrev Smooth (m : ℕ∞ω) (U : Set M) (f : M → ℝ) : Prop := ∀ x ∈ U, CdAt M line m f x

lemma smooth_best (h : g.Regular ∞ U) (hf : BestCd M f) : Smooth ∞ U f :=
  fun _ hx => hf.cdAt ((h.reg _ hx).cdAt (h.isOpen.mem_nhds hx) |>.of_le (by simp)) le_rfl

lemma w_congr (hf : g.WTimeAt f x) (e : F =ᶠ[𝓝 x] f) : g.WTimeAt F x :=
  ⟨hf.cdAt.congr_of_eventuallyEq e, by rw [jac_congr e]; exact hf.nonneg⟩

lemma t_congr (hf : g.TemporalAt f x) (e : F =ᶠ[𝓝 x] f) : g.TemporalAt F x :=
  ⟨hf.cdAt.congr_of_eventuallyEq e, by rw [jac_congr e]; exact hf.pos⟩

lemma w_zero : g.WTimeAt (fun _ => 0) x :=
  ⟨cdAt_const, by rw [jac_const]; simp⟩

lemma w_add (hf : g.WTimeAt f x) (hF : g.WTimeAt F x) :
    g.WTimeAt (f + F) x := by
  change g.WTimeAt (fun x => f x + F x) x
  refine ⟨hf.cdAt.add hF.cdAt, fun v hv => ?_⟩
  rw [((hf.cdAt.hasJacAt le_rfl).add (hF.cdAt.hasJacAt le_rfl)).jac, Matrix.add_mulVec]
  exact add_nonneg (hf.nonneg _ hv) (hF.nonneg _ hv)

lemma t_add (hf : g.TemporalAt f x) (hF : g.WTimeAt F x) :
    g.TemporalAt (f + F) x := by
  change g.TemporalAt (fun x => f x + F x) x
  refine ⟨hf.cdAt.add hF.cdAt, fun v hv vn => ?_⟩
  rw [((hf.cdAt.hasJacAt le_rfl).add (hF.cdAt.hasJacAt le_rfl)).jac, Matrix.add_mulVec]
  exact add_pos_of_pos_of_nonneg (hf.pos _ hv vn) (hF.nonneg _ hv)

lemma w_scale (hf : g.WTimeAt f x) (hr : 0 < r) : g.WTimeAt (r • f) x := by
  change g.WTimeAt (fun x => r • f x) x
  refine ⟨cdAt_const.smul hf.cdAt, fun v hv => ?_⟩
  rw [((hf.cdAt.hasJacAt le_rfl).const_smul r).jac, Matrix.smul_mulVec]
  exact mul_nonneg hr.le (hf.nonneg _ hv)

lemma t_scale (hf : g.TemporalAt f x) (hr : 0 < r) : g.TemporalAt (r • f) x := by
  change g.TemporalAt (fun x => r • f x) x
  refine ⟨cdAt_const.smul hf.cdAt, fun v hv vn => ?_⟩
  rw [((hf.cdAt.hasJacAt le_rfl).const_smul r).jac, Matrix.smul_mulVec]
  exact mul_pos hr (hf.pos _ hv vn)

lemma w_rev (hf : g.reverse.WTimeAt f x) : g.WTimeAt (-f) x := by
  change g.WTimeAt (fun x => -f x) x
  refine ⟨hf.cdAt.neg, fun v hv => ?_⟩
  rw [(hf.cdAt.hasJacAt le_rfl).neg.jac, Matrix.neg_mulVec, ← Matrix.mulVec_neg]
  exact hf.nonneg _ ((Cone.reverse_causal _ _).mpr (by rwa [neg_neg]))

public lemma t_near [PathTheory] (hf : g.TemporalAt f x) (h : g.Regular ∞ U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, g.TemporalAt f y := by
  simpa only [h.isOpen.nhdsWithin_eq hx] using hf.eventually h.toGoodOn hx

lemma amplify [PathTheory] (hm : 1 ≤ m) (hf : Smooth m U f) (hF : g.TemporalOn F K) (hK : IsCompact K)
    (h : g.Regular ∞ U) (hk : K ⊆ U) :
    ∀ᶠ r : ℝ in atTop, g.TemporalOn (f + r • F) K := by
  have a := hF.perturb (h.toGoodOn.mono hk) hK (fun _ hx => (hf _ (hk hx)).of_le hm)
  filter_upwards [tendsto_inv_atTop_zero.eventually a, eventually_gt_atTop 0] with r hr hr0 x hx
  change g.TemporalOn (F + r⁻¹ • f) K at hr
  have g' := t_scale (hr x hx) hr0
  rwa [smul_add, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_comm] at g'

/-- Smooth corrections vanishing on `Z`, weak temporal on `D`. -/
structure Boost (m : ℕ∞ω) (g : Lor M) (U D Z : Set M) (f : M → ℝ) : Prop where
  cd : Smooth m U f
  zero : ∀ x ∈ Z, f x = 0
  weak : ∀ x ∈ D, g.WTimeAt f x

lemma Boost.add (hf : Boost m g U D Z f) (hF : Boost m g U D Z F) :
    Boost m g U D Z (f + F) :=
  ⟨fun _ hx => (hf.cd _ hx).add (hF.cd _ hx),
    fun _ hx => by rw [Pi.add_apply, hf.zero _ hx, hF.zero _ hx, add_zero],
    fun _ hx => w_add (hf.weak _ hx) (hF.weak _ hx)⟩

lemma Boost.scale (hf : Boost m g U D Z f) (hr : 0 < r) :
    Boost m g U D Z (r • f) :=
  ⟨fun _ hx => cdAt_const.smul (hf.cd _ hx),
    fun _ hx => by rw [Pi.smul_apply, hf.zero _ hx, smul_zero],
    fun _ hx => w_scale (hf.weak _ hx) hr⟩

def bright (m : ℕ∞ω) (g : Lor M) (U D Z : Set M) : Set M :=
  {x | x ∈ U ∧ ∃ f, Boost m g U D Z f ∧ g.TemporalAt f x}

lemma bright_open [PathTheory] (h : g.Regular ∞ U) : IsOpen (bright m g U D Z) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, f, hf, ht⟩
  filter_upwards [h.isOpen.mem_nhds hx, t_near ht h hx] with y hy hy' using ⟨hy, f, hf, hy'⟩

lemma bright_collect [PathTheory] (h : g.Regular ∞ U) (hK : IsCompact K) (hKD : K ⊆ D)
    (hK' : K ⊆ bright m g U D Z) :
    ∃ f, Boost m g U D Z f ∧ g.TemporalOn f K := by
  suffices a : ∃ f, Boost m g U D Z f ∧ g.TemporalOn f (K ∩ D) by
    rwa [inter_eq_left.mpr hKD] at a
  refine hK.induction_on (p := fun T => ∃ f, Boost m g U D Z f ∧ g.TemporalOn f (T ∩ D))
    ?_ ?_ ?_ ?_
  · exact ⟨_, ⟨fun _ _ => cdAt_const, fun _ _ => rfl, fun _ _ => w_zero⟩, fun _ hx => hx.1.elim⟩
  · rintro _ _ s ⟨f, hf, ht⟩
    exact ⟨_, hf, ht.mono (inter_subset_inter_left _ s)⟩
  · rintro _ _ ⟨f, hf, ht⟩ ⟨F, hF, hT⟩
    refine ⟨_, hf.add hF, ?_⟩
    rintro x ⟨hx|hx, hd⟩
    · exact t_add (ht _ ⟨hx, hd⟩) (hF.weak _ hd)
    · rw [add_comm]; exact t_add (hT _ ⟨hx, hd⟩) (hf.weak _ hd)
  · intro x hx
    obtain ⟨hu, f, hf, ht⟩ := hK' hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (t_near ht h hu), f, hf, fun _ hy => hy.1⟩

/-! ## A local past cone bump, flattened a strictly negative world-value away from
the cone boundary. -/

lemma profile (c : ℝ) :
    ∃ p : ℝ → ℝ, Cd line line ∞ p ∧ (∀ s, c ≤ s → p s = 0) ∧
      ∀ (s : ℝ) (v : V 1), (0 ≤ v 0 → 0 ≤ (jac line line p s *ᵥ v) 0) ∧
        (0 < v 0 → s < c → 0 < (jac line line p s *ᵥ v) 0) := by
  let p (s : ℝ) := -expNegInvGlue (c - s)
  refine ⟨p, (cd_iff_contDiff line line).mpr ?_, ?_, ?_⟩
  · exact (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).neg
  · intro s hs
    simp only [p, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs), neg_zero]
  · intro s v
    let w := c - s
    let d := w⁻¹ ^ 2 * expNegInvGlue w
    have a : HasDerivAt expNegInvGlue d w := by
      simpa [d] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 w
    have b : HasDerivAt p d s := by
      simpa using! (a.comp s ((hasDerivAt_id' _).const_sub c)).neg
    have j : (jac line line p s *ᵥ v) 0 = v 0 * d := by
      rw [jac_mulVec, b.hasFDerivAt.fderiv]
      rfl
    rw [j]
    exact ⟨fun hv => mul_nonneg hv (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)),
      fun hv hs => mul_pos hv (mul_pos (by unfold w; positivity)
        (expNegInvGlue.pos_of_pos (sub_pos.mpr hs)))⟩

variable [PathTheory]

lemma past_bump [NormalAPI] {N W : Set M} {q : M}
    (h : g.Regular ∞ U) (gh : g.GH U) (hn : g.Normal N) (ns : N ⊆ U) (ws : W ⊆ N)
    (restriction : ∀ y ∈ W, g.Causal U y q → g.Causal N y q)
    (xq : g.Chron N x q) (hx : x ∈ W) :
    ∃ f, Smooth ∞ W f ∧ (∀ y ∈ W, g.WTimeAt f y) ∧ g.TemporalAt f x ∧
      (∀ y, ¬g.Causal U y q → f y = 0) := by
  classical
  let w y := g.world N y q
  have reg := h.mono hn.isOpen ns
  have wx : w x < 0 := (hn.world_neg_iff (xq.causal reg.toGoodOn)).mpr xq
  obtain ⟨c, xc, cn⟩ := exists_between wx
  obtain ⟨p, cd, zero, deriv⟩ := profile c
  let f (y : M) := if g.Causal U y q then p (w y) else 0
  suffices a : ∀ y ∈ W, CdAt M line ∞ f y ∧ g.WTimeAt f y ∧ (x = y → g.TemporalAt f y) from
    ⟨f, fun _ hy => (a _ hy).1, fun _ hy => (a _ hy).2.1, (a x hx).2.2 rfl, fun _ e => ite_eq_right e⟩
  intro y hy
  have wc : CdAt M line ∞ w y :=
    hn.world_smooth (by simpa using reg) (by simp) le_rfl (ws hy) xq.right_mem
  by_cases yq : g.Chron N y q
  · have e : f =ᶠ[𝓝 y] p ∘ w := (yq.eventually_left reg.toGoodOn hn.isOpen).mono
      fun _ zq => ite_eq_left ((zq.causal reg.toGoodOn).mono ns)
    have fc := ((cd _).comp y wc).congr_of_eventuallyEq e
    have fc' : CdAt M line 1 f y := fc.of_le (by simp)
    have ht := hn.world_temporal yq
    have j := (jac_congr (M := M) (N := line) e).trans
      (jac_comp y ((cd _).of_le (by simp)) (wc.of_le (by simp)))
    refine ⟨fc, ⟨fc', ?_⟩, fun ex => ⟨fc', ?_⟩⟩
    · intro v hv
      rw [j, ← Matrix.mulVec_mulVec]
      exact (deriv _ _).1 (ht.wTimeAt.nonneg _ hv)
    · intro v hv vn
      rw [j, ← Matrix.mulVec_mulVec]
      exact (deriv _ _).2 (ht.pos _ hv vn) (ex ▸ xc)
  · suffices e : f =ᶠ[𝓝 y] fun _ => 0 from
      ⟨cdAt_const.congr_of_eventuallyEq e, w_congr w_zero e, by rintro rfl; contradiction⟩
    by_cases yq' : g.Causal U y q
    · have wy : c < w y := cn.trans_le (not_lt.mp fun l =>
        yq ((hn.world_neg_iff (restriction y hy yq')).mp l))
      filter_upwards [wc.continuousAt.eventually (lt_mem_nhds wy)] with z hz
      simp only [f, zero _ hz.le, ite_self]
    · have a := gh.eventually_not_causal (ns (ws hy)) (ns xq.right_mem) yq'
      exact ((continuousAt_id.prodMk_nhds tendsto_const_nhds).eventually a).mono fun _ nq => ite_eq_right nq

lemma bright_step [NormalAPI] [GeoAPI]
    (h : g.Regular ∞ U) (gh : g.GH U) (hD : IsCompact D) (hd : D ⊆ U)
    (hx : x ∈ D) (xz : Zᶜ ∈ 𝓝 x)
    (ih : ∀ y ∈ D, g.Causal U y x → y ≠ x → y ∈ bright ∞ g U D Z) :
    x ∈ bright ∞ g U D Z := by
  let B := bright ∞ g U D Z
  -- Normal cone in N; localize within W where the two causal relations agree.
  have xu := hd hx
  obtain ⟨N, hn, xn, hn'⟩ := (h.of_le (show 2 ≤ ∞ by decide)).exists_normal xu xz
  have ns : N ⊆ U := hn'.trans inter_subset_left
  have xn' := hn.isOpen.mem_nhds xn
  obtain ⟨W, xw, ws⟩ := gh.strong xu N xn'
  obtain ⟨χ, hc, _, χx, χs, _⟩ := M.exists_bump (inter_mem xn' xw)
  obtain ⟨O, os, oo, xo⟩ := mem_nhds_iff.mp (inter_mem (inter_mem xn' xw) χx)
  -- Pick q just later than x; off O its past in D is already boostable.
  let A := (D \ O) \ B
  have da : A ⊆ D := sdiff_subset.trans sdiff_subset
  have ha : IsCompact A := (hD.diff oo).diff (bright_open h)
  have ex : x ∉ closure (g.future U A) := by
    intro l
    obtain ⟨y, ⟨⟨yd, yo⟩, yb⟩, yx⟩ := gh.relClosed_future ha (da.trans hd) ⟨xu, l⟩
    exact yb (ih y yd yx (by rintro rfl; contradiction))
  obtain ⟨q, xq, qw, qa⟩ := ((PathTheory.frequent_chron (h.toGoodOn.mono ns) xn').1.and_eventually
    (inter_mem xw (isClosed_closure.isOpen_compl.mem_nhds ex))).exists
  obtain ⟨f, fc, fw, ft, fz⟩ := past_bump (W := N ∩ W) h gh hn ns inter_subset_left
    (fun _ hy yq => yq.restrict (ws hy.2 qw)) xq (os xo).1
  let F (y : M) := χ y * f y
  have off {y} (hy : y ∉ N ∩ W) : F =ᶠ[𝓝 y] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@χs y) hy)).mono fun _ hz => by
      dsimp only [F]; rw [hz]; exact zero_mul _
  have active {y} (hy : y ∈ O) : F =ᶠ[𝓝 y] f :=
    (oo.eventually_mem hy).mono fun _ hz => (congrArg (· * _) (os hz).2).trans (one_mul _)
  have Fc : Smooth ∞ U F := by
    intro y hy
    by_cases yw : y ∈ N ∩ W
    · exact (smooth_best h hc y hy).mul (fc y yw)
    · exact cdAt_const.congr_of_eventuallyEq (off yw)
  -- Compensate the cutoff cost in D \ O.
  let K := g.past U {q} ∩ (D \ O)
  have hk : K ⊆ D := inter_subset_right.trans sdiff_subset
  have qu := ns xq.right_mem
  have hK : IsCompact K := gh.isCompact_past_inter isCompact_singleton
    (singleton_subset_iff.mpr qu) (hD.diff oo) (sdiff_subset.trans hd)
  have KB : K ⊆ B := by
    rintro y ⟨yq, yd⟩
    by_contra yb
    exact qa (subset_closure ⟨y, ⟨yd, yb⟩, mem_past_singleton.mp yq⟩)
  obtain ⟨b, hb, bt⟩ := bright_collect h hK hk KB
  obtain ⟨r, rt, rp⟩ := ((amplify (by simp) Fc bt hK h (hk.trans hd)).and (eventually_gt_atTop 0)).exists
  have b' := hb.scale rp
  refine ⟨xu, F + r • b, ⟨fun _ hy => (Fc _ hy).add (b'.cd _ hy), ?_, ?_⟩,
    t_add (t_congr ft (active xo)) (b'.weak _ hx)⟩
  · intro y hy
    rw [Pi.add_apply, b'.zero _ hy, add_zero]
    exact (off (fun yw => (hn' yw.1).2 hy)).eq_of_nhds
  · intro y hy
    by_cases yk : y ∈ K
    · exact (rt _ yk).wTimeAt
    refine w_add ?_ (b'.weak _ hy)
    by_cases yo : y ∈ O
    · exact w_congr (fw _ (os yo).1) (active yo)
    · have yq := gh.eventually_not_causal (hd hy) qu
        (fun a => yk ⟨mem_past_singleton.mpr a, hy, yo⟩)
      exact w_congr w_zero (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually yq).mono
        fun z zq => by dsimp only [F]; rw [fz z zq, mul_zero])

omit [PathTheory] in
lemma minimal_past (gh : g.GH U) (hK : IsCompact K) (hk : K ⊆ U) (ne : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, g.Causal U y x → y = x := by
  let r (x y : K) := g.Causal U y x
  suffices b : ∀ C, IsChain r C → ∃ y, ∀ x ∈ C, r x y by
    obtain ⟨x, hx⟩ := exists_maximal_of_chains_bounded b (fun a b => Causal.trans b a)
    exact ⟨x, x.2, fun y hy h => gh.strong.antisymm h (hx ⟨y, hy⟩ h)⟩
  intro C hC
  rcases C.eq_empty_or_nonempty with rfl|c
  · exact ⟨ne.to_subtype.some, fun _ ha => ha.elim⟩
  let A (x : C) := g.past U {x.val.val} ∩ K
  have xu (x : C) := hk x.val.property
  have cp (x : C) : IsCompact (A x) :=
    gh.isCompact_past_inter isCompact_singleton (singleton_subset_iff.mpr (xu x)) hK hk
  have mono {x y : C} (h : r x y) : A y ⊆ A x :=
    fun _ hy => ⟨mem_past_singleton.mpr ((mem_past_singleton.mp hy.1).trans h), hy.2⟩
  have : Nonempty C := c.to_subtype
  suffices d : Directed (· ⊇ ·) A by
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A d
      (fun x => ⟨_, mem_past_singleton.mpr (.refl (xu x)), x.val.property⟩) cp (fun x => (cp x).isClosed)
    exact ⟨⟨p, (mem_iInter.mp hp this.some).2⟩, fun x hx =>
      mem_past_singleton.mp (mem_iInter.mp hp ⟨x, hx⟩).1⟩
  · intro x y
    by_cases e : x.val = y.val
    · obtain rfl : x = y := Subtype.ext e; exact ⟨x, subset_rfl, subset_rfl⟩
    rcases hC x.property y.property e with h|h
    · exact ⟨y, mono h, subset_rfl⟩
    · exact ⟨x, subset_rfl, mono h⟩

variable [NormalAPI] [GeoAPI]

lemma bright_past
    (h : g.Regular ∞ U) (gh : g.GH U) (hD : IsCompact D) (hd : D ⊆ U)
    (o : IsOpen (U \ Z)) (hx : x ∈ D) (xf : x ∉ g.future U Z) :
    x ∈ bright ∞ g U D Z := by
  by_contra xb
  have a := gh.isCompact_past_inter isCompact_singleton
    (singleton_subset_iff.mpr (hd hx)) (hD.diff (bright_open (D := D) (Z := Z) (m := ∞) h))
    (sdiff_subset.trans hd)
  obtain ⟨y, ⟨yx, yh, yb⟩, min⟩ := minimal_past gh a (inter_subset_left.trans past_subset)
    ⟨x, mem_past_singleton.mpr (.refl (hd hx)), hx, xb⟩
  have e := mem_past_singleton.mp yx
  exact yb (bright_step h gh hD hd yh
    (mem_of_superset (o.mem_nhds ⟨hd yh, fun yz => xf ⟨_, yz, e⟩⟩) fun _ hz => hz.2)
    (fun z zd zy ne => by
      by_contra zb; exact ne (min _ ⟨zy.mem_past yx, zd, zb⟩ zy)))

/-- Pointwise boosts outside a protected causally convex set. -/
lemma bright_out [LimitAPI] (h : g.Regular ∞ U) (gh : g.GH U) (hD : IsCompact D) (hd : D ⊆ U)
    (o : IsOpen (U \ Z)) (cv : g.future U Z ∩ g.past U Z ⊆ Z)
    (hx : x ∈ D) (xz : x ∉ Z) :
    x ∈ bright ∞ g U D Z := by
  by_cases xf : x ∈ g.future U Z
  · obtain ⟨xu, f, hf, ht⟩ := bright_past h.reverse gh.reverse hD hd o hx (by
      rw [reverse_future]; exact fun xp => xz (cv ⟨xf, xp⟩))
    exact ⟨xu, -f, ⟨fun _ hy => (hf.cd _ hy).neg,
      fun _ hy => by rw [Pi.neg_apply, hf.zero _ hy, neg_zero],
      fun _ hy => w_rev (hf.weak _ hy)⟩, reverse_reverse (g := g) ▸ ht.reverse⟩
  · exact bright_past h gh hD hd o hx xf

end

/-!
## Smooth temporal extension

Construct a smooth Cauchy temporal function vanishing on a `Piece` by compact induction.
Along a causally convex compact exhaustion we arrange steepness against a proper exhaustion
function. At each step first boost the derivative where necessary on the piece itself,
using the given local germs. Then apply the compact boost lemma, with the previous compact and
the piece together protected.
-/

section

variable {m : ℕ∞ω}

lemma glue {K : ℕ → Set M} (mono : Monotone K)
    (cover : ∀ x ∈ U, ∃ n, K n ∈ 𝓝 x)
    (f : ℕ → M → ℝ) (cd : ∀ n, Smooth m U (f n))
    (step : ∀ n, EqOn (f (n+1)) (f n) (K n)) :
    ∃ F, Smooth m U F ∧ ∀ n, EqOn F (f n) (K n) := by
  let F x := limUnder atTop fun n => f n x
  have eq (n) : EqOn F (f n) (K n) := by
    intro x hx
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k h => ?_)
    change f n x = f k x
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih => exact ih.trans (step _ (mono h hx)).symm
  refine ⟨_, fun x hx => ?_, eq⟩
  obtain ⟨n, hn⟩ := cover x hx
  exact (cd n x hx).congr_of_eventuallyEq ((eq n).eventuallyEq_of_mem hn)

/-- Exhaustion by compacts, and a smooth function growing at least like their index. -/
structure Exhaust (M : Mfd 4) (U : Set M) where
  K : ℕ → Set M
  e : M → ℝ
  bot : K 0 = ∅
  mono : Monotone K
  compact (n) : IsCompact (K n)
  sub (n) : K n ⊆ U
  cover : ∀ x ∈ U, ∃ n, K n ∈ 𝓝 x
  smooth : Smooth ∞ U e
  grow (n) : ∀ x ∈ U, x ∉ K n → (n : ℝ) ≤ e x

lemma exhaust (h : g.Regular ∞ U) : Nonempty (Exhaust M U) := by
  have := h.isOpen.locallyCompactSpace
  let k := (CompactExhaustion.choice U).shiftr
  let K n := Subtype.val '' k n
  have mono : Monotone K := fun _ _ l => image_mono (k.subset l)
  have cp (n) : IsCompact (K n) := (k.isCompact n).image continuous_subtype_val
  have cover (x) (hx : x ∈ U) : ∃ n, K n ∈ 𝓝 x := by
    obtain ⟨n, hn⟩ := k.exists_mem_nhds ⟨x, hx⟩
    exact ⟨n, h.isOpen.isOpenMap_subtype_val.image_mem_nhds hn⟩
  have step (n) : K n ⊆ interior (K (n+1)) := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply h.isOpen.isOpenMap_subtype_val.image_mem_nhds
    exact mem_interior_iff_mem_nhds.mp (k.subset_interior_succ n hx)
  choose b bc bz bo br using fun n => M.exists_separator (cp n).isClosed
    isOpen_interior.isClosed_compl (disjoint_left.mpr fun _ hx hc => hc (step n hx))
  let f n x := ∑ i ∈ Finset.range n, b i x
  have cd (n) : Smooth ∞ U (f n) :=
    fun x hx => cdAt_sum fun i _ => smooth_best h (bc i) x hx
  have stepf (n) : EqOn (f (n+1)) (f n) (K n) := by
    intro x hx
    change ∑ _ ∈ _, _ = _
    rw [Finset.sum_range_succ, bz n hx, Pi.zero_apply, add_zero]
  obtain ⟨e, ec, eq⟩ := glue mono cover f cd stepf
  refine ⟨K, e, image_empty _, mono, cp, ?_, cover, ec, ?_⟩
  · rintro n _ ⟨x, _, rfl⟩
    exact x.property
  · intro n x hx xn
    obtain ⟨m, hm⟩ := cover x hx
    rw [eq (max n m) (mono (le_max_right ..) (mem_of_mem_nhds hm))]
    calc
      _ = ∑ _ ∈ Finset.range n, (1 : ℝ) := by simp
      _ = f n x := Finset.sum_congr rfl fun i hi => (bo i (fun h' => xn
        (mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) (interior_subset h')))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left ..)) (fun i _ _ => (br i x).1)

variable {D Z : Set M}

def clear (g : Lor M) (U : Set M) (L : Set (M → ℝ)) (f : M → ℝ) : Set M :=
  {x | x ∈ U ∧ ∀ l ∈ L, g.TemporalAt (l + f) x}

structure Stage (m : ℕ∞ω) (g : Lor M) (U S : Set M) (L : Set (M → ℝ)) (D : Set M)
    (f : M → ℝ) : Prop where
  cd : Smooth m U f
  zero : ∀ x ∈ S, f x = 0
  good : D ⊆ clear g U L f

variable [PathTheory]

/-- One repair pass: defects on D can be fixed if all boostable. -/
lemma improve (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (hD : IsCompact D) (hd : D ⊆ U) (zs : S ⊆ Z)
    {L : Set (M → ℝ)} (hL : L.Finite) (hL' : ∀ l ∈ L, Smooth m U l)
    {f} (fc : Smooth m U f) (fz : ∀ x ∈ S, f x = 0)
    (can : D \ clear g U L f ⊆ bright m g U D Z) :
    ∃ F, Stage m g U S L D F ∧ EqOn F f Z := by
  have oo : IsOpen (clear g U L f) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, h'⟩
    exact (h.isOpen.eventually_mem hx).and ((eventually_all_finite hL).mpr
      fun _ hl => t_near (h' _ hl) h hx)
  obtain ⟨b, hb, ht⟩ := bright_collect h (hD.diff oo) sdiff_subset can
  have ev : ∀ᶠ r : ℝ in atTop, ∀ l ∈ L, g.TemporalOn (l + f + r • b) (D \ clear g U L f) :=
    (eventually_all_finite hL).mpr fun l hl =>
      amplify hm.1 (fun _ hx => (hL' l hl _ hx).add (fc _ hx)) ht (hD.diff oo) h (sdiff_subset.trans hd)
  obtain ⟨r, hr, pos⟩ := (ev.and (eventually_gt_atTop 0)).exists
  have c := hb.scale pos
  have e : EqOn (f + r • b) f Z := by
    intro x hx; rw [Pi.add_apply, c.zero _ hx, add_zero]
  refine ⟨f + r • b, ⟨fun _ hx => (fc _ hx).add (c.cd _ hx),
    fun _ hx => (e (zs hx)).trans (fz _ hx), ?_⟩, e⟩
  intro x hx
  refine ⟨hd hx, fun l hl => ?_⟩
  rw [← add_assoc]
  by_cases h' : x ∈ clear g U L f
  · exact t_add (h'.2 l hl) (c.weak _ hx)
  · exact hr l hl x ⟨hx, h'⟩

lemma bright_germ (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (s : Piece g U S m)
    (hx : x ∈ S) (hZ : ∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ S) :
    x ∈ bright m g U (D ∩ Z) Z := by
  obtain ⟨t, xt, tg⟩ := s.germ x hx
  obtain ⟨b, bc, br, bx, bs, _⟩ :=
    M.exists_bump (hZ.and (tg.and (t_near xt h (s.subset hx))))
  let f y := b y * t y
  have off {y} (hy : y ∉ tsupport b) : f =ᶠ[𝓝 y] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hy).mono fun _ hz => by
      dsimp only [f]; rw [hz]; exact zero_mul _
  refine ⟨s.subset hx, f, ⟨?_, ?_, ?_⟩,
    t_congr xt (bx.mono fun _ hz => (congrArg (· * _) hz).trans (one_mul _))⟩
  · intro y hy
    by_cases yb : y ∈ tsupport b
    · exact ((smooth_best h bc y hy).of_le hm.2).mul (bs yb).2.1.1
    · exact cdAt_const.congr_of_eventuallyEq (off yb)
  · intro y hy
    by_cases yb : y ∈ tsupport b
    · dsimp only [f]; rw [(bs yb).2.1.2 ((bs yb).1 hy), mul_zero]
    · exact (off yb).eq_of_nhds
  · intro y hy
    by_cases yb : y ∈ tsupport b
    · obtain ⟨ys, ⟨_, tz⟩, tt⟩ := bs yb
      have bb := bc.cd_one y
      refine ⟨bb.mul tt.cdAt, fun v hv => ?_⟩
      dsimp only [f]
      rw [((bb.hasJacAt le_rfl).mul (tt.cdAt.hasJacAt le_rfl)).jac, tz (ys hy.2),
        zero_smul, add_zero, Matrix.smul_mulVec]
      exact mul_nonneg (br y).1 (tt.wTimeAt.nonneg _ hv)
    · exact w_congr w_zero (off yb)

def widen (g : Lor M) (U S K : Set M) : Set M :=
  K ∪ (g.future U K ∩ S) ∪ (g.past U K ∩ S)

def hull (g : Lor M) (U S K : Set M) : Set M :=
  g.future U (widen g U S K) ∩ g.past U (widen g U S K)

omit [PathTheory] in
lemma hull_mono : Monotone (hull g U S) := by
  intro K L h
  have m : widen g U S K ⊆ widen g U S L :=
    union_subset_union (union_subset_union h (inter_subset_inter (future_mono h) subset_rfl))
      (inter_subset_inter (past_mono h) subset_rfl)
  exact inter_subset_inter (future_mono m) (past_mono m)

omit [PathTheory] in
lemma hull_props (gh : g.GH U) (s : Piece g U S m)
    {K : Set M} (hK : IsCompact K) (hk : K ⊆ U) :
    let D := hull g U S K
    IsCompact D ∧ D ⊆ U ∧ K ⊆ D ∧
      g.future U (S ∪ D) ∩ g.past U (S ∪ D) ⊆ S ∪ D := by
  let B := widen g U S K
  have kb : K ⊆ B := subset_union_left.trans subset_union_left
  have b : B ⊆ K ∪ S := union_subset
    (union_subset subset_union_left (inter_subset_right.trans subset_union_right))
    (inter_subset_right.trans subset_union_right)
  have bu : B ⊆ U := b.trans (union_subset hk s.subset)
  have cp : IsCompact B := (hK.union (s.future hK hk)).union (s.past hK hk)
  refine ⟨gh.diamond cp bu cp bu, inter_subset_left.trans future_subset,
    kb.trans (subset_inter (subset_future bu) (subset_past bu)), ?_⟩
  rintro x ⟨⟨y, ys|yd, yx⟩, z, zs|zd, xz⟩
  · exact .inl ((s.acausal ys zs yx xz) ▸ ys)
  · have p := xz.mem_past zd.2
    obtain ⟨u, ub, yu⟩ := yx.mem_past p
    have yb : y ∈ B := by
      rcases b ub with uk|us
      · exact .inr ⟨⟨_, uk, yu⟩, ys⟩
      · exact (s.acausal.eq ys us yu).symm ▸ ub
    exact .inr ⟨⟨_, yb, yx⟩, p⟩
  · have f := yx.mem_future yd.1
    obtain ⟨u, ub, uz⟩ := xz.mem_future f
    have zb : z ∈ B := by
      rcases b ub with uk|us
      · exact .inl (.inr ⟨⟨_, uk, uz⟩, zs⟩)
      · exact (s.acausal.eq us zs uz) ▸ ub
    exact .inr ⟨f, _, zb, xz⟩
  · exact .inr ⟨yx.mem_future yd.1, xz.mem_past zd.2⟩

variable [NormalAPI] [GeoAPI] [LimitAPI]

lemma extend (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (gh : g.GH U) (s : Piece g U S m)
    {L : Set (M → ℝ)} (hL : L.Finite) (hL' : ∀ l ∈ L, Smooth m U l)
    {D₀ : Set M} (h₀ : IsCompact D₀)
    (cv : g.future U (S ∪ D₀) ∩ g.past U (S ∪ D₀) ⊆ S ∪ D₀)
    {f} (hf : Stage m g U S L D₀ f)
    (hD : IsCompact D) (hd : D ⊆ U) :
    ∃ F, Stage m g U S L D F ∧ EqOn F f D₀ := by
  let Z := S ∪ D₀
  have oz : IsOpen (U \ Z) := by
    simpa only [Z, ← sdiff_sdiff] using s.isOpen.sdiff h₀.isClosed
  have sz : S ⊆ Z := subset_union_left
  have cp : IsCompact (D ∩ Z) := by
    have e : D ∩ Z = D \ (U \ Z) := by ext x; specialize hd (a := x); simp; tauto
    rw [e]
    exact hD.diff oz
  have b : (D ∩ Z) \ clear g U L f ⊆ bright m g U (D ∩ Z) Z := by
    rintro x ⟨⟨_, xz⟩, xb⟩
    have xn : x ∉ D₀ := mt (@hf.good x) xb
    exact bright_germ hm h s (xz.resolve_right xn) ((h₀.isClosed.isOpen_compl.eventually_mem xn).mono
      fun _ yn yz => yz.resolve_right yn)
  obtain ⟨f₁, h₁, e₁⟩ :=
    improve hm h cp (inter_subset_left.trans hd) sz hL hL' hf.cd hf.zero b
  have b' : D \ clear g U L f₁ ⊆ bright m g U D Z := fun _ x => by
    obtain ⟨xu, f, hf, t⟩ := bright_out h gh hD hd oz cv x.1 (fun z => x.2 (h₁.good ⟨x.1, z⟩))
    exact ⟨xu, f, ⟨fun _ hx => (hf.cd _ hx).of_le hm.2, hf.zero, hf.weak⟩, t⟩
  obtain ⟨F, h₂, e₂⟩ := improve hm h hD hd sz hL hL' h₁.cd h₁.zero b'
  exact ⟨_, h₂, (e₂.trans e₁).mono subset_union_right⟩

lemma all_stages (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (gh : g.GH U) (s : Piece g U S m)
    {L : Set (M → ℝ)} (hL : L.Finite) (hL' : ∀ l ∈ L, Smooth m U l)
    (a : Exhaust M U) :
    ∃ f, Stage m g U S L U f := by
  let E n := hull g U S (a.K n)
  have props (n) := hull_props gh s (a.compact n) (a.sub n)
  let T n := {f // Stage m g U S L (E n) f}
  let z : T 0 := ⟨0, ⟨fun _ _ => cdAt_const, fun _ _ => rfl, by
    simp [E, a.bot, hull, widen, Lor.future, Lor.past]⟩⟩
  have next (n) (f : T n) : ∃ F : T (n+1), EqOn F.val f.val (E n) := by
    obtain ⟨F, hF, e⟩ := extend hm h gh s hL hL' (props n).1 (props n).2.2.2 f.property
      (props (n+1)).1 (props (n+1)).2.1
    exact ⟨⟨F, hF⟩, e⟩
  choose succ hs using next
  let t : ∀ n, T n := Nat.rec z succ
  have cover (x) (hx : x ∈ U) : ∃ n, E n ∈ 𝓝 x := by
    obtain ⟨n, hn⟩ := a.cover x hx
    exact ⟨n, mem_of_superset hn (props n).2.2.1⟩
  obtain ⟨f, fc, eq⟩ := glue (K := E) (hull_mono.comp a.mono) cover
    (fun n => (t n).val) (fun n => (t n).property.cd) (fun n => hs n (t n))
  refine ⟨_, fc, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := cover x (s.subset hx)
    exact (eq n (mem_of_mem_nhds hn)).trans ((t n).property.zero x hx)
  · intro x hx
    obtain ⟨n, hn⟩ := cover x hx
    exact ⟨hx, fun _ hl => t_congr (((t n).property.good (mem_of_mem_nhds hn)).2 _ hl)
      (EventuallyEq.rfl.add ((eq n).eventuallyEq_of_mem hn))⟩

/-- Temporal function with compact reachability bounds. -/
public structure Clock (m : ℕ∞ω) (g : Lor M) (U : Set M) where
  t : M → ℝ
  cd : ∀ x ∈ U, CdAt M line m t x
  temporal : g.TemporalOn t U
  bounded (x : M) (d : ℝ) : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ y,
    (g.Causal U x y ∨ g.Causal U y x) → |t y - t x| ≤ d → y ∈ K

public lemma clock (hm : m ∈ Icc 1 ∞) (h : g.Regular ∞ U) (gh : g.GH U) (s : Piece g U S m) :
    ∃ c : Clock m g U, ∀ x ∈ S, c.t x = 0 := by
  obtain ⟨a⟩ := exhaust h
  let L : Set (M → ℝ) := {0, a.e, -a.e}
  have cd : ∀ l ∈ L, Smooth m U l := by
    rintro l (rfl|rfl|hn) x hx
    · exact cdAt_const
    · exact (a.smooth _ hx).of_le hm.2
    · rw [mem_singleton_iff.mp hn]
      exact (a.smooth _ hx).neg.of_le hm.2
  obtain ⟨f, F⟩ := all_stages hm h gh s (by simp [L]) cd a
  have tmp (l) (hl : l ∈ L) : g.TemporalOn (l + f) U :=
    fun _ hx => (F.good hx).2 _ hl
  refine ⟨⟨_, F.cd, by simpa only [zero_add] using tmp 0 (.inl rfl), ?_⟩, F.zero⟩
  intro x d
  obtain ⟨n, n'⟩ := exists_nat_gt (a.e x + d)
  refine ⟨_, a.compact n, a.sub n, ?_⟩
  rintro y (p|p) dy
  · by_contra hy
    have m := p.temporal_le (tmp (-a.e) (by simp [L]))
    simp only [Pi.add_apply, Pi.neg_apply] at m
    linarith only [n', m, (abs_le.mp dy).2, a.grow n _ p.right_mem hy]
  · by_contra hy
    have m := p.temporal_le (tmp a.e (by simp [L]))
    simp only [Pi.add_apply] at m
    linarith only [n', m, (abs_le.mp dy).1, a.grow n _ p.left_mem hy]

omit [NormalAPI] [GeoAPI] in
public lemma Clock.cauchy (c : Clock m g U) (h : g.Regular ∞ U) (gh : g.GH U) (r : ℝ) :
    g.Cauchy U {x | x ∈ U ∧ c.t x = r} := by
  refine ⟨fun _ hx => hx.1, fun x hx y hy z xz zy => ?_, fun p hp => ?_⟩
  · by_contra ne
    exact ((xz.temporal_lt h.toGoodOn c.temporal ne).trans_le
      (zy.temporal_le c.temporal)).ne (hx.2.trans hy.2.symm)
  let d := |r - c.t (p 0)|
  obtain ⟨K, cp, sub, bound⟩ := c.bounded (p 0) d
  obtain ⟨t, t0, pt, nt⟩ := ((eventually_ge_atTop 0).and ((hp.ray.escapes gh.strong cp sub).and
    (hp.reverse.ray.escapes gh.reverse.strong cp sub))).exists
  have q := hp.causal t0
  have l := hp.causal (neg_nonpos.mpr t0)
  have lo' := not_le.mp (mt (bound _ (.inr l)) nt)
  have hi := not_le.mp (mt (bound _ (.inl q)) pt)
  rw [abs_of_nonpos (sub_nonpos.mpr (l.temporal_le c.temporal))] at lo'
  rw [abs_of_nonneg (sub_nonneg.mpr (q.temporal_le c.temporal))] at hi
  have rg : r ∈ Icc (c.t (p (-t))) (c.t (p t)) := by
    constructor
    · linarith only [lo', show -(r - c.t (p 0)) ≤ d from neg_le_abs _]
    · linarith only [hi, show r - c.t (p 0) ≤ d from le_abs_self _]
  have cont : Continuous (c.t ∘ p) :=
    continuous_iff_continuousAt.mpr fun u =>
      (c.cd _ (hp.mem u)).continuousAt.comp hp.continuous.continuousAt
  obtain ⟨u, _, e⟩ := intermediate_value_Icc
    ((neg_nonpos.mpr t0).trans t0) cont.continuousOn rg
  exact ⟨u, hp.mem u, e⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.Temp
