module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Compactness.Paracompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Smooth slices and compact sections
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false

noncomputable section
open SmoothBranching

/-!
## Temporal bumps covering compact sets

One of two steps in a direct construction of smooth spacelike Cauchy hypersurfaces arbitrarily
late in any smooth spacetime with a Cauchy set. We construct temporal bump functions in the
closed future of the given set. To cover arbitrary compact sets we combine convex normal
neighborhoods with a causally minimal counterexample argument.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} {g : Lor M} {U S K : Set M}

/-! ## Causal order -/

lemma has_max (gh : g.GH U) (kc : IsCompact K) (ku : K ⊆ U) (ne : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, g.Causal U x y → x = y := by
  have := ne.to_subtype
  let r := fun x y : K => g.Causal U x y
  refine (exists_maximal_of_nonempty_chains_bounded (r := r) ?_
    (fun a b => Lor.Causal.trans a b)).elim fun x hx =>
    ⟨x, x.2, fun y hy c => gh.strong.antisymm c (hx ⟨y, hy⟩ c)⟩
  intro s hs sn
  have : Std.Refl r := ⟨fun x => .refl (ku x.2)⟩
  have := sn.to_subtype
  let t (i : s) := g.future U {i.val.val} ∩ K
  have tc i : IsCompact (t i) :=
    gh.isCompact_future_inter isCompact_singleton (singleton_subset_iff.mpr (ku i.val.2)) kc ku
  have tn i : (t i).Nonempty :=
    ⟨_, Lor.mem_future_singleton.mpr (.refl (ku i.val.2)), i.val.2⟩
  have td : Directed (· ⊇ ·) t := by
    have d (i j : s) (h : g.Causal U i.val j.val) : t i ⊇ t j :=
      fun _ h' => ⟨Lor.mem_future_singleton.mpr
        (h.trans (Lor.mem_future_singleton.mp h'.1)), h'.2⟩
    intro i j
    rcases hs.total i.2 j.2 with h | h
    · exact ⟨j, d i j h, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, d j i h⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t td tn tc fun i => (tc i).isClosed
  rw [mem_iInter] at hz
  exact ⟨⟨z, (hz (Classical.ofNonempty)).2⟩, fun a ha => Lor.mem_future_singleton.mp (hz ⟨a, ha⟩).1⟩

namespace Star

/-! ## Temporal bumps -/

variable {x y : M} {f k : M → ℝ}

/-- Smooth, causally nondecreasing, strictly temporal at intermediate values. -/
structure At (g : Lor M) (f : M → ℝ) (x : M) : Prop where
  mem : f x ∈ Icc 0 1
  cd : CdAt M line ∞ f x
  test : ∀ v, g.causal x v →
    0 ≤ (jac M line f x *ᵥ v) 0 ∧ (f x ∈ Ioo 0 1 → v ≠ 0 → 0 < (jac M line f x *ᵥ v) 0)

lemma one : At g (fun _ => 1) x :=
  ⟨right_mem_Icc.mpr zero_le_one, cdAt_const, fun _ _ => by
    rw [jac_const, Matrix.zero_mulVec]
    exact ⟨le_rfl, fun h => (lt_irrefl _ h.2).elim⟩⟩

lemma At.congr (hf : At g f x) (eq : k =ᶠ[𝓝 x] f) : At g k x :=
  ⟨eq.self_of_nhds.symm ▸ hf.mem, hf.cd.congr_of_eventuallyEq eq, fun v hv => by
    rw [jac_congr eq, eq.self_of_nhds]
    exact hf.test v hv⟩

private lemma test_mul {a b a' b' : ℝ} {P : Prop} (an : a ∈ Icc 0 1) (bn : b ∈ Icc 0 1)
    (ha : 0 ≤ a' ∧ (a ∈ Ioo 0 1 → P → 0 < a')) (hb : 0 ≤ b' ∧ (b ∈ Ioo 0 1 → P → 0 < b')) :
    0 ≤ a * b' + b * a' ∧ (a * b ∈ Ioo 0 1 → P → 0 < a * b' + b * a') := by
  have ax := mul_nonneg an.1 hb.1
  have bx := mul_nonneg bn.1 ha.1
  refine ⟨add_nonneg ax bx, fun h hp => ?_⟩
  rcases lt_or_eq_of_le an.2 with h' | rfl
  · exact add_pos_of_nonneg_of_pos ax (mul_pos (pos_of_mul_pos_right h.1 an.1)
      (ha.2 ⟨pos_of_mul_pos_left h.1 bn.1, h'⟩ hp))
  · rw [one_mul] at h ⊢
    exact add_pos_of_pos_of_nonneg (hb.2 h hp) bx

lemma At.mul (hf : At g f x) (hk : At g k x) : At g (fun y => f y * k y) x := by
  refine ⟨⟨mul_nonneg hf.mem.1 hk.mem.1,
    (mul_le_of_le_one_left hk.mem.1 hf.mem.2).trans hk.mem.2⟩, hf.cd.mul hk.cd, fun v hv => ?_⟩
  have h : 1 ≤ (∞ : ℕ∞ω) := WithTop.one_le_coe.mpr le_top
  rw [((hf.cd.hasJacAt h).mul (hk.cd.hasJacAt h)).jac,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  exact test_mul hf.mem hk.mem (hf.test v hv) (hk.test v hv)

private lemma zero : At g (fun _ => 0) x :=
  ⟨left_mem_Icc.mpr zero_le_one, cdAt_const, fun _ _ => by
    rw [jac_const, Matrix.zero_mulVec]
    exact ⟨le_rfl, fun h => (lt_irrefl _ h.1).elim⟩⟩

variable {R W A : Set M}

structure Bump (g : Lor M) (R W : Set M) (f : M → ℝ) : Prop where
  reg : ∀ x ∈ R, At g f x
  supp : ∃ K ⊆ W, IsCompact K ∧ ∀ x ∉ K, f x = 1

def zeroSet (f : M → ℝ) := interior {x | f x = 0}

private lemma zero_mul_subset : zeroSet f ∪ zeroSet k ⊆ zeroSet (fun z => f z * k z) :=
  union_subset
    (interior_mono (fun _ hz => mul_eq_zero_of_left hz _))
    (interior_mono (fun _ hz => mul_eq_zero_of_right _ hz))

private lemma Bump.extend (hf : Bump g R W f) (ks : ∃ K ⊆ W, IsCompact K ∧ ∀ x ∉ K, k x = 1)
    (hk : ∀ x ∈ R, x ∉ zeroSet f → At g k x) :
    Bump g R W (fun z => f z * k z) := by
  constructor
  · intro x hx
    by_cases h : x ∈ zeroSet f
    · exact zero.congr <| mem_interior_iff_mem_nhds.mp (zero_mul_subset (.inl h))
    · exact (hf.reg x hx).mul (hk x hx h)
  · obtain ⟨A, aw, ac, ha⟩ := hf.supp
    obtain ⟨B, bw, bc, hb⟩ := ks
    refine ⟨_, union_subset aw bw, ac.union bc, fun z hz => ?_⟩
    rw [ha z (fun h => hz (.inl h)), one_mul]
    exact hb z (fun h => hz (.inr h))

def ready (g : Lor M) (R W : Set M) :=
  ⋃ f, ⋃ (_ : Bump g R W f), zeroSet f

private lemma open_ready : IsOpen (ready g R W) :=
  isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_interior))

private lemma cover (hc : IsCompact A) (ha : A ⊆ ready g R W) :
    ∃ f, Bump g R W f ∧ A ⊆ zeroSet f := by
  apply hc.induction_on (p := fun K => ∃ f, Bump g R W f ∧ K ⊆ zeroSet f)
  · exact ⟨_, ⟨fun _ _ => one, ∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩,
      empty_subset _⟩
  · rintro _ _ h ⟨_, hf, h'⟩
    exact ⟨_, hf, h.trans h'⟩
  · rintro _ _ ⟨_, hf, h⟩ ⟨_, hk, h'⟩
    exact ⟨_, hf.extend hk.supp (fun z hz _ => hk.reg z hz),
      (union_subset_union h h').trans zero_mul_subset⟩
  · intro x hx
    obtain ⟨f, hf, h⟩ := mem_iUnion₂.mp (ha hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds h), f, hf, Subset.rfl⟩

/-! ## Profile for use on the world function -/

section
open Real (smoothTransition)

private lemma glue {t : ℝ} (ht : 0 < t) : ∃ d > 0, HasDerivAt expNegInvGlue d t := by
  refine ⟨_, ?_, (hasDerivAt_inv ht.ne').neg.exp.congr_of_eventuallyEq ?_⟩
  · rw [neg_neg]
    exact mul_pos (Real.exp_pos _) (inv_pos.mpr (sq_pos_of_pos ht))
  · exact (eventually_gt_nhds ht).mono fun _ h => ite_eq_right (not_le.mpr h)

private lemma trans_pos {t : ℝ} (h : smoothTransition t ∈ Ioo 0 1) :
    0 < deriv smoothTransition t := by
  have t0 := lt_of_not_ge (fun hn => h.1.ne (Real.smoothTransition.zero_of_nonpos hn).symm)
  have t1 := sub_pos.mpr (lt_of_not_ge
    (fun hn => h.2.ne (Real.smoothTransition.one_of_one_le hn)))
  obtain ⟨a, ap, ha⟩ := glue t0
  obtain ⟨b, bp, hb⟩ := glue t1
  have hb' : HasDerivAt (fun x => expNegInvGlue (1 - x)) (b * -1) t :=
    HasDerivAt.comp (h := fun x => 1 - x) t hb ((hasDerivAt_id' t).const_sub _)
  have den := Real.smoothTransition.pos_denom t
  have hd : HasDerivAt smoothTransition _ t :=
    ha.fun_div (ha.fun_add hb') den.ne'
  rw [hd.deriv]
  refine div_pos (sub_pos.mpr ?_) (sq_pos_of_pos den)
  rw [mul_neg_one, mul_comm a]
  exact lt_trans (mul_lt_mul_of_pos_left (add_lt_of_neg_right _ (neg_neg_of_pos bp))
    (expNegInvGlue.pos_of_pos t0)) (mul_lt_mul_of_pos_right
      (lt_add_of_pos_right _ (expNegInvGlue.pos_of_pos t1)) ap)

private lemma jac_line (p : ℝ → ℝ) (t : ℝ) (v : V 1) :
    (jac line line p t *ᵥ v) 0 = v 0 * deriv p t := by
  have h := (linCL_apply line line (jac line line p t) ((linChart line).symm v)).symm
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  refine Eq.trans h ?_
  rw [jac_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply]
  exact fderiv_eq_smul_deriv (f := p) (v 0)

/-- Profile with transition contained in a strictly negative interval. -/
private lemma profile {w : ℝ} (hw : w < 0) :
    ∃ p : ℝ → ℝ, (∀ᶠ t in 𝓝 w, p t = 0) ∧
      (∀ t, 0 ≤ t → ∀ᶠ u in 𝓝 t, p u = 1) ∧
      ∀ (f : M → ℝ) x, CdAt M line ∞ f x → g.TemporalAt f x → At g (p ∘ f) x := by
  obtain ⟨a, wa, a0⟩ := exists_between hw
  obtain ⟨b, ab, b0⟩ := exists_between a0
  have ba := sub_pos.mpr ab
  let q := fun t => (t - a) / (b - a)
  let p := smoothTransition ∘ q
  refine ⟨p, (eventually_lt_nhds wa).mono ?_, fun t ht =>
    (eventually_gt_nhds (lt_of_lt_of_le b0 ht)).mono ?_, ?_⟩
  · exact fun _ h => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) ba.le)
  · exact fun _ h => Real.smoothTransition.one_of_one_le
      ((one_le_div ba).mpr (sub_le_sub_right h.le _))
  have cp (t) : CdAt line line ∞ p t :=
    (cdAt_iff_contDiffAt line line).mpr (Real.smoothTransition.contDiffAt.comp t
      ((contDiffAt_id.sub contDiffAt_const).div_const _))
  intro f x cf tf
  refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    (cp _).comp x cf, fun v hv => ?_⟩
  have h : 1 ≤ (∞ : ℕ∞ω) := WithTop.one_le_coe.mpr le_top
  have qs : DifferentiableAt ℝ smoothTransition (q (f x)) :=
    Real.smoothTransition.contDiffAt.differentiableAt (zero_lt_one.trans_le h).ne'
  have dp : deriv p (f x) = deriv smoothTransition (q (f x)) * (1 / (b - a)) :=
    (qs.hasDerivAt.comp (h := q) _ (((hasDerivAt_id' _).sub_const _).div_const _)).deriv
  rw [jac_comp x ((cp _).of_le h) tf.cdAt, ← Matrix.mulVec_mulVec, jac_line, dp]
  exact ⟨mul_nonneg (tf.wTimeAt.nonneg v hv)
      (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (one_div_pos.mpr ba).le),
    fun hx vn => mul_pos (tf.pos v hv vn) (mul_pos (trans_pos hx) (one_div_pos.mpr ba))⟩

end

/-! ## Overcoming local obstruction

If a bump already covers the relevant part of the rim of a small neighborhood, we can
multiply in an extra local bump, which by itself can be discontinuous on the rim.
-/

variable [Lor.PathTheory] [Lor.NormalAPI]

private lemma insert_piece (reg : g.Regular ∞ U) (gh : g.GH U)
    {N : Set M} (hn : g.Normal N) (nu : N ⊆ U)
    (kc : IsCompact K) (kn : K ⊆ N) (kw : K ⊆ W)
    (xk : x ∈ interior K) (xy : g.Chron N x y)
    (restr : ∀ z ∈ K, g.Causal U z y → g.Causal N z y)
    (hf : Bump g R W f)
    (rim : ∀ z ∈ frontier K, z ∈ R → g.Causal U z y → z ∈ zeroSet f) :
    x ∈ ready g R W := by
  classical
  let w z := g.world N z y
  have smooth : g.Regular (∞ + 1) N := by
    simpa using reg.mono hn.isOpen nu
  have wc {z} (hz : z ∈ N) : CdAt M line ∞ w z :=
    hn.world_smooth smooth (WithTop.one_le_coe.mpr le_top) le_rfl hz xy.right_mem
  have neg : w x < 0 := (hn.world_neg_iff (xy.causal hn.toGoodOn)).mpr xy
  obtain ⟨p, pw, pn, pt⟩ := profile (g := g) neg
  let k z := if z ∈ K ∧ g.Chron N z y then p (w z) else 1
  have off z (h : z ∉ K) : k z = 1 := ite_eq_right (fun e => h e.1)
  have on {z} (h : z ∈ interior K) (c : g.Chron N z y) : k =ᶠ[𝓝 z] p ∘ w :=
    ((c.eventually_left hn.toGoodOn hn.isOpen).and (mem_interior_iff_mem_nhds.mp h)).mono
      fun _ e => ite_eq_left ⟨e.2, e.1⟩
  have x0 : x ∈ zeroSet k := mem_interior_iff_mem_nhds.mpr <|
    (on xk xy).trans ((wc xy.left_mem).continuousAt.eventually pw)
  refine mem_iUnion₂.mpr ⟨_, hf.extend ⟨_, kw, kc, off⟩ ?_, zero_mul_subset (.inr x0)⟩
  intro z zr zf
  by_cases zk : z ∈ K
  swap
  · exact one.congr ((show ∀ᶠ v in 𝓝 z, v ∉ K from kc.isClosed.isOpen_compl.mem_nhds zk).mono off)
  by_cases zy : g.Causal U z y
  swap
  · exact one.congr ((tendsto_id.prodMk_nhds tendsto_const_nhds |>.eventually <|
      gh.eventually_not_causal (nu (kn zk)) (nu xy.right_mem) zy).mono
        fun _ h => ite_eq_right (fun e => h ((e.2.causal hn.toGoodOn).mono nu)))
  have zi : z ∈ interior K := by
    by_contra h
    exact zf (rim z ⟨subset_closure zk, h⟩ zr zy)
  by_cases c : g.Chron N z y
  · exact (pt w z (wc (kn zk)) (hn.world_temporal c)).congr (on zi c)
  · have hz : 0 ≤ w z := not_lt.mp (mt (hn.world_neg_iff (restr z zk zy)).mp c)
    exact one.congr (((wc (kn zk)).continuousAt.eventually (pn _ hz)).mono
      fun _ h => ite_eq_right_iff.mpr (fun _ => h))

variable [Lor.GeoAPI]

private lemma step (reg : g.Regular ∞ U) (gh : g.GH U) (closed : U ∩ closure R ⊆ R)
    (xu : x ∈ U) (wx : W ∈ 𝓝 x)
    (ih : ∀ z ∈ R, z ≠ x → g.Causal U z x → z ∈ ready g R W) :
    x ∈ ready g R W := by
  have reg₂ : g.Regular 2 U := reg.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨N, hn, xn, nsub⟩ := reg₂.exists_normal xu wx
  obtain ⟨B, bn, br⟩ := gh.strong xu N (hn.isOpen.mem_nhds xn)
  obtain ⟨K, kc, xk, ks⟩ := exists_compact_subset (hn.isOpen.inter isOpen_interior)
    ⟨xn, mem_interior_iff_mem_nhds.mpr bn⟩
  have nu : N ⊆ U := fun _ h => (nsub h).1
  have kn : K ⊆ N := fun _ h => (ks h).1
  -- Choose endpoint not causally reachable from any remaining bad rim point.
  let A := frontier K ∩ closure R
  have fk : frontier K ⊆ K := kc.isClosed.frontier_subset
  have au : A ⊆ U := fun _ h => nu (kn (fk h.1))
  have ac : IsCompact A :=
    (kc.of_isClosed_subset isClosed_frontier fk).inter_right isClosed_closure
  let D := g.future U (A \ ready g R W)
  have xd : x ∉ closure D := by
    intro h
    obtain ⟨z, ⟨za, zbad⟩, zx⟩ := gh.relClosed_future (ac.diff open_ready)
      (sdiff_subset.trans au) ⟨xu, h⟩
    exact zbad (ih z (closed ⟨au za, za.2⟩) (fun e => za.1.2 (e.symm ▸ xk)) zx)
  obtain ⟨y, xy, yb, yd⟩ := ((hn.toGoodOn.frequent_chron (hn.isOpen.mem_nhds xn)).1.and_eventually
    (show ∀ᶠ y in 𝓝 x, y ∈ B ∧ y ∉ closure D from
      inter_mem bn (isClosed_closure.isOpen_compl.mem_nhds xd))).exists
  have sub : (g.past U {y} ∩ A) ⊆ ready g R W := by
    rintro z ⟨zy, za⟩
    by_contra bad
    exact yd (subset_closure ⟨z, ⟨za, bad⟩, Lor.mem_past_singleton.mp zy⟩)
  obtain ⟨f, hf, h⟩ := cover (gh.isCompact_past_inter isCompact_singleton
    (singleton_subset_iff.mpr (nu xy.right_mem)) ac au) sub
  refine insert_piece reg gh hn nu kc kn (fun _ h => (nsub (kn h)).2) xk xy
    (fun z zk zy => ?_) hf (fun z zf zr zy =>
      h ⟨Lor.mem_past_singleton.mpr zy, zf, subset_closure zr⟩)
  exact zy.restrict (br (interior_subset (ks zk).2) yb)

/-- A temporal bump function on the future of a Cauchy set, covering a given compactum
and differing from the constant one only on some compact subset of W.
We can prescribe W as any neighborhood of the truncated past of the compactum. -/
lemma exists_bump [Lor.LimitAPI] (reg : g.Regular ∞ U) (c : g.Cauchy U S)
    (kc : IsCompact K) (ku : K ⊆ U)
    (sub : g.past U K ∩ g.future U S ⊆ interior W) :
    ∃ f, Bump g (g.future U S) W f ∧ ∀ x ∈ K ∩ g.future U S, f x = 0 := by
  have good := reg.toGoodOn
  have op := reg.isOpen
  have gh := c.gh good op
  let D := g.past U K ∩ g.future U S
  have dc : IsCompact D := c.isCompact_past_inter_future good op kc ku
  have du : D ⊆ U := inter_subset_left.trans Lor.past_subset
  have closed : U ∩ closure (g.future U S) ⊆ g.future U S := by
    rw [c.future_eq_diff good op]
    exact inter_subset_inter_right _ (closure_minimal (fun _ h => h.2)
      (good.isOpen_chronPast op).isClosed_compl)
  have all : D ⊆ ready g (g.future U S) W := by
    intro y yd
    by_contra ybad
    obtain ⟨x, ⟨xd, xbad⟩, min⟩ := has_max gh.reverse (dc.diff open_ready)
      (sdiff_subset.trans du) ⟨y, yd, ybad⟩
    refine xbad (step reg gh closed (du xd) (mem_interior_iff_mem_nhds.mp (sub xd)) ?_)
    intro z zr ne zx
    by_contra zbad
    exact ne (min z ⟨⟨zx.mem_past xd.1, zr⟩, zbad⟩ zx.reverse).symm
  obtain ⟨f, hf, h⟩ := cover dc all
  exact ⟨f, hf, fun _ hx => interior_subset (s := {x | f x = 0})
    (h ⟨Lor.subset_past ku hx.1, hx.2⟩)⟩

end Star

end

/-!
## Smooth spacelike Cauchy hypersurfaces arbitrarily late

In any smooth spacetime admitting a Cauchy set; here for use in the area results.
We cover the original Cauchy set and a given compact set in its future with temporal bump
functions from Star, and take a level of their locally finite product.
-/

section
open Set Filter
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} {g : Lor M} {U S K : Set M} {x y z : M} {h : M → ℝ}

namespace Star

/-! ## Locally finite cover -/

private lemma cover_refinement (op : IsOpen U) :
    ∃ v w : U → Set M,
      (∀ i, IsCompact (v i) ∧ v i ⊆ interior (w i) ∧ w i ⊆ U) ∧ U ⊆ ⋃ i, v i ∧
      ∀ x ∈ U, ∃ t : Finset U, ∀ᶠ z in 𝓝 x, ∀ i ∉ t, z ∉ w i := by
  have := op.locallyCompactSpace
  choose k kc ki using (fun x : U => exists_compact_mem_nhds x)
  obtain ⟨w, wo, wa, wf, wk⟩ := precise_refinement (fun i => interior (k i))
    (fun _ => isOpen_interior) (eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (ki x)⟩)
  obtain ⟨v, va, vc, vw⟩ := exists_iUnion_eq_closed_subset wo wf.point_finite wa
  have o := op.isOpenMap_subtype_val
  refine ⟨fun i => Subtype.val '' v i, fun i => Subtype.val '' w i, fun i => ?_, ?_, ?_⟩
  · have vk := ((vw i).trans (wk i)).trans interior_subset
    exact ⟨((kc i).of_isClosed_subset (vc i) vk).image continuous_subtype_val,
      (image_mono (vw i)).trans (o _ (wo i)).interior_eq.ge,
      image_subset_iff.mpr (fun z _ => z.2)⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show (⟨x, hx⟩ : U) ∈ ⋃ i, v i by rw [va]; trivial)
    exact mem_iUnion.mpr ⟨i, _, hi, rfl⟩
  · intro x hx
    obtain ⟨t, ht, hf⟩ := wf ⟨x, hx⟩
    refine ⟨hf.toFinset, ?_⟩
    filter_upwards [o.image_mem_nhds ht] with z hz
    obtain ⟨a, ha, rfl⟩ := hz
    rintro i hi ⟨b, hb, h⟩
    obtain rfl := Subtype.ext h
    exact hi (hf.mem_toFinset.mpr ⟨_, hb, ha⟩)

/-! ## Sweeps -/

private structure Sweep (g : Lor M) (U S : Set M) (h : M → ℝ) : Prop where
  reg : ∀ x ∈ g.future U S, At g h x
  tail : ∀ p, g.Line U p → ∀ᶠ t in atTop, h (p t) = 1

private lemma Bump.sweep [Lor.LimitAPI] {W : Set M} (bh : Bump g (g.future U S) W h)
    (gh : g.GH U) (su : W ⊆ U) : Sweep g U S h := by
  obtain ⟨K, ks, kc, hk⟩ := bh.supp
  exact ⟨bh.reg, fun _ hp =>
    (hp.ray.escapes gh.strong kc (ks.trans su)).mono fun _ => hk _⟩

private lemma At.oneCd (H : At g h x) : CdAt M line 1 h x :=
  H.cd.of_le (WithTop.one_le_coe.mpr le_top)

private lemma Sweep.mono (H : Sweep g U S h) (c : g.Causal U x y) (hx : x ∈ g.future U S) :
    h x ≤ h y :=
  (c.restrict (fun _ xz _ => xz.mem_future hx)).test_le fun z hz =>
    ⟨(H.reg z hz).oneCd, fun v hv => ((H.reg z hz).test v hv).1⟩

variable {ι : Type} {f : ι → M → ℝ}

private lemma at_prod (hf : ∀ i, At g (f i) x) (s : Finset ι) :
    At g (fun z => ∏ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one (g := g) (x := x))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

private lemma sweep_prod (c : g.Cauchy U S) (hf : ∀ i, Sweep g U S (f i))
    (loc : ∀ x ∈ U, ∃ s : Finset ι, ∀ᶠ z in 𝓝 x, Function.mulSupport (fun i => f i z) ⊆ s) :
    ∃ h, Sweep g U S h ∧ ∀ x ∈ U, (∃ i, f i x = 0) → h x = 0 := by
  refine ⟨fun x => ∏ᶠ i, f i x, ⟨fun x hx => ?_, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := loc x (Lor.future_subset hx)
    exact (at_prod (fun i => (hf i).reg x hx) s).congr
      (hs.mono fun _ => finprod_eq_prod_of_mulSupport_subset _)
  · obtain ⟨a, ha⟩ := c.meets hp
    have ax := Lor.subset_future (g := g) c.subset ha
    obtain ⟨s, hs⟩ := loc (p a) (hp.mem a)
    have ht : ∀ᶠ t in atTop, ∀ i ∈ s, f i (p t) = 1 :=
      (eventually_all_finset s).mpr fun i _ => (hf i).tail p hp
    filter_upwards [eventually_ge_atTop a, ht] with t at' ht
    have cl := hp.causal at'
    refine (finprod_congr fun i => ?_).trans finprod_one
    by_cases h : f i (p a) = 1
    · exact ((hf i).reg _ (cl.mem_future ax)).mem.2.antisymm
        (h.ge.trans ((hf i).mono cl ax))
    · exact ht i (hs.self_of_nhds h)
  · rintro x hx ⟨i, hi⟩
    obtain ⟨s, hs⟩ := loc x hx
    exact finprod_eq_zero _ i hi (s.finite_toSet.subset hs.self_of_nhds)

variable [Lor.PathTheory] [Lor.LimitAPI]

section
variable [Lor.GeoAPI] [Lor.NormalAPI]

private lemma start (reg : g.Regular ∞ U) (c : g.Cauchy U S) :
    ∃ h, Sweep g U S h ∧ ∀ x ∈ S, h x = 0 := by
  have gh := c.gh reg.toGoodOn reg.isOpen
  obtain ⟨v, w, shape, cov, loc⟩ := cover_refinement reg.isOpen
  have make i : ∃ h, Bump g (g.future U S) (w i) h ∧ ∀ x ∈ v i, x ∈ S → h x = 0 := by
    obtain ⟨vc, vw, wu⟩ := shape i
    let A := v i ∩ closure S
    have au : A ⊆ U := inter_subset_left.trans (vw.trans (interior_subset.trans wu))
    have sa : A ⊆ S := fun _ hx => c.relClosed reg.toGoodOn reg.isOpen ⟨au hx, hx.2⟩
    have sub : g.past U A ∩ g.future U S ⊆ interior (w i) := by
      rintro z ⟨⟨x, xa, zx⟩, y, ys, yz⟩
      have yx := c.acausal.eq ys (sa xa) (yz.trans zx)
      exact (yx.symm.trans (c.acausal ys (sa xa) yz zx)) ▸ vw xa.1
    obtain ⟨h, bh, ho⟩ := exists_bump reg c (vc.inter_right isClosed_closure) au sub
    exact ⟨h, bh, fun _ hx xs =>
      ho _ ⟨⟨hx, subset_closure xs⟩, Lor.subset_future c.subset xs⟩⟩
  choose f bf fo using make
  refine (sweep_prod c (fun i => (bf i).sweep gh (shape i).2.2) ?_).imp ?_
  · intro x hx
    obtain ⟨s, hs⟩ := loc x hx
    refine ⟨s, hs.mono fun z hz i hi => ?_⟩
    obtain ⟨K, kw, _, off⟩ := (bf i).supp
    exact of_not_not fun hn => hi (off z (fun h => hz i hn (kw h)))
  · rintro h ⟨bh, ho⟩
    refine ⟨bh, fun x xs => ho x (c.subset xs) ?_⟩
    obtain ⟨i, xi⟩ := mem_iUnion.mp (cov (c.subset xs))
    exact ⟨i, fo i x xi xs⟩

private lemma sweep (reg : g.Regular ∞ U) (c : g.Cauchy U S)
    (ku : K ⊆ U) (kc : IsCompact K) :
    ∃ h, Sweep g U S h ∧ (∀ x ∈ S, h x = 0) ∧ ∀ x ∈ K ∩ g.future U S, h x = 0 := by
  obtain ⟨f, sf, fo⟩ := start reg c
  obtain ⟨b, bb, bo⟩ := exists_bump reg c kc ku
    (inter_subset_right.trans (Lor.future_subset.trans reg.isOpen.interior_eq.ge))
  have sb := bb.sweep (c.gh reg.toGoodOn reg.isOpen) Subset.rfl
  refine ⟨_, ⟨fun _ hx => (sf.reg _ hx).mul (sb.reg _ hx), fun p hp => ?_⟩,
    fun _ hx => mul_eq_zero_of_left (fo _ hx) _, fun _ hx => mul_eq_zero_of_right _ (bo _ hx)⟩
  filter_upwards [sf.tail p hp, sb.tail p hp] with t h h'
  rw [h, one_mul, h']

end

/-! ## Level slice -/

private lemma level (good : g.GoodOn U) (op : IsOpen U) (c : g.Cauchy U S)
    (H : Sweep g U S h) (hs : ∀ x ∈ S, h x = 0) {d : ℝ} (hd : d ∈ Ioo 0 1) :
    Slice g U {x ∈ g.future U S | h x = d} := by
  let T := {x ∈ g.future U S | h x = d}
  have tu : T ⊆ U := fun _ ht => Lor.future_subset ht.1
  have temp : g.TemporalOn h T := by
    rintro x ⟨hx, rfl⟩
    exact ⟨(H.reg x hx).oneCd, fun v hv => ((H.reg x hx).test v hv).2 hd⟩
  have between {x y z} (hx : x ∈ T) (hy : y ∈ T) (xz : g.Causal U x z)
      (zy : g.Causal U z y) : z ∈ T :=
    ⟨xz.mem_future hx.1, ((H.mono zy (xz.mem_future hx.1)).trans hy.2.le).antisymm
      (hx.2.ge.trans (H.mono xz hx.1))⟩
  refine ⟨⟨tu, ?_, ?_⟩, ?_⟩
  · intro x hx y hy z xz zy
    have hz := between hx hy xz zy
    by_contra ne
    exact ((xz.restrict (fun _ => between hx hz)).temporal_lt (good.mono tu) temp ne).ne
      (hx.2.trans hz.2.symm)
  · intro p hp
    obtain ⟨a, ha⟩ := c.meets hp
    obtain ⟨b, ab, hb⟩ := ((eventually_ge_atTop a).and (H.tail p hp)).exists
    have pt {t} (ht : t ∈ Icc a b) : p t ∈ g.future U S :=
      ⟨_, ha, hp.causal ht.1⟩
    have ct : ContinuousOn (fun t => h (p t)) (Icc a b) := fun _ ht =>
      (((H.reg _ (pt ht)).cd.continuousAt).comp hp.continuous.continuousAt).continuousWithinAt
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc ab ct
      (show d ∈ Icc _ _ from ⟨(hs _ ha).le.trans hd.1.le, hd.2.le.trans hb.ge⟩)
    exact ⟨t, pt ht, he⟩
  · intro x hx
    have xf : x ∈ g.chronFuture U S :=
      ((c.future_eq_union good op).subset hx.1).resolve_left fun xs =>
        hd.1.ne ((hs x xs).symm.trans hx.2)
    have tx := temp x hx
    refine ⟨fun y => h y - d, (H.reg x hx.1).cd.sub cdAt_const,
      ⟨tx.cdAt.sub cdAt_const, fun v hv => ?_⟩, ?_⟩
    · rw [((tx.cdAt.hasJacAt le_rfl).sub hasJacAt_const).jac, sub_zero]
      exact tx.pos v hv
    · filter_upwards [(good.isOpen_chronFuture op).mem_nhds xf] with y hy
      exact ⟨fun yt => sub_eq_zero.mpr yt.2,
        fun he => ⟨good.chronFuture_subset_future hy, sub_eq_zero.mp he⟩⟩

end Star

/-- In a smooth spacetime with a Cauchy set there are smooth spacelike Cauchy hypersurfaces
beyond any given compact set. -/
public theorem cofinal [Lor.PathTheory] [Lor.LimitAPI] [Lor.GeoAPI] [Lor.NormalAPI]
    (reg : g.Regular ∞ U) (c : g.Cauchy U S) : Cofinal g U := by
  intro K ku kc
  obtain ⟨h, H, hs, hk⟩ := Star.sweep reg c ku kc
  obtain ⟨d, d0, d1⟩ := exists_between (zero_lt_one' ℝ)
  have sl := Star.level reg.toGoodOn reg.isOpen c H hs ⟨d0, d1⟩
  refine ⟨_, sl, ?_⟩
  intro x xk
  by_contra nx
  obtain ⟨y, ⟨yf, ye⟩, yx⟩ := (sl.cauchy.future_eq_diff reg.toGoodOn reg.isOpen).symm.subset
    ⟨ku xk, nx⟩
  exact d0.not_ge (ye.ge.trans ((H.mono yx yf).trans (hk x ⟨xk, yx.mem_future yf⟩).le))

end

/-!
## Middle horizon area: finiteness

On a smooth spacelike Cauchy slice the horizon section is locally a finite union of Lipschitz
pieces of dimension 2. Localize by support points a short distance forward along generators.
On the slice the world function to each support point gives a regular lower support for the
horizon, with uniform control since we work with support points in a compact set.
-/

open Set Filter
open scoped Topology ContDiff Matrix SmoothBranching.FastInstances

variable {M : Mfd 4} {g : Lor M} {U S E : Set M} {x y z : M}

/-! ## Sign of the world function -/

public lemma world_nonneg [Lor.GeoAPI] [Lor.PathCalc] (hn : g.Normal U)
    (hx : x ∈ U) (hy : y ∈ U) (h : ¬ g.Chron U x y) (h' : ¬ g.Chron U y x) :
    0 ≤ g.world U x y := by
  apply div_nonneg _ (by norm_num)
  by_contra! neg
  let p := g.log U x y
  have l := hn.lives_log hx hy
  rcases (hn.good _ hx).time_or_neg neg with t | t
  · exact h ((hn.exp_log hx hy) ▸ l.chron_exp hn.toRegular t)
  · have lp : g.Lives U p (- -1) := by rw [neg_neg]; exact l
    have lm := hn.toRegular.lives_neg.mpr lp
    have eq : g.pos U (-p) (-1) = y := by
      change (g.flow _ _ _).base = y
      rw [lp.flow_neg hn.toRegular, neg_neg]
      exact hn.exp_log hx hy
    exact h' (eq ▸ lm.chron_past hn.toRegular t (neg_lt_zero.mpr zero_lt_one))

private lemma log_ne [Lor.GeoAPI] (hn : g.Normal U) (hx : x ∈ U) (hy : y ∈ U)
    (ne : x ≠ y) : (g.log U x y).vec ≠ 0 := by
  intro hz
  have a : g.log U x y = g.log U x x := by
    rw [hn.log_self hx]
    exact Tangent.ext rfl hz
  apply ne
  calc
    _ = _ := (hn.exp_log hx hx).symm
    _ = _ := by rw [← a, hn.exp_log hx hy]

/-! ## Secants and projection -/

private lemma partial_bound {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : P × Q → ℝ} {a : P} {b : Q}
    (cd : ContDiffAt ℝ 1 f (a, b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ∈ 𝓝 a, ∃ B ∈ 𝓝 b, ∀ y ∈ A, ∀ z ∈ A, ∀ q ∈ B,
      |f (y, q) - f (z, q) - fderiv ℝ (fun u => f (u, b)) a (y - z)| ≤ δ * ‖y - z‖ := by
  have d := cd.hasStrictFDerivAt one_ne_zero
  have e := d.isLittleO.bound hδ
  rw [nhds_prod_eq] at e
  obtain ⟨W, hW, ok⟩ := mem_prod_same_iff.mp e
  rw [nhds_prod_eq] at hW
  obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp hW
  refine ⟨_, hA, _, hB, fun y hy z hz q hq => ?_⟩
  have t := ok (a := ((y, q), (z, q))) ⟨sub ⟨hy, hq⟩, sub ⟨hz, hq⟩⟩
  have eq : fderiv ℝ (fun u => f (u, b)) a (y - z) = fderiv ℝ f (a, b) (y - z, 0) := by
    rw [show (fun u => f (u, b)) = f ∘ (fun u => (u, b)) from rfl,
      (d.hasFDerivAt.comp (f := fun u => (u, b)) a
        ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b _))).fderiv]
    rfl
  rw [eq]
  change |_ - _ - (fderiv ℝ f (a, b)) (y - z, q - q)| ≤ δ * max ‖y - z‖ ‖q - q‖ at t
  rwa [sub_self, norm_zero, max_eq_left (norm_nonneg _)] at t

private def D (f : M → ℝ) (x : M) : V 4 →ₗ[ℝ] ℝ :=
  (linCL (flat 4) line (jac M line f x)).toLinearMap

private lemma D_apply (f : M → ℝ) (x : M) (v : V 4) :
    D f x v = (jac M line f x *ᵥ v) 0 :=
  linCL_apply (flat 4) line _ v

private lemma secant {f : M × M → ℝ} {p : M} (cd : CdAt (M ×ᵐ M) line 1 f (x, p))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 p, ∀ y ∈ A, ∀ z ∈ A, ∀ q ∈ B,
      let v := M.chart x y - M.chart x z
      |f (y, q) - f (z, q) - D (fun t => f (t, p)) x v| ≤ δ * ‖v‖ := by
  let e := M.chart x
  let i := M.chart p
  have xe := M.mem x
  have pi := M.mem p
  let H := Prod.map e.symm i.symm
  have h : ContDiffAt ℝ 1 (f ∘ H) (e x, i p) := by
    refine (cdAt_iff_contDiffAt (flat 4 ×ᵐ flat 4) line).mp
      (CdAt.comp _ ?_ (((M.isChart x).symm_cdAt (e.map_source xe)).prodMap _
        ((M.isChart p).symm_cdAt (i.map_source pi))))
    rwa [Prod.map_apply, e.left_inv xe, i.left_inv pi]
  obtain ⟨A, hA, B, hB, est⟩ := partial_bound h hδ
  refine ⟨_, inter_mem (e.open_source.mem_nhds xe) (e.continuousAt xe hA),
    _, inter_mem (i.open_source.mem_nhds pi) (i.continuousAt pi hB), ?_⟩
  rintro y ⟨ye, ya⟩ z ⟨ze, za⟩ q ⟨qi, qb⟩ v
  have b := est (e y) ya (e z) za (i q) qb
  simp only [Function.comp_apply, H, Prod.map_apply, e.left_inv ye, e.left_inv ze,
    i.left_inv qi, i.left_inv pi] at b
  unfold D
  rw [jac_eq_fderiv_chart, ContinuousLinearEquiv.apply_symm_apply]
  exact b

private lemma project {P Q R : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (B : P →ₗ[ℝ] Q) (surj : Function.Surjective B)
    (dim : Module.finrank ℝ Q + Module.finrank ℝ R = Module.finrank ℝ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : P →ₗ[ℝ] R, ∀ v, ‖B v‖ ≤ δ * ‖v‖ → ‖v‖ ≤ ‖L v‖ := by
  have hk : Module.finrank ℝ (LinearMap.ker B) = Module.finrank ℝ R := by
    have h := B.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj, finrank_top] at h
    exact add_left_cancel (h.trans dim.symm)
  let e := LinearEquiv.ofFinrankEq _ _ hk
  obtain ⟨L, hL⟩ := e.toLinearMap.exists_extend
  have inj : (B.prod L).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    let k : B.ker := ⟨v, congrArg Prod.fst hv⟩
    have t : e.toLinearMap k = 0 := by rw [← hL]; exact congrArg Prod.snd hv
    have p : k = 0 := e.injective (t.trans (map_zero e).symm)
    exact congrArg Subtype.val p
  obtain ⟨K, hK, anti⟩ := (B.prod L).exists_antilipschitzWith inj
  have kp : 0 < (K : ℝ) := hK
  obtain ⟨δ, hδ, lt⟩ := exists_between (inv_pos.mpr kp)
  refine ⟨δ, hδ, (K : ℝ) • L, fun v hv => ?_⟩
  have b := anti.le_mul_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right, Prod.norm_def] at b
  change ‖v‖ ≤ K * max ‖B v‖ ‖L v‖ at b
  rw [LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg kp.le]
  by_contra! hn
  have vp : 0 < ‖v‖ := lt_of_le_of_lt (mul_nonneg kp.le (norm_nonneg _)) hn
  apply b.not_gt
  rw [← lt_inv_mul_iff₀ kp]
  exact max_lt (hv.trans_lt (mul_lt_mul_of_pos_right lt vp)) ((lt_inv_mul_iff₀ kp).mpr hn)

private lemma surj {P : Type} [AddCommGroup P] [Module ℝ P] (a b : P →ₗ[ℝ] ℝ)
    (k t : P) (ak : a k ≠ 0) (bk : b k = 0) (bt : b t ≠ 0) :
    Function.Surjective (a.prod b) := by
  rintro ⟨r, s⟩
  let w := (s / b t) • t
  refine ⟨((r - a w) / a k) • k + w, ?_⟩
  rw [LinearMap.prod_apply, Function.prod, map_add, map_add, map_smul, map_smul b, bk, smul_zero,
    zero_add, smul_eq_mul, div_mul_cancel₀ _ ak, sub_add_cancel]
  unfold w; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ bt]

private def Piece (x : M) (P : Set M) : Prop :=
  ∃ L : V 4 →ₗ[ℝ] V 2, ∀ y ∈ P, ∀ z ∈ P,
    ‖M.chart x y - M.chart x z‖ ≤ ‖L (M.chart x y - M.chart x z)‖

private lemma finitize {K : Set M} (kc : IsCompact K) (R : M → M → Prop)
    (cover : ∀ᶠ y in 𝓝 x, y ∈ S → ∃ q ∈ K, R y q)
    (loc : ∀ p ∈ K, ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 p, Piece x {y ∈ A | ∃ q ∈ B, R y q}) :
    ∃ (I : Type) (_ : Finite I) (P : I → Set M),
      (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ ⋃ i, P i) ∧ ∀ i, Piece x (P i) := by
  choose A hA B hB hp using loc
  obtain ⟨t, sub⟩ := kc.elim_nhds_subcover' B hB
  refine ⟨t, inferInstance, _, ?_, fun i => hp _ i.val.2⟩
  have e : ∀ᶠ y in 𝓝 x, ∀ p ∈ t, y ∈ A _ p.2 :=
    (eventually_all_finset t).mpr fun p _ => hA _ p.2
  filter_upwards [cover, e] with y cy ey ys
  obtain ⟨q, qk, yq⟩ := cy ys
  obtain ⟨p, pt, qb⟩ := mem_iUnion₂.mp (sub qk)
  exact mem_iUnion.mpr ⟨⟨p, pt⟩, ey p pt, q, qb, yq⟩

private lemma piece {f : M → ℝ} {F : M × M → ℝ} {R : M → M → Prop} {p : M}
    (cf : CdAt (M ×ᵐ M) line 1 (fun z => f z.1) (x, p))
    (cF : CdAt (M ×ᵐ M) line 1 F (x, p))
    (zero : ∀ y q, R y q → f y = 0 ∧ F (y, q) = 0)
    (supp : ∀ y q, R y q → ∀ z r, R z r → 0 ≤ F (z, q))
    (indep : F (x, p) = 0 → Function.Surjective
      ((D f x).prod (D (fun t => F (t, p)) x))) :
    ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 p, Piece x {y ∈ A | ∃ q ∈ B, R y q} := by
  by_cases hn : F (x, p) ≠ 0
  · obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp (cF.continuousAt.eventually_ne hn)
    refine ⟨A, hA, B, hB, 0, ?_⟩
    rintro y ⟨ya, q, qb, hy⟩
    exact (h (a := (y, q)) ⟨ya, qb⟩ (zero _ _ hy).2).elim
  have dim : Module.finrank ℝ (ℝ × ℝ) + Module.finrank ℝ (V 2) =
      Module.finrank ℝ (V 4) := by
    rw [Module.finrank_prod, Module.finrank_self]
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
  obtain ⟨δ, hδ, L, hL⟩ := project _ (indep (not_not.mp hn)) dim
  obtain ⟨A, hA, B, hB, a⟩ := secant cf hδ
  obtain ⟨A', hA', B', hB', b⟩ := secant cF hδ
  refine ⟨_, inter_mem hA hA', _, hB', L, ?_⟩
  rintro y ⟨⟨ya, ya'⟩, q, qb, hy⟩ z ⟨⟨za, za'⟩, r, rb, hz⟩
  obtain ⟨fy, Fy⟩ := zero _ _ hy
  obtain ⟨fz, Fz⟩ := zero _ _ hz
  apply hL
  rw [Prod.norm_def]
  refine max_le ?_ (abs_le.mpr ⟨?_, ?_⟩)
  · have h := a y ya z za p (mem_of_mem_nhds hB)
    dsimp only at h
    rw [fy, fz, sub_zero, zero_sub, abs_neg] at h
    exact h
  · have h := (abs_le.mp (b y ya' z za' r rb)).2
    rw [sub_le_comm, Fz, sub_zero] at h
    exact le_trans (le_add_of_nonneg_left (supp _ _ hz _ _ hy)) h
  · have h := (abs_le.mp (b y ya' z za' q qb)).1
    rw [le_sub_comm, Fy, sub_neg_eq_add] at h
    exact le_trans h (add_le_of_nonpos_left (sub_nonpos.mpr (supp _ _ hy _ _ hz)))

/-! ## World supports -/

private lemma world_cd [ConnectAPI] (hn : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    CdAt (M ×ᵐ M) line 1 (Function.uncurry (g.world U)) (x, y) := by
  have m : M.IsMetricAt 1 g.mat (g.log U x y).base :=
    ⟨(hn.toRegular.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).smooth _ hx,
      eventually_of_mem (hn.isOpen.mem_nhds hx) (fun _ hz => (hn.good _ hz).isSymm),
      (hn.good _ hx).det_ne⟩
  exact CdAt.comp (M := M ×ᵐ M) (N := M.TM hn.reg₂)
    (f := Function.uncurry (g.log U)) (x, y)
    (m.cdAt_half_normSq hn.reg₂) (hn.cdAt_log hx hy)

private lemma transverse [Lor.GeoAPI] [Lor.NormalAPI] (hn : g.Normal U)
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) {f : M → ℝ} (tf : g.TemporalAt f x)
    (hz : g.world U x y = 0) :
    Function.Surjective ((D f x).prod (D (fun z => g.world U z y) x)) := by
  let k := (g.log U x y).vec
  have nk : k ≠ 0 := log_ne hn hx hy ne
  have null : bil (g.mat x) k k = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
  have good := hn.good _ hx
  obtain ⟨t, tm⟩ := good.exists_time
  refine surj _ _ k t ?_ ?_ ?_
  · have pos v (c : g.causal x v) (nv : v ≠ 0) : D f x v ≠ 0 := by
      rw [D_apply]; exact (tf.pos v c nv).ne'
    rcases good.causal_or_neg null.le with c | c
    · exact pos k c nk
    · have h := pos (-k) c (neg_ne_zero.mpr nk)
      rw [map_neg] at h
      exact neg_ne_zero.mp h
  · rw [D_apply, hn.world_jac hx hy, null, neg_zero]
  · rw [D_apply, hn.world_jac hx hy]
    exact neg_ne_zero.mpr (by
      rw [good.bil_comm]
      exact good.bil_ne (good.neg tm) null.le nk)

private lemma rim {K N : Set M} (gh : g.GH U) (h : HorizonW g U E)
    (kc : IsCompact K) (kn : K ⊆ N) (nu : N ⊆ U) (ye : y ∈ E) (yk : y ∈ interior K) :
    ∃ q ∈ frontier (interior K), g.Causal N y q ∧ q ∈ g.past U E := by
  have ku := kn.trans nu
  have c := (gh.isCompact_future_inter isCompact_singleton
    (singleton_subset_iff.mpr (h.subset ye)) kc ku).inter_right
      (isClosed_closure (s := E))
  obtain ⟨z, ⟨⟨zf, zk⟩, ze⟩, max⟩ := has_max gh c (fun _ h' => ku h'.1.2)
    ⟨y, ⟨Lor.mem_future_singleton.mpr (.refl (h.subset ye)), interior_subset yk⟩,
      subset_closure ye⟩
  obtain ⟨w, we, ne, zw⟩ := h.more z (h.closed ⟨ze, ku zk⟩)
  have wn : w ∉ interior K := fun wi =>
    ne (max w ⟨⟨zw.mem_future zf, interior_subset wi⟩, subset_closure we⟩ zw)
  obtain ⟨q, hq, yq, qw⟩ :=
    ((Lor.mem_future_singleton.mp zf).trans zw).exit isOpen_interior yk wn
  exact ⟨q, hq, yq.mono (inter_subset_right.trans
    ((closure_minimal interior_subset kc.isClosed).trans kn)), w, we, qw⟩

public lemma small [Lor.PathTheory] [Lor.LimitAPI] [Lor.PushAPI]
    [Lor.GeoAPI] [Lor.NormalAPI] [ConnectAPI]
    (reg : g.Regular ∞ U) (h : HorizonW g U E) : MiddleUpper g U E := by
  intro S sl
  refine ⟨h.compact S sl, fun x hx => ?_⟩
  have gh := sl.cauchy.gh reg.toGoodOn reg.isOpen
  have reg₂ : g.Regular 2 U := reg.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have pu := (reg₂.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).pushUp
  have xu := h.subset hx.2
  obtain ⟨f, cf, tf, fs⟩ := sl.regular x hx.1
  obtain ⟨N, hn, xn, ns⟩ := reg₂.exists_normal xu univ_mem
  have nu := ns.trans inter_subset_left
  obtain ⟨K, kc, xk, kn⟩ := exists_compact_subset hn.isOpen xn
  have rimK : frontier (interior K) ⊆ K :=
    frontier_subset_closure.trans (closure_minimal interior_subset kc.isClosed)
  let R (y q : M) := f y = 0 ∧ y ∈ E ∧ g.Causal N y q ∧ q ∈ g.past U E
  -- Cross world functions are nonnegative by achronality.
  have supp y q (hy : R y q) z r (hz : R z r) : 0 ≤ g.world N z q := by
    obtain ⟨_, ye, yq, w, we, qw⟩ := hy
    obtain ⟨_, ze, zr, _⟩ := hz
    exact world_nonneg hn zr.left_mem yq.right_mem
      (fun c => h.achronal z ze w we (pu.left (c.mono nu) qw))
      (fun c => h.achronal y ye z ze (pu.right (yq.mono nu) (c.mono nu)))
  refine finitize (kc.of_isClosed_subset isClosed_frontier rimK) R ?_ ?_
  · filter_upwards [isOpen_interior.mem_nhds xk, fs] with y yk yfs hy
    obtain ⟨q, hq, yq⟩ := rim gh h kc kn nu hy.2 yk
    exact ⟨q, hq, yfs.mp hy.1, hy.2, yq⟩
  · intro p hp
    have pn := kn (rimK hp)
    have ne : x ≠ p := by
      rintro rfl
      exact hp.2 (isOpen_interior.interior_eq.ge xk)
    have id' : CdAt M M 1 id x :=
      (reg₂.reg.cdAt (reg.isOpen.mem_nhds xu)).of_le (by decide)
    refine piece (tf.cdAt.comp (x, p) (cdAt_fst id')) (world_cd hn xn pn) ?_
      supp (transverse hn xn pn ne tf)
    intro y q hy
    have yq := hy.2.2.1
    have cl := (hn.causal_iff yq.left_mem yq.right_mem).mp yq
    exact ⟨hy.1, le_antisymm (div_nonpos_of_nonpos_of_nonneg cl.1 (by norm_num))
      (supp y q hy y q hy)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
