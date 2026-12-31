module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseObstructionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Crease obstruction and black region proofs

For the crease, a variant of the last (invariance-of-domain) step in Ik2.2:
there is no continuous injection from the frontier of a bounded region in ℝⁿ to ℝᵐ for
m < n (assuming nonempty interior). Thus one can work directly with a compact physical
slice in the annulus; as in Ik2.2 the two-dimensional labels can't separate points.

Then, using that there's a crease, we trap an open set as in Ij2.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

open Function Set Filter Metric Bornology
open scoped Topology

variable {m n : ℕ}

/-- A simple consequence of Brouwer's theorem. -/
theorem fixed_mem {s : Set (Fin n → ℝ)} (hs : IsBounded s)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hc : Continuous f) (hm : MapsTo f sᶜ s) :
    ∃ x ∈ s, f x = x := by
  have hb : IsBounded (range f) := by
    apply ((hs.isCompact_closure.image hc).isBounded.union hs).subset
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ s
    · exact .inl ⟨x, subset_closure hx, rfl⟩
    · exact .inr (hm hx)
  obtain ⟨x, hx⟩ := Cubical.exists_fixed_of_isBounded_range hc hb
  refine ⟨x, ?_, hx⟩
  by_contra h
  exact h (hx ▸ hm h)

/-- The image of a uniform approximation to a map fixing the frontier covers
the strict interior (excluding an error band). -/
theorem mem_image_of_approx {s : Set (Fin n → ℝ)} (hs : IsBounded s)
    {g h : (Fin n → ℝ) → (Fin n → ℝ)} (gc : Continuous g) (hc : Continuous h)
    (fix : EqOn g id (frontier s))
    {ε : ℝ} (approx : ∀ x, dist (h x) (g x) < ε)
    {y : Fin n → ℝ} (hy : ball y ε ⊆ s) :
    y ∈ h '' s := by
  classical
  -- Brouwer test map x ↦ x - h x + y. Adjust x to g x outside s.
  let f x := (s.piecewise id g x) - h x + y
  have cf : Continuous f :=
    ((continuous_id.piecewise (fun _ hx => (fix hx).symm) gc).sub hc).add continuous_const
  have mf : MapsTo f sᶜ s := by
    intro x hx
    apply hy
    unfold f
    rw [mem_ball, piecewise_eq_of_notMem _ _ _ hx, dist_add_self_left,
        ← dist_eq_norm, dist_comm]
    exact approx x
  obtain ⟨x, hx, heq⟩ := fixed_mem hs cf mf
  unfold f at heq
  rw [piecewise_eq_of_mem _ _ _ hx, id_eq] at heq
  exact ⟨x, hx, add_left_cancel ((sub_add_cancel x (h x)).trans heq.symm)⟩

/-- A bounded region (with nonempty interior) can't label its frontier continuously and injectively with fewer
parameters than the ambient dimension. -/
public theorem not_injective_frontier (hlt : m < n) {s : Set (Fin n → ℝ)}
    (hs : IsBounded s) {z : Fin n → ℝ} (hz : s ∈ 𝓝 z)
    {e : frontier s → (Fin m → ℝ)} (ec : Continuous e) :
    ¬ Injective e := by
  intro ei
  have : CompactSpace (frontier s) := isCompact_iff_compactSpace.mp
    (hs.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  -- Extend the labels and their inverse.
  obtain ⟨l, hl⟩ := ContinuousMap.exists_extension'
    isClosed_frontier.isClosedEmbedding_subtypeVal ⟨e, ec⟩
  obtain ⟨f, hf⟩ := ContinuousMap.exists_extension'
    (ec.isClosedEmbedding ei) ⟨Subtype.val, continuous_subtype_val⟩
  have fix : EqOn (f ∘ l) id (frontier s) := fun x hx =>
    (congrArg f (congrFun hl ⟨x, hx⟩)).trans (congrFun hf _)
  -- Smooth the inverse. By dimension, the resulting composition misses points
  -- deep in the interior, impossible by Brouwer.
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp hz
  obtain ⟨g, gc, approx, -⟩ :=
    f.continuous.exists_contDiff_approx 1 continuous_const (fun _ => half_pos hδ)
  have hd := gc.differentiable_one.dense_compl_range_of_finrank_lt_finrank
    (by simpa only [Module.finrank_fin_fun] using hlt)
  obtain ⟨y, hy, near⟩ := hd.exists_dist_lt z (half_pos hδ)
  rw [dist_comm] at near
  obtain ⟨x, _, hx⟩ := mem_image_of_approx hs (f.continuous.comp l.continuous)
    (gc.continuous.comp l.continuous) fix (fun x => approx (l x))
    ((ball_half_subset y near).trans sub)
  exact hy ⟨l x, hx⟩

open World Lor

variable {N : Mfd 4} {P H M : Set N} {g : Lor N}

/-- If a compact piece of H has no creases, the parametrization embeds,
so points can be lifted to labels continuously. -/
public lemma labels (par : Param g P H) {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → N} (cf : Continuous f) (hf : ∀ x, f x ∈ H) (no : ∀ x, ¬ g.CreaseAt H (f x)) :
    ∃ e : X → V 2, Continuous e ∧
      ∀ x y, e x = e y → g.Causal P (f x) (f y) ∨ g.Causal P (f y) (f x) := by
  obtain ⟨D, F, h⟩ := par.exists_param _ (isCompact_range cf) (range_subset_iff.mpr hf)
  have cf' : ContinuousOn F D := fun x hx => (h.smooth x hx).1.mono (subset_univ _)
  have : CompactSpace D := isCompact_iff_compactSpace.mp h.compact
  have em : Topology.IsEmbedding (D.domRestrict F) := by
    refine (cf'.domRestrict.isClosedEmbedding ?_).isEmbedding
    rintro ⟨x, hx⟩ ⟨y, hy⟩ he
    refine Subtype.ext (show x = y from ?_)
    by_contra ne
    obtain ⟨z, hz⟩ := show F x ∈ range f from h.image ▸ mem_image_of_mem _ hx
    exact no z (hz.symm ▸ h.crease x hx y hy he ne)
  have aux (x) : ∃ y : D, F y = f x := by
    obtain ⟨y, hy, he⟩ := show f x ∈ F '' D from h.image.symm ▸ mem_range_self x
    exact ⟨⟨y, hy⟩, he⟩
  choose l hl using aux
  have cl : Continuous l := em.continuous_iff.mpr (cf.congr (fun x => (hl x).symm))
  refine ⟨_, (continuous_subtype_val.comp cl).fst, fun x y hxy => ?_⟩
  rw [← hl x, ← hl y]
  exact h.causal _ (l x).property _ (l y).property hxy

/-- A compact separator in the annulus mapping into the horizon frontier. -/
lemma separator (op : IsOpen M) {f : V 3 → N} (cont : ContinuousOn f annulus)
    (rim_pre : ∀ x, rad x = rim → f x ∈ M)
    (stop_post : ∀ x, rad x = stop → f x ∉ closure M) :
    ∃ A : Set (V 3), IsCompact A ∧ A ∈ 𝓝 0 ∧
      ∀ x ∈ frontier A, (rim < rad x ∧ rad x < stop) ∧ f x ∈ frontier M := by
  let A := disk ∪ (annulus ∩ f ⁻¹' closure M)
  let B := {x | stop ≤ rad x} ∪ (annulus ∩ f ⁻¹' Mᶜ)
  have ca : IsCompact A := isCompact_disk.union <|
    isCompact_annulus.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isCompact_annulus.isClosed isClosed_closure)
      inter_subset_left
  refine ⟨A, ca, ?_, ?_⟩
  · have ev : ∀ᶠ x : V 3 in 𝓝 0, rad x < rim :=
      continuous_rad.continuousAt.eventually (gt_mem_nhds (rad_zero.trans_lt rim_pos))
    exact mem_of_superset ev (fun _ h => Or.inl (mem_disk.mpr (le_of_lt h)))
  -- A and B are a closed cover.
  have cb : IsClosed B := (isClosed_le continuous_const continuous_rad).union
    (cont.preimage_isClosed_of_isClosed isCompact_annulus.isClosed op.isClosed_compl)
  have cover : Aᶜ ⊆ B := by
    intro x hx
    rcases le_total stop (rad x) with h|h
    · exact .inl h
    have ann : x ∈ annulus := ⟨(lt_of_not_ge (fun hn => hx (.inl hn))).le, h⟩
    exact .inr ⟨ann, fun hn => hx (.inr ⟨ann, subset_closure hn⟩)⟩
  intro x hx
  have ha := ca.isClosed.frontier_subset hx
  rw [frontier_eq_closure_inter_closure] at hx
  have hb := closure_minimal cover cb hx.2
  have hi : rad x < stop := by
    rcases ha with h|⟨h, hm⟩
    · exact lt_of_le_of_lt h rim_lt_stop
    · exact lt_of_le_of_ne h.2 (fun he => stop_post x he hm)
  obtain ⟨hb, hn⟩ := Or.resolve_left hb (not_le_of_gt hi)
  have lo := lt_of_le_of_ne hb.1 (fun he => hn (rim_pre x he.symm))
  have ha' := Or.resolve_left ha (not_le_of_gt lo)
  exact ⟨⟨lo, hi⟩, ha'.2, fun h => hn (interior_subset h)⟩

/-- Proof of the Ik2.2 obstruction, with an annular test slice. -/
public theorem makeObstructionAPI : ObstructionAPI where
  exists_crease {N g P H M} par fr op slice cont rim_pre stop_post phys anti := by
    obtain ⟨A, ca, nhd, h⟩ := separator op cont rim_pre stop_post
    have ann : frontier A ⊆ annulus :=
      fun x hx => ⟨(h x hx).1.1.le, (h x hx).1.2.le⟩
    have : CompactSpace (frontier A) := isCompact_iff_compactSpace.mp <|
      ca.of_isClosed_subset isClosed_frontier ca.isClosed.frontier_subset
    let f := (frontier A).domRestrict slice
    have cf : Continuous f := (cont.mono ann).domRestrict
    have hf (x) : f x ∈ H := by
      obtain ⟨rad, hv⟩ := h _ x.property
      exact fr ⟨phys rad, hv⟩
    by_contra no
    obtain ⟨e, ce, he⟩ := labels par cf hf (fun x hx => no ⟨_, (h _ x.property).1, hx⟩)
    apply not_injective_frontier (by decide) ca.isBounded nhd ce
    have eq (x y) (c : g.Causal P (f x) (f y)) : x = y := Subtype.ext <|
      anti _ (h _ x.property).1 (hf x) _ (h _ y.property).1 (hf y) c
    exact fun x y hxy => (he x y hxy).elim (eq x y) (fun c => (eq y x c).symm)

variable [NormalAPI] [GeoAPI] [PathTheory]

omit [PathTheory] in
/-- If one can continue to a point not chronologically above the horizon,
there is no crease here; each incoming direction aligns with the outgoing. -/
public theorem align_to_future (reg : g.Regular 2 P) (sub : H ⊆ P)
    {q : Tangent N} (ne : q.vec ≠ 0) (cq : g.IsCausal q)
    {s} (hs : 0 < s) (lq : g.Lives P q s) (h : ∀ z ∈ H, ¬ g.Chron P z (g.pos P q s)) :
    ¬ g.CreaseAt H q.base ∧ ∀ v, g.Incoming H q.base v → SameRay ℝ v q.vec := by
  suffices a : ∀ v, g.Incoming H q.base v → SameRay ℝ v q.vec by
    refine ⟨?_, a⟩
    rintro ⟨_, _, iv, iw, d⟩
    exact d ((a _ iv).trans (a _ iw).symm (fun e => (ne e).elim))
  intro v iv
  obtain ⟨γ, t, ht, geo, e, onH⟩ := iv.seg
  have onP : MapsTo (fun r => (γ r).base) (Icc 0 t) P := fun r hr => sub (onH r hr)
  have sub := (uIcc_of_le ht.le).subset
  have l := geo.lives onP sub
  rw [sub_zero] at l
  have f := (geo.flow_eq reg onP sub rfl).trans e
  have causal : g.IsCausal (γ 0) := (l.flow_causal_iff reg).mp (by rw [f]; exact iv.causal)
  have endp := congrArg Tangent.base f
  have ray := reg.no_corner ht hs causal cq l lq endp
    (h _ (onH _ ⟨le_rfl, ht.le⟩))
  rw [f] at ray
  exact ray

/-- At a crease one cannot continue into even the closure of the past set.
Otherwise the continuation aligns with both incoming generators. -/
lemma terminal (reg : g.Regular 2 P) (op : IsOpen M) (past : g.PastSet P M)
    (fr : H ⊆ P ∩ frontier M) {x y} (hx : g.CreaseAt H x) (c : g.Causal P x y)
    (hy : y ∈ closure M) : x = y := by
  by_contra ne
  have achron {z} (hz : z ∈ H) (h : g.Chron P z y) : False := by
    obtain ⟨w, hw, chw⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
      (h.eventually_right reg.toGoodOn reg.isOpen)).exists
    exact (fr hz).2.2 (op.interior_eq.symm.subset (past (chw.causal reg.toGoodOn) hw))
  obtain ⟨u, une, cu, -, lu, eu⟩ := reg.exists_null c (achron hx.mem) ne
  apply (align_to_future reg (fr.trans inter_subset_left)
    (q := ⟨x, u⟩) une cu zero_lt_one lu ?_).1 hx
  change ∀ z ∈ H, ¬ g.Chron P z (g.exp P ⟨x, u⟩)
  rw [eu]
  exact fun _ => achron

/-- Ij2.3, trapping an open set in a small physical neighborhood around a crease. -/
public theorem black_near [LimitAPI] (reg : g.Regular 2 P) (op : IsOpen M)
    (past : g.PastSet P M) (fr : H ⊆ P ∩ frontier M)
    {x} (hx : g.CreaseAt H x) {B} (pre : B ∩ P ⊆ M) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ U, ∀ q ∈ B \ M, ¬ g.Causal B z q := by
  have xp := (fr hx.mem).1
  obtain ⟨K, nk, ck, kp, -, τ, ht⟩ :=
    reg.toGoodOn.exists_compact_temporal reg.isOpen.isLocallyClosed xp self_mem_nhdsWithin
  rw [reg.isOpen.nhdsWithin_eq xp] at nk
  -- The bad set: can reach the boundary of K at a point of the closure.
  let bad := Prod.fst '' ({z : N × N | g.Causal K z.1 z.2} ∩
      Prod.snd ⁻¹' (closure M \ interior K))
  have cb : IsClosed bad := by
    have good : g.GoodOn K := ⟨fun _ h => reg.good _ (kp h),
      fun _ h p hx => (reg.cont _ (kp h) p hx).mono kp⟩
    have compact := (ht.stronglyCausal good).isCompact_causal good ck
    exact ((compact.inter_right
      ((isClosed_closure.sdiff isOpen_interior).preimage continuous_snd)).image
      continuous_fst).isClosed
  let U := interior K \ bad
  have oU : IsOpen U := isOpen_interior.sdiff cb
  have xU : x ∈ U := by
    have xi := mem_interior_iff_mem_nhds.mpr nk
    refine ⟨xi, ?_⟩
    rintro ⟨⟨_, y⟩, ⟨c : g.Causal .., hcl, hn⟩, rfl⟩
    exact hn ((terminal reg op past fr hx (c.mono kp) hcl) ▸ xi)
  refine ⟨U, oU, xU, ?_⟩
  rintro z ⟨zi, zn⟩ q ⟨qb, qn⟩ c
  have ik : closure (interior K) ⊆ K := closure_minimal interior_subset ck.isClosed
  have qi : q ∉ interior K := fun h => qn (pre ⟨qb, kp (interior_subset h)⟩)
  obtain ⟨y, yf, c', -⟩ := c.exit isOpen_interior zi qi
  have ym := pre ⟨c'.right_mem.1, kp (ik yf.1)⟩
  rw [isOpen_interior.frontier_eq] at yf
  exact zn ⟨(z, y), ⟨c'.mono (inter_subset_right.trans ik), subset_closure ym, yf.2⟩, rfl⟩

public theorem makeBlackAPI [LimitAPI] : BlackAPI where
  exists_black {N g P M H} reg op past fr {x} hx {B} pre := by
    obtain ⟨U, oU, xU, h⟩ := black_near reg op past fr hx pre
    have xf := (fr hx.mem).2
    exact ⟨U ∩ M, oU.inter op, mem_closure_iff.mp xf.1 U oU xU,
      inter_subset_right, fun _ hz => h _ hz.1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Crease.makeObstructionAPI SmoothBranching.Crease.makeBlackAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
