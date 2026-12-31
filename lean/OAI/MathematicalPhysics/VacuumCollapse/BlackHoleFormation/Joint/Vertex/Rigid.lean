module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Region
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Chronology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.ConEmb
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Chronological rigidity in the limit
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Rigid

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Lor
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open SmoothBranching.Cone.Extensions SmoothBranching.Extensions

abbrev mink : Lor (flat 4) := ofSlice (fun _ => eta 4)
abbrev η := Cone.minkowski 4

variable {l : Filter ℕ} {G : ℕ → Field} {m : Field} {U W K : Set X} {x y z : X}

lemma test {g : Lor (flat 4)} {p : X} (xy : g.Causal U x y)
    (t : ∀ x ∈ U, (g.cone x).temporal p) :
    0 ≤ p ⬝ᵥ (y - x) := by
  rw [dotProduct_sub, sub_nonneg]
  let F := linCL (flat 4) line (replicateRow _ p)
  refine xy.temporal_le (f := F) (fun z hz =>
    ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr F.contDiff.contDiffAt, ?_⟩)
  intro v hv vn
  rw [jac_mulVec, F.fderiv]
  exact t z hz v hv vn

lemma good : η.Good := Cone.good_minkowski _

lemma displacement [PathTheory] (n : mink.Normal U) (xy : mink.Chron U x y) :
    η.time (y - x) := by
  change y - x ∈ {v | η.time v}
  rw [← good.interior_causal, mem_interior_iff_mem_nhds]
  have t : Tendsto (· + x) (𝓝 (y-x)) (𝓝 y) := by
    simpa using (continuous_id.tendsto (y-x)).add_const x
  filter_upwards [t.eventually (xy.eventually_right n.toGoodOn n.isOpen)] with v hv
  refine good.causal_iff_forall_temporal.mpr fun p hp => ?_
  simpa using test (hv.causal n.toGoodOn) (fun _ _ => hp)

variable [PathTheory] [GeoAPI] [GeoConvergenceAPI] [NormalAPI]
variable {g : ℕ → Lor (flat 4)} {h : ℕ → X → X} {A B : X}

lemma transfer [l.NeBot]
    (n : Region l G m W) (k : IsCompact K) (ku : K ⊆ U)
    (t : ∀ x ∈ K, Tendsto (fun p => (g p.1).cone p.2) (l ×ˢ 𝓝 x) (𝓝 η))
    (ha : Tendsto (fun i => h i x) l (𝓝 A)) (hb : Tendsto (fun i => h i y) l (𝓝 B))
    (a : A ∈ W) (b : B ∈ W) (s : segment ℝ x y ⊆ K)
    (emb : ∀ᶠ i in l, (g i).ConEmb (ofSlice (G i)) U univ (h i) ∧
      (g i).GoodOn U ∧ W ⊆ h i '' K ∧ MapsTo (h i) (segment ℝ x y) W) :
    (η.time (y - x) → (ofSlice m).Causal W A B) ∧
    ((ofSlice m).Chron W A B → η.causal (y - x)) := by
  have vl := (n.log_vec a b).tendsto.comp (tendsto_id.prodMk (ha.prodMk_nhds hb))
  have cl := ((n.tends a).tendsto.comp (tendsto_id.prodMk ha)).cone_ofSlice (n.slice a) (by
    filter_upwards [ha.eventually (n.reg.isOpen.eventually_mem a), n.slices] with i hi hs
    exact (hs _ hi).isSymm)
  have u := s.trans ku
  have x0 := left_mem_segment ℝ x y
  have y0 := right_mem_segment ℝ x y
  constructor
  · intro v
    refine (n.normal.causal_iff a b).mpr
      (Cone.isClosed_causal.mem_of_tendsto (cl.prodMk_nhds vl) ?_)
    have seg : ∀ᶠ i in l, ∀ z ∈ K, (g i).time z (y - x) :=
      k.eventually_all fun z hz => (t z hz).eventually_time_const v
    filter_upwards [seg, emb, n.eventually_normal] with i vi hi ni
    obtain ⟨e,-,-,f⟩ := hi
    exact (ni.causal_iff (f x0) (f y0)).mp ((e.map_chron' u f
      (.of_segment Subset.rfl (fun _ hz => vi _ (s hz)))).causal ni.toGoodOn)
  · intro ab
    refine good.causal_iff_forall_temporal.mpr fun p hp => ?_
    have v := cl.eventually_time vl (n.slice a).good ((n.normal.chron_iff a b).mp ab)
    have tp : ∀ᶠ i in l, ∀ z ∈ K, ((g i).cone z).temporal p :=
      k.eventually_all fun z hz => (t z hz).eventually_temporal tendsto_const_nhds hp
    obtain ⟨i, ⟨e,r,hk,f⟩, ni, vi, pi⟩ := (emb.and (n.eventually_normal.and (v.and tp))).exists
    have b := e.injOn.leftInvOn_invFunOn
    have c := (e.inverse b).map_chron' (hk.trans (image_mono ku))
      (W' := K) (fun _ hz => by obtain ⟨_,hw,rfl⟩ := hk hz; rwa [b (ku hw)])
      ((ni.chron_iff (f x0) (f y0)).mpr vi)
    rw [b (u x0), b (u y0)] at c
    exact test (c.causal (r.mono ku)) pi

open SmoothBranching.Future.Chronology

section
omit [GeoConvergenceAPI]

omit [GeoAPI] [PathTheory] in
lemma nonpos {g : Lor (flat 4)} (n : g.Normal U) (c : g.Causal U x y) :
    g.world U x y ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    ((n.causal_iff c.left_mem c.right_mem).mp c).1 (by norm_num)

variable {S D : Set X}

omit [PathTheory] [NormalAPI] [GeoAPI] in
lemma mink_reg {k} (o : IsOpen S) : mink.Regular k S :=
  regular_ofSlice (fun _ _ => sliced_eta _) o contDiffOn_const

lemma infer_conformal [ConnectAPI] (n : mink.Normal S) (n' : Region l G m W)
    (e : OpenPartialHomeomorph X X)
    (he : x ∈ e.source) (d : D ∈ 𝓝 x) (cv : Convex ℝ D) (s : D ⊆ S)
    (mW : MapsTo e D W)
    (p : ∀ y ∈ D, ∀ z ∈ D,
      (η.time (z - y) → (ofSlice m).Causal W (e y) (e z)) ∧
      ((ofSlice m).Chron W (e y) (e z) → η.causal (z - y))) :
    ContDiffAt ℝ 4 (e : X → X) x ∧ (jacmat e x).det ≠ 0 ∧
    ∃ r > 0, (Cone.ofSlice (m (e x))).pull (jacmat e x) = η.scale r := by
  have dx := mem_of_mem_nhds d
  obtain ⟨cd,det,c,pos,g⟩ := local_conformal (k := 4) (by decide) (by decide)
    n n'.normal (mink_reg n.isOpen) n'.reg e he (s dx) (mW dx) (by
      have f {y z} (Y : y ∈ D) (Z : z ∈ D) (h : mink.Chron S y z) :=
        nonpos n'.normal ((p _ Y _ Z).1 (displacement n h))
      have b {y z} (Y : y ∈ D) (Z : z ∈ D) (h : (ofSlice m).Chron W (e y) (e z)) :=
        nonpos n (.of_segment ((cv.segment_subset Y Z).trans s)
          (fun _ _ => (p _ Y _ Z).2 h))
      filter_upwards [prod_mem_nhds d d] with ⟨y,z⟩ ⟨Y,Z⟩
      rcases lt_or_ge (mink.world S y z) 0 with h|h
      · apply mul_nonneg_of_nonpos_of_nonpos h.le
        exact ((negative n (s Y) (s Z)).mp h).elim (f Y Z)
          (fun c => (n'.normal.world_comm (mW Z) (mW Y)) ▸ f Z Y c)
      rcases lt_or_ge ((ofSlice m).world W (e y) (e z)) 0 with h'|h'
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ h'.le
        exact ((negative n'.normal (mW Y) (mW Z)).mp h').elim (b Y Z)
          (fun c => (n.world_comm (s Z) (s Y)) ▸ b Z Y c)
      exact mul_nonneg h h')
  change pull (m (e x)) (jacmat e x) = c^2 • eta 4 at g
  rw [cdAt_flat_iff] at cd
  change (jacmat e x).det ≠ 0 at det
  have w := mW dx
  have P := pow_pos pos 2
  obtain ⟨v,hv⟩ := good.exists_time
  refine ⟨cd, det, _, P,
    ((n'.slice w).good.pull det).eq_of_causal (good.scale P) g ?_
      ((good.scale P).causal_of_time hv) (good.ne_zero hv)⟩
  rw [Cone.pull_causal _ det, (n'.slice w).causal_iff]
  rw [← bil_pull, g, jacmat_mulVec]
  refine ⟨((good.scale P).neg hv).le, ?_⟩
  refine ge_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp
    ((cd.differentiableAt (by decide)).hasFDerivAt.lim v (c := id)
      (tendsto_atTop_mono (fun t : ℝ => le_abs_self t) tendsto_id))) ?_
  have t : Tendsto (fun s : ℝ => x + s⁻¹ • v) atTop (𝓝 x) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v).const_add x
  filter_upwards [t d, eventually_gt_atTop 0] with a ha pos
  refine mul_nonneg pos.le (sub_nonneg.mpr (((p x dx _ ha).1 ?_).temporal_le
    (temporalOn_ofSlice (fun _ h => n'.slice h))))
  simpa using good.time_smul (inv_pos.mpr pos) hv

end

public lemma limit [ConnectAPI] [l.NeBot] {H : X → X}
    (n : Region l G m W) (mw : H x ∈ W) (u : U ∈ 𝓝 x)
    (ev : ∀ᶠ i in l, (g i).ConEmb (ofSlice (G i)) U W (h i) ∧ (g i).GoodOn U)
    (a : ∀ᶠ y in 𝓝 x, Tendsto (fun p => (g p.1).cone p.2) (l ×ˢ 𝓝 y) (𝓝 (Cone.minkowski 4)))
    (b : ∀ᶠ y in 𝓝 x, Tendsto (fun p => h p.1 p.2) (l ×ˢ 𝓝 y) (𝓝 (H y)))
    (inj : ∃ V ∈ 𝓝 x, InjOn H V) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 4 H y ∧ (jacmat H y).det ≠ 0 ∧
      ∃ r > 0, (Cone.ofSlice (m (H y))).pull (jacmat H y) = (Cone.minkowski 4).scale r := by
  obtain ⟨V,v,iv⟩ := inj
  obtain ⟨K, ⟨kn,k⟩, sub⟩ := (compact_basis_nhds x).mem_iff.mp
    (inter_mem (inter_mem u v) (a.and b))
  have i0 : InjOn H (interior K) :=
    iv.mono (fun _ h => (sub (interior_subset h)).1.2)
  have x0 := mem_interior_iff_mem_nhds.mpr kn
  have ku : K ⊆ U := fun _ h => (sub h).1.1
  have pt y (hy : y ∈ K) := (sub hy).2.2.comp
    (tendsto_id.prodMk (tendsto_const_nhds (x := y)))
  have cont y (hy : y ∈ interior K) : ContinuousAt H y := by
    refine (closed_nhds_basis (H y)).tendsto_right_iff.mpr ?_
    rintro Z ⟨z,c⟩
    obtain ⟨I,r,T,t,s⟩ := mem_prod_iff.mp ((sub (interior_subset hy)).2.2 z)
    filter_upwards [mem_interior_iff_mem_nhds.mp hy, t] with w hw tw
    exact c.mem_of_tendsto (pt w hw) (mem_of_superset r fun i hi => @s (i,w) ⟨hi,tw⟩)
  have cover y (hy : y ∈ interior K) Y (yY : Y ∈ 𝓝 y) :=
    image_near_limit
      (mem_of_superset (mem_interior_iff_mem_nhds.mp hy) (fun _ hw => (sub hw).2.2))
      (by
        filter_upwards [tendsto_fst.eventually ev,
          tendsto_snd (mem_interior_iff_mem_nhds.mp hy)] with p hp hw
        exact hp.1.iso.map_nhds (ku hw))
      ((isOpen_interior.eventually_mem hy).mono fun _ hw => i0 hw hy) yY
  have op : IsOpenMap ((interior K).domRestrict H) := by
    intro Y o
    rw [show (interior K).domRestrict H = H ∘ Subtype.val from rfl, image_comp]
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨_, hw, rfl⟩
    refine (cover _ ?_ _ ((isOpen_interior.isOpenMap_subtype_val Y o).mem_nhds hw)).2
    obtain ⟨w,-,rfl⟩ := hw
    exact w.property
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (i0.toPartialEquiv ..)
    (fun y hy => (cont y hy).continuousWithinAt) op isOpen_interior
  obtain ⟨I,i,T,t,f⟩ := mem_prod_iff.mp (cover x x0 K kn).1
  obtain ⟨R,rt,N,r⟩ := Region.get (G := G) (g := m)
    ((n.reg.isOpen.eventually_mem mw).mono fun _ h => ⟨n.tends h, n.slice h⟩)
    (by filter_upwards [tendsto_fst.eventually n.slices,
      tendsto_snd.eventually (n.reg.isOpen.eventually_mem mw)] with p hp hr using hp _ hr) t
  obtain ⟨S,Ns,s,-⟩ := (mink_reg isOpen_univ).exists_normal (mem_univ x) univ_mem
  obtain ⟨J,j,A,q,hq⟩ := mem_prod_iff.mp (b.self_of_nhds (N.reg.isOpen.mem_nhds r))
  obtain ⟨d,d0,subD⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (inter_mem q ((cont x x0).tendsto (N.reg.isOpen.mem_nhds r)))
    (inter_mem (Ns.isOpen.mem_nhds s) (isOpen_interior.mem_nhds x0)))
  have dk : Metric.ball x d ⊆ K := fun _ h => interior_subset (subD h).2.2
  have cv := convex_ball x d
  filter_upwards [Metric.ball_mem_nhds x d0] with y hy
  refine infer_conformal Ns N e (subD hy).2.2 (Metric.isOpen_ball.mem_nhds hy)
    cv (fun _ h => (subD h).2.1) (fun _ h => (subD h).1.2) ?_
  intro a ha b hb
  have seg := cv.segment_subset ha hb
  refine transfer N k ku (fun _ h => (sub h).2.1) (pt _ (dk ha)) (pt _ (dk hb))
    (subD ha).1.2 (subD hb).1.2 (seg.trans dk) ?_
  filter_upwards [ev,i,j] with n hn hi hj
  exact ⟨hn.1.mono hn.1.isOpen Subset.rfl (mapsTo_univ ..), hn.2,
    fun z hz => @f (n,z) ⟨hi, rt hz⟩,
    fun z hz => @hq (n,z) ⟨hj, (subD (seg hz)).1.1⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Rigid
