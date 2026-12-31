module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.BoxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Light.Transverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Recognize.Maximizer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit.LorGlobalLimit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Proof of BoxTheory

1. Double-null causal convexity
2. Both directions of causal stability on the closed core
3. Affine causal segments with rigidity and shortcut applications
4. Paint and stability of the cut
5. Persistence of split arrivals

The argument uses C¹ regularity through the face, in exact double-null gauge
on an open domain: this allows ordinary push-up (even at box corners).

A key point in §3 is transversality of an arrival at depth zero (see
`Light.Transverse` for that fact for affine causal geodesics). We prove
existence of affine causal segments all the way to the face as needed
for this — and also for the finer optics and fan analysis in other
files. In positive depth we have existence of maximizing geodesics; to
reach the boundary we use C¹ metric regularity, hence compactness
of affinely parametrized segments; and some short causal arguments
to ensure we can approximate using only positive depths. This gives
in particular a shortcut lemma for a corner consisting of two null
legs (arrival at the face, continued along its generator).

For the compactness arguments in §§2, 4, 5 we often present the convergence
proofs directly (using ultrafilters), then deduce the properties of a
single Box as a special case.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Joint.Cut.Box
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Metric
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {B : Box} {x y z : V 4} {ι : Type} {l : Filter ι}

local notation "τ" => Far.t - Far.y

private lemma nzlim : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

section
open SmoothBranching.Cone.Extensions

/-! ## 1. Double-null causal convexity -/

lemma RegularAt.limit {A : ι → Box} {X : ι → V 4} (r : B.RegularAt x)
    (h : ∀ᶠ i in l, (A i).RegularAt (X i))
    (hx : Tendsto X l (𝓝 x))
    (hm : Tendsto (fun i => (A i).g.mat (X i)) l (𝓝 (B.g.mat x))) :
    B.g.ConeLimit l (fun i => (A i).g) X x := by
  rw [Lor.coneLimit_flat, r.cone]
  refine ⟨r.dn.good, hx, ?_⟩
  have t := (Far.contDiffAt_dt (k := 1) r.dn.sp_ne).continuousAt.tendsto.comp hx
  have y := (Far.contDiffAt_dy (k := 1) r.dn.sp_ne).continuousAt.tendsto.comp hx
  refine (hm.cone_ofTemporal (t.sub y) r.dn.toLorentz r.dn.neg
    (h.mono fun _ i => i.dn.isSymm)).congr' (h.mono fun _ i => i.cone.symm)

lemma domain_reg' (B : Box) : B.g.Regular 1 B.domain := by
  rw [Lor.regular_flat, Lor.goodOn_iff_coneLimit]
  refine ⟨fun x hx => ?_, isOpen_interior, fun _ hx => (regularAt hx).c1.contDiffWithinAt⟩
  exact (regularAt hx).limit (A := fun _ => B)
    (eventually_mem_nhdsWithin.mono fun _ => regularAt) nhdsWithin_le_nhds
    (regularAt hx).c1.continuousAt.continuousWithinAt

lemma c2_reg' (B : Box) : B.g.Regular 2 (B.domain ∩ {x | 0 < x 0}) :=
  Lor.regular_flat.mpr ⟨B.domain_reg'.toGoodOn.mono inter_subset_left,
    isOpen_interior.inter (isOpen_lt continuous_const (continuous_apply _)),
    fun _ hx => ((regularAt hx.1).c2 hx.2).contDiffWithinAt⟩

lemma cdτ (hx : sp x ≠ 0) : ContDiffAt ℝ 1 τ x :=
  (Far.contDiffAt_t hx).sub (Far.contDiffAt_y hx)

lemma dτ (hx : sp x ≠ 0) (v : V 4) :
    fderiv ℝ τ x v = (Far.dt x - Far.dy x) ⬝ᵥ v := by
  rw [fderiv_sub (Far.differentiableAt_t hx) (Far.differentiableAt_y hx),
    sub_apply, Far.fderiv_t, Far.fderiv_y, sub_dotProduct]

lemma temporalD (B : Box) : B.g.TemporalOn τ B.domain := by
  intro x hx
  have r := regularAt hx
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (cdτ r.dn.sp_ne), fun v => ?_⟩
  rw [jac_mulVec, Lor.causal, r.cone]
  intro h n
  change 0 < fderiv ℝ τ x v
  rw [dτ r.dn.sp_ne]
  exact r.dn.temporal v h n

lemma test {f : V 4 → ℝ} (hc : ContDiffAt ℝ 1 f x)
    (hp : ∀ v, (B.g.cone x).causal v → 0 ≤ fderiv ℝ f x v) :
    B.g.WTimeAt f x := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hc, fun v h => ?_⟩
  rw [jac_mulVec]
  exact hp v h

public lemma monoD (c : B.g.Causal B.domain x y) : Far.t x ≤ Far.t y := by
  refine c.test_le fun x hx => ?_
  have r := regularAt hx
  apply test (Far.contDiffAt_t r.dn.sp_ne)
  intro v
  rw [r.cone, Far.fderiv_t]
  exact r.dn.mono_dt v

lemma antiD (c : B.g.Causal B.domain x y) : Far.y y ≤ Far.y x := by
  apply neg_le_neg_iff.mp
  refine c.test_le (f := -Far.y) fun x hx => ?_
  have r := regularAt hx
  apply test (f := -Far.y) (Far.contDiffAt_y r.dn.sp_ne).neg
  intro v
  rw [r.cone, fderiv_neg, neg_apply, Far.fderiv_y, ← neg_dotProduct]
  exact r.dn.mono_neg_dy v

lemma depthD (c : B.g.Causal B.domain x y) (hy : 0 ≤ y 0) : y 0 ≤ x 0 := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (Far.t x))
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (monoD c)) hy).trans (antiD c)

lemma earlier (c : B.g.Causal B.domain x y) (my : y ∈ B.core)
    (hx : x 0 ≤ B.G) : x ∈ B.core :=
  ⟨(regularAt c.left_mem).dn.sp_ne,
    ⟨my.2.1.1.trans (depthD c my.2.1.1), hx⟩, (monoD c).trans my.2.2⟩

lemma convex' (hx : x ∈ B.core) (hz : z ∈ B.core)
    (c : B.g.Causal B.domain x y) (d : B.g.Causal B.domain y z) :
    y ∈ B.core := by
  have v := hz.2.1.1.trans (depthD d hz.2.1.1)
  exact earlier d hz ((depthD c v).trans hx.2.1.2)

lemma maps_core {p : ℝ → V 4} (h : B.g.CausalOn p (Icc 0 1))
    (m : MapsTo p (Icc 0 1) B.domain) (hx : p 0 ∈ B.core) (hz : p 1 ∈ B.core) :
    MapsTo p (Icc 0 1) B.core :=
  fun _ ht => convex' hx hz (h.causal_of_le m ht.1 (Icc_subset_Icc le_rfl ht.2))
    (h.causal_of_le m ht.2 (Icc_subset_Icc ht.1 le_rfl))

lemma chron' [Lor.PathTheory] (hx : x ∈ B.core) (hy : y ∈ B.core)
    (c : B.g.Chron B.domain x y) : B.Chron x y := by
  obtain ⟨p, h, m, rfl, rfl⟩ := c
  exact ⟨p, h, maps_core (h.causalOn fun _ ht => B.domain_reg'.good _ (m ht)) m hx hy, rfl, rfl⟩

namespace Regular
variable (h : B.Regular)
include h

lemma goodCore : B.g.GoodOn B.core := B.domain_reg'.toGoodOn.mono h.through

lemma temporal' : B.g.TemporalOn τ B.core := B.temporalD.mono h.through

lemma mono' (c : B.Causal x y) : Far.t x ≤ Far.t y := monoD (c.mono h.through)
lemma anti' (c : B.Causal x y) : Far.y y ≤ Far.y x := antiD (c.mono h.through)

lemma push [Lor.PathTheory] [Lor.PushAPI] : B.g.PushUp B.core where
  left c d := chron' c.left_mem d.right_mem
    (B.domain_reg'.pushUp.left (c.mono h.through) (d.mono h.through))
  right c d := chron' c.left_mem d.right_mem
    (B.domain_reg'.pushUp.right (c.mono h.through) (d.mono h.through))

end Regular

lemma along (hx : x ∈ B.core) {s} (hs : s ∈ Icc 0 B.G) : tx s (sp x) ∈ B.core := by
  refine ⟨?_, hs, ?_⟩
  · rw [sp_tx]; exact hx.1
  · rw [Far.t, sp_tx]; exact hx.2.2

namespace Regular
variable (h : B.Regular)
include h

lemma vertical [Lor.PathTheory] (hx : x ∈ B.core) (hy : y ∈ B.core)
    (he : sp x = sp y) (le : y 0 ≤ x 0) : B.Causal x y := by
  let p s := tx (-s) (sp x)
  have m : MapsTo p (Icc (-x 0) (-y 0)) B.core := fun s hs =>
    along hx ⟨hy.2.1.1.trans (le_neg.mpr hs.2), (neg_le.mpr hs.1).trans hx.2.1.2⟩
  have d (s) : HasDerivAt p (-(Pi.single 0 1)) s := by
    simpa only [neg_one_smul] using! (hasDerivAt_tx_left' (-s) (sp x)).scomp s (hasDerivAt_neg s)
  rw [show y = p (-y 0) by simp [p, he, tx_sp]]
  nth_rw 1 [show x = p (-x 0) by simp [p, tx_sp]]
  refine Lor.Causal.of_deriv (neg_le_neg le) (fun _ _ => (d _).differentiableAt) m fun s hs => ?_
  have r := h.atCore (m hs)
  rw [(d _).deriv, Lor.causal, r.cone]
  exact r.dn.causal_neg_Y

lemma contFace (p : ℝ × sph 2) (hp : p.1 ≤ B.last) :
    ContinuousAt (fun q : ℝ × sph 2 => B.face q.1 q.2) p := by
  let b := sph.side p.2
  let e := sph.stereo (n := 2) b
  have m : p.2 ∈ e.source := (sph 2).mem _
  refine ((h.pos_cd b (p.1, e p.2) hp).continuousAt.comp (x := p)
    (continuousAt_fst.prodMk ((e.continuousAt m).comp continuousAt_snd))).congr ?_
  filter_upwards [continuousAt_snd (p := p) (e.open_source.mem_nhds m)] with q mq
  exact congrArg (B.face q.1) (e.left_inv mq)

lemma onFace (hx : x ∈ B.core) (hz : x 0 = 0) : ∃ θ, B.face (Far.t x) θ = x :=
  image_subset_range _ _ ((h.charts _ hx.2.2).surjOn ⟨hx, hz, rfl⟩)

end Regular

def late (B : Box) (s : ℝ) := B.core ∩ {x | s ≤ Far.t x}

lemma t_tx (s) (x : V 4) : Far.t (tx s (sp x)) = Far.t x := by simp [Far.t]

lemma Regular.compact (h : B.Regular) (s) : IsCompact (B.late s) := by
  let f (q : ℝ × ℝ × sph 2) := tx q.1 (sp (B.face q.2.1 q.2.2))
  have hc : ContinuousOn f (Icc 0 B.G ×ˢ Icc s B.last ×ˢ univ) := fun q mq =>
    (continuousAt_fst.tx (continuous_sp.continuousAt.comp
      ((h.contFace q.2 mq.2.1.2).comp continuousAt_snd))).continuousWithinAt
  suffices f '' Icc 0 B.G ×ˢ Icc s B.last ×ˢ univ = B.late s by
    exact this ▸ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).image_of_continuousOn hc
  ext x
  constructor
  · rintro ⟨⟨a, t, θ⟩, ⟨ma, ⟨le, ht⟩, _⟩, rfl⟩
    exact ⟨along (h.face_mem ht θ) ma, le.trans_eq (((t_tx _ _).trans (h.t_face ht θ)).symm)⟩
  · rintro ⟨hx, le⟩
    obtain ⟨θ, e⟩ := h.onFace (along hx (s := 0) ⟨le_rfl, h.G_pos.le⟩) rfl
    rw [t_tx] at e
    exact ⟨(x 0, Far.t x, θ), ⟨hx.2.1, ⟨le, hx.2.2⟩, trivial⟩, by simp [f, e, tx_sp]⟩

lemma Regular.toLate (h : B.Regular) (c : B.Causal x y) {s} (le : s ≤ Far.t x) :
    B.g.Causal (B.late s) x y :=
  c.restrict fun _ d _ => ⟨d.right_mem, le.trans (h.mono' d)⟩

/-! ## 2. Causal stability -/

variable {A : ι → Box}

lemma Regular.constant (h : B.Regular) (l : Filter ι) :
    MetricConv l (fun _ => B) B where
  same := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  mat _ hx := (h.atCore hx).c1.continuousAt.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  label p hp := by
    have c := (h.contFace p hp.le).sp
    simp only [face, sp_tx] at c
    exact c.tendsto.comp tendsto_snd

namespace MetricConv

lemma cores (k : MetricConv l A B) : ∀ᶠ i in l, (A i).core = B.core :=
  k.same.mono fun _ e => by rw [core, e.1, e.2]; rfl

variable (k : MetricConv l A B) (h : B.Regular) (ev : ∀ᶠ i in l, (A i).Regular)
include k h ev

lemma limit (hx : x ∈ B.core) :
    B.g.ConeLimit (l ×ˢ 𝓝[B.core] x) (fun p => (A p.1).g) Prod.snd x := by
  refine (h.atCore hx).limit (A := A ∘ Prod.fst) ?_
    (tendsto_snd.mono_right nhdsWithin_le_nhds) (k.mat x hx)
  filter_upwards [tendsto_fst.eventually ev, tendsto_fst.eventually k.cores,
    tendsto_snd.eventually eventually_mem_nhdsWithin] with p r e m
  exact r.atCore (e.symm ▸ m)

lemma causal [Lor.PathTheory] [l.NeBot]
    {a b : ι → V 4} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (c : ∀ᶠ i in l, (A i).Causal (a i) (b i)) : B.Causal x y := by
  have mx : x ∈ B.core := B.isClosed_core.mem_of_tendsto ha
    ((c.and k.cores).mono fun _ e => e.2 ▸ e.1.left_mem)
  obtain ⟨s, lt⟩ := exists_lt (Far.t x)
  have sub : B.late s ⊆ B.core := inter_subset_left
  refine (Lor.Limit.causal_limit (G := fun i => (A i).g) (h.goodCore.mono sub) (h.compact _)
    (h.temporal'.mono sub)
    (fun x hx => (k.limit h ev hx.1).mono (prod_mono le_rfl (nhdsWithin_mono x sub)))
    ?_ ha hb ?_).mono sub
  · filter_upwards [ev, k.cores] with i r e
    have v : B.late s ⊆ (A i).core := by rwa [e]
    exact ⟨r.goodCore.mono v, r.temporal'.mono v⟩
  · filter_upwards [ev, k.cores, c,
      ((Far.differentiableAt_t mx.1).continuousAt.tendsto.comp ha).eventually (lt_mem_nhds lt)]
      with i r e d le
    have eq : (A i).late s = B.late s := by rw [late, e]; rfl
    exact eq ▸ r.toLate d (le_of_lt le)

end MetricConv

lemma Regular.closed [Lor.PathTheory] (h : B.Regular) :
    IsClosed {p : V 4 × V 4 | B.Causal p.1 p.2} :=
  isClosed_iff_forall_filter.mpr fun _ l _ c le =>
    (h.constant l).causal h (Eventually.of_forall fun _ => h)
      (continuous_fst.continuousAt.tendsto.mono_left le)
      (continuous_snd.continuousAt.tendsto.mono_left le) (le_principal_iff.mp c)

lemma core_seg [Lor.PathTheory] (hx : x ∈ B.core) (hy : y ∈ B.core)
    (m : segment ℝ x y ⊆ B.domain)
    (v : ∀ z ∈ segment ℝ x y, B.g.time z (y - x)) : segment ℝ x y ⊆ B.core := by
  rw [segment_eq_image_lineMap] at *
  refine mapsTo_iff_image_subset.mp (maps_core ?_ (mapsTo_iff_image_subset.mpr m)
    (by simpa) (by simpa))
  apply Lor.CausalOn.of_deriv (fun _ _ => AffineMap.hasDerivAt_lineMap.differentiableAt)
  intro t ht
  rw [AffineMap.hasDerivAt_lineMap.deriv]
  exact (B.domain_reg'.good _ (m ⟨t, ht, rfl⟩)).causal_of_time (v _ ⟨t, ht, rfl⟩)

namespace Converges
variable (k : Converges l A B)
include k

lemma comp {ι' : Type} {l' : Filter ι'} {f : ι' → ι} (hf : Tendsto f l' l) :
    Converges l' (A ∘ f) B where
  ref_good := k.ref_good
  eventually_good := hf.eventually k.eventually_good
  same := hf.eventually k.same
  mat x hx := (k.mat x hx).comp (hf.prodMap tendsto_id)
  label p hp := (k.label p hp).comp (hf.prodMap tendsto_id)
  gate := ⟨fun _ o s => hf.eventually (k.gate.upper _ o s),
    fun z m lt _ hn => hf.eventually (k.gate.lower z m lt _ hn)⟩

lemma regs : ∀ᶠ i in l, (A i).Regular :=
  k.eventually_good.mono fun _ r => r.toRegular

lemma stable [Lor.PathTheory] (c : B.Chron x y) :
    ∃ S ∈ 𝓝[B.core] x, ∃ T ∈ 𝓝[B.core] y,
      ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ T, (A i).Chron x y := by
  have h := k.ref_good.toRegular
  apply c.stable_of_local _ (fun _ _ _ _ => Lor.Chron.trans)
  intro x hx v hv
  obtain ⟨g, _, lim⟩ := Lor.coneLimit_flat.mp (k.limit h k.regs hx)
  obtain ⟨D, hD, Vv, hV, sub⟩ := mem_nhds_prod_iff.mp
    (Cone.isOpen_time.mem_nhds (x := (B.g.cone x, v)) ⟨g, hv⟩)
  obtain ⟨I, hI, S, hS, conv⟩ := mem_prod_iff.mp (lim hD)
  obtain ⟨W, hW, sW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  have n := B.domain_reg'.isOpen.mem_nhds (h.through hx)
  obtain ⟨r, hr, sr⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hW (inter_mem n (B.domain_reg'.toGoodOn.continuousOn.continuousAt n hD)))
  refine ⟨ball x r ∩ B.core, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))
    self_mem_nhdsWithin, Vv, hV, ?_⟩
  filter_upwards [hI, k.cores] with i hi e
  intro y hy z hz a pos ha
  have time (c : Cone 4) (hc : c ∈ D) : c.time (z - y) := by
    obtain ⟨gc, t⟩ := sub (a := (c, a • (z - y))) ⟨hc, ha⟩
    exact (gc.time_smul_iff pos).mp t
  have m := ((convex_ball x r).segment_subset hy.1 hz.1).trans sr
  have seg := core_seg hy.2 hz.2 (fun _ w => (m w).2.1) (fun _ w => time _ (m w).2.2)
  exact Lor.Chron.of_segment (by rwa [e]) (fun q w =>
    time _ (conv (a := (i, q)) ⟨hi, sW ⟨(m w).1, seg w⟩⟩))

end Converges

lemma Good.constConv (h : B.Good) (l : Filter ι) : Converges l (fun _ => B) B where
  toMetricConv := h.constant l
  ref_good := h
  eventually_good := Eventually.of_forall fun _ => h
  gate := ⟨fun _ _ sub => Eventually.of_forall fun _ => sub,
    fun _ m _ _ n => Eventually.of_forall fun _ => ⟨_, m, mem_of_mem_nhds n⟩⟩

end

section

open Light
open scoped unitInterval

/-! ## 3. Causal segments -/

variable {K : Set (V 4)} {g : Lor (flat 4)} {a : Light.Arc} {s t : ℝ}

public lemma Light.Beam.split [Lor.PathTheory] (w : Beam g K a) (t : ℝ) :
    g.Causal K (a.x 0) (a.x t) ∧ g.Causal K (a.x t) (a.x 1) := by
  have h : g.CausalOn a.x I := Lor.CausalOn.of_hasVelWithinAt fun _ hs =>
    ⟨_, hasVelWithinAt_flat_iff.mpr (w.dx hs), w.causal _⟩
  have m : MapsTo a.x I K := fun _ _ => w.mem _
  let p := pathProj t
  rw [show a.x t = a.x p by rw [Arc.x, Arc.x, pathProj_coe]]
  exact ⟨h.causal_of_le m p.2.1 (Icc_subset_Icc le_rfl p.2.2),
    h.causal_of_le m p.2.2 (Icc_subset_Icc p.2.1 le_rfl)⟩

open SmoothBranching.Cau.Plus.Recognize in
private lemma beam_interior [Lor.NormalAPI] [Lor.GeoAPI] [Lor.PathTheory] [Lor.PushAPI]
    (hg : g.Regular 2 K) (hs : g.StronglyCausal K) (c : g.Causal K x y)
    {S} (hc : IsCompact S) (hk : S ⊆ K) (h : between g K x y ⊆ S) :
    ∃ a, Beam g K a ∧ a.x 0 = x ∧ a.x 1 = y := by
  obtain ⟨v, rfl, ve, vl, vc, -⟩ := exists_longest hg hs c hc hk h
  let p := g.flow K v
  have l {t} (ht : t ∈ I) := vl.of_mem (Icc_subset_uIcc ht)
  let q (t : ℝ) : Phase := ((p t).base, (p t).vec)
  have d (t) (ht : t ∈ I) : HasDerivWithinAt q (spray g (q t)) I t :=
    let h := (g.geoOn_flat_iff.mp ((hg.geoOn_flow _).mono (fun _ => l))) t ht
    h.1.prodMk h.2
  let a : Light.Arc := ⟨_, continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn q I from fun t ht => (d t ht).continuousWithinAt)⟩
  have h (t : ℝ) (ht : t ∈ I) : a.x t = (p t).base :=
    congrArg (fun s => (a s).1) (pathProj_coe ⟨t, ht⟩)
  exact ⟨a, ⟨fun t => (l (pathProj t).2).pos_mem,
      fun t => ((l (pathProj t).2).flow_causal_iff hg).mpr vc,
      pathDeriv_mk (fun t => d t t.2) (fun _ => rfl)⟩,
    (h _ unitInterval.zero_mem).trans (g.pos_zero ..), (h _ unitInterval.one_mem).trans ve⟩

variable [Lor.PathTheory]

namespace Regular

variable (h : B.Regular)
include h

/-- A point in the diamond, as close to the start as needed and
away from the entry gate. -/
private lemma trim (c : B.Causal x y) (hy : y 0 < B.G) {S : Set (V 4)}
    (o : IsOpen S) (m : x ∈ S) :
    ∃ z ∈ S, z 0 < B.G ∧ B.Causal x z ∧ B.Causal z y := by
  rcases c.left_mem.2.1.2.eq_or_lt with e|l
  swap
  · exact ⟨x, m, l, .refl c.left_mem, c⟩
  obtain ⟨W, u, w, sub⟩ := normal_exists_closure_subset isClosed_singleton o
    (singleton_subset_iff.mpr m)
  have wx := w (mem_singleton x)
  rcases c.exit_or u wx with d|⟨z,f,cz,d⟩
  · exact ⟨y, sub (subset_closure d.right_mem.2), hy, c, .refl c.right_mem⟩
  have c := cz.mono inter_subset_left
  refine ⟨z, sub f.1, c.right_mem.2.1.2.lt_of_ne (fun ez => ?_), c, d⟩
  -- A causal path cannot have distinct endpoints on the gate.
  have l := c.temporal_lt h.goodCore h.temporal' (fun e => f.2 (by rw [u.interior_eq, ← e]; exact wx))
  have a := h.anti' c
  rw [Far.y, Far.y, e, ez] at a
  have te := (h.mono' c).antisymm (Real.exp_le_exp.mp (le_of_mul_le_mul_right a h.G_pos))
  simp only [Pi.sub_apply, Far.y, te, ez, e, lt_self_iff_false] at l

/-- Approximate a causal pair with second point y on the face by causal pairs
at positive depth. After trimming the path, the first point has depth < G.
Move that point a bit to its past; then it is timelike-related also to points
approaching y on the same vertical line. -/
private lemma approx [Lor.PushAPI] (c : B.Causal x y) :
    ∃ᶠ p in 𝓝 (x, y), B.Causal p.1 p.2 ∧ 0 < p.2 0 := by
  intro no
  have my := c.right_mem
  rcases my.2.1.1.eq_or_lt with e|pos
  swap
  · exact no.self_of_nhds ⟨c, pos⟩
  obtain ⟨S, T, o, xs, u, yt, sub⟩ := mem_nhds_prod_iff'.mp no
  obtain ⟨z, zs, lt, -, cy⟩ := h.trim c (e ▸ h.G_pos) o xs
  have g := B.domain_reg'
  obtain ⟨a, az, sa, la⟩ := ((g.toGoodOn.frequent_chron
    (g.isOpen.mem_nhds (h.through cy.left_mem))).2.and_eventually
      ((o.inter (isOpen_lt (continuous_apply _) continuous_const)).mem_nhds ⟨zs, lt⟩)).exists
  have ay := g.pushUp.left az (cy.mono h.through)
  have ev := (ay.eventually_right g.toGoodOn g.isOpen).and (u.eventually_mem yt)
  -- Hence it reaches also points on the positive vertical entering y.
  have t : Tendsto (fun t => tx t (sp y)) (𝓝[>] 0) (𝓝 y) := by
    have f := continuous_id'.tx (continuous_const (y := sp y))
    simpa only [e, tx_sp] using! (f.tendsto 0).comp nzlim
  obtain ⟨s, ⟨ab, bt⟩, l⟩ := ((t.eventually ev).and (Ioo_mem_nhdsGT h.G_pos)).exists
  let b := tx s (sp y)
  have mb : b ∈ B.core := along my ⟨l.1.le, l.2.le⟩
  have ma := earlier (ab.causal g.toGoodOn) mb (le_of_lt la)
  exact sub (a := (a, b)) ⟨sa, bt⟩ ⟨(chron' ma mb ab).causal h.goodCore, l.1⟩

private lemma restrictLate {a} (wa : Beam B.g B.core a)
    (l : s ≤ Far.t (a.x 0)) :
    Beam B.g (B.late s) a :=
  { wa with mem := fun t => ⟨wa.mem t, l.trans (h.mono' (wa.split t).1)⟩ }

omit [Lor.PathTheory] in
private lemma compactBeam (s) : IsCompact {a | Beam B.g (B.late s) a} :=
  beam_compact B.domain_reg' (h.compact s) (fun _ m => h.through m.1)
    (h.temporal'.mono inter_subset_left)

lemma ne (wa : Beam B.g B.core a)
    (hne : a.x 0 ≠ a.x 1) (ht : t ∈ I) : a.v t ≠ 0 :=
  (h.restrictLate wa le_rfl).ne B.domain_reg' (h.compact _) (fun _ m => h.through m.1)
    (h.temporal'.mono inter_subset_left) hne ht

variable [Lor.NormalAPI] [Lor.GeoAPI]

private lemma of_positive [Lor.PushAPI] (c : B.Causal x y) (l : 0 < y 0) :
    ∃ a, Beam B.g B.core a ∧ a.x 0 = x ∧ a.x 1 = y := by
  let : Lor.LimitAPI := Lor.Limit.api
  have hs := (B.temporalD.mono inter_subset_left).stronglyCausal B.c2_reg'.toGoodOn
  obtain ⟨a, wa, rfl, rfl⟩ := beam_interior B.c2_reg' hs
    ((c.mono h.through).restrict fun _ _ d => ⟨d.left_mem, l.trans_le (depthD d l.le)⟩)
    ((h.compact (Far.t x)).inter_right
      (isClosed_le continuous_const (continuous_apply 0)))
    (fun _ m => ⟨h.through m.1.1, l.trans_le m.2⟩)
    (fun _ p =>
      let d := p.1.mono inter_subset_left
      let e := p.2.mono inter_subset_left
      ⟨⟨convex' c.left_mem c.right_mem d e, monoD d⟩, depthD e l.le⟩)
  refine ⟨a, { wa with mem := ?_ }, rfl, rfl⟩
  exact fun t => convex' c.left_mem c.right_mem ((wa.split t).1.mono inter_subset_left)
    ((wa.split t).2.mono inter_subset_left)

/-- Every causally related pair in the closed
core is joined by an affine causal segment, possibly constant. -/
public lemma beam [Lor.PushAPI] (c : B.Causal x y) :
    ∃ a, Beam B.g B.core a ∧ a.x 0 = x ∧ a.x 1 = y := by
  obtain ⟨s, l⟩ := exists_lt (Far.t x)
  -- Closedness on a late slab thanks to compactness.
  have ct : ContinuousAt (fun p => Far.t p.1) (x, y) :=
    (Far.differentiableAt_t c.left_mem.1).continuousAt.comp_of_eq (f := Prod.fst)
      continuousAt_fst rfl
  have ends : Continuous (fun a : Light.Arc => (a.x 0, a.x 1)) :=
    (continuous_eval_const _).fst.prodMk (continuous_eval_const _).fst
  obtain ⟨a, wa, e⟩ := ((h.compactBeam s).image ends).isClosed.mem_of_frequently_of_tendsto
    (((h.approx c).and_eventually (ct.eventually (eventually_gt_nhds l))).mono
      (by rintro ⟨v, w⟩ ⟨⟨c, p⟩, l⟩
          obtain ⟨a, wa, e, f⟩ := h.of_positive c p
          exact ⟨a, h.restrictLate wa (e.symm ▸ l.le), Prod.ext e f⟩)) tendsto_id
  exact ⟨a, { wa with mem := fun t => (wa.mem t).1 },
    congrArg Prod.fst e, congrArg Prod.snd e⟩

end Regular

/-! ### Timelike perturbation -/

public lemma Regular.null [Lor.PushAPI] (h : B.Regular) (wa : Beam B.g B.core a)
    (n : ¬ B.Chron (a.x 0) (a.x 1)) (ht : t ∈ I) :
    bil (B.g.mat (a.x t)) (a.v t) (a.v t) = 0 := by
  have no {s t} (c : B.g.Chron B.domain (a.x s) (a.x t)) :=
    n (h.push.right (wa.split s).1 (h.push.left (chron' (wa.mem s) (wa.mem t) c) (wa.split t).2))
  rcases (wa.causal t).1.eq_or_lt with e|l
  · exact e
  have g := B.domain_reg'
  obtain ⟨U, u, D, d, c⟩ := g.toGoodOn.chron_displacement'
    (g.isOpen.mem_nhds (h.through (wa.mem t)))
    ((h.goodCore.good _ (wa.mem t)).time_of_causal (wa.causal t) l)
  have : (𝓝[I \ {t}] t).NeBot :=
    accPt_principal_iff_nhdsWithin.mp (uniqueDiffOn_Icc zero_lt_one t ht).accPt
  obtain ⟨s, ⟨⟨_, ne⟩, ms⟩, slope⟩ := Filter.nonempty_of_mem (inter_mem
    (inter_mem self_mem_nhdsWithin ((wa.dx ht).continuousWithinAt.mono sdiff_subset u))
    ((hasDerivWithinAt_iff_tendsto_slope.mp (wa.dx ht)) d))
  rcases lt_or_gt_of_ne ne with l|l
  · rw [mem_preimage, slope_comm] at slope
    exact (no (c _ ms _ (mem_of_mem_nhds u) _ (inv_pos.mpr (sub_pos.mpr l)) slope)).elim
  · exact (no (c _ (mem_of_mem_nhds u) _ ms _ (inv_pos.mpr (sub_pos.mpr l)) slope)).elim

namespace Light
variable {A : ι → Arc} {X Y : ι → V 4} {d : V 4} {S : ι → ℝ}

public lemma displace (hx : x ∈ B.domain)
    (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 x))
    (pos : ∀ᶠ i in l, 0 < S i) (hd : B.g.time x d)
    (lim : Tendsto (fun i => (S i)⁻¹ • (Y i - X i)) l (𝓝 d)) :
    ∀ᶠ i in l, B.g.Chron B.domain (X i) (Y i) := by
  obtain ⟨_, mx, _, md, c⟩ := B.domain_reg'.toGoodOn.chron_displacement'
    (B.domain_reg'.isOpen.mem_nhds hx) hd
  filter_upwards [hX mx, hY mx, pos, lim md] with i m n p v using c _ m _ n _ (inv_pos.mpr p) v

omit [Lor.PathTheory] in
lemma tilt {c : Cone 4} {v : V 4} (g : c.Good) (vc : c.causal v)
    (p : bil c.g v d < 0) :
    ∃ L : ℝ, 0 < L ∧ c.time (L • v + d) := by
  have ne : v ≠ 0 := by rintro rfl; rw [bil_zero_left] at p; exact lt_irrefl _ p
  obtain ⟨L, h⟩ := exists_gt (max 0 (bil c.g d d / -(2 * bil c.g v d)))
  obtain ⟨l, h⟩ := max_lt_iff.mp h
  refine ⟨L, l, (g.time_iff_of_causal vc ne).mpr ⟨?_, ?_⟩⟩
  · rw [bil_add_self g.isSymm, bil_smul_smul, add_assoc]
    apply add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) vc.1)
    rw [bil_smul_left, mul_left_comm 2, add_comm, ← lt_neg_iff_add_neg, ← mul_neg]
    exact (div_lt_iff₀ (neg_pos.mpr (mul_neg_of_pos_of_neg zero_lt_two p))).mp h
  · rw [bil_add_right, bil_smul_right]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos l.le vc.1) p

omit [Lor.PathTheory] in
-- Secant at time t in a varying segment converges to the
-- velocity at t in the limiting segment, by uniform velocity
-- convergence.
private lemma slope_arc (wa : Beam g K a)
    (lim : Tendsto A l (𝓝 a)) (ev : ∀ᶠ i in l, Beam g K (A i)) (ht : t ∈ I)
    (hs : Tendsto S l (𝓝[I \ {t}] t)) :
    Tendsto (fun i => slope (A i).x t (S i)) l (𝓝 (a.v t)) := by
  refine ((hasDerivWithinAt_iff_tendsto_slope.mp (wa.dx ht)).comp hs).congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun i => ‖a - A i‖) l (𝓝 0) by
      simpa using ((tendsto_const_nhds (x := a)).sub lim).norm)
  filter_upwards [ev, (tendsto_nhdsWithin_iff.mp hs).2] with i w p
  rw [Function.comp_apply, dist_eq_norm, slope_def_module, slope_def_module, ← smul_sub,
    sub_sub_sub_comm,
    norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr p.2)), mul_comm]
  exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ h => (wa.dx h).sub (w.dx h))
    (fun _ _ => (le_max_right _ _).trans ((a - A i).norm_coe_le_norm _))
    ht p.1

/-- Timelike perturbation off the endpoint of a causal segment.
Allow the segment itself to vary simultaneously. -/
public lemma kick [Lor.PushAPI]
    (wa : Beam B.g B.core a) (h : B.Regular)
    (neg : bil (B.g.mat (a.x 1)) (a.v 1) d < 0)
    (hA : Tendsto A l (𝓝 a)) (ev : ∀ᶠ i in l, Beam B.g B.core (A i))
    (hY : Tendsto Y l (𝓝 (a.x 1))) (hS : Tendsto S l (𝓝[>] 0))
    (lim : Tendsto (fun i => (S i)⁻¹ • (Y i - (A i).x 1)) l (𝓝 d)) :
    ∀ᶠ i in l, B.g.Chron B.domain ((A i).x 0) (Y i) := by
  have g := h.goodCore.good _ (wa.mem 1)
  obtain ⟨L, p, tm⟩ := tilt g (wa.causal 1) neg
  obtain ⟨hs, pos⟩ := tendsto_nhdsWithin_iff.mp hS
  let t i := 1 - S i * L
  -- From t to the new endpoint Y the scaled displacement tends
  -- to d plus L times the velocity; L makes this future timelike.
  have lt : Tendsto t l (𝓝 1) := by simpa using (hs.mul_const L).const_sub 1
  have lt' : Tendsto t l (𝓝[I \ {1}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨lt, ?_⟩
    filter_upwards [pos, lt.eventually (eventually_gt_nhds zero_lt_one)] with i hi pi
    have l := sub_lt_self 1 (mul_pos hi p)
    exact ⟨⟨pi.le, l.le⟩, l.ne⟩
  have e : ∀ᶠ i in l, B.g.Chron B.domain ((A i).x (t i)) (Y i) := by
    apply displace (h.through (wa.mem 1))
      ((Arc.cx.tendsto _).comp (hA.prodMk_nhds lt)) hY pos tm
    refine (((slope_arc wa hA ev unitInterval.one_mem lt').const_smul L).add lim).congr fun i => ?_
    rw [slope_comm, slope_def_module, smul_smul, show 1 - t i = S i * L from sub_sub_cancel ..,
      mul_inv_rev, mul_inv_cancel_left₀ p.ne', add_comm, ← smul_add, sub_add_sub_cancel]
    rfl
  exact (ev.and e).mono fun _ q =>
    B.domain_reg'.pushUp.right ((q.1.split _).1.mono h.through) q.2

end Light

/-! ### Application to the optical foliations -/

variable {θ : sph 2}

def N (B : Box) (x) := Far.N (B.g.mat x) x

omit [Lor.PathTheory] in
lemma face0 (B : Box) (s) (θ) : B.face s θ 0 = 0 := rfl

namespace Regular
variable (h : B.Regular)
include h

omit [Lor.PathTheory] in
lemma face_d (hs : s ≤ B.last) (θ : sph 2) :
    HasDerivAt (fun t => B.face t θ) (B.N (B.face s θ)) s := by
  obtain ⟨v, d, c, k⟩ : ∃ v, HasDerivAt (fun t => B.face t θ) v s ∧
      ∃ c, ∀ w, bil (B.g.mat (B.face s θ)) v w = c * w 0 := by
    obtain ⟨b, a, rfl⟩ : ∃ b a, (sph.stereo b).symm a = θ :=
      ⟨_, _, ((sph 2).chart θ).left_inv ((sph 2).mem θ)⟩
    have d := (h.pos_cd b (s, a) hs).differentiableAt (by decide)
    obtain ⟨c, _, k⟩ := h.gen b (s, a) hs
    exact ⟨_, d.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, a)) s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)), c, k⟩
  have r := (h.atCore (h.face_mem hs θ)).dn
  have dt := (Far.differentiableAt_t r.sp_ne).hasFDerivAt.comp_hasDerivAt s d
  rw [Far.fderiv_t] at dt
  have e := (uniqueDiffWithinAt_Iic s).eq_deriv _ dt.hasDerivWithinAt
    ((hasDerivAt_id s).hasDerivWithinAt.congr_of_mem
      (fun t (ht : t ≤ s) => h.t_face (ht.trans hs) θ) self_mem_Iic)
  have eq := k (Pi.single 0 1)
  rw [r.toLorentz.bil_comm, r.bil_Y, e, mul_one, Pi.single_eq_same, mul_one] at eq
  suffices v = B.N (B.face s θ) by exact this ▸ d
  refine ext_bil_left r.toLorentz.det_ne (fun w => ?_)
  rw [k, N, r.bil_N, face0, zero_mul, add_zero, eq]

lemma alongFace (le : s ≤ t) (ht : t ≤ B.last) (θ) :
    B.Causal (B.face s θ) (B.face t θ) := by
  refine Lor.Causal.of_deriv (q := fun s => B.face s θ) le
    (fun _ ha => (h.face_d (ha.2.trans ht) θ).differentiableAt)
    (fun _ ha => h.face_mem (ha.2.trans ht) θ) fun a ha => ?_
  have r := h.atCore (h.face_mem (ha.2.trans ht) θ)
  rw [(h.face_d _ θ).deriv, Lor.causal, r.cone]
  · exact r.dn.causal_N
  exact ha.2.trans ht

omit [Lor.PathTheory] in
private lemma dt (wa : Beam B.g B.core a) {r} (m : r ∈ I) :
    HasDerivWithinAt (Far.t ∘ a.x) (Far.dt (a.x r) ⬝ᵥ a.v r) I r := by
  rw [← Far.fderiv_t]
  exact (Far.differentiableAt_t (h.atCore (wa.mem r)).dn.sp_ne).hasFDerivAt.comp_hasDerivWithinAt r
    (wa.dx m)
/-- If the initial point is on the face, the segment stays there and must
follow the generator through that point by ODE uniqueness (we evolve
both curves driven by the same derivative of the temporal coordinate
on the face). -/
private lemma onFaceArc (wa : Beam B.g B.core a) (hs : s ≤ B.last)
    (e : a.x 0 = B.face s θ) :
    a.x 1 = B.face (Far.t (a.x 1)) θ := by
  let f := Far.t ∘ a.x
  let y r := B.face (f r) θ
  let p r := Far.dt (a.x r) ⬝ᵥ a.v r
  have dn r := (h.atCore (wa.mem r)).dn
  have cd {z : V 4 × ℝ} (m : z.1 ∈ B.core) :
      ContDiffAt ℝ 1 (fun z => z.2 • B.N z.1) z := by
    have g := h.atCore m
    have i := g.c1.matrix_inv g.dn.det_ne
    have dy := Far.contDiffAt_dy (k := 1) g.dn.sp_ne
    have n : ContDiffAt ℝ 1 B.N z.1 :=
      ((i.bil (Far.contDiffAt_dt g.dn.sp_ne) dy).inv g.dn.pos.ne').smul (i.matrix_mulVec dy)
    exact contDiffAt_snd.smul (n.comp z contDiffAt_fst)
  have zero {r} : a.x r 0 = 0 := by
    rw [← Far.y_eq_zero]
    have l := h.anti' (wa.split r).1
    rw [e, Far.y_eq_zero.mpr (B.face0 ..)] at l
    exact l.antisymm (Far.y_nonneg.mpr (wa.mem r).2.1.1)
  refine Light.unique (fun z => z.2 • B.N z.1) p (y := y) ?_ ?_ ?_ unitInterval.zero_mem ?_
    unitInterval.one_mem
  · intro r m
    have v : a.v r 0 = 0 := (uniqueDiffOn_Icc zero_lt_one r m).eq_deriv _
      (hasDerivWithinAt_pi.mp (wa.dx m) 0)
      ((hasDerivWithinAt_const ..).congr_of_mem (fun _ _ => zero) m)
    obtain ⟨k, eq⟩ := tangent_collinear (h.through (wa.mem r)) zero (wa.causal r).1 v
    have : p r = k := by
      unfold p
      rw [eq, dotProduct_smul, (dn r).dt_N, smul_eq_mul, mul_one]
    exact ⟨cd (wa.mem _), this.symm ▸ (eq ▸ wa.dx m)⟩
  · intro r m
    have l : f r ≤ B.last := (wa.mem r).2.2
    exact ⟨cd (h.face_mem l θ), (h.face_d l θ).scomp_hasDerivWithinAt r (h.dt wa m)⟩
  · exact fun r m =>
      ((Far.contDiffAt_dt (k := 1) (dn r).sp_ne).continuousAt.comp_continuousWithinAt
        (wa.dx m).continuousWithinAt).dotProduct (wa.dv m).continuousWithinAt
  · simp only [y, f, Function.comp_apply, e, h.t_face hs]

variable [Lor.NormalAPI] [Lor.GeoAPI] [Lor.PushAPI]

lemma faceRigidity {φ : sph 2} (hs : s ≤ B.last) (ht : t ≤ B.last) :
    B.Causal (B.face s θ) (B.face t φ) ↔ s ≤ t ∧ θ = φ := by
  refine ⟨fun c => ⟨?_, ?_⟩, by rintro ⟨le, rfl⟩; exact h.alongFace le ht _⟩
  · simpa only [h.t_face hs, h.t_face ht] using h.mono' c
  obtain ⟨a, wa, e, f⟩ := h.beam c
  have k := h.onFaceArc wa hs e
  rw [f, h.t_face ht] at k
  exact (h.charts _ ht).injOn (mem_univ _) (mem_univ _) k.symm

lemma axialRigidity (c : B.Causal x y) (e : Far.t x = Far.t y) :
    sp x = sp y := by
  obtain ⟨a, wa, rfl, rfl⟩ := h.beam c
  have eq (r) : Far.t (a.x r) = Far.t (a.x 0) :=
    ((h.mono' (wa.split r).2).trans_eq e.symm).antisymm (h.mono' (wa.split r).1)
  have b (r) (m : r ∈ I) : ‖sp (a.v r)‖ ≤ 0 := by
    have z := (uniqueDiffOn_Icc zero_lt_one r m).eq_deriv _ (h.dt wa m)
      ((hasDerivWithinAt_const ..).congr_of_mem (fun _ _ => eq _) m)
    have dn := (h.atCore (wa.mem r)).dn
    obtain ⟨k, ek⟩ := dn.collinear dn.causal_neg_Y.1 (by simp) (wa.causal r).1
      (by rw [bil_neg_left, dn.bil_Y, z, mul_zero, neg_zero])
    rw [ek, sp_smul, sp_neg, sp_single_zero, neg_zero, smul_zero, norm_zero]
  have k := (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ m => (wa.dx m).sp) b unitInterval.one_mem unitInterval.zero_mem
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at k

variable [CurvatureAPI]

omit [Lor.NormalAPI] [Lor.GeoAPI] [Lor.PushAPI] in
public lemma down (wa : Beam B.g B.core a)
    (hne : a.x 0 ≠ a.x 1) (pos : 0 < a.x 0 0) (ht : t ∈ I) :
    a.v t 0 < 0 :=
  wa.transverse h Subset.rfl pos ht (h.ne wa hne ht)

lemma approach' (hx : 0 < x 0) (c : B.Causal x y) :
    ∃ᶠ z in 𝓝 y, 0 < z 0 ∧ B.Causal x z ∧ B.Causal z y := by
  intro no
  rcases eq_or_ne x y with rfl | ne
  · exact no.self_of_nhds ⟨hx, c, c⟩
  obtain ⟨a, wa, rfl, rfl⟩ := h.beam c
  have d {s} (m : s ∈ I) := hasDerivWithinAt_pi.mp (wa.dx m) 0
  have hi := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc ..)
    (fun _ m => (d m).continuousWithinAt)
    (fun _ m => (d (interior_subset m)).mono interior_subset)
    (fun _ m => h.down wa ne hx (interior_subset m))
  have e := (wa.dx unitInterval.one_mem).continuousWithinAt no
  rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at e
  obtain ⟨s, m, f⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT zero_lt_one)
    (nhdsWithin_mono _ Iio_subset_Iic_self e))
  exact f ⟨(wa.mem 1).2.1.1.trans_lt (hi (Ioo_subset_Icc_self m) unitInterval.one_mem m.2),
    wa.split s⟩

lemma shortcut' (hx : 0 < x 0) (c : B.Causal x (B.face s θ))
    (lt : s < t) (ht : t ≤ B.last) :
    B.Chron x (B.face t θ) := by
  obtain ⟨a, wa, rfl, e⟩ := h.beam c
  have z : a.x 1 0 = 0 := e.symm ▸ B.face0 s θ
  have down := h.down wa (fun r => hx.ne' ((congrArg (· 0) r).trans z)) hx unitInterval.one_mem
  have d := h.face_d (lt.le.trans ht) θ
  have dn := (h.atCore (wa.mem 1)).dn
  have neg : bil (B.g.mat (a.x 1)) (a.v 1) (B.N (B.face s θ)) < 0 := by
    rw [dn.bil_comm, ← e, N, normal (h.through (wa.mem 1)) z]
    exact mul_neg_of_pos_of_neg dn.lapse_pos down
  have add : Tendsto (s + ·) (𝓝[>] 0) (𝓝 s) := by
    simpa using nzlim.const_add s
  have ev : ∀ᶠ r in 𝓝[>] 0, B.g.Chron B.domain (a.x 0) (B.face (s + r) θ) :=
    kick wa h neg tendsto_const_nhds (Eventually.of_forall fun _ => wa)
      (by rw [e]; exact d.continuousAt.tendsto.comp add) tendsto_id
      (by
        simp only [e]
        exact (hasDerivAt_iff_tendsto_slope_zero.mp d).mono_left
          (nhdsWithin_mono _ (fun _ l => ne_of_gt l)))
  obtain ⟨r, cr, lr⟩ := (ev.and (add.eventually (eventually_lt_nhds lt))).exists
  have last := h.alongFace lr.le ht θ
  exact h.push.left (chron' c.left_mem last.left_mem cr) last

end Regular

end

variable {θ : sph 2} {s t : ℝ} {A : ι → Box}
/-! ## 4. Paint and stability of the cut -/

namespace Converges

lemma mono {l' : Filter ι} (k : Converges l A B) (le : l' ≤ l) : Converges l' A B :=
  k.comp (tendsto_id'.mpr le)

lemma viaUltra {P : ι → Prop} (k : Converges l A B)
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → Converges u A B →
      (∀ᶠ i in (u : Filter ι), ¬ P i) → False) : ∀ᶠ i in l, P i := by
  refine mem_iff_ultrafilter.mpr fun u le => ?_
  by_contra n
  exact h u le (k.mono le) (Ultrafilter.compl_mem_iff_notMem.mpr n)

variable {u : Ultrafilter ι}

lemma ultraCompact {X : Type} [TopologicalSpace X] {S : Set X} {f : ι → X}
    (hc : IsCompact S) (m : ∀ᶠ i in (u : Filter ι), f i ∈ S) : ∃ x ∈ S, Tendsto f u (𝓝 x) :=
  hc.ultrafilter_le_nhds' (u.map f) m

lemma ultraSeed (k : Converges u A B) {f : ι → V 3}
    (m : ∀ᶠ i in (u : Filter ι), f i ∈ (A i).seeds) : ∃ z ∈ B.seeds, Tendsto f u (𝓝 z) := by
  have le : (u.map f : Filter (V 3)) ≤ 𝓝ˢ B.seeds := by
    intro S n
    obtain ⟨W, o, s, t⟩ := mem_nhdsSet_iff_exists.mp n
    exact (m.and (k.gate.upper W o s)).mono fun _ e => t (e.2 e.1)
  by_contra! n
  exact (Ultrafilter.disjoint_iff_not_le (f := u.map f)).mp
    (k.ref_good.seed_compact.disjoint_nhdsSet_right.mpr
      (fun z hz => Ultrafilter.disjoint_iff_not_le.mpr (n z hz))) le

lemma tendstoEntry (k : Converges l A B) {f : ι → V 3} {z}
    (hf : Tendsto f l (𝓝 z)) : Tendsto (fun i => (A i).entry (f i)) l (𝓝 (B.entry z)) :=
  ((continuous_const (y := B.G)).tx continuous_id).continuousAt.tendsto |>.comp hf
    |>.congr' (k.same.mono fun _ e => congrArg (fun t => tx t _) e.1.symm)

variable [Lor.PathTheory]

lemma ultraPaint (k : Converges u A B) {b : ι → V 4}
    (m : ∀ᶠ i in (u : Filter ι), b i ∈ (A i).painted) :
    ∃ y ∈ B.painted, Tendsto b u (𝓝 y) := by
  obtain ⟨f, c⟩ := Eventually.choice m
  obtain ⟨z, hz, hf⟩ := k.ultraSeed (c.mono fun _ e => e.1)
  have he := k.tendstoEntry hf
  obtain ⟨s, lt⟩ := exists_lt (Far.t (B.entry z))
  have ht := (Far.differentiableAt_t (k.ref_good.seed_mem hz).1).continuousAt.tendsto.comp he
  have mb : ∀ᶠ i in (u : Filter ι), b i ∈ B.late s := by
    filter_upwards [k.regs, k.cores, c, ht.eventually (lt_mem_nhds lt)] with i r e d le
    exact ⟨e ▸ d.2.right_mem, (le_of_lt le).trans (r.mono' d.2)⟩
  obtain ⟨y, _, hy⟩ := ultraCompact (k.ref_good.toRegular.compact s) mb
  exact ⟨y, ⟨z, hz, k.causal k.ref_good.toRegular k.regs he hy (c.mono fun _ e => e.2)⟩, hy⟩

lemma paint_upper (k : Converges l A B) (W) (o : IsOpen W) (s : B.painted ⊆ W) :
    ∀ᶠ i in l, (A i).painted ⊆ W := by
  refine k.viaUltra (fun _ _ k n => ?_)
  obtain ⟨b, hb⟩ := (n.mono fun _ => not_subset.mp).choice
  obtain ⟨y, m, hy⟩ := k.ultraPaint (hb.mono fun _ e => e.1)
  obtain ⟨_, ⟨_, ne⟩, yes⟩ := (hb.and (hy.eventually (o.eventually_mem (s m)))).exists
  exact ne yes

lemma notPaint (k : Converges l A B) {b : ι → V 4} (hb : Tendsto b l (𝓝 x)) (n : x ∉ B.painted) :
    ∀ᶠ i in l, b i ∉ (A i).painted := by
  refine k.viaUltra fun _ le k m => ?_
  obtain ⟨y, m, hy⟩ := k.ultraPaint (m.mono fun _ => not_not.mp)
  exact n (tendsto_nhds_unique hy (hb.mono_left le) ▸ m)

end Converges

variable [Lor.PathTheory]

namespace Good
variable (h : B.Good)
include h

lemma compactPaint : IsCompact B.painted := by
  refine isCompact_iff_ultrafilter_le_nhds'.mpr (fun u m => ?_)
  obtain ⟨x, hx, t⟩ := (h.constConv (u : Filter (V 4))).ultraPaint (b := id) m
  exact ⟨x, hx, tendsto_id'.mp t⟩

lemma threshold (θ) : B.cut θ < B.last ∧
    IsLeast {t | t ≤ B.last ∧ B.face t θ ∈ B.painted} (B.cut θ) := by
  let S := {t | t ≤ B.last ∧ B.face t θ ∈ B.painted}
  obtain ⟨t, lt, k⟩ := h.late
  let x := B.face t θ
  have hx := h.face_mem lt.le θ
  have m : B.entry (sp x) ∈ B.core := along hx ⟨h.G_pos.le, le_rfl⟩
  have tm : t ∈ S :=
    ⟨lt.le, sp x, k _ m ((t_tx _ _).trans (h.t_face lt.le θ)).ge,
      h.vertical m hx (sp_tx ..) h.G_pos.le⟩
  have c : ContinuousOn (fun t => B.face t θ) (Iic B.last) := fun t ht =>
    ((h.contFace (t, θ) ht).comp (f := fun t => (t, θ))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have cl : IsClosed S := c.preimage_isClosed_of_isClosed isClosed_Iic h.compactPaint.isClosed
  have bd : BddBelow S :=
    (h.compactPaint.bddBelow_image (f := Far.t) (fun _ m =>
      (Far.differentiableAt_t (mem_core_of_painted m).1).continuousAt.continuousWithinAt)).mono
      (t := Far.t '' B.painted)
      (fun t mt => ⟨_, mt.2, h.t_face mt.1 θ⟩)
  have l := cl.isLeast_csInf ⟨_, tm⟩ bd
  exact ⟨(l.2 tm).trans_lt lt, l⟩

lemma cut_lt' (θ) : B.cut θ < B.last := (h.threshold θ).1
lemma cornerPaint (θ) : B.corner θ ∈ B.painted := (h.threshold θ).2.1.2

lemma facePaint (ht : t ≤ B.last) (θ) :
    B.face t θ ∈ B.painted ↔ B.cut θ ≤ t :=
  ⟨fun m => (h.threshold θ).2.2 ⟨ht, m⟩,
    fun le => painted_of_causal (h.cornerPaint θ) (h.alongFace le ht θ)⟩

lemma cornerChron {z} (hz : z ∈ B.seeds) (θ) : ¬ B.Chron (B.entry z) (B.corner θ) := by
  intro c
  have ev := (c.mono h.through).eventually_right B.domain_reg'.toGoodOn B.domain_reg'.isOpen
  have cf : ContinuousAt (fun t => B.face t θ) (B.cut θ) :=
    (h.contFace _ (h.cut_lt' θ).le).comp (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨t, lt, w⟩ := (eventually_mem_nhdsWithin (s := Iio (B.cut θ)) |>.and
    (cf.continuousWithinAt.tendsto.eventually ev)).exists
  have ht := (lt_of_lt_of_le lt (h.cut_lt' θ).le).le
  exact (not_le.mpr lt) ((h.facePaint ht θ).mp
    ⟨z, hz, (chron' (h.seed_mem hz) (h.face_mem ht θ) w).causal h.goodCore⟩)

end Good

namespace Converges
variable (k : Converges l A B)
include k

omit [Lor.PathTheory] in
lemma tendstoFace {a : ι → ℝ} {b : ι → sph 2} (ha : Tendsto a l (𝓝 t)) (ht : t < B.last)
    (hb : Tendsto b l (𝓝 θ)) :
    Tendsto (fun i => (A i).face (a i) (b i)) l (𝓝 (B.face t θ)) :=
  ((continuous_const (y := 0)).tx continuous_id).continuousAt.tendsto.comp
    ((k.label _ ht).comp (tendsto_id.prodMk (ha.prodMk_nhds hb)))

lemma retainedEv (hx : x ∈ B.retained) :
    ∀ᶠ p in l ×ˢ 𝓝[B.core] x, p.2 ∈ (A p.1).retained := by
  obtain ⟨mx, n, pos, lt⟩ := hx
  have tend : Tendsto Prod.snd (l ×ˢ 𝓝[B.core] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin,
    tendsto_fst.eventually k.same, tendsto_fst.eventually k.cores,
    (k.comp tendsto_fst).notPaint tend n,
    ((continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp tend).eventually (lt_mem_nhds pos),
    ((Far.differentiableAt_t mx.1).continuousAt.tendsto.comp tend).eventually (gt_mem_nhds lt)]
    with p m s e np p0 t
  exact ⟨e.symm ▸ m, np, p0, s.2.symm ▸ t⟩

lemma paintChron {z} (hz : z ∈ B.seeds) (lt : Far.t (B.entry z) < B.last)
    (c : B.Chron (B.entry z) x)
    {b : ι → V 4} (hb : Tendsto b l (𝓝 x)) (m : ∀ᶠ i in l, b i ∈ (A i).core) :
    ∀ᶠ i in l, b i ∈ (A i).painted := by
  obtain ⟨_, s, _, t, h⟩ := k.stable c
  obtain ⟨S, hS, s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp s
  obtain ⟨T, hT, t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp t
  have lwr := k.gate.lower z hz lt _ ((continuous_const.tx continuous_id).continuousAt hS)
  filter_upwards [k.same, k.eventually_good, k.cores, m, hb hT, lwr, h] with i w g e mi t' seed step
  obtain ⟨z', m', s'⟩ := seed
  have s0 : (A i).entry z' ∈ S := by rw [entry, w.1]; exact s'
  exact ⟨z', m', (step _ (s ⟨s0, e ▸ g.seed_mem m'⟩) _ (t ⟨t', e ▸ mi⟩)).causal g.goodCore⟩

variable [Lor.PushAPI] [Lor.NormalAPI] [Lor.GeoAPI] [CurvatureAPI]

lemma tendstoCut {b : ι → sph 2} (hb : Tendsto b l (𝓝 θ)) :
    Tendsto (fun i => (A i).cut (b i)) l (𝓝 (B.cut θ)) := by
  have h := k.ref_good
  have lt := h.cut_lt' θ
  refine tendsto_order.2 ⟨fun t ht => ?_, fun s hs => ?_⟩
  · have tl := ht.trans lt
    have n := (h.facePaint tl.le θ).not.mpr ht.not_ge
    filter_upwards [k.notPaint (k.tendstoFace tendsto_const_nhds tl hb) n, k.eventually_good,
      k.same]
      with i ni g e
    exact not_le.mp ((g.facePaint (tl.le.trans_eq e.2.symm) _).not.mp ni)
  obtain ⟨t, gt, ts⟩ := exists_between (lt_min hs lt)
  have tl := (lt_min_iff.mp ts).2
  obtain ⟨z, hz, c⟩ := h.cornerPaint θ
  have zl := (h.mono' c).trans_lt ((h.t_face lt.le θ).trans_lt lt)
  have d := h.shortcut' h.G_pos c gt tl.le
  have m : ∀ᶠ i in l, (A i).face t (b i) ∈ (A i).core := by
    filter_upwards [k.regs, k.same] with i g e using g.face_mem (tl.le.trans_eq e.2.symm) _
  filter_upwards [k.paintChron hz zl d (k.tendstoFace tendsto_const_nhds tl hb) m,
    k.eventually_good,
    k.same] with i p g e
  exact ((g.facePaint (tl.le.trans_eq e.2.symm) _).mp p).trans_lt (lt_min_iff.mp ts).1

lemma tendstoCorner {b : ι → sph 2} (hb : Tendsto b l (𝓝 θ)) :
    Tendsto (fun i => (A i).corner (b i)) l (𝓝 (B.corner θ)) :=
  k.tendstoFace (k.tendstoCut hb) (k.ref_good.cut_lt' θ) hb

lemma blackEv (hx : x ∈ B.black) :
    ∀ᶠ p in l ×ˢ 𝓝[B.core] x, p.2 ∈ (A p.1).black := by
  have tend : Tendsto Prod.snd (l ×ˢ 𝓝[B.core] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  refine (k.comp tendsto_fst).viaUltra fun u le ku n => ?_
  have pos : ∀ᶠ p in (u : Filter (ι × V 4)), ∃ θ, (A p.1).Causal p.2 ((A p.1).corner θ) := by
    filter_upwards [n, (k.retainedEv hx.1).filter_mono le] with p np hp
    exact not_not.mp (fun w => np ⟨hp, w⟩)
  obtain ⟨b, c⟩ := pos.choice
  obtain ⟨θ, _, hb⟩ := ultraCompact (f := b) (u := u) isCompact_univ
    (Eventually.of_forall fun _ => trivial)
  exact hx.2 ⟨θ, ku.causal k.ref_good.toRegular ku.regs (tend.mono_left le) (ku.tendstoCorner hb) c⟩

end Converges

variable [Lor.PushAPI] [Lor.NormalAPI] [Lor.GeoAPI] [CurvatureAPI]

lemma Good.contCut (h : B.Good) : Continuous B.cut :=
  continuous_iff_continuousAt.mpr fun _ => (h.constConv _).tendstoCut tendsto_id

/-! ## 5. Split arrivals -/

def winners (B : Box) (S : Set (sph 2)) : Set (V 3) := {z | ∃ θ ∈ S, z ∈ B.feet θ}

namespace Converges

lemma ultraWin {u : Ultrafilter ι} (k : Converges u A B) {S} (hc : IsCompact S) {f : ι → V 3}
    (m : ∀ᶠ i in (u : Filter ι), f i ∈ (A i).winners S) :
    ∃ z ∈ B.winners S, Tendsto f u (𝓝 z) := by
  obtain ⟨b, c⟩ := Eventually.choice m
  obtain ⟨θ, hθ, hb⟩ := ultraCompact hc (c.mono fun _ e => e.1)
  obtain ⟨z, hz, hf⟩ := k.ultraSeed (c.mono fun _ e => e.2.1)
  exact ⟨z, ⟨θ, hθ, hz, k.causal k.ref_good.toRegular k.regs (k.tendstoEntry hf)
    (k.tendstoCorner hb)
    (c.mono fun _ e => e.2.2)⟩, hf⟩

lemma upperWin (k : Converges l A B) {S W} (hc : IsCompact S) (ho : IsOpen W)
    (sub : ∀ θ ∈ S, B.feet θ ⊆ W) :
    ∀ᶠ i in l, (A i).winners S ⊆ W := by
  refine k.viaUltra (fun _ _ k n => ?_)
  obtain ⟨b, hb⟩ := (n.mono fun _ => not_subset.mp).choice
  obtain ⟨z, ⟨θ, hθ, m⟩, hz⟩ := k.ultraWin hc (hb.mono fun _ e => e.1)
  obtain ⟨_, ⟨_, ne⟩, yes⟩ := (hb.and (hz.eventually (ho.eventually_mem (sub θ hθ m)))).exists
  exact ne yes

lemma colorsEv (k : Converges l A B) (s : B.Colors) : ∀ᶠ i in l, (A i).Colors := by
  obtain ⟨L, R, hL, hR, d, cov, ⟨a, ha⟩, ⟨b, hb⟩⟩ := s
  obtain ⟨P, p, lP, n⟩ := normal_exists_closure_subset hL hR.isOpen_compl d.subset_compl_right
  obtain ⟨D, q, rD, d⟩ := normal_exists_closure_subset hR isClosed_closure.isOpen_compl
    (subset_compl_comm.mp n)
  filter_upwards [
    k.upperWin isCompact_univ (p.union q) (fun θ _ => (cov θ).trans (union_subset_union lP rD)),
    k.upperWin (S := {a}) isCompact_singleton p (by rintro _ rfl; exact ha.trans lP),
    k.upperWin (S := {b}) isCompact_singleton q (by rintro _ rfl; exact hb.trans rD)]
    with i cv pa qb
  exact ⟨closure P, closure D, isClosed_closure, isClosed_closure,
    disjoint_left.mpr (fun _ m n => d n m),
    fun θ _ m => union_subset_union subset_closure subset_closure (cv ⟨θ, trivial, m⟩),
    ⟨a, fun _ m => subset_closure (pa ⟨a, rfl, m⟩)⟩,
    b, fun _ m => subset_closure (qb ⟨b, rfl, m⟩)⟩

end Converges

lemma Good.closedWin (h : B.Good) : IsClosed (B.winners univ) := by
  apply IsCompact.isClosed
  refine isCompact_iff_ultrafilter_le_nhds'.mpr (fun u m => ?_)
  obtain ⟨x, hx, t⟩ := (h.constConv (u : Filter (V 3))).ultraWin isCompact_univ (f := id) m
  exact ⟨x, hx, tendsto_id'.mp t⟩

/-! ### A gate overlap cannot contain a foot -/

open scoped unitInterval
namespace Good
variable (h : B.Good) {C : Bool → Set (V 3)}
include h

lemma noOverlap {z : V 3} (hz : z ∈ B.feet θ) (s : Twin.Bicolor B.last B.seeds C)
    (zl : z ∈ C false) (zr : z ∈ C true) : False := by
  let x := B.entry z
  have lt := (h.mono' hz.2).trans_lt ((h.t_face (h.cut_lt' θ).le θ).trans_lt (h.cut_lt' θ))
  have zt : Middle.L z < B.last := by simpa [entry, Far.t, Middle.L] using lt
  have ne : x ≠ B.corner θ := fun e => h.G_pos.ne' (congrArg (fun y => y 0) e)
  obtain ⟨a, wa, e, f⟩ := h.beam hz.2
  have down : a.v 0 0 < 0 := h.down wa (by rw [e, f]; exact ne)
    (by rw [e]; exact h.G_pos) unitInterval.zero_mem
  have g := h.goodCore.good _ (wa.mem 0)
  -- Pair with the segment velocity on gate tangents.
  let l : V 3 →L[ℝ] ℝ :=
    dotProductB.flip (a.mom B 0) ∘L (txCLE 3).toContinuousLinearMap ∘L .inr ..
  have ln : l ≠ 0 := by
    intro n
    have k := h.null wa (by rw [e, f]; exact h.cornerChron hz.1 θ) unitInterval.zero_mem
    obtain ⟨d, t⟩ := g.exists_time
    -- Shift by the null direction to make d tangent, preserving pairing.
    let b := d - (d 0 / a.v 0 0) • a.v 0
    have z : b 0 = 0 := by simp [b, div_mul_cancel₀ _ down.ne]
    have eq : bil (B.g.mat (a.x 0)) (tx 0 (sp b)) (a.v 0) = 0 := DFunLike.congr_fun n _
    rw [show tx 0 (sp b) = b by rw [← z, tx_sp], bil_sub_left, bil_smul_left, k, mul_zero, sub_zero] at eq
    exact (g.bil_time_causal t (wa.causal 0) (fun e => down.ne (congrFun e 0))).ne eq
  -- A winning segment cannot start in a two-color overlap.
  -- Ask for a short line into the seeds, pairing positively with the
  -- initial momentum. Its points can enter the segment timelike as
  -- in the endpoint kick argument.
  obtain ⟨w, pos, m⟩ := s.both zl zr zt l ln
  have neg : bil (B.g.mat (a.x 0)) (a.v 0) (-tx 0 w) < 0 := by
    rw [bil_neg_right, neg_neg_iff_pos, g.bil_comm]
    exact pos
  obtain ⟨L, lp, tm⟩ := Light.tilt g (wa.causal 0) neg
  let X (s : ℝ) := B.entry (z + s • w)
  let Y (s : ℝ) := a.x (s * L)
  have dx : HasDerivWithinAt X (tx 0 w) (Ioi 0) 0 :=
    ((hasDerivAt_const ..).tx
      (by simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z)).hasDerivWithinAt
  have dy : HasDerivWithinAt Y (L • a.v 0) (Ioi 0) 0 := by
    have d := (wa.dx unitInterval.zero_mem).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
    have r : HasDerivAt (fun s => s * L) L 0 := by simpa using (hasDerivAt_id' 0).mul_const L
    exact d.scomp_of_eq 0 r.hasDerivWithinAt (fun _ p => mul_pos p lp) (zero_mul _).symm
  have x : X 0 = a.x 0 := by simp [X,e]
  have y : Y 0 = a.x 0 := by simp [Y]
  have ev := Light.displace (h.through (wa.mem 0))
    (dx.continuousWithinAt.tendsto.mono_right (by rw [x]))
    (dy.continuousWithinAt.tendsto.mono_right (by rw [y]))
    eventually_mem_nhdsWithin tm (by
      have k := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (dy.sub dx)
      rw [← sub_eq_add_neg]
      refine k.congr fun s => ?_
      rw [slope_def_module, Pi.sub_apply, Pi.sub_apply, x, y, sub_self, sub_zero, sub_zero])
  obtain ⟨s, ms, c⟩ := (m.and ev).exists
  have last := (wa.split (s * L)).2
  rw [f] at last
  exact h.cornerChron ms θ (h.push.left (chron' (h.seed_mem ms) last.left_mem c) last)

lemma colors' (k : ∃ C, Twin.Bicolor B.last B.seeds C) : B.Colors := by
  obtain ⟨C, s⟩ := k
  let L (i) := B.winners univ ∩ C i
  have cl (i) : IsClosed (L i) := h.closedWin.inter (s.compact i).isClosed
  obtain ⟨d, dt, lower, ex⟩ := s.tie
  have eq (z) (t) : Far.t (tx t z) = Middle.L z := by simp [Far.t, Middle.L]
  -- Both colors have winning arrivals, using the axial rigidity at the earliest time.
  have win (i) : ∃ θ, B.feet θ ⊆ L i := by
    obtain ⟨z, zm, zd⟩ := ex i
    have zs : z ∈ B.seeds := s.cover.symm ▸ mem_iUnion.mpr ⟨i, zm⟩
    have me := h.seed_mem zs
    have mf : tx 0 z ∈ B.core := by
      simpa [entry] using along me (s := 0) ⟨le_rfl, h.G_pos.le⟩
    obtain ⟨θ, e⟩ := h.onFace mf rfl
    rw [eq, zd] at e
    have cv := h.vertical me mf (by simp [entry]) h.G_pos.le
    rw [← e] at cv
    have le := (h.facePaint dt.le θ).mp ⟨z, zs, cv⟩
    refine ⟨θ, fun w m => ⟨⟨θ, trivial, m⟩, ?_⟩⟩
    have c := m.2.trans (h.alongFace le dt.le θ)
    rw [e] at c
    have rev : Far.t (tx 0 z) ≤ Far.t (B.entry w) := by
      rw [eq, zd, entry, eq]; exact lower w m.1
    have same : w = z := by simpa [entry] using h.axialRigidity c ((h.mono' c).antisymm rev)
    exact same.symm ▸ zm
  refine ⟨L false, L true, cl _, cl _, disjoint_left.mpr ?_, ?_, win _, win _⟩
  · rintro z ⟨⟨θ, _, hz⟩, m⟩ n
    exact h.noOverlap hz s m n.2
  · intro θ z m
    obtain ⟨i, mi⟩ := mem_iUnion.mp (s.cover ▸ m.1)
    have : z ∈ L i := ⟨⟨θ, trivial, m⟩, mi⟩
    cases i with
    | false => exact Or.inl this
    | true => exact Or.inr this

end Good

public theorem theory : BoxTheory where
  domain_reg _ := domain_reg' _
  c2_reg _ := c2_reg' _
  causal_core _ _ _ hx hy c := c.restrict fun _ => convex' hx hy
  chron_core _ := chron'
  convex _ := convex'
  y_anti_domain _ := antiD
  temporal_domain _ := temporalD _
  pushUp h := Regular.push h
  t_mono h := Regular.mono' h
  y_anti h := Regular.anti' h
  temporal h := Regular.temporal' h
  causal_vertical h := Regular.vertical h
  compact_late h := Regular.compact h
  closed_causal h := Regular.closed h
  continuousAt_face h := Regular.contFace h
  causal_face h := Regular.faceRigidity h
  shortcut h := Regular.shortcut' h
  approach h _ _ hx c _ := Regular.approach' h hx c
  cut_lt h := Good.cut_lt' h
  painted_face h := Good.facePaint h
  continuous_cut h := Good.contCut h
  compact_painted h := Good.compactPaint h
  not_chron_corner h := Good.cornerChron h
  colors h := Good.colors' h
  upper_painted h := Converges.paint_upper h
  stable_retained h := Converges.retainedEv h
  stable_black h := Converges.blackEv h
  stable_colors h := Converges.colorsEv h

end Joint.Cut.Box
end

namespace Assembly.Joint

attribute [scoped instance] BlackHoleFormation.Joint.Cut.Box.theory

end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
