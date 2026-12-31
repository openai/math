module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Sampler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Range
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Court
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing

/-!
# The sampling test (Cf)

Each incoming link gives a firing cap, using privacy and strong coverage in
the gallery. Each sampled direction of such a cap again gives a firing cap,
retaining privacy for the remaining directions. There is no need for
uniformity of these new caps over samples: the genericity criterion can
exclude bad configurations given just *existence* of a suitable test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Hb hiding Phase
open Code Cal Bichar Stab Set Filter Topology

namespace Court

/-! ## Windows and fibers -/

private lemma window (l : Court) (A B : ℝ) (z : Phase) (t : ℝ)
    (h : Lives l.i A z t) (near : t ∈ closure (uIoo A B))
    {q} (port : (tx t (ray l.i A z t).1, q) ∈ l.G) :
    ∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧ J ⊆ uIoo A B ∧
      ∀ u ∈ J, ∃ q, (tx u (ray l.i A z u).1, q) ∈ l.G := by
  obtain ⟨V, hV, ov, hv⟩ := mem_nhds_iff.mp
    ((h.base_deriv.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds)
      (l.grand.op.mem_nhds port))
  exact ⟨V ∩ _, ov.inter isOpen_Ioo, mem_closure_iff.mp near V ov hv,
    inter_subset_right, fun _ hu => ⟨q, hV hu.1⟩⟩

/-! ## Incoming links

Cut the one incoming socket to protect only the part through A.
-/

private lemma linkCourse [DAGAPI] [EndAPI] (l : Court) {a} (ha : a ∈ l.c.links)
    {A} (hA : A < l.p.time (.link a))
    {z} (hz : normed z = l.p.along l.g (.link a) A) :
    ∃ d : Course, d.Good l.env l.s l.G ∧
      d.A = A ∧ d.B = l.p.time (.link a) ∧ d.z = z ∧
      ∀ S, d.Rest l.env l.s S →
        Cover (l.env.job l.P) l.p {Socket.link a .unstable}ᶜ l.g S ∧
          ∀ u ≤ A, l.p.point l.g (.link a) u ∈ S := by
  classical
  let x := Socket.link a .unstable
  have hx : x ∈ l.c.sockets := by simpa [x] using ha
  let w := x.cord
  let B := l.p.time w
  change A < B at hA
  have half {u} (hu : u ≤ B) : u ∈ l.p.half x :=
    (l.half_iff x).mpr (neg_le_neg hu)
  have seg := slotShadow hx (half hA.le)
  have hz' : normed z = l.p.along l.i w A := hz.trans seg.pRay.symm
  have through : Lives l.i A z B := lives_normed.mp (hz'.symm ▸ seg.src.lives.p_rev)
  have lives {t} (h : t ≤ B) : l.p.followsTo l.i w t := (slotShadow hx (half h)).src.lives
  have path {t} (h : t ≤ B) : pRay l.i A z t = l.p.along l.i w t := by
    rw [← pRay_normed, hz']
    exact seg.src.lives.p_comp (lives h)
  have cord := l.geo.cord (l.c.mem_sockets.mp hx)
  obtain ⟨q, hq⟩ := l.grand.link a ha
  obtain ⟨J, o, n, sub, port⟩ := window l A B z B through
    (by rw [uIoo_of_lt hA, closure_Ioo hA.ne]; exact ⟨hA.le, le_rfl⟩)
    (q := q) (by
      change (tx B (pRay _ _ _ _).1, _) ∈ _
      rw [path le_rfl, cord.self]
      exact hq)
  have bounds {t} (ht : t ∈ J) : A < t ∧ t < B :=
    (uIoo_of_lt hA ▸ sub ht : t ∈ Ioo A B)
  let T y := if y = x then Iic A else l.p.half y
  have hs (y) : T y ⊆ l.p.half y := by
    unfold T
    split
    · subst y
      exact fun _ hu => half (le_trans hu hA.le)
    · exact subset_rfl
  let d : Course := ⟨A, B, z, J, l.c.sockets.image (fun y => l.socket y (T y))⟩
  have mem {y} (hy : y ∈ l.c.sockets) : l.socket y (T y) ∈ d.fibers :=
    Finset.mem_image_of_mem _ hy
  refine ⟨d, ⟨through, ?_, o, n, sub, port, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
  · intro t ht
    have hle := ((uIcc_of_le hA.le ▸ ht : t ∈ Icc A B)).2
    change l.H.gap (tx t (pRay l.i A z t).1) < 0
    rw [path hle]
    have k := (l.half_iff x).mp (half hle)
    refine lt_of_le_of_ne ((l.geo.socket hx).gap k) ?_
    intro eq
    obtain ⟨_, _, contra, _⟩ := (l.geo.socket hx).write_only k eq
    unfold x at contra
    cases contra
  · intro f hf
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
    apply socket_good hy (hs y)
    unfold T
    split
    · exact isClosed_Iic
    · exact l.half_closed _
  · intro t ht n hn e
    exact cord.not_bridge hn (lives (bounds ht).2.le)
      ((path (bounds ht).2.le).symm.trans e)
  · intro t ht f hf k hu e
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨ha, hb⟩ := bounds ht
    obtain ⟨eq, rfl⟩ := cord.unique (l.c.mem_sockets.mp hy) (lives hb.le)
      (slotShadow hy (hs y hu)).src.lives ((path hb.le).symm.trans e)
    simp only [Int.cast_zero, zero_mul, add_zero] at hu
    have h := (l.half_iff y).mp (hs y hu)
    cases y with
    | arm => cases eq
    | link a' s =>
      cases eq
      cases s
      · exact hb.not_ge h
      · change t ∈ T x at hu
        rw [show T x = Iic A by simp [T]] at hu
        exact ha.not_ge hu
  · intro t ht k kn hu e
    have a := (bounds ht).2.le
    have b := (uIcc_of_le hA.le ▸ hu : _ ∈ Icc A B).2
    exact kn (cord.unique (l.c.mem_sockets.mp hx) (lives a) (lives b)
      ((path a).symm.trans (e.trans (path b)))).2
  · intro S k
    refine ⟨cover k (by simp) ?_, fun u hu =>
      socket_mem (x := x) k hx (mem hx) (half (hu.trans hA.le)) ?_⟩
    · intro y hy hy'
      change y ≠ x at hy'
      simpa only [T, ite_eq_right hy'] using mem hy
    · simpa [T]

/-! ## Sample paths

Use their full pasts (cutting off the target past at the new slab end).
Such a path can never agree in direction with a socket: a socket
asymptotes to a bridge in at least one direction of time.
-/

variable {e : V 4} {Q : Finset (V 3)} {l : Court} {q q' : V 3} {t : ℝ}

/-- Samples, already thinned for distinct directions. -/
private structure Bank (l : Court) (e : V 4) (Q : Finset (V 3)) : Prop where
  beam : ∀ q ∈ Q, Beam l.env.farm l.s.shell e q
  port : ∀ q ∈ Q, ∃ _p, (e, _p) ∈ l.G
  unique {q q' : V 3} {k : ℤ} {y} :
    q ∈ Q → q' ∈ Q →
    ReachI l.s.shell e q y → ReachI l.s.shell e q' (y + tx (k * l.P) 0) →
    k = 0 ∧ (q = q' ∨ y = e)
  neg : l.H.gap e < 0

private def sample (e : V 4) (q : V 3) (t : ℝ) : Fiber := ⟨e 0, (sp e, q), Iic t⟩

namespace Bank
variable (b : Bank l e Q)
include b

private theorem vision (hq : q ∈ Q) : VisionI l.env.farm l.s.shell e q :=
  l.beams.visionI (b.beam q hq).sight

private theorem gap (hq : q ∈ Q) (ht : t ≤ e 0) :
    l.H.gap (tx t (ray l.i (e 0) (sp e, q) t).1) < 0 := by
  refine l.dag.setting.valid.neg_before l.dag.setting.facing
    ((b.vision hq).past le_rfl).lives ((b.vision hq).past ht).lives ht ?_
  simpa only [event, ray_self, tx_sp] using b.neg

private theorem shadow (hq : q ∈ Q) (ht : t ≤ e 0) :
    l.Shadow (e 0) (sp e, q) t := by
  apply Court.shadow ((b.vision hq).past ht).lives
  rw [uIcc_of_ge ht]
  exact fun _ hu => (b.gap hq hu.2).le

private theorem good (hq : q ∈ Q) {v : ℝ} (hv : v ≤ e 0) :
    (sample e q v).Good l.env l.s where
  closed := isClosed_Iic
  lives _ ht := ((b.vision hq).past (le_trans ht hv)).lives
  gap _ ht := (b.gap hq (le_trans ht hv)).le
  past := .inr (.inr ⟨_, _, b.beam q hq, fun _ ht =>
    RayOn.of_through ((b.vision hq).past (le_trans ht hv))⟩)
  future := .inl bddAbove_Iic

private theorem noEnd [DAGAPI] [EndAPI] (hq : q ∈ Q) {s : End} {n} (hn : n ∈ l.c.nodes)
    (ht : t ≤ e 0) :
    ¬ EndsAt l.i s (l.p.bridge n) t (pRay l.i (e 0) (sp e, q) t) := by
  intro h
  have v := b.vision hq
  replace h := (endsAt_pRay (v.past ht).lives).mp h
  cases s
  · obtain ⟨y, ⟨r, eq⟩, _⟩ := v.hit
    have neg := l.dag.within hn ((endsAt_ray r.through.lives).mpr h)
    rw [r.pos, tx_sp] at neg
    exact neg.ne eq
  · exact l.dag.not_approaches hn h v.approaches

private theorem same (hq : q ∈ Q) (hq' : q' ∈ Q) (ht : t < e 0) {k : ℤ}
    (hk : t + k * l.P ≤ e 0)
    (eq : pRay l.i (e 0) (sp e, q) t = pRay l.i (e 0) (sp e, q') (t+k*l.P)) :
    k = 0 ∧ q = q' := by
  have ra := RayOn.of_through ((b.vision hq).past ht.le)
  obtain ⟨hk0, h⟩ := b.unique (k := k) hq hq' ra (by
    rw [← tx_add, add_zero]
    change ReachI _ _ _ (tx _ (pRay l.i (e 0) (sp e, q) t).1)
    rw [eq]
    exact RayOn.of_through ((b.vision hq').past hk))
  exact ⟨hk0, h.resolve_right (fun h => ht.ne (congrFun h 0))⟩

private theorem course [DAGAPI] [EndAPI] (hq : q ∈ Q) {B} (hB : B < e 0) :
    ∃ d : Course, d.Good l.env l.s l.G ∧
      d.A = e 0 ∧ d.B = B ∧ d.z = (sp e, q) ∧
      ∀ S, d.Rest l.env l.s S →
        Cover (l.env.job l.P) l.p univ l.g S ∧
          ∀ r ∈ Q, ∀ u ≤ e 0, (r = q → u ≤ B) →
            tx u (ray l.g (e 0) (sp e, r) u).1 ∈ S := by
  classical
  obtain ⟨p, hp⟩ := b.port _ hq
  obtain ⟨J, o, n, sub, port⟩ := window l (e 0) B _ _ ((b.vision hq).past le_rfl).lives
    (by rw [uIoo_of_gt hB, closure_Ioo hB.ne]; exact ⟨hB.le, le_rfl⟩)
    (q := p) (by simpa only [ray_self, tx_sp] using hp)
  have bounds {t} (ht : t ∈ J) : B < t ∧ t < e 0 :=
    (uIoo_of_gt hB ▸ sub ht : t ∈ Ioo B (e 0))
  let T r := if r = q then B else e 0
  have le (r) : T r ≤ e 0 := by by_cases eq : r = q <;> simp [T, eq, hB.le]
  let d : Course := ⟨e 0, B, (sp e, q), J,
    l.c.sockets.image (fun x => l.socket x (l.p.half x)) ∪
      Q.image (fun r => sample e r (T r))⟩
  refine ⟨d, ⟨((b.vision hq).past hB.le).lives, ?_, o, n, sub, port, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
  · intro t ht
    exact b.gap hq (uIcc_of_ge hB.le ▸ ht : t ∈ Icc B (e 0)).2
  · intro f hf
    rcases Finset.mem_union.mp hf with hx' | hr'
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      exact socket_good hx subset_rfl (l.half_closed x)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      exact b.good hr (le r)
  · intro t ht n hn eq
    apply b.noEnd hq (s := .stable) hn (bounds ht).2.le
    change EndsAt _ _ _ _ (d.path _ _)
    rw [eq]
    exact (l.dag.closedRay hn).end_self ..
  · intro t ht f hf k hu eq
    rcases Finset.mem_union.mp hf with hx' | hr'
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      have hn := bridge_mem hx
      apply b.noEnd hq (s := x.side) hn (bounds ht).2.le
      apply ((l.dag.closedRay hn).endsAt_echo k).mp
      change EndsAt _ _ _ _ (d.path _ _)
      rw [eq]
      exact (endsAt_pRay (slotShadow hx hu).src.lives).mpr (socket_end hx)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
      change t + k * l.P ≤ T r at hu
      obtain ⟨hk, hr⟩ := b.same hq hr (bounds ht).2 (hu.trans (le r)) eq
      exact (bounds ht).1.not_ge (by simpa [T, hk, hr] using hu)
  · intro t ht k hk hu eq
    exact hk (b.same hq hq (bounds ht).2 (uIcc_of_ge hB.le ▸ hu : _ ∈ Icc B (e 0)).2 eq).1
  · intro S k
    refine ⟨cover k (by simp) ?_, ?_⟩
    · exact fun x hx _ => Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ hx))
    · intro r hr u hu h
      have mem : sample e r (T r) ∈ d.fibers :=
        Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hr))
      rw [← (b.shadow hr hu).ray_eq]
      refine k.fibers _ mem ⟨u, ?_, rfl⟩
      change u ≤ T r
      unfold T
      split
      · exact h ‹_›
      · exact hu

end Bank
end Court

namespace Court

private theorem bank [SiteCore] [BeamAPI] {l : Court}
    {d : Course} (gd : d.Good l.env l.s l.G) {t U} (k : d.Cap l.s l.G t U)
    {Q : Finset (V 3)} (inj : InjOn dir (Q : Set (V 3)))
    (inCap : ∀ q ∈ Q, dir q ∈ dir '' U) :
    Bank l (d.point l.i t) Q := by
  let e := d.point l.i t
  have beam : ∀ q ∈ U, Beam l.env.farm l.s.shell e q :=
    fun _ h => l.grand.beam (subset_closure (k.gallery _ h))
  have reach {q q'} (h : dir q = dir q') {y} (r : ReachI l.s.shell e q' y) :
      ReachI l.s.shell e q y := by
    rw [← reachI_dir, h, reachI_dir]
    exact r
  refine ⟨?_, ?_, ?_, gd.gap _ (Ioo_subset_Icc_self (gd.sub k.mem))⟩
  · intro q hq
    obtain ⟨p, hp, eq⟩ := inCap q hq
    exact (beam p hp).of_dir eq.symm
  · intro q hq
    obtain ⟨p, hp, _⟩ := inCap q hq
    exact ⟨_, k.gallery _ hp⟩
  · intro q q' j y hq hq' r r'
    obtain ⟨p, hp, eq⟩ := inCap q hq
    by_cases h : dir q = dir q'
    · have clr := (l.beams.visionX (beam p hp).sight).clear
        (l.grand.clear (subset_closure (k.gallery _ hp)))
      exact ⟨clr (reach eq r) (reach (eq.trans h) r'), .inl (inj hq hq' h)⟩
    · obtain ⟨p', hp', eq'⟩ := inCap q' hq'
      have ne : dir p ≠ dir p' := by rw [eq, eq']; exact h
      obtain ⟨hj, ey⟩ := k.hits hp hp' ne (reach eq r) (reach eq' r')
      exact ⟨hj, .inr ey⟩

end Court

section

variable [Tracks] [Stadium] [RangeAPI] [SiteCore] [SiteData] [SiteAssets] [HeaderFace] [BeamAPI]
  [Entrance] [DAGAPI] [EndAPI]

private theorem pool {u : Arena} {p : Page} (h : u.Good) (hp : u.Has p) {d : Course}
    (gd : d.Good u.env (u.star p).site u.gallery)
    {t U} (k : d.Cap (u.star p).site u.gallery t U) :
    Pool u p (d.point (u.star p).site.i t) U := by
  let l := Court.ofSite (h.site hp) (h.grand hp) (h.eqOn hp)
  have ej : u.panel.j = l.env.job l.P := (h.cast hp).job.symm.trans (h.keyed hp).job
  intro Q inj inCap
  have b := Court.bank (l := l) gd k inj inCap
  refine ⟨?_, fun q hq _ ht => (b.shadow hq ht).dst, ?_⟩
  · intro q hq
    obtain ⟨_, hr, eq⟩ := inCap q hq
    exact h.labelDir hp (subset_closure (k.gallery _ hr)) eq.symm
  intro q hq
  filter_upwards [self_mem_nhdsWithin] with B hB
  obtain ⟨c, hc, ha, hb, hz, cov⟩ := b.course hq hB
  obtain ⟨t', U', _, v⟩ := RangeAPI.volley h hp hc
  refine ⟨t', U', ?_⟩
  rw [ha, hb, hz] at v
  apply v
  intro S k
  unfold SampleRest
  rw [ej]
  exact cov S k

public theorem sampler : SamplerAPI where
  link := by
    intro u p a h hp ha v w B
    let l := Court.ofSite (h.site hp) (h.grand hp) (h.eqOn hp)
    have ej : u.panel.j = l.env.job l.P := (h.cast hp).job.symm.trans (h.keyed hp).job
    rw [ej] at ha
    filter_upwards [self_mem_nhdsWithin] with A hA
    intro z hz
    obtain ⟨c, g, eA, eB, ez, cov⟩ := l.linkCourse ha hA hz
    obtain ⟨t, U, k, f⟩ := RangeAPI.volley h hp g
    have ec : c.point l.i t = tx t (pRay v.I A z t).1 := by
      unfold Course.point Course.path
      rw [(l.course g (Ioo_subset_Icc_self (g.sub k.mem))).pRay, eA, ez]
      rfl
    refine ⟨t, U, ?_, ?_⟩
    · rw [eA, eB, ez] at f
      apply f
      intro S k
      unfold LinkRest
      rw [ej]
      exact cov S k
    · change Pool u p (tx t (pRay v.I A z t).1) U
      exact ec ▸ pool h hp g k

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Kick.sampler

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick
