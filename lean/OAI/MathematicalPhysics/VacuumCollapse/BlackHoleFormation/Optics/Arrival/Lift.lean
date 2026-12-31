module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Limits
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Transverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Geometric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Lifting causal curves

A causal path joining a positive-depth point to a distinct point, with
non-chronologically-related endpoints, is (up to reparametrization) a
ray. Away from scri, apply smooth-enough (C²) ambient Lorentzian theory,
using the barriers so we are free to push up in an open set. At scri,
pass to a limit of rays on compact prefixes; after first meeting scri
there is no nonconstant continuation, by transversality and push-up.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Lift

set_option autoImplicit false

open scoped Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching

open SmoothBranching.Bichar

variable {c : Cyl} {k M : ℕ} {r : Ray} {P Q z : V 4} {γ : ℝ → V 4} {a b s t : ℝ}

structure Arc (c : Cyl) (γ : ℝ → V 4) (a b : ℝ) : Prop where
  le : a ≤ b
  path : c.lor.CausalOn γ (Icc a b)
  maps : MapsTo γ (Icc a b) c.dom
  nc : ¬ c.Chron (γ a) (γ b)

/-- A ray passing through all the points. -/
structure Covers (c : Cyl) (γ : ℝ → V 4) (a b : ℝ) (r : Ray) : Prop where
  ray : c.IsRay r
  left : r.a = γ a 0
  right : r.b = γ b 0
  eq : ∀ t ∈ Icc a b, r.pos (γ t 0) = γ t

namespace Arc

variable (p : Arc c γ a b)
include p

lemma left : a ∈ Icc a b := ⟨le_rfl, p.le⟩
lemma right : b ∈ Icc a b := ⟨p.le, le_rfl⟩

lemma causal (hs : a ≤ s) (st : s ≤ t) (ht : t ≤ b) : c.Causal (γ s) (γ t) :=
  (p.path.mono (Icc_subset_Icc hs ht)).causal st
    (fun _ m => p.maps (Icc_subset_Icc hs ht m))

lemma src (w : Covers c γ a b r) : r.src = γ a := by rw [Ray.src, w.left, w.eq a p.left]
lemma dst (w : Covers c γ a b r) : r.dst = γ b := by rw [Ray.dst, w.right, w.eq b p.right]

variable [Cyl.BarrierAPI]

lemma mem (h : c.Good k M) (w : Covers c γ a b r) (ht : t ∈ Icc a b) :
    γ t 0 ∈ Icc r.a r.b := by
  rw [w.left, w.right]
  exact ⟨h.causal_time (p.causal le_rfl ht.1 ht.2), h.causal_time (p.causal ht.1 ht.2 le_rfl)⟩

lemma sub (h : c.Good k M) (ht : t ∈ Icc a b) : Arc c γ a t :=
  ⟨ht.1, p.path.mono (Icc_subset_Icc_right ht.2),
    fun _ m => p.maps (Icc_subset_Icc_right ht.2 m),
    fun q => p.nc (h.pushUp.left q (p.causal ht.1 ht.2 le_rfl))⟩

end Arc

/-! ### Lifting away from scri -/

def U (c : Cyl) := {z | Regular c.g z}

lemma regU (c : Cyl) : c.lor.Regular 2 (U c) :=
  Lor.regular_ofSlice (fun _ m => Regular.sliced m)
    (isOpen_iff_mem_nhds.mpr fun _ m => Regular.eventually m)
    (fun _ m => (Regular.cd m).contDiffWithinAt)

lemma geoPath [Lor.GeoAPI] {q : Tangent (flat 4)}
    (ne : q.vec ≠ 0) (cau : c.lor.IsCausal q) (null : c.lor.normSq q = 0)
    {S : Set ℝ} (life : S ⊆ c.lor.life (U c) q) :
    GeoPath c.g S (c.lor.pos (U c) q) (fun t => (c.lor.flow (U c) q t).vec) := by
  have reg := regU c
  have geo := (reg.geoOn_flow q).mono life
  have l {t} (ht : t ∈ S) : c.lor.Lives (U c) q t := life ht
  refine ⟨fun _ m => (l m).pos_mem, fun _ m => ((l m).normSq_flow reg).trans null, ?_, ?_⟩
  · intro t m
    have neq := (l m).flow_vec_ne_zero reg ne
    have v := (l m).isCausal reg cau
    have s := Regular.sliced (l m).pos_mem
    exact s.causal_pos v neq
  · intro t m
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact c.lor.geoOn_flat_iff.mp geo t m

lemma of_through {y : Phase} (st : s ≤ t) (w : Through c.g c.dom s y t) :
    c.IsRay ⟨s, t, ray c.g s y⟩ := by
  have sub : Icc s t ⊆ uIcc s t := by rw [uIcc_of_le st]
  exact ⟨st, fun _ m => w.mem _ (sub m), fun _ m => (w.lives.sub (sub m)).finish.2,
    fun _ m => (w.lives.sub (sub m)).deriv.hasDerivWithinAt⟩

variable [Cyl.BarrierAPI]

lemma of_geo [CurvatureAPI] {z W : ℝ → V 4} {σ : ℝ → ℝ}
    (p : Arc c γ a b) (h : c.Good k M) (g : GeoPath c.g (σ '' Icc a b) z W)
    (cont : ContinuousOn σ (Icc a b)) (eqn : ∀ t ∈ Icc a b, z (σ t) = γ t) :
    ∃ r, Covers c γ a b r := by
  have conn := isPreconnected_Icc.image σ cont
  have m {t} (ht : t ∈ Icc a b) := mem_image_of_mem σ ht
  have sub : z '' (σ '' Icc a b) ⊆ c.dom := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [eqn t ht]
    exact p.maps ht
  have w := (g.endpoint conn (m p.left) (m p.right)).1.mono sub
  have l : z (σ a) 0 ≤ z (σ b) 0 := by
    rw [eqn a p.left, eqn b p.right]
    exact h.causal_time (p.causal le_rfl p.le le_rfl)
  refine ⟨_, of_through l w, congrFun (eqn a p.left) 0, congrFun (eqn b p.right) 0, ?_⟩
  intro t ht
  rw [← eqn t ht]
  change tx _ (ray _ _ _ _).1 = _
  rw [(g.endpoint conn (m p.left) (m ht)).2]
  exact tx_sp _

lemma positive [Lor.NormalAPI] [Lor.GeoAPI] [CurvatureAPI]
    (p : Arc c γ a b) (h : c.Good k M)
    (pos : ∀ t ∈ Icc a b, 0 < x (γ t)) (ne : γ a ≠ γ b) :
    ∃ r, Covers c γ a b r := by
  have maps : MapsTo γ (Icc a b) (U c) := fun _ m => h.regular (p.maps m) (pos _ m)
  have nc (t : ℝ) (ht : t ∈ Icc a b) (w : c.lor.Chron (U c) (γ a) (γ t)) : False :=
    (p.sub h ht).nc ((h.chron_univ (p.maps p.left) (p.maps ht)).mp (w.mono (subset_univ _)))
  obtain ⟨q, σ, _, neq, cau, null, _, cont, _, spec⟩ :=
    (regU c).null_param ordConnected_Icc ⟨p.left, fun _ m => m.1⟩
      p.path maps nc ⟨b, p.right, ne⟩
  have life : σ '' Icc a b ⊆ c.lor.life (U c) q := by
    rintro _ ⟨t, ht, rfl⟩
    exact (spec t ht).1
  exact of_geo p h (geoPath neq cau null life) cont (fun t m => (spec t m).2)

/-! ### Limit on a closed prefix -/

omit [Cyl.BarrierAPI] in
lemma normalized [Cyl.TravelAPI] (w : Covers c γ a b r) (h : c.Good k M) :
    ∃ r, Covers c γ a b r ∧ rad (r.mom r.a) = 1 := by
  have ne := w.ray.mom_ne _ w.ray.left
  exact ⟨_, ⟨w.ray.scale h (inv_pos.mpr (rad_pos_iff.mpr ne)), w.left, w.right, w.eq⟩,
    rad_dir ne⟩

lemma closed [Lor.NormalAPI] [Lor.GeoAPI] [CurvatureAPI] [Cyl.TravelAPI] [Cyl.CompactAPI]
    (p : Arc c γ a b) (h : c.Good k M)
    (pos : ∀ t ∈ Ico a b, 0 < x (γ t)) (ne : γ a ≠ γ b) :
    ∃ r, Covers c γ a b r := by
  let u := Ultrafilter.of (𝓝[<] b)
  have lt := p.le.lt_of_ne (fun e => ne (congrArg γ e))
  have ev' : ∀ᶠ i in u, i ∈ Ico a b := Ultrafilter.of_le _ (Ico_mem_nhdsLT lt)
  have ev : ∀ᶠ i in u, i ∈ Icc a b := ev'.mono fun _ v => Ico_subset_Icc_self v
  have ti : Tendsto (fun i => i) u (𝓝 b) :=
    tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
  have tg := (p.path.continuousOn b p.right).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ti, ev⟩)
  obtain ⟨rs, ers⟩ := ev_choose (show ∀ᶠ i in u, ∃ r, Covers c γ a i r ∧ rad (r.mom r.a) = 1 by
    filter_upwards [ev', ev, tg.eventually (compl_singleton_mem_nhds ne.symm)] with i lt m d
    obtain ⟨r, w⟩ := positive (p.sub h m) h
      (fun t v => pos t ⟨v.1, v.2.trans_lt lt.2⟩) (Ne.symm d)
    exact normalized w h)
  obtain ⟨r, hr, l, rgt, tr⟩ := (Cyl.Tends.const h).ray_ultra (u := u) (rs := rs)
    (tendsto_const_nhds.congr' (ers.mono fun _ v => v.1.left.symm))
    ((((continuous_apply _).tendsto _).comp tg).congr' (ers.mono fun _ v => v.1.right.symm))
    (p.maps p.left).1 (ers.mono fun _ v => v.1.ray) zero_lt_one
    (tendsto_const_nhds.congr' (ers.mono fun _ v => v.2.symm))
  refine ⟨r, hr, l, rgt, ?_⟩
  intro t ht
  have m := min_eq_left ht.2
  have tt : Tendsto (fun i => min t i) u (𝓝 t) := by
    simpa only [m] using (tendsto_const_nhds (x := t)).min ti
  have mt : ∀ᶠ i in u, min t i ∈ Icc a i :=
    ev.mono fun i v => ⟨le_min ht.1 v.1, min_le_right ..⟩
  have ty := (p.path.continuousOn t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tt, (mt.and ev).mono fun _ v => Icc_subset_Icc_right v.2.2 v.1⟩)
  exact tendsto_nhds_unique (tr.pos (((continuous_apply _).tendsto _).comp ty)
    (((ers.and mt).and ev).mono fun _ v => (p.sub h v.2).mem h v.1.1.1 v.1.2))
    (ty.congr' ((ers.and mt).mono fun _ v => (v.1.1.eq _ v.2).symm))

/-! ### After first hit -/

variable [Cyl.VariationAPI] [Cyl.GeneratorAPI] [Cyl.TransverseAPI]

lemma chron_after (e : c.Ends r) (h : c.Good k M) (w : c.Causal r.dst Q) (ne : r.dst ≠ Q) :
    c.Chron r.src Q := by
  let s := r.dst 0
  have m := e.dst_mem
  have hs : s ∈ c.times := m.1
  let n := c.label s r.dst
  have hn : rad n = 1 := h.rad_label m
  let f (t : ℝ) := c.face s t n
  have f0 : f (s + 0) = r.dst := by rw [add_zero]; exact h.face_label hs m e.dst
  have f1 : f (Q 0) = Q := by
    unfold f n
    rw [← h.causal_label w e.dst hs, h.face_label hs w.right_mem (h.causal_scri w e.dst)]
  have d : HasDerivAt f (c.gen r.dst) (s + 0) := by
    have d' : HasDerivAt f (c.gen (f (s + 0))) (s + 0) :=
      h.air.hasDerivAt_toFace hs (by rwa [add_zero]) (Scri.ne_of_unit hn)
    rwa [f0] at d'
  have der : HasDerivAt (fun t => f (s + t)) (c.gen r.dst) 0 :=
    (d.scomp (h := (s + ·)) _ ((hasDerivAt_id' _).const_add _)).congr_deriv (one_smul ℝ _)
  have ev := e.vary_dst h e.lt (γ := fun t => f (s + t)) f0 der.hasDerivWithinAt (e.weight_pos h)
  obtain ⟨t, v, lo, hi⟩ :=
    (ev.and (Ioc_mem_nhdsGT (sub_pos.mpr (h.causal_time_lt w ne)))).exists
  have ht : s + t ∈ c.times := h.up (le_add_of_nonneg_right lo.le) hs
  have le : s + t ≤ Q 0 := (add_comm ..).le.trans (le_sub_iff_add_le.mp hi)
  rw [← f1]
  exact h.pushUp.left (v (h.face_mem ht hn)) (h.causal_face hs hn ht le)

variable [Lor.NormalAPI] [Lor.GeoAPI] [CurvatureAPI] [Cyl.TravelAPI] [Cyl.CompactAPI]

lemma covers (p : Arc c γ a b) (h : c.Good k M) (hx : 0 < x (γ a)) (ne : γ a ≠ γ b) :
    ∃ r, Covers c γ a b r := by
  by_cases pos : ∀ t ∈ Ico a b, 0 < x (γ t)
  · exact closed p h pos ne
  push Not at pos
  obtain ⟨t, ht, ht'⟩ := pos
  have mt := Ico_subset_Icc_self ht
  obtain ⟨s, hs, qs, pos⟩ := Transverse.first_hit p.path.continuousOn p.maps hx mt
    (ht'.antisymm (p.maps mt).2.1)
  have ms : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans mt.2⟩
  have p' := p.sub h ms
  obtain ⟨r, w⟩ := closed p' h pos (fun e => hx.ne' ((congrArg x e).trans qs))
  have src := p'.src w
  have dst := p'.dst w
  have ending := w.ray.ends h (by rwa [src]) (by rwa [dst])
  have const (u : ℝ) (mu : u ∈ Icc a b) (l : s ≤ u) : γ s = γ u := by
    by_contra q
    apply (p.sub h mu).nc
    rw [← src]
    exact chron_after ending h (by rw [dst]; exact p.causal ms.1 l mu.2) (by rwa [dst])
  refine ⟨r, w.ray, w.left, w.right.trans (congrFun (const b p.right ms.2) 0), ?_⟩
  intro u mu
  rcases le_total u s with l | l
  · exact w.eq u ⟨mu.1, l⟩
  · rw [← const u mu l, w.eq s p'.right]

lemma lift (h : c.Good k M) (le : a ≤ b) (path : c.lor.CausalOn γ (Icc a b))
    (maps : MapsTo γ (Icc a b) c.dom) (hx : 0 < x (γ a))
    (ne : γ a ≠ γ b) (nc : ¬ c.Chron (γ a) (γ b)) :
    ∃ r, c.IsRay r ∧ r.src = γ a ∧ r.dst = γ b ∧
      ∀ t ∈ Icc a b, γ t 0 ∈ Icc r.a r.b ∧ r.pos (γ t 0) = γ t := by
  have p : Arc c γ a b := ⟨le, path, maps, nc⟩
  obtain ⟨r, w⟩ := covers p h hx ne
  exact ⟨_, w.ray, p.src w, p.dst w, fun t m => ⟨p.mem h w m, w.eq t m⟩⟩

lemma lift_causal (h : c.Good k M) (w : c.Causal P Q) (hx : 0 < x P)
    (ne : P ≠ Q) (nc : ¬ c.Chron P Q) :
    ∃ r, c.IsRay r ∧ r.src = P ∧ r.dst = Q := by
  obtain ⟨_, path, maps, rfl, rfl⟩ := w
  obtain ⟨r, e, src, dst, _⟩ := lift h zero_le_one path maps hx ne nc
  exact ⟨r, e, src, dst⟩

lemma lift_scri (h : c.Good k M) (w : c.Causal P Q) (hx : 0 < x P) (hq : x Q = 0)
    (nc : ¬ c.Chron P Q) : ∃ r, c.Ends r ∧ r.src = P ∧ r.dst = Q := by
  obtain ⟨r, e, rfl, rfl⟩ := lift_causal h w hx (fun v => hx.ne' ((congrArg x v).trans hq)) nc
  exact ⟨r, e.ends h hx hq, rfl, rfl⟩

lemma after (h : c.Good k M) (w : c.Causal P Q) (hx : 0 < x P) (hq : x Q = 0)
    (v : c.Causal Q z) (ne : Q ≠ z) : c.Chron P z := by
  by_cases r : c.Chron P Q
  · exact h.pushUp.left r v
  obtain ⟨_, e, rfl, rfl⟩ := lift_scri h w hx hq r
  exact chron_after e h v ne

public theorem provider : Cyl.LiftAPI where
  chron_after := chron_after
  lift := lift
  lift_causal := lift_causal
  lift_scri := lift_scri
  after := after

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Arrival.Lift
