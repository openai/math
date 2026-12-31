module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicShoot
import Mathlib.Analysis.Calculus.Deriv.Add -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRepresentative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic

-- internal

/-!
# Parallel transport and conservation

Along a geodesic, parallel fields exist for any prescribed initial value and
are unique. They preserve the bilinear pairing and future cone. This yields
the linear isometry `S.transport p u t` on any attainable geodesic segment
from zero to t, with the expected action on the whole maximal domain
(`Regular.parallel_transport`). No openness or completeness is assumed.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

open Set Filter Topology

variable {S : ST} {x : ℝ → S} {v A B : ℝ → X 4}
  {I : Set ℝ} {s t : ℝ}

open Mat Atlas -- internal

/-! ## Existence and uniqueness -/

lemma Parallel.bil (h : S.Parallel x v A I) (g : S.Parallel x v B I)
    (hS : S.Regular 1) (hx : S.Tangent x v I) (hI : OrdConnected I)
    (hs : s ∈ I) (ht : t ∈ I) :
    (S.g (x t)).bil (A t) (B t) = (S.g (x s)).bil (A s) (B s) := /-impl-/ by
  refine PathInt.const (fun r => (S.g (x r)).bil (A r) (B r)) hI hs ht fun r hr => ?_
  simpa using (h r hr).bil (g r hr) hS (hx r hr) hr

-- begin internal

private lemma local_ivp (hS : S.Regular 1) (hx : S.Geodesic x v I)
    (hI : OrdConnected I) (ht : t ∈ I) :
    ∃ J, RelOpen I J ∧ OrdConnected J ∧ t ∈ J ∧
      ∀ a ∈ J, ∀ u : X 4, ∃ A, S.Parallel x v A J ∧ A a = u := by
  obtain ⟨c, hc, hp⟩ := hS.good.exists_chart (hx.maps ht)
  obtain ⟨ε, he, hm⟩ := Metric.mem_nhdsWithin_iff.mp ((hx.tangent t ht).tendsto (hc.dom_mem hp))
  let J := Metric.ball t ε ∩ I
  have o : RelOpen I J := by
    rw [show J = I ∩ Metric.ball t ε from inter_comm ..]
    exact relOpen_inter Metric.isOpen_ball
  have ord := (convex_ball t ε).ordConnected.inter hI
  refine ⟨J, o, ord, ⟨Metric.mem_ball_self he, ht⟩, fun a ha u => ?_⟩
  have xj := hx.mono o.1
  have g := hS.repMetric hc
  have d := (geodesic_chart hS hc g hm).mp xj
  obtain ⟨A, h, e⟩ := Coord.exists_parallel (fun _ h => g.metricAt (hc.maps (hm h)))
    d.continuousOn d.continuousOn_vel ord ha ((c.jac (x a)).mv u)
  refine ⟨fun s => (c.jac (x s)).inv.mv (A s),
    (parallel_chart hS hc g xj.tangent hm).mpr ?_, ?_⟩
  · exact h.congr (eqOn_refl ..) (eqOn_refl ..) (fun _ h => (mv_inv_mv (hc.det _ (hm h)) _).symm)
  · simp only [e, inv_mv_mv (hc.det _ (hm ha))]

private structure Patch (S : ST) (x : ℝ → S) (v : ℝ → X 4) (I J : Set ℝ)
    (A : ℝ → X 4) : Prop where
  op : RelOpen I J
  ord : OrdConnected J
  sol : S.Parallel x v A J

-- end internal

lemma Parallel.unique (h : S.Parallel x v A I) (g : S.Parallel x v B I)
    (hS : S.Regular 1) (hx : S.Geodesic x v I) (hI : OrdConnected I)
    (hs : s ∈ I) (he : A s = B s) : EqOn A B I := /-impl-/ by
  intro t ht
  -- Pair against test fields built by local existence.
  refine hI.convex.isPreconnected.induction₂' (fun a b => A a = B a → A b = B b)
    ?_ (fun _ _ _ _ _ _ i j e => j (i e)) hs ht he
  intro r hr
  obtain ⟨J, o, ord, rj, ex⟩ := local_ivp hS hx hI hr
  have step {a b} (ha : a ∈ J) (hb : b ∈ J) (e : A a = B a) : A b = B b := by
    apply mv_injective (hS.det (hx.maps (o.1 hb)))
    funext i
    obtain ⟨C, p, c⟩ := ex b hb (axis (X 4) i)
    have xj := (hx.mono o.1).tangent
    rw [← bil_axis_left, ← bil_axis_left, ← c, p.bil (h.mono o.1) hS xj ord ha hb,
      p.bil (g.mono o.1) hS xj ord ha hb, e]
  filter_upwards [o.2 r rj] with b hb
  exact ⟨step rj hb, step hb rj⟩

lemma Geodesic.exists_parallel (h : S.Geodesic x v I)
    (hS : S.Regular 1) (hI : OrdConnected I) (hs : s ∈ I) (u : X 4) :
    ∃ A, S.Parallel x v A I ∧ A s = u := /-impl-/ by
  classical
  have eq {J A K B} (p : Patch S x v I J A) (q : Patch S x v I K B)
      {a} (aj : a ∈ J) (ak : a ∈ K) (e : A a = B a) : EqOn A B (J ∩ K) :=
    (p.sol.mono inter_subset_left).unique (q.sol.mono inter_subset_right) hS
      (h.mono (inter_subset_left.trans p.op.1)) (p.ord.inter q.ord) ⟨aj, ak⟩ e
  -- First, continue by gluing between any two points.
  let R s t w := ∃ J A, Patch S x v I J A ∧ s ∈ J ∧ t ∈ J ∧ A s = w
  have ex t (ht : t ∈ I) : R s t u := by
    refine hI.convex.isPreconnected.induction₂' (fun a b => ∀ w, R a b w) ?_ ?_ hs ht u
    · intro r hr
      obtain ⟨J, o, ord, rj, loc⟩ := local_ivp hS h hI hr
      have step {a b} (ha : a ∈ J) (hb : b ∈ J) (w) : R a b w := by
        obtain ⟨A, p, e⟩ := loc a ha w
        exact ⟨J, A, ⟨o, ord, p⟩, ha, hb, e⟩
      filter_upwards [o.2 r rj] with b hb
      exact ⟨step rj hb, step hb rj⟩
    · intro a b c _ _ _ ab bc w
      obtain ⟨J, A, p, aj, bj, e⟩ := ab w
      obtain ⟨K, B, q, bk, ck, f⟩ := bc (A b)
      have g : EqOn (J.piecewise A B) B K := (eqOn_piecewise _).mpr
        ⟨(eq q p bk bj f).symm, eqOn_refl ..⟩
      have o := p.op.union q.op
      have conn := IsPreconnected.union b bj bk
        p.ord.convex.isPreconnected q.ord.convex.isPreconnected
      refine ⟨_, J.piecewise A B, ⟨o, conn.ordConnected, .of_local ?_⟩,
        .inl aj, .inr ck, by simp [aj, e]⟩
      rintro r (rj | rk)
      · exact ⟨J, nhdsWithin_mono r o.1 (p.op.2 _ rj),
          p.sol.congr (eqOn_refl ..) (eqOn_refl ..) (piecewise_eqOn ..).symm⟩
      · exact ⟨K, nhdsWithin_mono r o.1 (q.op.2 _ rk),
          q.sol.congr (eqOn_refl ..) (eqOn_refl ..) g.symm⟩
  -- Now unite, again exploiting agreement on overlaps by uniqueness.
  choose! J A p sj tj e using ex
  refine ⟨fun t => A t t, .of_local (fun t ht => ?_), e s hs⟩
  refine ⟨_, (p t ht).op.2 _ (tj t ht), (p t ht).sol.congr (eqOn_refl ..) (eqOn_refl ..) ?_⟩
  intro a ha
  have ai := (p t ht).op.1 ha
  exact eq (p t ht) (p a ai) (sj t ht) (sj a ai)
    ((e t ht).trans (e a ai).symm) ⟨ha, tj a ai⟩

/-! ## Causal character -/

namespace Parallel

variable (h : S.Parallel x v A I) (hS : S.Regular 1)
  (hx : S.Geodesic x v I) (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I)
include h hS hx hI hs ht

lemma ne_zero (hne : A s ≠ 0) : A t ≠ 0 := /-impl-/ by
  exact fun e => hne (h.unique zero hS hx hI ht e hs)

lemma future (hv : S.Future (x s) (A s)) : S.Future (x t) (A t) := /-impl-/ by
  by_contra bad
  have nz : A t ≠ 0 := by rintro e; exact bad (e.symm ▸ future_zero ..)
  -- A switch from future to past would give a nonzero vector in both cones,
  -- by closedness.
  let f (r : ℝ) : S.tan := ⟨x r, A r⟩
  let F := {z : S.tan | S.Future z.base z.vec ∧ z ∈ S.tan.pts}
  let P := {z : S.tan | S.rev.Future z.base z.vec ∧ z ∈ S.tan.pts}
  have alt r (hr : r ∈ I) : f r ∈ F ∨ f r ∈ P :=
    (future_or_neg ((h.bil h hS hx.tangent hI hs hr).trans_le hv.1) _).imp
      (fun u => ⟨u, hx.maps hr⟩) (fun u => ⟨future_rev.mpr u, hx.maps hr⟩)
  have pt := (alt t ht).resolve_left fun u => bad u.1
  have conn := hI.convex.isPreconnected.image f (h.cont hS hx.tangent)
  obtain ⟨_, ⟨r, hr, rfl⟩, fr, pr⟩ := isPreconnected_closed_iff.mp conn
    (closure F) (closure P) isClosed_closure isClosed_closure
    (by
      rintro _ ⟨r, hr, rfl⟩
      exact (alt r hr).imp (fun u => subset_closure u) (fun u => subset_closure u))
    ⟨_, mem_image_of_mem f hs, subset_closure ⟨hv, hx.maps hs⟩⟩
    ⟨_, mem_image_of_mem f ht, subset_closure pt⟩
  have m : f r ∈ S.tan.pts := hx.maps hr
  have fut := hS.future_tan m (frequently_nhdsWithin_iff.mpr (mem_closure_iff_frequently.mp fr))
  have pas := hS.rev.future_tan m (frequently_nhdsWithin_iff.mpr (mem_closure_iff_frequently.mp pr))
  apply ((hS.oriented _ (hx.maps hr)).dot_pos fut (h.ne_zero hS hx hI ht hr nz)).not_ge
  simpa using (future_rev.mp pas).2

lemma timelike (hv : S.Timelike (x s) (A s)) : S.Timelike (x t) (A t) := /-impl-/ by
  exact ⟨(h.bil h hS hx.tangent hI hs ht).trans_lt hv.1,
    (hS.oriented _ (hx.maps ht)).dot_pos (h.future hS hx hI hs ht hv.future)
      (h.ne_zero hS hx hI hs ht hv.ne)⟩

lemma lightlike (hv : S.Lightlike (x s) (A s)) : S.Lightlike (x t) (A t) := /-impl-/ by
  exact ⟨(h.bil h hS hx.tangent hI hs ht).trans hv.1,
    (hS.oriented _ (hx.maps ht)).dot_pos (h.future hS hx hI hs ht hv.future)
      (h.ne_zero hS hx hI hs ht hv.ne)⟩

end Parallel

namespace Geodesic

variable (h : S.Geodesic x v I) (hS : S.Regular 1)
  (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I)
include h hS hI hs ht

lemma bil : (S.g (x t)).bil (v t) (v t) = (S.g (x s)).bil (v s) (v s) := /-impl-/
  h.parallel.bil h.parallel hS h.tangent hI hs ht

lemma ne_zero (hne : v s ≠ 0) : v t ≠ 0 := /-impl-/
  h.parallel.ne_zero hS h hI hs ht hne

lemma future (hv : S.Future (x s) (v s)) : S.Future (x t) (v t) := /-impl-/
  h.parallel.future hS h hI hs ht hv

lemma timelike (hv : S.Timelike (x s) (v s)) : S.Timelike (x t) (v t) := /-impl-/
  h.parallel.timelike hS h hI hs ht hv

lemma lightlike (hv : S.Lightlike (x s) (v s)) : S.Lightlike (x t) (v t) := /-impl-/
  h.parallel.lightlike hS h hI hs ht hv

end Geodesic

/-! ## Parallel transport matrix -/

namespace Regular

variable (hS : S.Regular 2) {p : S} {u : X 4}
include hS

-- begin internal

private lemma one : S.Regular 1 := hS.of_le (by decide)

private lemma aux (ht : t ∈ S.times p u)
    (g : S.Parallel (S.shoot p u) (S.shootVel p u) A (uIcc 0 t)) :
    (S.transport p u t).mv (A 0) = A t := by
  have h := hS.geodesic_to ht
  choose y q i using h.exists_parallel hS.one ordConnected_uIcc left_mem_uIcc
  have eq {Z} (b : S.Parallel (S.shoot p u) (S.shootVel p u) Z (uIcc 0 t)) {a} (e : Z 0 = a) :
      y a t = Z t :=
    (q a).unique b hS.one h ordConnected_uIcc left_mem_uIcc ((i a).trans e.symm) right_mem_uIcc
  let L : X 4 →ₗ[ℝ] X 4 :=
    { toFun := fun a => y a t
      map_add' := fun a b => eq ((q a).add (q b)) (by simp [i])
      map_smul' := fun c a => eq ((q a).const_smul c) (by simp [i]) }
  let P (M : Mat 4) := ∀ a, ∃ Z, S.Parallel (S.shoot p u) (S.shootVel p u) Z (uIcc 0 t) ∧
    Z 0 = a ∧ Z t = M.mv a
  have e : P (S.transport p u t) := by
    refine Classical.epsilon_spec (p := P) ⟨Mat.ofCLM L.toContinuousLinearMap,
      fun a => ⟨_, q a, i a, ?_⟩⟩
    exact (mv_ofCLM L.toContinuousLinearMap a).symm
  obtain ⟨Z, b, e, m⟩ := e (A 0)
  rw [← m, ← eq b e]
  exact eq g rfl

-- end internal

lemma transport_zero (hp : p ∈ S.pts) (u : X 4) : S.transport p u 0 = Mat.one 4 := /-impl-/ by
  apply ext_mv
  intro a
  have ht : 0 ∈ S.times p u := zero_mem_times.mpr hp
  obtain ⟨A, g, rfl⟩ := (hS.geodesic_to ht).exists_parallel hS.one ordConnected_uIcc left_mem_uIcc a
  rw [hS.aux ht g, one_mv]

lemma parallel_transport (p : S) (u a : X 4) :
    S.Parallel (S.shoot p u) (S.shootVel p u) (fun t => (S.transport p u t).mv a)
      (S.times p u) := /-impl-/ by
  by_cases hp : p ∈ S.pts
  · obtain ⟨A, g, rfl⟩ := (hS.geodesic_shoot p u).exists_parallel hS.one ordConnected_times
      (zero_mem_times.mpr hp) a
    exact g.congr (eqOn_refl ..) (eqOn_refl ..)
      (fun _ ht => (hS.aux ht (g.mono (time_mono ht))).symm)
  · exact fun _ ht => (hp (mem_of_time ht)).elim

lemma transport_eq (h : S.Geodesic x v I) (g : S.Parallel x v A I)
    (hI : OrdConnected I) (hs : s ∈ I) (ht : t ∈ I) :
    (S.transport (x s) (v s) (t-s)).mv (A s) = A t := /-impl-/ by
  have m : MapsTo (s+·) (uIcc 0 (t-s)) I := by
    rw [mapsTo_iff_image_subset, image_const_add_uIcc, add_zero, add_sub_cancel]
    exact hI.uIcc_subset hs ht
  have b := g.comp (g := fun _ => 1) m (fun _ _ => ((hasDerivAt_id' _).const_add s).hasDerivWithinAt)
  simp only [one_smul] at b
  obtain ⟨_, e, f⟩ := (h.translate m).eq_shoot hS ordConnected_uIcc left_mem_uIcc
    (p := x s) (v := v s) (by simp) (by simp)
  simpa [Function.comp_def] using hS.aux (h.mem_times hI hs ht) (b.congr e f (eqOn_refl ..))

lemma transport_add (hs : s ∈ S.times p u) (ht : s+t ∈ S.times p u) :
    S.transport p u (s+t) =
      (S.transport (S.shoot p u s) (S.shootVel p u s) t).mm (S.transport p u s) := /-impl-/ by
  apply ext_mv
  intro a
  rw [mm_mv]
  simpa using (hS.transport_eq (hS.geodesic_shoot p u) (hS.parallel_transport p u a)
    ordConnected_times hs ht).symm

variable (ht : t ∈ S.times p u)
include ht

lemma transport_pull : (S.g (S.shoot p u t)).pull (S.transport p u t) = S.g p := /-impl-/ by
  apply ext_bil
  intro a b
  rw [pull_bil]
  have hp := mem_of_time ht
  simpa [hS.transport_zero hp, shoot_zero hp] using
    (hS.parallel_transport p u a).bil (hS.parallel_transport p u b) hS.one
      (hS.geodesic_shoot p u).tangent ordConnected_times (zero_mem_times.mpr hp) ht

lemma transport_det : (S.transport p u t).det ≠ 0 := /-impl-/ by
  intro e
  apply hS.det (mem_of_time ht)
  rw [← hS.transport_pull ht, det_pull, e]
  simp

lemma transport_vel : (S.transport p u t).mv u = S.shootVel p u t := /-impl-/ by
  simpa [shootVel_zero (mem_of_time ht)] using hS.aux ht (hS.geodesic_to ht).parallel

lemma transport_future {a : X 4} (ha : S.Future p a) :
    S.Future (S.shoot p u t) ((S.transport p u t).mv a) := /-impl-/ by
  have hp := mem_of_time ht
  apply (hS.parallel_transport p u a).future hS.one (hS.geodesic_shoot p u) ordConnected_times
    (zero_mem_times.mpr hp) ht
  simpa [shoot_zero hp, hS.transport_zero hp]

lemma shoot_bil : (S.g (S.shoot p u t)).bil (S.shootVel p u t) (S.shootVel p u t) =
    (S.g p).bil u u := /-impl-/ by
  rw [← hS.transport_vel ht, ← pull_bil, hS.transport_pull ht]

lemma shoot_ne (hu : u ≠ 0) : S.shootVel p u t ≠ 0 := /-impl-/ by
  rw [← hS.transport_vel ht, ← mv_zero (S.transport p u t)]
  exact (mv_injective (hS.transport_det ht)).ne hu

lemma shoot_future (hu : S.Future p u) :
    S.Future (S.shoot p u t) (S.shootVel p u t) := /-impl-/ by
  rw [← hS.transport_vel ht]
  exact hS.transport_future ht hu

lemma shoot_timelike (hu : S.Timelike p u) :
    S.Timelike (S.shoot p u t) (S.shootVel p u t) := /-impl-/ by
  have hp := mem_of_time ht
  apply (hS.geodesic_to ht).timelike hS.one ordConnected_uIcc left_mem_uIcc right_mem_uIcc
  rwa [shoot_zero hp, shootVel_zero hp]

lemma shoot_lightlike (hu : S.Lightlike p u) :
    S.Lightlike (S.shoot p u t) (S.shootVel p u t) := /-impl-/ by
  have hp := mem_of_time ht
  apply (hS.geodesic_to ht).lightlike hS.one ordConnected_uIcc left_mem_uIcc right_mem_uIcc
  rwa [shoot_zero hp, shootVel_zero hp]

end Regular

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
