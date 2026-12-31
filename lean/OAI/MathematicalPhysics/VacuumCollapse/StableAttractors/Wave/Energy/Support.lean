module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBad
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Footprint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

-- internal

/-!
# Causal domain of dependence

Two ways to globalize the local support principles:

* On a compact footprint K control a patch U with no past-causal exits
  from the target point. If the bad set descends locally in U, then a bad
  target gives a causal link to a bad point outside U, contradiction.
  This yields `Footprint.zero` via `descends_wave`.
* In an outflow window, we can trace support backward right up to the
  boundary, as long as the wave inequality is available there.
  This yields `support_window` via `descends_window`.

Both follow by spacetime descent for an ambient chart with cones
containing the wave ones (`cause`). Its time tests are tests for
the wave metric once extended off the spacetime set.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {S K U : Set (X 4)} {g : X 4 → Mat 4} {p : X 4 → WP} {a b : ℝ} {x : X 4}

/-- Cause by spacetime descent, using cone inclusion on the nonterminal bad set. -/
lemma cause (hr : (ST.coord S g).Regular 1) {B F : Set (X 4)} (hs : B ⊆ S)
    (hc : IsCompact B) (hf : IsClosed (B ∩ F))
    (hg : ∀ y ∈ B \ F, (p y).Good)
    (hn : ∀ y ∈ B \ F, ∀ v, Future (p y).metric dtCov v → Future (g y) dtCov v)
    (hd : ∀ y ∈ B \ F, Descends (p y).metric B y)
    (hx : x ∈ B) :
    ∃ y ∈ F, (ST.coord S g).LeIn B y x := /-impl-/ by
  classical
  refine ST.descent hr hs hc (fun y hy => ST.tempoAt_time hr (hs hy)) hf ?_ hx
  intro y hy s ht
  have ys := hs hy.1
  have extn (f : X 4 → ℝ) (m : f ∈ s) :
      ∃ k, ClockAt (p y).metric k y ∧ k =ᶠ[𝓝[S] y] f := by
    obtain ⟨k, e, r⟩ : CNearAt 1 f S y := (ht f m).reg (mem_singleton _) ys
    have reg : CAt 1 k y := mem_of_mem_nhdsWithin ys r
    have t := (ST.tempoAt_coord hr ys reg).mp ((ht f m).congr hr ys e.symm)
    refine ⟨k, ⟨reg, (hg y hy).temporal.isTime_iff.mpr fun v hv ne => ?_⟩, e⟩
    rw [Chop.differential]
    exact t v (hn y hy v hv) ne
  choose! k ck eq using extn
  refine (hd y hy (s.image k) ?_).mp ?_
  · intro f m
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp m
    exact ck g hg
  · have ev : ∀ᶠ z in 𝓝[S] y, ∀ f ∈ s, k f z = f z := s.eventually_all.mpr eq
    filter_upwards [ev.filter_mono (nhdsWithin_mono y hs)] with z ez lt f m
    rw [← ez f m, ← mem_of_mem_nhdsWithin ys ev f m]
    exact lt.2 _ (Finset.mem_image_of_mem _ m)

lemma Footprint.mem_u (hp : Footprint S g a b K U p) (hx : NoExit S g K U x) : x ∈ U := /-impl-/
  hx.2 x (ST.LeIn.refl (hp.chart hx.1) hx.1)

lemma face_top {G : Mat 4} (hg : Temporal G) :
    PastFace G (Wave.slab (Iic b)) x := /-impl-/ by
  let f := fun y : X 4 => y 0 - b
  refine ⟨{f}, ?_, .of_forall fun y => by simp [Wave.slab, f]⟩
  simp only [Finset.mem_singleton, forall_eq]
  refine ⟨by unfold CAt f; fun_prop, hg.isTime_iff.mpr fun v hv ne => ?_⟩
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  rw [Chop.differential, show fderiv ℝ f x = L from
    (L.hasFDerivAt.sub_const b).fderiv]
  change 0 < v 0
  simpa using hg.isTime_iff.mp hg.isTime v hv ne

lemma Footprint.face (hp : Footprint S g a b K U p) (hx : x ∈ U)
    (hg : (p x).Good) (ht : x 0 ≠ a) : PastFace (p x).metric U x := /-impl-/ by
  obtain ⟨F, hf, e⟩ := face_top (b := b) (x := x) hg.temporal
  refine ⟨F, hf, ?_⟩
  filter_upwards [e, eventually_nhdsWithin_iff.mp (hp.open_rel _ hx),
    (continuous_apply 0).continuousAt.eventually
      (le_mem_nhds ((hp.slab hx).1.lt_of_ne ht.symm))] with y ey hy yt
  exact ⟨fun m => ey.mp (hp.slab m).2, fun m => hy ⟨yt, ey.mpr m⟩⟩

/-- Abstract bad-set propagation. P is relatively closed on U, avoiding the floor,
and badness descends. -/
theorem Footprint.excludes (hp : Footprint S g a b K U p)
    (hg : ∀ y ∈ U, (p y).Good)
    {P : Set (X 4)}
    (hopen : ∀ y ∈ U, y ∉ P → Pᶜ ∈ 𝓝[U] y)
    (hstep : ∀ y ∈ U, y ∈ P → Descends (p y).metric (U ∩ P) y)
    (hx : NoExit S g K U x) :
    x ∉ P := /-impl-/ by
  let B := closure (U ∩ P)
  have sub : B ⊆ K := closure_minimal (inter_subset_left.trans hp.sub) hp.compact.isClosed
  have hc : IsCompact B := hp.compact.of_isClosed_subset isClosed_closure sub
  have sl : B ⊆ Wave.slab (Icc a b) :=
    closure_minimal (inter_subset_left.trans hp.slab) Chop.slab_closed
  have hf : IsClosed (B ∩ Uᶜ) := by
    refine isClosed_iff_frequently.mpr fun y freq =>
      ⟨isClosed_iff_frequently.mp hc.isClosed y (freq.mono fun _ h => h.1), fun m => freq ?_⟩
    exact (eventually_nhdsWithin_iff.mp (hp.open_rel y m)).mono fun _ e h => h.2 (e (sl h.1))
  have step (y) (hy : y ∈ B \ Uᶜ) : Descends (p y).metric B y := by
    have yu : y ∈ U := not_not.mp hy.2
    have yp : y ∈ P := by
      by_contra h
      exact (mem_closure_iff_frequently.mp hy.1)
        ((eventually_nhdsWithin_iff.mp (hopen y yu h)).mono fun _ e m => e m.1 m.2)
    exact fun f hf => (hstep y yu yp f hf).filter_mono (nhdsWithin_mono y subset_closure)
  intro mx
  obtain ⟨y, yn, yx⟩ := cause hp.reg (sub.trans hp.chart) hc hf
    (fun y m => hg y (not_not.mp m.2)) (fun y m => hp.cone y (not_not.mp m.2))
    step (subset_closure ⟨hp.mem_u hx, mx⟩)
  exact yn (hx.2 y (yx.mono sub))

lemma closed_bad {s : Set (X 4)} {r : X 4 → Prop} :
    IsClosed {x | ¬ ∀ᶠ y in 𝓝[s] x, r y} := /-impl-/ by
  apply isClosed_compl_iff.mpr
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact (eventually_nhdsWithin_iff.mp hx).eventually_nhds.mono
    fun _ => eventually_nhdsWithin_iff.mpr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u v : X 4 → E}

-- begin internal

omit [FiniteDimensional ℝ E] in
private lemma off {s : Set (X 4)} (hx : x ∈ s) (hn : x ∉ {y | ¬ jet u v =ᶠ[𝓝[s] y] 0}) :
    u x = 0 ∧ v x = 0 :=
  have j := mem_of_mem_nhdsWithin hx (not_not.mp hn)
  ⟨congrFun j none, congrFun j (some 0)⟩

-- end internal

/-- Domain of dependence from a compact causal footprint, in a relatively open patch. -/
theorem Footprint.zero (hp : Footprint S g a b K U p)
    (hq : Quiet p u v U)
    (h0 : ∀ y ∈ U, y 0 = a → u y = 0 ∧ v y = 0)
    (hx : NoExit S g K U x) :
    jet u v =ᶠ[𝓝[Wave.slab (Icc a b)] x] 0 := /-impl-/ by
  let P := {y | ¬ jet u v =ᶠ[𝓝[U] y] 0}
  have hc : IsClosed P := closed_bad
  have step (y) (hy : y ∈ U) (m : y ∈ P) : Descends (p y).metric (U ∩ P) y := by
    have ht : y 0 ≠ a := by
      intro e
      have lim := slice_lim (hp.slab hy)
      exact m ((Quiet.initial ordConnected_Icc (hp.slab hy) (hp.open_rel y hy) hq
        ((lim.eventually (hp.open_rel y hy)).mono fun z hz => h0 _ hz e)).filter_mono
          (nhdsWithin_mono y hp.slab))
    refine descends_wave hy (hp.face hy (hq.good y hy) ht) ⟨U, self_mem_nhdsWithin, hq⟩ m ?_
    filter_upwards [self_mem_nhdsWithin] with z hz hn
    exact off hz (fun h => hn ⟨hz, h⟩)
  have hnx := hp.excludes hq.good
    (fun y _ m => mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds m)) step hx
  exact (show jet u v =ᶠ[𝓝[U] x] 0 from not_not.mp hnx).filter_mono
    (nhdsWithin_le_iff.mpr (hp.open_rel x (hp.mem_u hx)))

/--
Support in an outflow window. F cuts out a relatively closed subset in the window closure
containing the nonzero data; outside F the equation must be homogeneous up to lower
order. Then all activity has causal origin in F.
-/
theorem support_window {s F : Set (X 4)} (hw : Window (Icc a b) s)
    (he : Escapes (fun y => (p y).metric) 1 s)
    (hreg : (ST.coord S g).Regular 1)
    (hsub : closure s ⊆ S)
    (hcone : ∀ y ∈ closure s, ∀ w,
      Future (p y).metric dtCov w → Future (g y) dtCov w)
    (hF : IsClosed (closure s ∩ F))
    (hq : Quiet p u v (closure s \ F))
    (h0 : ∀ y ∈ s \ F, y 0 = a → u y = 0 ∧ v y = 0)
    (hx : ¬ jet u v =ᶠ[𝓝[s] x] 0) :
    ∃ y ∈ F, (ST.coord S g).LeIn (closure s) y x := /-impl-/ by
  let B := {y | ¬ jet u v =ᶠ[𝓝[s] y] 0}
  have hc : IsClosed B := closed_bad
  have sub : B ⊆ closure s := by
    intro y hy
    exact mem_closure_iff_frequently.mpr fun h =>
      hy (eventually_nhdsWithin_iff.mpr (h.mono fun _ hn m => (hn m).elim))
  have cB := hw.bounded.isCompact_closure.of_isClosed_subset hc sub
  have cF : IsClosed (B ∩ F) := by
    simpa [← inter_assoc, inter_eq_left.mpr sub] using hc.inter hF
  have step (y) (hy : y ∈ B \ F) : Descends (p y).metric B y := by
    have ev : closure s \ F ∈ 𝓝[closure s] y := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hF.isOpen_compl.mem_nhds (show y ∈ (closure s ∩ F)ᶜ from fun h => hy.2 h.2))]
        with z hz hn
      exact ⟨hz, fun m => hn ⟨hz, m⟩⟩
    refine descends_window hw he (sub hy.1) ⟨_, ev, hq⟩ ?_ hy.1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono y subset_closure ev] with z hz m how
    exact how.elim (off hz) (h0 z ⟨hz, m.2⟩)
  obtain ⟨y, m, le⟩ := cause hreg (sub.trans hsub) cB cF
    (fun y m => hq.good y ⟨sub m.1, m.2⟩) (fun y m => hcone y (sub m.1)) step hx
  exact ⟨y, m, le.mono sub⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
