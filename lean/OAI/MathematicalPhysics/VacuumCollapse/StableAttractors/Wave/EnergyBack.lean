module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary -- internal
import Mathlib.Analysis.Calculus.Deriv.MeanValue -- internal
import Mathlib.Analysis.Calculus.MeanValue

-- internal

/-!
# Backward causal invariance of outflow domains

For “Which rays contribute?” (V A5.3); replaces the graph-height argument.

From invariance under timelike motion to invariance under causal motion,
including the corresponding result for the closure in each slice.
We work on the slab determined by the path endpoints; if nondegenerate,
it has incoming and outgoing spacelike faces, so push-up is available.
For slice closure, approximate the initial point by interior points with
a timelike path to the same final point; openness lets us end in the tube,
and local backward projection along timelike lines returns to the initial slice.

Also: localization of the outflow condition for gluing. This uses just
the definition, requiring no regularity for the coefficients.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {I : Set ℝ} {p : X 4 → WP} {D : ℝ → Set (X 3)}
  {a b : ℝ} {x : ℝ → X 4}

-- begin internal

namespace Back

/-! ## Pushing up causal paths -/

abbrev G (p : X 4 → WP) := fun x => (p x).metric
abbrev S (p : X 4 → WP) (a b : ℝ) :=
  ST.coord (slab (Icc a b)) (G p)

variable {y z : X 4}

lemma slab_inner (ht : y 0 ∈ Ioo a b) : y ∈ interior (slab (Icc a b)) :=
  mem_interior_iff_mem_nhds.mpr ((continuous_apply 0).continuousAt (Icc_mem_nhds ht.1 ht.2))

lemma slab_reg (hp : Energy.Regular p (slab (Icc a b))) (h : a < b) :
    (S p a b).Regular 1 := by
  refine ST.regular_coord_of_near ?_ ?_ (fun x hx => (hp.good x hx).temporal) continuousOn_const
  · exact slab_Icc_thick h
  · have hc : COn 1 (G p) (slab (Icc a b)) := fun x hx =>
      ((hp.good x hx).cAt_metric.of_le (by simp)).comp x (hp.smooth x hx)
    exact fun _ _ => ⟨G p, .rfl, mem_of_superset self_mem_nhdsWithin fun y hy => hc y hy⟩

lemma slab_base (hs : (S p a b).Regular 1) (h : a < b) (e : y 0 = a) :
    (S p a b).BaseAt {z | z 0 = a} y := by
  have m : y 0 ∈ Icc a b := by rw [e]; exact left_mem_Icc.mpr h.le
  refine ST.baseAt_coord (f := fun z => z 0 - a) hs m e ?_ ?_ ?_ ?_
  · unfold CAt; fun_prop
  · intro v hv ne
    let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    rw [show fderiv ℝ (fun z : X 4 => z 0 - a) y = L from
      (L.hasFDerivAt.sub_const a).fderiv]
    exact Temporal.coord_pos (hs.oriented y m) hv ne
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (ge_mem_nhds (e.trans_lt h))]
      with z hz
    simp [slab, hz]
  · simp [sub_eq_zero]

lemma slab_top (hs : (S p a b).Regular 1) (h : a < b) (e : y 0 = b) :
    (S p a b).rev.BaseAt {z | z 0 = b} y := by
  have m : y 0 ∈ Icc a b := by rw [e]; exact right_mem_Icc.mpr h.le
  refine ST.baseAt_coord (f := fun z => b - z 0) hs.rev m e ?_ ?_ ?_ ?_
  · unfold CAt; fun_prop
  · intro v hv ne
    have hm : (S p a b).Future y (-v) := ST.future_rev.mp hv
    let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    rw [show fderiv ℝ (fun z : X 4 => b - z 0) y = -L from
      (L.hasFDerivAt.const_sub b).fderiv]
    exact Temporal.coord_pos (hs.oriented y m) hm (neg_ne_zero.mpr ne)
  · filter_upwards [(continuous_apply 0).continuousAt.eventually
      (le_mem_nhds (h.trans_eq e.symm))] with z hz
    simp [slab, hz]
  · exact .of_forall fun _ => eq_comm.trans sub_eq_zero.symm

lemma slab_gate (hs : (S p a b).Regular 1) (h : a < b) : (S p a b).Gated := by
  intro y hy
  rcases hy.1.eq_or_lt with e | l
  · exact .inl ((slab_base hs h e.symm).inGate hs)
  rcases hy.2.eq_or_lt with e | r
  · exact .inr ((slab_top hs h e).inGate hs.rev)
  refine .inl (hs.inGate ⟨hy, fun c m _ => ?_⟩)
  obtain rfl : c = Chart.euclid _ := m
  exact slab_inner ⟨l, r⟩

lemma arc (h : Outflow p (Icc a b) D)
    (hyz : (S p a b).ArcIn (slab (Icc a b)) y z) :
    z ∈ tube D → y ∈ tube D := by
  obtain ⟨x, v, hx, _, rfl, rfl⟩ := hyz
  obtain ⟨m, diff, c, t⟩ := ST.arc_coord_iff.mp hx
  exact h.back x v m c (fun t' ht => ⟨diff t' ht, t t' ht⟩)

lemma lt (h : Outflow p (Icc a b) D) (hyz : (S p a b).Lt y z) :
    z ∈ tube D → y ∈ tube D := by
  induction hyz with
  | single a => exact arc h a
  | tail _ a ih => exact ih ∘ arc h a

/-- Push up the final point to apply timelike outflow. -/
lemma cell (h : Outflow p (Icc a b) D) (hs : (S p a b).Regular 1)
    (hab : a < b) (hz : z 0 = b) (le : (S p a b).Le y z) (hne : y ≠ z)
    (hm : z ∈ tube D) : y ∈ tube D := by
  have freq := (slab_top hs hab hz).approx_left hs.rev (slab_gate hs hab).rev
    (le.rev hs) hne.symm
  obtain ⟨w, ⟨_, l⟩, m⟩ := (freq.and_eventually (h.nhds z le.right hm)).exists
  exact lt h l.unrev m

/-- Now push up the starting point and use openness at the end. -/
lemma closure_path (h : Outflow p (Icc a b) D) (hs : (S p a b).Regular 1)
    (hab : a < b) (hy : y 0 = a) (le : (S p a b).Le y z) (hne : y ≠ z)
    (hm : z.tail ∈ closure (Torus.cell (D (z 0)))) :
    ∃ᶠ w in 𝓝 y, w ∈ slab (Icc a b) ∩ tube D := by
  have hg := slab_gate hs hab
  refine (((slab_base hs hab hy).approx_left hs hg le hne).filter_mono
    nhdsWithin_le_nhds).mono ?_
  rintro w ⟨_, l⟩
  refine ⟨l.left, ?_⟩
  have lim := slice_lim le.right
  obtain ⟨u, um, wu⟩ := ((mem_closure_iff_frequently.mp hm).and_eventually
    (lim.eventually (ST.Lt.eventually_right l hs hg))).exists
  exact lt h wu (by simpa [tube])

lemma unit {g : Mat 4} (h : Temporal g) :
    ∃ v, v 0 = 1 ∧ Timelike g dtCov v :=
  ⟨g.lapse • g.normal, by simp [h.normal_zero, h.lapse_pos.ne'],
    h.normal_timelike.smul h.lapse_pos⟩

/-- At the bottom, project onto the base to get slice closure. -/
lemma closure_base (h : Outflow p (Icc a b) D) (hp : Energy.Regular p (slab (Icc a b)))
    (hy : y 0 = a) (ym : y ∈ slab (Icc a b))
    (freq : ∃ᶠ w in 𝓝 y, w ∈ slab (Icc a b) ∩ tube D) :
    y.tail ∈ closure (Torus.cell (D (y 0))) := by
  obtain ⟨v, v0, hv⟩ := unit (hp.good y ym).temporal
  let π (w : X 4) := w - (w 0 - a) • v
  have lim : Tendsto (fun w => (π w, w 0 - a)) (𝓝 y) (𝓝 (y, 0)) := by
    have c : Continuous (fun w => (π w, w 0 - a)) := by unfold π; fun_prop
    simpa [π, hy] using c.tendsto y
  have lim' : Tendsto (fun w => (π w).tail) (𝓝 y) (𝓝 y.tail) :=
    (X.continuous_tail.tendsto y).comp lim.fst_nhds
  have ev := lim.eventually (h.back_parallel hp ordConnected_Icc ym hv)
  refine mem_closure_iff_frequently.mpr (lim'.frequently ?_)
  refine (freq.and_eventually ev).mono fun w ⟨m, step⟩ => ?_
  have we : π w 0 = y 0 := by simp [π, v0, hy]
  rw [← we]
  exact step (sub_nonneg.mpr m.1.1) (show π w 0 ∈ Icc a b by rw [we]; exact ym)
    (by simpa [π] using m)

variable {v : ℝ → X 4}

lemma time_deriv {r : ℝ} {z : X 4} (h : HasDerivWithinAt x z I r) :
    HasDerivWithinAt (fun t => x t 0) (z 0) I r :=
  (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt r h

lemma time_mono (hv : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t ∧
      Future (G p (x t)) dtCov (v t)) :
    MonotoneOn (fun t => x t 0) (Icc a b) := by
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (time_deriv (hv t ht).1).continuousWithinAt)
    (fun t ht => (time_deriv (hv t (interior_subset ht)).1).mono interior_subset)
    (fun t ht => by simpa using (hv t (interior_subset ht)).2.2)

/-- Restricting to the slab gives both backward-invariance results. -/
lemma back (h : Outflow p I D)
    (hp : Energy.Regular p (slab I)) (hi : I.OrdConnected)
    (hab : a ≤ b) (hx : MapsTo x (Icc a b) (slab I))
    (he : ∀ t ∈ Icc a b, ∃ v, HasDerivWithinAt x v (Icc a b) t ∧
      Future (G p (x t)) dtCov v) :
    (x b ∈ tube D → x a ∈ tube D) ∧
    ((x b).tail ∈ closure (Torus.cell (D (x b 0))) →
      (x a).tail ∈ closure (Torus.cell (D (x a 0)))) := by
  rcases eq_or_ne (x a) (x b) with e | hne
  · rw [e]; exact ⟨id, id⟩
  choose! v hv using he
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have ht := time_mono hv
  have ab : a < b := hab.lt_of_ne fun e => hne (congrArg x e)
  -- Nontrivial arc, hence strict time gain (otherwise velocity vanishes).
  have strict : x a 0 < x b 0 := by
    refine (ht ha hb hab).lt_of_ne fun e => hne ?_
    have c (t) (m : t ∈ Icc a b) : x t 0 = x a 0 :=
      (ht ha m m.1).antisymm ((ht m hb m.2).trans_eq e.symm) |>.symm
    have z (t) (m : t ∈ Icc a b) : v t = 0 := by
      have u := uniqueDiffOn_Icc ab t m
      have eq : 0 = v t 0 := u.eq_deriv _
        ((hasDerivWithinAt_const t _ (x a 0)).congr c (c t m)) (time_deriv (hv t m).1)
      by_contra n
      exact ((hp.good _ (hx m)).temporal.coord_pos (hv t m).2 n).ne eq
    have n := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun t m => (hv t m).1) (fun t m => by simp [z t m]) hb ha
    simpa [sub_eq_zero] using n
  have sub := hi.out (hx ha) (hx hb)
  have hm := h.mono sub
  have hp' := hp.mono (show slab (Icc (x a 0) (x b 0)) ⊆ slab I from fun _ m => sub m)
  have hs := slab_reg hp' strict
  have hc := ST.causal_coord hs ordConnected_Icc
    (fun _ m => ⟨ht ha m m.1, ht m hb m.2⟩)
    (fun t m => (hv t m).1) (fun t m => (hv t m).2)
  have l := hc.le_icc hab
  exact ⟨cell hm hs strict rfl l hne, fun m =>
    closure_base hm hp' rfl l.left (closure_path hm hs strict rfl l hne m)⟩

/-! ## Localizing outflow -/

/-- A slab can be covered by translations into a reference slab;
locally we ask for a translation for the times just above the point
and one (possibly different) just below it. -/
lemma glue {A : Set ℝ} {q : X 4 → WP} (h : Outflow p I D)
    (tile : ∀ y : X 4, ∀ r : Set ℝ, r = Ici (y 0) ∨ r = Iic (y 0) → ∃ z : X 4,
      (∀ w, w + z ∈ tube D ↔ w ∈ tube D) ∧
      (∀ w ∈ slab A ∩ closure (slab A ∩ tube D), p (w + z) = q w) ∧
      ∀ᶠ w in 𝓝[slab A] y, w 0 ∈ r → w + z ∈ slab I) :
    Outflow q A D := by
  have op (y : X 4) (ym : y ∈ slab A) (yt : y ∈ tube D) : tube D ∈ 𝓝[slab A] y := by
    have ev (r) (m : r = Ici (y 0) ∨ r = Iic (y 0)) :
        ∀ᶠ w in 𝓝[slab A] y, w 0 ∈ r → w ∈ tube D := by
      obtain ⟨z, eq, _, hz⟩ := tile y r m
      have hm : y + z ∈ slab I :=
        (eventually_nhdsWithin_iff.mp hz).self_of_nhds ym (by rcases m with rfl | rfl <;> simp)
      filter_upwards [hz, (continuousWithinAt_id.add_const z).eventually
        (eventually_nhdsWithin_iff.mp (h.nhds _ hm ((eq y).mpr yt)))] with w i j l
      exact (eq w).mp (j (i l))
    filter_upwards [ev _ (.inl rfl), ev _ (.inr rfl)] with w l r
    exact (le_total (y 0) (w 0)).elim l r
  refine ⟨op, ?_⟩
  intro x v hx cv hv x1
  have c : ContinuousOn x (Icc 0 1) := fun t m => (hv t m).1.continuousWithinAt
  -- It suffices to step backwards on the arc after some t, knowing x is in the
  -- tube after t. Translate a short piece into the reference slab.
  refine Outflow.back_of_step op hx c ?_ x1
  intro t m lt after cl
  obtain ⟨z, eq, he, hz⟩ := tile (x t) _ (.inl rfl)
  obtain ⟨l, u, tu, cover⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (eventually_nhdsWithin_iff.mp ((c t m).tendsto_nhdsWithin hx |>.eventually hz))
  obtain ⟨b, tb, bu⟩ := exists_between (lt_min lt tu.2)
  obtain ⟨b1, bu⟩ := lt_min_iff.mp bu
  have sub := Icc_subset_Icc m.1 b1.le
  rw [← eq]
  refine h.backOn tb.le (fun r => x r + z) v ?_ (cv.mono sub) ?_ ((eq _).mpr (after ⟨tb, b1.le⟩).2)
  · intro r mr
    apply cover ⟨tu.1.trans_le mr.1, mr.2.trans_lt bu⟩ (sub mr)
    have mt := time_mono (p := q) (fun r mr => ⟨(hv r mr).1, (hv r mr).2.future⟩)
    exact mt m (sub mr) mr.1
  · intro r mr
    rw [he _ ⟨hx (sub mr), cl ⟨mr.1, (sub mr).2⟩⟩]
    obtain ⟨dx, tl⟩ := hv r (sub mr)
    exact ⟨(dx.mono sub).add_const z, tl⟩

end Back

-- end internal

/-- Backward invariance of the tube along differentiable causal paths. -/
public theorem Outflow.back_cell (h : Outflow p I D)
    (hp : Energy.Regular p (slab I)) (hi : I.OrdConnected)
    (hab : a ≤ b) (hx : MapsTo x (Icc a b) (slab I))
    (hv : ∀ t ∈ Icc a b, ∃ v, HasDerivWithinAt x v (Icc a b) t ∧
      Future (p (x t)).metric dtCov v)
    (hb : x b ∈ tube D) : x a ∈ tube D := /-impl-/
  (Back.back h hp hi hab hx hv).1 hb

/-- Same for the closed spatial sections (closure of each section). -/
public theorem Outflow.back_closure (h : Outflow p I D)
    (hp : Energy.Regular p (slab I)) (hi : I.OrdConnected)
    (hab : a ≤ b) (hx : MapsTo x (Icc a b) (slab I))
    (hv : ∀ t ∈ Icc a b, ∃ v, HasDerivWithinAt x v (Icc a b) t ∧
      Future (p (x t)).metric dtCov v)
    (hb : (x b).tail ∈ closure (Torus.cell (D (x b 0)))) :
    (x a).tail ∈ closure (Torus.cell (D (x a 0))) := /-impl-/
  (Back.back h hp hi hab hx hv).2 hb

public theorem Outflow.congr_closure (h : Outflow p I D) {q : X 4 → WP}
    (heq : EqOn p q (slab I ∩ closure (slab I ∩ tube D))) : Outflow q I D := /-impl-/ by
  refine Back.glue h fun _ _ _ =>
    ⟨0, by simp, fun w m => by rw [add_zero]; exact heq m, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w m _
  simpa

public theorem Outflow.congr (h : Outflow p I D) {q : X 4 → WP}
    (hp : ContinuousOn p (slab I)) (hq : ContinuousOn q (slab I))
    (heq : EqOn p q (slab I ∩ tube D)) : Outflow q I D := /-impl-/ by
  apply h.congr_closure
  intro y m
  exact heq.of_subset_closure (hp.mono inter_subset_left) (hq.mono inter_subset_left)
    (fun _ h => ⟨h.1, subset_closure h⟩) inter_subset_right m

/-- Glue periods in time to get global outflow. -/
public theorem Outflow.periodic (h : Outflow p (Icc a b) D) (hab : a < b)
    (hp : Function.Periodic p (X.cons (b-a) 0))
    (hD : Function.Periodic D (b-a)) : Outflow p univ D := /-impl-/ by
  refine Back.glue h fun y r hr => ?_
  obtain ⟨n, ev⟩ : ∃ n : ℤ, ∀ᶠ w in 𝓝 y, w 0 ∈ r → w 0 + n • (b-a) ∈ Icc a b := by
    have c (n : ℤ) : ContinuousAt (fun w => w 0 + n • (b-a)) y :=
      (continuous_apply 0).continuousAt.add_const _
    rcases hr with rfl | rfl
    · obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico (sub_pos.mpr hab) (y 0) a
      rw [add_sub_cancel] at hn
      exact ⟨n, ((c n).eventually (ge_mem_nhds hn.2)).mono fun w m t =>
        ⟨hn.1.trans (add_le_add t le_rfl), m⟩⟩
    · obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc (sub_pos.mpr hab) (y 0) a
      rw [add_sub_cancel] at hn
      exact ⟨n, ((c n).eventually (le_mem_nhds hn.1)).mono fun w m t =>
        ⟨m, le_trans (add_le_add t le_rfl) hn.2⟩⟩
  refine ⟨n • X.cons (b-a) 0, fun w => ?_, fun w _ => hp.zsmul n w,
    mem_nhdsWithin_of_mem_nhds ev⟩
  have e := hD.zsmul n (w 0)
  rw [← Int.cast_smul_eq_zsmul ℝ] at e ⊢
  rw [smul_eq_mul] at e
  simp [tube, e]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
