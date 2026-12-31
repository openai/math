module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.Normal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
import Mathlib.Analysis.Calculus.Deriv.Slope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalEndpoints -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicExp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicEnd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent

-- internal

/-!
# Normal patches and causality; achronal geodesics

Among the results bridging causal theory (push-up etc.) and the geodesic ODE:

* Arbitrarily small normal patches at interior points (`Regular.exists_normal`).
  No convexity required: geodesic segments between points of the patch may
  leave it. But for points joined **inside** by a causal path, a segment
  with future cone initial velocity exists (`Normal.future`).
  This uses any regular local logarithm, Gauss' lemma, and approximation
  of the causal relation by the timelike one.
* `Le.exists_light`: causal but nonchronological separation comes from a
  null geodesic. Also `shoot_continue` (if a first segment is given).
  Indeed local segments as above can be glued: absent a corner
  (which would give chronology), they are parts of one geodesic. When
  working with interior endpoints in a gated spacetime, the whole causal
  curve is interior (`Gated.interior_between`), so this works all along.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S : ST} {p q r : S} {V : Set S} {L : S → S → X 4} {k : ℕ∞}
  {u v : X 4} {t : ℝ}

/-! ## Shooting -/
open Atlas -- internal

lemma Regular.shoot_causal (hs : S.Regular 2) (_hp : p ∈ S.pts)
    (hv : S.Future p v) : S.Causal (S.shoot p v) (S.times p v) := /-impl-/ by
  exact Causal.of_tangent (hs.of_le (by decide)) ordConnected_times
    (hs.geodesic_shoot p v).tangent (fun _ ht => hs.shoot_future ht hv)

lemma Regular.shoot_arc (hs : S.Regular 2) (_hp : p ∈ S.pts)
    (hv : S.Timelike p v) : S.Arc (S.shoot p v) (S.shootVel p v) (S.times p v) := /-impl-/ by
  have h := hs.geodesic_shoot p v
  refine ⟨h.tangent, ?_, fun _ ht => hs.shoot_timelike ht hv⟩
  intro c hc a ha
  have h1 : S.Regular 1 := hs.of_le (by decide)
  refine ContinuousWithinAt.mono ?_ inter_subset_left
  exact ((tendsto_tan_iff h1.good (h1.good.isChart hc) (by exact ha.2)).mp
    (h.cont_lift h1 a ha.1)).2

lemma Regular.le_shoot (hs : S.Regular 2) (hv : S.Future p v)
    (ht : t ∈ S.times p v) (h0 : 0 ≤ t) : S.Le p (S.shoot p v t) := /-impl-/ by
  have hp := mem_of_time ht
  simpa only [shoot_zero hp] using
    (hs.shoot_causal hp hv).le h0 (ordConnected_times.out (zero_mem_times.mpr hp) ht)

lemma Regular.le_exp (hs : S.Regular 2) (hv : S.Future p v)
    (ht : 1 ∈ S.times p v) : S.Le p (S.exp p v) := /-impl-/
  hs.le_shoot hv ht zero_le_one

lemma Regular.lt_shoot (hs : S.Regular 2) (hv : S.Timelike p v)
    (ht : t ∈ S.times p v) (h0 : 0 < t) : S.Lt p (S.shoot p v t) := /-impl-/ by
  have hp := mem_of_time ht
  simpa only [shoot_zero hp] using
    (hs.shoot_arc hp hv).lt h0 (ordConnected_times.out (zero_mem_times.mpr hp) ht)

lemma Regular.lt_exp (hs : S.Regular 2) (hv : S.Timelike p v)
    (ht : 1 ∈ S.times p v) : S.Lt p (S.exp p v) := /-impl-/
  hs.lt_shoot hv ht zero_lt_one

lemma Cauchy.shoot_hits {A : Set S} (ha : S.Cauchy A)
    (hs : S.Regular 2) (ho : S.Open) (hp : p ∈ S.pts)
    (hv : S.Future p v) (hne : v ≠ 0) :
    ∃ t ∈ S.times p v, S.shoot p v t ∈ A := /-impl-/
  ha.hit_endless (hs.shoot_causal hp hv) ordConnected_times ⟨0, zero_mem_times.mpr hp⟩
    (hs.no_ends_shoot_bot ho hp hne) (hs.no_ends_shoot_top ho hp hne)

/-! ## Normal patches -/

-- begin internal

private lemma funcAt_vec (h : S.Good (k+1)) (hk : 1 ≤ k)
    {F : S → S.tan.Pt} (hf : S.MapAt S.tan k F q)
    (hq : q ∈ S.pts) (hb : ∀ᶠ y in 𝓝[S.pts] q, (F y).base = p) :
    S.FuncAt k (fun y => (F y).vec) q := by
  obtain ⟨c, hc, hdom⟩ := h.cover _ (mem_tan.mp (hf.mem_pts hq))
  have ht := h.tan hk
  have hb' := hb.self_of_nhdsWithin hq
  have r := hf.coord_comp h ht (ht.isChart (tanChart_mem hc)) hq hdom
  have a := (c.jac p).inv.clm.contDiff (n := (k : WithTop ℕ∞))
  refine ((r.post (X.contDiff_snd (d := 4))).post a).congr h ?_
  filter_upwards [hb] with y hy
  have hd := (h.valid hc).det _ (hb' ▸ hdom : p ∈ c.dom)
  simp only [Function.comp_apply, tanChart_coord, hy, X.snd_append, Mat.clm_apply, Mat.inv_mv_mv hd]

private lemma paths_in (h : S.Regular 2) (hp : S.Interior p)
    {U : Set S} (hu : U ∈ 𝓝[S.pts] p) :
    ∀ᶠ z : S.tan.Pt in 𝓝 ⟨p, 0⟩, ∀ t ∈ Icc (0 : ℝ) 1,
      S.Shot z.base z.vec t ∧ S.shoot z.base z.vec t ∈ U := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  have a := Shot.const h hp t
  have b := a.eventually h
  have c := a.cont_base h
  unfold ContinuousAt at c
  simp only [h.shoot_const hp.1] at c
  have d := tendsto_nhdsWithin_iff.mpr ⟨c, b.mono fun _ hz => hz.finish.1⟩
  exact b.and (d.eventually (eventually_mem_set.mpr hu))

private lemma in_fiber (h : S.Good 2) (hp : p ∈ S.pts) :
    Tendsto (fun w => (⟨p, w⟩ : S.tan.Pt)) (𝓝 v) (𝓝[S.tan.pts] ⟨p, v⟩) := by
  obtain ⟨c, hc, hd⟩ := h.cover p hp
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_tan_iff h (h.isChart hc) hd).mpr ⟨?_, ?_⟩, ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hp⟩
  · exact (c.jac p).clm.continuous.tendsto v
  · exact Eventually.of_forall fun _ => mem_tan.mpr hp

private lemma in_zero (h : S.Good 2) (hp : p ∈ S.pts) :
    Tendsto (fun x => (⟨x, 0⟩ : S.tan.Pt)) (𝓝[S.pts] p) (𝓝[S.tan.pts] ⟨p, 0⟩) := by
  obtain ⟨c, hc, hd⟩ := h.cover p hp
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_tan_iff h (h.isChart hc) hd).mpr ⟨tendsto_id, ?_⟩,
      self_mem_nhdsWithin (a := p) (s := S.pts)⟩
  simp only [Mat.mv_zero]
  exact tendsto_const_nhds

-- end internal

/-- A local logarithm for pairs of points in a relative neighborhood `V`, with
the selected geodesics contained in `U`. By IFT on `(x,v) ↦ (x, exp x v)`. -/
lemma Regular.exists_normal (hs : S.Regular (k+1)) (hk : 1 ≤ k)
    (hp : S.Interior p) {U : Set S} (hu : U ∈ 𝓝[S.pts] p) :
    ∃ V, p ∈ V ∧ V ⊆ U ∧ ∃ L, S.Normal k V L ∧
      ∀ x ∈ V, ∀ y ∈ V, MapsTo (S.shoot x (L x y)) (Icc 0 1) U := /-impl-/ by
  have h' : S.Good (k+1) := hs.good.of_le le_self_add
  have h : S.Good k := h'.of_le le_self_add
  have h2 : S.Regular 2 := hs.of_le (add_le_add_left hk 1)
  have good : S.Good 2 := h2.good.of_le le_self_add
  let D := S.prod S.toAtlas
  have ht := h'.tan hk
  have hd : D.Good k := h.prod h
  have f := (Shot.const h2 hp 1).mapAt_pairExp hs hk
  have hi : S.tan.Interior ⟨p, 0⟩ := (interior_tan_iff good).mpr hp
  have det := h2.det_pairExp hp
  obtain ⟨F, reg, left, right⟩ := f.exists_inverse ht hd hi.1 hk det
    ((f.of_le hk).onto ht hd hi det)
  have inv : F (p, p) = ⟨p, 0⟩ := by
    rw [← h2.pairExp_zero hp.1]
    exact left.self_of_nhdsWithin hi.1
  rw [h2.pairExp_zero hp.1] at reg right
  have cv := reg.tendsto
  rw [inv] at cv
  have m : (p, p) ∈ D.pts := ⟨hp.1, hp.1⟩
  let L (x y : S) := (F (x, y)).vec
  -- Take T so that on T × T we have inverse properties:
  -- regularity, right inverse, left inverse locally, and segments stay in U.
  have both := (reg.eventually hd ht m).and (right.and
    ((cv.eventually (eventually_eventually_nhdsWithin.mpr left)).and
      ((cv.mono_right nhdsWithin_le_nhds).eventually (paths_in h2 hp hu))))
  have ef : (𝓝[D.pts] (p, p)) = (𝓝[S.pts] p ×ˢ 𝓝[S.pts] p) :=
    nhdsWithin_prod_eq p p S.pts S.pts
  rw [ef] at both
  obtain ⟨T, hT, subT⟩ := mem_prod_same_iff.mp both
  -- Also ensure left inverse directly on the zero section (for L x x = 0).
  have near := (in_zero good hp.1).eventually left
  obtain ⟨V, ho, hv, sub⟩ := exists_relOpen hp.1 (inter_mem (inter_mem hT hu)
    ((hp.eventually good).and near))
  have H := fun {x y : S} (hx : x ∈ V) (hy : y ∈ V) =>
    subT (show (x, y) ∈ T ×ˢ T from ⟨(sub hx).1.1, (sub hy).1.1⟩)
  have base {x y : S} (hx : x ∈ V) (hy : y ∈ V) :
      (F (x, y)).base = x := congrArg Prod.fst (H hx hy).2.1
  have val {x y : S} (hx : x ∈ V) (hy : y ∈ V) :
      F (x, y) = ⟨x, L x y⟩ := TanPt.ext (base hx hy) rfl
  have path {x y : S} (hx : x ∈ V) (hy : y ∈ V) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      S.Shot x (L x y) t ∧ S.shoot x (L x y) t ∈ U := by
    simpa only [val hx hy] using (H hx hy).2.2.2 t ht
  have one {x y : S} (hx : x ∈ V) (hy : y ∈ V) :=
    (path hx hy 1 ⟨zero_le_one, le_rfl⟩).1
  -- Package these properties for L.
  refine ⟨V, hv, fun _ hx => (sub hx).1.2, L, ?_,
    fun x hx y hy t ht => (path hx hy t ht).2⟩
  refine
    { relOpen := ho
      interior := fun _ hx => (sub hx).2.1
      times := fun _ _ hx hy => (one hx hy).time
      path := fun _ _ hx hy t ht => (path hx hy t ht).1.finish
      reg_exp := fun _ _ hx hy => (one hx hy).plotAt_exp hs hk
      self := ?_, exp := ?_, inv := ?_, reg := ?_ }
  · intro x hx
    have a := (sub hx).2.2
    rw [Function.comp_apply, h2.pairExp_zero (ho.subset hx)] at a
    exact congrArg TanPt.vec a
  · intro x y hx hy
    have a := (H hx hy).2.1
    rw [Function.comp_apply, val hx hy] at a
    exact congrArg Prod.snd a
  · intro x y hx hy
    have a := (H hx hy).2.2.1
    rw [val hx hy] at a
    filter_upwards [(in_fiber good (ho.subset hx)).eventually a] with w hw
    exact congrArg TanPt.vec hw
  · intro x y hx hy
    have par : S.MapAt D k (fun z => (x, z)) y :=
      ((Atlas.map_const (ho.subset hx)).mapAt (ho.subset hy)).prodMk (h.map_id.mapAt (ho.subset hy))
    refine funcAt_vec (p := x) h' hk ((H hx hy).1.comp par h hd ht (ho.subset hy)) (ho.subset hy) ?_
    filter_upwards [ho.nhds hy] with z hz
    exact base hx hz

lemma Normal.of_le (h : S.Normal k V L) {j : ℕ∞} (le : j ≤ k) :
    S.Normal j V L := /-impl-/
  { h with reg := fun _ _ hp hq => (h.reg hp hq).of_le le
           reg_exp := fun _ _ hp hq => (h.reg_exp hp hq).of_le le }

/-- Any geodesic segment contained in the patch is the selected one. -/
lemma Normal.unique (h : S.Normal k V L) (hs : S.Regular 2)
    (ht : 1 ∈ S.times p v)
    (hm : MapsTo (S.shoot p v) (Icc 0 1) V) :
    L p (S.exp p v) = v := /-impl-/ by
  have e := shoot_zero (mem_of_time ht) v
  have hp : p ∈ V := e ▸ hm (left_mem_Icc.mpr zero_le_one)
  have sub := ordConnected_times.out (zero_mem_times.mpr (mem_of_time ht)) ht
  suffices L p (S.shoot p v 1) = (1 : ℝ) • v from this.trans (one_smul _ _)
  -- Agreement is open by local inversion, closed by continuity.
  refine propagate (P := fun t => L p (S.shoot p v t) = t • v)
    zero_le_one (by rw [e, h.self hp, zero_smul]) fun t htt => ?_
  have mv : ContinuousWithinAt (fun s : ℝ => s • v) (Icc 0 1) t :=
    continuousWithinAt_id.smul continuousWithinAt_const
  by_cases he : L p (S.shoot p v t) = t • v
  · have inv := h.inv hp (hm htt)
    rw [he] at inv
    filter_upwards [mv.eventually inv, self_mem_nhdsWithin] with s hs' hss
    rw [hs.exp_smul (sub hss)] at hs'
    exact ⟨fun _ _ => he, fun _ _ => hs'⟩
  have cont : ContinuousWithinAt (fun s => L p (S.shoot p v s)) (Icc 0 1) t :=
    ((h.reg hp (hm htt)).continuousWithinAt hs.good (h.relOpen.subset (hm htt))).comp
      (((hs.geodesic_shoot p v).cont.mono sub) t htt)
      (fun _ h' => h.relOpen.subset (hm h'))
  filter_upwards [(cont.sub mv).tendsto.eventually_ne (sub_ne_zero.mpr he)] with s hs'
  exact ⟨fun _ h' => (sub_ne_zero.mp hs' h').elim, fun _ h' => (he h').elim⟩

-- begin internal

private lemma slope_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {t : ℝ} {I : Set ℝ}
    (hf : HasDerivWithinAt f v I t) (h : I ∈ 𝓝[>] t) :
    Tendsto (slope f t) (𝓝[>] t) (𝓝 v) := by
  refine (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
  filter_upwards [h, self_mem_nhdsWithin] with s hs ht using ⟨hs, (show t < s from ht).ne'⟩

private lemma step_slope (f : ℝ → X 4) (t : ℝ) : t • slope f 0 t = f t - f 0 := by
  simpa using sub_smul_slope f 0 t

/-- Along the log-lift of a timelike arc, the future timelike cone is forward
invariant. Here we only use negativity of the pairing with the derivative. -/
private lemma preserve_time {g : Mat 4} {τ : X 4} (hg : Oriented g τ)
    {f v : ℝ → X 4} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (v t) (Icc 0 1) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, StableAttractors.Timelike g τ (f t) → g.bil (f t) (v t) < 0)
    (h0 : ∃ a ∈ Icc (0 : ℝ) 1, StableAttractors.Timelike g τ (f a)) :
    StableAttractors.Timelike g τ (f 1) := by
  obtain ⟨a, ha, hb⟩ := h0
  -- Minimize squared length in the future half space. The minimizer
  -- is automatically timelike, so the strict decrease forces t = 1.
  let Q t := g.bil (f t) (f t)
  have dq (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Q (g.bil (f t) (v t) + g.bil (f t) (v t)) (Icc 0 1) t := by
    simpa only [Mat.zero_bil, add_zero, hg.lorentz.symm.bil (v t)] using
      PathEst.within_bil (hasDerivWithinAt_const t _ g) (hf t ht) (hf t ht)
  have cont : ContinuousOn (fun t => τ ⬝ᵥ f t) (Icc 0 1) := by
    have cv : ContinuousOn f (Icc 0 1) := fun t ht => (hf t ht).continuousWithinAt
    unfold dotProduct
    fun_prop
  let K := Icc (0 : ℝ) 1 ∩ {t | 0 ≤ τ ⬝ᵥ f t}
  have ck : IsCompact K := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have ak : a ∈ K := ⟨ha, hb.2.le⟩
  obtain ⟨t, ht, least⟩ := ck.exists_isMinOn ⟨a, ak⟩ (f := Q)
    (fun t ht => (dq t ht.1).continuousWithinAt.mono inter_subset_left)
  have neg : g.bil (f t) (f t) < 0 := lt_of_le_of_lt (least ak) hb.1
  have pos := hg.dot_pos ⟨neg.le, ht.2⟩ (by intro he; simp [he] at neg)
  rcases ht.1.2.eq_or_lt with rfl | lt
  · exact ⟨neg, pos⟩
  have mem := mem_of_superset (Icc_mem_nhdsGT lt) (Icc_subset_Icc ht.1.1 le_rfl)
  have dec := hd t ht.1 ⟨neg, pos⟩
  exfalso
  apply (add_neg dec dec).not_ge
  refine ge_of_tendsto (slope_right (dq t ht.1) mem) ?_
  have cv := (cont t ht.1).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr mem))
  filter_upwards [cv.eventually (le_mem_nhds pos), mem, self_mem_nhdsWithin] with s hs hs' hts
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (least ⟨hs', hs⟩)) (sub_pos.mpr hts).le

private lemma Normal.step_time (h : S.Normal 1 V L) (hs : S.Regular 2)
    (hp : p ∈ V) (a : S.ArcIn V q r)
    (w : q = p ∨ S.Timelike p (L p q)) :
    S.Timelike p (L p r) := by
  obtain ⟨x, v, arc, m, rfl, rfl⟩ := a
  let f := L p ∘ x
  let d (t : ℝ) := S.deriv (L p) (x t) (v t)
  have hf (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (d t) (Icc 0 1) t :=
    (h.reg hp (m ht)).comp_tangent (arc.tangent t ht) hs.good ht
  -- For the log-lift f with derivative d, recover the velocity via Dexp.
  have vel (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      S.vel univ (S.exp p) (f t) (d t) = v t := by
    have tg := (h.reg_exp hp (m ht)).tangentAt_comp (hf t ht) hs.good ht
      (Eventually.of_forall fun _ => mem_univ _)
    have eq : x =ᶠ[𝓝[Icc 0 1] t] S.exp p ∘ f := by
      filter_upwards [self_mem_nhdsWithin] with s hs using (h.exp hp (m hs)).symm
    exact (tg.congr ht eq).unique (arc.tangent t ht) hs.good ht (uniqueDiffOn_Icc zero_lt_one t ht)
  refine preserve_time (f := f) (hs.oriented p (h.relOpen.subset hp)) hf ?_ ?_
  · intro t ht htm
    have shot : S.Shot p (f t) 1 :=
      ⟨h.times hp (m ht), by rw [uIcc_of_le zero_le_one]; exact h.path hp (m ht)⟩
    have e : S.exp p (f t) = x t := h.exp hp (m ht)
    -- Radial pairing with d: at the endpoint, pairing of two timelike vectors.
    rw [← shot.gauss hs, vel t ht]
    have vtime : S.Timelike (S.exp p (f t)) (v t) := by rw [e]; exact arc.time t ht
    exact (hs.oriented _ shot.finish.1).bil_neg
      (hs.shoot_timelike shot.time htm) vtime.future vtime.ne
  · have h0 := left_mem_Icc.mpr (zero_le_one' ℝ)
    rcases w with w | w
    · have z : f 0 = 0 := by change L p (x 0) = 0; rw [w, h.self hp]
      -- Starting at zero; enter the timelike cone because d is timelike.
      have tm : S.Timelike p (d 0) := by
        have dv := vel 0 h0
        rw [z, hs.vel_exp_zero (h.interior hp)] at dv
        rw [dv]
        exact w ▸ arc.time 0 h0
      have mem := Icc_mem_nhdsGT (zero_lt_one' ℝ)
      have cv := slope_right (hf 0 h0) mem
      have ev := (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds cv)).eventually
        tm.eventually
      obtain ⟨s, hs, hs'⟩ :=
        (ev.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))).exists
      refine ⟨s, Ioc_subset_Icc_self hs', ?_⟩
      simpa only [step_slope, z, sub_zero] using hs.smul hs'.1
    · exact ⟨0, h0, w⟩

-- end internal

/-- Timelike relation *through the patch* implies timelikeness of the logarithm. -/
lemma Normal.timelike (h : S.Normal k V L) (hk : 1 ≤ k)
    (hs : S.Regular 2) (hpq : S.LtIn V p q) :
    S.Timelike p (L p q) := /-impl-/ by
  have hp := hpq.left_mem
  induction hpq with
  | single a => exact (h.of_le hk).step_time hs hp a (.inl rfl)
  | tail _ a ih => exact (h.of_le hk).step_time hs hp a (.inr ih)

/-- Causal relation *through the patch* implies future causal logarithm. -/
lemma Normal.future (h : S.Normal k V L) (hk : 1 ≤ k)
    (hs : S.Regular 2) (hpq : S.LeIn V p q) :
    S.Future p (L p q) := /-impl-/ by
  have h1 := hs.of_le (by decide : (1 : ℕ∞) ≤ 2)
  have reg := h1.sub h.relOpen.thickSub
  have ho : (S.sub V).Open := (open_sub_iff hs.good).mpr fun _ hx =>
    ⟨h.interior hx.2, h.relOpen.nhds hx.2⟩
  have le := (sub_le h1 reg).mpr hpq
  have fr : ∃ᶠ y in 𝓝[S.pts] q, S.Future p (L p y) := by
    have a := Le.approx_right le reg (reg.gated ho) (reg.inGate (ho.interior reg.good le.right))
    exact (a.filter_mono (nhdsWithin_mono q inter_subset_left)).mono fun y hy =>
      (h.timelike hk hs (sub_lt.mp hy.2)).future
  have cv := ((h.reg hpq.left_mem hpq.right_mem).continuousWithinAt hs.good hpq.right).tendsto
  let l := 𝓝[S.pts] q ⊓ 𝓟 {y | S.Future p (L p y)}
  have : l.NeBot := frequently_iff_neBot.mp fr
  refine future_of_tendsto (l := l) tendsto_const_nhds tendsto_const_nhds
    (cv.mono_left inf_le_left) ?_
  exact mem_inf_of_right (mem_principal_self _)

/-! ## Broken rays -/

-- begin internal
-- In a chart near the break point: straight short segments cutting
-- the corner. In first order their displacements are timelike, so
-- they exist in-domain (gate condition) and are chronological.

private lemma InGate.corner (hs : S.Regular 1)
    {x y : ℝ → S} (hx : S.TangentAt x u (Ici 0) 0) (hy : S.TangentAt y v (Ici 0) 0)
    (he : y 0 = x 0) (gate : S.InGate (x 0))
    (h : S.Timelike (x 0) (v-u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), S.Lt (x t) (y t) := by
  have z : (0 : ℝ) ∈ Ici 0 := self_mem_Ici
  obtain ⟨c, hc, hp⟩ := hs.good.cover _ (hx.mem_pts z)
  have ch := hs.good.one.isChart hc
  obtain ⟨U, hU, V, hV, ε, hε, step⟩ :=
    gate.step hs ch hp h self_mem_nhdsWithin
  have der := (hy.in_chart hs.good ch z (he.symm ▸ hp)).sub
    (hx.in_chart hs.good ch z hp)
  rw [he, ← Mat.mv_sub] at der
  have mem := nhdsWithin_mono (0 : ℝ) (Ioi_subset_Ici_self (a := 0))
  have lim := slope_right der (mem self_mem_nhdsWithin)
  have dom := (hs.good.valid hc).dom_mem (he.symm ▸ hp : y 0 ∈ c.dom)
  filter_upwards [mem (hx.tendsto hU), lim hV, mem (hy.tendsto dom), Ioc_mem_nhdsGT hε]
    with t hxt hd hyt ht
  have arc := (step (x t) hxt (slope ((c.coord ∘ y) - (c.coord ∘ x)) 0 t) hd t ht).2
  simpa only [step_slope, Pi.sub_apply, Function.comp_apply, he, sub_self, sub_zero,
    add_sub_cancel, (hs.good.valid hc).left hyt] using arc.ltIn

private lemma corner (hs : S.Regular 1) (hg : S.Gated)
    {x y : ℝ → S} (hx : S.TangentAt x u (Ici 0) 0) (hy : S.TangentAt y v (Ici 0) 0)
    (he : y 0 = x 0) (h : S.Timelike (x 0) (v-u)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), S.Lt (x t) (y t) := by
  rcases hg _ (hx.mem_pts self_mem_Ici) with g | g
  · exact InGate.corner hs hx hy he g h
  · have ht : S.rev.Timelike (y 0) (u-v) := by rwa [timelike_rev, neg_sub, he]
    exact (InGate.corner hs.rev hy hx he.symm (he.symm ▸ g) ht).mono fun _ => rev_lt.mp

-- end internal

/-- Chronology by cutting a corner in a causal broken path. -/
lemma lt_of_corner (hs : S.Regular 1) (hg : S.Gated)
    {x y : ℝ → S} {a b c d : ℝ}
    (hx : S.Causal x (Icc a b)) (hy : S.Causal y (Icc c d))
    (hab : a < b) (hcd : c < d) (he : x b = y c)
    (hu : S.TangentAt x u (Icc a b) b)
    (hv : S.TangentAt y v (Icc c d) c)
    (h : S.Timelike (x b) (u+v)) :
    S.Lt (x a) (y d) := /-impl-/ by
  have window : ∀ᶠ t in 𝓝[≥] (0 : ℝ), b-t ∈ Icc a b ∧ c+t ∈ Icc c d := by
    filter_upwards [Icc_mem_nhdsGE (sub_pos.mpr hab), Icc_mem_nhdsGE (sub_pos.mpr hcd)]
      with t hb hd
    exact ⟨⟨le_sub_comm.mp hb.2, sub_le_self _ hb.1⟩,
      le_add_of_nonneg_right hd.1, le_sub_iff_add_le'.mp hd.2⟩
  have der := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
  have tx := TangentAt.comp (z := x) (v := u) (by simpa using hu)
    (der.const_sub b) (window.mono fun _ => And.left)
  have ty := TangentAt.comp (z := y) (v := v) (by simpa using hv)
    (der.const_add c) (window.mono fun _ => And.right)
  have lt := corner hs hg tx ty (by simp [he])
    (by simpa [add_comm v] using h)
  obtain ⟨t, lt, bx, cy⟩ :=
    (lt.and (window.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))).exists
  exact Le.trans_lt (hx.le bx.1 (Icc_subset_Icc le_rfl bx.2)) hs hg
    (Lt.trans_le lt hs hg (hy.le cy.2 (Icc_subset_Icc cy.1 le_rfl)))

lemma Gated.interior_between (hg : S.Gated) (hs : S.Regular 1)
    (hp : S.Interior p) (hr : S.Interior r)
    (hpq : S.Le p q) (hqr : S.Le q r) : S.Interior q := /-impl-/
  interior_of_gates hs hpq.right
    (Le.inGate hqr hs hg (hs.inGate hr))
    (Le.inGate ((rev_le hs).mpr hpq) hs.rev hg.rev (hs.rev.inGate hp))

-- begin internal

private lemma parallel_corner {g : Mat 4} {τ : X 4} (h : Oriented g τ)
    (hu : StableAttractors.Future g τ u) (hv : StableAttractors.Future g τ v)
    (hne : u ≠ 0) (hnt : ¬ StableAttractors.Timelike g τ (u+v)) :
    ∃ a : ℝ, 0 ≤ a ∧ v = a • u := by
  rcases (h.bil_nonpos hu hv).eq_or_lt with e | neg
  · exact h.bil_eq_zero hu hv hne e
  refine (hnt ⟨?_, ?_⟩).elim
  · rw [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_add_right, h.lorentz.symm.bil v u]
    exact add_neg (add_neg_of_nonpos_of_neg hu.1 neg) (add_neg_of_neg_of_nonpos neg hv.1)
  · rw [dotProduct_add]
    exact add_pos_of_pos_of_nonneg (h.dot_pos hu hne) hv.2

private def ByExp (S : ST) (p q : S) : Prop :=
  ∃ v, S.Future p v ∧ 1 ∈ S.times p v ∧ S.exp p v = q

-- Unless there's chronology, an adjacent causal geodesic can't make
-- a corner, so its endpoint lies on the extended ray.

private lemma ByExp.extend (h : ByExp S (S.shoot p v t) q) (hs : S.Regular 2) (hg : S.Gated)
    (hnt : ¬ S.Lt p q) (hv : S.Future p v) (ht : t ∈ S.times p v)
    (hpos : 0 < t) (hne : v ≠ 0) :
    ∃ s ∈ S.times p v, t ≤ s ∧ S.shoot p v s = q := by
  obtain ⟨u, hu, h1, rfl⟩ := h
  have hp := mem_of_time ht
  have hq := mem_of_time h1
  have b := ordConnected_times.out (zero_mem_times.mpr hp) ht
  have c := ordConnected_times.out (zero_mem_times.mpr hq) h1
  have no : ¬ S.Timelike (S.shoot p v t) (S.shootVel p v t + u) := by
    intro tm
    have tg := ((hs.geodesic_shoot _ _).mono c).tangent 0 ⟨le_rfl, zero_le_one⟩
    rw [shootVel_zero hq] at tg
    have lt := lt_of_corner (hs.of_le (by decide)) hg
      ((hs.shoot_causal hp hv).mono b)
      ((hs.shoot_causal hq hu).mono c) hpos zero_lt_one
      (shoot_zero hq u).symm
      (((hs.geodesic_shoot _ _).mono b).tangent t ⟨hpos.le, le_rfl⟩) tg tm
    rw [shoot_zero hp] at lt
    exact hnt lt
  obtain ⟨a, ha, rfl⟩ := parallel_corner (hs.oriented _ hq) (hs.shoot_future ht hv) hu
    (hs.shoot_ne ht hne) no
  rw [times_smul, mul_one] at h1
  exact ⟨t+a, (hs.times_add ht).mpr h1, le_add_of_nonneg_right ha, by
    rw [hs.shoot_add ht ((hs.times_add ht).mpr h1), hs.exp_smul h1]⟩

private lemma ByExp.trans (a : ByExp S p q) (b : ByExp S q r)
    (hs : S.Regular 2) (hg : S.Gated) (hnt : ¬ S.Lt p r) :
    ByExp S p r := by
  obtain ⟨v, hv, h1, rfl⟩ := a
  by_cases z : v = 0
  · rwa [z, hs.exp_zero (mem_of_time h1)] at b
  obtain ⟨s, ht, hpos, e⟩ := b.extend hs hg hnt hv h1 zero_lt_one z
  exact ⟨s • v, hv.smul (zero_le_one.trans hpos), times_smul.mpr (by rwa [mul_one]),
    (hs.exp_smul ht).trans e⟩

private lemma exists_exp (hpq : S.Le p q) (hs : S.Regular 2) (hg : S.Gated)
    (hp : S.Interior p) (hq : S.Interior q) (hnt : ¬ S.Lt p q) :
    ByExp S p q := by
  have h1 : S.Regular 1 := hs.of_le (by decide)
  obtain ⟨x, hx, _, rfl, rfl⟩ := hpq
  have le1 (t) (ht : t ∈ Icc (0 : ℝ) 1) := hx.le ht.2 (Icc_subset_Icc ht.1 le_rfl)
  refine propagate_rel (fun a b => ByExp S (x a) (x b)) zero_le_one ?_ ?_
  · exact fun s t h0 hst ht a b => a.trans b hs hg fun lt =>
      hnt (Lt.trans_le lt h1 hg (le1 t ⟨h0.trans hst, ht⟩))
  intro t ht
  have it := hg.interior_between h1 hp hq (hx.le ht.1 (Icc_subset_Icc le_rfl ht.2)) (le1 t ht)
  obtain ⟨V, hv, _, L, h, _⟩ :=
    Regular.exists_normal (k := 1) hs le_rfl it self_mem_nhdsWithin
  have cv := (hx.cont t ht).tendsto_nhdsWithin hx.maps
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhdsWithin_iff.mp (cv (h.relOpen.nhds hv))
  let D := Metric.ball t r ∩ Icc (0 : ℝ) 1
  have conn : D.OrdConnected := (convex_ball t r).ordConnected.inter ordConnected_Icc
  have td : t ∈ D := ⟨Metric.mem_ball_self hr, ht⟩
  have step {a b} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) : ByExp S (x a) (x b) := by
    have xy : S.LeIn V (x a) (x b) := hx.leIn hab (Icc_subset_Icc ha.2.1 hb.2.2)
      (fun _ hs => sub (conn.out ha hb hs))
    exact ⟨_, h.future le_rfl hs xy, h.times (sub ha) (sub hb), h.exp (sub ha) (sub hb)⟩
  have mem : D ∈ 𝓝[Icc (0 : ℝ) 1] t :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hr)) self_mem_nhdsWithin
  filter_upwards [mem] with s sd using ⟨step sd td, step td sd⟩

-- end internal

/-- Like `Le.exists_light`, for interior points in a gated spacetime. -/
lemma Le.exists_light_interior (hpq : S.Le p q) (hs : S.Regular 2) (hg : S.Gated)
    (hp : S.Interior p) (hq : S.Interior q) (hnt : ¬ S.Lt p q) (hne : p ≠ q) :
    ∃ v, S.Lightlike p v ∧ 1 ∈ S.times p v ∧ S.exp p v = q := /-impl-/ by
  obtain ⟨v, hv, ht, rfl⟩ := exists_exp hpq hs hg hp hq hnt
  refine ⟨v, ?_, ht, rfl⟩
  have ne : v ≠ 0 := by
    rintro rfl
    exact hne (hs.exp_zero hp.1).symm
  exact ((hs.oriented _ hp.1).timelike_or_lightlike hv ne).resolve_left
    (fun h => hnt (hs.lt_exp h ht))

/-- Causal but nonchronological implies null-geodesic related (away from
the diagonal). -/
lemma Le.exists_light (hpq : S.Le p q) (hs : S.Regular 2) (ho : S.Open)
    (hnt : ¬ S.Lt p q) (hne : p ≠ q) :
    ∃ v, S.Lightlike p v ∧ 1 ∈ S.times p v ∧ S.exp p v = q := /-impl-/
  Le.exists_light_interior hpq hs ((hs.of_le (by decide)).gated ho)
    (ho.interior hs.good hpq.left) (ho.interior hs.good hpq.right) hnt hne

/-- Any achronal continuation of a piece of light ray can only reach
the ray itself. -/
lemma shoot_continue (hs : S.Regular 2) (ho : S.Open) (hv : S.Lightlike p v)
    (ht : t ∈ S.times p v) (hpos : 0 < t)
    (hq : S.Le (S.shoot p v t) q) (hn : ¬ S.Lt p q) :
    ∃ s ∈ S.times p v, t ≤ s ∧ S.shoot p v s = q := /-impl-/ by
  have h1 : S.Regular 1 := hs.of_le (by decide)
  have g := h1.gated ho
  have le := hs.le_shoot hv.future ht hpos.le
  have a := exists_exp hq hs g (ho.interior hs.good hq.left) (ho.interior hs.good hq.right)
    (fun lt => hn (Le.trans_lt le h1 g lt))
  exact a.extend hs g hn hv.future ht hpos hv.ne

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
