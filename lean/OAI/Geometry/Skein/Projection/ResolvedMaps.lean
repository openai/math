import OAI.Geometry.Skein.Projection.MovieSplicing

/-!
Resolve conical inputs by moving and shrinking the links. The resulting movie map is independent of
the auxiliary path and small scales.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {n : ℕ} (C : LinkFamily n)

def baseCenters : TransverseCenters n := fun i => (C.centers i).2

def expandingSum : FramedSurface := C.movingSum id (fun _ => C.baseCenters)

lemma agreeAtTime_movingSum
   {s r : ℝ→ℝ}{u v : ℝ→TransverseCenters n}{t}
   (a : s=ᶠ[𝓝 t]r)(b : u=ᶠ[𝓝 t]v) :
    AgreeAtTime (C.movingSum s u) (C.movingSum r v) t :=
 AgreeAtTime.sum _ fun _ => AgreeAtTime.flash _ a (b.mono fun _ h => congrArg _ h)

structure GluingData (w : TransverseCenters n) (E Z : ℝ→FramedSurface) (p a b d : ℝ) : Prop where
 start_neg : a < 0
 seam_pos : 0 < d
 seam_lt_end : d < b
 regular_before : RegularSlab E p a d
 disjoint : ∀t ∈ Icc 0 d, ∀r ∈ Icc (0 : ℝ) d, C.Avoids r C.baseCenters ((E p).slice t).support
 separated : ∀r ∈ Icc (0 : ℝ) d, C.DisjointProjections r
 regular_after : RegularSlab Z p d b
 avoids_centers : ∀t ∈ Icc a d, ∀i, ∀v ∈ ((E p).slice t).support, v.2.1 ≠ (w i).1
 zeroOffSupport : ∀q, (E q).ZeroOffSupport
 empty_start : ((E p).slice a).support=∅
 agree_near_seam : ∀ᶠ z in 𝓝 (p, d), AgreeAtTime (E z.1+C.expandingSum) (Z z.1) z.2
 generic_end : (Z p).genericSlice b

structure MovesCenters (w h : TransverseCenters n) (m : ℝ→ℝ→TransverseCenters n) : Prop where
 sm : ContDiff ℝ ∞ (Function.uncurry m)
 start : ∀p, ∀t, t ≤ 0→m p t = w
 target_eq : ∀p, ∀t, 2 ≤ t→m p t = h

def AvoidsBackground (E : FramedSurface) (m : ℝ→TransverseCenters n) : Prop :=
  ∀s ∈ Icc 0 2, ∀i, C.centerWith i (m s) ∉ (E.slice 0).support

open Real

def scaleProfile (d r t : ℝ) : ℝ := (1-smoothTransition (4*t/d-1))*r + smoothTransition (4*t/d-1)*t

lemma scaleProfile_bounds {d r t} (v : 0 < d) (w : 0 < r) (s : r ≤ d) (i : t ≤ d) :
    0 < scaleProfile d r t ∧ scaleProfile d r t ≤ d := by
  by_cases g : 4*t/d-1 ≤ 0
  · simp [w, s, scaleProfile, smoothTransition.zero_of_nonpos g]
  let z := 4*t/d-1
  have t0 : 0 < t := by
    have h := sub_pos.mp (lt_of_not_ge g)
    have := lt_div_iff₀ v|>.mp h
    linarith

  let b := min t r
  change 0 < (1-smoothTransition z)*r+smoothTransition z*t ∧ _ ≤ d
  have p := smoothTransition.nonneg z
  have q := sub_nonneg.mpr (smoothTransition.le_one z)
  refine ⟨(show 0 < b from lt_min t0 w).trans_le ?_, ?_⟩
  · exact le_trans (by ring_nf;exact le_refl _)
          (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) q)
                   (mul_le_mul_of_nonneg_left (min_le_left _ _) p))
  refine (add_le_add (mul_le_mul_of_nonneg_left s q)
                   (mul_le_mul_of_nonneg_left i p)).trans ?_
  ring_nf; exact le_refl _

lemma scaleProfile_early {d r t} (v : 0 < d) (e : t ≤ d/4) : scaleProfile d r t = r := by
  have h := div_le_iff₀ v |>.mpr (show 4*t ≤ 1*d by linarith)
  simp [scaleProfile, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]

lemma scaleProfile_late {d r t} (v : 0 < d) (e : d/2 ≤ t) : scaleProfile d r t = t := by
  have h := le_div_iff₀ v |>.mpr (show 2*d ≤ 4*t by linarith)
  simp [scaleProfile, smoothTransition.one_of_one_le (x := 4*t/d-1) (by linarith)]

def resolvedMovie (d : ℝ) (E Z : FramedSurface) (u : ℝ→TransverseCenters n) (r e : ℝ) :
    FramedSurface :=
    splice (E + C.movingSum (scaleProfile d r) (fun t => u (t/e))) Z d

variable {m : ℝ→ℝ→TransverseCenters n} {w : TransverseCenters n} {E Z : ℝ→FramedSurface}
  {p a b d : ℝ}
 {C}

def parameterDomain : Set Space := unitSegment ×ˢ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)

lemma GluingData.avoids_moving (k : GluingData C w E Z p a b d) (v : MovesCenters w C.baseCenters m)
    (h : AvoidsBackground C (E p) (m p)) :
    ∀ᶠ z : Space in 𝓝 (p, 0), 0 < z.2.2→
      ∀t ∈ Icc 0 (2*z.2.2), C.Avoids z.2.1 (m z.1 (t/z.2.2)) ((E z.1).slice t).support := by
  have y : ∀ᶠ z : Space in 𝓝 (p, 0),
      ∀s ∈ Icc 0 2, C.Avoids z.2.1 (m z.1 s) ((E z.1).slice (s*z.2.2)).support := by
    refine UpperCompactAt.near_uniform isCompact_Icc fun s e => ?_

    let f := fun y : Space×ℝ => (((y.1.1, y.2*y.1.2.2), m y.1.1 y.2), y.1.2.1)
    have sm : Continuous f := by
      have b := v.sm.continuous
      unfold f;fun_prop
    refine (sm.continuousAt (x := ((p, 0), s))).eventually
       (p := fun z => C.Avoids z.2 z.1.2 ((E z.1.1.1).slice z.1.1.2).support) ?_
    rw[show f ((p, 0), s) = (((p, 0), m p s), 0) by simp [f]]
    exact C.locally_avoids (k.regular_before 0 ⟨k.start_neg.le, k.seam_pos.le⟩).upperCompact (h s e)
  exact y.mono fun z i e t a => (by
    have := i (t/z.2.2) ⟨div_nonneg a.1 e.le, (div_le_iff₀ e).mpr a.2⟩
    rwa [div_mul_cancel₀ _ e.ne'] at this)

lemma GluingData.avoids_stationary (k : GluingData C w E Z p a b d) :
    ∀ᶠ z : Space in 𝓝 (p, 0),
      ∀t ∈ Icc a d, C.Avoids z.2.1 w ((E z.1).slice t).support := by
  refine UpperCompactAt.near_uniform isCompact_Icc fun t i => ?_
  let f := fun y : Space×ℝ => (((y.1.1, y.2), w), y.1.2.1)
  have sm:Continuous f:=by unfold f;fun_prop

  refine (sm.continuousAt (x := ((p, 0), t))).eventually
       (p := fun z => C.Avoids z.2 z.1.2 ((E z.1.1.1).slice z.1.1.2).support) ?_
  exact C.locally_avoids (k.regular_before _ i).upperCompact (q := w)
    (fun _ e => k.avoids_centers _ i _ _ e rfl)

lemma DistinctDepth (k : GluingData C w E Z p a b d) (v : MovesCenters w C.baseCenters m)
 {q : TransversePlane} (l : 0 < q.1)(i : q.1 ≤ d)(e : 0 < q.2) (g : q.2 < d/9)
 (h : ∀t ∈ Icc a d, C.Avoids q.1 w ((E p).slice t).support)
 (n : ∀t ∈ Icc 0 (2*q.2), C.Avoids q.1 (m p (t/q.2)) ((E p).slice t).support) :
 RegularMovie (fun z : Space => C.resolvedMovie d (E z.1) (Z z.1) (m z.1) z.2.1 z.2.2)
   (p, q) a b := by
  let E' : Space→FramedSurface := fun z => E z.1
  let r := fun z : Space => scaleProfile d z.2.1
  let u := fun z : Space => fun t => m z.1 (t/z.2.2)
  let T := fun z => C.AddMovingLinks (E' z) (r z) (u z)

  have sr(t) : SmoothNear (Function.uncurry r) ((p, q), t) :=
    Eventually.of_forall fun _ => (show ContDiff ℝ ∞ (Function.uncurry r) by
      unfold Function.uncurry r scaleProfile;have : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
      fun_prop).contDiffAt
  have su(t) : SmoothNear (Function.uncurry u) ((p, q), t) :=
    (continuousAt_fst.snd.snd (x := ((p, q), t))).eventually (isOpen_ne.eventually_mem e.ne')|>.mono fun _ j =>
      v.sm.contDiffAt.comp _ (contDiffAt_fst.fst.prodMk (contDiffAt_snd.div contDiffAt_fst.snd.snd j))

  have dpos := k.seam_pos

  refine RegularMovie.splice (σ := T) (τ := fun z : Space => Z z.1) (t := d)
      (k.start_neg.trans k.seam_pos) k.seam_lt_end ?_ ?_ ?_ ?_ k.generic_end
  · let U:Set (Space×ℝ):= {z | d/2<z.2∧0<z.1.2.2 ∧ 2*z.1.2.2<z.2}
    have b : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
       ((isOpen_lt continuous_const continuous_fst.snd.snd).inter
         (isOpen_lt (by fun_prop) continuous_snd))
    filter_upwards [b.eventually_mem (show ((p, q), d) ∈ U from
      ⟨by linarith,e,by linarith⟩),
       (continuousAt_fst.fst.prodMk continuousAt_snd).eventually k.agree_near_seam]
       with z j h

    refine (AgreeAtTime.refl.add (C.agreeAtTime_movingSum ?_ ?_)).trans h
    · exact (lt_mem_nhds j.1 : ∀ᶠ t in 𝓝 z.2, d/2 < t).mono fun _ y => scaleProfile_late dpos y.le
    exact (lt_mem_nhds j.2.2 : ∀ᶠ t in 𝓝 z.2, 2*z.1.2.2 < t).mono fun _ y => v.target_eq _ _
      ((le_div_iff₀ j.2.1).mpr y.le)
  · intro t j
    have L := scaleProfile_bounds dpos l i j.2
    refine AddMovingLinks.regularSlice _ L.1.ne' (k.separated _ ⟨L.1.le, L.2⟩) (sr _) (su _) ?_
      (Eventually.of_forall fun _ => k.zeroOffSupport _) ?_
    ·
      exact (k.regular_before t j).pull (r := Prod.fst)
        (Eventually.of_forall fun _ => contDiffAt_fst)
    change C.Avoids (scaleProfile d q.1 _) (m p (t/q.2)) _
    by_cases z : t ≤ 2*q.2
    · rw[scaleProfile_early dpos (by linarith)]
      by_cases t0 : t ≤ 0
      · rw [v.start _ _ (div_nonpos_of_nonpos_of_nonneg t0 e.le)]
        exact h _ j
      exact n _ ⟨(lt_of_not_ge t0).le, z⟩
    rw[v.target_eq _ _ ((le_div_iff₀ e).mpr (le_of_not_ge z))]
    exact k.disjoint _ ⟨by linarith, j.2⟩ _ ⟨L.1.le, L.2⟩
  · intro _ j
    exact (k.regular_after _ j).pull (r := Prod.fst) (Eventually.of_forall fun _ => contDiffAt_fst)

  have L := scaleProfile_bounds dpos l i (k.start_neg.trans dpos).le
  have j : AgreeAtTime (C.movingSum (r (p, q)) (u (p, q))) (T (p, q)) a := by
    intro x
    have z : (a, x) ∉ (E p).support := (show x ∉ ((E p).slice a).support by simp [k.empty_start])
    refine ⟨(or_iff_right z).symm, ?_⟩
    change _ = (E p).conormal _+_
    rw[k.zeroOffSupport p _ z, zero_add]

  show FramedCurve.generic _
  rw[←j.ends]
  exact generic_movingSum C L.1.ne' (k.separated _ ⟨L.1.le, L.2⟩) (sr _) (su _)

lemma eventually_regularResolvedMovie (k : ∀p ∈ unitSegment, GluingData C w E Z p a b d)
    (v : MovesCenters w C.baseCenters m)
  (y : p ∈ unitSegment) (h : AvoidsBackground C (E p) (m p)) :
    ∀ᶠ z : Space in 𝓝 (p, 0), z ∈ parameterDomain→
     RegularMovie (fun z : Space => C.resolvedMovie d (E z.1) (Z z.1) (m z.1) z.2.1 z.2.2) z a
       b := by
  have j := k p y
  filter_upwards [j.avoids_stationary, j.avoids_moving v h,
    continuousAt_snd.fst.eventually (isOpen_gt' d |>.eventually_mem (j.seam_pos)),
    continuousAt_snd.snd.eventually (gt_mem_nhds (show (0 : ℝ) < d/9 by linarith[j.seam_pos]) :
       ∀ᶠ v in 𝓝 (0 : ℝ), v < d/9)]
   with z u l s m q
  exact LinkFamily.DistinctDepth (k z.1 q.1) v q.2.1 (show _ < d from s).le q.2.2 m u (l q.2.2)

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace LinkFamily
variable {p a b d : ℝ}

def EventuallySmall(P : ℝ→ℝ→Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), P r e

namespace EventuallySmall
variable {P J : ℝ→ℝ→Prop}

lemma intro (j : ∀ᶠ z : TransversePlane in 𝓝 (0, 0), 0 < z.1→0 < z.2→P z.1 z.2) :
    EventuallySmall P := by
  rw [nhds_prod_eq] at j
  exact eventually_nhdsWithin_iff.mpr
     (j.curry.mono fun _ e z => eventually_nhdsWithin_iff.mpr (e.mono fun _ b => b z))

lemma and (p : EventuallySmall P) (q : EventuallySmall J) :
    EventuallySmall fun r t => P r t ∧ J r t :=
  (Filter.Eventually.and p q).mono fun _ e => e.1.and e.2

lemma exists_ (p : EventuallySmall P) : ∃r t, P r t :=
  ⟨_, Eventually.exists p|>.choose_spec.exists⟩

end EventuallySmall

lemma isotopic_in_ball {S : Set Space} {σ : Space→FramedSurface} (s : Convex ℝ S)
    (k : ∀p ∈ S, RegularMovie σ p a b)
 {v w}(m : v ∈ S)(n : w ∈ S) : (movieCondition a b).ConnectedBy (σ v) (σ w) := by
 let f := fun x : ℝ => (1-x)•v+x•w
 refine ⟨σ ∘ f, fun t i => ?_, by simp [f], by simp [f]⟩

 apply RegularMovie.pull (k (f t) (s m n (sub_nonneg.mpr i.2) i.1 (by ring)))
 exact Eventually.of_forall fun _ => (show ContDiff ℝ ∞ f by unfold f;fun_prop).contDiffAt

lemma locally_exists_small_map {σ : Space→FramedSurface} (q : p ∈ unitSegment)
  (s : ∀ᶠ z : Space in 𝓝 (p, 0), z ∈ parameterDomain→RegularMovie σ z a b) :
    ∃i : ClosedMap, ∀ᶠ u in 𝓝 p, u ∈ unitSegment→ EventuallySmall (fun r e => ClosedMovieMap
        (σ (u, r, e)) a b i) := by
 obtain ⟨g, l, t⟩ := Metric.nhds_basis_ball.eventually_iff.mp s
 let S := parameterDomain ∩ Metric.ball (p, (0 : TransversePlane)) g
 have c : Convex ℝ S := (convex_Icc 0 1|>.prod ((convex_Ioi (0 : ℝ)).prod (convex_Ioi 0))).inter
     (convex_ball _ _)
 have b : ∀ᶠ z in 𝓝 (p, ((0, 0) : TransversePlane)), z ∈ Metric.ball (p, (0, 0)) g :=
   Metric.ball_mem_nhds (p, (0, 0)) l
 obtain ⟨r, e, v⟩ := EventuallySmall.exists_ (P := fun r e => (p, r, e) ∈ S)
   (EventuallySmall.intro ((((continuousAt_const (y := p)).prodMk continuousAt_id (x := ((0, 0) : TransversePlane))).eventually b).mono
      fun _ w l g => ⟨⟨q, l, g⟩, w⟩))
 obtain ⟨i, h⟩ :=
   ClosedMovieMap.exists_map (W := σ (p, r, e)) (RegularMovie.pull (r := fun _ : ℝ => (p, r, e))
       (p := 0) (t v.2 v.1)
           (Eventually.of_forall fun _ => contDiffAt_const))
 refine ⟨i, ?_⟩
 rw[nhds_prod_eq] at b

 exact b.curry.mono fun _ k j => EventuallySmall.intro (k.mono fun _ i x y => h.isotopy_invariant
    (isotopic_in_ball c (fun _ b => t b.2 b.1) ⟨⟨j, x, y⟩, i⟩ v))

lemma EventuallySmall.mono {P Q : ℝ→ℝ→Prop} (p : EventuallySmall P) (h : ∀ r e, P r e→Q r e) :
    EventuallySmall Q :=
  Filter.Eventually.mono p fun _ j => j.mono fun _ k => h _ _ k

variable {n : ℕ} (C : LinkFamily n)

def ResolvedMap(d a b : ℝ) (E Z : FramedSurface) (m : ℝ→TransverseCenters n) (i : ClosedMap) :
    Prop :=
   EventuallySmall fun r e => ClosedMovieMap (C.resolvedMovie d E Z m r e) a b i

variable {C} {m g : ℝ→TransverseCenters n} {w : TransverseCenters n} {E Z : FramedSurface}
  {i j : ClosedMap}

lemma ResolvedMap.resp (q : ResolvedMap C d a b E Z m i) (e : i.Homotopic j) :
    ResolvedMap C d a b E Z m j :=
    EventuallySmall.mono q fun _ _ p => p.congr e

lemma ResolvedMap.unique (q : ResolvedMap C d a b E Z m i) (k : ResolvedMap C d a b E Z m j) :
    i.Homotopic j := by
   obtain ⟨_, _, u, v⟩ := (EventuallySmall.and q k).exists_
   exact u.unique v

abbrev CenterPath (w h : TransverseCenters n) (m : ℝ→TransverseCenters n) :=
  MovesCenters w h (fun _ => m)

lemma MovesCenters.one {u : ℝ→ℝ→TransverseCenters n} (v : MovesCenters w C.baseCenters u) (q) :
    CenterPath w C.baseCenters (u q) :=
  ⟨v.sm.comp (contDiff_const.prodMk contDiff_snd),
    fun _ => v.start q, fun _ => v.target_eq q⟩

variable {X Y : ℝ→FramedSurface}

lemma locally_exists_resolvedMap (k : ∀p ∈ unitSegment, GluingData C w X Y p a b d)
 (p0 : p ∈ unitSegment) (u : CenterPath w C.baseCenters m)
 (h : AvoidsBackground C (X p) m) :
    ∃i, ∀ᶠ q in 𝓝 p, q ∈ unitSegment→ResolvedMap C d a b (X q) (Y q) m i :=
    locally_exists_small_map p0 (eventually_regularResolvedMovie k u p0 h)

lemma persistence  (k : ∀p ∈ unitSegment, GluingData C w X Y p a b d)
 (p0 : p ∈ unitSegment) (u : CenterPath w C.baseCenters m)
 (h : AvoidsBackground C (X p) m)(r : ResolvedMap C d a b (X p) (Y p) m i) :
    ∀ᶠ q in 𝓝 p, q ∈ unitSegment→ResolvedMap C d a b (X q) (Y q) m i := by
 obtain ⟨_, l⟩ := locally_exists_resolvedMap k p0 u h
 exact l.mono fun _ w v => (w v).resp ((l.self_of_nhds p0).unique r)

lemma persists_avoidsBackground {u : ℝ→ℝ→TransverseCenters n}
  (s : RegularSlice X p 0)
  (v : MovesCenters w C.baseCenters u)
  (h : AvoidsBackground C (X p) (u p)) :
     ∀ᶠ q in 𝓝 p, AvoidsBackground C (X q) (u q) := by
  apply UpperCompactAt.near_uniform isCompact_Icc
  intro t j
  apply eventually_all.mpr
  intro i

  let f := fun z : TransversePlane => (z.1, (0 : ℝ), C.centerWith i (u z.1 z.2))
  have r : Continuous f := by
     unfold f centerWith; have := v.sm.continuous; fun_prop
  exact (r.continuousAt (x := (p, t))).eventually ((s.framedLocus _).away (h t j i))

lemma invariant_along_path (k : ∀q ∈ unitSegment, GluingData C w X Y q a b d)
  {u} (v : MovesCenters w C.baseCenters u)
  (h : ∀q ∈ unitSegment, AvoidsBackground C (X q) (u q))
  (r : ResolvedMap C d a b (X 0) (Y 0) (u 0) i) :
     ResolvedMap C d a b (X 1) (Y 1) (u 1) i := by
  let f := fun t => decide (ResolvedMap C d a b (X t) (Y t) (u t) i)
  have y : ContinuousOn f unitSegment := by
    intro q g
    obtain ⟨z, l⟩ := locally_exists_small_map g (eventually_regularResolvedMovie k v g (h q g))
    refine continuousWithinAt_const (b := decide (z.Homotopic i))|>.congr_of_eventuallyEq_of_mem
        (by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds l, self_mem_nhdsWithin]
            with x v a
          unfold f; apply decide_eq_decide.mpr
          exact ⟨ResolvedMap.unique (v a), fun e => ResolvedMap.resp (v a) e⟩)
          g
  exact of_decide_eq_true ((isPreconnected_Icc.constant y one_mem_unitSegment
        zero_mem_unitSegment).trans (decide_eq_true r))

abbrev FixedGluingData (C : LinkFamily n) w E Z a b d :=
  GluingData C w (fun _ => E) (fun _ => Z) 0 a b d

lemma GluingData.constant (k : GluingData C w X Y p a b d) (q) :
   GluingData C w (fun _ => X p) (fun _ => Y p) q a b d :=
   {k with
    regular_before := fun _ i => (k.regular_before _ i).pull (r := fun _ => p)
       (Eventually.of_forall fun _ => contDiffAt_const)
    regular_after := fun _ i => (k.regular_after _ i).pull (r := fun _ => p)
       (Eventually.of_forall fun _ => contDiffAt_const)
    zeroOffSupport := fun _ => k.zeroOffSupport p
    agree_near_seam := (((continuousAt_const (y := p)).prodMk continuousAt_snd
          (x := (q, d)))).eventually k.agree_near_seam
   }

lemma path_independent (k : FixedGluingData C w E Z a b d)
      {u} (v : MovesCenters w C.baseCenters u)
      (h : ∀q ∈ unitSegment, AvoidsBackground C E (u q)) (e : u 0 = m) (t : u 1 = g)
      (r : ResolvedMap C d a b E Z m i) :
     ResolvedMap C d a b E Z g i :=
 t ▸ invariant_along_path (X := fun _ => E) (Y := fun _ => Z) (fun x _ => GluingData.constant k x) v
   h (e.symm ▸ r)

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma ClosedMovieMap.transport
   {W Z : FramedSurface}{a b c d : ℝ}{i j : ClosedMap}
   (q : ClosedMovieMap W a b i) (l : a < c)(r : d < b)
   (e : AgreeNearSlab W Z a c)(f : AgreeNearSlab W Z d b)
   (u : ClosedMovieMap W c d j)(v : ClosedMovieMap Z c d j) : ClosedMovieMap Z a b i := by
  have y : RegularMovie (fun _ : ℝ => W) 0 a b := q.admissible
  have k : RegularMovie (fun _ : ℝ => W) 0 c d := u.admissible
  obtain ⟨p, g⟩ := ClosedMovieMap.exists_map (W := W) (a := a) (b := c)
     ⟨y.regularSlab.part le_rfl (k.span.trans r).le, l, y.begin, k.begin⟩
  obtain ⟨t, h⟩ := ClosedMovieMap.exists_map (W := W) (a := d) (b := b)
     ⟨y.regularSlab.part (l.trans k.span).le le_rfl, r, k.end_, y.end_⟩
  exact (((g.agreeAtTime e).compose v).2.compose (h.agreeAtTime f)).2.congr
    ((((g.compose u).2.compose h).2).unique q)

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n}
 {q s : ℝ→TransverseCenters n}{w u : TransverseCenters n}{E Z : FramedSurface}
 {a b d : ℝ}{i j : ClosedMap}

def RegularCenters (C : LinkFamily n) (E : FramedSurface) :=
    E.genericSlice 0 ∧ ∀i, RegularFiber (E.slice 0).curve (C.centers i).1

lemma CenterPath.diff (e : CenterPath w u q) : ContDiff ℝ ∞ q :=
  e.sm.comp (contDiff_const (c := (0 : ℝ))|>.prodMk contDiff_id)

def AvoidingPath (C : LinkFamily n) (w : TransverseCenters n) (E : FramedSurface)
    (q : ℝ→TransverseCenters n) :=
  CenterPath w C.baseCenters q ∧ AvoidsBackground C E q

lemma identity_initial_segment (k : FixedGluingData C w E Z a b d)
 (p : RegularCenters C E) (v : AvoidingPath C w E q) (m : q 1 = w) :
 EventuallySmall fun r e => e < d ∧
    ClosedMovieMap (C.resolvedMovie d E Z q r e) 0 e (MovieMap.identity
        (closedWord ((C.stationarySum E r w).slice 0))) := by
  have z : q 0 = w := v.1.start 0 _ le_rfl
  let S : RegularSlice (fun _ : ℝ => E) 0 0 := k.regular_before _ ⟨k.start_neg.le, k.seam_pos.le⟩
  filter_upwards [C.identity_small_loop (CenterPath.diff v.1) (m.trans z.symm) S
      (k.zeroOffSupport 0)
     p.1 p.2 (z.symm ▸ (k.avoids_centers 0 ⟨k.start_neg.le, k.seam_pos.le⟩))
     (fun _ _ e=>v.2 _ ⟨e.1,e.2.trans (by norm_num)⟩ _)] with r h
  rw[z] at h
  filter_upwards [h, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
     (show 0<d/4 by linarith[k.seam_pos]):∀ᶠ e in 𝓝 (0:ℝ),e<d/4)] with e u g

  refine ⟨by linarith[k.seam_pos], u.agreeAtTime ?_⟩
  intro t j
  filter_upwards [gt_mem_nhds (j.2.trans_lt g)] with y n
  refine (AgreeAtTime.refl.add (C.agreeAtTime_movingSum ?_ (EventuallyEq.rfl))).trans
    (splice_left (le_of_lt (by linarith[k.seam_pos])))
  exact (gt_mem_nhds n : ∀ᶠ t in 𝓝 y, t < d/4).mono fun _ i => (scaleProfile_early k.seam_pos
      i.le).symm

lemma resolvedMovie_cmp (C : LinkFamily n) (r e t) (v : 0 < e)
   (h : q=ᶠ[𝓝 (t/e)]s) : AgreeAtTime (C.resolvedMovie d E Z q r e) (C.resolvedMovie d E Z s r e)
     t :=
    agree_splice (AgreeAtTime.refl.add (C.agreeAtTime_movingSum (EventuallyEq.rfl)
        ((continuousAt_id.div continuousAt_const v.ne').eventually h))) AgreeAtTime.refl _

lemma resolvedMaps_equivalent (k : FixedGluingData C w E Z a b d)
 (p : RegularCenters C E) (v : AvoidingPath C w E q) (u : AvoidingPath C w E s)
 (l : q 1 = w)(m : s 1 = w)
 (start : ∀t, t ≤ 0→q=ᶠ[𝓝 t]s)
 (rest : ∀t, 1 ≤ t→q=ᶠ[𝓝 t]s)
 (i' : ResolvedMap C d a b E Z q i)
 (j' : ResolvedMap C d a b E Z s j) : i.Homotopic j := by
  obtain ⟨r, e, ⟨A, B⟩, ⟨z, t⟩, _, y⟩ :=
      ((EventuallySmall.and i' j').and ((identity_initial_segment k p v l).and (identity_initial_segment k p u m))).exists_

  have x : 0 < e := RegularMovie.span y.admissible
  refine (A.transport k.start_neg (z.trans k.seam_lt_end) ?_ ?_ t y).unique B
  · exact fun _ j => ((continuousAt_id.div continuousAt_const x.ne').eventually
       ((start _ (div_nonpos_of_nonpos_of_nonneg j.2 x.le)).eventually_nhds)).mono fun _ h =>
           resolvedMovie_cmp C _ _ _ x h
  exact fun _ j => ((continuousAt_id.div continuousAt_const x.ne').eventually
       ((rest _ (one_le_div x |>.mpr j.1)).eventually_nhds)).mono fun _ h =>
           resolvedMovie_cmp C _ _ _ x h

lemma AvoidingPath.all (v : AvoidingPath C w E q) (t i) :
 C.centerWith i (q t) ∉ (E.slice 0).support := by
 rcases le_total t 0 with l|l
 · rw[v.1.start 0 _ l, ←v.1.start 0 0 le_rfl]
   exact v.2 _ (left_mem_Icc.mpr (by norm_num)) _
 rcases le_total 2 t with r|r
 · rw[v.1.target_eq 0 _ r, ←v.1.target_eq 0 2 le_rfl]
   exact v.2 _ (right_mem_Icc.mpr (by norm_num)) _
 exact v.2 _ ⟨l, r⟩ _

open Real

abbrev step := Real.smoothTransition

lemma reparametrize_path (g : ℝ→ℝ) (h : ContDiff ℝ ∞ g)
  (l : ∀t, t ≤ 0→g t ≤ 0)
  (r : ∀t, 2 ≤ t→2 ≤ g t)
  (k : FixedGluingData C w E Z a b d)
  (v : AvoidingPath C w E q)(u : ResolvedMap C d a b E Z q i) :
  AvoidingPath C w E (q∘g) ∧ ResolvedMap C d a b E Z (q∘g) i := by
  have x := CenterPath.diff v.1
  refine ⟨⟨⟨(x.comp h).comp contDiff_snd, fun _ _ s => v.1.start 0 _ (l _ s),
      fun _ _ s => v.1.target_eq 0 _ (r _ s)⟩, fun _ _ _ => v.all _ _⟩, ?_⟩
  let p := fun x t => (1-step x)*t+step x*g t

  refine path_independent k (u := fun y t => q (p y t))
       ⟨x.comp ?_, ?_, ?_⟩ (fun _ _ _ _ _ => v.all _ _)
       (by simp[p, step]) (by simp[p, step, Function.comp_def]) u
  · unfold p step
    have : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    fun_prop
  · intro y t e
    exact v.1.start 0 _ (add_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (PathCondition.smoothTransition_mem y).2) e)
         (mul_nonpos_of_nonneg_of_nonpos (PathCondition.smoothTransition_mem y).1 (l _ e)))
  exact fun y t e => v.1.target_eq 0 _
      ((show 2 ≤ (1-step y)*2+step y*2 from by ring_nf;exact le_rfl).trans
         (add_le_add (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (PathCondition.smoothTransition_mem y).2))
                     (mul_le_mul_of_nonneg_left (r _ e) (PathCondition.smoothTransition_mem y).1)))

theorem compare
  (k : FixedGluingData C w E Z a b d)
  (p : RegularCenters C E)
  (v : AvoidingPath C w E q)(u : AvoidingPath C w E s)
  (r : ResolvedMap C d a b E Z q i)(g : ResolvedMap C d a b E Z s j) :
    i.Homotopic j := by
 let f := fun t => 2*step (10*t-1)
 let m := fun t => step (4*t-1)*(1-step (2*t-2))
 let h := fun t => 2*step (2*t-2)
 have c : ContDiff ℝ ∞ step := smoothTransition.contDiff
 have F(t)(e : t ≤ 1/10) : f t = 0 := by
    simp[f, step, smoothTransition.zero_of_nonpos (x := 10*t-1) (by linarith)]
 have M(t)(e : 1/5 ≤ t) : f t = 2 := by
    simp[f, step, smoothTransition.one_of_one_le (x := 10*t-1) (by linarith)]
 have H(t)(e : t ≤ 1) : h t = 0 := by
    simp[h, step, smoothTransition.zero_of_nonpos (x := 2*t-2) (by linarith)]
 obtain ⟨A, r⟩ := reparametrize_path f (by unfold f;fun_prop)
     (fun _ l => (F _ (by linarith)).le)
     (fun _ l => (M _ (by linarith)).ge) k v r

 obtain ⟨B, g⟩ := reparametrize_path h (by unfold h;fun_prop)
    (fun _ l => (H _ (by linarith)).le)
    (fun t l => (show h t = 2 by simp[h, step, smoothTransition.one_of_one_le (x := 2*t-2) (by linarith)]).ge) k u g
 let R := fun (x t : ℝ) => q (f t)+s (2*(1-x*m t))-C.baseCenters
 have L(x t)(n : t ≤ 1/4) : R x t = q (f t) := by
    simp [R, m, step, smoothTransition.zero_of_nonpos (x := 4*t-1) (by linarith),
       u.1.target_eq 0 2 le_rfl]
 have T(x t)(n : 1/5 ≤ t) : R x t = s (2*(1-x*m t)) := by
    unfold R; rw[M _ n, v.1.target_eq 0 _ le_rfl]
    abel
 have N(t)(e : 1/2 ≤ t) : R 1 t = s (h t) := by
    rw[T _ _ (by linarith)]
    simp [m, h, step, smoothTransition.one_of_one_le (x := 4*t-1) (by linarith)]
 have D : MovesCenters w C.baseCenters R := by
     constructor
     · have eq := CenterPath.diff v.1
       have := CenterPath.diff u.1
       unfold R m f Function.uncurry;fun_prop

     · intro y t l
       rw[L _ _ (by linarith)]
       exact A.1.start 0 _ l
     intro y t e
     rw[T _ _ (by linarith)]
     simp [m, step, smoothTransition.one_of_one_le (x := 2*t-2) (by linarith),
         u.1.target_eq 0 2 le_rfl]

 have y(x) : AvoidsBackground C E (R x) := by
    intro t _ i
    rcases le_total t (1/4) with l|l
    · rw[L _ _ l]
      exact v.all _ _
    rw[T _ _ (by linarith)]
    exact u.all _ _
 have U := path_independent k D (fun _ _ => y _)
       (show R 0 = q∘f by simp[R, u.1.target_eq 0 2 le_rfl, Function.comp_def])
       rfl r
 have b : (s∘h) 1 = w := (congrArg s (H 1 le_rfl)).trans (u.1.start 0 _ le_rfl)
 refine resolvedMaps_equivalent k p ⟨D.one 1, y _⟩ B ((N 1 (by norm_num)).trans b) b
    ?_ (fun t j => (lt_mem_nhds (show 1/2 < t by linarith) : ∀ᶠ z : ℝ in 𝓝 t, 1/2 < z).mono fun _ z => N _ z.le)
     U g
 intro t i
 filter_upwards [gt_mem_nhds (show t < 1/10 by linarith)] with z e
 rw[L _ _ (by linarith), F _ e.le, v.1.start 0 _ le_rfl, Function.comp_apply, H _ (by linarith),
     u.1.start 0 _ le_rfl]

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {x y : TransversePlane}

def parabolicArc (x y : TransversePlane) (q t : ℝ) : TransversePlane :=
 ((x.1-y.1)*t+y.1, (x.2-y.2)*t+y.2+ t*(1-t)*q)

lemma exists_avoidingArc (n : x.1 ≠ y.1) {S : Set TransversePlane} (k : S.Countable)
 (v : x ∉ S)(w : y ∉ S) : ∃q, ∀t, parabolicArc x y q t ∉ S := by
 let f := fun z : TransversePlane => (z.1-y.1)/(x.1-y.1)
 let h := fun z : TransversePlane => (z.2-y.2-(x.2-y.2)*f z)/(f z*(1-f z))

 obtain ⟨q, e⟩ := show ∃q, q ∉ h '' S from by
   by_contra! g
   have := k.image h
   have : Countable ↥(h '' S) := show Set.Countable _ from this
   exact not_countable (α := ℝ) ((show Function.Injective (fun q : ℝ => (⟨q, g q⟩:↥(h '' S)))
     from fun _ _ i => congrArg Subtype.val i).countable)
 refine ⟨q, fun t m => e ⟨_, m, ?_⟩⟩
 have l:t≠0:=by rintro rfl; simp [parabolicArc,w] at m
 have u : 1-t ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp [parabolicArc, v] at m)
 have g : f (parabolicArc x y q t) = t := by
   unfold f parabolicArc;dsimp
   field_simp[sub_ne_zero.mpr n];ring
 dsimp only [h]
 rw[g]
 unfold parabolicArc;dsimp
 rw[div_eq_iff (mul_ne_zero l u)]
 ring

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n} {E Z : FramedSurface} {w : TransverseCenters n} {d a b : ℝ}

def Accessible (C : LinkFamily n) (w : TransverseCenters n) (E : FramedSurface) :=
 (∀i, ((E.slice 0).curve.fiber (C.centers i).1).Countable) ∧
 ∀i, (C.baseCenters i).1 ≠ (w i).1 ∧ C.centers i ∉ (E.slice 0).support ∧ C.centerWith i w ∉
   (E.slice 0).support

lemma exists_avoiding_path (k : Accessible C w E) : ∃q, AvoidingPath C w E q := by
 choose h H using fun i => exists_avoidingArc (k.2 i).1 (k.1 i)
    (k.2 i).2.1 (k.2 i).2.2

 refine ⟨fun t i => parabolicArc (C.baseCenters i) (w i) (h i) (step t),
   ⟨?_,fun _ t i=>by simp [step,Real.smoothTransition.zero_of_nonpos i,parabolicArc],
     fun _ t d=>by simp [step,Real.smoothTransition.one_of_one_le (x:=t)
       (d.trans' (by norm_num)),parabolicArc]⟩, fun _ _ i=> H i _⟩
 unfold Function.uncurry parabolicArc
 have : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff
 fun_prop

def HasResolvedMap (C : LinkFamily n) (w : TransverseCenters n) (d a b) (E Z : FramedSurface)
    (i : ClosedMap) :=
   ∃q, AvoidingPath C w E q ∧ ResolvedMap C d a b E Z q i

variable {X Y : ℝ→FramedSurface} {i j : ClosedMap} {p : ℝ}

lemma HasResolvedMap.resp (r : HasResolvedMap C w d a b E Z i) (h : i.Homotopic j) :
    HasResolvedMap C w d a b E Z j :=
  ⟨_, r.choose_spec.1, r.choose_spec.2.resp h⟩

lemma HasResolvedMap.exists_map (y : Accessible C w E) (k : FixedGluingData C w E Z a b d) :
    ∃i, HasResolvedMap C w d a b E Z i := by
 obtain ⟨q, m, h⟩ := exists_avoiding_path y
 obtain ⟨i, s⟩ :=
   locally_exists_resolvedMap (X := fun _ => E) (Y := fun _ => Z) (fun p _ => k.constant p)
     zero_mem_unitSegment m h
 exact ⟨_, _, ⟨m, h⟩, s.self_of_nhds zero_mem_unitSegment⟩

structure GluingIsotopy (C : LinkFamily n) (w : TransverseCenters n) (d a b : ℝ)
    (X Y : ℝ→FramedSurface) :
    Prop where
 gluingData : ∀p ∈ unitSegment, GluingData C w X Y p a b d
 accessible : ∀p ∈ unitSegment, Accessible C w (X p)
 frequently_regular : ∀p ∈ unitSegment, ∃ᶠ v in 𝓝 p, v ∈ unitSegment ∧ RegularCenters C (X v)

namespace HasResolvedMap

lemma near (h : HasResolvedMap C w d a b (X p) (Y p) i) (r : GluingIsotopy C w d a b X Y)
  (u : p ∈ unitSegment) : ∀ᶠ q in 𝓝 p, q ∈ unitSegment→HasResolvedMap C w d a b (X q) (Y q) i := by
 obtain ⟨t, ⟨m, v⟩, y⟩ := h
 filter_upwards [persistence r.gluingData u m v y,
    persists_avoidsBackground ((r.gluingData p u).regular_before 0 ⟨(r.gluingData _ u).start_neg.le, (r.gluingData _ u).seam_pos.le⟩) m v]
    with q s e n
 exact ⟨t, ⟨m, e⟩, s n⟩

lemma unique (h : HasResolvedMap C w d a b (X p) (Y p) i)
 (g : HasResolvedMap C w d a b (X p) (Y p) j)
 (r : GluingIsotopy C w d a b X Y) (u : p ∈ unitSegment) : i.Homotopic j := by
 obtain ⟨q, ⟨⟨e, d⟩, v⟩, l⟩ :=
   (((r.frequently_regular p u).and_eventually (h.near r u)).and_eventually (g.near r u)).exists
 obtain ⟨_, i, k⟩ := v e
 obtain ⟨_, j, b⟩ := l e
 exact compare ((r.gluingData _ e).constant _) d i j k b

theorem whole
  (r : GluingIsotopy C w d a b X Y)
  (h : HasResolvedMap C w d a b (X 0) (Y 0) i) :
   HasResolvedMap C w d a b (X 1) (Y 1) i := by
  let f := fun t => decide (HasResolvedMap C w d a b (X t) (Y t) i)
  have y : ContinuousOn f unitSegment := by
    intro q g
    obtain ⟨z, l⟩ := exists_map (r.accessible _ g) ((r.gluingData _ g).constant _)
    refine continuousWithinAt_const (b := decide (z.Homotopic i))|>.congr_of_eventuallyEq_of_mem
        (by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (l.near r g),
            self_mem_nhdsWithin]
            with x v a
          unfold f; apply decide_eq_decide.mpr
          exact ⟨fun k => unique (v a) k r a, fun e => resp (v a) e⟩)
          g
  exact of_decide_eq_true ((isPreconnected_Icc.constant y one_mem_unitSegment
        zero_mem_unitSegment).trans (decide_eq_true h))

end HasResolvedMap

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {a b d t : ℝ} {i : ClosedMap} {W Z : FramedSurface}

def toTime (c : ℝ) (u : ℝ) (p : SpaceTime) : SpaceTime := (u*p.1+c-u*c, p.2)

lemma slice_reparam(t z : ℝ) (W : FramedSurface) (c) :
  (W.pullback (toTime c z)).slice t = W.slice (z*t+c-z*c) := by
 unfold toTime FramedSurface.slice FramedSurface.pullback
 refine congr (congrArg FramedCurve.mk rfl) (funext fun v => ?_)
 dsimp only
 rw [(((((hasFDerivAt_fst.const_mul z).add_const c).sub_const _).prodMk hasFDerivAt_snd)).fderiv]
 exact ContinuousLinearMap.ext fun _=> by simp

lemma RegularSlice.timeRescaling {d : ℝ} {σ : ℝ→FramedSurface} {p}
    (h : RegularSlice σ p (p*t+d-p*d)) (e : (σ p).genericSlice (p*t+d-p*d)) :
 RegularSlice (fun x => (σ x).pullback (toTime d x)) p t := by
 obtain ⟨K, m, n⟩ := h.upperCompact.locally_compact_bound
 let b := toTime d
 refine RegularSlice.of_framedLocus (fun v => ?_)
      ⟨K, m, ((continuousAt_fst (p := (p, t))).prodMk (((continuousAt_fst.mul continuousAt_snd).add continuousAt_const).sub (continuousAt_fst.mul continuousAt_const))).eventually n⟩
 have c:ContDiff ℝ ∞ (Function.uncurry b):=by unfold b toTime; fun_prop
 refine ⟨fun r => (continuousAt_fst.prodMk (c.continuous.continuousAt (x := (p, t, v)))).eventually
     ((h.framedLocus v).away r), fun r y => ?_, fun r => ((h.framedLocus v).form r).pullback (p := p) (x := (t, v)) (r := id)
      (l := b) (Eventually.of_forall fun _ => contDiffAt_id)
         (Eventually.of_forall fun _ => c.contDiffAt)⟩

 obtain ⟨i, j⟩ := FramedCurve.surjective_slice_conormal e r y
 refine ⟨(0, i), ?_⟩

 exact show (Projection.framedLocus _).conormal _ _ =
   _ from (show (((σ p).pullback (toTime d p)).slice t).conormal v i = y from slice_reparam t p
     (σ p) d ▸ j)

lemma FramedSurface.ZeroOffSupport.framedCurve {W : FramedSurface} (z : W.ZeroOffSupport) (t) :
    (W.slice t).ZeroOffSupport :=
   fun _ j=>by change W.conormal _ ∘L _=_; rw[z _ j];rfl

lemma ClosedMovieMap.identity_of_constant (h : RegularSlab (fun _ : ℝ => W) 0 a b) (e : a < b)
   (i : ∀t ∈ Icc a b, W.genericSlice t)
   (y : (W.slice a).ZeroOffSupport) :
    ClosedMovieMap W a b (MovieMap.identity (closedWord (W.slice a))) := by
  have n := left_mem_Icc.mpr e.le
  have j := i a n
  have r := h a n
  refine (ClosedMovieMap.constantMovie y (regular_of_slice r j) j e).isotopy_invariant
    (PathCondition.ConnectedBy.symm ?_)
  refine ⟨fun t => W.pullback (toTime a t), fun p w => ?_, ?_, ?_⟩
  · have s (t)(v : t ∈ Icc a b) : p*t+a-p*a ∈ Icc a b := by
       convert (convex_Icc a b v n w.1 (sub_nonneg.mpr w.2) (show p+(1-p) = 1 by ring)) using 1
       ring_nf
    have l(t)(v : t ∈ Icc a b) : RegularSlice (fun _ : ℝ => W) p (p*t+a-p*a) :=
       RegularSlice.pull (p := p) (r := fun _ => 0) (Eventually.of_forall fun _ => contDiffAt_const)
          (h _ (s t v))

    refine ⟨fun t v => RegularSlice.timeRescaling (l t v) (i _ (s t v)), e,
       show FramedCurve.generic _ from by rw[slice_reparam];exact i _ (s _ n),
       show FramedCurve.generic _ from by rw[slice_reparam]; exact i _ (s _ (right_mem_Icc.mpr e.le))⟩
  · dsimp;rw [show toTime a 0 = freezeTime a from funext (by simp [toTime, freezeTime]), pullback_freezeTime]
  dsimp;rw [show toTime a 1 = fun p => p from funext (by simp [toTime]), FramedSurface.pullback_id]

lemma ClosedMovieMap.restrict_start (h : ClosedMovieMap W a b i)
   (v : d ∈ Ioo a b)(n : ∀t ∈ Icc a d, W.genericSlice t)
   (y : (W.slice a).ZeroOffSupport) :
    ClosedMovieMap W d b i := by
  have p : RegularMovie (fun _ : ℝ => W) 0 a b := h.admissible
  have u := ClosedMovieMap.identity_of_constant (p.regularSlab.part le_rfl v.2.le) v.1 n y
  obtain ⟨j, s⟩ := ClosedMovieMap.exists_map (W := W) (a := d) (b := b)
    ⟨p.regularSlab.part v.1.le le_rfl, v.2, n _ (right_mem_Icc.mpr v.1.le), p.end_⟩
  obtain ⟨e, g⟩ := u.compose s
  change closedWord _ = _ at e
  rw[e, MovieMap.identity_comp] at g
  exact s.congr (g.unique h)

namespace LinkFamily
variable {n : ℕ} {C : LinkFamily n} {w : TransverseCenters n}

lemma terminal_map (k : FixedGluingData C w W Z a b d)
  (f : ∀t ∈ Icc a d, (W.slice t).support=∅)
  (s : HasResolvedMap C w d a b W Z i) :
  ClosedMovieMap Z d b i := by
 obtain ⟨q, h, v⟩ := s
 obtain ⟨r, e, p, x, y, z, t⟩ :
     ∃r e, ClosedMovieMap (C.resolvedMovie d W Z q r e) a b i ∧ 0 < r ∧ r ≤ d ∧ 0 < e ∧ e < d/9 :=
   EventuallySmall.exists_ (EventuallySmall.and v (EventuallySmall.intro
    ((((continuousAt_fst.eventually (gt_mem_nhds k.seam_pos)) :
      ∀ᶠ z : TransversePlane in 𝓝 0, z.1 < d).and
      ((continuousAt_snd.eventually (gt_mem_nhds (show 0 < d/9 by linarith[k.seam_pos]))) :
      ∀ᶠ z : TransversePlane in 𝓝 0, z.2 < d/9)).mono fun _ w x y => ⟨x, w.1.le, y, w.2⟩)))
 let s := scaleProfile d r; let u := fun t => q (t/e)
 let H := C.movingSum s u
 have v' : ∀t ∈ Icc a d, AgreeAtTime H (C.resolvedMovie d W Z q r e) t := by
   intro t i

   refine AgreeAtTime.trans ?_ (splice_left i.2)
   intro v
   have l:(t,v)∉W.support:=show v∉(W.slice t).support from by simp [f _ i]
   exact ⟨(or_iff_right l).symm, show _ = W.conormal _+H.conormal
       _ by rw[k.zeroOffSupport 0 _ l, zero_add]⟩
 let j := k.start_neg.trans k.seam_pos
 refine (p.restrict_start (d := d) ⟨j, k.seam_lt_end⟩ ?_ ((v' a (left_mem_Icc.mpr j.le)).ends ▸
     (C.zeroOffSupport_movingSum s u).framedCurve a)).agreeAtTime ?_
 · intro t i
   show FramedCurve.generic _
   rw [←(v' _ i).ends]
   have p := scaleProfile_bounds k.seam_pos x y i.2
   have s' : ContDiff ℝ ∞ s := by
      unfold s scaleProfile
      have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      fun_prop
   have u' : ContDiff ℝ ∞ u := (CenterPath.diff h.1).comp (by fun_prop)
   exact generic_movingSum (J := ℝ) (ρ := fun _ => s) (u := fun _ => u) (t := t) (p := 0) C p.1.ne'
      (k.separated _ ⟨p.1.le, p.2⟩) (Eventually.of_forall fun _ => (s'.comp contDiff_snd).contDiffAt)
       (Eventually.of_forall fun _ => (u'.comp contDiff_snd).contDiffAt)

 intro y n
 suffices f : ∀ᶠ t' in 𝓝 d, AgreeAtTime (C.resolvedMovie d W Z q r e) Z t' by
    rcases n.1.lt_or_eq with l|l

    · exact (lt_mem_nhds l : ∀ᶠ g in 𝓝 y, d < g).mono fun _ w => (splice_right w).symm
    exact l ▸ f
 filter_upwards [((continuousAt_const (y := 0)).prodMk continuousAt_id (x := d)).eventually
     k.agree_near_seam,
   lt_mem_nhds (show d/2<d by linarith[k.seam_pos])] with y m l
 rcases le_or_gt y d with u0|u0
 · have g:2*e<y:=by linarith
   exact (splice_left u0).symm.trans ((AgreeAtTime.refl.add (C.agreeAtTime_movingSum
     (s := s) (u := u)
     ((lt_mem_nhds l : ∀ᶠ t in 𝓝 y, d/2 < t).mono fun _ z => scaleProfile_late k.seam_pos z.le)
     ((lt_mem_nhds g : ∀ᶠ t in 𝓝 y, 2*e < t).mono fun _ a => h.1.target_eq 0 _
       ((le_div_iff₀ z).mpr a.le)))).trans m)
 exact (splice_right u0).symm

theorem same_terminal_map {X Y : ℝ→FramedSurface}
    (h : GluingIsotopy C w d a b X Y)
    (x : ∀t ∈ Icc a d, ((X 0).slice t).support=∅)
    (y : ∀t ∈ Icc a d, ((X 1).slice t).support=∅) :
     ∃i, ClosedMovieMap (Y 0) d b i ∧ ClosedMovieMap (Y 1) d b i := by
 obtain ⟨i, q⟩ :=
   HasResolvedMap.exists_map (h.accessible _ zero_mem_unitSegment)
     ((h.gluingData _ zero_mem_unitSegment).constant _)
 exact ⟨i, terminal_map ((h.gluingData _ zero_mem_unitSegment).constant _) x q, terminal_map
    ((h.gluingData _ one_mem_unitSegment).constant _) y (HasResolvedMap.whole h q)⟩

end LinkFamily

end

end OAI.Geometry.Skein.Projection
