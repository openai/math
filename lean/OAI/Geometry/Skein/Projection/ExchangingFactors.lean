import OAI.Geometry.Skein.Projection.ConeInsertion

/-!
Translate the crossing diagrams of two adjacent factors and compare their boundary readings.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Function GenericProjection GenericProjection.FiberFamily
  GenericProjection.FiberFamily.IncidenceBounds
variable {J : Type} [NormedAddCommGroup J]
    [NormedSpace ℝ J] [FiniteDimensional ℝ J]

structure SwapReadings (l m r : ℝ) (X Y : ClosedWord) (W : FramedSurface) (a b : ℝ) : Prop where
   bottomLeft : HorizontalReading W a l m X
   bottomRight : HorizontalReading W a m r Y
   topLeft : HorizontalReading W b l m Y
   topRight : HorizontalReading W b m r X

lemma SwapReadings.eventually_swapReadings {l m r a b} {X Y : ClosedWord} {j} {σ : J→FramedSurface}
 (w : RegularMovie σ j a b) (h : SwapReadings l m r X Y (σ j) a b) :
 ∀ᶠ p in 𝓝 j, SwapReadings l m r X Y (σ p) a b := by
 have g := w.regularSlab a (left_mem_Icc.mpr w.span.le)
 have y := w.regularSlab b (right_mem_Icc.mpr w.span.le)
 filter_upwards [
    eventually_horizontalReading g (fun _ _ => w.begin _) h.bottomLeft,
    eventually_horizontalReading g (fun _ _ => w.begin _) h.bottomRight,
    eventually_horizontalReading y (fun _ _ => w.end_ _) h.topLeft,
    eventually_horizontalReading y (fun _ _ => w.end_ _) h.topRight] with _ x y z t
 exact ⟨x, y, z, t⟩

namespace CurvePerturbation
variable {g : ℝ→Space→Space}

theorem exists_generic_swap {ll mm rr : ℝ} {X Y : ClosedWord} {L : FramedCurve}
  (l : L.regular) (U : Set Space) (u : IsOpen U) (m : L.support ⊆ U)
  (d : DiffeomorphismFamily g) {a b : ℝ}
  (v : AdmissibleMovie (pullbackMovie L (uncurry g)) a b)
  (h0 : SwapReadings ll mm rr X Y (pullbackMovie L (uncurry g)) a b) :
   ∃M, M.support ⊆ U ∧ (L.ZeroOffSupport→M.ZeroOffSupport) ∧
     (movieCondition a b).ConnectedBy (pullbackMovie L (uncurry g)) (pullbackMovie M (uncurry g)) ∧
      SwapReadings ll mm rr X Y (pullbackMovie M (uncurry g)) a b ∧ FramedSurface.GenericMovie
        (pullbackMovie M (uncurry g)) a b := by
 obtain ⟨k, i, p, r, e, h⟩ := cutoff l.1 u
 have a' : L.support ⊆ support k := (subset_inter (Subset.rfl) m).trans p
 obtain ⟨Θ, _, _, _, q, n⟩ := InterpolatesPolynomials.exists_polynomial_family Space Space 23
 let F : Θ×Space→Space := fun y => k y.2 • q y.2 y.1
 have c : ContDiff ℝ ∞ F := (i.comp contDiff_snd).smul
    (n.smooth.comp (f := fun z : Θ×Space => (z.2, z.1)) (contDiff_snd.prodMk contDiff_fst))
 have D : ∀ᶠ θ in 𝓝 (0 : Θ), SmoothInvertible (CurvePerturbation.perturb q k θ) :=
    SmoothInvertible.supported c (by simp [F]) e fun θ v d => by
       simp [F,show k v=0 from by_contra fun y=> d (subset_closure <| mem_support.mpr y)]
 let Z := perturbedMovie q k g L
 have reg (θ : Θ) (o : SmoothInvertible (CurvePerturbation.perturb q k θ)) :
     ∀t, RegularSlice Z θ t := by

   let s := fun t => L.pullback (CurvePerturbation.perturb q k t)
   have H : ∀x, FramedLocus.RegularAt (framedSurface ∘ s) θ x := fun _ =>
      (l.2 _).pullback (r := fun _ => 0) (Eventually.of_forall fun _ => contDiffAt_const)
       (l := CurvePerturbation.perturb q k) (Eventually.of_forall fun _ => (contDiff_snd.add c).contDiffAt)
       (o.surjective_fderiv _)
   refine regularSlice_pullbackMovie H (UpperCompactAt.of_local_bound ?_ fun x => (H x).away) d
   refine ⟨_, l.1.union e, Eventually.of_forall fun z x y => ?_⟩
   by_cases b : k x = 0
   · change x + k x • q x z ∈ L.support at y
     exact Or.inl (by simpa [b] using y)
   exact .inr (subset_closure (mem_support.mpr b))

 have eqr : L.pullback (CurvePerturbation.perturb q k 0) = L := by
   simp only [show CurvePerturbation.perturb q k 0 =
       id from funext fun x => by simp [CurvePerturbation.perturb]]
   refine congr (congrArg FramedCurve.mk rfl) (funext fun _ => ?_)
   simp
 have eq : Z 0 = pullbackMovie L (uncurry g) := congrArg (pullbackMovie · _) eqr
 have z : ∀ᶠ θ in 𝓝 (0 : Θ), RegularMovie Z θ a b := by
   have s : RegularMovie (fun _ : ℝ => Z 0) 0 a b := eq.symm ▸ v
   filter_upwards [D, (continuousAt_id.prodMk continuousAt_const).eventually
     ((reg _ D.self_of_nhds a).eventually_generic s.begin), (continuousAt_id.prodMk continuousAt_const).eventually
     ((reg _ D.self_of_nhds b).eventually_generic s.end_)] with θ p j k
   exact ⟨fun t _ => reg _ p t, s.span, j, k⟩

 have j :
     ∀ᶠ θ in 𝓝 (0 : Θ), (movieCondition a b).ConnectedBy (pullbackMovie L (uncurry g)) (Z θ) := by
   filter_upwards [UpperCompactAt.near_uniform (P := fun θ r => RegularMovie Z (r • θ) a b)
       isCompact_Icc fun r _ =>
    ((show ContinuousAt (fun y : Θ×ℝ => y.2 • y.1) (0, r) from by fun_prop)).eventually
       ((show r • (0 : Θ) = 0 from smul_zero _).symm ▸ z)] with θ h
   exact ⟨fun r => Z (r • θ), fun r i => RegularMovie.pull (r := fun r => r • θ) (h r i)
      (Eventually.of_forall fun _=>by fun_prop), by simpa,by simp⟩
 obtain ⟨θ, hot, o, pitch, via, extra⟩ :=
   ((mem_closure_iff_frequently.mp ((bad_parameters_small L d i n).dense 0)).and_eventually
    (D.and (z.and (j.and (SwapReadings.eventually_swapReadings z.self_of_nhds (eq ▸ h0)))))).exists
 refine ⟨L.pullback (CurvePerturbation.perturb q k θ), ?_, fun x => x.etch _, via, extra,
     FramedSurface.genericMovie pitch.span
     (fun t _ => projectableTime d l a' o (reg _ o t) (by_contra fun e => hot e)) pitch rfl⟩
 intro y h
 by_contra! e
 change y+k y • q y θ ∈ L.support at h
 have t : k y = 0 := by_contra fun i => e (r (mem_support.mpr i))
 rw [t, zero_smul, add_zero] at h
 exact e (m h)

end CurvePerturbation

variable {f : ℝ→Space→Space} {U U₁ U₂ : Set Space} {l m r a b c : ℝ} {d₁ d₂ : TransversePlane}

def openStrip (l m:ℝ):Set Space:={v| v.1∈Ioo l m}

namespace CrossingDiagram.Realization

lemma swapped_translates {D : CrossingDiagram} {E F : D.Realization} (j : l+c = m) (k : m+c = r)
 (u : D.support ⊆ U₁∪U₂)
 (s : MapsTo E.toCurve U₁ (openStrip l m))
 (t : MapsTo E.toCurve U₂ (openStrip m r))
 (σ : MapsTo F.toCurve U₁ (openStrip m r))
 (τ : MapsTo F.toCurve U₂ (openStrip l m))
 (w : ∀v ∈ U₁, F.toCurve v = ((E.toCurve v).1+c, (E.toCurve v).2+d₁))
 (z : ∀v ∈ U₂, F.toCurve v = ((E.toCurve v).1-c, (E.toCurve v).2+d₂))
 (q : ∀v ∈ D.support, E.curve.direction (E.toCurve v) = F.curve.direction (F.toCurve v)) :
    (∀v ∈ E.curve.support, v.1 ∈ Ioo l r) ∧ (∀v ∈ F.curve.support, v.1 ∈ Ioo l r) ∧
     E.HorizontalTranslate F l m c d₁ ∧ E.HorizontalTranslate F m r (-c) d₂ := by

 have pos (v : ℝ) (o : v ∈ Ioo l m) : v ∈ Ioo l r := ⟨o.1, by linarith [o.1, o.2]⟩
 have pos' (v : ℝ) (o : v ∈ Ioo m r) : v ∈ Ioo l r := ⟨by linarith [o.1, o.2], o.2⟩

 have one : E.shared l m = D.support∩U₁ := by
   ext v
   exact ⟨fun x => ⟨x.1, (u x.1).resolve_right fun p => lt_asymm x.2.2 (t p).1⟩,
       fun x => ⟨x.1, s x.2⟩⟩
 have two : E.shared m r = D.support∩U₂ := by
   ext v
   exact ⟨fun x => ⟨x.1, (u x.1).resolve_left fun p => lt_asymm x.2.1 (s p).2⟩,
       fun x => ⟨x.1, t x.2⟩⟩
 have o : F.shared m r = D.support∩U₁ := by
   ext v
   exact ⟨fun x => ⟨x.1, (u x.1).resolve_right fun p => lt_asymm x.2.1 (τ p).2⟩,
       fun x => ⟨x.1, σ x.2⟩⟩
 have p : F.shared l m = D.support∩U₂ := by
   ext v
   exact ⟨fun x => ⟨x.1, (u x.1).resolve_left fun p => lt_asymm x.2.2 (σ p).1⟩,
       fun x => ⟨x.1, τ x.2⟩⟩
 refine ⟨?_, ?_, ⟨by rw [j, k, one, o], fun _ n => w _ (one.le n).2, fun _ n => q _ n.1⟩,
   ⟨by rw[show m + -c=l by linarith,show r + -c=m by linarith,two,p],fun _ n=>z _ (two.le n).2,fun _ n=>q _ n.1⟩⟩

 · intro v m;rw[←E.invOn.2 m]
   exact (u (E.mapsTo_support m)).elim (fun p => pos _ (s p)) (fun p => pos' _ (t p))
 intro v m;rw[←F.invOn.2 m]
 exact (u (F.mapsTo_support m)).elim (fun p => pos' _ (σ p)) (fun p => pos _ (τ p))

end CrossingDiagram.Realization

lemma conormal_pullback_eq (t : ℝ) (M : FramedCurve) (d : DiffeomorphismFamily f) (v : Space)
    {e : Space}
  (p : f t=ᶠ[𝓝 v](·+e)) :
 ((pullbackMovie M (Function.uncurry d.inv)).slice t).conormal (f t v) = M.conormal v := by
 rw[slice_pullbackMovie _ d.back.smooth]
 have e1 : fderiv ℝ (d.inv t) (f t v) = 1 := by
    have h := fderiv_comp (𝕜 := ℝ) (g := d.inv t) v
       ((d.back.invertible _).smooth.differentiable (by simp) (f t v)) ((d.invertible _).smooth.differentiable (by simp) v)
    rw [show d.inv t ∘ f t = id from funext (d.invertible _).left_inv, fderiv_id, p.fderiv_eq] at h
    change _ = ContinuousLinearMap.id _ _;simpa using h.symm
 change M.conormal (d.inv t _) ∘L (fderiv ℝ (d.inv t) _) = _
 rw [e1, show d.inv t (f t v) = v from (d.invertible _).left_inv _]
 rfl

open DiagramIsotopy

theorem exists_swapMap (d : DiffeomorphismFamily f) (e : ProjectionPreserving f (U₁∪U₂) a b)
    (u₁ : IsOpen U₁) (u₂ : IsOpen U₂)
 (s : MapsTo (f a) U₁ (openStrip l m))
 (t : MapsTo (f a) U₂ (openStrip m r))
 (σ : MapsTo (f b) U₁ (openStrip m r))
 (τ : MapsTo (f b) U₂ (openStrip l m))
 (w : ∀v ∈ U₁, f a v = v+(-c, -d₁))
 (z : ∀v ∈ U₂, f a v = v+(c, -d₂))
 (idb : EqOn (f b) id (U₁∪U₂))
 (j : l+c = m)(k : m+c = r)
 (L : FramedCurve)(blank : L.ZeroOffSupport)(held : L.support ⊆ U₁∪U₂)
 (reg : L.regular)
 (pitch : AdmissibleMovie (pullbackMovie L (Function.uncurry d.inv)) a b)
 {X Y : ClosedWord}(broke : SwapReadings l m r X Y (pullbackMovie L (Function.uncurry d.inv)) a b) :
 ∃p, ClosedMovieMap (pullbackMovie L (Function.uncurry d.inv)) a b p ∧ SwapsFactors X Y p := by

 obtain ⟨M, i, y, h, V, q⟩ :=
   CurvePerturbation.exists_generic_swap reg (U₁∪U₂) e.op held d.back pitch broke
 let W := pullbackMovie M (Function.uncurry d.inv)
 have s':=h.symm.first
 have mb : W.slice b = M := pullbackMovie_id d i (y blank) e.op idb
 let tb := right_mem_Icc.mpr pitch.span.le
 let ta := left_mem_Icc.mpr pitch.span.le
 let d1 := s'.regularSlab b tb

 let pin (x) := d1.genericFiberAt x (s'.end_ x)
 obtain ⟨D, p⟩ := exists_curvePresentation pin d1.upperCompact.compact
 obtain ⟨m', ee, v⟩ := e.exists_genericIsotopy d p (show (W.slice b).support ⊆ U₁∪U₂ from mb ▸ i)
    pin W (congrArg (pullbackMovie · _) mb.symm) q
 obtain ⟨g, R, G⟩ := exists_closedMovieMap ee s'
 let E := m' a
 let F := m' b
 have he : E.toCurve = f a := (v _ ta).1
 have hf : F.toCurve = f b := (v _ tb).1
 have be : E.curve = (W.slice a).curve := ee.curve_eq_slice _ ta
 have bf : F.curve = (W.slice b).curve := ee.curve_eq_slice _ tb
 have du : D.support ⊆ U₁∪U₂ := le_trans ((p.1.trans (congrArg FramedCurve.support mb)).le) i
 rw[←he] at s t; rw[←hf] at σ τ
 have ww : ∀v ∈ U₁, F.toCurve v = ((E.toCurve v).1+c, (E.toCurve v).2+d₁) := by
    intro v y
    rw[hf, idb (Or.inl y), id_eq, he, w _ y];simp
 have zz : ∀v ∈ U₂, F.toCurve v = ((E.toCurve v).1-c, (E.toCurve v).2+d₂) := by
    intro v t
    rw[hf, idb (Or.inr t), id_eq, he, z _ t];simp

 have pos : ∀v ∈ D.support, E.curve.direction (E.toCurve v) = F.curve.direction (F.toCurve v) := by
    intro v y
    have ev : (W.slice a).conormal (f a v) = M.conormal v := by
       rcases du y with n|n
       · exact conormal_pullback_eq _ _ d v ((u₁.eventually_mem n).mono w)
       exact conormal_pullback_eq _ _ d v ((u₂.eventually_mem n).mono z)
    rw [be, bf, he, hf, idb (du y), id_eq]
    simp only [mb, FramedCurve.curve, ev]

 obtain ⟨ae, af, r₁, r₂⟩ := CrossingDiagram.Realization.swapped_translates j k du s t σ τ ww zz pos
 have broad : ClosedReading (W.slice a) (X.cat Y) := ⟨_, _,
     show ∀x ∈ (W.slice a).curve.support, x.1 ∈ Ioo l r from be ▸ ae, V.bottomLeft.append V.bottomRight⟩
 have vast : ClosedReading (W.slice b) (Y.cat X) := ⟨_, _,
     show ∀x ∈ (W.slice b).curve.support, x.1 ∈ Ioo l r from bf ▸ af, V.topLeft.append V.topRight⟩
 exact ⟨g, R.isotopy_invariant h,
    CrossingDiagram.Realization.swapsFactors
     (CrossingDiagram.Realization.correspondence_step (p := ((0 : ℝ), a)) (σ := framedSlices (fun _ : ℝ => W)) ee.start_generic.2
        (show ReadsMovie E.curve l m X from be ▸ V.bottomLeft)
        (fun x => (s'.regularSlab a ta).genericFiberAt x (s'.begin x)))
     (CrossingDiagram.Realization.correspondence_step (p := ((0 : ℝ), a)) (σ := framedSlices (fun _ : ℝ => W)) ee.start_generic.2
        (show ReadsMovie E.curve m r Y from be ▸ V.bottomRight)
        (fun x => (s'.regularSlab a ta).genericFiberAt x (s'.begin x)))
     (CrossingDiagram.Realization.correspondence_step (p := ((0 : ℝ), b)) (σ := framedSlices (fun _ : ℝ => W)) ee.end_generic.2
        (show ReadsMovie F.curve l m Y from bf ▸ V.topLeft)
        (fun x => (s'.regularSlab b tb).genericFiberAt x (s'.end_ x)))
     (CrossingDiagram.Realization.correspondence_step (p := ((0 : ℝ), b)) (σ := framedSlices (fun _ : ℝ => W)) ee.end_generic.2
        (show ReadsMovie F.curve m r X from bf ▸ V.topRight)
        (fun x => (s'.regularSlab b tb).genericFiberAt x (s'.end_ x)))
     (fun x n => Ioo_subset_Icc_self (ae x n))
     (fun x n => Ioo_subset_Icc_self (af x n))
     j k r₁ r₂ g (R.ends.1.trans broad.eq_closedWord.symm) (R.ends.2.trans vast.eq_closedWord.symm) G⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace ConeSwap

variable {l m r a b : ℝ}

lemma constant_cone_slice (α : LocatedLink) (n : 0 < a) :
  constantMovie (α.cone.slice a) = movingLink α.1 (fun _ => a) (fun _ => α.2) := by
 unfold LocatedLink.cone
 rw [(GenericLink.agrees_with_movingLink (M := α.1) n (y := α.2)).ends,
     ←pullback_freezeTime]
 exact freeze_movingLink _ (r := id)
   (Eventually.of_forall fun _ => contDiffAt_id)
   (Eventually.of_forall fun _ => contDiffAt_const) (ne_of_gt n)

def readsCone (α : LocatedLink) (l m a : ℝ) :=
  ReadsMovie (α.cone.slice a).curve l m (closedWord α.1.curve)

lemma readsCone_of (α : LocatedLink) (n : 0 < a) (lm : l < m) (fit : (α.cone.slice a).support ⊆
      openStrip l m) :
    readsCone α l m a := by
 let d := LocatedLink.identity_on_cone α a (a+1) n (lt_add_one _)
 have oh : RegularSlice (fun _ : ℝ => α.cone) 0 a :=
   d.admissible.regularSlab a (left_mem_Icc.mpr d.admissible.span.le)
 let c x (u : ∀v ∈ (α.cone.slice a).support, v.1 ≠ x) : (α.cone.slice a).curve.fiber x=∅:=
     eq_empty_of_forall_notMem fun _ b => (u _ b rfl).elim
 obtain ⟨x, _, g⟩ := oh.locally_coloredSlice (fun _ _ => d.admissible.begin _)
    (sorted_empty (p := 0) (c l fun _ h => (fit h).1.ne.symm))
    (sorted_empty (p := 0) (c m fun _ h => (fit h).2.ne)) lm
    (fun _ => false) (fun _ _ => continuousAt_const)

 have h := g.self_of_nhds.1.read
 have f : ClosedReading (α.cone.slice a) x := ⟨_, _, fun _ y => fit y, h⟩
 rwa [readsCone, ← show x = closedWord α.1.curve from f.eq_closedWord.trans d.ends.1.symm]

lemma pair (α β : LocatedLink)
 (i : α.x ∈ Ioo l m)
 (j : β.x ∈ Ioo m r) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ),
   HorizontalReading (α.cone+β.cone) a l m (closedWord α.1.curve) ∧
   HorizontalReading (α.cone+β.cone) a m r (closedWord β.1.curve) ∧
   RegularSlice (fun _ : ℝ => α.cone+β.cone) 0 a ∧
   (α.cone+β.cone).genericSlice a := by
 obtain ⟨t, g, u⟩ :=
   ((LocatedLink.identity_on_cones [α, β] (by simpa using (show α.before β from i.2.trans j.1))).and
       self_mem_nhdsWithin).exists
 filter_upwards [(α.1.locally_contained (continuousAt_fst (Ioo_mem_nhds i.1 i.2))).filter_mono
     nhdsWithin_le_nhds,
     (β.1.locally_contained (continuousAt_fst (Ioo_mem_nhds j.1 j.2))).filter_mono nhdsWithin_le_nhds,
     Ioo_mem_nhdsGT (show 0 < t from u)] with a y z n

 have Y : (α.cone.slice a).support ⊆ openStrip l m := by
   intro x h;obtain ⟨_, v, e, w⟩ := GenericLink.shell h;exact y ⟨_, e, w.symm⟩
 have Z : (β.cone.slice a).support ⊆ openStrip m r := by
   intro x h;obtain ⟨_, v, e, w⟩ := GenericLink.shell h;exact z ⟨_, e, w.symm⟩
 have x : AdmissibleMovie (α.cone+β.cone) a t := by
    simpa [LocatedLink.cones] using (g a t n.1 n.2 le_rfl).admissible
 refine ⟨OrientedCurve.scan_congr (readsCone_of _ n.1 (i.1.trans i.2) Y) ?_,
     OrientedCurve.scan_congr (readsCone_of _ n.1 (j.1.trans j.2) Z) ?_,
     x.regularSlab _ (left_mem_Icc.mpr x.span.le), x.begin⟩

 · intro c e
   apply FramedCurve.AgreeOnFiber.view
   have h(y : TransversePlane) : (a, c, y) ∉ β.cone.support := fun u => e.2.not_gt (Z u).1
   exact ⟨by ext; exact (or_iff_left (h _)).symm,
      fun x _ => congrArg (ContinuousLinearMap.comp · _)
        (((GenericLink.zeroOffSupport_cone β.1 β.2 (a, c, x) (h x)).symm ▸ add_zero _).symm)⟩
 intro c e
 apply FramedCurve.AgreeOnFiber.view
 have h(y : TransversePlane) : (a, c, y) ∉ α.cone.support := fun u => e.1.not_gt (Y u).2
 exact ⟨by ext; exact (or_iff_right (h _)).symm,
     fun x _ => congrArg (ContinuousLinearMap.comp · _)
        (((GenericLink.zeroOffSupport_cone α.1 α.2 (a, c, x) (h x)).symm ▸ zero_add _).symm)⟩

def swapPath(p : ℝ) (i : Fin 2) : Space := if i = 0 then (2*p, (0, 0)) else (2-2*p, (2, 0))

lemma movingFrames : MovingFrames (swapPath 0) (swapPath 1) (fun _ _ => 1) swapPath := by
 refine ⟨by simp,by simp,fun _ _=>Function.injective_id,fun _ _=>rfl,fun _=>contDiff_const,
     ?_, ?_⟩
 · intro i; fin_cases i <;> simp [swapPath] <;> fun_prop
 intro p _ i j h;fin_cases i<;>fin_cases j<;>norm_num [swapPath, projectXY] at *

def leftLink (x : GenericLink) (p : ℝ) : LocatedLink := (x, swapPath p 0)

def rightLink (y : GenericLink) (p : ℝ) : LocatedLink := (y, swapPath p 1)

def pairOfCones (x y : GenericLink) (p : ℝ) : FramedSurface :=
  (leftLink x p).cone+(rightLink y p).cone

def orderedLabels(x y : GenericLink) (p : Fin 2) : GenericLink := if p = 0 then x else y

variable (x y : GenericLink)

lemma constant_pair_slice (s p) (n : 0 < s) :
  constantMovie ((pairOfCones x y p).slice s) = scaledLinks (orderedLabels x y) s
    (fun _ => swapPath p) := by
 rw [pairOfCones, ←pullback_freezeTime, FramedSurface.pullback_add, pullback_freezeTime,
     pullback_freezeTime, constant_cone_slice _ n, constant_cone_slice _ n]
 simp [leftLink, rightLink, scaledLinks, Fin.sum_univ_two, orderedLabels]

lemma scaled_slice (g : ℝ→ℝ) (e : ContDiff ℝ ∞ g) (r s : ℝ) (n : 0 < r) :
 (scaledLinks (orderedLabels x y) r (swapPath ∘ g)).slice s = (pairOfCones x y (g s)).slice r := by
  rw [←slice_constantMovie ((scaledLinks ..).slice s) 0, ←slice_constantMovie
      ((pairOfCones ..).slice r) 0, constant_pair_slice _ _ _ _ n, ←pullback_freezeTime]
  unfold scaledLinks
  rw [FramedSurface.pullback_sum]
  apply congrArg (FramedSurface.slice · 0)
  refine Finset.sum_congr rfl fun i _ => freeze_movingLink _ (r := fun _ => r)
      (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ => ((movingFrames.smooth_center i).comp e).contDiffAt) (ne_of_gt n)

lemma ProjectionPreserving.shrink {f : ℝ→Space→Space} {S T : Set Space}
    (h : Projection.ProjectionPreserving f T a b) (o : IsOpen S) (i : S ⊆ T) :
   Projection.ProjectionPreserving f S a b := ⟨o, fun _ _ u v => h.ties _ _ (i u) (i v),
       fun _ _ u v => h.same _ _ (i u) (i v), fun _ u => h.preserves_orientation _ (i u)⟩

/- Fixed-locus 2-center motion. -/
variable {T : Fin 2→Set Space} {f : ℝ→Space→Space}

abbrev SwapIsotopy(f : ℝ→Space→Space) (T : Fin 2→Set Space) : Prop :=
  MovingFrames.ExtendsFrames (swapPath 0) (swapPath 1) (fun _ _ => 1) swapPath f T

def swapMovie (x y : GenericLink) (k : SwapIsotopy f T) (c a : ℝ) : FramedSurface :=
 pullbackMovie ((pairOfCones x y 0).slice a) (Function.uncurry (k.inversePath c 1))

open CompactIsotopy

theorem exists_swap_map (k : SwapIsotopy f T) {c : ℝ} (n : 0 < c) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃i, ClosedMovieMap (swapMovie x y k c a) a c i ∧
    SwapsFactors (closedWord y.curve) (closedWord x.curve) i := by

 let m := fun t => 1*smoothCutoff c t
 let g := f ∘ m
 have d : DiffeomorphismFamily g := k.pull (smooth_timeCutoff _)
 let U := T 1 ∩ openStrip 1 3
 let Y := T 0 ∩ openStrip (-1) 1

 let u : IsOpen U := (k.isOpen _).inter (isOpen_Ioo.preimage continuous_fst)
 let w : IsOpen Y := (k.isOpen _).inter (isOpen_Ioo.preimage continuous_fst)
 have inn : swapPath 0 0 ∈ Y := ⟨k.center_mem 0, by norm_num[swapPath, openStrip]⟩
 have inn' : swapPath 0 1 ∈ U := ⟨k.center_mem 1, by norm_num[swapPath, openStrip]⟩

 have lf:(leftLink x 0).x∈Ioo (-1) 1:=by norm_num [leftLink,LocatedLink.x,swapPath]
 have rf:(rightLink y 0).x∈Ioo 1 3:=by norm_num [rightLink,LocatedLink.x,swapPath]
 have lt:(leftLink x 1).x∈Ioo 1 3:=by norm_num [leftLink,LocatedLink.x,swapPath]
 have rt:(rightLink y 1).x∈Ioo (-1) 1:=by norm_num [rightLink,LocatedLink.x,swapPath]

 filter_upwards [
    (x.locally_contained (w.mem_nhds inn)).filter_mono nhdsWithin_le_nhds,
    (y.locally_contained (u.mem_nhds inn')).filter_mono nhdsWithin_le_nhds,
    scaledLinks.eventually_agree_pullback (L := orderedLabels x y) k,
    pair _ _ lf rf,pair _ _ rt lt,Ioo_mem_nhdsGT (show 0<c/4 by linarith)]
    with a A B v be ed r
 have ma:m a=1:=by rw[show m a=_ from one_mul _,smoothCutoff_eq_one n (by rw[abs_of_pos r.1];exact r.2.le)]
 have mb:m c=0:=by simp [m,smoothCutoff_eq_zero n (show c/2≤|c| by rw[abs_of_pos n];linarith)]
 let L := (pairOfCones x y 0).slice a

 let W := pullbackMovie L (Function.uncurry d.inv)
 have e₁ : W.slice a = (pairOfCones x y 1).slice a := by
    unfold W L
    rw [←pullback_constant_family d.back, constant_pair_slice _ _ _ _ r.1,
        (v m (smooth_timeCutoff _) (timeCutoff_mem _) a).ends, scaled_slice _ _ m (smooth_timeCutoff _) _ _ r.1, ma]
 have e₂ : W.slice c = (pairOfCones x y 0).slice a := by
    unfold W L
    rw [←pullback_constant_family d.back, constant_pair_slice _ _ _ _ r.1,
        (v m (smooth_timeCutoff _) (timeCutoff_mem _) c).ends, scaled_slice _ _ m (smooth_timeCutoff _) _ _ r.1, mb]
 rw [add_comm] at ed
 have sharp : SwapReadings (-1) 1 3 (closedWord y.curve) (closedWord x.curve) W a c :=
   ⟨show ReadsMovie (W.slice a).curve _ _ _ from e₁.symm ▸ ed.1,
    show ReadsMovie (W.slice a).curve _ _ _ from e₁.symm ▸ ed.2.1,
    show ReadsMovie (W.slice c).curve _ _ _ from e₂.symm ▸ be.1,
    show ReadsMovie (W.slice c).curve _ _ _ from e₂.symm ▸ be.2.1⟩

 have reg : L.regular := regular_of_slice (σ := fun _ : ℝ => pairOfCones x y 0) be.2.2.1 be.2.2.2
 have Blank : L.ZeroOffSupport :=
   FramedSurface.ZeroOffSupport.framedCurve ((GenericLink.zeroOffSupport_cone _ _).add
       (GenericLink.zeroOffSupport_cone _ _)) _
 have still : AdmissibleMovie W a c :=
   ⟨fun _ _ => regular_pullbackMovie reg d.back _, (r.2.trans (by linarith)),
     show (W.slice a).generic from e₁.symm ▸ ed.2.2.2, show (W.slice c).generic from e₂.symm ▸ be.2.2.2⟩

 have ua(v)(e : v ∈ U) : g a v = v+((-2 : ℝ), -(0 : TransversePlane)) := by
    unfold g; rw [Function.comp_apply, ma, k.agreesOn _ _ one_mem_unitSegment e.1]
    norm_num [MovingFrames.motion, swapPath]
    ext <;> simp
    ring
 have ya(v)(e : v ∈ Y) : g a v = v+((2 : ℝ), -(0 : TransversePlane)) := by
    unfold g; rw [Function.comp_apply, ma, k.agreesOn _ _ one_mem_unitSegment e.1]
    norm_num [MovingFrames.motion, swapPath]
    ext <;> simp
 have ec:g c=id:= by unfold g;rw [Function.comp_apply,mb,k.start]

 refine exists_swapMap d (ProjectionPreserving.shrink (k.projectionPreserving.reparam _ _ m
       (fun t _ => timeCutoff_mem c t))
    (u.union w)
    (fun v t => t.elim (fun e => mem_iUnion.mpr ⟨1, e.1⟩) (fun e => mem_iUnion.mpr ⟨0, e.1⟩)))
    u w ?_ ?_ ?_ ?_ (show ∀v ∈ U, g a v = v+((-(2 : ℝ)), -(0 : TransversePlane)) from ua) ya (by rw[ec];exact eqOn_refl ..)
    (show -1+(2 : ℝ) = 1 by norm_num) (by norm_num) L Blank ?_ reg still sharp

 · intro v h; rw[ua _ h]
   have z : v.1 ∈ Ioo 1 3 := h.2
   simp only [openStrip, mem_ofPred_eq, Prod.fst_add, mem_Ioo]
   constructor<;>linarith[z.1, z.2]
 · intro v h;rw [ya _ h]
   have z : v.1 ∈ Ioo (-1) 1 := h.2
   simp only [openStrip, mem_ofPred_eq, Prod.fst_add, mem_Ioo]
   constructor<;>linarith[z.1, z.2]
 · rw[ec]; exact fun _ h => h.2
 · rw[ec]; exact fun _ h => h.2
 intro v h
 rcases h with h|h
 · obtain ⟨_, t, z, w⟩ := GenericLink.shell h
   exact Or.inr (A ⟨_, z, w.symm⟩)
 obtain ⟨_, t, z, w⟩ := GenericLink.shell h
 exact Or.inl (B ⟨_, z, w.symm⟩)

end ConeSwap

end

end OAI.Geometry.Skein.Projection
