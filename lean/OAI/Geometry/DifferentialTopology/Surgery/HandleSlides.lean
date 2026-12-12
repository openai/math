import OAI.Geometry.DifferentialTopology.Surgery.SphereRecognition

/-!
Construct a slide isotopy in a local crossing chart. Sliding a framed attachment over another adds
the corresponding core classes.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

abbrev SlideNormal := Euclidean 2 × Euclidean 1

abbrev SlideModel := ℝ × SlideNormal

def normalSplit : (ℝ × Euclidean 1) ≃L[ℝ] Euclidean 2 := ContinuousLinearEquiv.ofFinrankEq (by simp)

def sourceSlideModel (z : SlideModel) : AttachingModel 3 2 :=
    ((sphereSplit 2).invStereo z.2.1, normalSplit (z.1, z.2.2))

lemma regularAt_sourceSlideModel : DifferentialTopology.RegularAt sourceSlideModel (0, 0) := by
 have d : SmoothInverseAt (fun z : SlideModel => (z.2.1, z.1, z.2.2))
    (fun z => (z.2.1, z.1, z.2.2)) (0, 0) :=
  ⟨⟨by fun_prop, by fun_prop, EventuallyEq.rfl⟩, EventuallyEq.rfl⟩
 exact d.regularAt.compWith ((OrthogonalSplit.smoothInverseAt_invStereo
       (sphereSplit 2) _).regularAt.prodMap (RegularAt.lin normalSplit _))

def targetCenter : Euclidean 3 := (2 : ℝ) • north.val

@[simp] lemma diskCap_norm : ‖targetCenter‖ = 2 := by
  rw [targetCenter, norm_smul, UnitSphere.unit];norm_num

def targetSlideModel (z : SlideModel) : AttachingModel 2 3 :=
    ((sphereSplit 1).invStereo z.2.2, ofPolar ((sphereSplit 2).invStereo z.2.1, z.1+1) -
        targetCenter)

lemma regularAt_targetSlideModel : DifferentialTopology.RegularAt targetSlideModel (1, 0) := by
 have u : SmoothInverseAt (fun z : SlideModel => (z.2.2, z.2.1, z.1+1))
    (fun z => (z.2.2-1, z.2.1, z.1)) (1, 0) := by
   refine ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall ?_⟩, Eventually.of_forall ?_⟩ <;>
     simp
 have v :
     DifferentialTopology.RegularAt (fun z : Euclidean 3 => z - targetCenter)
       (ofPolar ((sphereSplit 2).invStereo 0, 1+1)) := by
   have d :
       SmoothInverseAt (fun z => z-targetCenter) (fun z => z+targetCenter)
         (ofPolar ((sphereSplit 2).invStereo 0, 1+1)) :=
      ⟨⟨by fun_prop, by fun_prop, Eventually.of_forall (by simp)⟩, Eventually.of_forall (by simp)⟩
   exact d.regularAt
 exact u.regularAt.compWith (((sphereSplit 1).smoothInverseAt_invStereo _).regularAt.prodMap
     (((((sphereSplit 2).smoothInverseAt_invStereo _).regularAt.prodMap
            (SmoothInverseAt.id _).regularAt).compWith (regularAt_ofPolar (q:=((sphereSplit 2).invStereo 0,1+1)) (by norm_num))).compWith v))

lemma sourceSlideModel_axis (u : Euclidean 2) :
   sourceSlideModel (0,u,0) = ((sphereSplit 2).invStereo u,0):=by simp [sourceSlideModel,←Prod.mk_zero_zero]

@[simp] lemma sourceSlideModel_zero : sourceSlideModel (0, 0) = (north, 0) := by
 show sourceSlideModel (0, 0, 0) = _; rw [sourceSlideModel_axis, (sphereSplit 2).zero_invStereo]

lemma sourceSlideModel_at_core (z : SlideModel) (e : (sourceSlideModel z).2 = 0) :
    z.1 = 0 ∧ z.2.2 = 0 :=
 Prod.mk.inj (show (z.1, z.2.2) = 0 from normalSplit.injective
     (e.trans (map_zero normalSplit).symm))

def slidePole := (sphereSplit 1).pole

@[simp] lemma targetSlideModel_one : targetSlideModel (1, 0) = (slidePole, 0) := by
 simp [targetSlideModel, ofPolar, targetCenter, slidePole, north];norm_num

lemma detour_meets_axis : ∀ᶠz in 𝓝 ((1, 0) : SlideModel),
   (targetSlideModel z).2 = 0 → z.1 = 1 ∧ z.2.1 = 0 := by
 filter_upwards [(continuous_fst).tendsto ((1, 0) : SlideModel)
                  (Ioi_mem_nhds (show 0<(1:ℝ) by norm_num))] with z (w:0<z.1) e
 have p := sub_eq_zero.mp e
 have l := Prod.mk.inj ((injectiveRegularOn_ofPolar (Euclidean 3)).inj
     (by show 0 < z.1+1; positivity)
     (show (north, (2 : ℝ)) ∈ _ from by show 0 < (2 : ℝ);positivity)
     p)
 exact ⟨by linarith [l.2],
   ((sphereSplit 2).injectiveRegularOn_invStereo.inj trivial trivial (l.1.trans (sphereSplit 2).zero_invStereo.symm))⟩

lemma exists_orientation_reversing_block
 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] :
 ∃ M : E×F →L[ℝ] E×F, M.det < 0 ∧
   ∀ N ∈ ({1, M} : Set _), (∀z : E×F, (N z).1 = z.1) ∧ ∀x : E, N (x, 0) = (x, 0) := by
 obtain ⟨p, h⟩ := exists_isometry_det_neg (E := F)
 let P : F→L[ℝ] F := p.toContinuousLinearEquiv
 have b:P.det<0:=by exact_mod_cast h
 let i : E→L[ℝ] E := 1
 refine ⟨i.prodMap P, ?_, ?_⟩
 · have w := detSign_prod (invertible_one E) (invertible_det.2 b.ne)
   rw[detSign_one, detSign_minus b, one_mul] at w
   by_contra! y
   rw[detSign_pos y] at w
   norm_num at w
 · rintro _ (rfl|rfl)
   · exact ⟨fun _ => rfl, fun _ => rfl⟩
   exact ⟨fun _ => rfl, fun _ => Prod.ext rfl (map_zero P)⟩

variable {I J : Type} [Finite I] [Finite J]
  {l : EquidimensionalMaps I 2 3 Y}{p : SphereFrames J Y}
  {i : I}{j : J}

variable {g : SlideModel→Y} {z : SlideModel}

structure AvoidsCores (p : SphereFrames J Y) (l : EquidimensionalMaps I 2 3 Y) (j : J)
    (g : SlideModel→Y) (z : SlideModel) :
    Prop where
   meets_source : ∀k x, g z = coreMap p k x → k = j ∧ z.1 = 0 ∧ z.2.2 = 0 ∧ x = (sphereSplit 2).invStereo z.2.1
   meets_target : g z ∈ cores l → z.1 = 1 ∧ z.2.1 = 0

omit [TopologicalSpace Y][SmoothRetract Y][Finite I][Finite J] in
lemma AvoidsCores.unitCircle (v : AvoidsCores p l j g z) (e : g z ∈ cores p) : z.1 = 0 := by
 obtain ⟨k, x, w⟩ := mem_iUnion.1 e
 exact (v.meets_source _ _ w.symm).2.1

def slideSource (p : SphereFrames J Y) (j : J) := p j ∘ sourceSlideModel

def slideTarget (l : EquidimensionalMaps I 2 3 Y) (i : I) := l i ∘ targetSlideModel

omit [Finite J] in lemma FramedAttachment.regular_slideSource (a:FramedAttachment p)(j:J):
    DifferentialTopology.RegularAt (slideSource p j) (0, 0) := regularAt_sourceSlideModel.compWith (a.regularAt _ _ (by simp))
omit [Finite I] in lemma FramedAttachment.regular_slideTarget (b:FramedAttachment l)(i:I):
    DifferentialTopology.RegularAt (slideTarget l i) (1, 0) := regularAt_targetSlideModel.compWith (b.regularAt _ _ (by simp))

omit [Finite J] in
lemma local_shift_zero (a : FramedAttachment p) (b : FramedAttachment l)
    (d : Disjoint (cores p) (cores l)) (j : J) :
    ∀ᶠz in 𝓝 (0, 0), AvoidsCores p l j (slideSource p j) z := by
 have r : slideSource p j (0, 0) ∈ coreExterior l :=
   (disjoint_left.1 d) (by rw[slideSource, comp_apply, sourceSlideModel_zero];exact coreMap_mem ..)
 filter_upwards [(a.regular_slideSource j).smoothAt.cont.eventually
     (b.isOpen_coreExterior.eventually_mem r),
    ((regularAt_sourceSlideModel.smoothAt.cont |>.snd).norm).eventually
    (eventually_le_nhds (show ‖(sourceSlideModel (0,0)).2‖ < 1 by simp))]
   with z hz w
 refine ⟨?_, fun i => (hz i).elim⟩
 intro k x e
 have e' : p j (sourceSlideModel z) = p k (x, 0) := e
 have i := a.index_eq (z := sourceSlideModel z) (w := (x, 0)) w (by simp) e'
 subst k
 have m := Prod.mk.inj (a.coords_eq (z := sourceSlideModel z) (w := (x, 0)) w (by simp) e')
 exact ⟨rfl, (sourceSlideModel_at_core _ m.2).1, (sourceSlideModel_at_core _ m.2).2, m.1.symm⟩

omit [Finite I] in
lemma local_shift_one (a : FramedAttachment p) (b : FramedAttachment l)
    (d : Disjoint (cores p) (cores l)) (j : J) (i : I) :
   ∀ᶠz in 𝓝 (1, 0), AvoidsCores p l j (slideTarget l i) z := by
 have r : slideTarget l i (1, 0) ∈ coreExterior p :=
    (disjoint_right.1 d) (by rw[slideTarget, comp_apply, targetSlideModel_one];exact coreMap_mem ..)
 filter_upwards [(b.regular_slideTarget i).smoothAt.cont.eventually
     (a.isOpen_coreExterior.eventually_mem r),
     regularAt_targetSlideModel.smoothAt.cont.snd.norm.eventually
       (eventually_le_nhds (show ‖(targetSlideModel (1,0)).2‖ < 1 by simp)), detour_meets_axis]
   with z hz w m
 exact ⟨fun k x e => (hz (e.symm ▸ coreMap_mem p k x)).elim, fun u => m ((b.mem_cores_iff w).1 u)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

variable {I J : Type} [Finite I] [Finite J]
  {l : EquidimensionalMaps I 2 3 Y}{p : SphereFrames J Y}
  {i : I}{j : J}

abbrev arcMap (g : SlideModel→Y) := fun t : ℝ => g (t, 0)

variable [CompactSpace Y]

omit [CompactSpace Y] in
lemma exists_arc_through_cores (a : FramedAttachment p) (b : FramedAttachment l) (i : I) (j : J)
    (d : Disjoint (cores p) (cores l))(w : ExtendsSpheres Y 1)(s : HasDimension Y 4) :
    ∃ f, InjectiveImmersionOn f timeInterval ∧ ThickeningAt (slideSource p j) f 0 ∧
      ThickeningAt (slideTarget l i) f 1 ∧
         ∀t ∈ timeInterval, MeetsOnlyAtEndpoints f (cores p∪cores l) t := by
 let r : ThickeningAt (slideSource p j) (arcMap (slideSource p j)) 0 :=
   ⟨a.regular_slideSource j, EventuallyEq.rfl⟩
 let t : ThickeningAt (slideTarget l i) (arcMap (slideTarget l i)) 1 :=
   ⟨b.regular_slideTarget i, EventuallyEq.rfl⟩
 obtain ⟨g, m, hp, hl⟩ :=
   exists_path_with_germs r.immersionAt.smoothAt t.immersionAt.smoothAt w.joined
 have z:=r.first hp.symm
 have u:=t.first hl.symm
 have e : g 0 ≠ g 1 := by
   rw[←z.apply_zero, ←u.apply_zero, slideSource, slideTarget, comp_apply, comp_apply,
       sourceSlideModel_zero, targetSlideModel_one]
   exact fun v => disjoint_left.1 d (coreMap_mem p j north) (v.symm ▸ coreMap_mem l i slidePole)
 let F : ℝ→SlideModel := fun t => (t, 0)
 have cf:Continuous F:=by fun_prop
 let R := cores p∪cores l
 have l1 : ∀ᶠx in 𝓝 0, MeetsOnlyAtEndpoints g R x := by
   filter_upwards [cf.continuousAt.eventually (local_shift_zero a b d j), hp] with x y hx q
   rw[hx] at q
   exact q.elim (fun m => .inl (y.unitCircle m)) (fun m => .inr (y.meets_target m).1)
 have l2 : ∀ᶠx in 𝓝 1, MeetsOnlyAtEndpoints g R x := by
   filter_upwards [(cf.continuousAt (x := 1)).eventually (local_shift_one a b d j i),
       hl] with x y hx q
   rw[hx] at q
   exact q.elim (fun m => .inl (y.unitCircle m)) (fun m => .inr (y.meets_target m).1)
 obtain ⟨f, t, h, k, r⟩ := (arc_position m z.immersionAt u.immersionAt e s (by decide)
     (a.smoothDimLE.union (b.smoothDimLE.mono (by decide))) (by decide) l1 l2).exists
 exact ⟨_,t,z.first h.symm,u.first k.symm,r⟩

variable {A : Set ℝ} {W : Set SlideNormal} {g : SlideModel→Y}

structure SlideChart (p : SphereFrames J Y) (l : EquidimensionalMaps I 2 3 Y) (j : J) (i : I)
    (g : SlideModel→Y)
     (A : Set ℝ)(W : Set SlideNormal) : Prop where
   isOpen_time : IsOpen A
   preconnected : IsPreconnected A
   isOpen_space : IsOpen W
   contains_time : timeInterval ⊆ A
   zero_mem : 0 ∈ W
   regular : InjectiveRegularOn g (A×ˢW)
   avoids_cores : ∀z ∈ A×ˢW, AvoidsCores p l j g z
   source_eq : g=ᶠ[𝓝 (0, 0)] slideSource p j
   target_eq : ∀ᶠz in 𝓝 (1, 0), z.2.2 = 0 → g z = slideTarget l i z

omit [CompactSpace Y] in
lemma unitCircle_slideChart (a : FramedAttachment p) (b : FramedAttachment l) (i : I) (j : J)
    (d : Disjoint (cores p) (cores l))(w : ExtendsSpheres Y 1)(s : HasDimension Y 4) :
    ∃ g A W, SlideChart p l j i g A W := by
 obtain ⟨f, t, r, h, v⟩ := exists_arc_through_cores a b i j d w s
 obtain ⟨M, m, u⟩ := exists_orientation_reversing_block (E := Euclidean 2) (F := Euclidean 1)
 obtain ⟨N, y, g, k, e1, e2⟩ := t.interpolate_thickenings (by convert s; simp) r h m
 have q:{z | AvoidsCores p l j g z}∈𝓝ˢ (timeInterval×ˢ{0}):=by
    rw[mem_nhdsSet_iff_forall]
    rintro ⟨x, _⟩ ⟨n, rfl⟩
    by_cases O : x = 0
    · subst x
      filter_upwards [local_shift_zero a b d j, e1] with z o e
      exact ⟨fun r t w => o.meets_source r t (e.symm.trans w), fun w => o.meets_target (e ▸ w)⟩
    have l1 : g (x, 0) ∈ coreExterior p := by
      rw[(k _ n).apply_zero]
      intro t
      have v' : x = 1 := (v x n (.inl t)).resolve_left O
      subst x
      rw[←h.apply_zero, slideTarget, comp_apply, targetSlideModel_one] at t
      exact disjoint_left.1 d t (coreMap_mem l i _)
    by_cases P : x = 1
    · subst x
      let H : SlideModel→SlideModel := fun z => (z.1, N z.2)
      let y1:Continuous H:=by fun_prop
      let y2 : H (1, 0) = (1, 0) := Prod.ext rfl (map_zero N)
      have y3 := y1.tendsto (1, 0)
      rw[y2] at y3
      filter_upwards [(k _ n).regularAt.smoothAt.cont (a.isOpen_coreExterior.mem_nhds l1),
         y3 (local_shift_one a b d j i), e2]
        with z hp hg he
      refine ⟨fun r t w => (hp (w.symm ▸ coreMap_mem p r t)).elim, ?_⟩
      intro V
      have y4 := hg.meets_target (by rw[he] at V;exact V)
      exact ⟨y4.1, ((u N y).1 z.2).symm.trans y4.2⟩
    · have l2 : g (x, 0) ∈ coreExterior l := by
        rw[(k _ n).apply_zero]; exact fun t => (v _ n (.inr t)).elim O P
      filter_upwards [(k _ n).regularAt.smoothAt.cont (a.isOpen_coreExterior.mem_nhds l1),
         (k _ n).regularAt.smoothAt.cont (b.isOpen_coreExterior.mem_nhds l2)]
         with z hp hl
      exact ⟨fun r t w => (hp (w.symm ▸ coreMap_mem p r t)).elim, fun m => (hl m).elim⟩
 obtain ⟨A, W, t, u', v, c, o, l', r⟩ :=
   exists_tubular_box (thickeningAt_injectiveRegularOn k t.inj) q
 refine ⟨g, A, W, t, u', v, c, o, l', fun _ j => r j, e1, ?_⟩
 filter_upwards [e2] with z e h
 rw[e, reframe]
 exact congrArg _ (Prod.ext rfl (show N z.2 = z.2 by rw[←Prod.mk.eta (p := z.2), h];apply (u _ y).2))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

variable {I J : Type} [Finite I] [Finite J]
  {l : EquidimensionalMaps I 2 3 Y}{p : SphereFrames J Y}
  {i : I}{j : J}

variable {A : Set ℝ} {W : Set SlideNormal} {g : SlideModel→Y}

variable {T : ℝ} {b : SlideNormal→ℝ} {u : ℝ×Y→Y} {e : Y≃ₜ Y}

section
omit [Finite I] [Finite J]
structure SlideMotion (A : Set ℝ) (W : Set SlideNormal) (g : SlideModel→Y) (T : ℝ)
    (b : SlideNormal→ℝ)
   (u : ℝ×Y→Y)(e : Y≃ₜY) : Prop where
 one_lt : 1 < T
 cutoff_one : b=ᶠ[𝓝 0] fun _ => 1
 continuousOn : ContinuousOn u (Icc 0 T ×ˢuniv)
 isotopic : AmbientIsotopic e (g '' (A×ˢW))
 initial : ∀y, u (0, y) = y
 final_eq : ∀y, u (T, y) = e y
 fixed_off : ∀s ∈ Icc 0 T, ∀y, y ∉ g '' (A×ˢW) → u (s, y) = y
 displaces : ∀s ∈ Icc 0 T, ∀ c ∈ W,
       s*b c ∈ A ∧ u (s, g (0, c)) = g (s*b c, c)

lemma SlideChart.slideMotion (a : SlideChart p l j i g A W) :
    ∃ T b u e, SlideMotion A W g T b u e := by
 obtain ⟨_, T, _, w, d⟩ :=
   interval_nhds (a.isOpen_time.eventually_mem (a.contains_time one_mem_timeInterval))
 have X : T ∈ A := d _ ⟨by linarith, le_rfl⟩
 have t:0<T:=by linarith
 obtain ⟨b, m, r, h⟩ := exists_smoothCutoff (p := fun x => x ∈ W) isCompact_singleton
      (by rintro _ (rfl : _ = (0 : SlideNormal));exact a.isOpen_space.eventually_mem a.zero_mem)
 obtain ⟨v, K, k, o, q, V, _⟩ :=
   lift_isotopy_prod a.isOpen_time a.preconnected (a.contains_time zero_mem_timeInterval) X m h
 obtain ⟨f, f1, f2, f3, f4⟩ := q.transfer a.regular (a.isOpen_time.prod a.isOpen_space) k o
 obtain ⟨e, d, z⟩ := f2 1 one_mem_timeInterval

 let F : ℝ×Y→ℝ×Y := fun p => (p.1/T, p.2)
 have c:Continuous F:=by fun_prop
 have r'(s : ℝ) (n : s ∈ Icc 0 T) : s/T ∈ timeInterval := ⟨by have := n.1;positivity, (div_le_one t).mpr n.2⟩
 rw [nhdsSet_singleton] at r
 refine ⟨T, b, f ∘ F, e, w, r, f1.comp c.continuousOn (fun _ j => ⟨r' _ j.1, trivial⟩), d, ?_,
      by simp [F, z,div_self t.ne'],fun _ n=>f4 _ (r' _ n),?_⟩
 · intro y
   simp only [comp_apply, F, zero_div]
   by_cases i : y ∈ g '' (A×ˢW)
   · obtain ⟨x, j, rfl⟩ := i
     rw [f3 _ zero_mem_timeInterval _ j, q.eq_id_zero]
   exact f4 _ zero_mem_timeInterval _ i
 intro s n c j
 have g' := m.range_subset c
 exact ⟨a.preconnected.ordConnected.out (a.contains_time zero_mem_timeInterval) X
     ⟨mul_nonneg n.1 g'.1,
      (mul_le_of_le_one_right n.1 g'.2).trans n.2⟩,
    by
      simp only [comp_apply, F]
      rw [f3 _ (r' _ n) _ ⟨a.contains_time zero_mem_timeInterval, j⟩, V]
      congr 2
      field_simp
      ring⟩

lemma SlideMotion.elsewhere
 (q : SlideChart p l j i g A W)
 (m : SlideMotion A W g T b u e)
 {j' : J}(ne : j' ≠ j) :
 ⇑e ∘ coreMap p j' = coreMap p j' := by
 ext x
 show e _ = _
 rw [←m.final_eq]
 exact m.fixed_off _ ⟨by linarith [m.one_lt], le_rfl⟩ _
   (by rintro ⟨y,v,w⟩
       exact ne ((q.avoids_cores _ v).meets_source _ _ w).1)

lemma SlideMotion.only
 (q : SlideChart p l j i g A W)
 (m : SlideMotion A W g T b u e)
 (d : Disjoint (cores p) (cores l))
 (s : ℝ)(h : s ∈ Icc 0 T)
 (x : Sphere₂)
 (k : u (s, coreMap p j x) ∈ cores l) :
 s = 1 ∧ x = north := by
 by_cases y : coreMap p j x ∈ g '' (A×ˢW)
 swap
 · rw[m.fixed_off _ h _ y] at k
   exact (disjoint_left.1 d (coreMap_mem p j x) k).elim
 obtain ⟨⟨t, c, v⟩, w, p'⟩ := y
 obtain ⟨-, (rfl : t = 0), (rfl : v = 0), r⟩ := (q.avoids_cores _ w).meets_source _ _ p'
 have l1 := m.displaces _ h _ w.2
 rw [←p', l1.2] at k
 obtain ⟨l2, l3⟩ := (q.avoids_cores (s*b (c, 0), c, 0) ⟨l1.1, w.2⟩).meets_target k
 obtain rfl : c = 0 := l3
 rw [show b (0, 0) = 1 from m.cutoff_one.eq_of_nhds, mul_one] at l2
 exact ⟨l2, r.trans (sphereSplit 2).zero_invStereo⟩

lemma SlideMotion.clear (q : SlideChart p l j i g A W) (m : SlideMotion A W g T b u e)
 (d : Disjoint (cores p) (cores l)) :
 Disjoint (⇑e '' cores p) (cores l) := by
  rw[disjoint_left]
  rintro _ ⟨x, v, rfl⟩ y
  obtain ⟨j', a, rfl⟩ := mem_iUnion.1 v
  by_cases z : j' = j
  · subst j'
    rw[←m.final_eq] at y
    linarith [(m.only q d T ⟨by linarith [m.one_lt], le_rfl⟩ _ y).1, m.one_lt]
  rw[show e (coreMap p j' a) = coreMap p j' a from congrFun (m.elsewhere q z) a] at y
  exact disjoint_left.1 d v y

def embedDiskCap (z : Euclidean 2 × ℝ) := ofPolar ((sphereSplit 2).invStereo z.1, z.2)

lemma SlideMotion.germ (q : SlideChart p l j i g A W)
    (m : SlideMotion A W g T b u e) :
    ∀ᶠz in 𝓝 targetCenter, u (‖z‖-1, coreMap p j (direction z)) =
      l i (slidePole, z-targetCenter) := by
 have v := m.one_lt
 change ∀ᶠz in 𝓝 targetCenter, _
 have h : DifferentialTopology.RegularAt embedDiskCap (0, 2) :=
    ((OrthogonalSplit.smoothInverseAt_invStereo (sphereSplit 2) _).regularAt.prodMap (SmoothInverseAt.id _).regularAt).compWith (regularAt_ofPolar (by norm_num))
 have r : ∀ᶠ z in 𝓝 ((0, 2) : Euclidean 2 × ℝ),
   u (‖embedDiskCap z‖-1, coreMap p j (direction (embedDiskCap z))) = l i (slidePole, embedDiskCap z-targetCenter) := by
   let F : Euclidean 2 × ℝ→SlideNormal := fun z => (z.1, 0)
   let G : Euclidean 2 × ℝ→ℝ := fun z => z.2-1
   have x1 : Tendsto F (𝓝 (0, 2)) (𝓝 0) := (show Continuous F by fun_prop).tendsto _
   have x2 : Tendsto G (𝓝 (0, 2)) (𝓝 1) := by
     rw [←show G (0, 2) = 1 by simp[G];norm_num]
     exact (show Continuous G by fun_prop).tendsto _
   filter_upwards [x1 (q.isOpen_space.mem_nhds q.zero_mem), x2 (Icc_mem_nhds zero_lt_one v),
     x1.eventually m.cutoff_one, (tendsto_const_nhds.prodMk_nhds x1).eventually q.source_eq,
      (x2.prodMk_nhds x1).eventually q.target_eq] with z xw xr y w o
   have vz:0<z.2:=by linarith [show 0≤z.2-1 from xr.1]
   have l1 := w
   simp only[F, slideSource, comp_apply, sourceSlideModel_axis] at l1
   rw [embedDiskCap, norm_ofPolar vz.le, direction_ofPolar vz, coreMap, ←l1,
       (m.displaces _ xr _ xw).2,
      y, mul_one, o rfl, slideTarget, comp_apply, targetSlideModel]
   simp only[F, G, slidePole, OrthogonalSplit.zero_invStereo, sub_add_cancel]
 have O:targetCenter=embedDiskCap (0,2):=by rw[embedDiskCap,(sphereSplit 2).zero_invStereo];rfl
 exact mem_of_superset (O.symm ▸ h.image_mem_nhds r) (by rintro _ ⟨z, i, rfl⟩;exact i)

structure SlideIsotopy (l : EquidimensionalMaps I 2 3 Y) (i : I) (p : SphereFrames J Y) (j : J)
     (e : Y≃ₜY)(R : ℝ)(H : EuclideanThree→Y) : Prop where
 two_lt : 2 < R
 isotopic : AmbientIsotopic e univ
 disjoint : Disjoint (e '' cores p) (cores l)
 other_fixed : ∀ k, k ≠ j→⇑e ∘ coreMap p k = coreMap p k
 continuousOn : ContinuousOn H (sphericalShell 1 R)
 avoids : MapsTo H (punctured (sphericalShell 1 R) targetCenter) (coreExterior l)
 at_one : H ∘ scaledSphere 1 = coreMap p j
 at_outer : H ∘ scaledSphere R = ⇑e ∘ coreMap p j
 near_center : ∀ᶠz in 𝓝 targetCenter, H z = l i (slidePole, z-targetCenter)

end

lemma exists_slideIsotopy [CompactSpace Y]
 (a : FramedAttachment p) (h : FramedAttachment l) (i : I) (j : J)
 (d : Disjoint (cores p) (cores l))(w : ExtendsSpheres Y 1)(s : HasDimension Y 4) :
    ∃e R H, SlideIsotopy l i p j e R H := by
 obtain ⟨g, A, W, q⟩ := unitCircle_slideChart a h i j d w s
 obtain ⟨T, b, u, e, m⟩ := q.slideMotion
 let Z := sphericalShell 1 (T+1)

 let H : EuclideanThree→Y := fun z => u (‖z‖-1, coreMap p j (direction z))
 have t:2<T+1:=by linarith [m.one_lt]
 have D {x : EuclideanThree}(c : x ∈ Z) : ‖x‖-1 ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr c.1, (sub_le_iff_le_add.2 c.2)⟩
 refine ⟨e, T+1, H, t, m.isotopic.weaken (subset_univ _),
   m.clear q d, fun _ k => m.elsewhere q k, ?_, ?_, ?_, ?_, m.germ q⟩
 · have v : ContinuousOn direction Z := fun x i =>
       (SmoothAt.direction_smoothAt (z := x)
         (norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one i.1))).cont.continuousWithinAt
   exact m.continuousOn.comp
      (continuousOn_id.norm.sub continuousOn_const |>.prodMk
          ((a.core_injectiveImmersionOn j).cont.comp v (mapsTo_univ ..))) (fun _ j => ⟨D j, trivial⟩)
 · intro z hz m'
   obtain ⟨c, r⟩ := m.only q d _ (D hz.1) _ m'
   exact hz.2 (show z = targetCenter by
     have l:‖z‖=2:=by linarith
     rw[←scale_direction z, r, l, targetCenter])
 · have l:0< (1:ℝ):=by norm_num
   ext x
   simp only [comp_apply, H]
   erw[norm_sphere₂ _ l, direction_ofPolar (q := (x, 1)) l, sub_self, m.initial]
 · have l:0<T+1:=by linarith
   ext x
   simp only [comp_apply, H]
   erw[norm_sphere₂ _ l, direction_ofPolar (q := (x, T+1)) l, add_sub_cancel_right, m.final_eq]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {I J : Type} [Finite I] [Finite J]
  {l : EquidimensionalMaps I 2 3 Y}{p : SphereFrames J Y}
  {i : I}{j : J}

variable {L : SphereFrames I X}

omit [CompactSpace X] [Finite I] in
lemma FramedAttachment.radialArc_sphereClass (a : FramedAttachment L)
    (r : ℝ)(w : r ∈ Ioc (0 : ℝ) 1)(i : I) (v : Sphere 2) :
   sphereClass (fun x => L i (radialArc x v r)) = sphereClass (coreMap L i) := by
 have q : HomotopicOn (coreMap L i) (fun x => L i (radialArc x v r)) univ univ := by
    let s : ℝ×Sphere₂→AttachingModel 3 2 := fun p => (p.2, p.1 • (r • v.val))
    have h : MapsTo s (timeInterval×ˢuniv) (attachingRegion 3 2) := by
      intro z n
      change ‖z.1 • (r • v.val)‖ ≤ 1
      rw[norm_smul, norm_smul, UnitSphere.unit, mul_one, Real.norm_of_nonneg n.1.1,
          Real.norm_of_nonneg w.1.le]
      exact (mul_le_of_le_one_left w.1.le n.1.2).trans w.2
    exact ⟨L i ∘ s, (a.attachingRegion_injectiveRegularOn i).cont.comp (by unfold s; fun_prop) h,
       mapsTo_univ _ _,fun x _=> by simp[s,coreMap],
       fun x _=>by simp [s,radialArc], by simp⟩
 exact congr_arg (· fundamentalClass) (mapH₂_homotopicOn q.swap)

variable {d : Y→X} {e : Y ≃ₜ Y} {R : ℝ} {H : EuclideanThree→Y}

omit [Finite I] [Finite J] [CompactSpace X] [CompactSpace Y] in
lemma SlideIsotopy.add_boundary_class (s : SlideIsotopy l i p j e R H) (a : FramedSurgery l L d) :
    sphereClass (d ∘ ⇑e ∘ coreMap p j) =
    sphereClass (d ∘ coreMap p j) + sphereClass (coreMap L i) := by

 have h : ShellPuncture 1 R targetCenter := ⟨one_pos, by simp, by simpa using s.two_lt⟩
 have u : sphericalShell 1 R ∈ 𝓝 targetCenter := continuous_norm.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds h.inner_lt h.lt_outer)
 obtain ⟨r, w, y⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem s.near_center u)
 have t := lt_min w (show (0 : ℝ) < 1 from one_pos)
 have k := closedBall_subset_closedBall (min_le_left r 1) (x := targetCenter)
 have m := h.boundary_class_difference t ((k.trans y).trans inter_subset_right)
           (a.regular.cont.comp (s.continuousOn.mono sdiff_subset) s.avoids)
 have n : min r 1 ∈ Ioc (0 : ℝ) 1 := ⟨t, min_le_right _ _⟩
 have r' : (fun x => (d∘H) (targetCenter+scaledSphere (min r 1) x)) =
            (fun x => L i (radialArc x slidePole (min r 1))) := by
   funext x
   have x1 := (y (k (show targetCenter + scaledSphere (min r 1) x ∈ _ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_sphere₂ _ t]))).1
   simp only [mem_ofPred_eq] at x1
   rw [comp_apply, x1, add_sub_cancel_left]
   exact a.swaps_radii i slidePole x n
 rw [Function.comp_assoc, Function.comp_assoc, s.at_one, s.at_outer, r',
    a.target.radialArc_sphereClass _ n _ _] at m
 exact (sub_eq_iff_eq_add'.1 m)

variable {P : SphereFrames J X}

def PresentedByPair (s : CospanClass X Y) (f : SphereFrames I X) (z : SphereFrames J X) :=
   ∃(g : EquidimensionalMaps I 2 3 Y)(l : EquidimensionalMaps J 2 3 Y), ∃(c : X→Y),
     ∃a : FramedSurgery (sumAttachments f z) (sumAttachments g l) c, s = a.trace.withCylinder

def sumReindexIsometry (n : ℕ) (z : I⊕J) :
    Euclidean ((constantIndex I n ✣ constantIndex J n) z) ≃ₗᵢ[ℝ] Euclidean n :=
   match z with
   | .inl _ => LinearIsometryEquiv.refl _ _
   | .inr _ => LinearIsometryEquiv.refl _ _

def sumFramings (L : SphereFrames I X) (P : SphereFrames J X) : SphereFrames (I⊕J) X :=
 fun t => @Sum.elim I J (AttachingModel 3 2→X) L P t

omit [CompactSpace Y] in
lemma PresentedByPair.eq (r : AttachingMaps (constantIndex I 3 ✣ constantIndex J 3)
      (constantIndex I 2 ✣ constantIndex J 2) X)
    (t : AttachingMaps (constantIndex I 2 ✣ constantIndex J 2)
        (constantIndex I 3 ✣ constantIndex J 3) Y)
    (c : X→Y) (a : FramedSurgery r t c) : PresentedByPair a.trace.withCylinder (leftAttachingMaps r)
      (rightAttachingMaps r) := by
   revert a
   rw[sum_eq_split r, sum_eq_split t]
   exact fun a => ⟨_, _, _, a, rfl⟩

lemma PresentedByPair.iff_sum {s : CospanClass X Y} :
   PresentedByPair s L P ↔ PresentedBy s (J := I⊕J) (sumFramings L P) := by
 constructor
 · rintro ⟨g, h, c, b, rfl⟩
   have T :=
     b.reindexFrames (e := .refl _) (k' := constantIndex (I⊕J) 3) (h' := constantIndex (I⊕J) 2)
      (fun z => (sumReindexIsometry 3 z).symm) (fun z => (sumReindexIsometry 2 z).symm)
   have y : PresentedBy b.trace.withCylinder _ := ⟨_, _, T, by erw[b.trace_reindexFrames]⟩
   convert y using 1
   ext (x|x) <;>rfl
 · rintro ⟨g, c, b, rfl⟩
   have T := b.reindexFrames (e := .refl _) (k' := constantIndex I 3 ✣ constantIndex J 3)
      (h' := constantIndex I 2 ✣ constantIndex J 2)
      (sumReindexIsometry 3) (sumReindexIsometry 2)
   rw [←b.trace_reindexFrames (e := .refl _) (k' := constantIndex I 3 ✣ constantIndex J 3)
      (h' := constantIndex I 2 ✣ constantIndex J 2)
      (sumReindexIsometry 3) (sumReindexIsometry 2)]
   exact PresentedByPair.eq _ _ _ T

variable {Z : Type}
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]

variable [Nonempty X][Nonempty Y] {c : X→Y} {s : CospanClass Y Z}

lemma PresentedByPair.transport_cores (a : FramedSurgery L l c) (t : PresentedBy s p)
    (inv : LeftInvOn d c (coreExterior L)) (b : FramedSurgery l L d)
    (h : Disjoint (cores p) (cores l)) :
    ∃ L' P', PresentedByPair (a.trace.withCylinder••s) L' P' ∧
       coreMap L' = coreMap L ∧ ∀j, coreMap P' j = d ∘ coreMap p j := by
 obtain ⟨z, h', n, rfl⟩ := t
 obtain ⟨r, m, k⟩ := exists_pos_of_eventually (a.target.eventually_separated n.source h.symm)
 obtain ⟨_, _, g, j, _, e⟩ := (a.resize m).compose_disjoint (n.resize m) k
 have y:LeftInvOn d c (coreExterior (resized r L)):=by simpa using inv
 refine ⟨_, _, ⟨_, _, _, g, ?_⟩, resized_coreMap _ _, ?_⟩
 · rw[e, (a.resize m).cylinderCommutes.withCylinder_comp, a.trace_resized m, n.trace_resized m]
 · intro q
   rw [← (j.swap (b.resize m) y).coreMap_eq, resized_coreMap]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable [Nonempty M] {s : CospanClass M Y}
 {I J : Type} [Finite I] [Finite J]

lemma PresentedByPair.add_class
 [DecidableEq J]
 (h : HasDimension M 4)(w : ExtendsSpheres M 1)
 {L : SphereFrames I M}{P : SphereFrames J M}
 (a : PresentedByPair s L P) (i : I)(j : J) :
    ∃L' P', PresentedByPair s L' P' ∧ sphereClasses L' = sphereClasses L ∧
       sphereClasses P' = update (sphereClasses P) j (sphereClasses P j+sphereClasses L i) := by
 obtain ⟨f, g, m, a, rfl⟩ := a
 obtain ⟨Z, l, c, r, p, _, t, u, _, y⟩ := a.split_first (fun _ => by norm_num [constantIndex])
 have z':HasDimension (↥Z) 4:=r.preserves_dimension h fun _=>by norm_num [constantIndex]
 have z1 := r.connected h z' w.isPathConnected.isConnected (by decide) (by decide)
 have : ConnectedSpace (↥Z) := connectedSpace_iff_univ.2 z1
 have : PathConnectedSpace (↥Z) := .of_locallyPathConnectedSpace
 have z2 := extendsSpheres_of_joined (X:=↥Z) PathConnectedSpace.joined
 have z : Disjoint (cores p) (cores l) :=
    u.disjoint_target.symm.disj.mono (cores_subset_attachingImage _) (cores_subset_attachingImage _)
 obtain ⟨e, R, H, s⟩ := exists_slideIsotopy t.source r.target i j z z2 z'
 obtain ⟨d, b, inv, _⟩ := r.swap
 have B : PresentedBy t.trace.withCylinder p := ⟨_, _, t, rfl⟩
 have z0 : cores (castAttachingMaps e p) = e '' cores p := by
    apply compl_injective
    rw [←image_compl_eq e.bijective]
    exact (coreExterior_cast _ _).symm
 obtain ⟨L', P', n, k, v⟩ :=
   PresentedByPair.transport_cores r (B.transport_isotopy s.isotopic) inv b
       (by rw[z0];exact s.disjoint)
 have U := u.swap b inv
 refine ⟨L', P', ?_, by unfold sphereClasses;rw[k], funext fun x => ?_⟩
 · rw[y, r.cylinderCommutes.withCylinder_comp]; exact n
 have v' : sphereClasses P' x = sphereClass (d ∘ ⇑e ∘ coreMap p x) := congr_arg _ (v x)
 by_cases m : x = j
 · rw[m] at v' ⊢
   rw[update_self, v', s.add_boundary_class b, U.coreMap_eq j]
   rfl
 rw[update_of_ne m, v', s.other_fixed x m, U.coreMap_eq];rfl

variable [DecidableEq I]

lemma admitsSlides_of_connected (h : HasDimension M 4) (w : ExtendsSpheres M 1) :
    AdmitsSlides (J := I) s := by
 intro p v j i n
 let b : I→Prop := (·=i)
 let _ : DecidablePred b:= inferInstanceAs <| DecidablePred (·=i)
 let L : SphereFrames (Subtype b) M := fun u => p u.val
 let X := Subtype (fun x=>¬b x)
 let P : SphereFrames X M := fun u => p u.val
 let e := Equiv.sumCompl b
 have v':sumFramings L P=(fun t=>p (e t)):=by ext (_|_) <;>rfl
 have x : PresentedByPair s L P := PresentedByPair.iff_sum.mpr (by rw[v'];exact v.reindex e)

 let k : X := ⟨j, n⟩
 obtain ⟨L', P', z, w1, w2⟩ := x.add_class h w ⟨i, rfl⟩ k
 let q := sumFramings L' P'
 refine ⟨_, (PresentedByPair.iff_sum.mp z).reindex e.symm, ?_⟩
 ext y
 obtain ⟨l|l,rfl⟩:=e.surjective y
 · change sphereClasses q (e.symm _) = _
   rw[e.symm_apply_apply, update_of_ne (show e (.inl l) ≠ j from fun h => n (h.symm.trans l.2))]
   exact congrFun w1 l
 change sphereClasses q (e.symm _) = _
 rw[e.symm_apply_apply]
 change sphereClasses P' l = _
 rw[w2]
 by_cases n : l = k
 · rw[n, update_self, show e (.inr k) = j from rfl, update_self]
   rfl
 rw[update_of_ne n, update_of_ne
    (fun h : e (.inr l) = j => n (Subtype.ext h))]
 rfl

theorem handle_slides : HandleSlideExistence := fun _ _ => admitsSlides_of_connected ‹_› ‹_›

end

end OAI.Geometry.DifferentialTopology.Surgery
