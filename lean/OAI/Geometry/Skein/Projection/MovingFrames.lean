import OAI.Geometry.Skein.Projection.CompactIsotopy

/-!
Extend affine motions of finitely many framed neighborhoods to an ambient isotopy.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open ContinuousLinearMap

variable {n : ℕ}

structure MovingFrames (O Y : Fin n→Space) (R : ℝ→Fin n→Space→L[ℝ]Space) (M : ℝ→Fin n→Space) :
    Prop where
 at0 (i : Fin n) : R 0 i = 1 ∧ M 0 i = O i
 at1 (i : Fin n) : R 1 i = 1 ∧ M 1 i = Y i
 injective_frame (p : ℝ)(i : Fin n) : Function.Injective (R p i)
 fixes_vertical(p : ℝ)(i : Fin n) : R p i e₃ = e₃
 smooth_frame (i) : ContDiff ℝ ∞ (fun p => R p i)
 smooth_center (i) : ContDiff ℝ ∞ (fun p => M p i)
 distinct_centers(p : ℝ) : p ∈ unitSegment→Function.Injective (projectXY ∘ M p)

namespace MovingFrames
variable {O Y : Fin n→Space} {R : ℝ→Fin n→(Space→L[ℝ]Space)} {M : ℝ→Fin n→Space}

def motion (O : Fin n→Space) (R : ℝ→Fin n→(Space→L[ℝ]Space)) (M : ℝ→Fin n→Space) (p : ℝ) (i : Fin n)
    (v : Space) :=
   R p i (v-O i)+M p i

lemma hasFDerivAt_motion (x : Space) {i : Fin n} {p} : HasFDerivAt (motion O R M p i) (R p i) x :=
 ((R _ _).hasFDerivAt.comp (𝕜 := ℝ) _ ((hasFDerivAt_id x).sub_const (O i))).add_const _

lemma start (k : MovingFrames O Y R M) (i) : motion O R M 0 i = _root_.id := by
 funext; simp [motion, (k.at0 i).1, (k.at0 i).2]

structure ExtendsFrames (O Y : Fin n→Space) (R : ℝ→Fin n→Space→L[ℝ]Space) (M : ℝ→Fin n→Space)
    (f : ℝ→Space→Space)
 (U : Fin n→ Set Space) : Prop extends MovingFrames O Y R M, CompactIsotopy f where
 locally_agrees : ∀ i p, p ∈ unitSegment→∀ᶠ z in 𝓝 (p, O i), f z.1 z.2 = motion O R M z.1 i z.2
 isOpen : ∀ i, IsOpen (U i)
 center_mem : ∀ i, O i ∈ U i
 agreesOn(p i) : p ∈ unitSegment→EqOn (f p) (motion O R M p i) (U i)
 disjoint(p) : p ∈ unitSegment→Pairwise (fun i j => Disjoint ((projectXY ∘ f p) '' (U i)) ((projectXY ∘ f p) '' (U j)))

open IsotopyExtension

def constraints (O : Fin n→Space) : Constraints (Fin n) ℝ Space where
 compactSets i := unitSegment×ˢ{O i}
 compact _ := isCompact_Icc.prod isCompact_singleton
 region := univ
 isOpen := isOpen_univ
 directions j := if j = 0 then ⊥ else ⊤

theorem extend (k : MovingFrames O Y R M) : ∃f U, ExtendsFrames O Y R M f U := by
 let c := fun s i p => motion O R M (s*p) i
 have a : AmbientlyRelated (constraints O) (c 0) (c 1) := by
    refine connect isPreconnected_Icc ?_ zero_mem_unitSegment one_mem_unitSegment
    intro s q
    have m (i) : ContDiff ℝ ∞ (fun z : ℝ×ℝ×Space => c z.1 i z.2.1 z.2.2) := by
       have := k.smooth_frame i;have := k.smooth_center i
       unfold c motion; fun_prop
    refine ⟨⟨?_, ?_, fun _ => subset_univ _, ?_⟩, fun i _ _ => Eventually.of_forall
        fun _ => (m i).contDiffAt, ?_⟩
    · rintro i ⟨p, _⟩ t
      refine DiffeomorphismFamily.locallyInvertible_act
        (Eventually.of_forall fun _ => ((m i).comp (contDiff_const.prodMk contDiff_id)).contDiffAt) ?_
      rw [(hasFDerivAt_motion _).fderiv]
      exact k.injective_frame _ _
    · rintro i ⟨p, x⟩ ⟨_, h⟩ ⟨v, y⟩ ⟨_, l⟩ e
      exact Prod.ext (congrArg Prod.fst e : p = v) (Eq.trans h (Eq.symm l))
    · intro i b h
      apply disjoint_left.mpr
      rintro a ⟨⟨p, x⟩, ⟨_, y⟩, u⟩ ⟨⟨r, z⟩, ⟨t, v⟩, w⟩
      have g : p = r := congrArg Prod.fst (u.trans w.symm);subst p
      exact h (k.distinct_centers (s*r) ⟨mul_nonneg q.1 t.1,
            (mul_le_of_le_one_left t.1 q.2).trans t.2⟩ (a₁ := i) (a₂ := b) (congrArg projectXY (by
         change x = _ at y;change z = _ at v
         subst x;subst z
         simpa [DiffeomorphismFamily.act, motion, c] using congrArg Prod.snd (u.trans w.symm))))
    exact fun _ _ _ => Eventually.of_forall fun z => by
       unfold c
       by_cases x : z.2.1 = 0
       · rw[x, mul_zero, mul_zero, sub_self]
         exact Submodule.zero_mem _
       simp [constraints, x]

 obtain ⟨f, ⟨H, q, _, o, g, m⟩, v⟩ := a
 let w := projectXY ∘ (fun p : ℝ×Space => f p.1 p.2)
 have d : CompactIsotopy f :=
   ⟨g, Eventually.mono ((q.image continuous_snd).compl_mem_cocompact : ∀ᶠ z in cocompact Space,
         z ∉ Prod.snd '' H)
   (fun _ u p => o (p, _) (fun x => u (mem_image_of_mem _ x))), funext fun y => by
       have h := m 0 y
       dsimp only [constraints]
         at h
       rw [ite_eq_left rfl] at h
       exact sub_eq_zero.mp h⟩
 have l(i)(p)(q : p ∈ unitSegment) : ∀ᶠ z in 𝓝 (p, O i),
     f z.1 z.2 = motion O R M z.1 i z.2 := by
    filter_upwards [eventually_nhdsSet_iff.mp (v i) (p, O i) ⟨q, rfl⟩] with z e
    simpa only [c, zero_mul, k.start, one_mul, id_eq] using e

 have u : ∀ᶠ z in 𝓝 ((0 : Space), (0 : Space)), ∀p ∈ unitSegment,
      (∀i, f p (z.1+O i) = motion O R M p i (z.1+O i)) ∧
       (∀i j, i ≠ j → projectXY (f p (z.1+O i)) ≠ projectXY (f p (z.2+O j))) := by
    apply UpperCompactAt.near_uniform isCompact_Icc
    intro p b
    rw [eventually_and, eventually_all]
    constructor
    · intro i
      let e := fun y : (Space×Space)×ℝ => (y.2, y.1.1+O i)
      have h : Tendsto e (𝓝 ((0, 0), p)) (𝓝 (p, O i)) := by
        have ue:Continuous e:=by unfold e;fun_prop
        simpa [e, ContinuousAt] using ue.continuousAt (x := ((0, 0), p))
      exact h.eventually (l i p b)

    simp only [eventually_all]
    intro i j h
    have u : Continuous w :=
      ((continuous_fst.prodMk continuous_snd.fst : Continuous projectXY).comp g.smooth.continuous)
    have s (i): f p (O i)= M p i:=by rw[(l i p b).self_of_nhds];simp [motion]
    exact (isOpen_ne_fun
       (u.comp (continuous_snd.prodMk (continuous_fst.fst.add continuous_const)))
       (u.comp (continuous_snd.prodMk (continuous_fst.snd.add continuous_const)))).eventually_mem
       (show projectXY (f p (0+O i)) ≠ projectXY (f p (0+O j)) by
         simp only [zero_add, s]
         exact fun e => h (k.distinct_centers p b e))
 obtain ⟨U, t, V, y, a⟩ := mem_nhds_prod_iff.mp u
 let S := fun i => (fun v => v-O i) ⁻¹' interior (U∩V)
 refine ⟨_, S, ⟨k, d, l, fun _ => isOpen_interior.preimage (continuous_id.sub continuous_const),
   fun i=>show O i-O i∈_ by rw[sub_self];exact mem_interior_iff_mem_nhds.mpr (inter_mem t y),?_,?_⟩⟩
 · intro p i j z h
   simpa using (a (a := (z-O i, 0)) ⟨(interior_subset (s := U∩V) h).1, mem_of_mem_nhds y⟩ _ j).1 i
 intro p q i j h
 refine disjoint_left.mpr ?_
 rintro _ ⟨x, e, u⟩ ⟨z, g, v⟩
 exact (a (a := (x-O i, z-O j)) ⟨(interior_subset (s := U∩V) e).1, (interior_subset (s := U∩V) g).2⟩ p q).2 i j h (by simp;exact u.trans v.symm)

-- Action of R.
lemma vertical (v w : Space) :
    projectXY v = projectXY w ∧ v.2.2 < w.2.2 ↔ ∃q : ℝ, q > 0 ∧ w = v+q • e₃ := by
 simp [projectXY, e₃]
 constructor
 · rintro ⟨⟨s, t⟩, h⟩
   exact ⟨_, sub_pos.mpr h, Prod.ext (by simp [s]) (Prod.ext (by simp [t]) (by simp))⟩
 rintro ⟨d, n, rfl⟩
 simp [n]

lemma preserves_vertical_order (k : MovingFrames O Y R M) (i) (p) (v w) :
 projectXY v = projectXY w ∧ v.2.2 < w.2.2 ↔ projectXY (motion O R M p i v) =
   projectXY (motion O R M p i w) ∧
           (motion O R M p i v).2.2 < (motion O R M p i w).2.2 := by
 rw [vertical, vertical]
 apply exists_congr; intro q
 let f := motion O R M p i
 have n : Function.Injective f := fun _ _ q => by
   unfold f motion at q
   exact sub_left_inj.mp (k.injective_frame p i (add_right_cancel q))
 rw[← n.eq_iff (a := w)]
 rw[show f (v+q • e₃) = f v + q • e₃ by
   unfold f motion
   rw[add_sub_right_comm, map_add, map_smul, k.fixes_vertical, add_right_comm]]

lemma positive_horizontal_det (k : MovingFrames O Y R M) (p i) (h : p ∈ unitSegment) :
 0 < det (projectXY (R p i e₁)) (projectXY (R p i e₂)) := by
 let g := fun t => det (projectXY (R t i e₁)) (projectXY (R t i e₂))
 have c : Continuous g := by
   have u : Continuous (fun t => R t i) := (k.smooth_frame i).continuous
   unfold g det projectXY; fun_prop
 have e:0<g 0:=by simp [g,(k.at0 i).1,projectXY,e₁,e₂,det]

 by_contra h'
 obtain ⟨t, _, d⟩ := intermediate_value_Icc' h.1 c.continuousOn
       (show 0 ∈ Icc (g p) (g 0) from ⟨not_lt.mp h', e.le⟩)
 let r := R t i
 let L := ProjectionPreserving.traceMap ∘L r
 have u : Function.Surjective r :=
   LinearMap.surjective_of_injective (f := r.toLinearMap) (k.injective_frame _ _)
 obtain ⟨x, v⟩ := u e₁
 obtain ⟨y, w⟩ := u e₂
 have m : L e₃ = 0 := congrArg projectXY (k.fixes_vertical t i)
 have y0 : det (L x) (L y) = 1 := by
    change det (projectXY (r _)) (projectXY (r _)) = _
    rw[v, w];norm_num [det, projectXY, e₁, e₂]
 have z : det (L x) (L y) = (x.1*y.2.1-x.2.1*y.1)*det (L e₁) (L e₂) := by
    rw[expand_frame L x, expand_frame L y, m]
    simp [det]; ring
 change det (L e₁) (L e₂) = 0 at d
 rw[d, mul_zero, y0] at z
 exact one_ne_zero z

variable {f : ℝ→Space→Space} {U : Fin n→Set Space}

lemma ExtendsFrames.projectionPreserving (k : ExtendsFrames O Y R M f U) :
 ProjectionPreserving f (⋃ i, U i) 0 1 := by
 have j(p i v)(a : v ∈ U i)(h : p ∈ unitSegment) : fderiv ℝ (f p) v = R p i := by
    have x : f p=ᶠ[𝓝 v]motion O R M p i :=
       ((k.isOpen i).eventually_mem a).mono (fun _ m => k.agreesOn _ _ h m)
    rw [x.fderiv_eq, (hasFDerivAt_motion _).fderiv]
 have s (p i v w h)(a : v ∈ U i)(b : w ∈ U h)(g : p ∈ unitSegment)(m : i ≠ h) :
    projectXY (f p v) ≠ projectXY (f p w) := fun e =>
       Set.disjoint_left.mp (k.disjoint p g m)
          (mem_image_of_mem _ a) (⟨_, b, e.symm⟩)

 refine ⟨isOpen_iUnion k.isOpen, ?_, ?_, ?_⟩
 · intro v w y l p n
   obtain ⟨i, a⟩ := mem_iUnion.mp y
   obtain ⟨h, b⟩ := mem_iUnion.mp l
   by_cases z : i = h
   · subst h
     rw[k.agreesOn _ _ n a, k.agreesOn _ _ n b]
     exact preserves_vertical_order k.toMovingFrames i p v w
   have u := s 0 _ _ _ _ a b zero_mem_unitSegment z
   rw[k.start, id_eq, id_eq] at u
   exact iff_of_false (fun d => u d.1) (fun d => s p _ _ _ _ a b n z d.1)

 · intro v w y l u p t
   obtain ⟨i, a⟩ := mem_iUnion.mp y
   obtain ⟨h, b⟩ := mem_iUnion.mp l
   have n : i = h := by
      by_contra z
      have q := s 0 _ _ _ _ a b zero_mem_unitSegment z
      rw[k.start, id_eq, id_eq] at q
      exact q u
   rw[j p _ v a t, j p _ w b t, n]
 intro v i p h
 obtain ⟨b, a⟩ := mem_iUnion.mp i
 rw[j _ _ _ a h, k.fixes_vertical]
 exact ⟨rfl, one_pos, k.toMovingFrames.positive_horizontal_det _ _ h⟩

lemma ExtendsFrames.poses {A B : LinkFamily n} (k : ExtendsFrames A.centers B.centers R M f U)
    (v : A.links = B.links) :
    CompactIsotopy.movesCenters A B f := ⟨v, fun i => by
     filter_upwards [(k.isOpen i).eventually_mem (k.center_mem i)] with x t
     rw[k.agreesOn _ _ one_mem_unitSegment t]
     simp [motion, (k.at1 i).1, (k.at1 i).2]⟩

end MovingFrames

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma ProjectionPreserving.reparam {f : ℝ→Space→Space} {U : Set Space}
    (h : ProjectionPreserving f U 0 1) (c d : ℝ) (g : ℝ→ℝ)
    (m : MapsTo g (Icc c d) unitSegment) :
    ProjectionPreserving (f ∘ g) U c d := by
  exact ⟨h.op, fun v w i j t k => h.ties v w i j _ (m k),
    fun v w i j r t k => h.same v w i j r _ (m k),
    fun v i t k => h.preserves_orientation v i _ (m k)⟩

lemma limitingMap_congr {V W : FramedSurface} {a c : ℝ} {i j : ClosedMap} {x}
 (m : LimitingMovieMap V (j.vcomp i))(w : j.target = i.source)
 (v : ClosedMovieMap W a c j)(b : ClosedMovieMap W a c (MovieMap.identity x)) :
 LimitingMovieMap V i := by
 have e : x = i.source := (ClosedMovieMap.ends b).2.trans ((ClosedMovieMap.ends v).2.symm.trans w)
 subst x
 have h := (v.unique b).vertical (MovieMap.Homotopic.refl i) w
 rw [MovieMap.identity_comp] at h
 exact m.resp h

namespace MovingFrames
variable {n : ℕ} {R : ℝ→Fin n→(Space→L[ℝ]Space)} {M : ℝ→Fin n→Space}
 {C B : LinkFamily n}{N : GenericLink}{W : FramedSurface}{i : ClosedMap}
 {f : ℝ→Space→Space}{U : Fin n→Set Space}

lemma ExtendsFrames.limitingMap_twist (k : ExtendsFrames C.centers C.centers R M f U)
 (s : C.PositiveConicalMovie N W)(h : LimitingMovieMap W i) :
 ∀ᶠ c in 𝓝[>] (0 : ℝ), LimitingMovieMap (W.pullback (k.ambientInverse c 1)) i := by
 filter_upwards [CompactIsotopy.short_composition k.toCompactIsotopy s (k.poses rfl) h] with c h'
 obtain ⟨a, ⟨t, q, z, ⟨e, u⟩, j, v, w, m⟩, o⟩ :=
   (h'.and ((s.eventually_subset (isOpen_iUnion k.isOpen)
    (range_subset_iff.mpr fun i => mem_iUnion.mpr ⟨_, k.center_mem i⟩)).filter_mono nhdsWithin_le_nhds)).exists
 let d := k.toCompactIsotopy
 let I := iUnion U

 have r := k.projectionPreserving.reparam a c (fun t => 1*smoothCutoff c t) (fun _ _ => by
     dsimp;rw [one_mul];exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

 obtain ⟨x, b⟩ := ProjectionPreserving.identity_map d.reparam_smooth r (fun v e => by
   change f _ _ = v;dsimp
   rw[smoothCutoff_eq_one z (show |a|≤c/4 by rwa[abs_of_pos q]),mul_one]
   obtain ⟨n, l⟩ := mem_iUnion.mp e
   rw[k.agreesOn _ _ one_mem_unitSegment l]
   simp [motion, (k.at1 n).1, (k.at1 n).2])
   (fun v _ => by
     change f _ _ = v;dsimp
     rw[smoothCutoff_eq_zero z (show c/2 ≤ |c| by rw [abs_of_pos z];linarith),mul_zero,k.start,id_eq]) o
   (s.zeroOffSupport.framedCurve a) (regular_of_slice u e) e (show a < c by linarith)
 exact limitingMap_congr m w v b

end MovingFrames

theorem LinkFamily.PositiveConicalMovie.limitingMap_pullback {n} {C : LinkFamily n}
    {N : GenericLink} {W : FramedSurface} {f : SpaceTime→SpaceTime}
 (v : C.PositiveConicalMovie N W)(d : SmoothInvertible f)(s : f=ᶠ[cocompact SpaceTime]id)
 (z : ∀i, ∃k, 0 < k ∧ f=ᶠ[𝓝 (LinearIsotopy.base C i)]GenericLink.zoom (C.centers i) (C.centers i) k)
 (u : C.PositiveConicalMovie N (W.pullback f)){i : ClosedMap}(p : LimitingMovieMap W i) :
 LimitingMovieMap (W.pullback f) i := by
 obtain ⟨c, F, R, e, l, m⟩ := LinearIsotopy.exists_adaptedIsotopy v d s z

 have q : MovingFrames C.centers C.centers (fun p i => R i p) (fun _ => C.centers) :=
   ⟨fun _ => ⟨e.fixedEndpoints _ (.inl rfl) _, rfl⟩, fun _ => ⟨e.fixedEndpoints _ (.inr rfl) _, rfl⟩,
     fun _ _ => e.inj _ _, fun _ _ => e.upright _ _, e.smooth_frame,
     fun _ => contDiff_const, fun _ _ _ _ w => C.distinct_x (congrArg (Prod.fst (β := ℝ)) w)⟩
 obtain ⟨g, U, y⟩ := q.extend
 obtain ⟨j, h⟩ := u.exists_limitingMap
 obtain ⟨t, r, n⟩ := ((y.limitingMap_twist u h).and self_mem_nhdsWithin).exists
 have n : 0 < t := n

 let G := fun p x => F p (y.ambientInverse t p x)
 let σ := fun p => W.pullback (G p)
 have w : C.ConicalIsotopy N σ := by
    refine LinkFamily.conicalIsotopy_pullback v.toConicalMovie (Equiv.refl _) (fun _ => rfl)
      (e.flow.mul (y.ambientInverse_smooth t))
      (((y.ambientInverse_cocompact n).and e.fixedAtInfinity).mono fun _ h p => by unfold G;rw[h.1, h.2]) ?_

    intro a b k
    let v := GenericLink.vertex (C.centers k)
    let A := y.toCompactIsotopy
    have i : g a (C.centers k) = C.centers k := by
      rw[y.agreesOn _ k b (y.center_mem k)]
      simp [MovingFrames.motion]
    have o : DiffeomorphismFamily.act (y.ambientInverse t) (a, v) = (a, v) := by
      change (a, (v.1, y.inv (a*smoothCutoff t v.1) v.2)) = _
      have q' : smoothCutoff t v.1 = 1 := (smoothCutoff_eventually_one n).self_of_nhds
      rw[q', mul_one]
      have :y.inv a (C.centers k)=C.centers k:=by simpa only [i,DiffeomorphismFamily.inv] using (y.invertible a).left_inv (C.centers k)
      exact Prod.ext rfl (Prod.ext rfl this)
    have P : Tendsto (DiffeomorphismFamily.act (y.ambientInverse t)) (𝓝 (a, v)) (𝓝 (a, v)) := by
      nth_rw 2 [←o]
      exact (y.ambientInverse_smooth _).lift.smooth.continuous.continuousAt
    refine ⟨c k, ?_⟩
    filter_upwards [P.eventually (e.localForm _ b k),
       P.eventually ((continuousAt_fst.prodMk continuousAt_snd.snd).eventually (y.locally_agrees k a b)),
       continuousAt_snd.fst.eventually (smoothCutoff_eventually_one n)] with x x0 x1 x2
    refine ⟨?_, e.positive_scale _ _⟩
    refine x0.trans ?_
    have h' : (y.ambientInverse t x.1 x.2).2 = y.inv x.1 x.2.2 := by
       simp [CompactIsotopy.ambientInverse, DiffeomorphismFamily.act, CompactIsotopy.inversePath,
           x2]

    have j:R k x.1 ((y.ambientInverse t x.1 x.2).2-C.centers k)= x.2.2-C.centers k:=eq_sub_of_add_eq <|
       x1.symm.trans (show g x.1 (y.ambientInverse t x.1 x.2).2 = x.2.2 by
         rw[h']; exact (y.invertible _).right_inv _)
    apply Prod.ext
    · rfl
    change c k x.1 • R k x.1 ((y.ambientInverse t x.1 x.2).2-C.centers k)+C.centers k = _
    rw[j];rfl

 have a:σ 0=W:=by unfold σ G; rw[y.ambientInverse_zero];exact m
 have b : σ 1 = (W.pullback f).pullback (y.ambientInverse t 1) := by
   rw [pullback_comp _ (d.smooth.differentiable (by simp))
       (((y.ambientInverse_smooth _).invertible _).smooth.differentiable (by simp))]
   unfold σ G; rw [l];rfl
 obtain ⟨h2, b1, b2⟩ := w.common_limitingMap (a.symm ▸ v)
    (by rw [b];exact CompactIsotopy.positiveConicalMovie y.toCompactIsotopy u (y.poses rfl) n)
 rw[a] at b1;rw[b] at b2
 exact h.resp ((r.unique b2).trans (b1.unique p))

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {ι : Type} [Fintype ι]
/-- Fixed radius. -/
def scaledLinks (L : ι→GenericLink) (r : ℝ) (M : ℝ→ι→Space) : FramedSurface :=
    ∑i, movingLink (L i) (fun _ => r) (fun t => M t i)

lemma freeze_movingLink {f : ℝ→Space} {r : ℝ→ℝ} {t : ℝ}
 (M : GenericLink)(a : SmoothNear r t)(b : SmoothNear f t)(c : r t ≠ 0) :
   (movingLink M r f).pullback (freezeTime t) = movingLink M (fun _ => r t) (fun _ => f t) := by
  let X := spatialDilation (fun s => (r s)⁻¹) (fun s => -(r s)⁻¹ • f s)
  rw [show movingLink _ _ _ = (constantMovie M.curve).pullback X from rfl]
  have h(p) : DifferentiableAt ℝ X (freezeTime t p) := by
     have u := a.self_of_nhds.differentiableAt (by simp)
     have w := b.self_of_nhds.differentiableAt (by simp)
     have i : DifferentiableAt ℝ (fun q : SpaceTime => (r q.1)⁻¹) (freezeTime t p) :=
       (u.comp _ differentiableAt_fst).inv c
     unfold X spatialDilation dilation
     exact differentiableAt_fst.prodMk
        ((i.smul differentiableAt_snd).add (i.neg.smul (w.comp _ differentiableAt_fst)))
  have n:Differentiable ℝ (freezeTime t):=by unfold freezeTime;fun_prop
  apply FramedSurface.eq_of_agreeAt
  intro p
  rw[← LinkFamily.movingLink_constant M (r t) (f t) (t := t)]

  unfold movingLink FramedSurface.adjust
  rw [pullback_comp (f := spatialDilation (fun _ => (r t)⁻¹) (fun _ => -(r t)⁻¹ • f t)) _ (by unfold spatialDilation dilation; fun_prop) n]
  exact FramedSurface.AgreeAt.comp _ (h p) (n p)

lemma LinkFamily.PositiveConicalMovie.initial_scaledLinks {n : ℕ} {C : LinkFamily n}
    {W : FramedSurface} {N : GenericLink} (s : C.PositiveConicalMovie N W) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), constantMovie (W.slice a) = scaledLinks C.links a (fun _ => C.centers) := by
 filter_upwards [s.agrees_near_zero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a e h
 rw[e.ends, (C.agrees_with_expandingSum h).ends, ←pullback_freezeTime]
 unfold LinkFamily.expandingSum LinkFamily.movingSum scaledLinks
 rw[FramedSurface.pullback_sum]
 exact Finset.sum_congr rfl fun i _ => freeze_movingLink _ (r := id)
   (Eventually.of_forall fun _ => contDiffAt_id)
   (Eventually.of_forall fun _ => contDiffAt_const) (ne_of_gt h)

namespace scaledLinks
variable {L : ι→GenericLink} {X : ι→Space} {s : ℝ→ι→Space} {r t : ℝ}

lemma agree_pullback {f : ℝ→Space→Space}
    (m : ∀i, ContDiff ℝ ∞ (fun t => s t i))
    (d : DiffeomorphismFamily f)
    (q : r ≠ 0)
    (p : ∀i, ∀x ∈ dilation r (X i) '' (L i).curve.support,
       ∀ᶠ z in 𝓝 (t, x), f z.1 z.2 = z.2+ (s z.1 i-X i)) :
    AgreeAtTime ((scaledLinks L r (fun _ => X)).pullback (DiffeomorphismFamily.act d.inv))
       (scaledLinks L r s) t := by
 unfold scaledLinks
 rw[FramedSurface.pullback_sum]
 apply AgreeAtTime.sum
 intro i
 rw[←translate_movingLink _ r (a := fun _ => X i) contDiff_const (m i)]
 apply d.inverse_pullbacks_agree _ (movingLink_zeroOffSupport _ _ _)

 intro x h
 obtain ⟨v, e, u⟩ := (support_movingLink (s := fun _ => r) (t := t) q).mp h
 exact (p _ _ ⟨_, e, u.symm⟩).mono fun _ m => Prod.ext rfl m

lemma eventually_agree_pullback {n : ℕ} {L : Fin n→GenericLink} {X Y : Fin n→Space}
 {s : ℝ→Fin n→Space}{f : ℝ→Space→Space}{U : Fin n→Set Space}
 (k : MovingFrames.ExtendsFrames X Y (fun _ _ => 1) s f U) :
 ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀g : ℝ→ℝ, ∀v : ContDiff ℝ ∞ g, (∀t, g t ∈ unitSegment)→
    ∀t : ℝ, AgreeAtTime ((scaledLinks L r (fun _ => X)).pullback (DiffeomorphismFamily.act
          (k.pull v).inv))
       (scaledLinks L r (s ∘ g)) t := by
 have y : ∀ᶠ r in 𝓝 (0 : ℝ), ∀i, dilation r (X i) '' (L i).curve.support ⊆ U i :=
   eventually_all.mpr (fun i =>
   GenericLink.locally_contained _ ((k.isOpen i).mem_nhds (k.center_mem i)))
 filter_upwards [y.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r j z g v h t
 exact agree_pullback (fun i => (k.smooth_center i).comp v) _ (ne_of_gt z) (fun i _ e =>
    (continuousAt_snd.eventually ((k.isOpen i).eventually_mem (j i e))).mono fun q a =>
      by rw[Function.comp_apply,k.agreesOn _ _ (h _) a,Function.comp_apply]
         simp [MovingFrames.motion]
         abel)

omit [Fintype ι] in
lemma cover {i j : ι} {U : Set (Space×Space)} (n : ∀i, Continuous (fun t => s t i)) (o : IsOpen U)
    (u : ∀t ∈ unitSegment, (s t i, s t j) ∈ U) :
 ∀ᶠ r : ℝ in 𝓝 0, ∀t ∈ unitSegment, (dilation r (s t i) '' (L i).curve.support) ×ˢ
   (dilation r (s t j) '' (L j).curve.support) ⊆ U := by
 let D := unitSegment ×ˢ (L i).curve.support ×ˢ (L j).curve.support
 let f := fun (z : ℝ×ℝ×Space×Space) => (z.1 • z.2.2.1+s z.2.1 i, z.1 • z.2.2.2+s z.2.1 j)
 have c:Continuous f:=by unfold f;fun_prop
 apply (UpperCompactAt.near_uniform (P := fun r x => f (r, x) ∈ U)
    (show IsCompact D from isCompact_Icc.prod ((L i).regular.1.prod (L j).regular.1))
    (fun x h => c.continuousAt.eventually (o.eventually_mem
       (show f (0,x)∈U by simpa [f] using u x.1 h.1)))).mono
 rintro r k t q ⟨x, y⟩ ⟨⟨v, a, rfl⟩, ⟨b, d, rfl⟩⟩
 exact k (t, v, b) ⟨q, a, d⟩

lemma eventually_separated_x (m : ∀i, ContDiff ℝ ∞ (fun t => s t i))
 (u : ∀t ∈ unitSegment, Function.Injective (fun i => (s t i).1)) :
 ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀g : ℝ→ℝ, ContDiff ℝ ∞ g→(∀t, g t ∈ unitSegment)→
    ∀t, (scaledLinks L r (s ∘ g)).genericSlice t := by
 let U := {x:Space×Space|x.1.1≠x.2.1}
 have w : ∀ᶠ r in 𝓝 (0 : ℝ), ∀i j, i ≠ j→
   ∀t ∈ unitSegment, (dilation r (s t i) '' (L i).curve.support) ×ˢ (dilation r (s t j) '' (L j).curve.support) ⊆ U := by
   simp only [eventually_all]
   exact fun _ _ h => cover (fun i => (m i).continuous)
      (isOpen_ne_fun continuous_fst.fst continuous_snd.fst)
      (fun _ b d => h (u _ b d))
 filter_upwards [w.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r e z g q y t
 let a := fun (_ : ℝ) (_ : ℝ) => r
 let b := fun i : ι => fun (_ : ℝ) x => s (g x) i

 let F := fun i => movingLink (L i) (a 0) (b i 0)
 have k(x)(i j v w)(f : (x, v) ∈ ((F i).slice t).support)(h : (x, w) ∈ ((F j).slice t).support) :
     i = j := by
     by_contra l
     obtain ⟨_, p, px⟩ := (support_movingLink (s := a 0) (ne_of_gt z)).mp f
     obtain ⟨_, g, gx⟩ := (support_movingLink (s := a 0) (ne_of_gt z)).mp h
     exact e _ _ l _ (y t) (a := ((x, v), (x, w))) ⟨⟨_, p, px.symm⟩, ⟨_, g, gx.symm⟩⟩ rfl

 have n(i) : SmoothNear (Function.uncurry (b i)) (0, t) :=
   Eventually.of_forall fun _ => (((m i).comp q).comp contDiff_snd).contDiffAt
 have x : SmoothNear (Function.uncurry a) (0, t) := Eventually.of_forall fun _ => contDiffAt_const
 exact FramedSurface.genericSlice_sum (W := F) (fun _ => movingLink_zeroOffSupport _ _ _)
    (fun i => (RegularSlice.movingLink (ne_of_gt z) x (n i)).upperCompact.compact)
    (fun i => generic_movingLink (ne_of_gt z) x (n i))
    (fun _ _ _ h p => k _ _ _ _ _ (OrientedCurve.exists_point h).choose_spec (OrientedCurve.exists_point p).choose_spec)
    (fun _ _ _ _ _ f g _ => k _ _ _ _ _ f g)

end scaledLinks

end

end OAI.Geometry.Skein.Projection
