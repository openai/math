import OAI.Geometry.Skein.Projection.PersistentCrossings
import OAI.Geometry.Skein.Projection.StableCrossings

/-!
Changes of coordinates preserving the projected crossing data induce compatible maps on resolved
states.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter

open Lee.Diagram Lee.BasedTangle

def projectXY(v : Space) : TransversePlane := (v.1, v.2.1)

abbrev BetweenProjectedPoints(v w u : Space) := projectXY v = projectXY w ∧
    projectXY u = projectXY v ∧ u.2.2 ∈ Ioo v.2.2 w.2.2

structure HeightPreservingLoop (f : ℝ→Space→Space) (U : Set Space) (a b : ℝ) : Prop where
 op : IsOpen U
 left : EqOn (f a) id U
 right : EqOn (f b) id U
 first (t)(h:t∈Icc a b): ∀v∈U,(f t v).1=v.1
 rigid (t)(h : t ∈ Icc a b)(v : Space)(q : v ∈ U) :
   fderiv ℝ (f t) v = ContinuousLinearMap.id ℝ _
 tie (v w : Space)(i : v ∈ U)(j : w ∈ U)(k : projectXY v = projectXY w)(r : v.2.2 < w.2.2)
     (t)(h : t ∈ Icc a b) : projectXY (f t v) = projectXY (f t w) ∧ (f t v).2.2 < (f t w).2.2
 band (v w u : Space)(i : v ∈ U)(j : w ∈ U)(l : u ∈ U)(k : projectXY v = projectXY w)
      (t)(h : t ∈ Icc a b) :
      BetweenProjectedPoints (f t v) (f t w) (f t u)→ BetweenProjectedPoints v w u

variable {U : Set Space} {f : ℝ→Space→Space} {a b : ℝ} {L : FramedCurve}

lemma pullbackMovie_id (d : DiffeomorphismFamily f) {t} (u : L.support ⊆ U) (v : L.ZeroOffSupport)
    (o : IsOpen U)
   (e : EqOn (f t) id U) :
  (pullbackMovie L (Function.uncurry d.inv)).slice t = L := by
 rw [slice_pullbackMovie _ d.back.smooth]
 apply FramedCurve.zeroOffSupport_id v (d.back.invertible t).bijective.1
 exact fun y i => (o.eventually_mem (u i)).mono fun z j =>
   ((d.invertible t).bijective.1 ((d.invertible t).right_inv z |>.trans (e j).symm))

open MarkedCrossings MarkedCrossings.MarkedLocus

theorem HeightPreservingLoop.markedLoop (d : DiffeomorphismFamily f)
    (e : HeightPreservingLoop f U a b) (u : L.support ⊆ U) (v : L.ZeroOffSupport)
   (w : IsCompact L.support)
   (n : FramedSurface.GenericMovie (pullbackMovie L (Function.uncurry d.inv)) a b) :
   MarkedLoop (pullbackMovie L (Function.uncurry d.inv)) a b (fun t v => (f t v).2) := by
 let W := pullbackMovie L (Function.uncurry d.inv)
 have p : W.slice a = L := pullbackMovie_id d u v e.op e.left
 have q : W.slice b = L := pullbackMovie_id d u v e.op e.right
 have Y x:L.GenericAt x:=p ▸ n.first x

 constructor
 · rw[p]; exact fun z h => congrArg Prod.snd (e.left (u h))
 · rw[p]; exact fun z h => congrArg Prod.snd (e.right (u h))
 · rw[p, q]
 · rw[p]
   refine ⟨w, d.smooth.snd.continuous.continuousOn, ?_, ?_, ?_⟩
   · intro t h x y i
     change (x, (f t (x, y)).2) ∈ (W.slice t).support
     rw [slice_pullbackMovie _ d.back.smooth,show (x,(f t (x,y)).2)=f t (x,y) from Prod.ext (e.first _ h _ (u i)).symm rfl]
     change (d.invertible t).inverse _ ∈ L.support
     rw [(d.invertible t).left_inv];exact i
   · intro t h _ _ _ i j w
     exact congrArg Prod.snd ((d.invertible t).bijective.1 (Prod.ext
        ((e.first _ h _ (u i)).trans (e.first _ h _ (u j)).symm) w))
   rintro t h x y i
   obtain ⟨⟨z, v⟩, g⟩ := (d.invertible t).bijective.2 (x, y)
   change (d.invertible t).inverse (x, y) ∈ L.support at i
   rw [←g, (d.invertible t).left_inv] at i
   cases (e.first _ h _ (u i)).symm.trans (show (f t (z,v)).1=x from congrArg Prod.fst g)
   exact ⟨_, i, congrArg Prod.snd g⟩

 · exact n
 rw[p]
 intro x y z i j k r
 refine ⟨i, j, fun t h => ?_, ?_,
    decide (L.slope (x, y) > L.slope (x, z)), fun t h => ?_⟩
 · exact (e.tie _ _ (u i) (u j) (Prod.ext rfl k) r t h).imp_left (congrArg Prod.snd)
 · intro t h w l m g
   obtain ⟨_, b, c, y'⟩ := e.band _ _ _ (u i) (u j) (u l)
     (Prod.ext rfl k) t h ⟨(e.tie _ _ (u i) (u j) (Prod.ext rfl k) r t h).1,
        Prod.ext ((e.first _ h _ (u l)).trans (e.first _ h _ (u i)).symm) m, g⟩
   exact ((Y x).crossing _ _ i j (show y ≠ z from fun w => r.ne (congrArg Prod.snd w)) k).2 _ l
      (fun w => c.ne (congrArg Prod.snd w.symm)) (fun h => y'.ne (congrArg Prod.snd h)) y i
      (fun h => c.ne (congrArg Prod.snd h)) (congrArg Prod.snd b).symm
 have s (z : Space)(m : z ∈ U) :
   ((pullbackMovie L (Function.uncurry d.inv)).slice t).slope (z.1, (f t z).2) = L.slope z := by
     unfold FramedCurve.slope
     rw [slice_pullbackMovie _ d.back.smooth,show (z.1,(f t z).2)=f t z from Prod.ext (e.first _ h z m).symm rfl]
     have g := fderiv_comp z ((d.invertible t).smooth_inverse.differentiable (by simp) (f t z))
         ((d.invertible t).smooth.differentiable (by simp) _)
     rw [show (d.invertible t).inverse ∘ f t = id from funext fun _ => (d.invertible t).left_inv _,
          fderiv_id, e.rigid _ h z m] at g
     simp only [FramedCurve.pullback, Function.uncurry, DiffeomorphismFamily.inv,
         (d.invertible t).left_inv, show fderiv ℝ (d.invertible t).inverse (f t z) =
         ContinuousLinearMap.id ℝ _ from g.symm]
     rfl
 rw [show ((pullbackMovie L (Function.uncurry d.inv)).slice t).slope (x, _) = _ from s (x, y) (u i),
    show ((pullbackMovie L (Function.uncurry d.inv)).slice t).slope (x, _) = _ from s (x, z) (u j)]

theorem HeightPreservingLoop.identity_map (d : DiffeomorphismFamily f)
    (e : HeightPreservingLoop f U a b)
   (u : L.support ⊆ U) (v : L.ZeroOffSupport) (l : L.regular) (ne : L.generic) (t : a < b) :
 ∃x, ClosedMovieMap (pullbackMovie L (Function.uncurry d.inv)) a b (MovieMap.identity x) := by
 have s : AdmissibleMovie (pullbackMovie L (Function.uncurry d.inv)) a b :=
   ⟨fun z _ => regular_pullbackMovie l d.back z, t,
    show FramedCurve.generic _ from (pullbackMovie_id d u v e.op e.left).symm ▸ ne,
    show FramedCurve.generic _ from (pullbackMovie_id d u v e.op e.right).symm ▸ ne⟩
 obtain ⟨M, i, m, h, z⟩ := CurvePerturbation.exists_generic_pullback l U e.op u d.back s
 have s':=h.symm.first
 obtain ⟨x, c⟩ := MarkedLoop.identity_map s'
    (e.markedLoop d i (m v) ((pullbackMovie_id d i (m v) e.op e.left) ▸
        (s'.regularSlab a (left_mem_Icc.mpr t.le)).upperCompact.compact) z)
 exact ⟨x, c.isotopy_invariant h⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter

structure ProjectionPreserving (f : ℝ→Space→Space) (U : Set Space) (a b : ℝ) : Prop where
 op : IsOpen U
 ties (v w : Space)(i : v ∈ U)(j : w ∈ U)(t)(k : t ∈ Icc a b) :
    projectXY v = projectXY w ∧ v.2.2 < w.2.2 ↔
    projectXY (f t v) = projectXY (f t w) ∧ (f t v).2.2 < (f t w).2.2
 same (v w : Space)(i : v ∈ U)(j : w ∈ U)(r : projectXY v = projectXY w)
      (t)(k : t ∈ Icc a b) : fderiv ℝ (f t) v = fderiv ℝ (f t) w
 preserves_orientation (v : Space) (i : v ∈ U) (t)(k : t ∈ Icc a b) :
     projectXY (fderiv ℝ (f t) v e₃) = 0 ∧ 0 < (fderiv ℝ (f t) v e₃).2.2 ∧
     0 < det (projectXY (fderiv ℝ (f t) v e₁)) (projectXY (fderiv ℝ (f t) v e₂))

variable {U : Set Space} {L : FramedCurve} {a b : ℝ} {f : ℝ→Space→Space}

namespace ProjectionPreserving

lemma vx_comp (N : Frame) (B : Space→L[ℝ]Space) (m : projectXY (B e₃) = 0) :
  vx (N ∘L B) = (B e₃).2.2 * ((B e₂).2.1*vx N - (B e₂).1*vy N) ∧
  vy (N ∘L B) = (B e₃).2.2 * ((B e₁).1*vy N - (B e₁).2.1*vx N) := by
 have ⟨r, t⟩ := Prod.ext_iff.mp m
 change (B e₃).1 = 0 at r
 change (B e₃).2.1 = 0 at t
 simp [vx, vy, det]
 rw[expand_frame N (B e₃), expand_frame N (B e₂), expand_frame N (B e₁), r, t]
 constructor <;> simp <;> ring

def traceMap : Frame :=
  (ContinuousLinearMap.fst ..).prod ((ContinuousLinearMap.fst ..) ∘L ContinuousLinearMap.snd ..)

lemma tangent_transform (N : Frame) (B : Space→L[ℝ]Space) (m : projectXY (B e₃) = 0) :
 (B (tangent (N ∘L B))).1 =
    (B e₃).2.2 * det (projectXY (B e₁)) (projectXY (B e₂))* vx N := by
 have g := expand_frame (traceMap ∘L B) (tangent (N ∘L B))
 obtain ⟨s, t⟩ := vx_comp N B m
 have h := (congrArg Prod.fst g)
 simp only [traceMap, ContinuousLinearMap.comp_apply] at h
 change (B _).1 = _ at h
 rw[h]
 simp [tangent, s, t, det, projectXY, (show (B e₃).1 = 0 from congrArg Prod.fst m)]
 ring

lemma crossingOrientation_eq (N P : Frame) (B : Space→L[ℝ]Space) (m : projectXY (B e₃) = 0)
   (t : 0 < (B e₃).2.2) (u : 0 < det (projectXY (B e₁)) (projectXY (B e₂))) :
   crossingOrientation (N ∘L B) (P ∘L B) = crossingOrientation N P := by
 obtain ⟨a, b⟩ := vx_comp N B m
 obtain ⟨c, d⟩ := vx_comp P B m
 have e : vx (P ∘L B)*vy (N ∘L B) - vx (N ∘L B)*vy (P ∘L B) =
    (vx P * vy N - vx N * vy P)*((B e₃).2.2^2*det (projectXY (B e₁)) (projectXY (B e₂))) := by
   rw[a, b, c, d];unfold det projectXY;ring
 simp only [crossingOrientation, decide_eq_decide]
 rw[←sub_pos, ←sub_pos (a := vx P*vy N), e, mul_pos_iff_of_pos_right (mul_pos (sq_pos_of_pos t) u)]

variable {D : CrossingDiagram}
-- `Realization` extends motion.
lemma exists_realization (g : ProjectionPreserving f U a b) (d : DiffeomorphismFamily f)
    (p : PresentsCurve D L)(i : L.support ⊆ U)
    (W : FramedSurface) (w : W = pullbackMovie L (Function.uncurry d.inv))
    (t)(k : t ∈ Icc a b) :
    ∃E : D.Realization, E.curve = (W.slice t).curve ∧ E.toCurve = f t ∧ E.fromCurve = d.inv t := by
 cases w
 refine ⟨⟨f t, _, d.inv t,
   (d.invertible t).smooth.continuous.continuousOn,
   (d.invertible t).smooth_inverse.continuous.continuousOn, ?_, ?_,
   ⟨fun _ _ => (d.invertible t).left_inv _, fun _ _ => (d.invertible t).right_inv _⟩, ?_⟩, rfl, rfl, rfl⟩
 · rw[p.1]
   intro v h
   change (d.invertible t).inverse _ ∈ L.support
   rw[(d.invertible t).left_inv];exact h
 · rw [p.1]; exact fun _ h => h
 intro v z
 rw [p.1, ←Finset.mem_coe, p.2.1]
 change v ∈ L.support ∧ z ∈ L.support ∧ v.1 = z.1 ∧ _ ↔ _
 constructor
 · rintro ⟨m, n, e, j, h⟩
   have l := (g.ties v z (i m) (i n) _ k).mp ⟨Prod.ext e j, h⟩
   exact ⟨m, n, congrArg (Prod.fst (β := ℝ)) l.1, congrArg Prod.snd l.1, l.2⟩
 rintro ⟨m, n, e, j, h⟩
 have l := (g.ties v z (i m) (i n) _ k).mpr ⟨Prod.ext e j, h⟩
 exact ⟨m, n, congrArg (Prod.fst (β := ℝ)) l.1, congrArg Prod.snd l.1, l.2⟩

open DiagramIsotopy

variable {t}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

lemma genericFraming (g : ProjectionPreserving f U a b) (d : DiffeomorphismFamily f)
    {σ : J→FramedCurve}{r}
    (p : PresentsCurve D (σ r))(i : (σ r).support ⊆ U)
    (h : ∀x, GenericFiberAt σ r x)
    (W : FramedSurface) (w : W = pullbackMovie (σ r) (Function.uncurry d.inv))
    (k : t ∈ Icc a b)
    (E : D.Realization)(e : E.curve = (W.slice t).curve ∧ E.toCurve = f t)
    (u : W.genericSlice t) :
    GenericFraming D E (W.slice t) := by
 let N := W.slice t
 let M := σ r
 let B := fun v => fderiv ℝ (f t) v
 have y(v) : M.conormal v = N.conormal (f t v) ∘L B v := by
   have G := fderiv_comp v ((d.invertible t).smooth_inverse.differentiable (by simp) (f t v))
         ((d.invertible t).smooth.differentiable (by simp) _)
   rw [show (d.invertible t).inverse ∘ f t = id from funext fun _ => (d.invertible t).left_inv _,
       fderiv_id] at G
   unfold N B;rw [w, slice_pullbackMovie _ d.back.smooth]
   simp only [FramedCurve.pullback, Function.uncurry, DiffeomorphismFamily.inv,
       (d.invertible t).left_inv]
   rw [ContinuousLinearMap.comp_assoc, ←G]
   rfl
 refine ⟨u, calibrate p h E _ e.1 ?_ ?_⟩
 · rintro ⟨v, z⟩ n
   have j := (E.crossing_iff.mp n)
   obtain ⟨m, t', l⟩ := g.preserves_orientation v (i (p.1 ▸ j.1)) _ k
   rw [←Finset.mem_coe, p.2.1] at n
   have q : B v = B z := g.same _ _ (i n.1) (i n.2.1) (Prod.ext n.2.2.1 n.2.2.2.1) _ k
   rw [p.2.2.1, e.2]
   change crossingOrientation (M.conormal v) (M.conormal z) = _
   rw [y, y z, ←q, ProjectionPreserving.crossingOrientation_eq _ _ _ m t' l]
 intro v n r'
 have h' : vx (N.conormal (E.toCurve v)) ≠ 0 := by
    intro z
    have i' : E.toCurve v ∈ N.support :=
      Eq.mp (congrArg (fun y => E.toCurve v ∈ y) (congrArg OrientedCurve.support e.1))
        (E.mapsTo_curve n)
    have q : RegularFiber E.curve (E.toCurve v).1→False :=
      fun c => r' ((E.invOn.1 n) ▸ E.mem_offCrossings c (show (E.toCurve v) ∈
            E.curve.support from E.mapsTo_curve n))
    have cl := ((u _).fold _ i' z).2.2.2
    refine r' ⟨n, ?_⟩
    have V : ∀{x}, x ∈ D.support→ E.toCurve x ∈ N.support :=
      fun {x} p => Eq.mp (congrArg (fun y => E.toCurve x ∈ y) (congrArg OrientedCurve.support e.1))
        (E.mapsTo_curve p)
    rintro (⟨⟨_,w⟩,z',rfl⟩|⟨⟨w,_⟩,z',rfl⟩)
    · obtain ⟨_, n2, k, l, s2⟩ := E.crossing_iff.mp z'
      exact s2.ne (congrArg Prod.snd (cl i'
         (k.symm ▸ (show (E.toCurve w).2 ∈ N.fiber (E.toCurve w).1 from V n2)) l))
    obtain ⟨n2, _, k, l, s2⟩ := E.crossing_iff.mp z'
    exact s2.ne (congrArg Prod.snd ((cl i'
       (k ▸ (show (E.toCurve w).2 ∈ N.fiber (E.toCurve w).1 from V n2)) l.symm).symm))
 rw[e.2] at h' ⊢
 obtain ⟨m, c, b⟩ := g.preserves_orientation v (i (p.1 ▸ n)) t k
 have q := (d.invertible t).smooth.differentiable (by simp) v |>.hasFDerivAt.fst
 refine ⟨q.differentiableAt, ?_⟩
 rw [q.fderiv]
 change 0 < vx (N.conormal (f t v))*(B v (tangent (M.conormal v))).1
 rw [y, tangent_transform _ _ m, mul_left_comm]
 exact mul_pos (mul_pos c b) (mul_self_pos.mpr h')

theorem exists_genericIsotopy (g : ProjectionPreserving f U a b) (d : DiffeomorphismFamily f)
   {σ : J→FramedCurve}{r : J}
    (p : PresentsCurve D (σ r))(i : (σ r).support ⊆ U)
    (h : ∀x, GenericFiberAt σ r x)
    (W : FramedSurface) (w : W = pullbackMovie (σ r) (Function.uncurry d.inv))
    (n : W.GenericMovie a b) :
    ∃m, GenericIsotopy D m W a b ∧
     ∀t ∈ Icc a b, (m t).toCurve = f t ∧ (m t).fromCurve = d.inv t := by
 let m (t) :=
   if u : t ∈ Icc a b then (exists_realization g d p i W w t u).choose else identityRealization _ p
 have v (t)(u : t ∈ Icc a b) : (m t).curve = (W.slice t).curve ∧
         (m t).toCurve = f t ∧ (m t).fromCurve = d.inv t := by
    unfold m;rw[dite_eq_left u];exact (exists_realization g d p i W w t u).choose_spec
 have j t (u : t ∈ Icc a b) := genericFraming g d p i h W w u (m t)
    ⟨(v t u).1, (v t u).2.1⟩
 refine ⟨m, ⟨⟨fun t u => (v _ u).1, ?_, ?_⟩, ColorDetermination.has_localArc p.1 h, n.span,
       j a (left_mem_Icc.mpr n.span.le) n.first,j b (right_mem_Icc.mpr n.span.le) n.last,?_,n.all⟩,
       fun _ u => (v _ u).2⟩
 · exact d.smooth.continuous.continuousOn.congr fun _ i => congrFun (v _ i.1).2.1 _
 · exact d.back.smooth.continuous.continuousOn.congr fun _ i => congrFun (v _ i.1).2.2 _
 intro t o
 exact ((n.often _ o).and_eventually (eventually_nhdsWithin_iff.mpr
   ((eventually_le_nhds o.2).mono fun {x} q (u : t < x) => show x ∈ Icc a b from ⟨o.1.trans u.le, q⟩))).mono fun _ e => j _ e.2 e.1

variable {m : ℝ→D.Realization}
open Lee.Diagram

lemma Festival.loopback {W}
  (e : GenericIsotopy D m W a b)
  (s : W.slice a = W.slice b)
  (h : EqOn (m a).toCurve (m b).toCurve D.support)
  (z : EqOn (m a).fromCurve (m b).fromCurve (W.slice b).support) :
  GenericIsotopy D (fun t => if t = b then m a else m t) W a b := by
 refine ⟨⟨?_, e.cont.congr ?_, e.home.congr ?_⟩, e.localArc, e.lt,
     ite_eq_right e.lt.ne |>.symm ▸ e.start_generic,
       (ite_eq_left rfl).symm ▸ (s ▸ e.start_generic), ?_, e.projectable⟩
 · intro t d;by_cases i : t = b
   · simp [i, ←s, e.curve_eq_slice _ (left_mem_Icc.mpr e.lt.le)]
   simp [i, e.curve_eq_slice _ d]
 · rintro ⟨t, y⟩ i;by_cases p : t = b
   · subst t; simpa using h i.2
   simp [p]
 · rintro ⟨t, y⟩ i;by_cases p : t = b
   · subst t; simpa using z i.2
   simp [p]
 intro t i
 exact (e.frequently_generic _ i).mono fun q k => by
    by_cases p : q = b
    · subst q;simpa [←s] using e.start_generic
    simpa [p] using k

theorem identity_map (d : DiffeomorphismFamily f) (e : ProjectionPreserving f U a b)
    (left : EqOn (f a) id U) (right : EqOn (f b) id U)
    (u : L.support ⊆ U) (v : L.ZeroOffSupport) (l : L.regular) (ne : L.generic) (t : a < b) :
 ∃x, ClosedMovieMap (pullbackMovie L (Function.uncurry d.inv)) a b (MovieMap.identity x) := by
 have s : AdmissibleMovie (pullbackMovie L (Function.uncurry d.inv)) a b :=
   ⟨fun z _ => regular_pullbackMovie l d.back z, t,
    show FramedCurve.generic _ from (pullbackMovie_id d u v e.op left).symm ▸ ne,
    show FramedCurve.generic _ from (pullbackMovie_id d u v e.op right).symm ▸ ne⟩
 obtain ⟨M, i, m, h, q⟩ := CurvePerturbation.exists_generic_pullback l U e.op u d.back s
 have s':=h.symm.first
 let W := pullbackMovie M (Function.uncurry d.inv)
 let σ := framedSlices (fun _ : ℝ => W)
 have j : W.slice a = M := pullbackMovie_id d i (m v) e.op left
 have k : W.slice b = M := pullbackMovie_id d i (m v) e.op right
 have z := (s'.regularSlab a (left_mem_Icc.mpr t.le))
 have pins(x): GenericFiberAt σ (0,a) x:=z.genericFiberAt _ (q.first x)
 obtain ⟨D, p⟩ := exists_curvePresentation pins z.upperCompact.compact
 obtain ⟨A, g, G⟩ :=
   e.exists_genericIsotopy d p (show (W.slice a).support ⊆ U from j ▸ i) pins W
     (congrArg (pullbackMovie · _) j.symm) q
 let T := j.trans k.symm
 have Da : D.support = M.support := p.1.trans (congrArg FramedCurve.support j)
 have q : EqOn (A a).toCurve (A b).toCurve D.support := by
    rw [(G a (left_mem_Icc.mpr t.le)).1, (G b (right_mem_Icc.mpr t.le)).1, Da]
    exact (left.mono i).trans (right.symm.mono i)
 have q' : EqOn (A a).fromCurve (A b).fromCurve (W.slice b).support := by
    rw [(G a (left_mem_Icc.mpr t.le)).2, (G b (right_mem_Icc.mpr t.le)).2, k]
    exact fun {x} hx =>
     Eq.trans ((d.invertible a).bijective.1 (((d.invertible a).right_inv x).trans (left (i hx)).symm))
       ((d.invertible b).bijective.1 ((right (i hx)).trans ((d.invertible b).right_inv x).symm))
 obtain ⟨x, c, r⟩ := exists_closedMovieMap (Festival.loopback g T q q') s'
 rw[ite_eq_right t.ne, ite_eq_left rfl] at r
 refine ⟨x.source, ?_⟩
 have w := c.isotopy_invariant h
 exact Eq.mp (congrArg (ClosedMovieMap _ _ _) (identity_of_loop g.start_generic.2 r)) w

end ProjectionPreserving

end

end OAI.Geometry.Skein.Projection
