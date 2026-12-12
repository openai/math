import OAI.Geometry.Skein.Projection.ProjectionIsotopy

/-!
The homological degree of a colored link is independent of the isotopy used to make its projection
generic.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

def ClosedReading (L : FramedCurve) (x : ClosedWord) :=
  ∃l r : ℝ, (∀v ∈ L.support, v.1 ∈ Ioo l r) ∧ ReadsMovie L.curve l r x

def closedWord (L : FramedCurve) : ClosedWord :=
  if h : ∃x, ClosedReading L x then h.choose else emptyWord

namespace ClosedReading
variable {L : FramedCurve} {x y : ClosedWord}

lemma enlarge {l r : ℝ} (h : ∀v ∈ L.support, v.1 ∈ Ioo l r) (t : ReadsMovie L.curve l r x)
  {c d} (i : c < l) (j : r < d) : ReadsMovie L.curve c d x := by
   have p := (empty_elementaryStrip (S := L.curve)
      (eq_empty_of_forall_notMem fun z k => ((h _ k.1).1.not_ge
        ((show z.1 ∈ Icc _ _ from uIcc_of_lt i ▸ k.2).2))) i).reads
   have q := (empty_elementaryStrip (S := L.curve)
      (eq_empty_of_forall_notMem fun z k => ((h _ k.1).2.not_ge
         ((show z.1 ∈ Icc _ _ from uIcc_of_lt j ▸ k.2).1))) j).reads
   simpa [show emptyWord.cat x = x from rfl, emptyWord] using ReadsMovie.append
     (ReadsMovie.append p t) q

lemma unique (h : ClosedReading L x) (k : ClosedReading L y) : x = y := by
   obtain ⟨l, r, h, t⟩ := h; obtain ⟨u, v, k, s⟩ := k
   obtain ⟨i, j, p, q⟩ := ClosedTiling.enlarge (l := min l u) (r := max r v)
   exact ReadsStates.word_eq (enlarge h t (p.trans_le (min_le_left ..))
       (lt_of_le_of_lt (le_max_left ..) q)) (enlarge k s
          (p.trans_le (min_le_right ..)) (lt_of_le_of_lt (le_max_right ..) q))

lemma eq_closedWord (h : ClosedReading L x) : x = closedWord L := by
   unfold closedWord
   rw [dite_eq_left (c := ∃x, ClosedReading L x) ⟨_, h⟩]
   exact unique h (show ∃x, ClosedReading L x from ⟨_, h⟩).choose_spec

end ClosedReading

variable {W : FramedSurface} {a b : ℝ} {x : ClosedMap}

lemma ClosedTiling.ends {s} (h : ClosedTiling s W a b x) :
  ClosedReading (W.slice a) x.source ∧ ClosedReading (W.slice b) x.target := by
 obtain ⟨l, r, t, k⟩ := h
 have d u (y : u ∈ Icc a b)(v)(e : v ∈ (W.slice u).support) : v.1 ∈ Ioo l r :=
      ⟨t.1 (u, v) ⟨y, e⟩, t.2 _ (show (u, v) ∈ W.slab _ _ from ⟨y, e⟩)⟩
 exact ⟨⟨_, _, d a (left_mem_Icc.mpr k.lt.le), k.realizesMap.south⟩,
     _, _, d b (right_mem_Icc.mpr k.lt.le), k.realizesMap.north⟩

lemma ClosedMovieMap.ends (h : ClosedMovieMap W a b x) :
    x.source = closedWord (W.slice a) ∧ x.target = closedWord (W.slice b) := by
 obtain ⟨f, d, h⟩ := exists_localizedPerturbation h
 rw [←slice_pullback_eq (p := 1) W d.smooth (t := a) (fun v => d.fixedOutside _ _ left_notMem_Ioo
       one_mem_unitSegment),
   ←slice_pullback_eq (p := 1) W d.smooth (t := b) (fun v => d.fixedOutside _ _ right_notMem_Ioo one_mem_unitSegment)]
 exact ⟨h.ends.1.eq_closedWord, h.ends.2.eq_closedWord⟩

def constantMovie (L : FramedCurve) := pullbackMovie L Prod.snd

lemma slice_constantMovie (L : FramedCurve) (t) : (constantMovie L).slice t = L := by
  rw [constantMovie, slice_pullbackMovie _ contDiff_snd]
  cases L
  simp [FramedCurve.pullback]

lemma ClosedMovieMap.constantMovie {L : FramedCurve} (u : L.ZeroOffSupport) (k : L.regular)
  (m : L.generic) (r : a < b) : ClosedMovieMap (_root_.OAI.Geometry.Skein.Projection.constantMovie
      L) a b (MovieMap.identity (closedWord L)) := by
  let d : DiffeomorphismFamily (J := ℝ) (E := Space) (fun _ v => v) := DiffeomorphismFamily.id

  have g : HeightPreservingLoop (fun _ v => v) univ a b :=
    ⟨isOpen_univ, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ x _ => fderiv_fun_id,
     fun _ _ _ _ h g _ _ => ⟨h, g⟩, fun _ _ _ _ _ _ _ _ _ => id⟩
  obtain ⟨x, y⟩ := HeightPreservingLoop.identity_map d g (subset_univ _) u k m r
  have e : Function.uncurry d.inv = Prod.snd := funext fun x => (d.invertible x.1).right_inv x.2
  rw[e] at y
  have i : x = closedWord (L) :=
    (slice_constantMovie L a ▸ (show x = closedWord ((Projection.constantMovie L).slice a) from y.ends.1))
  exact i ▸ y

/-- Marked normalized label. -/
structure GenericLink where
 curve : FramedCurve
 zeroOffSupport : curve.ZeroOffSupport
 regular : curve.regular
 generic : curve.generic

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

/-- Positive homothet. -/
def dilation {E : Type}[AddCommGroup E][Module ℝ E] (t : ℝ) (v : E) : E→E := fun x => t • x + v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smooth_dilation (t : ℝ) (v : E) : ContDiff ℝ ∞ (dilation t v) := by
  unfold dilation;fun_prop

lemma fderiv_dilation (t : ℝ) (v x : E) :
 fderiv ℝ (dilation t v) x = t • (ContinuousLinearMap.id ℝ E) :=
    ((t • (ContinuousLinearMap.id ℝ E)).hasFDerivAt.add_const v).fderiv

lemma dilation.f {t : ℝ} (h : t ≠ 0) (v : E) : SmoothInvertible (dilation t v) := by
 have r(x):dilation t v (t⁻¹ • (x-v))=x:=by simp [dilation,smul_smul,mul_inv_cancel₀ h]
 refine ⟨smooth_dilation .., ⟨Function.LeftInverse.injective (g := fun x => t⁻¹ • (x-v)) ?_,
         fun x => ⟨_, r _⟩⟩, ?_⟩
 · simp [Function.LeftInverse, dilation, smul_smul, inv_mul_cancel₀ h]
 intro x; rw [fderiv_dilation]
 exact fun y => ⟨t⁻¹ • y, by simp [smul_smul, inv_mul_cancel₀ h]⟩

namespace FramedCurve
variable {L : FramedCurve} {t : ℝ}

lemma generic_dilation (h : t ≠ 0) (v : Space) (z : L.generic) :
   (L.pullback (dilation t v)).generic := by
 let g := dilation t v; let M := L.pullback g
 have fr(x) : M.conormal x = t • L.conormal (g x) := by
    ext1 <;> simp [M, FramedCurve.pullback, fderiv_dilation, g]
 have vec(x) : tangent (M.conormal x) = (t*t) • tangent (L.conormal (g x)) := by
    rw [fr]; ext <;>simp [tangent, det, vx, vy, vz] <;> ring
 have X(x) : vx (M.conormal x) = t*t*vx (L.conormal (g x)) := by
    rw[←show (tangent _).1 = vx (M.conormal x) from rfl, vec];rfl
 have Y(x) : vy (M.conormal x) = t*t*vy (L.conormal (g x)) := by
    rw[←show (tangent _).2.1 = vy (M.conormal x) from rfl, vec];rfl
 have S(x) : M.slope x = L.slope (g x) := by
    simp [slope, X, Y, mul_div_mul_left _ _ (mul_ne_zero h h)]
 have J(x : TransversePlane) : ((dilation t v.2 x).1) = t*x.1+v.2.1 := rfl

 let j := (dilation.f h v.2).bijective.1
 intro a
 change GenericAt M a
 apply GenericAt.mk
 · intro x i n
   have nb : vx (L.conormal (g (a, x))) = 0 := eq_zero_of_ne_zero_of_mul_left_eq_zero
      (mul_ne_zero h h) ((X (a, x)).symm.trans n)
   obtain ⟨w, ⟨m, c, r, l⟩, b, p⟩ := (z (t*a+v.1)).fold (dilation t v.2 x) i nb
   refine ⟨by rw [Y];exact mul_ne_zero (mul_ne_zero h h) w,
    ⟨(t*t) • (m ∘ g), ?_, ?_, ?_⟩, ?_,
      fun y k u o q=>j (p k o (by simp [J,q]))⟩
   · exact DifferentiableAt.const_smul (c.comp (a, x)
       ((smooth_dilation t v).differentiable (by simp) _)) (t*t)
   · exact ((smooth_dilation t v).continuous.continuousAt.eventually r).mono fun y k u => by
        simp only [Pi.smul_apply, Function.comp_apply]; rw [X, k u, smul_eq_mul]
   · have d : HasFDerivAt g (t • ContinuousLinearMap.id _ _) (a, x) :=
        (fderiv_dilation t v (a, x)) ▸ ((smooth_dilation t v).differentiable (by simp) _).hasFDerivAt
     rw [((c.hasFDerivAt.comp (a, x) d).const_smul (t*t)).fderiv, vec]
     simp [h];exact l
   intro y k r
   rw[X]
   exact mul_ne_zero (mul_ne_zero h h) (b _ k (j.ne r))
 intro x y i n d q
 obtain ⟨m, z⟩ := (z (t*a+v.1)).crossing (dilation t v.2 x) _ i n (j.ne d) (by simp [J, q])
 rw [S, S]
 exact ⟨m, fun u i k l w p s v => z _ i (j.ne k) (j.ne l) _ p (j.ne s) (by simp [v])⟩

end FramedCurve

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

def spatialDilation (s : ℝ→ℝ) (f : ℝ→Space) (p : SpaceTime) : SpaceTime :=
   (p.1, dilation (s p.1) (f p.1) p.2)

def FramedSurface.adjust (W : FramedSurface) (s : ℝ→ℝ) (f : ℝ→Space) :=
  W.pullback (spatialDilation s f)

variable {s : J→ℝ→ℝ} {f : J→ℝ→Space}
variable {σ : J→FramedSurface} {j : J} {a b : ℝ}

omit [FiniteDimensional ℝ J] in
lemma spatialDilation.locallyInvertible {t}
     (p : SmoothNear (Function.uncurry s) (j, t)) (q : SmoothNear (Function.uncurry f) (j, t))
     (v : Space) :
    SmoothNear (fun y : J×SpaceTime => spatialDilation (s y.1) (f y.1) y.2) (j, t, v) := by
  let r := fun y : J×SpaceTime => (y.1, y.2.1)
  have h:ContDiff ℝ ∞ r:=by unfold r; fun_prop
  exact (h.continuous.continuousAt (x := (j, t, v))|>.eventually (p.and q)).mono fun y e =>
    contDiffAt_snd.fst.prodMk
      (((e.1.comp _ h.contDiffAt).smul contDiffAt_snd.snd).add
         (e.2.comp _ h.contDiffAt))

omit [FiniteDimensional ℝ J] in
lemma slice_spatialDilation {W : FramedSurface} {t}
     (p : SmoothNear (Function.uncurry s) (j, t)) (q : SmoothNear (Function.uncurry f) (j, t)) :
   (W.adjust (s j) (f j)).slice t =
     (W.slice t).pullback (dilation (s j t) (f j t)) := by
 refine congr (congrArg FramedCurve.mk rfl) (funext fun x => ?_)
 let d := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
 let b := (spatialDilation.locallyInvertible p q x).self_of_nhds.comp (t, x)
     ((contDiffAt_const (c := j)).prodMk contDiffAt_id)
 have D :=
   ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)).comp x
     (((smooth_dilation (s j t) (f j t)).differentiable (by simp) x).hasFDerivAt)
 have w := ((((b.differentiableAt (by simp)).hasFDerivAt).comp x d).unique D)
 exact congrArg (ContinuousLinearMap.comp _) w

def inverseDilation (t : ℝ) (v z : E) := t⁻¹ • (z-v)

lemma inverseDilation.left {t : ℝ} (n : t ≠ 0) (v z : E) :
    inverseDilation t v (dilation t v z) = z := by
 simp [inverseDilation, dilation, smul_smul, n]

omit [FiniteDimensional ℝ J] in
lemma RegularSlice.adjust {t} (h : RegularSlice σ j t)
     (n : s j t ≠ 0)(p : SmoothNear (Function.uncurry s) (j, t))
       (q : SmoothNear (Function.uncurry f) (j, t)) :
  RegularSlice (fun r => (σ r).adjust (s r) (f r)) j t := by
 apply RegularSlice.of_framedLocus
 · intro v
   let I := fun x : SpaceTime => (x.1, inverseDilation (s j x.1) (f j x.1) x.2)
   let G := spatialDilation (s j) (f j)
   have w := p.self_of_nhds.comp t (contDiffAt_const.prodMk contDiffAt_id)
   have m := q.self_of_nhds.comp t (contDiffAt_const.prodMk contDiffAt_id)

   refine (h.framedLocus _).pullback (r := id)
    (Eventually.of_forall fun _ => contDiffAt_id) (l := fun r => spatialDilation (s r) (f r)) (spatialDilation.locallyInvertible p q v) ?_
   apply LinearMap.injective_iff_surjective.mp
   have y : DifferentiableAt ℝ I (G (t, v)) := by
     have l : DifferentiableAt ℝ (s j ∘ Prod.fst) (G (t, v)) :=
       (w.differentiableAt (by simp)).comp (G (t, v)) differentiableAt_fst
     have z : DifferentiableAt ℝ (f j ∘ Prod.fst) (G (t, v)) :=
       (m.differentiableAt (by simp)).comp _ differentiableAt_fst
     have n : (s j ∘ Prod.fst) (G (t, v)) ≠ 0 := n
     exact differentiableAt_fst.prodMk ((l.inv n).smul (differentiableAt_snd.sub z))
   have e := fderiv_comp (t, v) y
    (show DifferentiableAt ℝ G (t, v) from
      (((spatialDilation.locallyInvertible p q v).self_of_nhds.comp (t,v) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)))
   rw [(show I ∘ G=ᶠ[𝓝 (t, v)]id from
         (continuousAt_fst.eventually (w.continuousAt.eventually
          (isOpen_ne.mem_nhds n))).mono fun x z => Prod.ext rfl (inverseDilation.left z _ _)).fderiv_eq, fderiv_id] at e
   exact Function.LeftInverse.injective fun x => (DFunLike.congr_fun e.symm x)
 obtain ⟨K, c, u⟩ := h.upperCompact.locally_compact_bound
 let I := fun z : J×ℝ => inverseDilation (s z.1 z.2) (f z.1 z.2)
 obtain ⟨M, b, i⟩ := exists_compact_superset (c.image
    (show Continuous (I (j,t)) from by unfold I inverseDilation;fun_prop))
 refine ⟨M, b, ?_⟩
 have w := (p.self_of_nhds.continuousAt.inv₀ n)
 have r := q.self_of_nhds.continuousAt
 filter_upwards [u, p.self_of_nhds.continuousAt.eventually (isOpen_ne.mem_nhds n),
    UpperCompactAt.near_uniform (P := fun z x => I z x ∈ M) c fun x y =>
      (show ContinuousAt (Function.uncurry I) ((j, t), x) from
        (w.comp (f := Prod.fst) (x := ((j, t), x)) continuousAt_fst).smul (continuousAt_snd.sub (r.comp (f := Prod.fst) (x := ((j, t), x)) continuousAt_fst))).eventually
        (mem_interior_iff_mem_nhds.mp (i (mem_image_of_mem _ y)))]
    with z a d k
 intro x y
 exact (show I z (dilation (s z.1 z.2) (f z.1 z.2) x) = x from inverseDilation.left d _ _) ▸ k _
   (a y)

omit [FiniteDimensional ℝ J] in
lemma RegularMovie.adjust (h : RegularMovie σ j a b)
    (c : ∀t ∈ Icc a b, s j t ≠ 0)
    (d : ∀t ∈ Icc a b, SmoothNear (Function.uncurry s) (j, t))
    (e : ∀t ∈ Icc a b, SmoothNear (Function.uncurry f) (j, t)) :
 RegularMovie (fun r => (σ r).adjust (s r) (f r)) j a b := by
 refine ⟨fun t i => (h.regularSlab _ i).adjust (c _ i) (d _ i) (e _ i), h.span, ?_, ?_⟩
 · unfold FramedSurface.genericSlice; let i := left_mem_Icc.mpr h.span.le
   rw [slice_spatialDilation (d _ i) (e _ i)]
   exact FramedCurve.generic_dilation (c _ i) _ h.begin
 unfold FramedSurface.genericSlice;let i := right_mem_Icc.mpr h.span.le
 rw [slice_spatialDilation (d _ i) (e _ i)]
 exact FramedCurve.generic_dilation (c _ i) _ h.end_

lemma PathCondition.adjust {W : FramedSurface} {s : ℝ→ℝ} {f : ℝ→Space}
   (h : AdmissibleMovie W a b)
   (c : ∀t ∈ Icc a b, 0 < s t)
   (d : ∀t ∈ Icc a b, SmoothNear s t)
   (e : ∀t ∈ Icc a b, SmoothNear f t) :
 (movieCondition a b).ConnectedBy W (W.adjust s f) := by
 let r : ℝ→ℝ→ℝ := fun z x => z*s x+(1-z)
 let l : ℝ→ℝ→Space := fun z x => z•f x
 refine ⟨fun z => W.adjust (r z) (l z), fun p i =>
    RegularMovie.adjust (σ := fun _ => W) (s := r) (f := l) h.sits ?_ ?_ ?_, ?_, ?_⟩
 · intro t u;unfold r
   rcases lt_or_eq_of_le i.1 with m|b
   · exact (add_pos_of_pos_of_nonneg (mul_pos m (c _ u)) (sub_nonneg.mpr i.2)).ne'
   rw[←b];simp
 · exact fun t u => (continuousAt_snd.eventually (d _ u)).mono fun y j =>
      (contDiffAt_fst.mul (j.comp _ contDiffAt_snd)).add (contDiffAt_const.sub contDiffAt_fst)
 · exact fun t u => (continuousAt_snd.eventually (e _ u)).mono fun y j =>
      contDiffAt_fst.smul (j.comp _ contDiffAt_snd)
 · dsimp only;rw [FramedSurface.adjust, show spatialDilation (r 0) (l 0) = fun x => x from funext fun x => by
        simp [spatialDilation, r, l, dilation], FramedSurface.pullback_id]
 dsimp only;rw [show r 1=s from funext fun x=> by simp [r],
   show l 1=f from funext fun x=> by simp [l]]

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

def hasStripDegree (L : FramedCurve) (f : Space→Bool) (l r : ℝ) (m : ℤ) :=
  ∃x : ClosedWord, ∃i, ColoredReading L.curve f l r x i ∧ homDegree x i = m

variable {L : FramedCurve} {f : Space→Bool} {l r a : ℝ} {m n : ℤ}

lemma hasStripDegree.plus (p : hasStripDegree L f l a m) (q : hasStripDegree L f a r n) :
    hasStripDegree L f l r (m+n) := by
 obtain ⟨x, i, h, rfl⟩ := p;obtain ⟨y, j, w, rfl⟩ := q
 obtain ⟨k, s, rfl, rfl⟩ := exists_append_coloring h w
 refine ⟨_, _, s, neg_inj.mp ?_⟩
 rw[←(mixedSum_congruence ..).2, neg_add, ←(mixedSum_congruence ..).2, ←(mixedSum_congruence ..).2]
 simp [mixedSum, colors_append]

lemma hasStripDegree.empty (p : L.curve.band l r=∅) (e : l < r) : hasStripDegree L f l r 0 := by
 obtain ⟨i, j⟩ := (empty_elementaryStrip p e).exists_mark (g := f) (by rw[p];exact continuousOn_empty _)
 exact ⟨_, _, j, rfl⟩

lemma hasStripDegree.single (p : hasStripDegree L f l r m) (q : hasStripDegree L f l r n)
    (t : ContinuousOn f L.support) :
    m = n := by
 obtain ⟨x, i, h, rfl⟩ := p;obtain ⟨y, j, w, rfl⟩ := q
 cases h.1.word_eq w.1
 have e := t.mono (show L.curve.band l r ⊆ L.support from inter_subset_left)
 cases (h.state_eq_iff_colors_eq e w e).mpr (fun _ _ => rfl)
 rfl

def HasColoredDegree (L : FramedCurve) (f : Space→Bool) (m : ℤ) :=
  ∃l r, (∀v ∈ L.support, v.1 ∈ Ioo l r) ∧ hasStripDegree L f l r m

lemma hasStripDegree.grow (p : hasStripDegree L f l r m)
 (h : ∀v ∈ L.support, v.1 ∈ Ioo l r){c d : ℝ}(i : c < l)(j : r < d) : hasStripDegree L f c d m := by
 have y : L.curve.band c l=∅:=eq_empty_of_forall_notMem fun z k => ((h _ k.1).1.not_ge
        ((show z.1 ∈ Icc _ _ from uIcc_of_lt i ▸ k.2).2))
 have z : L.curve.band r d=∅:=eq_empty_of_forall_notMem fun z k => ((h _ k.1).2.not_ge
         ((show z.1 ∈ Icc _ _ from uIcc_of_lt j ▸ k.2).1))
 simpa only [zero_add, add_zero] using ((hasStripDegree.empty y i).plus p).plus
   (hasStripDegree.empty z j)

lemma HasColoredDegree.single (h : HasColoredDegree L f m) (k : HasColoredDegree L f n)
    (t : ContinuousOn f L.support) :
    m = n := by
   obtain ⟨l, r, h, j⟩ := h; obtain ⟨u, v, k, s⟩ := k
   obtain ⟨i, g, p, q⟩ := ClosedTiling.enlarge (l := min l u) (r := max r v)
   exact hasStripDegree.single (j.grow h (p.trans_le (min_le_left ..))
       (lt_of_le_of_lt (le_max_left ..) q)) (s.grow k
          (p.trans_le (min_le_right ..)) (lt_of_le_of_lt (le_max_right ..) q)) t

lemma HasColoredDegree.even (h : HasColoredDegree L f m) : 2∣m := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact closed_even rfl rfl ..

lemma AdmissibleMovie.counts {W : FramedSurface} {a b : ℝ} (p : AdmissibleMovie W a b)
    (f : SpaceTime→Bool) (e : ContinuousOn f (W.slab a b)) :
  ∃m, HasColoredDegree (W.slice a) (fun v => f (a, v)) m ∧ HasColoredDegree (W.slice b)
    (fun v => f (b, v)) m := by
 obtain ⟨g, u, t, ⟨l, r, w, k⟩, _⟩ := exists_generic_movie p
 have h := k.realizesMap
 let q := f ∘ (g 1)
 have y : ContinuousOn q ((W.pullback (g 1)).rectangle a b l r) := by
    refine e.comp (show Continuous
        (g 1) by exact (u.invertible _ one_mem_unitSegment).smooth.continuous).continuousOn
       (fun z t => ⟨?_, t.1.2⟩)
    by_cases j : (g 1 z).1 ∈ Ioo a b
    · exact Ioo_subset_Icc_self j
    rw[(u.invertible _ one_mem_unitSegment).bijective.1 (u.fixedOutside 1 _ j one_mem_unitSegment)]
    exact t.1.1

 have side {t : ℝ}(i : t ∈ Icc a b) :
     ContinuousOn (fun v => q (t, v)) (((W.pullback (g 1)).slice t).curve.band l r) ∧
       ∀v ∈ ((W.pullback (g 1)).slice t).support, v.1 ∈ Ioo l r :=
    ⟨y.comp (continuous_const.prodMk continuous_id |>.continuousOn)
        (fun _ v => ⟨⟨i, v.1⟩, uIcc_of_lt h.wide ▸ v.2⟩), fun v m => ⟨w.1 _ ⟨i, m⟩, w.2 _ ⟨i, m⟩⟩⟩
 have A := side h.boundaryReadings.start_mem
 have B := side h.boundaryReadings.end_mem

 have v(t : ℝ)(i : t ∉ Ioo a b)(m) :
     HasColoredDegree ((W.pullback (g 1)).slice t) (fun v => q (t, v)) m→HasColoredDegree
       (W.slice t) (fun v => f (t, v)) m := by
    rw [slice_pullback_eq W u.smooth (fun _ => u.fixedOutside 1 _ i one_mem_unitSegment),
        show (fun v => q (t, v)) = (fun v => f (t, v)) from
       funext fun _ => congrArg _ (u.fixedOutside 1 (_, _) i one_mem_unitSegment)]
    exact id

 obtain ⟨_, j⟩ := h.south.exists_coloredReading A.1
 obtain ⟨_, l'⟩ := h.north.exists_coloredReading B.1
 exact ⟨_, v _ left_notMem_Ioo _ ⟨_, _, A.2, _, _, j, rfl⟩,
      v _ right_notMem_Ioo _ ⟨_, _, B.2, _, _, l',
        (h.degree_eq (f := q) ⟨y, j, l'⟩).symm⟩⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

abbrev regularOnSlab(W : FramedSurface) := RegularSlab (fun _ : ℝ => W) 0

abbrev SpatialFamily := ℝ→Space→Space

structure GenericizingIsotopy (L : FramedCurve) (g : SpatialFamily) : Prop where
  diffeomorphismFamily : DiffeomorphismFamily g
  start_id : g 0 = id
  generic_end : (L.pullback (g 1)).generic

variable {L Z : FramedCurve} {g h : SpatialFamily}

lemma FramedCurve.id_eq (L : FramedCurve) : L.pullback id = L := by cases L;simp[pullback]

lemma genericizingIsotopy_id (w : L.generic) : GenericizingIsotopy L (fun _ => id) :=
 ⟨DiffeomorphismFamily.id, rfl, (L.id_eq).symm ▸ w⟩

lemma find_genericizingIsotopy (l : L.regular) (U) (o : IsOpen U) (j : L.support ⊆ U) :
    ∃g, GenericizingIsotopy L g ∧ ∀t x, x ∉ U→g t x = x := by
 obtain ⟨θ, _, _, _, f, w, n, t, ⟨_, _, r⟩, k⟩ := FramedCurve.exists_generic_perturbation l _ o j
 obtain ⟨q, e, s⟩ := ((mem_closure_iff_frequently.mp (k.dense (0 : θ))).and_eventually
    (UpperCompactAt.near_uniform (P := fun x v => SmoothInvertible (f (v • x))) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
       fun v _ => (continuousAt_snd.smul (continuousAt_fst (p := ((0 : θ), v)))).eventually
         (smul_zero (A := θ) v ▸ t))).exists
 let z := Real.smoothTransition

 refine ⟨fun p => f (z p • q), ⟨⟨fun p => s _ ⟨Real.smoothTransition.nonneg _,
         Real.smoothTransition.le_one _⟩,
    w.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const).prodMk contDiff_snd)⟩,
     ?_, ?_⟩, fun _ _ a => r _ _ fun i => a i.1⟩
 · dsimp [z]; rw[Real.smoothTransition.zero, zero_smul, n];rfl
 dsimp [z]
 rw[Real.smoothTransition.one, one_smul]
 exact not_not.mp e

lemma interpolate_isotopies {a b : ℝ} (k : a < b) (i : DiffeomorphismFamily g)
    (s : DiffeomorphismFamily h) (d : g 0 = id) (r : h 0 = id) :
    ∃q, DiffeomorphismFamily q ∧ q a = g 1 ∧ q b = h 1 := by
 let t := fun m => (m-a)/(b-a)
 have c : ContDiff ℝ ∞ t := (contDiff_id.sub contDiff_const).div_const _
 have j : DiffeomorphismFamily (fun m => h (t m)) :=
   ⟨fun _ => s.invertible _, s.smooth.comp ((c.comp contDiff_fst).prodMk contDiff_snd)⟩
 have u : DiffeomorphismFamily (fun m => g (1-t m)) :=
   ⟨fun _ => i.invertible _, i.smooth.comp ((contDiff_const.sub (c.comp contDiff_fst)).prodMk
         contDiff_snd)⟩
 exact ⟨_, j.mul u, by simp [t, r], by simp [t, d, (sub_pos.mpr k).ne']⟩

variable {W : FramedSurface}

lemma regularSlice_of_pullback (q : DiffeomorphismFamily g) {t}
    (i : RegularSlice (fun _ : ℝ => W) 0 t) :
   RegularSlice (fun _ : ℝ => W.pullback (DiffeomorphismFamily.act g)) 0 t := by
   apply RegularSlice.of_framedLocus
   · intro v
     exact (i.framedLocus _).pullback (l := fun _ => DiffeomorphismFamily.act g) (x := (t, v))
       (r := fun _ : ℝ => (0 : ℝ)) (Eventually.of_forall fun _ => contDiffAt_const)
        (Eventually.of_forall fun _ => q.lift.smooth.contDiffAt.comp _ contDiffAt_snd) (q.lift.surjective_fderiv _)
   obtain ⟨K, m, e⟩ := i.upperCompact.locally_compact_bound
   let z : SpaceTime→Space := Function.uncurry q.inv
   refine ⟨z '' (Icc (t-1) (t+1) ×ˢ K), (isCompact_Icc.prod m).image q.back.smooth.continuous, ?_⟩
   filter_upwards [e, continuousAt_snd.eventually
     (eventually_ge_nhds (sub_one_lt t) |>.and (eventually_le_nhds (lt_add_one t)))]
      with p i j x h
   exact ⟨(p.2, g p.2 x), ⟨j, i h⟩, (q.invertible _).left_inv x⟩

lemma DiffeomorphismFamily.slice_pullback (d : DiffeomorphismFamily g) (W : FramedSurface) (t) :
    (W.pullback (act g)).slice t = (W.slice t).pullback (g t) := by
   refine congrArg (FramedCurve.mk _) (funext fun v => ?_)
   let j := (fiberDeriv_eq (d.lift.smooth.differentiable (by simp) (t, v)))

   apply ContinuousLinearMap.ext;intro x
   suffices w :
       fderiv ℝ (act g) (t, v) (0, x) = (0, fderiv ℝ (g t) v x) from congrArg
         (W.conormal (t, g t v)) w
   refine (DFunLike.congr_fun j x).symm.trans ?_
   change fderiv ℝ (fun w => (t, g t w)) v x = _
   exact DFunLike.congr_fun
     ((hasFDerivAt_const t v).prodMk ((d.invertible _).smooth.differentiable (by simp) v).hasFDerivAt).fderiv x

lemma hasColoredDegree_sameColor {f q} {m : ℤ}
    (h : HasColoredDegree L f m)(r : EqOn f q L.support) : HasColoredDegree L q m := by
    obtain ⟨_, _, k, _, _, p, j⟩ := h
    exact ⟨_, _, k, _, _, p.congr (r.mono inter_subset_left), j⟩

lemma equal_coloredDegree_at_ends
    {a b}{f : SpaceTime→Bool}
    (d : regularOnSlab W a b)(u : a < b)
    (s : GenericizingIsotopy (W.slice a) g)(t : GenericizingIsotopy (W.slice b) h)
    (z : ContinuousOn f (W.slab a b)) :
    ∃m, HasColoredDegree ((W.slice a).pullback (g 1)) ((fun x => f (a, x)) ∘ g 1) m ∧
         HasColoredDegree ((W.slice b).pullback (h 1)) ((fun x => f (b, x)) ∘ h 1) m := by
    obtain ⟨q, r, x, y⟩ :=
      interpolate_isotopies u s.diffeomorphismFamily t.diffeomorphismFamily s.start_id t.start_id
    rw[←x, ←y, ←r.slice_pullback, ←r.slice_pullback]
    exact AdmissibleMovie.counts ⟨fun _ m => regularSlice_of_pullback r (d _ m), u,
       show FramedCurve.generic _ by rw [r.slice_pullback _ a,x];exact s.generic_end,
       show FramedCurve.generic _ by rw [r.slice_pullback _ b,y];exact t.generic_end⟩ (f ∘ DiffeomorphismFamily.act q)
       (z.comp r.lift.smooth.continuous.continuousOn (fun _ p => ⟨p.1, p.2⟩))

def IsInvariantDegree (L : FramedCurve) (f : Space→Bool) (m : ℤ) :=
  ∀g, GenericizingIsotopy L g→HasColoredDegree (L.pullback (g 1)) (f ∘ g 1) m

variable {f q : Space→Bool} {m n : ℤ}

lemma IsInvariantDegree.single (u : L.regular) (j : ContinuousOn f L.support)
    (p : IsInvariantDegree L f m) (r : IsInvariantDegree L f n) :
    m = n := by
    obtain ⟨_, y, _⟩ := find_genericizingIsotopy u _ isOpen_univ (subset_univ _)
    exact (p _ y).single (r _ y) (j.comp (y.diffeomorphismFamily.invertible
          _).smooth.continuous.continuousOn
       (mapsTo_preimage _ _))

lemma IsInvariantDegree.even (u : L.regular) (p : IsInvariantDegree L f m) : 2∣m := by
    obtain ⟨_, y, _⟩ := find_genericizingIsotopy u _ isOpen_univ (subset_univ _)
    exact (p _ y).even

lemma IsInvariantDegree.color (p : IsInvariantDegree L f m) (r : EqOn f q L.support) :
    IsInvariantDegree L q m :=
    fun _ d => hasColoredDegree_sameColor (p _ d) (fun _ h => r h)

lemma coloredDegree_independent (e : GenericizingIsotopy L g) (w : GenericizingIsotopy L h)
    (u : L.regular)
   (j : ContinuousOn f L.support) :
   ∃m, HasColoredDegree (L.pullback (g 1)) (f ∘ g 1) m ∧ HasColoredDegree (L.pullback (h 1))
     (f ∘ h 1) m := by
   let W := constantMovie L
   have d : regularOnSlab W 0 1 := fun _ _ => regular_pullbackMovie u DiffeomorphismFamily.id _
   obtain ⟨_, x, y⟩ := equal_coloredDegree_at_ends (f := f ∘ Prod.snd) d zero_lt_one
     ((slice_constantMovie L 0).symm ▸ e)
     ((slice_constantMovie L 1).symm ▸ w)
     (j.comp continuous_snd.continuousOn (fun _ i => i.2))
   rw[slice_constantMovie] at x y
   exact ⟨_, x, y⟩

lemma invariantDegree_of_generic (e : GenericizingIsotopy L g) (u : L.regular)
   (j : ContinuousOn f L.support)(y : HasColoredDegree (L.pullback (g 1)) (f ∘ g 1) m) :
     IsInvariantDegree L f m := by
   intro h k
   obtain ⟨n, p, q⟩ := coloredDegree_independent e k u j
   cases p.single y (j.comp (e.diffeomorphismFamily.invertible _).smooth.continuous.continuousOn
      (mapsTo_preimage _ _))
   exact q

lemma exists_invariantDegree (u : L.regular) (j : ContinuousOn f L.support) :
    ∃m, IsInvariantDegree L f m := by
   obtain ⟨_, h, _⟩ := find_genericizingIsotopy u _ isOpen_univ (subset_univ _)
   obtain ⟨_, x, _⟩ := coloredDegree_independent h h u j
   exact ⟨_, invariantDegree_of_generic h u j x⟩

def coloredDegree(L : FramedCurve) (f : Space→Bool) : ℤ :=
  if h : ∃m, IsInvariantDegree L f m then h.choose else 0

lemma coloredDegree_spec (u : L.regular) (j : ContinuousOn f L.support) :
    IsInvariantDegree L f (coloredDegree L f) :=
    (show coloredDegree L f = (exists_invariantDegree u
          j).choose by simp [coloredDegree, exists_invariantDegree u j]).symm ▸
      (exists_invariantDegree u j).choose_spec

lemma coloredDegree.same (u : L.regular) (j : ContinuousOn f L.support)
  (r : EqOn f q L.support) : coloredDegree L f = coloredDegree L q :=
     IsInvariantDegree.single u j (coloredDegree_spec u j)
       ((coloredDegree_spec u (j.congr r.symm)).color r.symm)

theorem regularOnSlab.equal
     {a b}{w k : Space→Bool}
     (d : regularOnSlab W a b)(e : a < b)(u : (W.slice a).regular)(v : (W.slice b).regular)
     (z : SpaceTime→Bool)(s : ContinuousOn z (W.slab a b))
     (x : EqOn w (fun y => z (a, y)) (W.slice a).support)
     (t : EqOn k (fun y => z (b, y)) (W.slice b).support) :
   coloredDegree (W.slice a) w = coloredDegree (W.slice b) k := by
   obtain ⟨_, f, _⟩ := find_genericizingIsotopy u _ isOpen_univ (subset_univ _)
   obtain ⟨_, g, _⟩ := find_genericizingIsotopy v _ isOpen_univ (subset_univ _)
   have j(t)(p : t ∈ Icc a b) : ContinuousOn (fun y => z (t, y)) (W.slice t).support :=
       s.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨p, h⟩)
   obtain ⟨_, l, r⟩ := equal_coloredDegree_at_ends d e f g s
   let p := j _ (left_mem_Icc.mpr e.le)
   let m := j _ (right_mem_Icc.mpr e.le)
   exact (IsInvariantDegree.single u p ((coloredDegree_spec u (p.congr x)).color x)
       (invariantDegree_of_generic f u p l)).trans
         (IsInvariantDegree.single v m (invariantDegree_of_generic g v m r) ((coloredDegree_spec v (m.congr t)).color t))

end

end OAI.Geometry.Skein.Projection
