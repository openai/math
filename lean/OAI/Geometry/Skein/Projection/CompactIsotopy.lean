import OAI.Geometry.Skein.Projection.LinearIsotopy

/-!
Lift a compact spatial isotopy to the movie by a time cutoff and compare its action near the
vertices.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma DiffeomorphismFamily.pull {J R E : Type}
 [NormedAddCommGroup J][NormedSpace ℝ J]
 [NormedAddCommGroup E][NormedSpace ℝ E]
 [NormedAddCommGroup R][NormedSpace ℝ R]
 {F : J→E→E}{g : R→J} (k : DiffeomorphismFamily F)(u : ContDiff ℝ ∞ g) :
    DiffeomorphismFamily (F ∘ g) :=
 ⟨fun _ => k.invertible _, k.smooth.comp ((u.comp contDiff_fst).prodMk contDiff_snd)⟩

variable {f g : ℝ→Space→Space} {W : FramedSurface} {σ : ℝ→FramedSurface}
open DiffeomorphismFamily (act)

lemma RegularSlice.pullback_family {t p : ℝ} (j : RegularSlice σ p t) (d : DiffeomorphismFamily f) :
    RegularSlice (fun q => (σ q).pullback (act f)) p t := by
 obtain ⟨K, k, m⟩ := j.upperCompact.locally_compact_bound
 refine RegularSlice.of_framedLocus (fun v => FramedLocus.RegularAt.pullback (l := fun _ => act f)
     (r := _root_.id)
    (Eventually.of_forall fun _ => contDiffAt_id)
    (Eventually.of_forall fun _ => d.lift.smooth.contDiffAt.comp _ contDiffAt_snd)
    (j.framedLocus _) (d.lift.surjective_fderiv (t, v)))
   ⟨_, (isCompact_Icc.prod k).image d.back.smooth.continuous,
      (m.and (continuousAt_snd.eventually
        (Icc_mem_nhds (show t-1<t by simp) (lt_add_one t)))).mono fun z e v u=> ⟨(z.2,f z.2 v),⟨(show z.2∈Icc (t-1) (t+1) from e.2),e.1 u⟩,(d.invertible _).left_inv _⟩⟩

lemma slice_pullback_family {t : ℝ} (d : DiffeomorphismFamily f) :
 (W.pullback (act f)).slice t = (W.slice t).pullback (f t) := by
 unfold FramedSurface.slice FramedCurve.pullback FramedSurface.pullback
 refine congr (congrArg FramedCurve.mk rfl) (funext fun x => ?_)

 have y := fderiv_comp (𝕜 := ℝ) x (g := act f) (f := fun y => (t, _root_.id y))
      (d.lift.smooth.differentiable (by simp) _)
      (by fun_prop)
 rw [((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x)).fderiv] at y
 rw [show act f ∘ (fun z => (t, _root_.id z)) = fun z => (t, f t z) from rfl,
     ((hasFDerivAt_const t x).prodMk ((d.invertible t).smooth.differentiable (by simp) x).hasFDerivAt).fderiv] at y

 refine ContinuousLinearMap.ext (fun v => congrArg (W.conormal _)
    (show _ = (0, fderiv ℝ (f t) x v) from (DFunLike.congr_fun y v).symm))

lemma pullback_constant_family {L : FramedCurve} (d : DiffeomorphismFamily f) :
    (constantMovie L).pullback (act f) = pullbackMovie L (Function.uncurry f) := by
 refine FramedSurface.eq_of_agreeAt (fun p => ⟨Iff.rfl, ?_⟩)
 change _ = _ ∘L _
 rw[show Function.uncurry f = Prod.snd ∘ (act f) from rfl,
     fderiv_comp _ (by exact differentiableAt_snd) (d.lift.smooth.differentiable (by simp) _)]; rfl

lemma FramedCurve.pullback_id (L : FramedCurve) : L.pullback id = L := by
 unfold FramedCurve.pullback
 exact by cases L; simp

lemma isotopic_pullback {a b : ℝ} (s : RegularSlab (fun _ : ℝ => W) 0 a b) (q : a < b)
 (e : ∀t ∈ Icc a b, W.genericSlice t)
 (d : DiffeomorphismFamily f)(y : f b = _root_.id)
 (n : (W.pullback (act f)).genericSlice a) :
 (movieCondition a b).ConnectedBy
    (pullbackMovie (W.slice a) (Function.uncurry f))
    (W.pullback (act f)) := by
 let k := fun p => (W.pullback (toTime a p)).pullback (act f)
 refine ⟨k, fun p u => ?_, by
   unfold k
   rw [show toTime a 0 = freezeTime a from funext (by simp [toTime, freezeTime]),
       pullback_freezeTime, pullback_constant_family d],
   by unfold k;rw [show toTime a 1=fun p=>p from funext (by simp [toTime]),FramedSurface.pullback_id]⟩
 have j(t)(g : t ∈ Icc a b) : p*t+a-p*a ∈ Icc a b := by
    convert (convex_Icc a b g (left_mem_Icc.mpr q.le)
         u.1 (sub_nonneg.mpr u.2) (show p+(1-p)=1 by ring)) using 1
    ring_nf

 refine ⟨fun t g => RegularSlice.pullback_family (RegularSlice.timeRescaling (σ := fun _ => W)
    (RegularSlice.pull (r := fun _ => 0) (p := p) (Eventually.of_forall fun _ => contDiffAt_const)
          (s _ (j t g))) (e _ (j t g))) d, q, ?_, ?_⟩
 · change FramedCurve.generic _ at n
   rw [slice_pullback_family d] at n
   unfold k
   change FramedCurve.generic _
   rwa[slice_pullback_family d, slice_reparam, show p*a+a-p*a = a by ring]
 unfold k
 change FramedCurve.generic _
 rw [slice_pullback_family d, slice_reparam, y, FramedCurve.pullback_id]
 exact e _ (j _ (right_mem_Icc.mpr q.le))

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

def smoothCutoff (c t : ℝ) := Real.smoothTransition (2-(t/c*4)^2)

lemma contDiff_smoothCutoff (c : ℝ) : ContDiff ℝ ∞ (smoothCutoff c) :=
   Real.smoothTransition.contDiff.comp (by fun_prop)

variable {c p : ℝ}

lemma smoothCutoff_eq_zero {t:ℝ}(d:0<c)(e:c/2≤|t|):smoothCutoff c t=0:=by
 apply Real.smoothTransition.zero_of_nonpos
 rcases abs_cases t with h|h
 <;> have v := e
 <;> rw[h.1] at v
 · have g:1/2≤t/c:= by rw [le_div_iff₀ d];linarith
   nlinarith
 have g:t/c ≤ -1/2:= by rw[div_le_iff₀ d];linarith
 nlinarith

lemma smoothCutoff_eq_one {t:ℝ}(d:0<c)(e:|t|≤c/4):smoothCutoff c t=1:=by
 apply Real.smoothTransition.one_of_one_le
 have g:t/c ≤ 1/4:= by rw[div_le_iff₀ d];linarith[(abs_le.mp e).2]
 have h:-1/4 ≤ t/c:= by rw[le_div_iff₀ d];linarith[(abs_le.mp e).1]
 nlinarith

lemma smoothCutoff_eventually_one(d : 0 < c) : ∀ᶠ t in 𝓝 0, smoothCutoff c t = 1 :=
 ((continuousAt_id.abs (x:=(0:ℝ))).eventually (gt_mem_nhds (show |(0:ℝ)|<c/4 by
    simp;linarith) : ∀ᶠ t:ℝ in 𝓝 |(0:ℝ)|,t<c/4)).mono fun _ e=>smoothCutoff_eq_one d e.le

structure CompactIsotopy(f : ℝ→Space→Space) : Prop extends DiffeomorphismFamily f where
 fixedAtInfinity : ∀ᶠ v in cocompact Space, ∀p, f p v = v
 start : f 0 = id

namespace CompactIsotopy
variable {f : ℝ→Space→Space} (d : CompactIsotopy f)

lemma invId {p} (x : f p = id) : d.inv p = id := funext fun _ => by
  convert (d.invertible p).right_inv _
  exact (congrFun x _).symm

def reparam(f : ℝ→Space→Space) (c p : ℝ) : ℝ→Space→Space := f ∘ fun t => p*smoothCutoff c t

include d in
lemma reparam_smooth : DiffeomorphismFamily (reparam f c p) :=
  d.pull (contDiff_const.mul (contDiff_smoothCutoff c))

def inversePath(c p : ℝ) : ℝ→Space→Space := d.inv ∘ fun t => p*smoothCutoff c t

def ambientInverse(c p : ℝ) : SpaceTime→SpaceTime := DiffeomorphismFamily.act (d.inversePath c p)

lemma inversePath_smooth : DiffeomorphismFamily (d.inversePath c p) :=
  d.back.pull (contDiff_const.mul (contDiff_smoothCutoff c))

lemma ambientInverse_smooth (c) : DiffeomorphismFamily (d.ambientInverse c) :=
 ⟨fun _ => d.inversePath_smooth.lift, contDiff_snd.fst.prodMk
    (d.back.smooth.comp ((contDiff_fst.mul ((contDiff_smoothCutoff c).comp contDiff_snd.fst)).prodMk contDiff_snd.snd))⟩

lemma ambientInverse_zero (c) : d.ambientInverse c 0 = id := funext fun x => Prod.ext rfl
     (show d.inv (0*smoothCutoff c x.1) x.2 = x.2 by rw[zero_mul, d.invId d.start];rfl)

lemma inversePath_late {t}(h:0<c)(q:c/2≤|t|):d.inversePath c p t=id:=by
   unfold inversePath
   rw[Function.comp_apply, smoothCutoff_eq_zero h q, mul_zero, d.invId d.start]

lemma ambientInverse_cocompact (h : 0 < c) :
    ∀ᶠ x in cocompact SpaceTime, ∀p, d.ambientInverse c p x = x := by
 obtain ⟨K, k, j⟩ := mem_cocompact.mp d.fixedAtInfinity
 filter_upwards [(show IsCompact (Icc (-(c/2)) (c/2) ×ˢ K) from isCompact_Icc.prod
       k).compl_mem_cocompact] with x s p
 refine Prod.ext rfl (show d.inversePath _ _ _ _ = _ from ?_)
 by_cases t : x.1 ∈ Icc (-(c/2)) (c/2)
 · exact (d.invertible _).bijective.1 ((d.invertible _).right_inv _|>.trans
       (j (fun u => s ⟨t, u⟩) _).symm)
 exact congrFun (d.inversePath_late h (not_lt.mp (fun m => t (abs_le.mp m.le)))) _

lemma agree_late {b : ℝ} {W : FramedSurface} (h : 0 < c) :
    AgreeNearSlab W (W.pullback (d.ambientInverse c p)) c b := by
 intro t i
 filter_upwards [lt_mem_nhds (show c/2 < t by linarith [i.1])] with z u
 nth_rw 1 [show W = W.pullback id from W.pullback_id.symm]
 exact AgreeAtTime.etch fun v => (continuousAt_fst.eventually
    (lt_mem_nhds u : ∀ᶠ y in 𝓝 z, c/2 < y)).mono fun _ e => Prod.ext rfl
    (congrFun (d.inversePath_late h (e.le.trans (le_abs_self _))) _).symm

lemma inverse_reparam {c p} : (reparam_smooth d (c := c) (p := p)).inv = d.inversePath c p :=

  rfl

end CompactIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace CompactIsotopy
variable {f : ℝ→Space→Space} {n : ℕ} (d : CompactIsotopy f) {C B : LinkFamily n} {W : FramedSurface}
  {N : GenericLink} {c : ℝ}

def movesCenters(C B : LinkFamily n) (f : ℝ→Space→Space) : Prop :=
  C.links = B.links ∧ ∀i, ∀ᶠ x in 𝓝 (C.centers i), f 1 x = x-C.centers i+B.centers i

lemma inverse_local_translation (d : CompactIsotopy f) (h : movesCenters C B f) (i) :
    ∀ᶠ v in 𝓝 (B.centers i), d.inv 1 v = v-B.centers i+C.centers i := by
   have e : Tendsto (d.inv 1) (𝓝 (B.centers i)) (𝓝 (C.centers i)) := by
      have z: f 1 (C.centers i)=B.centers i:=by rw[(h.2 i).self_of_nhds];simp
      rw[←show d.inv 1 (B.centers i) = C.centers i from by rw [←z]; exact (d.invertible 1).left_inv _]
      exact (d.back.invertible 1).smooth.continuous.continuousAt
   filter_upwards [e.eventually (h.2 i)] with x a
   have m := a.symm.trans ((d.invertible _).right_inv _)
   exact sub_eq_iff_eq_add.mp (eq_sub_of_add_eq m)

lemma agrees_at_vertex (h : movesCenters C B f) (a : 0 < c) (i) :
   d.ambientInverse c 1=ᶠ[𝓝 (GenericLink.vertex (B.centers i))] GenericLink.zoom (B.centers i)
     (C.centers i) 1 := by
 filter_upwards [continuousAt_fst.eventually (smoothCutoff_eventually_one a),
     continuousAt_snd.eventually (d.inverse_local_translation h i)] with z e b
 ext1
 · simp [ambientInverse, DiffeomorphismFamily.act, GenericLink.time_zoom]
 simp [ambientInverse, DiffeomorphismFamily.act, inversePath, e, b, GenericLink.zoom,
     GenericLink.vertex]

lemma positiveConicalMovie (k : C.PositiveConicalMovie N W) (h : movesCenters C B f) (a : 0 < c) :
    B.PositiveConicalMovie N (W.pullback (d.ambientInverse c 1)) :=
 ⟨k.toConicalMovie.move (Equiv.refl _) (fun i => congrFun h.1 i)
     ((d.ambientInverse_smooth _).invertible _)
      ((d.ambientInverse_cocompact a).mono fun _ e => e _)
      (fun i => ⟨_, one_pos, d.agrees_at_vertex h a i⟩), fun x y => (show 0 < (d.ambientInverse c 1 x).1 from k.positive _ y)⟩

lemma short_composition (k : C.PositiveConicalMovie N W) (h : movesCenters C B f)
  {q : ClosedMap}(p : LimitingMovieMap W q) : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
    a ≤ c/4 ∧ a > 0 ∧ c > 0 ∧ (W.genericSlice a ∧ RegularSlice (fun _ : ℝ => W) 0 a) ∧ ∃i,
      ClosedMovieMap (pullbackMovie (W.slice a)
      (Function.uncurry (d.inversePath c 1))) a c i ∧
       i.target = q.source ∧ LimitingMovieMap (W.pullback (d.ambientInverse c 1)) (i.vcomp q) := by

 filter_upwards [k.genericEnds, self_mem_nhdsWithin] with c j l
 have l : 0 < c := l
 let w := W.pullback (d.ambientInverse c 1)
 have v : B.PositiveConicalMovie N w := d.positiveConicalMovie k h l
 filter_upwards [v.genericEnds, self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < c/4 by linarith)]
    with a g _ e
 have y:a<c:=by linarith [e.2]
 obtain ⟨b, s, m⟩ := (g.and j).exists
 have t : ClosedMovieMap W c b q :=
   p.closedMovieMap m k.toConicalMovie.upperCompactAt k.zeroOffSupport
 have u : ClosedMovieMap w c b q := t.agreeAtTime (d.agree_late l)
 have x :
     (movieCondition a c).ConnectedBy (pullbackMovie (W.slice a)
         (Function.uncurry (d.inversePath c 1))) w :=
   isotopic_pullback (fun _ j => k.toConicalMovie.upperCompactAt _ (e.1.trans_le j.1))
   y (fun t h => m.left t ⟨e.1.trans_le h.1, h.2⟩)
   d.inversePath_smooth (d.inversePath_late l (show c/2≤|c| by rw [abs_of_pos l];linarith))
   (s.left _ ⟨e.1, le_rfl⟩)
 obtain ⟨i, f⟩ : ∃i, ClosedMovieMap w a c i := ClosedMovieMap.exists_map
    ⟨fun _ g => v.toConicalMovie.upperCompactAt _ (e.1.trans_le g.1), y,
      s.left _ ⟨e.1, le_rfl⟩, u.admissible.begin⟩
 obtain ⟨d, r⟩ := f.compose u
 exact ⟨e.2.le, e.1, l, ⟨m.left _ ⟨e.1, y.le⟩, k.toConicalMovie.upperCompactAt _ e.1⟩, i,
     f.isotopy_invariant x,
   d, r.limitingMovieMap s v.toConicalMovie.upperCompactAt v.zeroOffSupport⟩

end CompactIsotopy

end

end OAI.Geometry.Skein.Projection
