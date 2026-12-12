import OAI.Geometry.Skein.Projection.MovingCenters
import OAI.Geometry.Skein.TangleMovie.PerturbationWithRegularEnds

/-!
Regularity of a family on a closed rectangle is expressed in terms of local defining equations and
bounds on each fiber. A smooth clipping function maps the exterior into collars of the sides.
-/

/-! ## A tangle *panel* -/

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section

open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
       [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {σ τ : J→FramedSurface} {p : J} {t x a b l r : ℝ}

structure RegularAt (σ : J→FramedSurface) (p : J) (t x : ℝ) : Prop where
  locally_bounded : UpperCompactFiberAt (framedSlices σ) (p, t) x
  rank (v : TransversePlane) (e : (t, x, v) ∈ (σ p).support) : Surjective ((σ p).conormal (t, x, v))
  implicitSurface (v : TransversePlane) (e : (t, x, v) ∈ (σ p).support) : locallyImplicitSurface σ p (t, x, v)

lemma RegularSlice.regularAt (h : RegularEnds.RegularSlice σ p t) (x) : RegularAt σ p t x :=
  ⟨h.upperCompactFiber x, fun _ => h.rank _, fun _ => h.implicitSurface _⟩

lemma RegularSlice.of_regularAt (f:∀x,RegularAt σ p t x) (e:∃ M, ∀ᶠ u in 𝓝 (p,t), ∀ x:ℝ, M ≤ |x| →
      RegularFiber ((σ u.1).slice u.2).curve x) : RegularEnds.RegularSlice σ p t :=
  ⟨fun x => (f x).locally_bounded, fun v => (f v.1).rank _, fun v => (f v.1).implicitSurface _, e⟩

namespace RegularAt

lemma framedLocus (h : RegularAt σ p t x) (v : TransversePlane) :
    FramedLocus.RegularAt (Projection.framedLocus ∘ σ) p (t, x, v) :=
  ⟨fun i => ((((continuousAt_fst.prodMk continuousAt_snd.fst).prodMk
          continuousAt_snd.snd.fst).prodMk
      continuousAt_snd.snd.snd (x := (p, t, x, v)))).eventually
      (h.locally_bounded.absent (x := v) i), h.rank v, h.implicitSurface v⟩

lemma of_framedLocus (s : ∀v, FramedLocus.RegularAt (Projection.framedLocus ∘ σ) p (t, x, v))
    (b : ∃ K : Set TransversePlane, IsCompact K ∧ ∀ᶠ z in 𝓝 ((p, t), x),
      (σ z.1.1).fiber z.1.2 z.2 ⊆ K): RegularAt σ p t x:=by
   refine ⟨UpperCompactAt.of_local_bound b ?_, fun v => (s v).rank, fun v => (s v).form⟩
   intro y i
   exact (continuousAt_fst.fst.fst.prodMk (continuousAt_fst.fst.snd.prodMk
       (continuousAt_fst.snd.prodMk continuousAt_snd)) (x := (((p, t), x), y))).eventually
      ((s y).away i)

lemma pull {q : K} {i : K→J} (c : SmoothNear i q)
    (s : RegularAt σ (i q) t x) : RegularAt (σ ∘ i) q t x := by
  have u := fun v => (s.framedLocus v).pull c
  have w : ContinuousAt (fun z : K×ℝ => (i z.1, z.2)) (q, t) :=
    (c.self_of_nhds.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  exact ⟨s.locally_bounded.back
    (fun z : (K×ℝ)×ℝ => ((i z.1.1, z.1.2), z.2)) ((w.comp (x := ((q, t), x)) continuousAt_fst).prodMk continuousAt_snd (x := ((q, t), x))),
    fun v => (u v).rank, fun v => (u v).form⟩

lemma germ (h : RegularAt σ p t x) (s : σ=ᶠ[𝓝 p] τ) :
    RegularAt τ p t x := by
  refine ⟨⟨?_, fun {U} o i => ?_⟩, by simpa only [s.self_of_nhds] using h.rank, ?_⟩
  · simpa only [framedSlices, s.self_of_nhds] using h.locally_bounded.compact
  · exact ((continuousAt_fst.fst (x := ((p, t), x))|>.eventually s).and
        (h.locally_bounded.eventually_subset o (by simpa only [framedSlices,s.self_of_nhds] using i))).mono
     fun z ⟨w,l⟩=>by simpa only [framedSlices,w] using l
  intro v y
  obtain ⟨g, n, o, m⟩ := h.implicitSurface _ (s.self_of_nhds.symm ▸ y)
  have q : ∀ᶠ z in 𝓝 (p, t, x, v), σ z.1 = τ z.1 :=
    (continuousAt_fst (p := (p, t, x, v))).eventually s
  exact ⟨g, n, (q.and o).mono fun _ e => e.1 ▸ e.2,
          (q.and m).mono fun _ e => e.1 ▸ e.2⟩

lemma eventually_regular (h : RegularAt σ p t x) :
    ∀ᶠ y in 𝓝 ((p, t), x), RegularAt σ y.1.1 y.1.2 y.2 := by
  obtain ⟨D, k, d⟩ := h.locally_bounded.locally_compact_bound
  have b := UpperCompactAt.near_uniform
    (P := fun (w : (J×ℝ)×ℝ) v => FramedLocus.RegularAt (Projection.framedLocus ∘ σ) w.1.1 (w.1.2, w.2, v)) k
    (fun v _ => ((continuousAt_fst.fst.fst (x := (((p, t), x), v))).prodMk
      (continuousAt_fst.fst.snd.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd))).eventually (h.framedLocus v).near)
  filter_upwards [d.eventually_nhds, b] with x e i
  refine of_framedLocus (fun y => ?_) ⟨D, k, e⟩
  by_cases m : y ∈ D
  · exact i y m
  refine ⟨fun _ => ?_, fun o => (m (e.self_of_nhds o)).elim, fun o => (m (e.self_of_nhds o)).elim⟩
  filter_upwards [(((continuousAt_fst.prodMk continuousAt_snd.fst).prodMk
          continuousAt_snd.snd.fst)).eventually e,
    continuousAt_snd.snd.snd.eventually (k.isClosed.isOpen_compl.eventually_mem m)]
   with z u v
  exact fun l => v (u l)

lemma localGraphs (h : RegularAt σ p t x)
    (i : FramedCurve.GenericAt ((σ p).slice t) x) : GenericFiberAt (framedSlices σ) (p, t) x where
  generic := i
  upperCompact := h.locally_bounded
  locallyImplicit v j := by
    obtain ⟨f, c, u, y⟩ := h.implicitSurface _ j
    let k : (J × ℝ) × Space → J × SpaceTime := fun z => (z.1.1, z.1.2, z.2)
    have d : ContDiff ℝ ∞ k := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
    have e : Tendsto k (𝓝 ((p, t), x, v)) (𝓝 (p, t, x, v)) := d.continuous.continuousAt
    refine ⟨f ∘ k, (e.eventually c).mono fun _ h => h.comp _ d.contDiffAt, e.eventually u, ?_⟩
    filter_upwards [e.eventually y, e.eventually c] with z h b a
    have g := hasFiberDeriv (b.differentiableAt (by simp))
    rw [h a] at g
    exact (g.comp z.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv

lemma eventually_regularFiber [FiniteDimensional ℝ J] (h : RegularAt σ p t x)
    (c : RegularFiber ((σ p).slice t).curve x) :
    ∀ᶠ y in 𝓝 ((p, t), x), RegularFiber ((σ y.1.1).slice y.1.2).curve y.2 := by
  have j := regularFiber_params c
  obtain ⟨_, _, e⟩ :=
    (h.localGraphs (FramedCurve.generic_of_regular _ _ j.1 j.2)).regular_branches j.1 j.2
  exact e.eventually_sorted.mono fun _ m => ⟨_, _, m.1⟩

end RegularAt

structure RegularBoxFamily (σ : J→FramedSurface) (p : J) (a b l r : ℝ) : Prop where
  time_lt : a < b
  width_pos : l < r
  regularAt (t : ℝ) (i : t ∈ Icc a b) (x : ℝ) (e : x ∈ Icc l r) : RegularAt σ p t x
  left : (σ p).regularSide a b l
  right : (σ p).regularSide a b r
  bottom : (σ p).genericOn a l r
  top : (σ p).genericOn b l r

namespace RegularBoxFamily

lemma germ (h : RegularBoxFamily σ p a b l r) (e : σ =ᶠ[𝓝 p] τ) :
    RegularBoxFamily τ p a b l r :=
  ⟨h.time_lt, h.width_pos, fun _ m _ i => (h.regularAt _ m _ i).germ e, e.self_of_nhds ▸ h.left,
   e.self_of_nhds ▸ h.right, e.self_of_nhds ▸ h.bottom, e.self_of_nhds ▸ h.top⟩

lemma pull {q : K} {g : K→J} (n : SmoothNear g q)
    (h : RegularBoxFamily σ (g q) a b l r) : RegularBoxFamily (σ ∘ g) q a b l r :=
  ⟨h.time_lt, h.width_pos, fun _ i _ j => (h.regularAt _ i _ j).pull n, h.left, h.right, h.bottom,
      h.top⟩

lemma vertical (v : RegularBoxFamily σ p a t l r) (w : RegularBoxFamily σ p t b l r) :
    RegularBoxFamily σ p a b l r :=
  ⟨v.time_lt.trans w.time_lt, v.width_pos, fun y e =>
     (le_total y t).elim (fun i => v.regularAt y ⟨e.1, i⟩) (fun i => w.regularAt y ⟨i, e.2⟩),
     fun y e => (le_total y t).elim (fun i => v.left y ⟨e.1, i⟩) (fun i => w.left y ⟨i, e.2⟩),
     fun y e => (le_total y t).elim (fun i => v.right y ⟨e.1, i⟩) (fun i => w.right y ⟨i, e.2⟩),
     v.bottom, w.top⟩

lemma horizontal (v : RegularBoxFamily σ p a b l x) (w : RegularBoxFamily σ p a b x r) :
    RegularBoxFamily σ p a b l r :=
  ⟨v.time_lt, v.width_pos.trans w.width_pos, fun y e u f =>
     (le_total u x).elim (fun i => v.regularAt y e u ⟨f.1, i⟩) (fun i => w.regularAt y e u
         ⟨i, f.2⟩), v.left, w.right,
     fun y e => (le_total y x).elim (fun i => v.bottom y ⟨e.1, i⟩) (fun i => w.bottom y ⟨i, e.2⟩),
     fun y e => (le_total y x).elim (fun i => v.top y ⟨e.1, i⟩) (fun i => w.top y ⟨i, e.2⟩)⟩

end RegularBoxFamily

def boxFamily (a b l r : ℝ) : PathCondition FramedSurface where
 valid σ p := RegularBoxFamily σ p a b l r
 germ e h := h.germ e
 reparam c v := v.pull c

abbrev RegularBox (W : FramedSurface) (a b l r : ℝ) : Prop :=
  (boxFamily a b l r).Admissible W

/-- Matched movies in tangle window by moving (genuinely across the cube). -/
abbrev BoxDeformation (W Z : FramedSurface) (a b l r : ℝ) : Prop :=
  (boxFamily a b l r).ConnectedBy W Z

variable {W Z : FramedSurface}

lemma RegularBox.regularFamily (w : RegularBox W a b l r) :
    RegularBoxFamily (fun _ : ℝ => W) 0 a b l r := w

lemma RegularBox.constantFamily (w : RegularBox W a b l r)
    (q : J) : RegularBoxFamily (fun _ : J => W) q a b l r :=
  w.regularFamily.pull (g := fun _ => _) (Eventually.of_forall fun _ => contDiffAt_const)

lemma RegularBoxFamily.of_regularMovie (h : RegularEnds.RegularMovie σ p a b ∧ l < r ∧
      (σ p).regularSide a b l ∧ (σ p).regularSide a b r) :
    RegularBoxFamily σ p a b l r :=
  ⟨h.1.time_lt, h.2.1, fun _ i x _ => (h.1.regularSlab _ i).regularAt x, h.2.2.1, h.2.2.2,
    fun x _ => h.1.regular_start x, fun x _ => h.1.regular_end x⟩

lemma RegularSides.regularBox (h : RegularSides W a b l r) : RegularBox W a b l r :=
  RegularBoxFamily.of_regularMovie h.constantFamily

lemma Deforms.boxDeformation (h : Deforms W Z a b l r) : BoxDeformation W Z a b l r :=
  ⟨_, fun _ u => RegularBoxFamily.of_regularMovie (h.choose_spec.1 _ u), h.choose_spec.2⟩

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section

open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff

variable {t x a b l r : ℝ}

structure SmoothClip (l r δ : ℝ) (g : ℝ→ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  locally_id {x : ℝ} (i : x ∈ Icc l r) : g =ᶠ[𝓝 x] id
  mapsTo_collar {x : ℝ} (i : x ∉ Icc l r) : g x ∈ Icc (l-δ) l ∪ Icc r (r+δ)

open Real

lemma exists_smoothClip {δ : ℝ} (w : l ≤ r) (d : 0 < δ) :
    ∃ g, SmoothClip l r δ g := by
  let f := fun v => smoothTransition (2*v/δ-1)
  have y : ContDiff ℝ ∞ f := smoothTransition.contDiff.comp (by fun_prop)
  have m(x) (n : x ≤ δ/2) : f x = 0 := smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_iff₀ d).mpr (by linarith)))
  let g x := x+f (l-x)*(l-x)+f (x-r)*(r-x)
  refine ⟨g, by unfold g;fun_prop, ?_, ?_⟩
  · intro x i
    have j := i.2;have k := i.1
    filter_upwards [Ioo_mem_nhds (show l-δ/2 < x by linarith)
       (show x<r+δ/2 by linarith)] with z t
    unfold g
    have u := t.1; have v := t.2
    simp [m (l-z) (by linarith), m (z-r) (by linarith)]
  have o(x) (n : δ ≤ x) : f x = 1 := smoothTransition.one_of_one_le
      (le_sub_iff_add_le.mpr ((le_div_iff₀ d).mpr (by linarith)))
  have u(x) : 0 ≤ f x := smoothTransition.nonneg _
  have j(x) : f x ≤ 1 := smoothTransition.le_one _
  intro x i
  by_cases p : x < l
  · left
    unfold g
    rw [m _ (show x-r ≤ δ/2 by linarith)]
    by_cases v : δ ≤ l-x
    · rw [o _ v]; constructor <;> linarith
    constructor
    · have e := mul_nonneg (u (l-x)) (sub_nonneg.mpr p.le)
      linarith
    have e := mul_le_of_le_one_left (sub_nonneg.mpr p.le) (j (l-x))
    linarith
  right
  have b : r < x := lt_of_not_ge fun k => i ⟨not_lt.mp p, k⟩
  unfold g
  rw [m _ (show l-x ≤ δ/2 by linarith)]
  by_cases v : δ ≤ x-r
  · rw [o _ v]; constructor <;> linarith
  constructor
  · have e := mul_le_of_le_one_left (sub_nonneg.mpr b.le) (j (x-r))
    linarith
  have e := mul_nonneg (u (x-r)) (sub_nonneg.mpr b.le)
  linarith

def mapHorizontal (g : ℝ→ℝ) : SpaceTime→SpaceTime :=
  fun z => (z.1, g z.2.1, z.2.2)

namespace mapHorizontal
variable {g : ℝ→ℝ}

lemma smooth (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (mapHorizontal g) :=
  contDiff_fst.prodMk ((h.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

lemma locally_id (h : g=ᶠ[𝓝 x] id) (v : TransversePlane) : mapHorizontal g=ᶠ[𝓝 (t, x, v)] id :=
  ((continuousAt_snd.fst (x := (t, x, v))).eventually h).mono (by
     rintro ⟨_, y, v'⟩ e
     simp [mapHorizontal, show g y = y from e])

lemma deriv_transverse (h : ContDiff ℝ ∞ g) (v : SpaceTime) (y : TransversePlane) :
    fderiv ℝ (mapHorizontal g) v (0, 0, y) = (0, 0, y) := by
  have e : fderiv ℝ (mapHorizontal g) v = _ :=
    ((hasFDerivAt_id v.1).prodMap v
      (((h.differentiable (by simp) v.2.1).hasFDerivAt).prodMap v.2 (hasFDerivAt_id _))).fderiv
  simp [e]

end mapHorizontal

variable {W : FramedSurface} {g : ℝ→ℝ}

def pullbackHorizontal (W : FramedSurface) (g : ℝ→ℝ) : FramedSurface := W.pullback (mapHorizontal g)

lemma pullbackHorizontal.mem_iff (y : TransversePlane) (e : g x = x) :
    (t, x, y) ∈ (pullbackHorizontal W g).support ↔ (t, x, y) ∈ W.support :=
  show mapHorizontal g (t,x,y)∈W.support ↔ _ by simp[mapHorizontal,e]

lemma pullbackHorizontal.frame_eq (e : g=ᶠ[𝓝 x] id) (y : TransversePlane) :
    (pullbackHorizontal W g).conormal (t, x, y) = W.conormal (t, x, y) := by
  change W.conormal (mapHorizontal g _) ∘L _ = _
  rw [(mapHorizontal.locally_id e y).self_of_nhds, (mapHorizontal.locally_id e y).fderiv_eq,
      fderiv_id]
  rfl

lemma pullbackHorizontal.slice_eq (e : g=ᶠ[𝓝 x] id) :
    FramedCurve.AgreeOnFiber (W.slice t) ((pullbackHorizontal W g).slice t) x :=
  ⟨Set.ext fun _ => (mem_iff _ e.self_of_nhds).symm,
    fun _ _ => congrArg (fun w : SurfaceFrame => w ∘L (.inr ℝ ℝ Space)) (frame_eq e _).symm⟩

lemma pullbackHorizontal.sharp (e : g=ᶠ[𝓝 x] id) (q : (W.slice t).GenericAt x) :
    ((pullbackHorizontal W g).slice t).GenericAt x := FramedCurve.generic_of_agreement q
      (e.eventually_nhds.mono fun _ i => slice_eq i)

lemma pullbackHorizontal.tangent_component (h : ContDiff ℝ ∞ g) (y : TransversePlane) :
    vx (((pullbackHorizontal W g).slice t).conormal (x, y)) =
      vx ((W.slice t).conormal (g x, y)) := by
  unfold vx
  change det (W.conormal (t, g x, y) (fderiv ℝ (mapHorizontal g) _ (0, 0, (1, 0))))
      (W.conormal (t, g x, y) (fderiv ℝ (mapHorizontal g) _ (0, 0, (0, 1)))) = _
  rw [mapHorizontal.deriv_transverse h, mapHorizontal.deriv_transverse h]
  rfl

lemma pullbackHorizontal.regularFiber (h : ContDiff ℝ ∞ g)
    (q : RegularFiber (W.slice t).curve (g x)) :
    RegularFiber ((pullbackHorizontal W g).slice t).curve x := by
  obtain ⟨A, v, w⟩ := q
  refine ⟨_, _, w.range_eq_fiber, w.strictMono_y, fun i => Eq.trans ?_ (w.directions i)⟩
  exact congrArg signOption (tangent_component h _)

lemma surjective_of_regularFiber
    (q : RegularFiber (W.slice t).curve x)
    {y : TransversePlane} (i : (t, x, y) ∈ W.support) :
    Surjective (W.conormal (t, x, y)) := by
  let f := W.conormal (t, x, y);let u : SpaceTime := (0, e₂);let v : SpaceTime := (0, e₃)
  have a : det (f u) (f v) ≠ 0 := (regularFiber_params q).1 y i
  change _*_ - _*_ ≠ 0 at a
  change Surjective f
  intro r
  refine ⟨(det r (f v) / det (f u) (f v)) • u +
       (det (f u) r / det (f u) (f v)) • v, ?_⟩
  ext <;> simp [det, div_eq_mul_inv]
  · linear_combination r.1*(mul_inv_cancel₀ a)
  · linear_combination r.2*(mul_inv_cancel₀ a)

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {σ : J→FramedSurface} {p : J}

lemma pullbackHorizontal.regularAt (h : ContDiff ℝ ∞ g) (q : RegularAt σ p t (g x))
    (k : (g =ᶠ[𝓝 x] id) ∨ RegularFiber ((σ p).slice t).curve (g x)) :
    RegularAt (fun z => pullbackHorizontal (σ z) g) p t x := by
  let w := mapHorizontal g
  have d(y : TransversePlane) : SmoothNear (fun z : J×SpaceTime => w z.2) (p, t, x, y) :=
    Eventually.of_forall fun z => (mapHorizontal.smooth h).contDiffAt.comp z contDiffAt_snd

  refine ⟨q.locally_bounded.back (fun z : (J×ℝ)×ℝ => (z.1, g z.2))
    (continuousAt_fst.prodMk ((h.continuous.continuousAt (x := x)).comp continuousAt_snd)
      (x := ((p, t), x))), fun y e => ?_,
    fun y e => (show FramedLocus.LocalEquations (framedLocus ∘ σ) p (w (t, x, y)) from q.implicitSurface y e).pullback (r := id) (l := fun _ : J => w)
       (Eventually.of_forall fun _ => contDiffAt_id) (d y)⟩
  cases k with
  | inl v =>
     rw [frame_eq v, (show w (t, x, y) = (t, x, y) from (mapHorizontal.locally_id v
             y).self_of_nhds).symm]
     exact q.rank y e
  | inr i => exact surjective_of_regularFiber (regularFiber h i) e

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds
