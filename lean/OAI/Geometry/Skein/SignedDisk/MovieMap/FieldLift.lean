import OAI.Geometry.Skein.SignedDisk.MovieMap.Fields

/-!
A field on a family of transverse slices lifts to a field on the whole movie with prescribed product
ends.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

lemma juxtaposed_surj {D : E →L[ℝ] TransversePlane} (h : Surjective D) :
    ∃ R : TransversePlane →L[ℝ] E, ∀ x, D (R x) = x := by
  obtain ⟨L, k⟩ := D.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  exact ⟨L.toContinuousLinearMap, fun x => DFunLike.congr_fun k x⟩

lemma kernel_le {f : E → TransversePlane} {g : E → F} {x}
    (fine : IsCOneAt f x) (d : DifferentiableAt ℝ g x)
    (z : f x = 0) (surj : Surjective (fderiv ℝ f x))
    (u : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0)
    {w} (k : fderiv ℝ f x w = 0) : fderiv ℝ g x w = 0 := by
  obtain ⟨R, r⟩ := juxtaposed_surj surj
  let p (t : ℝ × TransversePlane) := x + t.1 • w + R t.2
  have p0 : p (0,0) = x := by simp [p]
  have dp : IsCOneAt p (0,0) := by unfold p IsCOneAt; fun_prop
  have fine' : IsCOneAt (f ∘ p) (0, 0) := (show IsCOneAt f (p (0, 0)) by rw [p0]; exact fine).comp _ dp
  have df := (fine.differentiableAt one_ne_zero).hasFDerivAt
  have dv : fiberDeriv (f ∘ p) (0, 0) = fderiv ℝ f x ∘L R := by
    have D : HasFDerivAt (fun y => p (0, y)) R 0 := R.hasFDerivAt.const_add (x + (0 : ℝ) • w)
    exact (HasFDerivAt.comp _ (by simpa only [p0] using df) D
      (g := f) (g' := fderiv ℝ f x)).fderiv
  obtain ⟨a, a0, c, v, _⟩ := implicit_zero fine' (by simp only [comp_apply, p0, z])
    (fun y m => by rw [dv, ContinuousLinearMap.comp_apply, r] at m; exact m)
  let b (t : ℝ) := p (t, a t)
  have b0 : b 0 = x := by simp only [b,a0,p0]
  let B := (ContinuousLinearMap.id ℝ ℝ).smulRight w + R.comp (fderiv ℝ a 0)
  have db : HasFDerivAt b B 0 :=
    (((hasFDerivAt_id _).smul_const w).const_add x).add
      (R.hasFDerivAt.comp 0 (c.differentiableAt one_ne_zero).hasFDerivAt)
  have H : fderiv ℝ f x ∘L B = 0 := by
    have s : HasFDerivAt f (fderiv ℝ f x) (b 0) := by rw [b0]; exact df
    exact ((s.comp 0 db).unique ((hasFDerivAt_const _ 0).congr_of_eventuallyEq v))
  have G : fderiv ℝ g x ∘L B = 0 := by
    have s : HasFDerivAt g (fderiv ℝ g x) (b 0) := by rw [b0]; exact d.hasFDerivAt
    apply (s.comp 0 db).unique
    rw [← b0] at u
    exact (hasFDerivAt_const _ 0).congr_of_eventuallyEq
      (((db.continuousAt.eventually u).and v).mono fun _ h => h.1 h.2)
  have e := DFunLike.congr_fun H 1
  have l := DFunLike.congr_fun G 1
  simp [B, k, r] at e
  simpa [B, e] using l

/-- Differential at a point of a local defining function, for a given support germ. -/
def DefinesGerm (S : Set E) (x : E) (D : E →L[ℝ] TransversePlane) : Prop :=
  ∃ f, ContDiffAt ℝ ∞ f x ∧ (∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) ∧ fderiv ℝ f x = D

lemma DefinesGerm.congr {S T : Set E} {x D} (h : DefinesGerm S x D)
    (m : ∀ᶠ y in 𝓝 x, y ∈ S ↔ y ∈ T) : DefinesGerm T x D := by
  obtain ⟨f, c, u, e⟩ := h
  exact ⟨f, c, (m.and u).mono fun _ a => a.1.symm.trans a.2, e⟩

lemma DefinesGerm.kernel {S : Set E} {x D D'} (h : DefinesGerm S x D) (k : DefinesGerm S x D')
    (m : x ∈ S) (r : Surjective D) {w} (z : D w = 0) : D' w = 0 := by
  obtain ⟨f, c, u, rfl⟩ := h
  obtain ⟨g, d, v, rfl⟩ := k
  exact kernel_le (c.of_le (by simp)) (d.differentiableAt (by simp))
    (u.self_of_nhds.mp m) r
    ((u.and v).mono fun _ a b => a.2.mp (a.1.mpr b)) z

lemma DefinesGerm.unique {S : Set E} {x D D'} (h : DefinesGerm S x D) (k : DefinesGerm S x D')
    (m : x ∈ S) {L : F →L[ℝ] E} {B : F →L[ℝ] TransversePlane} (r : Surjective B)
    (e : D ∘L L = B) (e' : D' ∘L L = B) : D = D' := by
  subst B
  have t : Surjective D := by intro q; obtain ⟨p,rfl⟩ := r q; exact ⟨L p,rfl⟩
  apply ContinuousLinearMap.ext; intro w
  obtain ⟨p, b⟩ := r (D w)
  have c := h.kernel k m t (w := L p - w) (by rw [map_sub]; exact sub_eq_zero.mpr b)
  rw [map_sub, sub_eq_zero] at c
  exact b.symm.trans ((DFunLike.congr_fun e'.symm p).trans c)

lemma RegularAt.normal {s : J → ConormalField E} {i x} (h : RegularAt s i x)
    (m : x ∈ support (s i)) : DefinesGerm (support (s i)) x (s i x) := by
  obtain ⟨f, c, u, z⟩ := h.form m
  exact ⟨fun y => f (i, y),
    c.self_of_nhds.comp x (contDiffAt_const.prodMk contDiffAt_id),
    (continuousAt_const.prodMk continuousAt_id).eventually u, z.self_of_nhds m⟩

lemma RegularField.normal {s : ConormalField E} (h : RegularField s)
    {x} (m : x ∈ support s) : DefinesGerm (support s) x (s x) := RegularAt.normal (h 0 x) m

/-- Full trace of a (regular) 1-parameter family. -/
def liftField (s : ℝ → ConormalField E) : ConormalField (ℝ × E) :=
  fun p => if p.2 ∈ support (s p.1) then
    Classical.epsilon (fun D =>
      DefinesGerm {z | z.2 ∈ support (s z.1)} p D ∧ D ∘L .inr ℝ ℝ E = s p.1 p.2)
  else 0

namespace liftField

variable {s : ℝ → ConormalField E} (h : RegularFamily s)
include h

lemma spec {x p} (m : p ∈ support (s x)) :
    DefinesGerm {z | z.2 ∈ support (s z.1)} (x,p) (liftField s (x,p)) ∧
    liftField s (x, p) ∘L .inr ℝ ℝ E = s x p := by
  rw [liftField, ite_eq_left m]
  refine Classical.epsilon_spec (p := fun D =>
    DefinesGerm {z | z.2 ∈ support (s z.1)} (x,p) D ∧ D ∘L .inr ℝ ℝ E = s x p) ?_
  obtain ⟨f, c, u, z⟩ := (h x p).form m
  exact ⟨_, ⟨f, c.self_of_nhds, u, rfl⟩,
    (fiberDeriv_eq (c.self_of_nhds.differentiableAt (by simp))).symm.trans (z.self_of_nhds m)⟩

lemma slice (x) : restrict (liftField s) x = s x := by
  funext p
  by_cases m : p ∈ support (s x)
  · exact (spec h m).2
  unfold restrict
  rw [liftField, ite_eq_right m, off_support.mp m]; rfl

lemma mem {z} : z ∈ support (liftField s) ↔ z.2 ∈ support (s z.1) := by
  refine ⟨fun m => by_contra fun d => m (by rw [liftField, ite_eq_right d]), ?_⟩
  rw [← slice h z.1]
  exact support_restrict

lemma transverseSlice (x) : TransverseSlice (liftField s) x :=
  fun _ m => by rw [slice h]; exact h.rank ((mem h).mp m)

lemma eq_of {x p} {w : ConormalField (ℝ × E)} (k : RegularField w)
    (u : ∀ᶠ z in 𝓝 (x, p), z ∈ support w ↔ z.2 ∈ support (s z.1))
    (d : restrict w x p = s x p) : liftField s (x, p) = w (x, p) := by
  by_cases m : p ∈ support (s x)
  · exact (spec h m).1.unique ((k.normal (u.self_of_nhds.mpr m)).congr u)
      m (h.rank m) (spec h m).2 d
  rw [off_support.mp (mt (mem h).mp m), off_support.mp (mt u.self_of_nhds.mp m)]

end liftField

variable {s : J × ℝ → ConormalField E}

lemma RegularFamily.line (h : RegularFamily s) (i : J) : RegularFamily (fun t => s (i, t)) :=
  h.comp (f := fun t => (i, t)) (contDiff_const.prodMk contDiff_id)

lemma RegularFamily.lift (h : RegularFamily s) :
    RegularFamily (fun i => liftField (fun t => s (i, t))) := by
  rintro i ⟨x, p⟩
  let T (z : J × ℝ × E) := ((z.1, z.2.1), z.2.2)
  have d : ContDiff ℝ ∞ T := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have tends : Tendsto T (𝓝 (i, x, p)) (𝓝 ((i, x), p)) := d.continuous.continuousAt
  constructor
  · intro n
    exact (tends.eventually ((h (i, x) p).away (mt (liftField.mem (h.line i) (z := (x, p))).mpr
            n))).mono
      fun z a => mt (liftField.mem (h.line z.1)).mp a
  · intro m q
    obtain ⟨w, e⟩ := liftField.transverseSlice (h.line i) x p m q
    exact ⟨(0, w), e⟩
  · intro m
    obtain ⟨f, c, u, z⟩ := (h (i, x) p).form ((liftField.mem (h.line i)).mp m)
    refine ⟨f ∘ T, (tends.eventually c).mono fun a b => b.comp a d.contDiffAt,
      (tends.eventually u).mono fun a b => (liftField.mem (h.line a.1)).trans b, ?_⟩
    filter_upwards [tends.eventually c, tends.eventually (eventually_eventually_nhds.mpr u),
      tends.eventually z] with ⟨j, t, v⟩ cj uj zj mj
    have n := (liftField.mem (h.line j)).mp mj
    obtain ⟨N, D⟩ := liftField.spec (h.line j) n
    let g (y : ℝ × E) := f (T (j, y))
    have cg : ContDiffAt ℝ ∞ g (t, v) :=
      cj.comp (t, v) (d.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id))
    have Ng : DefinesGerm {z | z.2 ∈ support (s (j,z.1))} (t,v) (fderiv ℝ g (t,v)) :=
      ⟨g, cg, (d.continuous.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).eventually uj, rfl⟩
    exact Ng.unique N n (h.rank n)
      ((fiberDeriv_eq (cg.differentiableAt (by simp))).symm.trans (zj n)) D

lemma RegularFamily.lift_one {t : ℝ → ConormalField E} (h : RegularFamily t) :
    RegularField (liftField t) :=
  (h.comp (f := fun z : ℝ × ℝ => z.2) contDiff_snd).lift

lemma BoundedFamily.lift {view : E → TransversePlane} (h : BoundedFamily view s) :
    BoundedFamily (fun p => view p.2) (fun i => liftField (fun t => s (i, t))) :=
  ⟨h.regularFamily.lift, h.bound.inherit
    (fun i _ m => ⟨_, _, (liftField.mem (h.regularFamily.line i)).mp m, rfl⟩)⟩

lemma RegularField.productRegion {w : ConormalField E} (h : RegularField w) :
    RegularField (productRegion w) :=
  RegularFamily.submersion h (fun _ => Prod.snd) (fun _ _ => .snd ℝ ℝ E) contDiff_snd.snd
    (fun _ _ => hasFDerivAt_snd)
    (fun _ _ p => ⟨(0, p), rfl⟩) (fun _ _ => rfl)

lemma RegularField.transpose {w : ConormalField SpaceTime} (h : RegularField w) :
    RegularField (transpose w) :=
  RegularFamily.submersion h (fun _ => swapTimeSpace) (fun _ _ => swapTimeSpace)
    (swapTimeSpace.contDiff.comp contDiff_snd) (fun _ _ => swapTimeSpace.hasFDerivAt)
    (fun _ _ p => ⟨swapTimeSpace p, rfl⟩) (fun _ _ => rfl)

lemma liftField.holds {t : ℝ → ConormalField E} (h : RegularFamily t) {x v}
    (k : ∀ᶠ y in 𝓝 x, t y = v) : IsProductAt (liftField t) x v := by
  have e := k.self_of_nhds
  subst v
  intro p
  apply liftField.eq_of h (h.point x).productRegion
  · filter_upwards [continuousAt_fst.eventually k] with ⟨y, p⟩ q
    dsimp only at *
    rw [q]
    exact (productRegion_holds _ _).mem
  · rfl

lemma liftField.product_near_slice {s : ℝ → ConormalField Space}
    {v : ℝ → ConormalField TransversePlane} (h : RegularFamily s) (g : RegularFamily v)
    {x} (k : ∀ᶠ y in 𝓝 x, ∀ t, IsProductAt (s t) y (v t)) :
    IsProductAt (transpose (liftField s)) x (liftField v) := by
  rintro ⟨t, p⟩
  have e : liftField s (t, x, p) = transpose (productRegion (liftField v)) (t, x, p) := by
    refine liftField.eq_of h g.lift_one.productRegion.transpose ?_ ?_
    · filter_upwards [continuousAt_snd.fst.eventually k] with ⟨t, y, p⟩ q
      exact support_transpose.trans (((productRegion_holds _ y).mem (p := (t, p))).trans
        ((liftField.mem g).trans (q t).mem.symm))
    · apply ContinuousLinearMap.ext; intro w
      rw [(k.self_of_nhds t).apply p w]
      change restrict (liftField v) t p w.2 = _
      rw [liftField.slice g]
  apply ContinuousLinearMap.ext; intro w
  change liftField s (t, x, p) (swapTimeSpace w) = _
  rw [e]; rfl

lemma TangleFamily.side_of_lift {s : ℝ → ConormalField Space} (h : TangleFamily s) (b) :
    restrict (transpose (liftField s)) (endpt b) =
      liftField (fun t => restrict (s t) (endpt b)) :=
  (liftField.product_near_slice h.regularFamily (h.edge b).regularFamily
      ((h.productEnds.rays b).filter_mono endpt_orderedSlices)).eq

lemma liftField.via {s : ℝ → ConormalField TransversePlane} (h : RegularFamily s)
    (k : ∀ x, HasBoundary (s x) A) :
    PreservesOrder (liftField s) A :=
  fun t => ⟨(liftField.slice h t).symm ▸ k t, fun _ => (liftField.transverseSlice h t).mem.mp⟩

variable {α : Sort*}

def Pause {ι : Type} (s : ι × ℝ → α) : Prop :=
  ∀ b, ∀ᶠ t in endFilter b, ∀ i, s (i, t) = s (i, endpt b)

def Still (s : ℝ → α) : Prop :=
  ∀ b, ∀ᶠ t in endFilter b, s t = s (endpt b)

lemma RegularFamily.lift_productEnds (h : RegularFamily s) (k : Pause s) :
    ProductEnds (fun i => liftField (fun t => s (i, t))) :=
  .of_rays fun b => refine_orderedSlices (fun i => s (i, endpt b))
    ((orderedSlices_regularAt (k b)).mono fun _ e i => liftField.holds (h.line i)
      (e.mono fun _ a => a i))

lemma TangleFamily.lift {s : J × ℝ → ConormalField Space} (h : TangleFamily s) (k : Pause s) :
    MovieFamily (fun i => liftField (fun t => s (i, t))) :=
  ⟨h.toBoundedFamily.lift, h.regularFamily.lift_productEnds k, .of_rays fun b =>
    refine_orderedSlices (fun i => liftField (fun t => restrict (s (i, t)) (endpt b)))
      ((orderedSlices_regularAt (h.productEnds.rays b)).mono fun _ e
          i => liftField.product_near_slice
        (h.regularFamily.line i) ((h.edge b).regularFamily.line i) (e.mono fun _ a t => a (i, t)))⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
