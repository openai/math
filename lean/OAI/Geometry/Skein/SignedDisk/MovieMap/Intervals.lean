import OAI.Geometry.Skein.SignedDisk.MovieMap.Fields

/-!
Affine embeddings of intervals specify where to place a tangle or a movie.
-/

/-! Positive affine changes in one interval. -/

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

@[ext] structure Scale where
  radius : ℝ
  center : ℝ
  pos : 0 < radius

namespace Scale

variable (a b : Scale) (x y : ℝ)

def atX := a.center + a.radius * x

abbrev lo := a.atX (-1)

abbrev hi := a.atX 1

lemma mono : StrictMono a.atX := fun _ _ h => add_lt_add_right
  (mul_lt_mul_of_pos_left h a.pos) _

lemma order : a.lo < a.hi := a.mono (by norm_num)

def one : Scale := ⟨1, 0, by norm_num⟩

def comp : Scale := ⟨a.radius * b.radius, a.atX b.center, mul_pos a.pos b.pos⟩

def inv : Scale := ⟨a.radius⁻¹, -a.radius⁻¹ * a.center, inv_pos.mpr a.pos⟩

abbrev read := a.inv.atX

lemma one_at : one.atX x = x := by simp [one, atX]

lemma comp_at : (a.comp b).atX x = a.atX (b.atX x) := by simp only [atX, comp]; ring

lemma read_at : a.read (a.atX x) = x := by
  unfold read atX inv; dsimp
  field_simp [a.pos.ne']; ring

lemma at_read : a.atX (a.read x) = x := by
  unfold read atX inv; dsimp
  field_simp [a.pos.ne']; ring

lemma comp_read : (a.comp b).read x = b.read (a.read x) := by
  apply (a.comp b).mono.injective
  rw [at_read, comp_at, at_read, at_read]

def span (lo hi : ℝ) (p : lo < hi) : Scale :=
  ⟨(hi-lo)/2, (lo+hi)/2, by linarith⟩

lemma lo_span {l u p} : (span l u p).lo = l := by simp only [lo, atX, span]; ring

lemma hi_span {l u p} : (span l u p).hi = u := by simp only [hi, atX, span]; ring

def D : ℝ →L[ℝ] ℝ := a.radius • (.id ℝ ℝ : ℝ →L[ℝ] ℝ)

lemma D_apply : a.D x = a.radius * x := rfl

lemma has : HasFDerivAt a.atX a.D x :=
  a.D.hasFDerivAt.const_add a.center

lemma D_onto : Surjective a.D :=
  fun z => ⟨z/a.radius, by rw [D_apply]; field_simp [a.pos.ne']⟩

structure smooth (a : J → Scale) : Prop where
  radius : ContDiff ℝ ∞ (fun i => (a i).radius)
  center : ContDiff ℝ ∞ (fun i => (a i).center)

lemma smooth_const : smooth (fun _ : J => a) := ⟨contDiff_const, contDiff_const⟩

variable {u : J → Scale}

lemma smooth.comp (h : smooth u) {f : K → J} (d : ContDiff ℝ ∞ f) :
    smooth (u ∘ f) := ⟨h.radius.comp d, h.center.comp d⟩

lemma smooth.inv (h : smooth u) : smooth (fun i => (u i).inv) := by
  have t := h.radius.inv fun i => (u i).pos.ne'
  exact ⟨t, t.neg.mul h.center⟩

lemma smooth.atX (h : smooth u) {f : J → ℝ} (d : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun i => (u i).atX (f i)) :=
  h.center.add (h.radius.mul d)

def arg (p : ℝ × E) : ℝ × E := (a.read p.1, p.2)

def inverseDerivative : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (a.inv.D.comp (.fst ℝ ℝ E)).prod (.snd ℝ ℝ E)

lemma inverseDerivative_onto : Surjective (a.inverseDerivative (E := E)) := by
  intro w
  obtain ⟨x, e⟩ := a.inv.D_onto w.1
  exact ⟨(x, w.2), Prod.ext e rfl⟩

def send (s : ConormalField (ℝ × E)) : ConormalField (ℝ × E) :=
  fun p => s (a.arg p) ∘L a.inverseDerivative

lemma send_apply (s : ConormalField (ℝ × E)) (x p w) :
    a.send s (x, p) w = s (a.read x, p) (a.radius⁻¹ * w.1, w.2) := rfl

lemma support_send {s : ConormalField (ℝ × E)} {p} :
    p ∈ support (a.send s) ↔ a.arg p ∈ support s := by
  refine ⟨follow_support (D := a.inverseDerivative) rfl, fun m h => m ?_⟩
  apply ContinuousLinearMap.ext
  intro w; obtain ⟨v, rfl⟩ := a.inverseDerivative_onto w
  exact DFunLike.congr_fun h v

lemma send_add (s t : ConormalField (ℝ × E)) : a.send (s+t) = a.send s + a.send t := rfl

lemma send_sub (s t : ConormalField (ℝ × E)) : a.send (s-t) = a.send s - a.send t := rfl

lemma one_send (s : ConormalField (ℝ × E)) : one.send s = s := by
  funext ⟨x, p⟩; apply ContinuousLinearMap.ext; intro w
  rw [send_apply, show one.read x = x by rw [← one_at (one.read x), at_read]]
  simp [one]

lemma send_send (s : ConormalField (ℝ × E)) : a.send (b.send s) = (a.comp b).send s := by
  funext ⟨x, p⟩; apply ContinuousLinearMap.ext; intro w
  rw [send_apply, send_apply, send_apply, comp_read]
  simp only [comp, mul_inv_rev, mul_assoc]

lemma send_productRegion (v : ConormalField E) : a.send (productRegion v) = productRegion v := rfl

lemma restrict_send (s : ConormalField (ℝ × E)) :
    restrict (a.send s) x = restrict s (a.read x) := by
  funext p; apply ContinuousLinearMap.ext; intro w
  simp only [restrict_apply, send_apply, mul_zero]

lemma send_holds {s : ConormalField (ℝ × E)} {x v} (h : IsProductAt s (a.read x) v) :
    IsProductAt (a.send s) x v := by
  intro p; apply ContinuousLinearMap.ext; intro w; rw [send_apply, h.apply]; rfl

lemma sweep_send (s : ConormalField SpaceTime) :
    restrict (transpose (a.send s)) x = a.send (restrict (transpose s) x) := rfl

lemma send_sweep {s : ConormalField SpaceTime} {x v} (h : IsProductAt (transpose s) x v) :
    IsProductAt (transpose (a.send s)) x (a.send v) := by
  intro p; apply ContinuousLinearMap.ext; intro w
  exact h.apply (a.arg p) (w.1, a.inverseDerivative w.2)

end Scale

lemma PreservesOrder.send {s : ConormalField Space} (h : PreservesOrder s A) (a : Scale) :
    PreservesOrder (a.send s) A := by
  intro x; rw [a.restrict_send]
  exact ⟨(h _).1, fun p m => (h _).2 p (a.support_send.mp m)⟩

lemma BoundedFamily.send {s : J → ConormalField (ℝ × E)} {view : E → TransversePlane}
    (h : BoundedFamily (fun p => view p.2) s) {a : J → Scale} (d : Scale.smooth a) :
    BoundedFamily (fun p => view p.2) (fun i => (a i).send (s i)) :=
  ⟨h.regularFamily.submersion (fun i => (a i).arg) (fun i _ => (a i).inverseDerivative)
    (((d.inv.comp contDiff_fst).atX contDiff_snd.fst).prodMk contDiff_snd.snd)
    (fun i p => (((a i).inv.has _).comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    (fun i _ => (a i).inverseDerivative_onto) (fun _ _ => rfl),
    h.bound.inherit (fun i _ m => ⟨i, _, (a i).support_send.mp m, rfl⟩)⟩

@[ext] structure Subinterval extends Scale where
  floor : -1 ≤ toScale.lo
  ceil : toScale.hi ≤ 1

namespace Subinterval

def one : Subinterval :=
  ⟨Scale.one, (Scale.one_at _).ge, (Scale.one_at _).le⟩

def comp (a b : Subinterval) : Subinterval :=
  ⟨a.toScale.comp b.toScale,
    a.floor.trans ((a.mono.monotone b.floor).trans (a.comp_at b.toScale _).ge),
    (a.comp_at b.toScale _).le.trans ((a.mono.monotone b.ceil).trans a.ceil)⟩

def span (l u : ℝ) (L : -1 ≤ l) (p : l < u) (H : u ≤ 1) : Subinterval :=
  ⟨Scale.span l u p, by rw [Scale.lo_span]; exact L, by rw [Scale.hi_span]; exact H⟩

structure plot (a : J → Subinterval) : Prop extends Scale.smooth (fun i => (a i).toScale) where
  depth : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ (a i).radius

lemma plot_const (a : Subinterval) : plot (fun _ : J => a) :=
  ⟨a.smooth_const, _, a.pos, fun _ => le_rfl⟩

lemma plot.comp {a : J → Subinterval} (h : plot a) {f : K → J} (d : ContDiff ℝ ∞ f) :
    plot (a ∘ f) := by
  obtain ⟨m, p, t⟩ := h.depth
  exact ⟨h.tosmooth.comp d, m, p, fun _ => t _⟩

lemma plot.orderedSlices {a : J → Subinterval} (h : plot a) {M : ℝ → J → Prop} {b}
    (k : ∀ᶠ x in endFilter b, ∀ i, M x i) :
    ∀ᶠ x in endFilter b, ∀ i, M ((a i).read x) i := by
  obtain ⟨m, p, t⟩ := h.depth
  obtain ⟨d, l, f⟩ := eventually_orderedSlices.mp k
  have dp : 0 < 1 - d := by linarith
  refine eventually_orderedSlices.mpr ⟨1 -
      m*(1-d), by linarith [mul_pos p dp], fun x e i => f _ ?_ i⟩
  have F := (a i).floor
  have C := (a i).ceil
  have E := (a i).at_read x
  unfold Scale.lo Scale.atX at F
  unfold Scale.hi Scale.atX at C
  change (a i).center + (a i).radius * (a i).read x = x at E
  have R := mul_le_mul_of_nonneg_right (t i) dp.le
  apply lt_of_mul_lt_mul_left _ (a i).pos.le
  cases b <;> simp only [endpt, ite_eq_left, ite_false, Bool.false_eq_true] at * <;> linarith

end Subinterval

variable {a : J → Subinterval}

lemma ProductEnds.rays_send {s : J → ConormalField (ℝ × E)} (h : ProductEnds s)
    (d : Subinterval.plot a) (b) :
    ∀ᶠ x in endFilter b, ∀ i, IsProductAt ((a i).send (s i)) x (restrict (s i) (endpt b)) :=
  (d.orderedSlices (h.rays b)).mono fun _ f i => (a i).send_holds (f i)

lemma ProductEnds.send {s : J → ConormalField (ℝ × E)} (h : ProductEnds s)
    (d : Subinterval.plot a) :
    ProductEnds (fun i => (a i).send (s i)) :=
  .of_rays fun b => refine_orderedSlices _ (h.rays_send d b)

lemma ProductEnds.edge_send {s : J → ConormalField (ℝ × E)} (h : ProductEnds s) (a : Subinterval)
    (b i) :
    restrict (a.send (s i)) (endpt b) = restrict (s i) (endpt b) :=
  (orderedSlices_here (h.rays_send a.plot_const b) i).eq

lemma TangleFamily.send {s : J → ConormalField Space} (h : TangleFamily s)
    (d : Subinterval.plot a) :
    TangleFamily (fun i => (a i).send (s i)) := ⟨h.toBoundedFamily.send (view := id) d.tosmooth,
        h.productEnds.send d⟩

lemma MovieFamily.send {s : J → ConormalField SpaceTime} (h : MovieFamily s)
    (d : Subinterval.plot a) :
    MovieFamily (fun i => (a i).send (s i)) :=
  ⟨h.toBoundedFamily.send d.tosmooth, h.productEnds.send d, .of_rays fun b =>
    (h.side.rays b).mono fun _ f i => (a i).send_sweep (f i)⟩

def Tangle.fit (X : Tangle A B) (a : Subinterval) : Tangle A B :=
  ⟨a.send X.field, X.tangleFamily.send a.plot_const,
    (X.tangleFamily.productEnds.edge_send a false 0).symm ▸ X.west,
    (X.tangleFamily.productEnds.edge_send a true 0).symm ▸ X.east⟩

variable {X Y : Tangle A B}

def Movie.time (m : Movie X Y) (a : Subinterval) : Movie X Y :=
  ⟨a.send m.field, m.movieFamily.send a.plot_const, m.west.send _, m.east.send _,
    (m.movieFamily.productEnds.edge_send a false 0).trans m.bottom,
    (m.movieFamily.productEnds.edge_send a true 0).trans m.top_eq⟩

def Movie.fit (m : Movie X Y) (a : Subinterval) : Movie (X.fit a) (Y.fit a) :=
  ⟨transpose (a.send (transpose m.field)), (m.movieFamily.transpose.send a.plot_const).transpose,
    by rw [left, transpose_transpose]; exact (m.movieFamily.side.edge_send a false 0).symm ▸ m.west,
    by rw [right, transpose_transpose]; exact (m.movieFamily.side.edge_send a true 0).symm ▸ m.east,
    by have e := congrArg a.send m.bottom; exact e,
    by have e := congrArg a.send m.top_eq; exact e⟩

lemma Tangle.IsFamily.fit {X : J → Tangle A B} (h : Tangle.IsFamily X) (d : Subinterval.plot a) :
    Tangle.IsFamily (fun i => (X i).fit (a i)) := h.tangleFamily.send d

variable {U W : J → Tangle A B} {m : ∀ i, Movie (U i) (W i)}

lemma Movie.IsFamily.time (h : Movie.IsFamily m) (d : Subinterval.plot a) :
    Movie.IsFamily (fun i => (m i).time (a i)) := h.movieFamily.send d

lemma Movie.IsFamily.fit (h : Movie.IsFamily m) (d : Subinterval.plot a) :
    Movie.IsFamily (fun i => (m i).fit (a i)) := (h.movieFamily.transpose.send d).transpose

lemma Tangle.fit_w (X : Tangle A B) (a : Subinterval) : (X.fit a).leftEnd = X.leftEnd :=
  X.tangleFamily.productEnds.edge_send a false 0

lemma Movie.fit_w (n : Movie X Y) (a : Subinterval) : (n.fit a).leftEdge = n.leftEdge :=
  n.movieFamily.side.edge_send a false 0

lemma Tangle.fit_e (X : Tangle A B) (a : Subinterval) : (X.fit a).rightEnd = X.rightEnd :=
  X.tangleFamily.productEnds.edge_send a true 0

lemma Movie.fit_e (n : Movie X Y) (a : Subinterval) : (n.fit a).rightEdge = n.rightEdge :=
  n.movieFamily.side.edge_send a true 0

lemma Tangle.fit_one (X : Tangle A B) : X.fit .one = X := Tangle.ext (Scale.one_send _)

lemma Movie.time_one (n : Movie X Y) : n.time .one = n := Movie.ext (Scale.one_send _)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
