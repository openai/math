import OAI.Geometry.Skein.Projection.GenericCurve

/-!
Conormal fields describe tangle supports, their ends and the slices of a movie.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

/-- Extend the conormal framing by zero off support. -/
abbrev ConormalField (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] TransversePlane

def support (w : ConormalField E) : Set E := {p | w p ≠ 0}

def pullback (f : F → E) (w : ConormalField E) : ConormalField F :=
  fun p => w (f p) ∘L fderiv ℝ f p

def HasBoundary (s : ConormalField TransversePlane) (A : OrientedBoundary) : Prop :=
  ∃ pts : Fin A.n → TransversePlane, support s = range pts ∧
    StrictMono (fun i => (pts i).1) ∧
    ∀ i, if A.directions i then 0 < (s (pts i)).toLinearMap.det
         else (s (pts i)).toLinearMap.det < 0

def fabric (w : ConormalField E) : FramedLocus E := ⟨support w, w⟩

def RegularFamily (s : J → ConormalField E) : Prop :=
  ∀ p x, FramedLocus.RegularAt (fun i => fabric (s i)) p x

def RegularField (s : ConormalField E) : Prop :=
  RegularFamily (fun _ : ℝ => s)

/-- Family conditions with uniform support bound after projection. -/
structure BoundedFamily (view : E → TransversePlane) (s : J → ConormalField E) : Prop where
  regularFamily : RegularFamily s
  uniformlyBounded : ∃ S : Set TransversePlane, IsCompact S ∧ ∀ i, MapsTo view (support (s i)) S

def restrict (w : ConormalField (ℝ × E)) (x : ℝ) : ConormalField E :=
  fun e => w (x, e) ∘L .inr ℝ ℝ E

def IsProductAt (w : ConormalField (ℝ × E)) (x : ℝ) (v : ConormalField E) : Prop :=
  ∀ p, w (x, p) = v p ∘L .snd ℝ ℝ E

/-- Uniform product collars extending over whole tails. -/
def ProductEnds {ι : Type} (s : ι → ConormalField (ℝ × E)) : Prop :=
  ∃ d : ℝ, d < 1 ∧
    (∀ i x, x < -d → IsProductAt (s i) x (restrict (s i) (-1))) ∧
    ∀ i x, d < x → IsProductAt (s i) x (restrict (s i) 1)

structure TangleFamily (s : J → ConormalField Space) : Prop extends BoundedFamily Prod.snd s where
  productEnds : ProductEnds s

@[ext] structure Tangle (A B : OrientedBoundary) where
  field : ConormalField Space
  tangleFamily : TangleFamily (fun _ : ℝ => field)
  west : HasBoundary (restrict field (-1)) A
  east : HasBoundary (restrict field 1) B

abbrev Tangle.leftEnd (X : Tangle A B) : ConormalField TransversePlane := restrict X.field (-1)

abbrev Tangle.rightEnd (X : Tangle A B) : ConormalField TransversePlane := restrict X.field 1

def Tangle.IsFamily (X : J → Tangle A B) : Prop := TangleFamily (fun i => (X i).field)

def PreservesOrder (y : ConormalField Space) (A : OrientedBoundary) : Prop :=
  ∀ t, HasBoundary (restrict y t) A ∧
    ∀ p, (t, p) ∈ support y → p ∈ support (restrict y t)

/-- Swap t,x so interval operations alone suffice. -/
def swapTimeSpace : SpaceTime →L[ℝ] SpaceTime :=
  let t := ContinuousLinearMap.fst ℝ ℝ Space
  let v := ContinuousLinearMap.snd ℝ ℝ Space
  ((ContinuousLinearMap.fst ℝ ℝ TransversePlane).comp v).prod
    (t.prod ((ContinuousLinearMap.snd ℝ ℝ TransversePlane).comp v))

def transpose (s : ConormalField SpaceTime) : ConormalField SpaceTime :=
  fun p => s (swapTimeSpace p) ∘L swapTimeSpace

abbrev left (s : ConormalField SpaceTime) : ConormalField Space := restrict (transpose s) (-1)

abbrev right (s : ConormalField SpaceTime) : ConormalField Space := restrict (transpose s) 1

abbrev bot (s : ConormalField SpaceTime) : ConormalField Space := restrict s (-1)

abbrev top (s : ConormalField SpaceTime) : ConormalField Space := restrict s 1

structure MovieFamily (s : J → ConormalField SpaceTime) :
    Prop extends BoundedFamily (fun p => p.2.2) s where
  productEnds : ProductEnds s
  side : ProductEnds (fun i => transpose (s i))

@[ext] structure Movie (X Y : Tangle A B) where
  field : ConormalField SpaceTime
  movieFamily : MovieFamily (fun _ : ℝ => field)
  west : PreservesOrder (left field) A
  east : PreservesOrder (right field) B
  bottom : bot field = X.field
  top_eq : top field = Y.field

def Movie.IsFamily {X Y : J → Tangle A B} (m : ∀ i, Movie (X i) (Y i)) : Prop :=
  MovieFamily (fun i => (m i).field)

abbrev Movie.leftEdge {X Y : Tangle A B} (m : Movie X Y) : ConormalField Space := left m.field

abbrev Movie.rightEdge {X Y : Tangle A B} (m : Movie X Y) : ConormalField Space := right m.field

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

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

variable {s : J → ConormalField E} {t : J → ConormalField F} {w : ConormalField E}
  {v : ConormalField F}

lemma mem_support {x : E} : x ∈ support w ↔ w x ≠ 0 := Iff.rfl

lemma off_support {x : E} : x ∉ support w ↔ w x = 0 := not_ne_iff

lemma follow_support {x : E} {y : F} {D : F →L[ℝ] E}
    (e : v y = w x ∘L D) (h : y ∈ support v) : x ∈ support w := by
  intro z
  exact h (by rw [e, z]; rfl)

lemma surj_ne {A : E →L[ℝ] TransversePlane} (h : Surjective A) : A ≠ 0 := by
  obtain ⟨q, n⟩ := exists_ne (0 : TransversePlane)
  obtain ⟨x, rfl⟩ := h q
  intro e; rw [e] at n; exact n rfl

abbrev RegularAt (s : J → ConormalField E) := FramedLocus.RegularAt (fun i => fabric (s i))

lemma RegularAt.rank {i x} (h : RegularAt s i x) (m : x ∈ support (s i)) : Surjective (s i x) :=
  FramedLocus.RegularAt.rank h m

lemma RegularFamily.rank (h : RegularFamily s) {i x} (m : x ∈ support (s i)) : Surjective (s i x) :=
  RegularAt.rank (h i x) m

lemma RegularAt.transfer {i x} {G : J → FramedLocus E} (h : FramedLocus.RegularAt G i x)
    (m : ∀ᶠ z : J × E in 𝓝 (i, x), z.2 ∈ (G z.1).support ↔ z.2 ∈ support (s z.1))
    (p : ∀ᶠ z : J × E in 𝓝 (i, x), z.2 ∈ (G z.1).support → (G z.1).conormal z.2 = s z.1 z.2) :
    RegularAt s i x := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · filter_upwards [m, h.away (mt m.self_of_nhds.mp a)] with _ e n using mt e.mpr n
  · have b := m.self_of_nhds.mpr a
    change Surjective (s i x)
    rw [← p.self_of_nhds b]
    exact h.rank b
  · obtain ⟨g, smooth, zero, touch⟩ := h.form (m.self_of_nhds.mpr a)
    refine ⟨g, smooth, ?_, ?_⟩
    · filter_upwards [m, zero] with _ e d using e.symm.trans d
    filter_upwards [m, p, touch] with _ e d k r using
      (k (e.mpr r)).trans (d (e.mpr r))

lemma RegularAt.congr {i x} {u : J → ConormalField E} (h : RegularAt u i x)
    (p : ∀ᶠ z : J × E in 𝓝 (i, x), u z.1 z.2 = s z.1 z.2) : RegularAt s i x := by
  refine RegularAt.transfer h ?_ (p.mono fun _ e _ => e)
  filter_upwards [p] with z e
  change u z.1 z.2 ≠ 0 ↔ s z.1 z.2 ≠ 0
  rw [e]

lemma RegularFamily.zero : RegularFamily (fun _ : J => (0 : ConormalField E)) :=
  fun _ _ => ⟨fun _ => Eventually.of_forall fun _ n => n rfl, fun n => (n rfl).elim,
    fun n => (n rfl).elim⟩

lemma smoothNear_of_contDiff {f : E → F} (h : ContDiff ℝ ∞ f) {x} : SmoothNear f x :=
  Eventually.of_forall fun _ => h.contDiffAt

lemma RegularFamily.comp (h : RegularFamily s) {f : K → J} (d : ContDiff ℝ ∞ f) :
    RegularFamily (s ∘ f) := fun _ _ => (h _ _).pull (smoothNear_of_contDiff d)

lemma RegularFamily.closed (h : RegularFamily s) : IsClosed {z : J × E | z.2 ∈ support (s z.1)} :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z => (h z.1 z.2).away)

lemma RegularFamily.point (h : RegularFamily s) (i) : RegularField (s i) :=
  h.comp (f := fun _ : ℝ => i) contDiff_const

lemma RegularField.rank (h : RegularField w) {x} (m : x ∈ support w) : Surjective (w x) :=
  RegularFamily.rank h (i := 0) m

lemma RegularField.closed (h : RegularField w) : IsClosed (support w) :=
  (RegularFamily.closed h).preimage (show Continuous (fun x : E => ((0 : ℝ), x)) by fun_prop)

lemma RegularField.regularAt (h : RegularField w) (x : E) : FramedLocus.RegularAt
    (fun _ : ℝ => fabric w) 0 x := h 0 x

lemma etch_regularAt {i : J} {x : F} {f : J → F → E}
    (nice : SmoothNear (uncurry f) (i, x)) (h : RegularAt s i (f i x))
    (hyp : ∀ᶠ z : J × F in 𝓝 (i, x),
      t z.1 z.2 = s z.1 (f z.1 z.2) ∘L fderiv ℝ (f z.1) z.2 ∧
      (f z.1 z.2 ∈ support (s z.1) → Surjective (t z.1 z.2))) :
    RegularAt t i x := by
  have tend : Tendsto (fun z : J × F => (z.1, f z.1 z.2))
      (𝓝 (i, x)) (𝓝 (i, f i x)) :=
    continuousAt_fst.prodMk_nhds nice.self_of_nhds.continuousAt
  refine RegularAt.transfer (G := fun j => (fabric (s j)).pullback (f j)) ?_ ?_ ?_
  · refine ⟨fun n => tend.eventually (h.away n), fun m => ?_,
      fun m => (h.form m).pullback (r := id) (smoothNear_of_contDiff contDiff_id) nice⟩
    rw [← show t i x = ((fabric (s i)).pullback (f i)).conormal x from hyp.self_of_nhds.1]
    exact hyp.self_of_nhds.2 m
  · exact hyp.mono fun _ e => ⟨fun m => surj_ne (e.2 m), fun m =>
      follow_support e.1 m⟩
  · exact hyp.mono fun _ e _ => e.1.symm

lemma RegularFamily.etch (h : RegularFamily s) (f : J → F → E) (D : J → F → F →L[ℝ] E)
    (smooth : ContDiff ℝ ∞ (uncurry f)) (der : ∀ i x, HasFDerivAt (f i) (D i x) x)
    (eqn : ∀ i x, t i x = s i (f i x) ∘L D i x)
    (rank : ∀ i x, f i x ∈ support (s i) → Surjective (t i x)) : RegularFamily t :=
  fun i x => etch_regularAt (smoothNear_of_contDiff smooth) (h _ _) (Eventually.of_forall fun z =>
    ⟨by rw [(der _ _).fderiv,eqn],rank _ _⟩)

lemma RegularFamily.submersion (h : RegularFamily s) (f : J → F → E) (D : J → F → F →L[ℝ] E)
    (smooth : ContDiff ℝ ∞ (uncurry f)) (der : ∀ i x, HasFDerivAt (f i) (D i x) x)
    (onto : ∀ i x, Surjective (D i x))
    (eqn : ∀ i x, t i x = s i (f i x) ∘L D i x) : RegularFamily t := by
  apply h.etch f D smooth der eqn
  intro i x m
  rw [eqn]
  exact (h.rank m).comp (onto _ _)

def UniformlyBounded (view : E → TransversePlane) {ι : Type} (s : ι → ConormalField E) : Prop :=
  ∃ S : Set TransversePlane, IsCompact S ∧ ∀ i, MapsTo view (support (s i)) S

variable {ι κ : Type} {view : E → TransversePlane} {peek : F → TransversePlane}

lemma UniformlyBounded.comp {s : ι → ConormalField E} (h : UniformlyBounded view s) (f : κ → ι) :
    UniformlyBounded view (s ∘ f) := by
  obtain ⟨S, K, m⟩ := h; exact ⟨S, K, fun _ => m _⟩

lemma UniformlyBounded.inherit {s : ι → ConormalField E} {t : κ → ConormalField F}
    (h : UniformlyBounded view s)
    (sub : ∀ j y, y ∈ support (t j) → ∃ i x, x ∈ support (s i) ∧ view x = peek y) :
    UniformlyBounded peek t := by
  obtain ⟨S, K, m⟩ := h
  refine ⟨S, K, fun j y a => ?_⟩
  obtain ⟨i, x, b, e⟩ := sub j y a
  rw [← e]
  exact m i b

lemma BoundedFamily.bound (h : BoundedFamily view s) : UniformlyBounded view s := h.uniformlyBounded

lemma ProductEnds.comp {s : ι → ConormalField (ℝ × E)} (h : ProductEnds s) (f : κ → ι) :
    ProductEnds (s ∘ f) := by
  obtain ⟨d, n, l, r⟩ := h
  exact ⟨d, n, fun _ => l _, fun _ => r _⟩

lemma BoundedFamily.comp (h : BoundedFamily view s) {f : K → J} (d : ContDiff ℝ ∞ f) :
    BoundedFamily view (s ∘ f) := ⟨h.regularFamily.comp d, h.bound.comp f⟩

lemma TangleFamily.comp {s : J → ConormalField Space} (h : TangleFamily s) {f : K → J}
    (d : ContDiff ℝ ∞ f) :
    TangleFamily (s ∘ f) := ⟨h.toBoundedFamily.comp d, h.productEnds.comp f⟩

lemma TangleFamily.point {s : J → ConormalField Space} (h : TangleFamily s) (i : J) :
    TangleFamily (fun _ : K => s i) := h.comp (f := fun _ : K => i) contDiff_const

lemma Tangle.regularFamily (m : Tangle A B) : RegularField m.field := m.tangleFamily.regularFamily

lemma Tangle.plot_const (m : Tangle A B) : Tangle.IsFamily (fun _ : J => m) :=
  m.tangleFamily.point 0

lemma Tangle.IsFamily.tangleFamily {m : J → Tangle A B} (h : Tangle.IsFamily m) :
    TangleFamily (fun i => (m i).field) := h

lemma Tangle.IsFamily.comp {m : J → Tangle A B} (h : Tangle.IsFamily m)
    {f : K → J} (d : ContDiff ℝ ∞ f) : Tangle.IsFamily (fun i => m (f i)) :=
  h.tangleFamily.comp d

lemma MovieFamily.comp {s : J → ConormalField SpaceTime} (h : MovieFamily s) {f : K → J}
    (d : ContDiff ℝ ∞ f) :
    MovieFamily (s ∘ f) := ⟨h.toBoundedFamily.comp d, h.productEnds.comp f, h.side.comp f⟩

lemma MovieFamily.point {s : J → ConormalField SpaceTime} (h : MovieFamily s) (i : J) :
    MovieFamily (fun _ : K => s i) := h.comp (f := fun _ : K => i) contDiff_const

lemma Movie.regularFamily {X Y : Tangle A B} (m : Movie X Y) : RegularField m.field :=
  m.movieFamily.regularFamily

lemma Movie.plot_const {X Y : Tangle A B} (m : Movie X Y) : Movie.IsFamily (fun _ : J => m) :=
  m.movieFamily.point 0

lemma Movie.IsFamily.movieFamily {X Y : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)}
    (h : Movie.IsFamily m) :
    MovieFamily (fun i => (m i).field) := h

lemma Movie.IsFamily.comp {X Y : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)} (h : Movie.IsFamily m)
    {f : K → J} (d : ContDiff ℝ ∞ f) : Movie.IsFamily (fun i => m (f i)) :=
  h.movieFamily.comp d

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Reading off faces, straight products. -/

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

variable {x : ℝ} {s : ConormalField (ℝ × E)} {v : ConormalField E}

lemma support_restrict {p} (h : p ∈ support (restrict s x)) : (x, p) ∈ support s :=
  follow_support (w := s) (D := .inr ℝ ℝ E) rfl h

lemma restrict_apply (s : ConormalField (ℝ × E)) (x) (p) (w) :
    restrict s x p w = s (x, p) (0, w) := rfl

lemma IsProductAt.apply (h : IsProductAt s x v) (p w) : s (x, p) w = v p w.2 := by rw [h]; rfl

lemma IsProductAt.eq (h : IsProductAt s x v) : restrict s x = v := by
  funext p; apply ContinuousLinearMap.ext; intro w; exact h.apply p (0, w)

lemma IsProductAt.mem (h : IsProductAt s x v) {p} : (x, p) ∈ support s ↔ p ∈ support v := by
  refine ⟨fun m => follow_support (h p) m, ?_⟩
  rw [← h.eq]
  exact support_restrict

def endpt (b : Bool) : ℝ := if b then 1 else -1

def endFilter (b : Bool) : Filter ℝ where
  sets := {U | ∃ d : ℝ, d < 1 ∧ ∀ x, d < endpt b * x → x ∈ U}
  univ_sets := ⟨0, zero_lt_one, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨d, l, s⟩ t
    exact ⟨d, l, fun x h => t (s x h)⟩
  inter_sets := by
    rintro _ _ ⟨d, l, s⟩ ⟨e, m, t⟩
    exact ⟨_, max_lt l m, fun x h => ⟨s x (max_lt_iff.mp h).1, t x (max_lt_iff.mp h).2⟩⟩

lemma eventually_orderedSlices {b : Bool} {M : ℝ → Prop} :
    (∀ᶠ x in endFilter b, M x) ↔ ∃ d : ℝ, d < 1 ∧ ∀ x, d < endpt b * x → M x := Iff.rfl

lemma endpt_orderedSlices {b : Bool} : 𝓝 (endpt b) ≤ endFilter b := by
  rintro _ ⟨d, l, s⟩
  exact mem_of_superset ((show ContinuousAt (fun x => endpt b * x) _ from continuousAt_const.mul
        continuousAt_id)
    |>.eventually (lt_mem_nhds (show d < endpt b * endpt b by cases b <;> simpa [endpt])))
      (fun _ h => s _ h)

lemma orderedSlices_regularAt {b : Bool} {M : ℝ → Prop} (h : ∀ᶠ x in endFilter b, M x) :
    ∀ᶠ x in endFilter b, ∀ᶠ y in 𝓝 x, M y := by
  obtain ⟨d, l, s⟩ := eventually_orderedSlices.mp h
  exact eventually_orderedSlices.mpr ⟨d, l, fun x g =>
    (((show ContinuousAt (fun x => endpt b * x) _ from continuousAt_const.mul continuousAt_id)).eventually (lt_mem_nhds g)).mono
       fun _ a => s _ a⟩

lemma orderedSlices_here {b : Bool} {M : ℝ → Prop} (h : ∀ᶠ x in endFilter b, M x) : M (endpt b) :=
  (h.filter_mono endpt_orderedSlices).self_of_nhds

variable {ι : Type}

lemma ProductEnds.rays {s : ι → ConormalField (ℝ × E)} (h : ProductEnds s) (b) :
    ∀ᶠ x in endFilter b, ∀ i, IsProductAt (s i) x (restrict (s i) (endpt b)) := by
  obtain ⟨d, l, p, q⟩ := h
  refine eventually_orderedSlices.mpr ⟨d, l, fun x m i => ?_⟩
  cases b
  · exact p i _ (by change d < -1 * x at m; linarith)
  · exact q i _ (by change d < 1 * x at m; linarith)

lemma ProductEnds.of_rays {s : ι → ConormalField (ℝ × E)}
    (h : ∀ b, ∀ᶠ x in endFilter b, ∀ i, IsProductAt (s i) x (restrict (s i) (endpt b))) :
      ProductEnds s := by
  obtain ⟨d, l, p⟩ := eventually_orderedSlices.mp (h false)
  obtain ⟨e, m, q⟩ := eventually_orderedSlices.mp (h true)
  exact ⟨_, max_lt l m,
    fun i x k => p _ (by change d < -1 * x; linarith [le_max_left d e]) i,
    fun i x k => q _ (by change e < 1 * x; linarith [le_max_right d e]) i⟩

lemma refine_orderedSlices {s : ι → ConormalField (ℝ × E)} {b} (u : ι → ConormalField E)
    (h : ∀ᶠ x in endFilter b, ∀ i, IsProductAt (s i) x (u i)) :
    ∀ᶠ x in endFilter b, ∀ i, IsProductAt (s i) x (restrict (s i) (endpt b)) := by
  filter_upwards [h] with x a i
  rw [(orderedSlices_here h i).eq]
  exact a i

lemma ProductEnds.end_hold {s : ι → ConormalField (ℝ × E)} (h : ProductEnds s) (b i) :
    IsProductAt (s i) (endpt b) (restrict (s i) (endpt b)) :=
  orderedSlices_here (h.rays b) i

/-! Transverse restrictions at arbitrary slices. -/

def TransverseSlice (s : ConormalField (ℝ × E)) (x : ℝ) : Prop :=
  ∀ p, (x, p) ∈ support s → Surjective (restrict s x p)

lemma TransverseSlice.mem (h : TransverseSlice s x) {p} :
    (x, p) ∈ support s ↔ p ∈ support (restrict s x) :=
  ⟨fun m => surj_ne (h p m), support_restrict⟩

lemma IsProductAt.transverseSlice (h : IsProductAt s x v) (reg : RegularField s) :
    TransverseSlice s x := by
  intro p m q
  obtain ⟨w, rfl⟩ := reg.rank m q
  rw [h.apply, h.eq]
  exact ⟨_, rfl⟩

lemma BoundedFamily.restrict {s : J → ConormalField (ℝ × E)} {view : E → TransversePlane}
    (h : BoundedFamily (fun p => view p.2) s) {f : J → ℝ} (d : ContDiff ℝ ∞ f)
    (r : ∀ i, TransverseSlice (s i) (f i)) : BoundedFamily view (fun i => restrict (s i) (f i)) :=
  ⟨h.regularFamily.etch (fun i p => (f i, p)) (fun _ _ => .inr ℝ ℝ E)
    ((d.comp contDiff_fst).prodMk contDiff_snd)
    (fun _ _ => (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)) (fun _ _ => rfl) r,
  h.bound.inherit (fun i _ m => ⟨i, _, support_restrict m, rfl⟩)⟩

lemma BoundedFamily.edge {s : J → ConormalField (ℝ × E)} {view : E → TransversePlane}
    (h : BoundedFamily (fun p => view p.2) s) (r : ProductEnds s) (b) :
    BoundedFamily view (fun i => MovieMap.restrict (s i) (endpt b)) :=
  h.restrict contDiff_const fun i => (r.end_hold b i).transverseSlice (h.regularFamily.point i)

lemma TangleFamily.edge {s : J → ConormalField Space} (h : TangleFamily s) (b) :
    BoundedFamily id (fun i => restrict (s i) (endpt b)) :=
  h.toBoundedFamily.edge h.productEnds b

lemma HasBoundary.rank {s : ConormalField TransversePlane} (h : HasBoundary s A) {p}
    (m : p ∈ support s) :
    Surjective (s p) := by
  obtain ⟨pts, M, _, d⟩ := h
  rw [M] at m
  obtain ⟨i, rfl⟩ := m
  have det : (s (pts i)).toLinearMap.det ≠ 0 := by
    specialize d i
    split at d
    · exact ne_of_gt d
    · exact ne_of_lt d
  exact LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp
    (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr det)))

lemma PreservesOrder.transverseSlice {s : ConormalField Space} (h : PreservesOrder s A) (t) :
    TransverseSlice s t :=
  fun p m => (h t).1.rank ((h t).2 p m)

/-! Squares are symmetric. -/

lemma transpose_transpose (s : ConormalField SpaceTime) : transpose (transpose s) = s := rfl

lemma support_transpose {s : ConormalField SpaceTime} {p} :
    p ∈ support (transpose s) ↔ swapTimeSpace p ∈ support s :=
  ⟨follow_support (w := s) (D := swapTimeSpace) rfl,
    follow_support (w := transpose s) (D := swapTimeSpace) rfl⟩

lemma MovieFamily.transpose {s : J → ConormalField SpaceTime} (h : MovieFamily s) :
    MovieFamily (fun i => transpose (s i)) :=
  ⟨⟨h.regularFamily.submersion (fun _ => swapTimeSpace) (fun _ _ => swapTimeSpace)
    (swapTimeSpace.contDiff.comp contDiff_snd)
    (fun _ _ => swapTimeSpace.hasFDerivAt) (fun _ _ p => ⟨swapTimeSpace p, rfl⟩) (fun _ _ => rfl),
    h.toBoundedFamily.bound.inherit (fun i _ m => ⟨i, _, support_transpose.mp m, rfl⟩)⟩,
    h.side, h.productEnds⟩

lemma IsProductAt.sweep {s : ConormalField SpaceTime} {v : ConormalField Space}
    (h : IsProductAt (transpose s) x v)
    (t) : IsProductAt (restrict s t) x (restrict v t) := by
  intro p; apply ContinuousLinearMap.ext; intro w; exact h.apply (t, p) (w.1, 0, w.2)

lemma ProductEnds.sweep {s : ι → ConormalField SpaceTime}
    (h : ProductEnds (fun i => transpose (s i)))
    (t : ι → ℝ) : ProductEnds (fun i => restrict (s i) (t i)) :=
  .of_rays fun b => (h.rays b).mono fun _ a i => (a i).sweep _

lemma MovieFamily.cut {s : J → ConormalField SpaceTime} (h : MovieFamily s)
    {t : J → ℝ} (d : ContDiff ℝ ∞ t) (r : ∀ i, TransverseSlice (s i) (t i)) :
    TangleFamily (fun i => restrict (s i) (t i)) :=
  ⟨h.toBoundedFamily.restrict d r, h.side.sweep _⟩

lemma MovieFamily.edge {s : J → ConormalField SpaceTime} (h : MovieFamily s) (b) :
    TangleFamily (fun i => restrict (s i) (endpt b)) :=
  ⟨h.toBoundedFamily.edge h.productEnds b, h.side.sweep _⟩

variable {X Y : Tangle A B}

def Movie.cut (m : Movie X Y) (t) (r : TransverseSlice m.field t) : Tangle A B :=
  ⟨_, m.movieFamily.cut (t := fun _ => t) contDiff_const (fun _ => r),
    (m.west t).1, (m.east t).1⟩

lemma Movie.IsFamily.bot {X Y : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)}
    (h : Movie.IsFamily m) :
    Tangle.IsFamily X := by
  unfold Tangle.IsFamily
  rw [show (fun i => (X i).field) = (fun i => MovieMap.bot (m i).field)
    from funext fun i => (m i).bottom.symm]
  exact h.movieFamily.edge false

lemma Movie.IsFamily.top {X Y : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)}
    (h : Movie.IsFamily m) :
    Tangle.IsFamily Y := by
  unfold Tangle.IsFamily
  rw [show (fun i => (Y i).field) = (fun i => MovieMap.top (m i).field)
    from funext fun i => (m i).top_eq.symm]
  exact h.movieFamily.edge true

lemma Movie.wb (m : Movie X Y) : restrict m.leftEdge (-1) = X.leftEnd :=
by
  have h := congrArg (fun s => restrict s (-1)) m.bottom
  exact h

lemma Movie.wt (m : Movie X Y) : restrict m.leftEdge 1 = Y.leftEnd :=
by
  have h := congrArg (fun s => restrict s (-1)) m.top_eq
  exact h

lemma Movie.eb (m : Movie X Y) : restrict m.rightEdge (-1) = X.rightEnd :=
by
  have h := congrArg (fun s => restrict s (1)) m.bottom
  exact h

lemma Movie.et (m : Movie X Y) : restrict m.rightEdge 1 = Y.rightEnd :=
by
  have h := congrArg (fun s => restrict s (1)) m.top_eq
  exact h

def productRegion (v : ConormalField E) : ConormalField (ℝ × E) :=
  fun p => v p.2 ∘L .snd ℝ ℝ E

lemma productRegion_holds (v : ConormalField E) (x) :
    IsProductAt (productRegion v) x v := fun _ => rfl

lemma productRegion_restrict (v : ConormalField E) (x) : restrict (productRegion v) x = v := rfl

lemma productEnds_productRegion (v : ι → ConormalField E) :
    ProductEnds (fun i => productRegion (v i)) :=
  .of_rays fun _ => Eventually.of_forall fun _ i => productRegion_holds (v i) _

lemma BoundedFamily.productRegion {v : J → ConormalField E} {view : E → TransversePlane}
    (h : BoundedFamily view v) :
    BoundedFamily (fun p => view p.2) (fun i => productRegion (v i)) :=
  ⟨h.regularFamily.submersion (fun _ => Prod.snd) (fun _ _ => .snd ℝ ℝ E) contDiff_snd.snd
    (fun _ _ => hasFDerivAt_snd)
    (fun _ _ p => ⟨(0, p), rfl⟩) (fun _ _ => rfl),
    h.bound.inherit (fun i p m => ⟨i, _, (productRegion_holds _ p.1).mem.mp m, rfl⟩)⟩

lemma HasBoundary.via {s : ConormalField TransversePlane} (h : HasBoundary s A) :
    PreservesOrder (productRegion s) A :=
  fun _ => ⟨h, fun _ => (productRegion_holds _ _).mem.mp⟩

lemma TangleFamily.productRegion {v : J → ConormalField Space} (h : TangleFamily v) :
    MovieFamily (fun i => productRegion (v i)) := by
  refine ⟨h.toBoundedFamily.productRegion, productEnds_productRegion _, .of_rays fun b => ?_⟩
  filter_upwards [h.productEnds.rays b] with x l i p
  apply ContinuousLinearMap.ext; intro w
  exact (l i).apply p.2 (w.1, w.2.2)

def Tangle.still (X : Tangle A B) : Movie X X :=
  ⟨productRegion X.field, X.tangleFamily.productRegion, X.west.via, X.east.via, rfl, rfl⟩

def Movie.retype (m : Movie X Y) {U W : Tangle A B} (b : X = U) (t : Y = W) : Movie U W :=
  ⟨m.field, m.movieFamily, m.west, m.east, m.bottom.trans (congrArg _ b),
      m.top_eq.trans (congrArg _ t)⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
