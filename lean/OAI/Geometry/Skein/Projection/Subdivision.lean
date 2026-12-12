import OAI.Geometry.Skein.Projection.GenericCurve
import OAI.Geometry.Skein.Projection.TiledMap

/-!
Subdivide a movie into rectangles with generic horizontal slices and regular vertical sides, and
extend the construction to closed links.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

abbrev HasTiling (W : FramedSurface) a b l r :=
  ∃(A B : OrientedBoundary) (p : MovieMap A B), TiledMap true W a b l r p

lemma HasTiling.v (h : HasTiling W a t l r) (k : HasTiling W t b l r) : HasTiling W a b l r := by
 obtain ⟨_, _, _, f⟩ := h; obtain ⟨_, _, _, g⟩ := k
 cases (f.realizesMap.west.all _ f.boundaryReadings.end_mem).boundary_eq (g.realizesMap.west.all _ g.boundaryReadings.start_mem)
 cases (f.realizesMap.east.all _ f.boundaryReadings.end_mem).boundary_eq (g.realizesMap.east.all _ g.boundaryReadings.start_mem)
 exact ⟨_, _, _, f.v g⟩

lemma HasTiling.row (h : HasTiling W a b l x) (k : HasTiling W a b x r) : HasTiling W a b l r := by
 obtain ⟨_, _, _, f⟩ := h; obtain ⟨_, _, _, g⟩ := k
 cases f.realizesMap.east.boundary_eq g.realizesMap.west f.lt.le
 exact ⟨_, _, _, f.row g⟩

lemma exists_tiling_of_thin (h : RegularSlab σ t₀ a b) (m : a < b) (d : l < r)
    (p : AdmitsProjection (σ t₀) a b l r)
    (s : (σ t₀).regularSide a b l) (t : (σ t₀).regularSide a b r)
    (e : (σ t₀).genericOn a l r) (f : (σ t₀).genericOn b l r) : HasTiling (σ t₀) a b l r := by
  let A := (h.exists_boundaryStrands m.le s).choose_spec.self_of_nhds
  let B := (h.exists_boundaryStrands m.le t).choose_spec.self_of_nhds

  have U := left_mem_Icc.mpr m.le
  have V := right_mem_Icc.mpr m.le
  obtain ⟨_, _, a⟩ := (h _ U).locally_coloredSlice e (A.all _ U) (B.all _ U) d (fun _ => false)
      (fun _ _ => continuousAt_const)
  obtain ⟨_, _, b⟩ := (h _ V).locally_coloredSlice f (A.all _ V) (B.all _ V) d (fun _ => false)
      (fun _ _ => continuousAt_const)
  obtain ⟨p, _, _, k⟩ := TiledMap.exists_single (d := true)
     ⟨m, A, B, a.self_of_nhds.1.read, b.self_of_nhds.1.read, e.ten, f.ten⟩ p h fun _ => ⟨e, f⟩
  exact ⟨_, _, _, k⟩

lemma RegularSlice.eventually_regularFiber (d : RegularSlice σ t₀ t)
     (k : RegularFiber ((σ t₀).slice t).curve x) :
     ∀ᶠ s in 𝓝 t, RegularFiber ((σ t₀).slice s).curve x := by
   obtain ⟨_, _, w⟩ := k
   exact ((continuousAt_const.prodMk continuousAt_id).eventually
       (d.continuousAt_orderedPoint w)).mono fun _ u => ⟨_, _, u.1⟩

structure LocallyProjectable (W : FramedSurface) (t l r : ℝ) : Prop where
  frequently_regular (x : ℝ) (e : x ∈ Ico l r) : ∃ᶠ y in 𝓝[>] x, RegularFiber (W.slice t).curve y
  countable (x : ℝ) (e : x ∈ Icc l r) : (W.fiber t x).Countable
  visible (x : ℝ) (e : x ∈ Icc l r) (z : TransversePlane) (j : z ∈ W.fiber t x) : Visible (W.conormal (t, x, z))

def locallyExtends (W : FramedSurface) (a b t l r : ℝ) :=
 ∃c e, c < t ∧ t < e ∧
    ∀s u, c ≤ s→u ≤ e→a ≤ s→s < u→u ≤ b → W.genericOn s l r → W.genericOn u l r →
      HasTiling W s u l r

lemma locally_tileable (u : l < r) (m : t ∈ Icc a b)
    (p : RegularFiber ((σ t₀).slice t).curve l)
    (q : RegularFiber ((σ t₀).slice t).curve r)
    (h : RegularSlab σ t₀ a b) (e : LocallyProjectable (σ t₀) t l r) :
    locallyExtends (σ t₀) a b t l r := by
  apply interval_induction (P := locallyExtends (σ t₀) a b t) l r u p q
  · rintro x y i j _ _ ⟨s, f, g, k, w⟩ ⟨s', f', g', k', w'⟩
    exact ⟨max s s', min f f', max_lt g g', lt_min k k',
      fun _ _ v z a b c p q =>
       (w _ _ (le_max_left _ _ |>.trans v) (z.trans (min_le_left ..)) a b c
          (p.part le_rfl j.le) (q.part le_rfl j.le)).row
       (w' _ _ (le_max_right _ _|>.trans v) (z.trans (min_le_right ..)) a b c
          (p.part i.le le_rfl) (q.part i.le le_rfl))⟩
  · exact e.frequently_regular
  intro z g
  obtain ⟨U, w, V, n, f⟩ := locally_thin (h _ m) (e.countable _ g) (e.visible _ g)

  obtain ⟨x, y, d, k, o⟩ := exists_Icc_mem_subset_of_mem_nhds n
  refine ⟨_, k, ?_⟩
  intro i h₁ j h₂ _ ij _ vi vj
  have sub := (Icc_subset_Icc h₁.1 h₂.2).trans o
  obtain ⟨r, s, a', b', c⟩ := exists_Icc_mem_subset_of_mem_nhds
     (inter_mem w (((h _ m).eventually_regularFiber vi).and ((h _ m).eventually_regularFiber vj)))
  have hz : t ∈ interior (Icc r s) := mem_interior_iff_mem_nhds.mpr b'
  rw [interior_Icc] at hz
  refine ⟨r, s, hz.1, hz.2, fun y z i₁ j₂ l p q ui uj => ?_⟩
  have g := (Icc_subset_Icc i₁ j₂).trans c
  exact exists_tiling_of_thin (h.part l q) p ij (f _ _ _ _ (g.trans inter_subset_left) sub)
      (fun t k => (g k).2.1) (fun t k => (g k).2.2) ui uj

structure AdmitsSubdivision (W : FramedSurface) (a b l r : ℝ) :
    Prop extends RegularBoundary W a b l r where
  down : W.genericOn a l r
  up : W.genericOn b l r
  frequently_generic (t : ℝ) (m : t ∈ Ico a b) : ∃ᶠ v in 𝓝[>] t, W.genericOn v l r
  all (t : ℝ) (m : t ∈ Icc a b) : LocallyProjectable W t l r

theorem exists_tiling (h : RegularSlab σ t₀ a b) (e : AdmitsSubdivision (σ t₀) a b l r) :
    HasTiling (σ t₀) a b l r := by
  apply interval_induction (C := fun t => (σ t₀).genericOn t l r) (P := fun a b => HasTiling
      (σ t₀) a b l r) a b e.span e.down e.up
  · exact fun _ _ _ _ f g => f.v g
  · exact e.frequently_generic
  intro t m
  obtain ⟨c, f, n, v, k⟩ := locally_tileable e.wide m (e.left _ m) (e.right _ m) h (e.all _ m)
  exact ⟨_, Icc_mem_nhds n v, fun i p j q => k i j p.1 q.2⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

abbrev emptyBoundary : OrientedBoundary := ⟨0, Fin.elim0⟩

abbrev ClosedWord := Word emptyBoundary emptyBoundary

abbrev ClosedMap := MovieMap emptyBoundary emptyBoundary

abbrev emptyWord := Word.nil emptyBoundary

abbrev emptyIdentity := MovieMap.unit emptyBoundary

variable {S : OrientedCurve}

lemma sorted_empty {p} (h : S.fiber x = ∅) : OrderedFiber S x emptyBoundary p := by
 exact ⟨by rw [h]; exact (Set.range_eq_empty p).symm, fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma empty_elementaryStrip (h : S.band l r=∅) (j : l < r) : ElementaryStrip S l r emptyWord := by
 let p : ℝ→Fin emptyBoundary.n→TransversePlane := fun _ => Fin.elim0
 have k (x) (e:x∈uIcc l r) : OrderedFiber S x emptyBoundary (p x):=sorted_empty <| Set.eq_empty_of_forall_notMem fun w g=>by
     have y : (x, w) ∈ S.band l r := ⟨g, e⟩
     simp [h] at y
 exact .regularStrip ⟨⟨p, j.ne, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x i _ => k x i⟩, j,
     k _ right_mem_uIcc⟩

lemma generic_of_empty (e : W.rectangle a b l r=∅) (m : t ∈ Icc a b) :
    W.genericOn t l r := fun x v => FramedCurve.generic_of_regular _ _ (by
    intro z u
    have h : (t, x, z) ∈ W.rectangle a b l r := ⟨⟨m, u⟩, v⟩
    simp [e] at h) (by
    intro z u
    have h : (t, x, z) ∈ W.rectangle a b l r := ⟨⟨m, u⟩, v⟩
    simp [e] at h)

lemma boundaryStrands_of_empty_fiber
    (h : ∀t ∈ Icc a b, W.fiber t x=∅) : BoundaryStrands W a b x emptyBoundary :=
  ⟨fun _ m => sorted_empty (h _ m), fun i => Fin.elim0 i⟩

lemma empty_boundaryStrands (h : W.rectangle a b l r=∅) (p : x ∈ Icc l r) :
    BoundaryStrands W a b x emptyBoundary :=
  boundaryStrands_of_empty_fiber fun t m => Set.eq_empty_of_forall_notMem fun w g => by
    have y : (t, x, w) ∈ W.rectangle a b l r := ⟨⟨m, g⟩, p⟩
    simp [h] at y

lemma empty_horizontalReading (h : W.rectangle a b l r=∅) (i : t ∈ Icc a b) (j : l < r) :
    HorizontalReading W t l r emptyWord :=
  (empty_elementaryStrip (Set.eq_empty_of_forall_notMem fun w e => by
      obtain ⟨_, s, p⟩ := (mem_horizontalSide_iff j.le).mp e
      have y : (t, w) ∈ W.rectangle a b l r := ⟨⟨i, s⟩, p⟩
      simp [h] at y) j).reads

instance : Subsingleton emptyWord.basedComplex.IsolatedState :=
  ⟨fun _ _ => Subtype.ext (Lee.Tangle.identity_state_eq_iff.mpr
  ((toBoundaryColors emptyBoundary).injective (funext fun i => Fin.elim0 i)))⟩

lemma empty_tiling {s : Bool} (h : W.rectangle a b l r=∅) (i : a < b) (j : l < r) :
    TiledMap s W a b l r emptyIdentity := by
  let d := left_mem_Icc.mpr i.le;let e := right_mem_Icc.mpr i.le
  let m : BoundaryReadings W a b l r emptyWord emptyWord :=
   ⟨i, empty_boundaryStrands h (left_mem_Icc.mpr j.le), empty_boundaryStrands h (right_mem_Icc.mpr j.le),
     empty_horizontalReading h d j, empty_horizontalReading h e j,
     (generic_of_empty h d).ten, (generic_of_empty h e).ten⟩
  refine .single ⟨m, ?_, ?_, ?_, ?_⟩ ?_ (fun _ => ⟨generic_of_empty h d, generic_of_empty h e⟩)
  · have k := two_mul_boundaryCard emptyWord
    simp only [Nat.cast_zero] at k
    rw [show emptyIdentity.q = 0 from rfl, show boundaryCard _ _ = 0 by linarith, sub_zero, h]
    exact EulerBound.empty
  · intro u v _
    cases (Subsingleton.elim (α := emptyWord.basedComplex.IsolatedState) u emptyWord.basedComplex.baseState)
    cases (Subsingleton.elim (α := emptyWord.basedComplex.IsolatedState) v emptyWord.basedComplex.baseState)
    exact ⟨_, m.extends_zero_colors⟩

  · intro u v _ _ _
    cases (Subsingleton.elim (α := emptyWord.basedComplex.IsolatedState) u v)
    simp [coeff, emptyIdentity, MovieMap.unit, MovieMap.identity]
  · intro u v _ _
    cases (Subsingleton.elim (α := emptyWord.basedComplex.IsolatedState) u v);rfl
  have t : W.support∩cube a b l r=∅:=Set.eq_empty_of_forall_notMem fun x k => by
     have y : x ∈ W.rectangle a b l r := ⟨⟨k.2.1, k.1⟩, k.2.2⟩
     simp [h] at y
  refine ⟨⟨0, 0, 0⟩, ?_⟩
  simp [EmbedsOn, t]

abbrev left_void (W : FramedSurface) (a b l : ℝ) := ∀x ∈ W.slab a b, l < x.2.1

abbrev right_void (W : FramedSurface) (a b r : ℝ) := ∀x ∈ W.slab a b, x.2.1 < r

lemma vacancy_left (h : left_void W a b l) :
    ∀t ∈ Icc a b, W.fiber t l=∅:=fun _ m => eq_empty_of_forall_notMem fun w y =>
     lt_irrefl _ (h (_, _, w) ⟨m, y⟩)

lemma vacancy_right (h : right_void W a b r) :
    ∀t ∈ Icc a b, W.fiber t r=∅:=fun _ m => eq_empty_of_forall_notMem fun w y =>
     lt_irrefl _ (h (_, _, w) ⟨m, y⟩)

variable {p q : ClosedMap} {s : Bool}

lemma TiledMap.longer (v : TiledMap s W a b l r p) {l' r'}
   (d : left_void W a b l) (e : right_void W a b r)
   (m : l' < l) (n : r < r') :
    TiledMap s W a b l' r' p := by
 have i : W.rectangle a b l' l=∅:=eq_empty_of_forall_notMem fun z x => (d z x.1).not_ge x.2.2
 have j : W.rectangle a b r r'=∅:=eq_empty_of_forall_notMem fun z x => (e z x.1).not_ge x.2.1
 exact MovieMap.left p ▸ MovieMap.right (emptyIdentity.horizontalComp p) ▸
   (((empty_tiling i v.lt m).row v).row (empty_tiling j v.lt n))

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

def Encloses (W : FramedSurface) a b l r := left_void W a b l ∧ right_void W a b r

abbrev ClosedTiling (d : Bool) (W : FramedSurface) (a b : ℝ) (p : ClosedMap) :=
  ∃l r, Encloses W a b l r ∧ TiledMap d W a b l r p

omit [FiniteDimensional ℝ J] in
lemma Encloses.exists_bounds (h : RegularSlab σ t₀ a b) :
    ∃l r, l < r ∧ Encloses (σ t₀) a b l r := by
  obtain ⟨s, i⟩ :=
    (h.compact_slab.compact.image (continuous_snd (X := ℝ) (Y := Space)).fst).bddBelow
  obtain ⟨t, j⟩ :=
    (h.compact_slab.compact.image (continuous_snd (X := ℝ) (Y := Space)).fst).bddAbove
  refine ⟨s-1, max s t+1, by linarith [le_max_left s t], fun z u => ?_, fun z u => ?_⟩
  · exact lt_of_lt_of_le (show s-1 < s by simp) (i (mem_image_of_mem _ u))
  exact lt_of_le_of_lt (j (mem_image_of_mem _ u)) (show t <
      max s t+1 by linarith [le_max_right s t])

variable {i j : ClosedMap} {d e : Bool}

namespace FramedSurface

def genericSlice (W : FramedSurface) (t : ℝ) := ∀x, (W.slice t).GenericAt x

def projectableSlice (W : FramedSurface) (t : ℝ) := ∀l r, LocallyProjectable W t l r

structure GenericMovie (W : FramedSurface) (a b : ℝ) : Prop where
   span : a < b
   first:W.genericSlice a
   last : W.genericSlice b
   often : ∀t ∈ Ico a b, ∃ᶠ s in 𝓝[>] t, W.genericSlice s
   all : ∀t ∈ Icc a b, W.projectableSlice t

lemma GenericMovie.exists_closedTiling (k : GenericMovie (σ t₀) a b) (h : RegularSlab σ t₀ a b) :
    ∃i, ClosedTiling true (σ t₀) a b i := by
  obtain ⟨l, r, e, d, w⟩ := Encloses.exists_bounds h
  have v := boundaryStrands_of_empty_fiber (vacancy_left d)
  have u := boundaryStrands_of_empty_fiber (vacancy_right w)
  have i:(σ t₀).genericOn a l r:=fun _ _=>k.first _
  have j : (σ t₀).genericOn b l r := fun _ _ => k.last _
  obtain ⟨_, _, _, x⟩ := exists_tiling h (AdmitsSubdivision.mk
    ⟨k.span, e, v.regularSide, u.regularSide, i.ten, j.ten⟩ i j
    (fun _ m => (k.often _ m).mono fun _ t _ _ => t _) (fun s m => k.all s m _ _))
  cases v.boundary_eq x.realizesMap.west k.span.le
  cases u.boundary_eq x.realizesMap.east k.span.le
  exact ⟨_, _, _, ⟨d, w⟩, x⟩

end FramedSurface

namespace Encloses

lemma rectangle_eq_slab (k : Encloses W a b l r) : W.rectangle a b l r = W.slab a b :=
    inter_eq_left.mpr fun x m => ⟨(k.1 x m).le, (k.2 x m).le⟩

omit [FiniteDimensional ℝ J] in
lemma eventually_encloses (v : Encloses (σ t₀) a b l r) (h : RegularSlab σ t₀ a b) :
      ∀ᶠ q in 𝓝 t₀, Encloses (σ q) a b l r := by
   have k := h.compact_slab.eventually_subset (isOpen_Ioo.preimage continuous_snd.fst)
      (show (σ t₀).slab a b ⊆ (fun x => x.2.1) ⁻¹' Ioo l r from
        fun x m => ⟨v.1 _ m, v.2 _ m⟩)
   exact k.mono fun _ h => ⟨fun _ j => (h j).1, fun _ j => (h j).2⟩

end Encloses

namespace ClosedTiling

lemma enlarge {l r} : ∃l' r' : ℝ, l' < l ∧ r < r' := ⟨l-1, r+1, by simp⟩

lemma eventually_tiled (v : ClosedTiling d W a b i) :
   ∃l r, ∀x < l, ∀y > r, Encloses W a b x y ∧ TiledMap d W a b x y i := by
  obtain ⟨l, r, ⟨p, q⟩, t⟩ := v
  exact ⟨l, r, fun x h y k => ⟨⟨fun _ e => h.trans (p _ e), fun _ e => (q _ e).trans k⟩,
        t.longer p q h k⟩⟩

lemma lt (u : ClosedTiling d W a b i) : a < b := by obtain ⟨_, _, _, g⟩ := u; exact g.lt

lemma common {W' : FramedSurface} {c t}
    (u : ClosedTiling d W a b i) (v : ClosedTiling e W' c t j) :
    ∃l r, Encloses W a b l r ∧ TiledMap d W a b l r i ∧ Encloses W' c t l r ∧
      TiledMap e W' c t l r j := by
  obtain ⟨l, r, m⟩ := u.eventually_tiled
  obtain ⟨a, b, n⟩ := v.eventually_tiled
  obtain ⟨x, y, w, z⟩ := enlarge (l := min l a) (r := max r b)
  exact ⟨x, y, and_assoc.mp ⟨m _ (w.trans_le (min_le_left ..)) _
        (lt_of_le_of_lt (le_max_left ..) z),
     n _ (w.trans_le (min_le_right ..)) _ (lt_of_le_of_lt (le_max_right ..) z)⟩⟩

lemma comp
    (u : ClosedTiling d W a t i) (v : ClosedTiling d W t b j) :
   i.target = j.source ∧ ClosedTiling d W a b (i.vcomp j) := by
  obtain ⟨l, r, z, x, k, y⟩ := u.common v
  refine ⟨x.boundaries_match y, l, r, ?_, x.v y⟩
  have w : W.slab a b ⊆ W.slab a t ∪ W.slab t b := by
     intro z e; cases le_total z.1 t with
     | inl h=> exact .inl ⟨⟨e.1.1,h⟩,e.2⟩
     | inr h=> exact .inr ⟨⟨h,e.1.2⟩,e.2⟩
  exact ⟨fun _ h => (w h).elim (z.1 _) (k.1 _), fun _ h => (w h).elim (z.2 _) (k.2 _)⟩

theorem unique (h : ClosedTiling d (σ t₀) a b i) (k : ClosedTiling e (σ t₀) a b j)
    (t : RegularSlab σ t₀ a b) : i.Homotopic j := by
  obtain ⟨_, _, _, x, _, y⟩ := h.common k
  exact TiledMap.unique x y t

theorem locally_constant (v : ClosedTiling true (σ t₀) a b i) (h : RegularSlab σ t₀ a b) :
    ∀ᶠ q in 𝓝 t₀, RegularSlab σ q a b → ClosedTiling false (σ q) a b i := by
   obtain ⟨l, r, k, t⟩ := v
   filter_upwards [k.eventually_encloses h, t.locally_constant h] with q i j n
   exact ⟨l, r, i, j n⟩

theorem degree (v : ClosedTiling d W a b i) : EulerBound (W.slab a b) 3 (-i.q) := by
  obtain ⟨_, _, u, t⟩ := v
  have h := two_mul_boundaryCard i.source
  have e := t.realizesMap.eulerCount
  simp only [Nat.cast_zero] at h
  rwa [show boundaryCard emptyBoundary emptyBoundary =
      0 by linarith, zero_sub, u.rectangle_eq_slab] at e

end ClosedTiling

lemma ClosedTiling.congr (v : ClosedTiling d W a b i) (h : i.Homotopic j) :
    ClosedTiling d W a b j := by
 obtain ⟨_, _, k, t⟩ := v;exact ⟨_, _, k, t.eqv h⟩

lemma ClosedTiling.persists {D : Set J} (k : IsPreconnected D)
    (h : ∀p ∈ D, RegularSlab σ p a b) (t : ∀p ∈ D, ∃i, ClosedTiling true (σ p) a b i)
    {p q : J} (x : p ∈ D) (y : q ∈ D) (u : ClosedTiling true (σ p) a b i) :
    ClosedTiling true (σ q) a b i := by
  have m : IsPreconnected (univ : Set D) := by
     rwa [←preconnectedSpace_iff_univ, ←isPreconnected_iff_preconnectedSpace]
  let f := fun z : D => ClosedTiling true (σ z.val) a b i
  apply (show f ⟨p, x⟩ ↔ f ⟨q, y⟩ from ?_).mp u
  rw [Projection.locally_constant f (I := univ) _ m (mem_univ (⟨p, x⟩ : D)) (mem_univ ⟨q, y⟩)]
  intro z _
  obtain ⟨j, r⟩ := t _ z.prop
  filter_upwards [continuousAt_subtype_val.eventually (r.locally_constant (h _ z.prop))] with w jn
  obtain ⟨l, e⟩ := t _ w.prop
  have b := h _ w.prop
  have g := jn b
  exact propext ⟨fun v => r.congr ((g.unique v b)),
     fun v => e.congr ((e.unique g b).trans (r.unique v (h _ z.prop)))⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

namespace FramedSurface

def pullback (W : FramedSurface) (f : SpaceTime→SpaceTime) : FramedSurface where
 support := f ⁻¹' W.support
 conormal x := W.conormal (f x) ∘L fderiv ℝ f x

lemma pullback_id (W : FramedSurface) : W.pullback (fun x => x) = W := by
 simp [FramedSurface.pullback]

end FramedSurface
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

structure RegularMovie (σ : J→FramedSurface) (p : J) (a b : ℝ) : Prop where
 regularSlab : RegularSlab σ p a b
 span : a < b
 begin : (σ p).genericSlice a
 end_ : (σ p).genericSlice b

variable {σ : J→FramedSurface} {a b t : ℝ}
namespace RegularSlice

lemma pull {p : K} {r : K→J}
 (c : SmoothNear r p)
 (s : RegularSlice σ (r p) t) :
 RegularSlice (σ ∘ r) p t :=
 of_framedLocus (fun v => (s.framedLocus v).pull c)
    (UpperCompactAt.locally_compact_bound
     ((s.upperCompact.back (fun w : K×ℝ => (r w.1, w.2))
       ((c.self_of_nhds.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd (x := (p, t))))))

end RegularSlice

lemma RegularMovie.pull {p : K} {r : K→J}
 (s : RegularMovie σ (r p) a b)
 (c : SmoothNear r p) : RegularMovie (σ ∘ r) p a b :=
 ⟨fun _ m => (s.regularSlab _ m).pull c, s.span, s.begin, s.end_⟩

variable {p : J}

lemma slice_pullback_eq {f : J→SpaceTime→SpaceTime}
 (W : FramedSurface) (n : ContDiff ℝ ∞ (uncurry f))
 (e : ∀x : Space, f p (t, x) = (t, x)) :
 (W.pullback (f p)).slice t = W.slice t := by
 unfold FramedSurface.slice
 apply congr (congrArg FramedCurve.mk ?_) ?_
 · exact Set.ext fun x=> show f p (t,x)∈ W.support ↔ (t,x)∈ W.support by rw [e x]
 funext v
 have s :=
   ((n.comp (f := fun x => (p, x)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
       (t, v))
 have g := (hasFDerivAt_const (𝕜 := ℝ) t v).prodMk (hasFDerivAt_id v)
 have z :=
   g.unique ((s.hasFDerivAt.comp v g).congr_of_eventuallyEq
       (Eventually.of_forall fun y => (e y).symm))
 rw [show (W.pullback _).conormal (t, v) = W.conormal (f p (t, v)) ∘L fderiv ℝ (f p)
     (t, v) from rfl, e]
 exact congrArg (fun h : Space→L[ℝ]SpaceTime => W.conormal (t, v) ∘L h) z.symm

namespace RegularMovie

/-- Coordinate change equal to identity off compact spatial set. -/
lemma pullback_spatial {f : J→SpaceTime→SpaceTime}
 (h : RegularMovie σ p a b) (n : ContDiff ℝ ∞ (uncurry f)) (m : SmoothInvertible (f p))
 (s : ∀e : SpaceTime, e.1 ∉ Ioo a b→ f p e = e)
 (c : ∃K, IsCompact K ∧ ∀ᶠ q in 𝓝 p, ∀e : SpaceTime, e.2 ∉ K→ f q e = e) :
 RegularMovie (fun j => (σ j).pullback (f j)) p a b := by

 have w (e : SpaceTime) (d : e.1 ∈ Icc a b) : (f p e).1 ∈ Icc a b := by
   by_contra b
   have z := s (f p e) (fun i => b (Ioo_subset_Icc_self i))
   exact b ((m.bijective.1 z).symm ▸ d)
 refine ⟨fun t g => (RegularSlice.of_framedLocus ?_ ?_), h.span, ?_, ?_⟩
 · intro v
   exact ((h.regularSlab _ (w (t, v) g)).framedLocus _).pullback
      (Eventually.of_forall fun _ => contDiffAt_id) (Eventually.of_forall fun _ => n.contDiffAt) (m.surjective_fderiv _)
 · obtain ⟨K, k, l⟩ := c
   obtain ⟨H, u, r⟩ := (h.regularSlab t g).upperCompact.locally_compact_bound
   refine ⟨K∪H, k.union u, ((continuousAt_fst (p := (p, t))|>.eventually l).and r).mono ?_⟩
   rintro ⟨z, y⟩ ⟨q, x⟩ v e
   by_cases d : v ∈ K
   · exact .inl d
   exact Or.inr (x (by

      change f z (y, v) ∈ (σ z).support at e
      rw [q _ d] at e
      exact e))
 · rw [FramedSurface.genericSlice, slice_pullback_eq _ n (fun _ => s _ left_notMem_Ioo)]
   exact h.begin
 rw [FramedSurface.genericSlice, slice_pullback_eq _ n (fun _ => s _ right_notMem_Ioo)]
 exact h.end_

end RegularMovie

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

lemma visible (f : SurfaceFrame)
 (m : f (0, e₃) = 0 ∧ f (0, e₂) = 0→ False) : Visible f := by
 by_contra! i
 obtain ⟨u, g, l, r⟩ := exists_common_kernel f dy
 obtain ⟨v, b, w, n⟩ := exists_common_kernel f dz
 have a : u.1 = 0 ∧ u.2.1 = 0 := Prod.ext_iff.mp (i _ g)
 have t : v.1 = 0 ∧ v.2.1 = 0 := Prod.ext_iff.mp (i _ b)
 change u.2.2.1 = 0 at l
 change v.2.2.2 = 0 at w
 have h:u.2.2.2 • ((0,e₃):SpaceTime)=u:=by ext <;> simp [e₃,l,a]
 have j:v.2.2.1 • ((0,e₂):SpaceTime)=v:=by ext <;> simp [e₂,w,t]
 apply m
 have y : u.2.2.2 ≠ 0 := fun x => r (by simpa [x] using h.symm)
 have k : v.2.2.1 ≠ 0 := fun x => n (by simpa [x] using j.symm)
 exact ⟨(smul_eq_zero.mp ((f.map_smul ..).symm.trans ((congrArg f h).trans g))).resolve_left y,
    (smul_eq_zero.mp ((f.map_smul ..).symm.trans ((congrArg f j).trans b))).resolve_left k⟩

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

namespace RegularSlice
variable {σ : J→FramedSurface} {p : J} {t : ℝ}

lemma projectableSlice (d : RegularSlice σ p t) (e : (σ p).genericSlice t) :
    (σ p).projectableSlice t := by
 refine fun _ _ => ⟨fun x _ => (d.genericFiberAt x (e x)).generic_event.frequently_regular,
  fun x _ => (d.genericFiberAt x (e x)).finite_fiber.countable, fun x _ u i => visible _ fun g => ?_⟩
 have j : ((σ p).slice t).conormal (x, u) e₃ = 0 := g.1
 have v:vx (((σ p).slice t).conormal (x,u))=0:=by simp [vx,j,det]
 exact ((e x).fold u i v).1 (by simp [vy, j, det])

lemma countable_fiber (d : RegularSlice σ p t) {x : ℝ}
 (e: {u∈(σ p).fiber t x|vx (((σ p).slice t).conormal (x,u))=0}.Countable):
    ((σ p).fiber t x).Countable := by

 have f(u : TransversePlane) (z : u ∈ (σ p).fiber t x) :
     exists_localParametrization (framedSlices σ) (p, t) (x, u) := by

    have i := (d.framedLocus _).form (show (t, x, u) ∈ _ from z)
    have k := i.pullback (a := Eventually.of_forall fun _ => contDiffAt_fst)
       (r := fun n : J×ℝ => n.1) (l := fun n : J×ℝ => Prod.mk n.2)
       (p := (p, t)) (x := (x, u))
       (b := Eventually.of_forall fun _ => contDiffAt_fst.snd.prodMk contDiffAt_snd)
    obtain ⟨g, c, j, k⟩ := k
    refine ⟨_, c, j, k.mono fun z i h => ?_⟩
    rw [i h]
    exact congrArg (ContinuousLinearMap.comp _)
       ((((hasFDerivAt_const z.1.2 z.2).prodMk (hasFDerivAt_id _)).fderiv))
 let D := {u∈(σ p).fiber t x| vx (((σ p).slice t).conormal (x,u))≠0}
 have w : D.Countable := by
   have i : IsDiscrete D := by
     rw [isDiscrete_iff_nhdsWithin]
     intro u h
     obtain ⟨v, m⟩ :=
       regular_chart (f u h.1) (show u ∈ (framedSlices σ (p, t)).fiber x from h.1) h.2

     apply le_antisymm _ (pure_le_nhdsWithin h)
     rw [← principal_singleton, le_principal_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter]
     refine ⟨_, ((continuousAt_const (y := (p, t))).prodMk
       (continuousAt_const.prodMk continuousAt_id) (x := u)).eventually m.unique, ?_⟩
     rintro a ⟨l, t⟩
     exact (l t.1).symm.trans m.root
   have : DiscreteTopology D := i.to_subtype
   exact Set.countable_coe_iff.mp <|TopologicalSpace.separableSpace_iff_countable.mp inferInstance
 exact (e.union w).mono fun u h => if y : vx (((σ p).slice t).conormal (x, u)) =
   0 then .inl ⟨h, y⟩ else .inr ⟨h, y⟩

end RegularSlice

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter Function
open scoped Classical _root_.Topology ContDiff

abbrev unitSegment : Set ℝ := Icc 0 1

lemma zero_mem_unitSegment : (0 : ℝ) ∈ unitSegment := by simp [unitSegment]

lemma one_mem_unitSegment : (1:ℝ)∈unitSegment:=by simp [unitSegment]

/-- Paths for predicates on smooth families, direct with coordinate smooth reparameterization. -/
structure PathCondition (Z : Type*) where
 valid : (ℝ→Z)→ℝ→ Prop
 germ {x y t} : x=ᶠ[𝓝 t] y → valid x t→ valid y t
 reparam {x : ℝ→Z} {t : ℝ} {r : ℝ→ℝ} : SmoothNear r t→ valid x (r t)→valid (x ∘ r) t

namespace PathCondition
variable {Z : Type*} (P : PathCondition Z)

def Admissible (z : Z) := P.valid (fun _ => z) 0

def Along (σ : ℝ→Z) := ∀p ∈ unitSegment, P.valid σ p

def ConnectedBy (x y : Z) := ∃σ, P.Along σ ∧ σ 0 = x ∧ σ 1 = y

variable {P} {x y z : Z}

lemma Admissible.sits {t : ℝ} (h : P.Admissible x) : P.valid (fun _ => x) t :=
 P.reparam (x := fun _ => x) (r := fun _ => 0) (Eventually.of_forall fun _ => contDiffAt_const) h

lemma single {t : ℝ} {σ} (h : P.valid σ t) : P.Admissible (σ t) :=
 P.reparam (r := fun _ => t) (Eventually.of_forall fun _ => contDiffAt_const) h

lemma ConnectedBy.refl (e : P.Admissible x) : P.ConnectedBy x x := ⟨_, fun _ _ => e.sits, rfl, rfl⟩

lemma ConnectedBy.first (e:P.ConnectedBy x y): P.Admissible x:=by
 obtain ⟨σ, v, rfl, rfl⟩ := e
 exact single (v _ zero_mem_unitSegment)

lemma ConnectedBy.symm (e : P.ConnectedBy x y) : P.ConnectedBy y x := by
 obtain ⟨σ, v, rfl, rfl⟩ := e
 refine ⟨σ ∘ (fun t => 1-t), fun p a => P.reparam
   (Eventually.of_forall fun _ => contDiffAt_const.sub contDiffAt_id)
   (v _ ⟨sub_nonneg.mpr a.2, sub_le_self _ a.1⟩),by simp,by simp⟩

open Real

lemma smoothTransition_mem (x) : smoothTransition x ∈ unitSegment :=
    ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩

lemma ConnectedBy.trans (e : P.ConnectedBy x y) (d : P.ConnectedBy y z) : P.ConnectedBy x z := by
 obtain ⟨σ, v, rfl, rfl⟩ := e
 obtain ⟨β, w, i, rfl⟩ := d
 let a : ℝ→ℝ := fun p => smoothTransition (3*p)
 let b : ℝ→ℝ := fun p => smoothTransition (3*p-2)
 let f : ℝ→Z := fun p => if p < 1/2 then σ (a p) else β (b p)
 refine ⟨f, ?_, by simp [f, a], by norm_num [f, b]⟩
 intro t _
 by_cases h : t < 1/2
 · exact P.germ (x := σ ∘ a)
      ((show ∀ᶠ p in 𝓝 t, p < 1/2 from gt_mem_nhds h).mono fun _ j => (ite_eq_left j).symm)
      (P.reparam (Eventually.of_forall fun _ => smoothTransition.contDiffAt.comp _
         (contDiffAt_const.mul contDiffAt_id)) (v _ (smoothTransition_mem _)))

 refine P.germ (x := β ∘ b) ?_
    (P.reparam (Eventually.of_forall fun _ => smoothTransition.contDiffAt.comp _
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)) (w _ (smoothTransition_mem _)))
 filter_upwards [show ∀ᶠ s in 𝓝 t,(1:ℝ)/3<s from lt_mem_nhds <| by linarith] with p h
 dsimp only [comp_apply, b, f, a]
 split
 · rw [smoothTransition.one_of_one_le (x := 3*p) (by linarith),
       smoothTransition.zero_of_nonpos (by linarith),i]
 rfl

end PathCondition

section
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
 {a b t : ℝ} {σ τ : J→FramedSurface} {p : J}

lemma RegularSlice.germ (h : RegularSlice σ p t) (s : σ=ᶠ[𝓝 p] τ) : RegularSlice τ p t := by
 refine ⟨⟨by simpa only [framedSlices,s.self_of_nhds] using h.upperCompact.compact,
    fun {U} o i => ((continuousAt_fst (p := (p, t))|>.eventually s).and
      (h.upperCompact.eventually_subset o (by simpa only [framedSlices,s.self_of_nhds] using i))).mono
     fun z ⟨w,l⟩=>by simpa only [framedSlices,w] using l⟩,
   by simpa only [s.self_of_nhds] using h.rank,?_⟩
 intro v x
 obtain ⟨g, n, o, m⟩ := h.implicitSurface _ (s.self_of_nhds.symm ▸ x)
 have q : ∀ᶠ z in 𝓝 (p, t, v), σ z.1 = τ z.1 := (continuousAt_fst (p := (p, t, v))).eventually s

 exact ⟨g, n, (q.and o).mono fun _ e => e.1 ▸ e.2,
   (q.and m).mono fun _ e => e.1 ▸ e.2⟩

end

def movieCondition (a b : ℝ) : PathCondition FramedSurface where
 valid σ p := RegularMovie σ p a b
 germ e t := ⟨fun i j => (t.regularSlab i j).germ e, t.span, e.self_of_nhds ▸ t.begin, e.self_of_nhds ▸ t.end_⟩
 reparam c v := v.pull c

abbrev AdmissibleMovie (W : FramedSurface) (a b) := (movieCondition a b).Admissible W

end

end OAI.Geometry.Skein.Projection
