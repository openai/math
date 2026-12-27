module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
public import Mathlib.AlgebraicGeometry.AffineSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartScheme.Scheme

/-! Relative affine space with coordinates, and smooth chart predicates. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
namespace BSD.Moon

variable (I : Type) [Finite I]

@[instance_reducible]
def affine (Y : Land) : Land :=
  Y.over (𝔸(I; Y.scm) ↘ Y.scm)

lemma affine_scm (Y : Land) : (affine I Y).scm = 𝔸(I; Y.scm) := rfl

def axis (Y : Land) : affine I Y ⟶ Y := Land.arrow (𝔸(I; Y.scm) ↘ Y.scm)

def spot (Y : Land) : I → (affine I Y).Sec := AffineSpace.coord Y.scm

variable {I} {X Y Z : Land}

def coord (f : X ⟶ Y) (s : I → X.Sec) : X ⟶ affine I Y :=
  Land.arrow (AffineSpace.homOfVector f.scm s)

lemma axis_scm (I : Type) [Finite I] (Y : Land) :
    (axis I Y).scm = (𝔸(I; Y.scm) ↘ Y.scm) := Land.arrow_scm _

lemma coord_scm (f : X ⟶ Y) (s : I → X.Sec) :
    (coord f s).scm = AffineSpace.homOfVector f.scm s := Land.arrow_scm _

@[simp, reassoc]
lemma coord_axis (f : X ⟶ Y) (s : I → X.Sec) :
    coord f s ≫ axis I Y = f := by
  apply Land.arrow_ext
  rw [Land.comp_scm, coord_scm, axis_scm]
  exact AffineSpace.homOfVector_over ..

@[simp]
lemma coord_res (f : X ⟶ Y) (s : I → X.Sec) (i : I) :
    (coord f s).res (spot I Y i) = s i := by
  change (coord f s).scm.appTop _ = _
  rw [coord_scm]
  exact AffineSpace.homOfVector_appTop_coord ..

lemma affine_ext {f g : X ⟶ affine I Y}
    (w : f ≫ axis I Y = g ≫ axis I Y)
    (h : ∀ i, f.res (spot I Y i) = g.res (spot I Y i)) : f = g := by
  apply Land.arrow_ext
  apply AffineSpace.hom_ext _ h
  rw [← axis_scm, ← Land.comp_scm, ← Land.comp_scm, w]

lemma comp_coord (a : Z ⟶ X) (f : X ⟶ Y) (s : I → X.Sec) :
    a ≫ coord f s = coord (a ≫ f) (fun i => a.res (s i)) :=
  affine_ext (by simp [Category.assoc]) (by simp)

@[simp]
lemma coord_axis_spot (I : Type) [Finite I] (Y : Land) :
    coord (axis I Y) (spot I Y) = 𝟙 _ :=
  affine_ext (by simp) (by simp)

/-- These coordinates give a smooth chart (assume separated). -/
def Frame (f : X ⟶ Y) (s : I → X.Sec) : Prop :=
  SepMap f ∧ Et (coord f s)

/-- Existence of global coordinates making a chart. -/
def Chart (d : ℕ) (f : X ⟶ Y) : Prop :=
  ∃ s : Fin d → X.Sec, Frame f s

end BSD.Moon

namespace BSD.Moon

variable (I : Type) [Finite I]

lemma axis_affine (Y : Land) : IsAffineHom (axis I Y).scm := by
  rw [axis_scm]; infer_instance

lemma axis_sepMap (Y : Land) : SepMap (axis I Y) := by
  have := axis_affine I Y
  infer_instance

variable {X Y Z W : Land}

def affineMap (f : X ⟶ Y) : affine I X ⟶ affine I Y :=
  coord (axis I X ≫ f) (spot I X)

@[simp]
lemma affineMap_axis (f : X ⟶ Y) : affineMap I f ≫ axis I Y = axis I X ≫ f :=
  coord_axis ..

@[simp]
lemma affineMap_res (f : X ⟶ Y) (i : I) :
    (affineMap I f).res (spot I Y i) = spot I X i := coord_res ..

lemma affineMap_pb (f : X ⟶ Y) : PB (affineMap I f) (axis I X) (axis I Y) f := by
  apply PB.of_scm
  unfold affineMap
  rw [coord_scm, Land.comp_scm, axis_scm, axis_scm]
  exact AffineSpace.isPullback_map _

variable {I} {J : Type} [Finite J] {f : X ⟶ Y} {s : I → X.Sec}

lemma coord_affineMap (f : X ⟶ Y) (s : I → X.Sec) (g : Y ⟶ Z) :
    coord f s ≫ affineMap I g = coord (f ≫ g) s :=
  affine_ext (by rw [Category.assoc, affineMap_axis, coord_axis, ← Category.assoc, coord_axis])
    (by simp)

lemma pb_coord {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z} (sq : PB a b f g)
    (s : I → X.Sec) :
    PB a (coord b (fun i => a.res (s i))) (coord f s) (affineMap I g) := by
  refine PB.of_bot ?_ ?_ (affineMap_pb I g)
  · rw [coord_axis, coord_axis]; exact sq
  · rw [comp_coord, coord_affineMap, sq.w]

lemma frame_axis (I : Type) [Finite I] (Y : Land) : Frame (axis I Y) (spot I Y) :=
  ⟨axis_sepMap _ _, by rw [coord_axis_spot]; exact .id _⟩

lemma Frame.bc (h : Frame f s) {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (sq : PB a b f g) : Frame b (fun i => a.res (s i)) :=
  ⟨h.1.bc sq, h.2.bc (pb_coord sq s)⟩

lemma Frame.pre_et (h : Frame f s) {a : Z ⟶ X} (ha : Et a) (hs : SepMap a) :
    Frame (a ≫ f) (fun i => a.res (s i)) :=
  ⟨hs.comp h.1, by rw [← comp_coord]; exact ha.comp h.2⟩

lemma Frame.post_et (h : Frame f s) {g : Y ⟶ Z} (hg : Et g) (hs : SepMap g) :
    Frame (f ≫ g) s :=
  ⟨h.1.comp hs, by
    rw [← coord_affineMap]
    exact h.2.comp (hg.bc (affineMap_pb I g).flip)⟩

lemma Frame.sepMap (h : Frame f s) : SepMap f := h.1

lemma Frame.et_coord (h : Frame f s) : Et (coord f s) := h.2

lemma Frame.sepMap_coord (h : Frame f s) : SepMap (coord f s) :=
  SepMap.of_comp (show SepMap (coord f s ≫ axis I Y) from by rw [coord_axis]; exact h.1)

/-- Change coordinates by an automorphism (or étale map). -/
lemma Frame.change (h : Frame f s) (u : affine I Y ⟶ affine J Y) (hu : Et u)
    (base : u ≫ axis J Y = axis I Y) (t : J → X.Sec)
    (eq : ∀ j, (coord f s).res (u.res (spot J Y j)) = t j) : Frame f t := by
  have w : coord f s ≫ u = coord f t :=
    affine_ext (by simp [Category.assoc, base]) (by simp [eq])
  exact ⟨h.1, w ▸ h.2.comp hu⟩

lemma Frame.reindex (h : Frame f s) (e : J ≃ I) : Frame f (fun j => s (e j)) := by
  let u := coord (axis I Y) (fun j => spot I Y (e j))
  let v := coord (axis J Y) (fun i => spot J Y (e.symm i))
  have : IsIso u := ⟨v,
    affine_ext (by simp [u,v,Category.assoc]) (by simp [u,v]),
    affine_ext (by simp [u,v,Category.assoc]) (by simp [u,v])⟩
  exact h.change u (.of_iso _) (coord_axis ..) _ (by simp [u])

instance iso_axis [IsEmpty I] (Y : Land) : IsIso (axis I Y) := by
  let v := coord (𝟙 Y) (fun _ : I => 0)
  exact ⟨v, affine_ext (by simp [Category.assoc, v]) (by exact isEmptyElim), coord_axis ..⟩

lemma Frame.et [IsEmpty I] (h : Frame f s) : Et f := by
  rw [← coord_axis f s]; exact h.2.comp (.of_iso _)

lemma Et.frame [IsEmpty I] (h : Et f) (hs : SepMap f) (s : I → X.Sec) : Frame f s := by
  refine ⟨hs, ?_⟩
  have e : coord f s = f ≫ inv (axis I Y) :=
    affine_ext (by simp [Category.assoc]) (by exact isEmptyElim)
  rw [e]
  exact h.comp (.of_iso _)

private lemma split_iso (I J : Type) [Finite I] [Finite J] (Y : Land) :
    ∃ u : affine I (affine J Y) ⟶ affine (I ⊕ J) Y,
      IsIso u ∧ ∀ (X : Land) (f : X ⟶ Y) (s : I → X.Sec) (t : J → X.Sec),
      coord (coord f t) s ≫ u = coord f (Sum.elim s t) := by
  let b := axis I (affine J Y)
  let u := coord (b ≫ axis J Y)
    (Sum.elim (spot I (affine J Y)) (fun j => b.res (spot J Y j)))
  have hu (X : Land) (f : X ⟶ Y) (s : I → X.Sec) (t : J → X.Sec) :
      coord (coord f t) s ≫ u = coord f (Sum.elim s t) := by
    apply affine_ext
    · rw [Category.assoc, coord_axis, coord_axis, ← Category.assoc, coord_axis, coord_axis]
    · rintro (i|j)
      · simp [u]
      · simp [u]
        rw [← Land.comp_res_apply, coord_axis, coord_res]

  let q := spot (I ⊕ J) Y
  let v := coord (coord (axis (I ⊕ J) Y) (fun j => q (.inr j))) (fun i => q (.inl i))
  refine ⟨u, ⟨v, ?_, ?_⟩, hu⟩
  · refine affine_ext (affine_ext ?_ ?_) ?_
    · simp [u,v,Category.assoc,b]
    · simp [u,v,q,b]
    · simp [u,v,q]
  · rw [hu]
    exact affine_ext (by simp) (by rintro (i|j) <;> simp [q])

lemma frame_split (f : X ⟶ Y) (s : I → X.Sec) (t : J → X.Sec) :
    Frame (coord f t) s ↔ Frame f (Sum.elim s t) := by
  obtain ⟨u,hu,w⟩ := split_iso I J Y
  constructor
  · rintro ⟨hs,he⟩
    have h := hs.comp (axis_sepMap _ Y)
    rw [coord_axis] at h
    exact ⟨h, by rw [← w]; exact he.comp (.of_iso _)⟩
  · rintro ⟨hs,he⟩
    have h : SepMap (coord f t ≫ axis J Y) := by rw [coord_axis]; exact hs
    refine ⟨.of_comp h, ?_⟩
    rw [← Category.comp_id (coord (coord f t) s), ← IsIso.hom_inv_id u,
      ← Category.assoc, w]
    exact he.comp (.of_iso _)

lemma Frame.comp (h : Frame f s) {g : Y ⟶ Z} {t : J → Y.Sec} (k : Frame g t) :
    Frame (f ≫ g) (Sum.elim s (fun j => f.res (t j))) := by
  rw [← frame_split, ← comp_coord]
  exact h.post_et k.2 k.sepMap_coord

lemma Frame.prod (h : Frame f s) {g : Z ⟶ Y} {t : J → Z.Sec} (k : Frame g t)
    {a : W ⟶ X} {b : W ⟶ Z} (sq : PB a b f g) :
    Frame (a ≫ f) (Sum.elim (fun i => a.res (s i)) (fun j => b.res (t j))) := by
  rw [sq.w]; exact (h.bc sq).comp k

lemma Frame.chart (h : Frame f s) : Chart (Nat.card I) f := by
  let e := Finite.equivFin I
  exact ⟨_, h.reindex e.symm⟩

variable {d : ℕ}

lemma Chart.bc (h : Chart d f) {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (sq : PB a b f g) : Chart d b := by
  obtain ⟨_,h⟩ := h; exact ⟨_, h.bc sq⟩

lemma Chart.sepMap (h : Chart d f) : SepMap f := by
  obtain ⟨_,h⟩ := h; exact h.1

lemma Chart.pre_et (h : Chart d f) {a : Z ⟶ X} (ha : Et a) (hs : SepMap a) :
    Chart d (a ≫ f) := by
  obtain ⟨_,h⟩ := h; exact ⟨_, h.pre_et ha hs⟩

lemma Chart.post_et (h : Chart d f) {g : Y ⟶ Z} (hg : Et g) (hs : SepMap g) :
    Chart d (f ≫ g) := by
  obtain ⟨_,h⟩ := h; exact ⟨_, h.post_et hg hs⟩

lemma Chart.et (h : Chart 0 f) : Et f := by
  obtain ⟨_,h⟩ := h; exact h.et

lemma Et.chart (h : Et f) (hs : SepMap f) : Chart 0 f :=
  ⟨_, h.frame hs (fun _ => 0)⟩

lemma Chart.comp (h : Chart d f) {e : ℕ} {g : Y ⟶ Z} (k : Chart e g) :
    Chart (d + e) (f ≫ g) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  simpa using (h.comp k).chart

lemma Chart.step (h : Chart (d + 1) f) :
    ∃ u : X ⟶ affine Unit Y, Chart d u ∧ u ≫ axis Unit Y = f := by
  let e : Fin d ⊕ Unit ≃ Fin (d + 1) :=
    Fintype.equivOfCardEq (by simp)
  obtain ⟨s,h⟩ := h
  refine ⟨coord f (fun j => s (e (.inr j))), ⟨fun i => s (e (.inl i)), ?_⟩, coord_axis ..⟩
  rw [frame_split]
  convert h.reindex e using 1
  funext a; cases a <;> rfl

lemma Chart.post_op (h : Chart d f) {g : Y ⟶ Z} (hg : Op g) : Chart d (f ≫ g) :=
  h.post_et hg.et hg.sepMap

lemma axis_dim (I : Type) [Finite I] (Y : Land) :
    SmoothOfRelativeDimension (Nat.card I) (axis I Y).scm := by
  rw [axis_scm]
  exact ChartScheme.relativeDimension ..

lemma Frame.dim (h : Frame f s) :
    SmoothOfRelativeDimension (Nat.card I) f.scm := by
  rw [← coord_axis f s, Land.comp_scm, ← zero_add (Nat.card I)]
  have := axis_dim I Y
  have := h.2
  infer_instance

lemma Chart.dim (h : Chart d f) :
    SmoothOfRelativeDimension d f.scm := by
  obtain ⟨_,h⟩ := h; simpa using h.dim

lemma Chart.sm (h : Chart d f) : SM f :=
  have := h.dim
  SmoothOfRelativeDimension.smooth d _

lemma Frame.sm (h : Frame f s) : SM f := h.chart.sm

lemma axis_sm (I : Type) [Finite I] (Y : Land) : SM (axis I Y) :=
  (frame_axis _ _).sm

lemma Chart.of_et {e : X ⟶ affine (Fin d) Y} (he : Et e) (hs : SepMap f)
    (w : e ≫ axis (Fin d) Y = f) : Chart d f := by
  subst f
  exact ⟨_, (frame_axis _ _).pre_et he hs.of_comp⟩

open Land

private lemma of_chart (U : X.scm.Opens)
    (e : U.toScheme ⟶ 𝔸(Fin d; Y.scm)) (hu : IsAffineOpen U) (he : Etale e)
    (w : e ≫ (𝔸(Fin d; Y.scm) ↘ Y.scm) = U.ι ≫ f.scm) :
    Chart d (X.ι U ≫ f) := by
  have : IsAffine (X.cut U).scm := hu
  apply Chart.of_et (e := arrow e)
  · unfold Et; rw [arrow_scm]; exact he
  · infer_instance
  · apply arrow_ext
    rw [comp_scm, axis_scm, arrow_scm, comp_scm, ι_scm]
    exact w

lemma SM.chart (h : SM f) (x : X.Pt) :
    ∃ (U : Land) (j : U ⟶ X) (d : ℕ), Op j ∧ x ∈ Set.range j ∧
      Chart d (j ≫ f) ∧ IsAffine U.scm := by
  obtain ⟨U,d,e,hu,hx,he,w⟩ := ChartScheme.smooth f.scm x.top
  exact ⟨_,X.ι U,d,X.op_ι U,by rw [range_ι]; exact hx, of_chart U e hu he w, hu⟩

lemma dim_chart (h : SmoothOfRelativeDimension d f.scm) (x : X.Pt) :
    ∃ (U : Land) (j : U ⟶ X), Op j ∧ x ∈ Set.range j ∧
      Chart d (j ≫ f) ∧ IsAffine U.scm := by
  obtain ⟨U,e,hu,hx,he,w⟩ := ChartScheme.smooth_dim f.scm h x.top
  exact ⟨_,X.ι U,X.op_ι U,by rw [range_ι]; exact hx, of_chart U e hu he w, hu⟩

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Countable R]

lemma affine_ext_eval {u v : spec R ⟶ affine I Y}
    (w : u ≫ axis I Y = v ≫ axis I Y)
    (h : ∀ i, u.eval (spot I Y i) = v.eval (spot I Y i)) : u = v :=
  affine_ext w (fun i => (specEquiv R).injective (h i))

lemma affine_exists_eval (v : spec R ⟶ Y) (x : I → R) :
    ∃ u : spec R ⟶ affine I Y, u ≫ axis I Y = v ∧
      ∀ i, u.eval (spot I Y i) = x i := by
  refine ⟨coord v (fun i => (specEquiv R).symm (x i)), coord_axis .., fun i => ?_⟩
  simp [Arrow.eval]

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
