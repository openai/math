import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Orientation
import OAI.Geometry.Manifold.TorusModel

/-!
An orientation assigns orientations to tangent spaces, locally constant in chart coordinates. Local
diffeomorphisms act by pullback along their derivatives.
-/

/-! ## Local calculation with orientations -/

namespace OAI.Geometry.Manifold.TangentOrientation

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace LinearMap _root_.Manifold Module
open scoped ContDiff
universe u v w w' z z'
variable {E : Type u} {F : Type v} {G : Type w} {M : Type w'}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace M] {n : ℕ}

abbrev ModelOrientation (E : Type*) [AddCommGroup E] [Module ℝ E] (n : ℕ) := Orientation ℝ E (Fin n)

abbrev map (e : E≃L[ℝ]F) (n : ℕ) := Orientation.map (Fin n) e.toLinearEquiv

lemma map_neg (e : E ≃L[ℝ] F) (x : ModelOrientation E n) : map e n (-x) = -map e n x :=
  Orientation.map_neg ..

lemma map_id (x : ModelOrientation E n) : map (ContinuousLinearEquiv.refl ℝ E) n x = x := by
  change _root_.Orientation.map _ (LinearEquiv.refl ℝ E) x = x; simp

lemma map_symm (e : E ≃L[ℝ] F) : map e.symm n = (map e n).symm := rfl

lemma map_trans (e : E ≃L[ℝ] F) (f : F ≃L[ℝ] G) (x : ModelOrientation E n) :
    map f n (map e n x) = map (e.trans f) n x := by
 induction x using Module.Ray.ind with
 | h x hx => rfl

lemma eventually_det_pos (a : M) (f : M → E →L[ℝ] F) (g : E ≃L[ℝ] F)
    (h : f a = g.toContinuousLinearMap)
 (p : ContinuousAt f a) : ∀ᶠ x in 𝓝 a, 0 < ((g.symm : F→L[ℝ] E).comp (f x)).det := by
 let l (x : M) := (g.symm : F→L[ℝ]E).comp (f x)
 have w : ContinuousAt l a := ContinuousAt.clm_comp continuousAt_const p
 refine (ContinuousLinearMap.continuous_det.continuousAt.comp w).eventually (lt_mem_nhds ?_)
 change 0 < (l a).det; rw [show l a = ContinuousLinearMap.id ℝ E from ContinuousLinearMap.ext fun x => by dsimp [l]; rw [h]; exact g.symm_apply_apply _]; change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E); simp

variable [FiniteDimensional ℝ E] (A : Module.finrank ℝ E = n)
include A
lemma eventually_map_eq (a : M) (f : M → E →L[ℝ] F) (g : E ≃L[ℝ] F)
    (h : f a = g.toContinuousLinearMap)
 (p : ContinuousAt f a) : ∀ᶠ x in 𝓝 a, ∀ (d : E≃L[ℝ]F), (d : E→L[ℝ]F) = f x → ∀ u :
   ModelOrientation E n, map g n u = map d n u := by
 filter_upwards [eventually_det_pos a f g h p] with x ht d w u
 apply (map g.symm n).injective; rw [map_trans d g.symm, map_symm, Equiv.symm_apply_apply]
 rw [←w] at ht; exact ((Orientation.map_eq_iff_det_pos _ _ (by simp [A])).mpr ht).symm

lemma nonempty_modelOrientation : Nonempty (ModelOrientation E n) := by
  rw [←A]; exact ⟨(Module.finBasis ℝ E).orientation⟩

end

end OAI.Geometry.Manifold.TangentOrientation

/-! ## Orientation choices on actual manifolds -/

namespace OAI.Geometry.Manifold.TangentOrientation

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace LinearMap _root_.Manifold Module
open scoped ContDiff
universe u v w w'
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
 {I : ModelWithCorners ℝ E H} {X : Type w} [TopologicalSpace X] [ChartedSpace H X]
variable [IsManifold I 1 X] {n : ℕ} {x y z p : X}

abbrev chartDomain (I : ModelWithCorners ℝ E H) (x : X) := (extChartAt I x).source

def transition {I : ModelWithCorners ℝ E H} [IsManifold I 1 X] (hx : p ∈ chartDomain I x)
    (hy : p ∈ chartDomain I y) :
    E ≃L[ℝ] E :=
 { tangentCoordChange I x y p with
   invFun := tangentCoordChange I y x p
   left_inv u := (tangentCoordChange_comp (v := u) ⟨⟨hx, hy⟩, hx⟩).trans
     (tangentCoordChange_self hx)
   right_inv u := (tangentCoordChange_comp (v := u) ⟨⟨hy, hx⟩, hy⟩).trans
     (tangentCoordChange_self hy)
   continuous_invFun := (tangentCoordChange I y x p).continuous }

abbrev toChart (h : p ∈ chartDomain I x) : E ≃L[ℝ] E :=
  transition (mem_extChartAt_source (I := I) p) h

lemma toChart_eq_mfderiv (h : p ∈ chartDomain I x) :
    (toChart h : E→L[ℝ] E) = mfderiv I I (chartAt H x) p :=
  Eq.symm (mfderiv_chartAt_eq_tangentCoordChange (I := I)
      (by rwa [chartDomain, extChartAt_source] at h))

lemma transition_self (h : p ∈ chartDomain I x) : transition h h = ContinuousLinearEquiv.refl ℝ E :=
  ContinuousLinearEquiv.ext (funext fun _ => tangentCoordChange_self h)

lemma transition_comp (hx : p ∈ chartDomain I x) (hy : p ∈ chartDomain I y)
    (hz : p ∈ chartDomain I z) :
    (transition hx hy).trans (transition hy hz) = transition hx hz :=
  ContinuousLinearEquiv.ext (funext fun _ => tangentCoordChange_comp ⟨⟨hx, hy⟩, hz⟩)

private lemma isOpen_chartDomain (I : ModelWithCorners ℝ E H) (x : X) : IsOpen (chartDomain I x) :=
  isOpen_extChartAt_source _

abbrev At (_I : ModelWithCorners ℝ E H) (_x : X) (n : ℕ) := ModelOrientation E n

abbrev OrientationField (I : ModelWithCorners ℝ E H) (X : Type w) (n : ℕ) [TopologicalSpace X]
    [ChartedSpace H X] :=
  ∀ x : X, At I x n

@[ext] structure AtlasOrientation (I : ModelWithCorners ℝ E H) (X : Type w) (n : ℕ)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] where
  finrank_eq : Module.finrank ℝ E = n
  field : OrientationField I X n
  locally_constant : ∀ (i x : X) (h : x ∈ chartDomain I i), ∀ᶠ y in 𝓝 x, ∀ t : y ∈ chartDomain I i,
     map (toChart t) n (field y) = map (toChart h) n (field x)

namespace AtlasOrientation
variable (u : AtlasOrientation I X n)

lemma map_toChart_self (a : At I p n) :
    map (toChart (mem_extChartAt_source (I := I) p)) n a = a := by
 rw [toChart, transition_self]; apply map_id

lemma eventually_eq_in_chart (x : X) :
    ∀ᶠ z in 𝓝 x, ∀ t : z ∈ chartDomain I x, map (toChart t) n (u.field z) = u.field x := by
 filter_upwards [u.locally_constant x x (mem_extChartAt_source (I := I) _)] with y hy t; exact (hy t).trans (map_toChart_self ..)

lemma change_chart (a : At I p n) (hx : p ∈ chartDomain I x) (hy : p ∈ chartDomain I y) :
 map (transition hx hy) n (map (toChart hx) n a) = map (toChart hy) n a := by
 rw [map_trans, toChart, transition_comp]

def neg : AtlasOrientation I X n := ⟨u.finrank_eq, fun x => -u.field x, fun i x h => by
 filter_upwards [u.locally_constant i x h] with p hp t; rw [map_neg, map_neg, hp t]⟩

lemma neg_neg : u.neg.neg = u :=
  AtlasOrientation.ext
    (by funext x; change - -u.field x = u.field x; exact _root_.neg_neg (u.field x))

lemma isOpen_eq (v : AtlasOrientation I X n) : IsOpen {x | u.field x=v.field x} := isOpen_iff_mem_nhds.mpr fun x h => by
 have H : u.field x = v.field x := h
 filter_upwards [(isOpen_chartDomain I x).mem_nhds (mem_extChartAt_source _),
     u.eventually_eq_in_chart x, v.eventually_eq_in_chart x] with y p A B
 exact (map (toChart p) n).injective (((A p).trans H).trans (B p).symm)

lemma isOpen_ne (v : AtlasOrientation I X n) : IsOpen {x | u.field x≠v.field x} := isOpen_iff_mem_nhds.mpr fun x h => by
 filter_upwards [(isOpen_chartDomain I x).mem_nhds (mem_extChartAt_source _),
     u.eventually_eq_in_chart x, v.eventually_eq_in_chart x] with y p A B e
 exact h (((A p).symm.trans (congrArg _ (show u.field y = v.field y from e))).trans (B p))

theorem eq_of_eq_at [PreconnectedSpace X] {a b : AtlasOrientation I X n} {x : X}
    (h : a.field x = b.field x) :
    a = b := by
 have V : {x | a.field x=b.field x}= Set.univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp (isOpen_ne a b),isOpen_eq a b⟩ ⟨x,h⟩
 exact AtlasOrientation.ext (funext fun x=> show x ∈ {x | a.field x=b.field x} from V.symm ▸ mem_univ x)

variable [FiniteDimensional ℝ E]

lemma eventually_map_transition_eq (h : Module.finrank ℝ E = n) (hx : p ∈ chartDomain I x)
    (hy : p ∈ chartDomain I y) :
 ∀ᶠ i in 𝓝 p, ∀ (J : i ∈ chartDomain I x) (K : i ∈ chartDomain I y), ∀ a : ModelOrientation E n,
   map (transition hx hy) n a = map (transition J K) n a := by
 filter_upwards [eventually_map_eq h p (tangentCoordChange I x y) (transition hx hy) rfl
     ((continuousOn_tangentCoordChange x y).continuousAt
       ((IsOpen.inter (isOpen_chartDomain I x) (isOpen_chartDomain I y)).mem_nhds ⟨hx, hy⟩))] with i
   P hx hy
 exact P (transition hx hy) rfl

/-- It suffices that near each point, on *some* chart, the assignment is constant. -/
def ofLocal (h : Module.finrank ℝ E = n) (f : OrientationField I X n)
    (p : ∀ i, ∃ x : X, ∃ hx : i ∈ chartDomain I x,
    ∀ᶠ j in 𝓝 i, ∀ t : j ∈ chartDomain I x, map (toChart t) n (f j) = map (toChart hx) n (f i)) : AtlasOrientation I X n where
 finrank_eq := h
 field := f
 locally_constant z i hi := by
   obtain ⟨x, hx, K⟩ := p i
   filter_upwards [(isOpen_chartDomain I x).mem_nhds hx, K,
       eventually_map_transition_eq h hx hi] with j jx a b t
   rw [← change_chart _ jx t, a jx, ← b jx t, change_chart]

lemma eq_or_eq_neg [PreconnectedSpace X] (a b : AtlasOrientation I X n) : a = b ∨ a = b.neg := by
 rcases isEmpty_or_nonempty X with _|e
 · exact Or.inl (AtlasOrientation.ext (funext fun x => isEmptyElim x))
 obtain ⟨x⟩ := e; rcases Orientation.eq_or_eq_neg (a.field x) (b.field x) (by simp [show Module.finrank ℝ E=n from a.finrank_eq]) with g|g
 · exact Or.inl (eq_of_eq_at g)
 exact Or.inr (eq_of_eq_at (a := a) (b := b.neg) (x := x) g)

end AtlasOrientation

end

end OAI.Geometry.Manifold.TangentOrientation

/-! ## Pulling back an orientation -/

namespace OAI.Geometry.Manifold.TangentOrientation

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace LinearMap _root_.Manifold Module
open scoped ContDiff
universe u u' v v' w w'
variable {E : Type u} {F : Type u'} {H : Type v} {T : Type v'}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
   [TopologicalSpace H] [TopologicalSpace T]
 {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F T} {X : Type w} {Y : Type w'}
   [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace T Y]
variable {n : ℕ} {x : X} {f : X → Y}

namespace AtlasOrientation

abbrev LocalEquivAt (x : X) (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F T) (f : X→Y) :=
  IsLocalDiffeomorphAt I J ∞ f x

variable (R : LocalEquivAt x I J f)

set_option backward.isDefEq.respectTransparency false in
def derivativeEquiv : E≃L[ℝ]F := R.mfderivToContinuousLinearEquiv (by decide)

variable [IsManifold I 1 X] [IsManifold J 1 Y]

abbrev derivativeInCharts (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F T)
    [IsManifold I 1 X] [IsManifold J 1 Y] (f : X → Y) (x z : X) :=
  inTangentCoordinates I J _root_.id f (mfderiv I J f) x z

abbrev equivInCharts {z : X} (p : z ∈ chartDomain I x) (s : f z ∈ chartDomain J (f x))
    (F : LocalEquivAt z I J f) :=
 ((toChart p).symm.trans (derivativeEquiv F)).trans (toChart s)

lemma derivativeInCharts_eq {z : X} (p : z ∈ chartDomain I x) (s : f z ∈ chartDomain J (f x))
    (L : LocalEquivAt z I J f) :
 derivativeInCharts I J f x z = (equivInCharts p s L : E→L[ℝ] F) := by
 have A : _root_.id z ∈ (chartAt H (_root_.id x)).source := by rwa [chartDomain,extChartAt_source] at p
 have B : f z ∈ (chartAt T (f x)).source := by rwa [chartDomain,extChartAt_source] at s
 exact inTangentCoordinates_eq _root_.id f (fun y => show E→L[ℝ] F from mfderiv I J f y) A B

lemma equivInCharts_self :
    (derivativeEquiv R) = equivInCharts (p := mem_extChartAt_source x) (x := x)
      (s := mem_extChartAt_source (f x)) R := by
 apply DFunLike.ext; intro y
 change _ = toChart _ (derivativeEquiv R ((toChart _).symm y)); rw [toChart, toChart, transition_self, transition_self]; rfl

-- Pointwise and global orientation-preserving maps.
def PreservesAt (u : AtlasOrientation I X n) (t : AtlasOrientation J Y n)
    (R : IsLocalDiffeomorphAt I J ∞ f x) :=
 map (derivativeEquiv R) n (u.field x) = t.field (f x)

def Preserves (u : AtlasOrientation I X n) (t : AtlasOrientation J Y n)
    (S : IsLocalDiffeomorph I J ∞ f) :=
  ∀ x, PreservesAt u t (S x)

variable (S : IsLocalDiffeomorph I J ∞ f) [FiniteDimensional ℝ E] (a : Module.finrank ℝ E = n)

def pullback (t : AtlasOrientation J Y n) : AtlasOrientation I X n := by
 let s := fun x => (map (derivativeEquiv (S x)) n).symm (t.field (f x))
 refine ofLocal a s fun x => ⟨x, mem_extChartAt_source _, ?_⟩
 have g := (S x).contMDiffAt.mfderiv_const (m := 0) (by decide)
 have Y := mem_extChartAt_source (I := J) (f x)
 let E' := (S x).contMDiffAt.continuousAt
 filter_upwards [extChartAt_source_mem_nhds (I := I) x, E' (extChartAt_source_mem_nhds (I := J)
       (f x)), E'.eventually (t.eventually_eq_in_chart (f x)), eventually_map_eq a x
     (fun z => derivativeInCharts I J f x z) (derivativeEquiv (S x))
     (Eq.trans (derivativeInCharts_eq (mem_extChartAt_source (I := I) x) Y (S x))
       (congrArg ContinuousLinearEquiv.toContinuousLinearMap (equivInCharts_self (S x)).symm))
     g.continuousAt] with z j k v K p
 rw [map_toChart_self]
 apply (map (derivativeEquiv (S x)) n).injective
 rw [K (equivInCharts p k (S z)) (derivativeInCharts_eq p k _).symm, equivInCharts, ←map_trans,
     ← map_trans, map_symm, Equiv.symm_apply_apply]
 dsimp only [s]; rw [Equiv.apply_symm_apply, v k, Equiv.apply_symm_apply]

lemma pullback_apply (t : AtlasOrientation J Y n) :
    (pullback S a t).field x = (map (derivativeEquiv (S x)) n).symm (t.field (f x)) := rfl

lemma pullback_neg (t : AtlasOrientation J Y n) : pullback S a t.neg = (pullback S a t).neg := by
 apply AtlasOrientation.ext; funext x; rw [pullback_apply]; change (map _ _).symm (-_) = -(pullback S a t).field _; rw [pullback_apply, ←map_symm, map_neg]

lemma preserves_pullback (t : AtlasOrientation J Y n) : Preserves (pullback S a t) t S :=
  fun _ => Equiv.apply_symm_apply ..

lemma preserves_iff_eq_pullback (v : AtlasOrientation I X n) (t : AtlasOrientation J Y n) :
    Preserves v t S ↔ v = pullback S v.finrank_eq t := by
 refine ⟨fun e => AtlasOrientation.ext (funext fun x => ?_), fun h x => ?_⟩
 · apply (map (derivativeEquiv (S x)) n).injective; exact (e x).trans (preserves_pullback S v.finrank_eq t x |>.symm)
 rw [h]; apply preserves_pullback

lemma PreservesAt.preserves [PreconnectedSpace X] {S : IsLocalDiffeomorph I J ∞ f}
    {v : AtlasOrientation I X n} {t : AtlasOrientation J Y n} (e : v.PreservesAt t (S x)) :
    v.Preserves t S :=
 (preserves_iff_eq_pullback ..).mpr (eq_of_eq_at (x := x) ((map (derivativeEquiv (S x)) n).injective
       (e.trans ((preserves_pullback S v.finrank_eq t x).symm))))

lemma preserves_or_reverses [PreconnectedSpace X] (v : AtlasOrientation I X n)
    (t : AtlasOrientation J Y n) :
    Preserves v t S ∨ Preserves v t.neg S := by
 rw [preserves_iff_eq_pullback, preserves_iff_eq_pullback, pullback_neg]; apply eq_or_eq_neg v _

omit [FiniteDimensional ℝ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Type*} [TopologicalSpace L]
 {K : ModelWithCorners ℝ G L} {Z : Type*} [TopologicalSpace Z] [ChartedSpace L Z] [IsManifold K 1 Z]
 variable {S : IsLocalDiffeomorph I J ∞ f} {k : Y → Z}
variable {a : AtlasOrientation I X n} {b : AtlasOrientation J Y n} {c : AtlasOrientation K Z n}

lemma preservesAt_neg {R : LocalEquivAt x I J f} (h : a.PreservesAt b R) :
    a.neg.PreservesAt b.neg R :=
  (map_neg ..).trans (h ▸ rfl)

omit [IsManifold I 1 X] [IsManifold J 1 Y] [IsManifold K 1 Z] in
lemma derivativeEquiv_comp {x : X} (h : LocalEquivAt x I J f) (e : LocalEquivAt (f x) J K k)
    (u : LocalEquivAt x I K (k∘f)) :
    derivativeEquiv u = (derivativeEquiv h).trans (derivativeEquiv e) := by
 apply DFunLike.ext; intro z
 let p := mfderiv_comp x (e.mdifferentiableAt (by decide)) (h.mdifferentiableAt (by decide))
 exact DFunLike.congr_fun p (show TangentSpace I x from z)

lemma PreservesAt.comp {p : LocalEquivAt x I J f} {q : LocalEquivAt (f x) J K k}
    (h : PreservesAt a b p) (e : PreservesAt b c q) (u : LocalEquivAt x I K (k ∘ f)) :
    PreservesAt a c u := by
 rw [PreservesAt, derivativeEquiv_comp p q u, ←map_trans, h, e]; rfl

lemma Preserves.comp {H : IsLocalDiffeomorph J K ∞ k} (V : a.Preserves b S) (W : b.Preserves c H)
    (U : IsLocalDiffeomorph I K ∞ (k ∘ f)) :
    a.Preserves c U :=
  fun x => PreservesAt.comp (V x) (W (f x)) (U x)

end AtlasOrientation

end

end OAI.Geometry.Manifold.TangentOrientation

/-! ## Orientability from transport -/

namespace OAI.Geometry.Manifold.TangentOrientation

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace LinearMap _root_.Manifold Module
  AtlasOrientation OAI.AlgebraicTopology.GroupoidVanKampen
open scoped ContDiff
universe u v w w'
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
 {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {n : ℕ} {x y z p : X}

namespace OrientationCover

def chartComponent (I : ModelWithCorners ℝ E H) (x : X) := pathComponentIn (chartDomain I x) x

omit [IsManifold I 1 X] in
lemma chartComponent_subset : chartComponent I x ⊆ chartDomain I x := pathComponentIn_subset

omit [IsManifold I 1 X] in
lemma mem_chartComponent (x : X) : x ∈ chartComponent I x :=
  mem_pathComponentIn_self (mem_extChartAt_source ..)

variable [FiniteDimensional ℝ E] [LocallyPathConnectedSpace X]

omit [IsManifold I 1 X] [FiniteDimensional ℝ E] in
private lemma isOpen_chartComponent (x : X) : IsOpen (chartComponent I x) :=
  (isOpen_extChartAt_source _).pathComponentIn _

omit [LocallyPathConnectedSpace X] [FiniteDimensional ℝ E] in
private lemma transport_eq_iff (hx : p ∈ chartComponent I x) (hy : p ∈ chartComponent I y)
    (u v : ModelOrientation E n) :
 (map (toChart (chartComponent_subset hx)) n).symm u =
   (map (toChart (chartComponent_subset hy)) n).symm v ↔
 map (transition (chartComponent_subset hx) (chartComponent_subset hy)) n u = v := by
 rw [Equiv.eq_symm_apply, ←change_chart _ (chartComponent_subset hx), Equiv.apply_symm_apply]

variable (g : Module.finrank ℝ E = n)

def localSystem :
    LocalSystem (fun x : X => At I x n) (ModelOrientation E n) (chartComponent I (X := X)) where
 isOpen x := isOpen_chartComponent x
 isPathConnected x := isPathConnected_pathComponentIn (mem_extChartAt_source _)
 cover x := ⟨x, mem_chartComponent x⟩
 trivialization _ p := (map (toChart (chartComponent_subset p.2)) n).symm
 isOpen_agreement i j a b := by
   apply isOpen_iff_mem_nhds.mpr; rintro x ⟨p, q, u⟩
   filter_upwards [(isOpen_chartComponent i).mem_nhds p, (isOpen_chartComponent j).mem_nhds q,
       eventually_map_transition_eq g (chartComponent_subset p) (chartComponent_subset q)] with y w
     z e
   exact ⟨w, z, (transport_eq_iff w z a b).2 ((e (chartComponent_subset w)
           (chartComponent_subset z) a).symm.trans ((transport_eq_iff p q a b).1 u))⟩

variable [SimplyConnectedSpace X]
include g
lemma exists_with_value (q : X) (o : ModelOrientation E n) :
    ∃ t : AtlasOrientation I X n, t.field q = o := by
 obtain ⟨s, K, J⟩ := (localSystem (I := I) g).exists_section q o
 have h (i : X) :
     ∃ x : X, ∃ hx : i ∈ chartDomain I x, ∀ᶠ j in 𝓝 i, ∀ t : j ∈ chartDomain I x,
       map (toChart t) n (s j) = map (toChart hx) n (s i) := by
   obtain ⟨a, T⟩ := J i
   have U (x : X) (p : x ∈ chartComponent I i) :
       map (toChart (chartComponent_subset p)) n (s x) = a := by
     rw [show s x = (map (toChart (chartComponent_subset p)) n).symm a from T ⟨x, p⟩,
         Equiv.apply_symm_apply]
   refine ⟨i, chartComponent_subset (mem_chartComponent i), ?_⟩; filter_upwards [(isOpen_chartComponent i).mem_nhds (mem_chartComponent (I := I) i)] with j h e; exact (U j h).trans (U i (mem_chartComponent _)).symm
 exact ⟨AtlasOrientation.ofLocal g s h, K⟩

lemma nonempty_atlasOrientation : Nonempty (AtlasOrientation I X n) := by
 let x := Classical.arbitrary X; obtain ⟨a⟩ := nonempty_modelOrientation g; obtain ⟨t, T⟩ := exists_with_value (I := I) g x a; exact ⟨t⟩

end OrientationCover

end

end OAI.Geometry.Manifold.TangentOrientation

/-! ## Positive charts in the orientation of Euclidean space -/

namespace OAI.Geometry.Manifold.TangentOrientation.AtlasOrientation

noncomputable section

open Function Set Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Module Submodule
open scoped ContDiff InnerProductSpace
namespace VectorSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := modelWithCornersSelf ℝ E

def constant (h : Module.finrank ℝ E = n) (r : ModelOrientation E n) :
    AtlasOrientation (model E) E n :=
  ⟨h, fun _ => r, fun _ _ p => by
 filter_upwards with y t
 have e0 (i j : E) (p : j ∈ chartDomain (model E) i) :
     toChart p = ContinuousLinearEquiv.refl ℝ E := by
   apply DFunLike.ext; intro x
   exact DFunLike.congr_fun (toChart_eq_mfderiv p |>.trans (show mfderiv (model E) (model E)
         (chartAt E i) j = ContinuousLinearMap.id ℝ E from mfderiv_id)) x
 rw [e0, e0]⟩

end VectorSpace

end

end OAI.Geometry.Manifold.TangentOrientation.AtlasOrientation
