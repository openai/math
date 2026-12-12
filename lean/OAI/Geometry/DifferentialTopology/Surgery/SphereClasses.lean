import OAI.AlgebraicTopology.Excision
import OAI.Geometry.DifferentialTopology.Surgery.SphereExtensions

/-!
Reduced second homology records the class of a parametrized sphere. Excision compares two boundary
spheres across a punctured shell.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section
open OAI.AlgebraicTopology.NatChainComplex OAI.AlgebraicTopology.SingularHomology

variable {X Y Z : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
 [TopologicalSpace Z]

abbrev ReducedH₂ (X : Type) [TopologicalSpace X] := (chain ℤ X).H 3

open Classical in
def mapH₂ (f : X → Y) : ReducedH₂ X →ₗ[ℤ] ReducedH₂ Y :=
 if v : Continuous f then
   (pushforward (k := ℤ) (⟨f, v⟩ : C(X, Y))).homologyMap 3
 else 0

variable {f g : X → Y} {d : Y → Z}

lemma mapH₂_act (v : Continuous f) : mapH₂ f =
   (pushforward (k := ℤ) (⟨f, v⟩ : C(X, Y))).homologyMap 3 := dite_eq_left v

lemma mapH₂_comp (v : Continuous f) (w : Continuous d) (x : ReducedH₂ X) :
   mapH₂ d (mapH₂ f x) = mapH₂ (d ∘ f) x := by
 rw [mapH₂_act v, mapH₂_act w, mapH₂_act (w.comp v)]
 let i := LinearMap.congr_fun (Hom.homologyMap_comp (n := 3)
   (pushforward (k := ℤ) ⟨f, v⟩) (pushforward ⟨d, w⟩)).symm x
 rw [pushforward_comp] at i
 exact i

@[simp] lemma mapH₂_id (x : ReducedH₂ X) :
   mapH₂ (id : X → X) x = x := by
 rw [mapH₂_act continuous_id]
 erw [pushforward_id, Hom.homologyMap_id]
 rfl

lemma mapH₂_homotopicOn
   (e : HomotopicOn f g univ univ) :
   mapH₂ f = mapH₂ g := by
 have v := e.cont
 have u := e.swap.cont
 obtain ⟨a, w⟩ := e
 rw [continuousOn_univ] at v u
 rw [mapH₂_act v, mapH₂_act u]
 apply homologyMap_eq_of_homotopic (f := ⟨f, v⟩) (g := ⟨g, u⟩)
 exact ⟨{ toFun := fun z => a (z.1.val, z.2)
          continuous_toFun := w.cont.comp_continuous
             (f := fun z : Time × X => (z.1.val, z.2)) (by fun_prop) (fun z => ⟨z.1.prop, trivial⟩)
          map_zero_left := fun _ => w.left trivial
          map_one_left := fun _ => w.right trivial }⟩

lemma mapH₂_const (y : Y) :
    mapH₂ (fun _ : X => y) = 0 := by
 apply LinearMap.ext; intro x
 let : Subsingleton (ReducedH₂ Unit) := exactAt_iff_subsingleton.mp Spheres.unit_exactAt
 exact (mapH₂_comp (X := X) (continuous_const (y := ()))
      (continuous_const (y:=y)) x).symm.trans (by rw [LinearMap.zero_apply, Subsingleton.elim (mapH₂ (fun _=>()) x) 0,map_zero])

abbrev Sphere₂ := Sphere 3

def radialEquivalence : ContinuousMap.HomotopyEquiv (PuncturedSpace (0 : Euclidean 3)) Sphere₂ := by
 letI := sphere_ne (n := 3) (by decide)
 let T := PuncturedSpace (0 : Euclidean 3)
 have v : Continuous (fun x : T => direction x.val) :=
   continuous_iff_continuousAt.mpr fun x =>
    (SmoothAt.direction_smoothAt (x.prop : x.val ≠ 0)).cont.comp continuous_subtype_val.continuousAt
 let r (z : Time × T) := (1-z.1.val) + z.1.val * ‖z.2.val‖
 let g (z : Time × T) : T :=
   ⟨r z • (direction z.2.val).val,
     smul_ne_zero (show r z > 0 from by
       have l := norm_pos_iff.mpr (z.2.prop : z.2.val ≠ 0)
       unfold r
       by_cases w : z.1.val = 0
       · simp [w]
       exact add_pos_of_nonneg_of_pos (by simpa using z.1.prop.2)
            (mul_pos (lt_of_le_of_ne z.1.prop.1 (Ne.symm w)) l)
     ).ne' (UnitSphere.coe_ne_zero _)⟩
 refine ⟨⟨_, v⟩, ⟨fun x => ⟨x.val, UnitSphere.coe_ne_zero x⟩, by fun_prop⟩,
    ⟨{toFun := g, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_}⟩, ?_⟩
 · unfold g
   refine Continuous.subtype_mk ((show Continuous r from by unfold r T PuncturedSpace;fun_prop).smul
       (continuous_subtype_val.comp (v.comp continuous_snd))) _
 · intro x; simp [g, r]
 · intro x; apply Subtype.ext; simp [g, r, scale_direction]
 · apply Eq.mp _ (ContinuousMap.Homotopic.refl (ContinuousMap.id Sphere₂))
   congr
   exact (ContinuousMap.ext (fun x => (direction_at x))).symm

def sphereH₂Equiv : ReducedH₂ Sphere₂ ≃ₗ[ℤ] ℤ := by
 let q := Spheres.punctureHomeomorph
   (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph
   (show _ from map_zero ((EuclideanSpace.equiv (Fin 3) ℝ).symm))
 exact Classical.choice ((hasSingleGenerator_iff_of_homotopyEquiv
       (q.toHomotopyEquiv.trans radialEquivalence)).mp Spheres.punctured_origin).homology_equiv

def fundamentalClass : ReducedH₂ Sphere₂ := sphereH₂Equiv.symm 1

@[simp] lemma sphereH₂Equiv_one : sphereH₂Equiv fundamentalClass = 1 :=
  sphereH₂Equiv.apply_symm_apply 1

lemma sphereH₂Equiv_all (x : ReducedH₂ Sphere₂) : sphereH₂Equiv x • fundamentalClass = x :=
 sphereH₂Equiv.injective <| by simp

def sphereClass (f : Sphere₂ → X) : ReducedH₂ X := mapH₂ f fundamentalClass

def degree (f : Sphere₂ → Sphere₂) : ℤ := sphereH₂Equiv (sphereClass f)

lemma sphereClass_all (f : Sphere₂ → X) (x : ReducedH₂ Sphere₂) :
    mapH₂ f x = sphereH₂Equiv x • sphereClass f := by
 unfold sphereClass;rw [← LinearMap.map_smul, sphereH₂Equiv_all]

lemma sphereClass_join {c : Sphere₂ → X} (u : Continuous c) (v : Continuous f) :
    mapH₂ f (sphereClass c) = sphereClass (f ∘ c) := mapH₂_comp u v fundamentalClass

lemma sphereClass_pre {c : Sphere₂ → Sphere₂} {f : Sphere₂ → X} (u : Continuous f)
    (v : Continuous c) :
   sphereClass (f ∘ c) = degree c • sphereClass f := (sphereClass_join v u).symm.trans
     (sphereClass_all _ _)

lemma degree_id : degree id = 1 := by rw [degree, sphereClass, mapH₂_id, sphereH₂Equiv_one]

lemma sphereClass_fills {g : Sphere₂ → X} (w : ExtendsToBall g) : sphereClass g = 0 := by
 obtain ⟨x, u⟩ := w.nullhomotopic
 rw [sphereClass, mapH₂_homotopicOn u, mapH₂_const, LinearMap.zero_apply]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
open OAI.AlgebraicTopology.NatChainComplex OAI.AlgebraicTopology.SingularHomology

lemma mapH₂_lift_kernel {f : X → Y} (i : IsEmbedding f) {B : Set Y}
    (w : univ ⊆ interior (range f) ∪ interior B)
    {x : ReducedH₂ X} (r : mapH₂ f x = 0) :
    ∃ y, mapH₂ (Subtype.val : (f ⁻¹' B) → X) y = x := by
 let q : C(X, Y) := ⟨f, i.continuous⟩
 rw [mapH₂_act continuous_subtype_val]
 apply ((shortExact_pair _).exact_middle (k := ℤ) x).mp
 apply (excision q i (k := ℤ) w 3).injective
 rw [map_zero, ←LinearMap.comp_apply, ←Hom.homologyMap_comp]
 unfold relativePushforward
 rw [Subcomplex.proj_quotientMap, Hom.homologyMap_comp]
 change (subspaceChains _ _).proj.homologyMap 3 ((pushforward q).homologyMap 3 x) = _
 rw [show (pushforward q).homologyMap 3 x = 0 from (mapH₂_act i.continuous).symm ▸ r, map_zero]

lemma inducedMap_eq_of_eqOn {A : Set X} {f g : C(X, Y)}
   (e : EqOn f g A) (x : Chains ℤ X 3) (a : SupportedOn A x) :
 (pushforward f).f x = (pushforward g).f x := by
 obtain ⟨z, rfl⟩ := (range_pushforward_subtype (n := 3) (k := ℤ) A).ge a
 rw [pushforward_comp_apply, pushforward_comp_apply, show f.comp (subtypeInclusion A) =
     g.comp (subtypeInclusion A) from ContinuousMap.ext
      fun _ => e (Subtype.prop _)]

lemma difference_mapH₂
    {f g h i : C(X, Y)} {A B : Set X}
    (w : univ ⊆ interior A ∪ interior B)
    (a : EqOn f g A) (b : EqOn h i A)
    (l : EqOn f h B) (r : EqOn g i B) :
    (pushforward (k := ℤ) f).homologyMap 3 - (pushforward g).homologyMap 3 =
      (pushforward h).homologyMap 3 - (pushforward i).homologyMap 3 := by
 rw [← Hom.homologyMap_sub, ← Hom.homologyMap_sub]
 apply LinearMap.ext
 intro v
 obtain ⟨u, rfl⟩ := ((cover_quasiIso (k := ℤ) w) 3).surjective v
 obtain ⟨⟨x, p⟩, q, rfl⟩ := eq_cl u
 erw [Hom.homologyMap_cl, Hom.homologyMap_cl]
 apply (cl_eq _ _).mpr
 refine ((IsBoundary.iff_exists_preimage _).mpr ⟨0, (map_zero _).trans (Eq.symm ?_)⟩)
 change (pushforward f).f x - ((pushforward g).f x) - ((pushforward h).f x - (pushforward i).f x) =
   0
 obtain ⟨y, t, z, u, rfl⟩ := (mem_coverSubcomplex_iff A B _).mp p
 rw [map_add, map_add, map_add, map_add, inducedMap_eq_of_eqOn a y t,
    inducedMap_eq_of_eqOn b y t, inducedMap_eq_of_eqOn l z u, inducedMap_eq_of_eqOn r z u]
 abel

lemma mapH₂_diff {f g h i : X → Y} {A B : Set X}
   (w : univ ⊆ interior A ∪ interior B)
   (cf : Continuous f) (cg : Continuous g) (ch : Continuous h) (ci : Continuous i)
   (a : EqOn f g A) (b : EqOn h i A)
   (l : EqOn f h B) (r : EqOn g i B) (x : ReducedH₂ X) :
 mapH₂ f x - mapH₂ g x = mapH₂ h x - mapH₂ i x := by
 rw [mapH₂_act cf, mapH₂_act cg, mapH₂_act ch, mapH₂_act ci]
 exact LinearMap.congr_fun (difference_mapH₂
   (f := ⟨_, cf⟩) (g := ⟨_, cg⟩) (h := ⟨_, ch⟩) (i := ⟨_, ci⟩) w a b l r) x

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

abbrev EuclideanThree := Euclidean 3

def sphericalShell (a b : ℝ) := {z : EuclideanThree | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}

def scaledSphere (r : ℝ) (x : Sphere₂) := r • x.val

variable {p : EuclideanThree} {a b s r : ℝ}

structure ShellPuncture (a b : ℝ) (p : EuclideanThree) : Prop where
 pos : 0 < a
 inner_lt : a < ‖p‖
 lt_outer : ‖p‖ < b

def punctured (K : Set EuclideanThree) (p : EuclideanThree) := K \ {p}

lemma rootParam_cover (K : Set EuclideanThree) (p : EuclideanThree)
   (x : ReducedH₂ (punctured K p)) {i : punctured K p → K} (e : ∀ z, (i z).val = z.val)
   (u : mapH₂ i x = 0) (w : 0 < r) :
   ∃ y : ReducedH₂ ↥((Subtype.val : punctured K p → EuclideanThree) ⁻¹' ball p r),
         mapH₂ Subtype.val y = x := by
 have v := IsEmbedding.subtypeVal (p := fun z => z ∈ K)
 have m : Subtype.val ∘ i = Subtype.val := funext e
 have c : IsEmbedding i := v.of_comp_iff.mp (m.symm ▸ .subtypeVal)
 let B : Set K := Subtype.val ⁻¹' ball p r
 have o : range i = Subtype.val ⁻¹' ({p}ᶜ) := by
   ext z
   constructor
   · rintro ⟨y, rfl⟩; rw [mem_preimage, e]; exact y.prop.2
   exact fun n => ⟨⟨z.val, z.prop, n⟩, Subtype.ext (e _)⟩
 have q := mapH₂_lift_kernel c (B := B) (by
    rw [o, (isOpen_compl_singleton.preimage continuous_subtype_val).interior_eq,
       (isOpen_ball.preimage continuous_subtype_val).interior_eq]
    intro z _
    by_cases d : z.val = p
    · exact Or.inr (d.symm ▸ mem_ball_self w)
    exact Or.inl d) u
 rw [show i ⁻¹' B = Subtype.val ⁻¹' ball p r from by
      rw [←m];rfl] at q
 exact q

local instance : Nonempty Sphere₂ := sphere_ne (by decide)
def directionFrom (p : EuclideanThree) (z : EuclideanThree) := direction (z-p)

lemma directionFrom_smoothAt {p z} (n : z ≠ p) : SmoothAt (directionFrom p) z := by
 unfold directionFrom; fun_prop (disch := exact sub_ne_zero.mpr n)

variable {K : Set EuclideanThree} {i : punctured K p → K}

def smallMeridian {K : Set EuclideanThree} {r : ℝ} (w : 0 < r) (k : closedBall p r ⊆ K)
   (z : Sphere₂) : punctured K p :=
   ⟨p+scaledSphere r z,
     k (mem_closedBall.mpr (by simp [dist_eq_norm,scaledSphere,norm_smul,z.unit,
           abs_of_pos w])),
     show p + scaledSphere r z ≠ p from by
        rw [Ne, add_eq_left];exact smul_ne_zero w.ne' (UnitSphere.coe_ne_zero _)⟩

@[fun_prop] lemma continuous_smallMeridian (w : 0 < r) (k : closedBall p r ⊆ K) :
 Continuous (smallMeridian w k) := by
   unfold smallMeridian scaledSphere;fun_prop

@[fun_prop] lemma c_directionFrom :
   Continuous (directionFrom p ∘ (Subtype.val : punctured K p → EuclideanThree)) :=
 continuous_iff_continuousAt.mpr fun z =>
    (directionFrom_smoothAt (show z.val ≠ p from z.prop.2)).cont.comp
      continuous_subtype_val.continuousAt

lemma rootParam_kernel
   (x : ReducedH₂ (punctured K p)) (e : ∀ z, (i z).val = z.val)
   (u : mapH₂ i x = 0) (w : 0 < r)
   (k : closedBall p r ⊆ K) :
   mapH₂ (smallMeridian w k) (mapH₂ (directionFrom p ∘ Subtype.val) x) = x := by
 let B : Set (punctured K p) := Subtype.val ⁻¹' ball p r

 let q : B → EuclideanThree := Subtype.val ∘ Subtype.val
 have d (x : B) : ‖q x-p‖ ∈ Ioc (0 : ℝ) r :=
    ⟨norm_pos_iff.mpr (sub_ne_zero.mpr x.val.prop.2),
     (by rw [←dist_eq_norm];exact (show dist (q x) p < r from x.prop).le)⟩
 let v (z : Time × B) := (1-z.1.val)*r+z.1.val*‖q z.2-p‖
 have a (z : Time × B) : v z ∈ Ioc (0 : ℝ) r :=
     convex_Ioc _ _ (right_mem_Ioc.mpr w) (d _)
       (a := 1-z.1.val) (b := z.1.val)
       (sub_nonneg.mpr z.1.prop.2) z.1.prop.1 (by ring)
 let hom (z : Time × B) : punctured K p :=
   smallMeridian (a z).1 ((closedBall_subset_closedBall (a z).2).trans k) (directionFrom p (q z.2))
 have h : Continuous hom := by
    have y := c_directionFrom (p := p) (K := K)
    have c : Continuous q := continuous_subtype_val.comp continuous_subtype_val
    have u : Continuous v := by unfold v;fun_prop
    unfold hom smallMeridian scaledSphere
    exact Continuous.subtype_mk (continuous_const.add
      (u.smul (continuous_subtype_val.comp
         ((y.comp continuous_subtype_val).comp continuous_snd)))) _
 have qu := homotopicOn_of_homotopy
    (f := (smallMeridian w k ∘ (directionFrom p ∘ Subtype.val)) ∘ Subtype.val)
    (g := Subtype.val) h (by intro x;apply Subtype.ext;simp [hom, smallMeridian, v];rfl)
    (by intro x; apply Subtype.ext; simp [hom, smallMeridian, v, directionFrom, scaledSphere, scale_direction];simp [q])
 obtain ⟨y, rfl⟩ := rootParam_cover _ _ x e u w
 rw [mapH₂_comp c_directionFrom (continuous_smallMeridian _ _), mapH₂_comp continuous_subtype_val
     ((continuous_smallMeridian _ _).comp c_directionFrom), mapH₂_homotopicOn qu]

lemma homotopic_outer_sphere (e : ‖p‖ < r) :
   HomotopicOn (directionFrom p ∘ scaledSphere r) id univ univ := by
 let f (z : Time × Sphere₂) := scaledSphere r z.2 - (1-z.1.val) • p
 have w (z) : f z ≠ 0 := by
   intro s
   have i := congr_arg norm (sub_eq_zero.mp s)
   simp only [scaledSphere, norm_smul, UnitSphere.unit, mul_one, Real.norm_eq_abs,
     abs_of_pos ((norm_nonneg p).trans_lt e), abs_of_nonneg (sub_nonneg.mpr z.1.prop.2)] at i
   exact e.not_ge (i.trans_le (mul_le_of_le_one_left (norm_nonneg _) (by simpa using z.1.prop.1)))
 apply homotopicOn_of_homotopy (a := direction ∘ f)
 · exact continuous_iff_continuousAt.mpr fun z =>
      (SmoothAt.direction_smoothAt (w z)).cont.comp (f := f) (by unfold f scaledSphere; fun_prop)
 · intro x; simp [f, directionFrom]
 intro x; simp [f]
 exact direction_ofPolar (q := (x, r)) ((norm_nonneg p).trans_lt e)

lemma nullhomotopic_inner_sphere (e : r < ‖p‖) (l : 0 < r) :
   ∃ x, HomotopicOn (directionFrom p ∘ scaledSphere r) (fun _ => x) univ univ := by
 let f (z : Time × Sphere₂) := (1-z.1.val) • scaledSphere r z.2 - p
 have w (z) : f z ≠ 0 := by
   intro s
   have i := congr_arg norm (sub_eq_zero.mp s)
   simp only [scaledSphere, norm_smul, UnitSphere.unit, mul_one, Real.norm_eq_abs,
     abs_of_pos l, abs_of_nonneg (sub_nonneg.mpr z.1.prop.2)] at i
   exact e.not_ge (i.symm.trans_le (mul_le_of_le_one_left l.le (by simpa using z.1.prop.1)))
 exact ⟨direction (-p), homotopicOn_of_homotopy (a := direction ∘ f)
   (continuous_iff_continuousAt.mpr fun z =>
      (SmoothAt.direction_smoothAt (w z)).cont.comp (f:=f) (by unfold f scaledSphere; fun_prop))
   (by simp [f,directionFrom]) (by simp [f])⟩

lemma norm_sphere₂ (r : ℝ) (d : 0 < r) (x : Sphere₂) :
    ‖scaledSphere r x‖ = r := by simp [scaledSphere,norm_smul,abs_of_pos d]

@[fun_prop] lemma cont_attachingMap (r : ℝ) : Continuous (scaledSphere r) := by
  unfold scaledSphere;fun_prop

lemma ShellPuncture.boundary_class_difference (h : ShellPuncture a b p) (w : 0 < r)
    (k : closedBall p r ⊆ sphericalShell a b)
    {f : EuclideanThree → X} (c : ContinuousOn f (punctured (sphericalShell a b) p)) :
    sphereClass (f ∘ scaledSphere b) - sphereClass (f ∘ scaledSphere a) =
      sphereClass (fun x => f (p+scaledSphere r x)) := by
 let T := sphericalShell a b
 let S := punctured T p
 let O (x : Sphere₂) : S := ⟨scaledSphere b x,
    ⟨(h.inner_lt.trans h.lt_outer).le.trans (norm_sphere₂ _ (lt_of_le_of_lt (norm_nonneg _) h.lt_outer) _).symm.le,
       (norm_sphere₂ _ (lt_of_le_of_lt (norm_nonneg _) h.lt_outer) _).le⟩,
    show scaledSphere .. ≠ p from fun e => h.lt_outer.ne
      ((congr_arg norm e.symm).trans (norm_sphere₂ _ (lt_of_le_of_lt (norm_nonneg _) h.lt_outer) _))⟩
 let I (x : Sphere₂) : S := ⟨scaledSphere a x,
    ⟨(norm_sphere₂ _ h.pos _).symm.le, (norm_sphere₂ _ h.pos _).le.trans (h.inner_lt.trans h.lt_outer).le⟩,
    show scaledSphere .. ≠ p from fun e => h.inner_lt.ne'
      ((congr_arg norm e.symm).trans (norm_sphere₂ _ h.pos _))⟩
 let i : S → T := fun z => ⟨_, z.prop.1⟩
 have ci : Continuous i := by unfold i;fun_prop
 have m : Continuous I := (cont_attachingMap a).subtype_mk _
 have n : Continuous O := (cont_attachingMap b).subtype_mk _
 have t : HomotopicOn (i ∘ I) (i ∘ O) univ univ := by
    let l (u : Time) := (1-u.val)*a+u.val*b
    have l' (u : Time) : l u ∈ Icc a b := convex_Icc _ _
       (left_mem_Icc.mpr (h.inner_lt.trans h.lt_outer).le)
       (right_mem_Icc.mpr (h.inner_lt.trans h.lt_outer).le)
       (a := 1-u.val) (b := u.val)
       (sub_nonneg.mpr u.prop.2) u.prop.1 (by ring)
    apply homotopicOn_of_homotopy (a := fun z =>
      ⟨scaledSphere (l z.1) z.2,
        show ‖_‖ ∈ Icc a b from (norm_sphere₂ _ (h.pos.trans_le (l' z.1).1) _).symm ▸ l' z.1⟩)
    · unfold scaledSphere l;fun_prop
    · simp [l, I, i]
    · simp [l, O, i]
 have s := rootParam_kernel (sphereClass O - sphereClass I) (i := i) (fun _ => rfl)
     (by rw [map_sub, sphereClass_join n ci, sphereClass_join m ci, sphereClass, sphereClass, mapH₂_homotopicOn t, sub_self]) w k
 have omega' :
     mapH₂ (directionFrom p ∘ Subtype.val) (sphereClass O - sphereClass I) = fundamentalClass := by
    rw [map_sub, sphereClass_join n c_directionFrom, sphereClass_join m c_directionFrom]
    change sphereClass (directionFrom p ∘ scaledSphere b) - sphereClass (directionFrom p ∘
        scaledSphere a) = _
    obtain ⟨x, g⟩ := nullhomotopic_inner_sphere h.inner_lt h.pos
    rw [sphereClass, sphereClass, mapH₂_homotopicOn g, mapH₂_const, mapH₂_homotopicOn
        (homotopic_outer_sphere h.lt_outer)]
    simp
 rw [omega'] at s
 let v : S → X := f ∘ Subtype.val
 have cv : Continuous v := continuousOn_iff_continuous_domRestrict.mp c
 have u := congr_arg (mapH₂ v) s
 rw [map_sub, sphereClass_join n cv, sphereClass_join m cv,
     mapH₂_comp (continuous_smallMeridian ..) cv] at u
 exact u.symm

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {L X Y W : Type}
 [TopologicalSpace L]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

variable {a : L → X} {b : L → Y} {i : X → W} {j : Y → W} [CompactSpace L]

omit [T2Space X] [CompactSpace W] in
theorem PushoutDiagram.kernel (p : PushoutDiagram a b i j)
   {r : Y → L} (d : LeftInverse r b) (t : ∀ z, ∀ᶠy in 𝓝 (b z), ContinuousAt r y)
   {x : ReducedH₂ X} (e : mapH₂ i x = 0) :
 ∃ l : ReducedH₂ L, mapH₂ a l = x := by
 obtain ⟨V, v, w, h⟩ :=
   OAI.Topology.Compactness.exists_compact_nhdsSet (isCompact_range p.overlap_right_inj.continuous)
     (p := fun y => ContinuousAt r y) (by rintro _ ⟨u, rfl⟩;exact t u)
 let K := range i ∪ (j '' V)
 let m (x : X) : K := ⟨i x, .inl (mem_range_self _)⟩
 let n (y : V) : K := ⟨j y.val, .inr (mem_image_of_mem _ y.prop)⟩
 let b' z : V := ⟨b z, subset_of_mem_nhdsSet w (mem_range_self _)⟩
 have g : PushoutDiagram a b' m n := by
   refine ⟨⟨p.left_inj.codRestrict (fun z => (m z).prop),
         ((ContinuousInjection.subtype V).join p.right_inj).codRestrict (fun y => (n y).prop), ?_⟩,
      p.overlap_left_inj, p.overlap_right_inj.codRestrict (fun z => (b' z).prop), ?_⟩
   · intro x y; rw [Subtype.ext_iff]
     exact (p.intersection x y.val).trans (exists_congr fun z => and_congr_right
         fun _ => (Subtype.ext_iff (a1 := b' z) (a2 := y)).symm)
   rintro ⟨z,⟨x,rfl⟩|⟨y,w,rfl⟩⟩
   · exact .inl ⟨x, rfl⟩
   exact .inr ⟨⟨_, w⟩, rfl⟩
 have u : univ ⊆ interior K ∪ interior (range j) := by
    intro z _
    by_cases a' : z ∈ range i
    · refine .inl (mem_interior_iff_mem_nhds.mpr ?_)
      let O := j '' (interior V)ᶜ
      have c : IsOpen Oᶜ :=
        (p.right_inj.isClosedEmbedding.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl
      obtain ⟨x, rfl⟩ := a'
      apply mem_of_superset (c.mem_nhds ?_)
      · intro y e
        obtain k|⟨z,rfl⟩:=p.cover y
        · exact .inl k
        have : z ∈ interior V :=
          by_contra fun f => e (mem_image_of_mem j f)
        exact .inr (mem_image_of_mem _ (interior_subset this))
      rintro ⟨y, w', l⟩
      obtain ⟨z, _, rfl⟩ := (p.intersection _ _).mp l.symm
      exact w' ((mem_interior_iff_mem_nhds.mpr
               (nhds_le_nhdsSet (mem_range_self _) w)))
    exact .inr (interior_maximal (fun y m => (p.cover y).resolve_left m)
       p.left_inj.isClosedEmbedding.isClosed_range.isOpen_compl a')
 have : CompactSpace V := isCompact_iff_compactSpace.mp v
 obtain ⟨F, c, l, r'⟩ := g.paste (p := _root_.id) (q := a ∘ r ∘ Subtype.val) continuous_id
      (p.overlap_left_inj.continuous.comp (continuous_iff_continuousAt.mpr
         fun y => (h _ y.prop).comp continuous_subtype_val.continuousAt))
      (fun z => congr_arg a (d z).symm)
 obtain ⟨s, k⟩ := mapH₂_lift_kernel (X:=↥K) IsEmbedding.subtypeVal (B := range j)
      (by simpa [Subtype.range_val (s := K)] using u)
      (x := mapH₂ m x) ((mapH₂_comp g.left_inj.continuous continuous_subtype_val x).trans e)

 let B : Set K := Subtype.val ⁻¹' range j
 have q (z : B) : z.val ∈ range n := by
    obtain ⟨x,y⟩|w := g.cover z.val
    · obtain ⟨b, w⟩ := z.prop
      obtain ⟨t, rfl, _⟩ := (p.intersection x b).mp ((congr_arg Subtype.val y).trans w.symm)
      exact ⟨b' t, (g.comm_apply t).symm.trans y⟩
    exact w
 choose A H using q
 have hc : Continuous A := g.right_inj.isClosedEmbedding.isEmbedding.continuous_iff.mpr
   (by rw [show n∘A = Subtype.val from funext H];exact continuous_subtype_val)
 let t := r ∘ Subtype.val ∘ A
 have t' : Continuous t := continuous_iff_continuousAt.mpr fun z =>
   (h _ (A z).prop).comp (f := Subtype.val ∘ A) (continuous_subtype_val.comp hc).continuousAt
 have y : a ∘ t = F ∘ Subtype.val := funext fun b =>
   (r' (A b)).symm.trans (congr_arg F (H b))
 refine ⟨mapH₂ t s, ?_⟩
 rw [mapH₂_comp t' p.overlap_left_inj.continuous, y, ← mapH₂_comp continuous_subtype_val c, k,
     mapH₂_comp g.left_inj.continuous c,
     show F ∘ m = _root_.id from funext l, mapH₂_id x]

end

end OAI.Geometry.DifferentialTopology.Surgery
