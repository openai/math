module

public import OAI.DifferentialTopology.Handles.MayerVietoris

/-! Homology of the punctured region around an attaching sphere. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]

abbrev euclideanThree := euclidean 3
def sphericalShell (a b : ℝ) := {z : euclideanThree | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
def sphereOfRadius (r : ℝ) (x : twoSphere) := r • x.val

variable {p : euclideanThree} {a b s r : ℝ}

structure InteriorPuncture (a b : ℝ) (p : euclideanThree) : Prop where
 innerPositive : 0 < a
 inner_lt_norm : a < ‖p‖
 norm_lt_outer : ‖p‖ < b

def puncturedSet (K : Set euclideanThree) (p : euclideanThree) := K \ {p}

lemma puncturedSet_cover (K : Set euclideanThree) (p : euclideanThree)
   (x : reducedH₂ (puncturedSet K p)) {i : puncturedSet K p → K} (e : ∀ z, (i z).val = z.val)
   (u : inducedMapH₂ i x = 0) (w : 0<r) :
   ∃ y : reducedH₂ ↥((Subtype.val : puncturedSet K p → euclideanThree) ⁻¹' ball p r),
         inducedMapH₂ Subtype.val y = x := by
 have v := IsEmbedding.subtypeVal (p := fun z => z ∈ K)
 have m : Subtype.val ∘ i = Subtype.val := funext e
 have c : IsEmbedding i := v.of_comp_iff.mp (m.symm ▸ .subtypeVal)
 let B : Set K := Subtype.val ⁻¹' ball p r
 have o : range i = Subtype.val ⁻¹' ({p}ᶜ) := by
   ext z
   constructor
   · rintro ⟨y, rfl⟩; rw [mem_preimage, e]; exact y.prop.2
   exact fun n => ⟨⟨z.val, z.prop, n⟩, Subtype.ext (e _)⟩
 have q := lift_kernel_class_to_overlap c (B := B) (by
    rw [o, (isOpen_compl_singleton.preimage continuous_subtype_val).interior_eq,
       (isOpen_ball.preimage continuous_subtype_val).interior_eq]
    intro z _
    by_cases d : z.val = p
    · exact Or.inr (d.symm ▸ mem_ball_self w)
    exact Or.inl d) u
 rw [show i ⁻¹' B = Subtype.val ⁻¹' ball p r from by
      rw [←m]; rfl] at q
 exact q

local instance : Nonempty twoSphere := unitEuclideanSphere_ne (by decide)
def radialFrom (p : euclideanThree) (z : euclideanThree) := radialDirection (z-p)

lemma radialFrom_smoothAt {p z} (n : z ≠ p) : SmoothAt (radialFrom p) z := by
 unfold radialFrom; fun_prop (disch := exact sub_ne_zero.mpr n)

variable {K : Set euclideanThree} {i : puncturedSet K p → K}

def meridianSphere {K : Set euclideanThree} {r : ℝ} (w : 0<r) (k : closedBall p r ⊆ K)
   (z : twoSphere) : puncturedSet K p :=
   ⟨p+sphereOfRadius r z,
     k (mem_closedBall.mpr (by simp [dist_eq_norm, sphereOfRadius, norm_smul, z.unit,
           abs_of_pos w])),
     show p + sphereOfRadius r z ≠ p from by
        rw [Ne, add_eq_left]; exact smul_ne_zero w.ne' (unitSphere.ne _)⟩

@[fun_prop] lemma continuous_meridian (w : 0<r) (k : closedBall p r ⊆ K) :
 Continuous (meridianSphere w k) := by
   unfold meridianSphere sphereOfRadius; fun_prop

@[fun_prop] lemma continuous_radialFrom :
   Continuous (radialFrom p ∘ (Subtype.val : puncturedSet K p → euclideanThree)) :=
 continuous_iff_continuousAt.mpr fun z =>
    (radialFrom_smoothAt (show z.val ≠ p from z.prop.2)).continuousAt.comp continuous_subtype_val.continuousAt

lemma puncturedSet_kernel
   (x : reducedH₂ (puncturedSet K p)) (e : ∀ z, (i z).val = z.val)
   (u : inducedMapH₂ i x = 0) (w : 0<r)
   (k : closedBall p r ⊆ K) :
   inducedMapH₂ (meridianSphere w k) (inducedMapH₂ (radialFrom p ∘ Subtype.val) x) = x := by
 let B : Set (puncturedSet K p) := Subtype.val ⁻¹' ball p r

 let q : B → euclideanThree := Subtype.val ∘ Subtype.val
 have d (x : B) : ‖q x-p‖ ∈ Ioc (0 : ℝ) r :=
    ⟨norm_pos_iff.mpr (sub_ne_zero.mpr x.val.prop.2),
     (by rw [←dist_eq_norm]; exact (show dist (q x) p < r from x.prop).le)⟩
 let v (z : timeParameter × B) := (1-z.1.val)*r+z.1.val*‖q z.2-p‖
 have a (z : timeParameter × B) : v z ∈ Ioc (0 : ℝ) r :=
     convex_Ioc _ _ (right_mem_Ioc.mpr w) (d _)
       (a := 1-z.1.val) (b := z.1.val)
       (sub_nonneg.mpr z.1.prop.2) z.1.prop.1 (by ring)
 let hom (z : timeParameter × B) : puncturedSet K p :=
   meridianSphere (a z).1 ((closedBall_subset_closedBall (a z).2).trans k) (radialFrom p (q z.2))
 have h : Continuous hom := by
    have y := continuous_radialFrom (p := p) (K := K)
    have c : Continuous q := continuous_subtype_val.comp continuous_subtype_val
    have u : Continuous v := by unfold v; fun_prop
    unfold hom meridianSphere sphereOfRadius
    exact Continuous.subtype_mk (continuous_const.add
      (u.smul (continuous_subtype_val.comp
         ((y.comp continuous_subtype_val).comp continuous_snd)))) _
 have qu := homotopicOn_of_unitInterval
    (f := (meridianSphere w k ∘ (radialFrom p ∘ Subtype.val)) ∘ Subtype.val)
    (g := Subtype.val) h (by intro x; apply Subtype.ext; simp [hom, meridianSphere, v]; rfl)
    (by intro x; apply Subtype.ext; simp [hom, meridianSphere, v, radialFrom, sphereOfRadius, scale_radialDirection]; simp [q])
 obtain ⟨y, rfl⟩ := puncturedSet_cover _ _ x e u w
 rw [inducedMapH₂_comp continuous_radialFrom (continuous_meridian _ _), inducedMapH₂_comp continuous_subtype_val
     ((continuous_meridian _ _).comp continuous_radialFrom), inducedMapH₂_homotopicOn qu]

lemma outer_projection_homotopic_id (e : ‖p‖ < r) :
   HomotopicOn (radialFrom p ∘ sphereOfRadius r) id univ univ := by
 let f (z : timeParameter × twoSphere) := sphereOfRadius r z.2 - (1-z.1.val) • p
 have w (z) : f z ≠ 0 := by
   intro s
   have i := congr_arg norm (sub_eq_zero.mp s)
   simp only [sphereOfRadius, norm_smul, unitSphere.unit, mul_one, Real.norm_eq_abs,
     abs_of_pos ((norm_nonneg p).trans_lt e), abs_of_nonneg (sub_nonneg.mpr z.1.prop.2)] at i
   exact e.not_ge (i.trans_le (mul_le_of_le_one_left (norm_nonneg _) (by simpa using z.1.prop.1)))
 apply homotopicOn_of_unitInterval (a := radialDirection ∘ f)
 · exact continuous_iff_continuousAt.mpr fun z =>
      (SmoothAt.radialDirection_smoothAt (w z)).continuousAt.comp (f := f) (by unfold f sphereOfRadius; fun_prop)
 · intro x; simp [f, radialFrom]
 intro x; simp [f]
 exact radialDirection_fromPolar (q := (x, r)) ((norm_nonneg p).trans_lt e)

lemma inner_projection_nullHomotopic (e : r < ‖p‖) (l : 0 < r) :
   ∃ x, HomotopicOn (radialFrom p ∘ sphereOfRadius r) (fun _ => x) univ univ := by
 let f (z : timeParameter × twoSphere) := (1-z.1.val) • sphereOfRadius r z.2 - p
 have w (z) : f z ≠ 0 := by
   intro s
   have i := congr_arg norm (sub_eq_zero.mp s)
   simp only [sphereOfRadius, norm_smul, unitSphere.unit, mul_one, Real.norm_eq_abs,
     abs_of_pos l, abs_of_nonneg (sub_nonneg.mpr z.1.prop.2)] at i
   exact e.not_ge (i.symm.trans_le (mul_le_of_le_one_left l.le (by simpa using z.1.prop.1)))
 exact ⟨radialDirection (-p), homotopicOn_of_unitInterval (a := radialDirection ∘ f)
   (continuous_iff_continuousAt.mpr fun z =>
      (SmoothAt.radialDirection_smoothAt (w z)).continuousAt.comp (f := f) (by unfold f sphereOfRadius; fun_prop))
   (by simp [f, radialFrom]) (by simp [f])⟩

lemma norm_twoSphere (r : ℝ) (d : 0 < r) (x : twoSphere) :
    ‖sphereOfRadius r x‖ = r := by simp [sphereOfRadius, norm_smul, abs_of_pos d]

@[fun_prop] lemma continuous_sphereOfRadius (r : ℝ) : Continuous (sphereOfRadius r) := by unfold sphereOfRadius; fun_prop

lemma InteriorPuncture.sphereClass_sub_eq_meridian (h : InteriorPuncture a b p) (w : 0 < r)
    (k : closedBall p r ⊆ sphericalShell a b)
    {f : euclideanThree → X} (c : ContinuousOn f (puncturedSet (sphericalShell a b) p)) :
    sphereClass (f ∘ sphereOfRadius b) - sphereClass (f ∘ sphereOfRadius a) =
      sphereClass (fun x => f (p+sphereOfRadius r x)) := by
 let T := sphericalShell a b
 let S := puncturedSet T p
 let O (x : twoSphere) : S := ⟨sphereOfRadius b x,
    ⟨(h.inner_lt_norm.trans h.norm_lt_outer).le.trans (norm_twoSphere _ (lt_of_le_of_lt (norm_nonneg _) h.norm_lt_outer) _).symm.le,
       (norm_twoSphere _ (lt_of_le_of_lt (norm_nonneg _) h.norm_lt_outer) _).le⟩,
    show sphereOfRadius .. ≠ p from fun e => h.norm_lt_outer.ne
      ((congr_arg norm e.symm).trans (norm_twoSphere _ (lt_of_le_of_lt (norm_nonneg _) h.norm_lt_outer) _))⟩
 let I (x : twoSphere) : S := ⟨sphereOfRadius a x,
    ⟨(norm_twoSphere _ h.innerPositive _).symm.le, (norm_twoSphere _ h.innerPositive _).le.trans (h.inner_lt_norm.trans h.norm_lt_outer).le⟩,
    show sphereOfRadius .. ≠ p from fun e => h.inner_lt_norm.ne'
      ((congr_arg norm e.symm).trans (norm_twoSphere _ h.innerPositive _))⟩
 let i : S → T := fun z => ⟨_, z.prop.1⟩
 have ci : Continuous i := by unfold i; fun_prop
 have m : Continuous I := (continuous_sphereOfRadius a).subtype_mk _
 have n : Continuous O := (continuous_sphereOfRadius b).subtype_mk _
 have t : HomotopicOn (i ∘ I) (i ∘ O) univ univ := by
    let l (u : timeParameter) := (1-u.val)*a+u.val*b
    have l' (u : timeParameter) : l u ∈ Icc a b := convex_Icc _ _
       (left_mem_Icc.mpr (h.inner_lt_norm.trans h.norm_lt_outer).le)
       (right_mem_Icc.mpr (h.inner_lt_norm.trans h.norm_lt_outer).le)
       (a := 1-u.val) (b := u.val)
       (sub_nonneg.mpr u.prop.2) u.prop.1 (by ring)
    apply homotopicOn_of_unitInterval (a := fun z =>
      ⟨sphereOfRadius (l z.1) z.2,
        show ‖_‖ ∈ Icc a b from (norm_twoSphere _ (h.innerPositive.trans_le (l' z.1).1) _).symm ▸ l' z.1⟩)
    · unfold sphereOfRadius l; fun_prop
    · simp [l, I, i]
    · simp [l, O, i]
 have s := puncturedSet_kernel (sphereClass O - sphereClass I) (i := i) (fun _ => rfl)
     (by rw [map_sub, sphereClass_join n ci, sphereClass_join m ci, sphereClass, sphereClass, inducedMapH₂_homotopicOn t, sub_self]) w k
 have omega' : inducedMapH₂ (radialFrom p ∘ Subtype.val) (sphereClass O - sphereClass I) = sphereGenerator := by
    rw [map_sub, sphereClass_join n continuous_radialFrom, sphereClass_join m continuous_radialFrom]
    change sphereClass (radialFrom p ∘ sphereOfRadius b) - sphereClass (radialFrom p ∘ sphereOfRadius a) = _
    obtain ⟨x, g⟩ := inner_projection_nullHomotopic h.inner_lt_norm h.innerPositive
    rw [sphereClass, sphereClass, inducedMapH₂_homotopicOn g, inducedMapH₂_const, inducedMapH₂_homotopicOn (outer_projection_homotopic_id h.norm_lt_outer)]
    simp
 rw [omega'] at s
 let v : S → X := f ∘ Subtype.val
 have cv : Continuous v := continuousOn_iff_continuous_domRestrict.mp c
 have u := congr_arg (inducedMapH₂ v) s
 rw [map_sub, sphereClass_join n cv, sphereClass_join m cv, inducedMapH₂_comp (continuous_meridian ..) cv] at u
 exact u.symm

end DifferentialTopology.Handles

end

end

end OAI
