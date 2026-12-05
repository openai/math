module

public import OAI.AlgebraicTopology.LocalHomology.Suspension

namespace OAI

@[expose] public section
/-!
Relative compact supports over a chart. Natural isos for convex K. Uses geometric
homotopy which retracts away from a large ball preserving `¬ K`.
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter SingularChains Chains Rel Metric unitInterval
noncomputable section
variable (R : Type*) [CommRing R]
namespace RadialProjection
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
 {K : Set V} {r : ℝ}
def extendRadius (x y : V) (a : ℝ) := x+(1+a) • (y-x)
lemma dist_extendRadius (x y : V) {a : ℝ} (h : 0 ≤ a) : dist (extendRadius x y a) x =
    (1+a)*dist y x := by
 rw [extendRadius, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), dist_eq_norm]
lemma extendRadius_ne_center {y : V} (h : y ≠ x) {a : ℝ} (u : 0 ≤ a) : extendRadius x y a ≠ x :=
    dist_pos.mp (by rw [dist_extendRadius x y u]; exact mul_pos (by linarith) (dist_pos.mpr h))
lemma extendRadius_mem_compl (p : Convex ℝ K) (t : x ∈ K) (y : V) (v : y ∉ K) {a : ℝ}
    (u : 0 ≤ a) : extendRadius x y a ∉ K := by
 intro h; let s := 1+a; have s1 : 1 ≤ s := by dsimp [s]; linarith
 have e := p.lineMap_mem t h (show s⁻¹ ∈ Icc 0 1 from ⟨by positivity, inv_le_one_of_one_le₀ s1⟩)
 apply v; convert e using 1; rw [AffineMap.lineMap_apply_module',extendRadius,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (by dsimp [s]; positivity),one_smul,sub_add_cancel] -- def s

def scale (r : ℝ) (y : Punctured x) := r / dist y.val x
omit [NormedSpace ℝ V] in
@[fun_prop] lemma continuous_scale (r : ℝ) (x : V) : Continuous (scale (x := x) r) := by
 unfold scale; apply Continuous.div (by fun_prop) (by fun_prop); intro y; exact (dist_ne_zero.mpr y.prop)
omit [NormedSpace ℝ V] in
lemma scale_nonneg (w : 0<r) (y : Punctured x) : 0 ≤ scale r y := div_nonneg w.le dist_nonneg
variable (w : 0<r)
include w in
lemma projectOutside_mem (q : K ⊆ ball x r) (y : Punctured x) : extendRadius x y.val (scale r y) ∉ K := fun e => by
 have h := q e; rw [mem_ball, dist_extendRadius _ _ (scale_nonneg w y), scale, add_mul, div_mul_cancel₀ _ (dist_ne_zero.mpr y.prop), one_mul] at h; exact (not_lt_of_ge (by linarith [dist_nonneg (x := y.val) (y := x)])) h

def projectOutside (q : K ⊆ ball x r) : C(Punctured x, ↥(Kᶜ : Set V)) where
 toFun y := ⟨_, projectOutside_mem w q y⟩
 continuous_toFun := by dsimp [extendRadius, add_comm x]; fun_prop
omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma compl_subset_puncture (h : x ∈ K) : Kᶜ ⊆ puncturedSet x :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr h)
include w in
lemma quasiIso_on_puncture (q : K ⊆ ball x r) (p : Convex ℝ K) (t : x ∈ K) :
    (inducedMap R (restrictMap _ _ (ContinuousMap.id V) (compl_subset_puncture t))).IsQuasiIso := by
 let f := restrictMap _ _ (ContinuousMap.id V) (compl_subset_puncture t); let g := projectOutside w q; apply Homology.via_inv R f g
 · refine ⟨{ toFun y := ⟨extendRadius x y.2.val ((1-(y.1 : ℝ))*scale r (f y.2)), extendRadius_mem_compl p t _ y.2.prop (mul_nonneg (unitInterval.one_minus_nonneg _) (scale_nonneg w (f y.2)))⟩
             continuous_toFun := ?_
             map_zero_left := ?_
             map_one_left := ?_ }⟩
   · dsimp [extendRadius, add_comm x]; fun_prop
   · intro z; apply Subtype.ext; change extendRadius x z.val (_*_) = extendRadius x z.val _; simp
   intro z; apply Subtype.ext; simp [extendRadius, add_comm x]
 refine ⟨{ toFun y := ⟨extendRadius x y.2.val ((1-(y.1 : ℝ))*scale r y.2), extendRadius_ne_center y.2.prop (mul_nonneg (unitInterval.one_minus_nonneg _) (scale_nonneg w y.2))⟩
           continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
 · dsimp [extendRadius, add_comm x]; fun_prop
 · intro z; apply Subtype.ext; change extendRadius x z.val (_*_) = extendRadius x z.val _; simp
 intro z; apply Subtype.ext; simp [extendRadius, add_comm x]

lemma quasi_away (k : IsCompact K) (p : Convex ℝ K) (t : x ∈ K) :
    (Subcomplex.extend (subcomplex_mono (R := R) (compl_subset_puncture t))).IsQuasiIso := by
 obtain ⟨r, hr⟩ := k.isBounded.subset_ball x; have w : 0<r := by simpa using hr t
 rw [← inducedRelativeMap_inclusion]; exact q_pair R Kᶜ _ (ContinuousMap.id _) (compl_subset_puncture t) (Homology.vanish_maps R _) (quasiIso_on_puncture R w hr p t)
end RadialProjection
-- chart book transfers. Only substantive hyp: for each point an open embedding of the plane.
section
variable (X : Type*) [TopologicalSpace X] (n : ℕ)
abbrev EuclideanChart := {f : C(coordinateSpace n, X) // IsOpenEmbedding f}
def HasEuclideanAtlas : Prop := ∀ x : X, ∃ f : EuclideanChart X n, x ∈ range f.val
abbrev HomologyAt (K : Set X) (j) := relativeHomology R Kᶜ j
variable {X n}
variable (f : EuclideanChart X n) {A B : Set X}
namespace HomologyAt
variable [T1Space X]
def translationEquiv (x : coordinateSpace (n+1)) (j) : relativeHomology R {x}ᶜ j ≃ₗ[R] relativeHomology R (puncturedSet (0:coordinateSpace (n+1))) j := (punctureEquiv R (Homeomorph.addRight x) 0 x (zero_add _) _).symm -- instance `X` unused?
omit [T1Space X] in
theorem chart_union_compl {K : Set X} (h : K ⊆ range f.val) : range f.val ∪ Kᶜ = Set.univ :=
    eq_univ_of_forall (fun x => by by_cases e : x ∈ K; exact Or.inl (h e); exact Or.inr e)
variable {R}
def chartMap (K : Set X) : ChainMap (relativeComplex R (f.val ⁻¹' Kᶜ)) (relativeComplex R Kᶜ) :=
    inducedRelativeMap _ _ _ f.val (fun _ h => h)
variable (R)
omit [T1Space X] in
lemma quasiIso_chartMap (p : IsClosed A) (k : A ⊆ range f.val) :
    (chartMap (R := R) f A).IsQuasiIso := excision R _ p.isOpen_compl f.prop (chart_union_compl _ k)
variable {R}
omit [T1Space X] in
lemma chartMap_natural (_h : B ⊆ A) (w) (h0 : f.val ⁻¹' Aᶜ ⊆ f.val ⁻¹' Bᶜ) : (chartMap f B).comp
    (Subcomplex.extend (subcomplex_mono h0)) = (Subcomplex.extend (R := R) w).comp (chartMap f A) := by
 apply ChainMap.ext; funext i; apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := (subcomplexOf R _).shortExact.sur i x; rfl
variable (R)
omit [T1Space X] in
theorem transfer_quasiIso (f : EuclideanChart X n) (k : IsClosed A) (l : IsClosed B) (h : B ⊆ A)
    (v : A ⊆ range f.val) (a : (Subcomplex.extend (subcomplex_mono (R := R) (preimage_mono (compl_subset_compl.mpr h) : f.val ⁻¹' Aᶜ ⊆ f.val ⁻¹' Bᶜ))).IsQuasiIso) : (Subcomplex.extend (subcomplex_mono (R := R) (compl_subset_compl.mpr h))).IsQuasiIso := by
 let u : subcomplexOf R Aᶜ ≤ subcomplexOf R Bᶜ := subcomplex_mono (compl_subset_compl.mpr h); let i : f.val ⁻¹' Aᶜ ⊆ f.val ⁻¹' Bᶜ := preimage_mono (compl_subset_compl.mpr h)
 intro j; have H : Bijective (((Subcomplex.extend u).homologyMap j).comp ((chartMap f A).homologyMap j)) := by
    rw [← ChainMap.H_comm (chartMap_natural f h u i)]; exact (quasiIso_chartMap R f l (h.trans v) j).comp (a j) -- args order R f?
 constructor
 · intro x y q; obtain ⟨x, rfl⟩ := (quasiIso_chartMap R f k v j).2 x; obtain ⟨y, rfl⟩ := (quasiIso_chartMap R f k v j).2 y; exact congrArg _ (H.1 q)
 intro x; obtain ⟨y, rfl⟩ := H.2 x; exact ⟨(chartMap f A).homologyMap j y, rfl⟩
-- for `{x}` transfer with explicit x. critical lower local vanish used.
def chartEquiv (f : EuclideanChart X (n+1)) (x) (j) : HomologyAt R X
    {f.val x} j≃ₗ[R] relativeHomology R (puncturedSet (0:coordinateSpace (n+1))) j := by
 let U : Set X := {f.val x}; have w : U ⊆ range f.val := singleton_subset_iff.mpr (mem_range_self x)
 let H : HomologyAt R X U j≃ₗ[R] relativeHomology R (f.val ⁻¹' Uᶜ) j := ((ChainMap.homologyEquiv (chartMap f U) (quasiIso_chartMap R f isClosed_singleton w) j).symm)
 have W : f.val ⁻¹' Uᶜ = {x}ᶜ := by ext; simp [U, f.prop.injective.eq_iff]
 let J : relativeHomology R (f.val ⁻¹' Uᶜ) j≃ₗ[R] relativeHomology R (puncturedSet (0:coordinateSpace (n+1))) j:=by rw [W]; exact translationEquiv R x j
 exact H.trans J --; rw [show f.val ⁻¹' ({f.val x}ᶜ : Set X)= {x}ᶜ from by ext y; simp [f.prop.injective.eq_iff]]; exact translationEquiv R _ _
variable {K : Set (coordinateSpace n)}
lemma quasiIso_restrict_point [T2Space X] (h : IsCompact K) (p : Convex ℝ K)
    {x : coordinateSpace n} (hx : x ∈ K) (w : (f.val '' K)ᶜ ⊆ ({f.val x}ᶜ : Set X)) :
    (Subcomplex.extend (subcomplex_mono (R := R) w)).IsQuasiIso := by
 apply transfer_quasiIso R f ((h.image f.val.continuous).isClosed) isClosed_singleton (compl_subset_compl.mp w) (image_subset_range ..)
 have p0 : f.val ⁻¹' ((f.val '' K)ᶜ) = Kᶜ := by rw [preimage_compl, f.prop.injective.preimage_image]
 have p1 : f.val ⁻¹' ({f.val x}ᶜ) = {x}ᶜ := by ext; simp [f.prop.injective.eq_iff]
 generalize_proofs a; revert a; rw [p0, p1]; intro a; exact RadialProjection.quasi_away R h p hx

theorem rank_one_top (v : HasEuclideanAtlas X (n+1)) (x : X) : Nonempty
    (HomologyAt R X {x} (n+1)≃ₗ[R] R) := by
 obtain ⟨f, p, rfl⟩ := v x; exact ⟨(chartEquiv R f p (n+1)).trans (Suspension.rel_top R n)⟩
theorem vanishes_elsewhere (v : HasEuclideanAtlas X (n+1)) (x : X) (j) (h : j ≠ n+1) :
    Subsingleton (HomologyAt R X {x} j) := by
 obtain ⟨f, p, rfl⟩ := v x; have := Suspension.rel_else R n j h; exact (chartEquiv R f p j).injective.subsingleton
end HomologyAt
end
end
end AlgebraicTopology.LocalHomology

end

end OAI
