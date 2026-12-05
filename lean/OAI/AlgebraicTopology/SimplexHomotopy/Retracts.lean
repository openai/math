module

public import OAI.AlgebraicTopology.SimplexHomotopy.Boundary

namespace OAI

@[expose] public section
/-!
Radial expansion retracts a cylinder onto the union of its bottom and side. Taking the maximum
of the two radial coordinates gives the corresponding construction for products.
-/
namespace AlgebraicTopology.SimplexHomotopy
open SingularChains SingularChains.Chains Function Set Filter Topology TopologicalSpace Metric
open scoped unitInterval
noncomputable section
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U V : Set X}
/-- binary patching -/
lemma paste_closed (p : IsClosed U) (q : IsClosed V) (h : U ∪ V = univ) (f : C(U, Y))
    (g : C(V, Y)) (w : ∀ x (a : x ∈ U) (b : x ∈ V), f ⟨x, a⟩ = g ⟨x, b⟩) : ∃ l : C(X, Y),
    (∀ x : U, l x.val = f x) ∧ ∀ x : V, l x.val = g x := by
 classical
 have r {x : X} (h0 : x ∉ U) : x ∈ V := (show x ∈ U ∪ V from h ▸ mem_univ _).resolve_left h0; let l (x : X) := if p : x ∈ U then f ⟨x, p⟩ else g ⟨x, r p⟩; have a (x : U) : l x.val = f x := dite_eq_left x.prop
 have k (x : V) : l x.val = g x := by unfold l; split_ifs with p; exact w _ p x.prop; rfl
 have C : ContinuousOn l U := continuousOn_iff_continuous_domRestrict.mpr (by rw [show U.domRestrict l = f from funext a]; exact map_continuous _)
 have D : ContinuousOn l V := continuousOn_iff_continuous_domRestrict.mpr (by rw [show V.domRestrict l = g from funext k]; exact map_continuous _)
 exact ⟨⟨l, continuousOn_univ.mp (h ▸ C.union_of_isClosed D p q)⟩, a, k⟩

abbrev expansionDomain (f : X → ℝ) : Set (X×ℝ) := {x|1 ≤ x.2 ∧ x.2*f x.1 ≤ 1}
def unitScale {f : X → ℝ} (x : X) (p : f x ≤ 1) : expansionDomain f :=
    ⟨(x, 1), le_rfl, by change 1*f x ≤ 1; rwa [one_mul]⟩
/-- Precise HEP tool. No issue with corners. -/
structure RadialExpansion (U : Set X) where
 gauge : C(X, ℝ)
 le (x : X) : gauge x ≤ 1
 lower (x : X) : 0 ≤ gauge x
 rim : U = {x | gauge x = 1}
 expand : C(expansionDomain (gauge), X)
 expand_unit (x : X) : expand (unitScale x (le x)) = x
 gauge_expand (x : expansionDomain gauge) : gauge (expand x) = x.val.2 * gauge x.val.1
namespace RadialExpansion
variable {V : Set Y} (p : RadialExpansion U) (q : RadialExpansion V)
lemma mem_iff_gauge_eq_one (x : X) : x ∈ U ↔ p.gauge x = 1 := Set.ext_iff.mp p.rim x
/-- max level for product -/
def product : RadialExpansion (U ×ˢ (univ : Set Y) ∪ univ ×ˢ V) := by
 let g (x : X×Y) := max (p.gauge x.1) (q.gauge x.2); let e : C(X×Y, ℝ) := ⟨g, Continuous.max (p.gauge.continuous.comp continuous_fst) (q.gauge.continuous.comp continuous_snd)⟩; have top (x : X×Y) : e x ≤ 1 := max_le (p.le _) (q.le _)
 let f (x : expansionDomain e) : expansionDomain p.gauge := ⟨(x.val.1.1, x.val.2), x.prop.1, le_trans (mul_le_mul_of_nonneg_left (le_max_left (p.gauge x.val.1.1) (q.gauge x.val.1.2)) (zero_le_one.trans x.prop.1)) x.prop.2⟩; let h (x : expansionDomain e) : expansionDomain q.gauge := ⟨(x.val.1.2, x.val.2), x.prop.1, le_trans (mul_le_mul_of_nonneg_left (le_max_right (p.gauge x.val.1.1) (q.gauge x.val.1.2)) (zero_le_one.trans x.prop.1)) x.prop.2⟩
 refine ⟨e, top, fun x => (p.lower x.1).trans (le_max_left _ _), ?_, ⟨fun x => (p.expand (f x), q.expand (h x)),?_⟩, fun x => Prod.ext (p.expand_unit x.1) (q.expand_unit x.2),?_⟩
 · ext x; change _ ↔ max (p.gauge _) (q.gauge _) = 1; constructor; rintro (h|h); rw [show p.gauge x.1 = 1 from (mem_iff_gauge_eq_one p _).1 h.1, max_eq_left (q.le _)]; rw [show q.gauge x.2 = 1 from (mem_iff_gauge_eq_one q _).1 h.2, max_eq_right (p.le _)]; intro k; rcases le_total (p.gauge x.1) (q.gauge x.2) with v|v; rw [max_eq_right v] at k; exact Or.inr ⟨mem_univ _, (mem_iff_gauge_eq_one q _).2 k⟩; rw [max_eq_left v] at k; exact Or.inl ⟨(mem_iff_gauge_eq_one p _).2 k, mem_univ _⟩
 · unfold f h; fun_prop
 intro x; change max (p.gauge (p.expand (f x))) (q.gauge (q.expand (h x))) = _; rw [p.gauge_expand (f x), q.gauge_expand (h x)]; exact (mul_max_of_nonneg _ _ (zero_le_one.trans x.prop.1)).symm
-- cylinder boundary-bottom.Y not assumed compact.
def relativeCylinder (U : Set X) := {x : I × X| x.1 = 0 ∨ x.2 ∈ U}
def scale (x : I × X) := max (2-(x.1 : ℝ)) (2*p.gauge x.2)
def scaleFactor (x : I×X) := 2/(scale p x)
lemma scale_lower (x : I×X) : 0<scale p x :=
    lt_of_lt_of_le (by linarith [x.1.prop.2] : (0 : ℝ)<2-x.1.val) (le_max_left _ _)
lemma scale_upper (x : I×X) : scale p x ≤ 2 :=
    max_le (by linarith [x.1.prop.1]) (by linarith [p.le x.2])
lemma factor_mul_scale (x : I×X) : scaleFactor p x*scale p x = 2 :=
    div_mul_cancel₀ _ (scale_lower p x).ne'
lemma one_le_factor (x : I×X) :
    1 ≤ scaleFactor p x := by unfold scaleFactor; apply (le_div_iff₀ (scale_lower p x)).mpr; simpa using scale_upper p x
lemma scaled_gauge_le_one (x : I×X) : scaleFactor p x*p.gauge x.2 ≤ 1 := by
 have L := mul_le_mul_of_nonneg_left (le_max_right (2-x.1.val) (2*p.gauge x.2)) (zero_le_one.trans (one_le_factor p x)); change scaleFactor p x*(2*_ ) ≤ scaleFactor p x*scale p x at L; rw [factor_mul_scale] at L; linarith
def scaledPoint (x : I× X) : expansionDomain p.gauge :=
    ⟨(x.2, scaleFactor p x), one_le_factor .., scaled_gauge_le_one ..⟩
def timeChange (x : I×X) : I := by
 refine ⟨2- scaleFactor p x*(2-(x.1 : ℝ)), ?_,?_⟩; have L := (mul_le_mul_of_nonneg_left (le_max_left (2-x.1.val) (2*p.gauge x.2)) (zero_le_one.trans (one_le_factor p x))).trans_eq (factor_mul_scale p x); linarith
 have k := one_le_factor p x; have i : 1 ≤ (2 : ℝ)-x.1 := by linarith [x.1.prop.2]
 nlinarith

def retraction : C(I × X, relativeCylinder U) := by
 let g (x : I× X) := (timeChange p x, p.expand (scaledPoint p x)); have G (x : I× X) : g x ∈ relativeCylinder U := by
   have k := factor_mul_scale p x; rcases le_total (2-x.1.val) (2*p.gauge x.2) with h|h; swap; unfold scale at k; rw [max_eq_left h] at k; exact Or.inl (Subtype.ext (sub_eq_zero.mpr k.symm))
   unfold scale at k; rw [max_eq_right h] at k; apply Or.inr; apply (mem_iff_gauge_eq_one p _).2; change p.gauge (p.expand (scaledPoint p x)) = 1; rw [p.gauge_expand]; change scaleFactor p x*p.gauge x.2 = 1; linarith
 have h : Continuous (scaleFactor p) := continuous_const.div (Continuous.max (by fun_prop) (by fun_prop)) (fun _ => (scale_lower p _).ne')
 exact ⟨fun x => ⟨g x, G x⟩, Continuous.subtype_mk (f := g) ((Continuous.subtype_mk (by fun_prop) ..).prodMk (p.expand.continuous.comp (f := scaledPoint p) (by unfold scaledPoint; fun_prop))) _⟩
theorem retreat_rim {x : I×X} (t : x ∈ relativeCylinder U) : p.retraction x =⟨x, t⟩ := by
 have k : scale p x = 2 := le_antisymm (scale_upper p x) (by
   obtain h|h := t; have l : x.1.val = 0 := congrArg (fun x : I => x.val) h; simp [scale, l]
   apply le_trans _ (le_max_right (2-x.1.val) (2*p.gauge x.2)); rw [show p.gauge x.2 = 1 from (mem_iff_gauge_eq_one p _).1 h]; norm_num)
 have i : scaleFactor p x = 1 := by rw [scaleFactor, k]; norm_num
 refine Subtype.ext (Prod.ext (Subtype.ext (show 2-scaleFactor p x*(2-x.1.val) = x.1.val from by rw [i]; ring)) ?_); change p.expand (scaledPoint p x) = x.2; rw [show scaledPoint p x = unitScale x.2 (p.le _) from Subtype.ext (Prod.ext rfl i), p.expand_unit]
end RadialExpansion
end
end AlgebraicTopology.SimplexHomotopy

end

end OAI
