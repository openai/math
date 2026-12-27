module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MackeyShapiro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilCores
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiHomology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES

/-!
# Mackey formulas on cohomology

Ordinary cohomology version of Mackey–Shapiro, with both restriction
and corestriction compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory Topology _root_.HomologicalComplex HomologicalComplex

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]

section Helpers
variable {I : Type}

private lemma lift_pi_bijective
    {A : CochainComplex (ModuleCat R) ℤ} {B : I → CochainComplex (ModuleCat R) ℤ}
    (f : ∀ i, A ⟶ B i) (h : QuasiIso (piComplex.lift f)) (j : ℤ) :
    Function.Bijective (fun x i => homologyMap (f i) j x) := by
  have : (fun x i => homologyMap (f i) j x) =
      piComplex.homologyEquiv B j ∘ homologyMap (piComplex.lift f) j :=
    funext fun _ => funext fun i => (piComplex.homology_lift_π _ _ _ i).symm
  rw [this]
  exact (piComplex.homologyEquiv B j).bijective.comp
    (ConcreteCategory.bijective_of_isIso _)

lemma pi.H_bijective (X : I → CRep R G) (j : ℤ) :
    Function.Bijective (fun x i => (pi.π X i).H j x) := by
  refine lift_pi_bijective (fun i => (pi.π X i).cochains) ?_ j
  change QuasiIso (cochainsPi (Iso.refl (pi X)))
  infer_instance

lemma Hom.H_finsetSum {M N : CRep R G} (s : Finset I) (f : I → (M ⟶ N)) (j : ℤ) :
    Hom.H (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i).H j := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Hom.H_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Hom.H_add, ih]

end Helpers

variable {H D : Type}
    [Group H] [TopologicalSpace H]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (φ : H →ₜ* G) (hφ : IsOpenEmbedding φ) (ψ : D →ₜ* G)

lemma restH_mapH (M : CRep R G) (j : ℤ) : M.restH ψ j = mapH ψ (𝟙 _) j := rfl

section Component
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (l : E →ₜ* H) (r : E →ₜ* D) (t : G)
    (w : ∀ e, φ (l e) * t = t * ψ (r e))
    (X : CRep R H)

/-- A single Mackey component on cohomology. -/
def shapiroAtH (j : ℤ) :
    ((X.coind φ hφ).res ψ).H j ⟶ (X.res l).H j :=
  mapH r (coindEvalAt φ hφ X (ψ.comp r) l t w) j

@[reassoc]
lemma restH_shapiroAtH [IsTopologicalGroup H] (j : ℤ) :
    (X.coind φ hφ).restH ψ j ≫ shapiroAtH φ hφ ψ l r t w X j =
      (shapiroH φ hφ X j).hom ≫ X.restH l j := by
  rw [shapiroH_hom]
  rw [restH_mapH, restH_mapH, shapiroAtH, ← mapH_comp, ← mapH_comp]
  refine mapH_conjugate _ _ t (fun a => (w a).symm) _ _ ?_ _
  intro x
  change x.1 (1 * t) = x.1 t
  rw [one_mul]

variable {X} in
@[reassoc]
lemma shapiroAtH_naturality {Y : CRep R H} (f : X ⟶ Y) (j : ℤ) :
    ((f.coind φ hφ).res ψ).H j ≫ shapiroAtH φ hφ ψ l r t w Y j =
      shapiroAtH φ hφ ψ l r t w X j ≫ (f.res l).H j := by
  rw [shapiroAtH, shapiroAtH, ← mapH_post, ← mapH_pre]
  rfl

variable (M : CRep R G)

/-- Coefficient transport in a Mackey square. -/
def translate : (M.res ψ).res r ≅ (M.res φ).res l where
  hom :=
    { hom := M.ρ t
      comm e x := by
        change M.ρ t (M.ρ (ψ (r e)) x) = M.ρ (φ (l e)) (M.ρ t x)
        simp only [← Module.End.mul_apply, ← map_mul, w]
      cont := continuous_ρ continuous_const continuous_id' }
  inv :=
    { hom := M.ρ t⁻¹
      comm e x := by
        change M.ρ t⁻¹ (M.ρ (φ (l e)) x) = M.ρ (ψ (r e)) (M.ρ t⁻¹ x)
        have : t⁻¹ * φ (l e) = ψ (r e) * t⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← w, mul_inv_cancel_right]
        simp only [← Module.End.mul_apply, ← map_mul, this]
      cont := continuous_ρ continuous_const continuous_id' }
  hom_inv_id := hom_ext fun x => by
    change M.ρ t⁻¹ (M.ρ t x) = x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  inv_hom_id := hom_ext fun x => by
    change M.ρ t (M.ρ t⁻¹ x) = x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

@[reassoc]
lemma coindDiag_shapiroAtH (j : ℤ) :
    ((M.coindDiag φ hφ).res ψ).H j ≫ shapiroAtH φ hφ ψ l r t w (M.res φ) j =
      mapH r (translate φ ψ l r t w M).hom j := by
  rw [shapiroAtH, ← mapH_pre]
  rfl

end Component

variable {φ ψ}
    {I : Type} {E : I → Type} [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)]
    {l : ∀ i, E i →ₜ* H} {r : ∀ i, E i →ₜ* D} {t : I → G}
    (sq : IsCMackey φ ψ l r t) (hr : ∀ i, IsOpenEmbedding (r i))
    (X : CRep R H)

include hr in
lemma shapiroAtH_bijective [∀ i, IsTopologicalGroup (E i)] (j : ℤ) :
    Function.Bijective (fun x i =>
      shapiroAtH φ hφ ψ (l i) (r i) (t i) (sq.comm i) X j x) :=
  lift_pi_bijective _ (shapiroAt_quasiIso hφ X sq hr) j

def mackeyProj (i : I) :
    (X.coind φ hφ).res ψ ⟶ (X.res (l i)).coind (r i) (hr i) :=
  (sq.iso hφ hr X).hom ≫ pi.π _ i

def mackeyIncl (i : I) :
    (X.res (l i)).coind (r i) (hr i) ⟶ (X.coind φ hφ).res ψ :=
  pi.ι (fun i => (X.res (l i)).coind (r i) (hr i)) i ≫ (sq.iso hφ hr X).inv

theorem mackey_total [Fintype I] :
    ∑ i, mackeyProj hφ sq hr X i ≫ mackeyIncl hφ sq hr X i = 𝟙 _ := by
  simp only [mackeyProj, mackeyIncl, Category.assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc, ← Preadditive.sum_comp, pi.total]
  simp

lemma mackeyProj_shapiroH [∀ i, IsTopologicalGroup (E i)] (i : I) (j : ℤ) :
    (mackeyProj hφ sq hr X i).H j ≫ (shapiroH (r i) (hr i) (X.res (l i)) j).hom =
      shapiroAtH φ hφ ψ (l i) (r i) (t i) (sq.comm i) X j := by
  rw [shapiroH_hom, shapiroAtH, ← mapH_pre]
  congr 1
  refine hom_ext fun x => ?_
  change x.1 (t i * ψ 1) = x.1 (t i)
  rw [map_one, mul_one]

lemma mackeyIncl_unit (i) (x : X) :
    mackeyIncl hφ sq hr X i (coindUnit (r i) (hr i) (X.res (l i)) x) =
      (X.coind φ hφ).ρ (t i)⁻¹ (coindUnit φ hφ X x) := by
  let Y j := (X.res (l j)).coind (r j) (hr j)
  let z := (X.coind φ hφ).ρ (t i)⁻¹ (coindUnit φ hφ X x)
  have e : (sq.iso hφ hr X).hom z =
      pi.ι Y i (coindUnit (r i) (hr i) (X.res (l i)) x) := by
    funext j
    by_cases hj : i = j
    · subst j
      rw [pi.ι_apply]
      ext d
      change (coindUnit φ hφ X x).1 (t i * ψ d * (t i)⁻¹) = _
      by_cases hd : d ∈ (r i).range
      · obtain ⟨a, ha⟩ := hd
        rw [← show r i a = d from ha]
        have hw : φ (l i a) * t i = t i * ψ (r i a) := sq.comm i a
        rw [← hw, mul_inv_cancel_right, coindUnit_apply, coindUnit_apply]
        rfl
      · rw [coindUnit_apply_of_notMem (r i) _ _ _ _ hd]
        apply coindUnit_apply_of_notMem
        rintro ⟨h, hh⟩
        obtain ⟨a, _, ha⟩ := sq.lift h i d (eq_mul_inv_iff_mul_eq.mp hh)
        exact hd ⟨a, ha⟩
    · rw [pi.ι_apply_ne Y hj]
      ext d
      change (coindUnit φ hφ X x).1 (t j * ψ d * (t i)⁻¹) = 0
      apply coindUnit_apply_of_notMem
      rintro ⟨h, hh⟩
      exact hj (sq.disjoint h i j d (eq_mul_inv_iff_mul_eq.mp hh))
  rw [mackeyIncl, comp_apply, ← e]
  exact congrArg (·.hom z) (sq.iso hφ hr X).hom_inv_id

variable [CompactSpace G] [CompactSpace D] (M : CRep R G)

lemma mackeyIncl_trace (i : I) :
    mackeyIncl hφ sq hr (M.res φ) i ≫ (M.coindTrace φ hφ).res ψ =
      coindDesc (r i) (hr i) (translate φ ψ (l i) (r i) (t i) (sq.comm i) M).inv := by
  apply coind_desc_ext
  rw [coindUnit_desc]
  refine hom_ext fun x => ?_
  change M.coindTrace φ hφ
      (mackeyIncl hφ sq hr (M.res φ) i (coindUnit _ _ ((M.res φ).res (l i)) x)) =
    M.ρ (t i)⁻¹ x
  rw [mackeyIncl_unit, Hom.comm]
  exact congrArg _ (congrArg (·.hom x) (M.coindUnit_trace φ hφ))

variable [∀ i, IsTopologicalGroup (E i)] [Fintype I]

/-- The global trace on cohomology, restricted to D, is the sum over
double cosets of corestrictions. -/
lemma trace_mackey (j : ℤ) :
    ((M.coindTrace φ hφ).res ψ).H j =
      ∑ i, shapiroAtH φ hφ ψ (l i) (r i) (t i) (sq.comm i) (M.res φ) j ≫
        (translate φ ψ (l i) (r i) (t i) (sq.comm i) M).inv.H j ≫
        (M.res ψ).cores (r i) (hr i) j := by
  conv_lhs =>
    rw [← Category.id_comp ((M.coindTrace φ hφ).res ψ),
      ← mackey_total hφ sq hr, Preadditive.sum_comp, Hom.H_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, mackeyIncl_trace, Hom.H_comp, ← mackeyProj_shapiroH hφ sq hr,
    Category.assoc, shapiroH_desc]

/-- Double coset formula. -/
lemma cores_mackey [IsTopologicalGroup H] (j : ℤ) :
    M.cores φ hφ j ≫ M.restH ψ j =
      ∑ i, (M.res φ).restH (l i) j ≫
        (translate φ ψ (l i) (r i) (t i) (sq.comm i) M).inv.H j ≫
        (M.res ψ).cores (r i) (hr i) j := by
  rw [← cancel_epi (shapiroH φ hφ (M.res φ) j).hom, shapiroH_cores_assoc,
    ← restH_naturality, trace_mackey hφ sq hr, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restH_shapiroAtH_assoc]

end BSD.Common.CRep

/-! ## Auxiliary square formulas -/

namespace BSD.Common
open _root_.CategoryTheory CategoryTheory Topology

variable {G H D : Type} [Group G] [Group H] [Group D]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace D]
    (φ : H →ₜ* G) (ψ : D →ₜ* G)

variable {φ ψ} in
lemma IsCMackey.quotient
    {I : Type} {E : I → Type} [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)]
    {l : ∀ i, E i →ₜ* H} {r : ∀ i, E i →ₜ* D} {t : I → G}
    (sq : IsCMackey φ ψ l r t)
    {D' : Type} [Group D'] [TopologicalSpace D']
    {E' : I → Type} [∀ i, Group (E' i)] [∀ i, TopologicalSpace (E' i)]
    {ψ' : D' →ₜ* G} {l' : ∀ i, E' i →ₜ* H} {r' : ∀ i, E' i →ₜ* D'}
    (p : D → D') (q : ∀ i, E i → E' i)
    (hp : Function.Surjective p) (hq : ∀ i, Function.Surjective (q i))
    (cp : ∀ d, ψ' (p d) = ψ d)
    (cl : ∀ i e, l' i (q i e) = l i e)
    (cr : ∀ i e, r' i (q i e) = p (r i e)) :
    IsCMackey φ ψ' l' r' t where
  comm i e := by
    obtain ⟨a, rfl⟩ := hq i e
    change φ (l' i _) * t i = t i * ψ' (r' i _)
    rw [cl, cr, cp]
    exact sq.comm i a
  cover g := by
    obtain ⟨h, i, d, rfl⟩ := sq.cover g
    exact ⟨h, i, p d, congrArg _ (cp d).symm⟩
  disjoint h i j d he := by
    obtain ⟨d, rfl⟩ := hp d
    exact sq.disjoint h i j d (he.trans (congrArg _ (cp d)))
  lift h i d he := by
    obtain ⟨d, rfl⟩ := hp d
    obtain ⟨a, ha, hb⟩ := sq.lift h i d (he.trans (congrArg _ (cp d)))
    exact ⟨q i a, (cl i a).trans ha, (cr i a).trans (congrArg p hb)⟩

namespace CRep
variable {R E : Type} [CommRing R] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup G] [IsTopologicalGroup D] [IsTopologicalGroup E]
    (l : E →ₜ* H) (r : E →ₜ* D) (t : G)
    (w : ∀ e, φ (l e) * t = t * ψ (r e))

lemma shapiroAtH_pullback
    (hφ : IsOpenEmbedding φ) (hr : IsOpenEmbedding r)
    (hp : Function.Surjective ψ)
    (hl : ∀ h d, φ h * t = t * ψ d → ∃ e, l e = h ∧ r e = d)
    (X : CRep R H) (j : ℤ) :
    Function.Bijective (shapiroAtH φ hφ ψ l r t w X j) := by
  have sq : IsCMackey φ ψ (fun _ : Unit => l) (fun _ => r) (fun _ => t) := {
    comm := fun _ => w
    cover := by
      intro g
      obtain ⟨d, hd⟩ := hp (t⁻¹ * g)
      refine ⟨1, (), d, ?_⟩
      change g = φ 1 * t * ψ d
      rw [hd, map_one, one_mul, mul_inv_cancel_left]
    disjoint := by intros; rfl
    lift := fun h _ d => hl h d
  }
  have h := shapiroAtH_bijective hφ sq (fun _ => hr) X j
  exact ⟨fun _ _ e => h.1 (funext fun _ => e), fun y =>
    (h.2 (fun _ => y)).imp fun _ he => congrFun he ()⟩

include w in
lemma mapH_square [IsTopologicalGroup H]
    {M : CRep R G} {X : CRep R H} {Y : CRep R D} {Z : CRep R E}
    (f : M.res ψ ⟶ Y) (g : Y.res r ⟶ Z) (u : M.res φ ⟶ X) (v : X.res l ⟶ Z)
    (h : ∀ x, v (u (M.ρ t x)) = g (f x)) (j : ℤ) :
    mapH ψ f j ≫ mapH r g j = mapH φ u j ≫ mapH l v j := by
  rw [← mapH_comp, ← mapH_comp]
  exact mapH_conjugate _ _ t (fun e => (w e).symm) _ _ h j

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
