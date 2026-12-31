module

public import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.FRepMatrix

/-!
# Finite coefficients and effective group of admissible representations

Though coefficients of our representations can be arbitrary, matrix
coefficients already live in some finitely generated subfield. If coefficients
are algebraic over k this gives descent to a finite field extension.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Module Function Filter

variable {k E G A : Type} [Field k] [Field E] [Algebra k E]
    [Group G] {X : FRep E G}
    [CommRing A] [Nontrivial A] [Algebra k A] {σ : Representation k G A}

theorem Admissible.eventually_coeff (hx : X.Admissible σ) (h : PeriodAction σ)
    (x : X) (f : Dual E X) :
    ∀ᶠ s : Finset E in atTop, ∀ g, f (X.ρ g x) ∈ Submodule.span k (s : Set E) := by
  classical
  obtain ⟨t, ht⟩ := PeriodAux.exists_linear_one k A
  let L := f ∘ₗ (PT.rid k E X).toLinearMap ∘ₗ PT.map LinearMap.id t
  have hL x a : L (PT.tmul k E x a) = t a • f x := by
    change f (PT.rid k E X (PT.map LinearMap.id t (PT.tmul k E x a))) = _
    rw [PT.map_tmul]
    rw [PT.rid_tmul, map_smul, smul_eq_mul, ← Algebra.smul_def]
    rfl
  suffices ∀ v, ∀ᶠ s : Finset E in atTop,
      ∀ g, L (X.diag σ g v) ∈ Submodule.span k (s : Set E) by
    simpa only [diag_tmul, h.one, hL, ht, one_smul] using this (PT.tmul k E x 1)
  intro v
  induction v using hx.induction with
  | add _ _ ih ih' =>
    filter_upwards [ih, ih'] with s hs hs' g
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hs g) (hs' g)
  | period a v hv =>
    rw [mem_periods] at hv
    simp_rw [h.diag_rmul, hv]
    clear hv
    induction v using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' =>
      filter_upwards [ih, ih'] with s hs hs' g
      rw [map_add, map_add]
      exact Submodule.add_mem _ (hs g) (hs' g)
    | tmul y b =>
      filter_upwards [eventually_ge_atTop ({f y} : Finset E)] with s hs g
      rw [PT.rmul_tmul, hL]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hs (Finset.mem_singleton_self _)))

theorem Admissible.exists_descent [Algebra.IsAlgebraic k E]
    (hx : X.Admissible σ) (h : PeriodAction σ) :
    ∃ F : IntermediateField k E, FiniteDimensional k F ∧
      ∃ Y : FRep F G, (Y.baseChange E).Iso X := by
  classical
  let b := finBasis E X
  obtain ⟨s, hs⟩ := (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    hx.eventually_coeff h (b j) (b.coord i)).exists
  let F := IntermediateField.adjoin k (s : Set E)
  have hm : Submodule.span k (s : Set E) ≤ F.toSubmodule :=
    Submodule.span_le.mpr (IntermediateField.subset_adjoin k _)
  refine ⟨F, IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _), ?_⟩
  obtain ⟨Y, e⟩ := X.exists_map_iso_of_toMatrix b (algebraMap F E) (fun g i j => by
    change LinearMap.toMatrix b b (X.ρ g) i j ∈ _
    rw [LinearMap.toMatrix_apply]
    exact ⟨⟨_, hm (hs i j g)⟩, rfl⟩)
  exact ⟨Y, e⟩

theorem Admissible.action_eq (hx : X.Admissible σ) (h : PeriodAction σ)
    {g g' : G} (he : σ g = σ g') : X.ρ g = X.ρ g' := by
  have hd (v : PT k E X A) : X.diag σ g v = X.diag σ g' v := by
    induction v using hx.induction with
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
    | period _ _ hv => rw [h.diag_rmul, h.diag_rmul, hv g, hv g', he]
  refine LinearMap.ext fun x => ?_
  specialize hd (PT.tmul k E x 1)
  rw [diag_tmul, diag_tmul, h.one, h.one] at hd
  have : PT.tmul k E (X.ρ g x - X.ρ g' x) (1 : A) = 0 := by
    rw [map_sub, LinearMap.sub_apply, hd, sub_self]
  rw [PT.tmul_eq_zero] at this
  exact sub_eq_zero.mp (this.resolve_right one_ne_zero)

theorem Admissible.factor (hx : X.Admissible σ) (h : PeriodAction σ)
    {H : Type} [Group H] (i : G →* H) (hi : Surjective i)
    (he : ∀ g g', i g = i g' → σ g = σ g') :
    ∃ Y : FRep E H, Y.comp i = X := by
  choose s hs using hi
  let ρ : Representation E H X :=
    { toFun := fun g => X.ρ (s g)
      map_one' := by
        rw [← map_one X.ρ]
        exact hx.action_eq h (he _ _ (by rw [hs, map_one]))
      map_mul' := fun g g' => by
        rw [← map_mul]
        exact hx.action_eq h (he _ _ (by rw [hs, map_mul, hs, hs])) }
  have heq : ρ.comp i = X.ρ :=
    MonoidHom.ext fun g => hx.action_eq h (he (s (i g)) g (hs _))
  exact ⟨⟨X, ρ⟩, congrArg (FRep.mk X) heq⟩

end OAI.NumberTheory.Langlands.FRep
