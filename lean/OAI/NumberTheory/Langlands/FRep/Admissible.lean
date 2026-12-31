module

public import OAI.NumberTheory.Langlands.FRep.Action
public import OAI.NumberTheory.Langlands.PT.TensorBasic

/-!
# Maps on period tensors and elementary admissibility
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct
open Function

variable {k E G : Type} [Field k] [Field E] [Algebra k E] [Group G]
  {X Y Z : FRep E G}
  {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {σ : Representation k G A} {τ : Representation k G B}

/-- Functoriality in both arguments of the period tensor. -/
theorem diag_map (f : X.Hom Y) (e : A →ₗ[k] B) (g : G)
    (he : ∀ a, e (σ g a) = τ g (e a)) (x : PT k E X A) :
    Y.diag τ g (PT.map f.toLinearMap e x) =
      PT.map f.toLinearMap e (X.diag σ g x) := by
  have he' : e.comp (σ g) = (τ g).comp e := LinearMap.ext he
  rw [diag_apply, diag_apply, PT.map_map, PT.map_map, he', f.isIntertwining']

theorem map_mem_periods (f : X.Hom Y) (e : A →ₗ[k] B)
    (he : ∀ g a, e (σ g a) = τ g (e a)) {x : PT k E X A} (hx : x ∈ X.periods σ) :
    PT.map f.toLinearMap e x ∈ Y.periods τ := by
  intro g
  rw [diag_map _ _ _ (he g), hx g]

theorem map_mem_periods_iff (f : X.Hom Y) (e : A →ₗ[k] B)
    (he : ∀ g a, e (σ g a) = τ g (e a)) (hf : Injective f) (hei : Injective e)
    {x : PT k E X A} :
    PT.map f.toLinearMap e x ∈ Y.periods τ ↔ x ∈ X.periods σ := by
  refine ⟨fun h g => ?_, map_mem_periods _ _ he⟩
  apply PT.map_injective (f := f.toLinearMap) hf hei
  rw [← diag_map _ _ _ (he g), h g]

theorem diag_map_left (f : X.Hom Y) (g : G) (x : PT k E X A) :
    Y.diag σ g (PT.map f.toLinearMap LinearMap.id x) =
      PT.map f.toLinearMap LinearMap.id (X.diag σ g x) :=
  diag_map (σ := σ) (τ := σ) f LinearMap.id g (fun _ => rfl) x

theorem map_left_mem_periods (f : X.Hom Y) {x : PT k E X A} (hx : x ∈ X.periods σ) :
    PT.map f.toLinearMap LinearMap.id x ∈ Y.periods σ :=
  map_mem_periods (τ := σ) f LinearMap.id (fun _ _ => rfl) hx

theorem map_left_mem_periods_iff (f : X.Hom Y) (hf : Injective f) {x : PT k E X A} :
    PT.map f.toLinearMap LinearMap.id x ∈ Y.periods σ ↔ x ∈ X.periods σ :=
  map_mem_periods_iff (τ := σ) (σ := σ) f LinearMap.id (fun _ _ => rfl) hf injective_id

theorem diag_map_right (e : A →ₗ[k] B) (g : G)
    (he : ∀ a, e (σ g a) = τ g (e a)) (x : PT k E X A) :
    X.diag τ g (PT.map LinearMap.id e x) =
      PT.map LinearMap.id e (X.diag σ g x) :=
  diag_map (X := X) (Y := X) (.id _) _ _ he x

theorem map_right_mem_periods (e : A →ₗ[k] B)
    (he : ∀ g a, e (σ g a) = τ g (e a)) {x : PT k E X A} (hx : x ∈ X.periods σ) :
    PT.map LinearMap.id e x ∈ X.periods τ :=
  map_mem_periods (X := X) (Y := X) (.id _) _ he hx

theorem map_right_mem_periods_iff (e : A →ₗ[k] B)
    (he : ∀ g a, e (σ g a) = τ g (e a)) (hei : Injective e) {x : PT k E X A} :
    PT.map LinearMap.id e x ∈ X.periods τ ↔ x ∈ X.periods σ :=
  map_mem_periods_iff (X := X) (Y := X) (.id _) _ he injective_id hei

variable (σ)

/-- Induced map on periods. -/
def periodsMap (f : X.Hom Y) : X.periods σ →ₗ[E] Y.periods σ :=
  (PT.map f.toLinearMap LinearMap.id).restrict (fun _ => map_left_mem_periods f)

@[simp] theorem periodsMap_coe (f : X.Hom Y) (x : X.periods σ) :
    (periodsMap σ f x : PT k E Y A) = PT.map f.toLinearMap LinearMap.id x := rfl

theorem periodsMap_injective (f : X.Hom Y) (hf : Injective f) :
    Injective (periodsMap σ f) := by
  intro x y hxy
  have := congrArg Subtype.val hxy
  rw [periodsMap_coe, periodsMap_coe] at this
  exact Subtype.ext (PT.map_injective (f := f.toLinearMap) hf injective_id this)

theorem periodsMap_exact (f : X.Hom Y) (g : Y.Hom Z)
    (hf : Injective f) (h : Exact f g) :
    Exact (periodsMap σ f) (periodsMap σ g) := by
  intro y
  rw [Subtype.ext_iff, periodsMap_coe, ZeroMemClass.coe_zero,
    PT.exact_left k A (f := f.toLinearMap) (g := g.toLinearMap) h]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    rw [← map_left_mem_periods_iff f hf, hx]; exact y.prop
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

end OAI.NumberTheory.Langlands.FRep

/-! ## Admissibility -/

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct
open Function

variable {k E G : Type} [Field k] [Field E] [Algebra k E] [Group G]
  {X Y Z : FRep E G}
  {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {σ : Representation k G A} {τ : Representation k G B}

/-- The span of the periods. -/
def periodSpan (X : FRep E G) (σ : Representation k G A) :
    Submodule (E ⊗[k] A) (PT k E X A) :=
  Submodule.span _ (X.periods σ : Set _)

theorem mem_periodSpan {x : PT k E X A} (hx : x ∈ X.periods σ) :
    x ∈ X.periodSpan σ :=
  Submodule.subset_span hx

theorem admissible_iff : X.Admissible σ ↔ ∀ x, x ∈ X.periodSpan σ :=
  Submodule.eq_top_iff'

theorem periodSpan_rmul (a : A) {x : PT k E X A} (hx : x ∈ X.periodSpan σ) :
    PT.rmul k E X a x ∈ X.periodSpan σ := by
  rw [← PT.one_tmul_smul]
  exact (X.periodSpan σ).smul_mem _ hx

@[elab_as_elim] theorem periodSpan_induction {motive : PT k E X A → Prop} (x : PT k E X A)
    (hx : x ∈ X.periodSpan σ)
    (period : ∀ a y, y ∈ X.periods σ → motive (PT.rmul k E X a y))
    (add : ∀ y z, motive y → motive z → motive (y + z)) : motive x := by
  have zero : motive 0 := by
    simpa only [map_zero] using period 0 0 (X.periods σ).zero_mem
  suffices ∀ r : E ⊗[k] A, motive (r • x) by simpa only [one_smul] using this 1
  unfold periodSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    intro r
    induction r using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [add_smul]; exact add _ _ ih ih'
    | tmul => rw [PT.tmul_smul, ← map_smul]; exact period _ _ ((X.periods σ).smul_mem _ hy)
  | zero => intro; rw [smul_zero]; exact zero
  | add _ _ _ _ ih ih' => intro; rw [smul_add]; exact add _ _ (ih _) (ih' _)
  | smul _ _ _ ih => intro; rw [← mul_smul]; exact ih _

/-- The right A-span suffices in the definition of admissibility. -/
@[elab_as_elim] theorem Admissible.induction (h : X.Admissible σ) (x : PT k E X A)
    {motive : PT k E X A → Prop}
    (period : ∀ a y, y ∈ X.periods σ → motive (PT.rmul k E X a y))
    (add : ∀ y z, motive y → motive z → motive (y + z)) : motive x :=
  periodSpan_induction x (admissible_iff.mp h x) period add

theorem admissible_of_tmul_one (h : ∀ x : X, PT.tmul k E x 1 ∈ X.periodSpan σ) :
    X.Admissible σ := by
  apply admissible_iff.mpr
  intro x
  induction x using PT.induction_on with
  | zero => exact (X.periodSpan σ).zero_mem
  | add _ _ ih ih' => exact (X.periodSpan σ).add_mem ih ih'
  | tmul x a =>
    simpa only [PT.rmul_tmul, mul_one] using periodSpan_rmul a (h x)

theorem map_left_mem_periodSpan (f : X.Hom Y) {x : PT k E X A} (hx : x ∈ X.periodSpan σ) :
    PT.map f.toLinearMap LinearMap.id x ∈ Y.periodSpan σ := by
  rw [PT.map_id_right_apply]
  apply (show X.periodSpan σ ≤
    Submodule.comap (f.toLinearMap.baseChange (E ⊗[k] A)) (Y.periodSpan σ) from ?_) hx
  apply Submodule.span_le.mpr
  intro y hy
  rw [SetLike.mem_coe, Submodule.mem_comap, ← PT.map_id_right_apply]
  exact mem_periodSpan (map_left_mem_periods f hy)

theorem Admissible.of_surjective (h : X.Admissible σ) (f : X.Hom Y)
    (hf : Surjective f) : Y.Admissible σ := by
  apply admissible_of_tmul_one
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact map_left_mem_periodSpan f (admissible_iff.mp h (PT.tmul k E x 1))

theorem Admissible.map_period (h : X.Admissible σ) (e : A →ₐ[k] B)
    (he : ∀ g a, e (σ g a) = τ g (e a)) : X.Admissible τ := by
  have H (z : PT k E X A) :
      PT.map LinearMap.id e.toLinearMap z ∈ X.periodSpan τ := by
    induction z using h.induction with
    | period _ _ hy =>
      rw [PT.map_rmul]
      exact periodSpan_rmul _ (mem_periodSpan (map_right_mem_periods e.toLinearMap he hy))
    | add _ _ ih ih' => rw [map_add]; exact (X.periodSpan τ).add_mem ih ih'
  exact admissible_of_tmul_one fun x => by
    simpa only [PT.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]
      using H (PT.tmul k E x 1)

theorem Admissible.iso (h : X.Admissible σ) (e : X.Iso Y) : Y.Admissible σ := by
  obtain ⟨e⟩ := e
  exact h.of_surjective e.toIntertwiningMap e.toLinearEquiv.surjective

theorem Iso.admissible_iff (e : X.Iso Y) : X.Admissible σ ↔ Y.Admissible σ :=
  ⟨(·.iso e), (·.iso e.symm)⟩

variable {H : Type} [Group H]

theorem Admissible.comp (h : X.Admissible σ) (j : H →* G) :
    (X.comp j).Admissible (σ.comp j) := by
  have hsub : X.periods σ ≤ (X.comp j).periods (σ.comp j) :=
    fun _ hx g => hx (j g)
  exact top_unique (le_trans h.symm.le (Submodule.span_mono hsub))

theorem admissible_comp_iff (j : H →* G) (hj : Surjective j) :
    (X.comp j).Admissible (σ.comp j) ↔ X.Admissible σ := by
  refine ⟨fun h => top_unique (le_trans h.symm.le (Submodule.span_mono ?_)), (·.comp j)⟩
  intro x hx g
  obtain ⟨g, rfl⟩ := hj g
  exact hx g

theorem admissible_of_trivial (hρ : ∀ g x, X.ρ g x = x) (hσ : ∀ g, σ g 1 = 1) :
    X.Admissible σ :=
  admissible_of_tmul_one fun x => mem_periodSpan fun g => by rw [diag_tmul, hρ, hσ]

theorem Frame.admissible {ι : Type} (b : X.Frame σ ι) : X.Admissible σ :=
  top_unique (le_trans b.val.span_eq.symm.le
    (Submodule.span_mono (Set.range_subset_iff.mpr b.prop)))

/-- Extension criterion, phrased using the span of liftable periods. -/
theorem admissible_of_span_lift (i : X.Hom Y) (p : Y.Hom Z)
    (he : Exact i p) (hX : X.Admissible σ)
    (hl : ∀ z : PT k E Z A, ∃ y ∈ Y.periodSpan σ, PT.map p.toLinearMap LinearMap.id y = z) :
    Y.Admissible σ := by
  apply admissible_iff.mpr
  intro y
  obtain ⟨y', hy', hp⟩ := hl (PT.map p.toLinearMap LinearMap.id y)
  obtain ⟨x, hx⟩ := (PT.exact_left k A (f := i.toLinearMap) (g := p.toLinearMap) he
    (y - y')).mp (by rw [map_sub, hp, sub_self])
  rw [← sub_add_cancel y y', ← hx]
  exact (Y.periodSpan σ).add_mem
    (map_left_mem_periodSpan i (admissible_iff.mp hX _)) hy'

theorem admissible_of_periods_lift (i : X.Hom Y) (p : Y.Hom Z)
    (he : Exact i p) (hX : X.Admissible σ) (hZ : Z.Admissible σ)
    (hl : Surjective (periodsMap σ p)) : Y.Admissible σ := by
  apply admissible_of_span_lift i p he hX
  intro z
  simp only [PT.map_id_right_apply]
  have : Z.periodSpan σ ≤ Submodule.map (p.toLinearMap.baseChange _) (Y.periodSpan σ) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨y, hy⟩ := hl ⟨z, hz⟩
    refine ⟨y, mem_periodSpan y.prop, ?_⟩
    rw [← PT.map_id_right_apply]
    exact congrArg Subtype.val hy
  exact this (admissible_iff.mp hZ z)

theorem admissible_of_period_lift (i : X.Hom Y) (p : Y.Hom Z)
    (he : Exact i p) (hX : X.Admissible σ) (z₀ : Z) (hz₀ : ∀ z : Z, ∃ e : E, e • z₀ = z)
    (hl : ∃ y ∈ Y.periods σ, PT.map p.toLinearMap LinearMap.id y = PT.tmul k E z₀ 1) :
    Y.Admissible σ := by
  apply admissible_of_span_lift i p he hX
  intro z
  induction z using PT.induction_on with
  | zero => exact ⟨0, (Y.periodSpan σ).zero_mem, map_zero _⟩
  | tmul z a =>
    obtain ⟨e, rfl⟩ := hz₀ z
    obtain ⟨y, hy, hp⟩ := hl
    refine ⟨(e ⊗ₜ[k] a) • y, (Y.periodSpan σ).smul_mem _ (mem_periodSpan hy), ?_⟩
    rw [PT.map_id_right_smul, hp, PT.smul_tmul, mul_one]
  | add _ _ ih ih' =>
    obtain ⟨y, hy, rfl⟩ := ih
    obtain ⟨y', hy', rfl⟩ := ih'
    exact ⟨y + y', (Y.periodSpan σ).add_mem hy hy', map_add _ _ _⟩

end OAI.NumberTheory.Langlands.FRep
