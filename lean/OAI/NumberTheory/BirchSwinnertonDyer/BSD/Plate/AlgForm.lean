module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeBasic

/-!
# Forms over algebraic numbers and semilinear descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Module Function

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {N : Type} [AddCommGroup N] [Module ℂ N]
  {D : Submodule alg M} {E : Submodule alg N}
  {p : Submodule ℂ M}
  {ι : Type}

@[elab_as_elim]
theorem DefinedOver.induction (h : DefinedOver D p)
    {motive : (x : M) → x ∈ p → Prop} {x : M} (hx : x ∈ p)
    (d : ∀ x ∈ D, ∀ h, motive x h)
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x+y) (p.add_mem hx hy))
    (smul : ∀ (a : ℂ) x hx, motive x hx → motive (a • x) (p.smul_mem a hx)) :
    motive x hx := by
  exact Submodule.span_induction (p := fun x hx => motive x (h.le hx))
    (fun x hx => d x hx.1 hx.2) (d _ D.zero_mem p.zero_mem)
    (fun _ _ hx hy => add _ _ (h.le hx) (h.le hy))
    (fun _ _ hx => smul _ _ (h.le hx)) (h.ge hx)

namespace IsAlgForm

theorem defined_top (h : IsAlgForm D) : DefinedOver D ⊤ := by
  simpa [DefinedOver] using h.span

@[elab_as_elim]
theorem induction (h : IsAlgForm D)
    {motive : M → Prop} (x : M)
    (d : ∀ x ∈ D, motive x)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (a : ℂ) x, motive x → motive (a • x)) :
    motive x :=
  h.defined_top.induction (motive := fun x _ => motive x) Submodule.mem_top
    (fun x hx _ => d x hx) (fun x y _ _ => add x y) (fun a x _ => smul a x)

theorem act_of_mem (h : IsAlgForm D) (σ : AlgAut) {x : M} (hx : x ∈ D) :
    h.act σ x = x := (h.descends σ).choose_spec x hx

theorem exists_basis (h : IsAlgForm D) :
    ∃ (ι : Type) (b : Basis ι ℂ M), ∀ i, b i ∈ D := by
  obtain ⟨s,hs,hs',li⟩ := exists_linearIndependent ℂ (D : Set M)
  refine ⟨s,Basis.mk li (by rw [Subtype.range_val, hs', h.span]), ?_⟩
  simp only [Basis.coe_mk]
  exact fun i => hs i.2

theorem repr_act (h : IsAlgForm D) (σ : AlgAut)
    (b : Basis ι ℂ M) (hb : ∀ i, b i ∈ D) (x : M) (i : ι) :
    b.repr (h.act σ x) i = σ (b.repr x i) := by
  classical
  have hx : x ∈ Submodule.span ℂ (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    simp [h.act_of_mem σ (hb j), Finsupp.single_apply]
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx, hy]
  | smul _ _ _ hx => simp [map_smulₛₗ, hx]

theorem repr_mem (h : IsAlgForm D) (b : Basis ι ℂ M) (hb : ∀ i, b i ∈ D)
    {x : M} (hx : x ∈ D) (i : ι) : b.repr x i ∈ alg := by
  rw [alg_fixed]
  intro σ
  rw [← h.repr_act σ b hb, h.act_of_mem σ hx]

theorem eq_span (h : IsAlgForm D) (b : Basis ι ℂ M) (hb : ∀ i, b i ∈ D) :
    D = Submodule.span alg (Set.range b) := by
  apply le_antisymm
  · intro x hx
    rw [← b.linearCombination_repr x]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ (⟨_, h.repr_mem b hb hx i⟩ : alg)
      (Submodule.subset_span (Set.mem_range_self _))
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hb i

theorem mem_iff (h : IsAlgForm D) {x : M} :
    x ∈ D ↔ ∀ σ, h.act σ x = x := by
  refine ⟨fun hx σ => h.act_of_mem σ hx, fun hx => ?_⟩
  obtain ⟨ι,b,hb⟩ := h.exists_basis
  rw [← b.linearCombination_repr x]
  apply Submodule.sum_mem
  intro i _
  have ha : b.repr x i ∈ alg := by
    rw [alg_fixed]
    intro σ
    rw [← h.repr_act σ b hb, hx σ]
  exact D.smul_mem (⟨_,ha⟩ : alg) (hb i)

@[simp] theorem act_one (h : IsAlgForm D) (x : M) : h.act 1 x = x := by
  induction x using h.induction with
  | d _ hx => exact h.act_of_mem _ hx
  | add _ _ hx hy => rw [map_add, hx, hy]
  | smul _ _ hx => rw [map_smulₛₗ, hx]; rfl

theorem act_mul (h : IsAlgForm D) (σ τ : AlgAut) (x : M) :
    h.act (σ*τ) x = h.act σ (h.act τ x) := by
  induction x using h.induction with
  | d x hx => simp [h.act_of_mem _ hx]
  | add _ _ hx hy => simp [hx, hy]
  | smul _ _ hx => simp [map_smulₛₗ, hx]

theorem maps_iff (h : IsAlgForm D) (h' : IsAlgForm E) (f : M →ₗ[ℂ] N) :
    (∀ ⦃x⦄, x ∈ D → f x ∈ E) ↔
      ∀ σ x, f (h.act σ x) = h'.act σ (f x) := by
  constructor
  · intro hf σ x
    induction x using h.induction with
    | d _ hx => rw [h.act_of_mem σ hx, h'.act_of_mem σ (hf hx)]
    | add _ _ hx hy => simp [hx, hy]
    | smul _ _ hx => simp [map_smulₛₗ, hx]
  · intro hf x hx
    rw [h'.mem_iff]
    intro σ
    rw [← hf, h.act_of_mem σ hx]

end IsAlgForm

theorem alg_smul {σ : AlgAut} (f : M →ₛₗ[σ.ring] N) (a : alg) (x : M) :
    f (a • x) = a • f x := by
  change f ((algebraMap alg ℂ a) • x) = _
  rw [map_smulₛₗ, AlgAut.ring_apply, σ.commutes]
  rfl

namespace IsAlgForm

theorem basis (b : Basis ι ℂ M) : IsAlgForm (Submodule.span alg (Set.range b)) := by
  constructor
  · apply top_unique
    rw [← b.span_eq]
    exact Submodule.span_mono Submodule.subset_span
  · intro σ
    let f : ℂ →ₛₗ[σ.ring] ℂ :=
      { σ.ring with map_smul' := fun a x => map_mul σ.ring a x }
    let g : M →ₛₗ[σ.ring] M := b.repr.symm.toLinearMap ∘ₛₗ
      (Finsupp.mapRange.linearMap f) ∘ₛₗ b.repr.toLinearMap
    refine ⟨g, fun x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      have f1 : f 1 = 1 := map_one σ.ring
      simp [g, f1]
    | zero => rw [map_zero]
    | add _ _ _ _ hx hy => rw [map_add,hx,hy]
    | smul _ _ _ hx => rw [alg_smul,hx]

theorem eq_of_le_span (h : IsAlgForm D) {E : Submodule alg M} (le : E ≤ D)
    (span : Submodule.span ℂ (E : Set M) = ⊤) : E = D := by
  have h' : IsAlgForm E := ⟨span, fun σ => ⟨h.act σ, fun _ hx => h.act_of_mem σ (le hx)⟩⟩
  obtain ⟨ι,b,hb⟩ := h'.exists_basis
  exact (h'.eq_span b hb).trans (h.eq_span b (fun i => le (hb i))).symm

theorem act_mem (h : IsAlgForm D) (hp : DefinedOver D p)
    (σ : AlgAut) {x} (hx : x ∈ p) : h.act σ x ∈ p := by
  induction x, hx using hp.induction with
  | d x hx xp => rwa [h.act_of_mem σ hx]
  | add _ _ _ _ hx hy => rw [map_add]; exact p.add_mem hx hy
  | smul _ _ _ hx => rw [map_smulₛₗ]; exact p.smul_mem _ hx

private theorem map_span (h : IsAlgForm D) (f : M →ₗ[ℂ] N) :
    Submodule.span ℂ (D.map (f.restrictScalars alg) : Set N) = f.range := by
  rw [LinearMap.range_eq_map, ←h.span, Submodule.map_span]
  rfl

private theorem map_any (h : IsAlgForm D) (f : M →ₗ[ℂ] N) (surj : Surjective f)
    (hk : ∀ σ x, f x = 0 → f (h.act σ x) = 0) :
    IsAlgForm (D.map (f.restrictScalars alg)) where
  span := (h.map_span f).trans (LinearMap.range_eq_top.mpr surj)
  descends σ := by
    obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
    refine ⟨f ∘ₛₗ h.act σ ∘ₛₗ g, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change f (h.act σ (g (f x))) = f x
    have h0 : f (g (f x) - x) = 0 :=
      (map_sub ..).trans (sub_eq_zero.mpr (DFunLike.congr_fun hg _))
    simpa only [map_sub, h.act_of_mem σ hx, sub_eq_zero] using hk σ _ h0

theorem map (h : IsAlgForm D) (f : M →ₗ[ℂ] N) (surj : Surjective f)
    (hk : DefinedOver D f.ker) :
    IsAlgForm (D.map (f.restrictScalars alg)) :=
  h.map_any f surj fun σ _ hx =>
    LinearMap.mem_ker.mp (h.act_mem hk σ (LinearMap.mem_ker.mpr hx))

theorem comap (h : IsAlgForm D) (f : N →ₗ[ℂ] M) (inj : Injective f)
    (hr : DefinedOver D f.range) :
    IsAlgForm (D.comap (f.restrictScalars alg)) := by
  constructor
  · apply Submodule.map_injective_of_injective inj
    rw [Submodule.map_span, ← LinearMap.range_eq_map, ← hr]
    apply congrArg (Submodule.span ℂ)
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,_,rfl⟩
    · rintro ⟨hx,x,rfl⟩
      exact ⟨_,hx,rfl⟩
  · intro σ
    refine ⟨f.leftInverse ∘ₛₗ h.act σ ∘ₛₗ f, ?_⟩
    intro x hx
    change f.leftInverse (h.act σ (f x)) = x
    rw [h.act_of_mem σ (show f x ∈ D from hx)]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) x

theorem surjective (h : IsAlgForm D) (h' : IsAlgForm E)
    (f : M →ₗ[ℂ] N) (hf : ∀ ⦃x⦄, x ∈ D → f x ∈ E) (surj : Surjective f) :
    D.map (f.restrictScalars alg) = E :=
  h'.eq_of_le_span
    (Submodule.map_le_iff_le_comap.mpr (fun _ hx => hf hx))
    ((h.map_span f).trans (LinearMap.range_eq_top.mpr surj))

theorem splitting (h : IsAlgForm D) (h' : IsAlgForm E)
    (f : M →ₗ[ℂ] N) (hf : ∀ ⦃x⦄, x ∈ D → f x ∈ E) (surj : Surjective f) :
    ∃ g : N →ₗ[ℂ] M, (∀ ⦃y⦄, y ∈ E → g y ∈ D) ∧ RightInverse g f := by
  obtain ⟨ι,b,hb⟩ := h'.exists_basis
  have hm := h.surjective h' f hf surj
  choose g hg hg' using fun i => hm.ge (hb i)
  change ∀ i, f (g i) = _ at hg'
  refine ⟨b.constr ℂ g, ?_, ?_⟩
  · suffices E ≤ D.comap ((b.constr ℂ g).restrictScalars alg) from fun _ hx => this hx
    rw [h'.eq_span b hb, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change (b.constr ℂ g) _ ∈ D
    rw [b.constr_basis]
    exact hg i
  · have : f ∘ₗ b.constr ℂ g = LinearMap.id := b.ext (by simp [hg'])
    exact DFunLike.congr_fun this

theorem defined_iff (h : IsAlgForm D) :
    DefinedOver D p ↔ ∀ σ, ∀ ⦃x⦄, x ∈ p → h.act σ x ∈ p := by
  refine ⟨fun hp => h.act_mem hp, fun hp => ?_⟩
  have hm := h.map_any p.mkQ p.mkQ_surjective (fun σ x => by
    simpa using (@hp σ x))
  obtain ⟨g,hg,hg'⟩ := h.splitting hm p.mkQ (fun _ hx => ⟨_,hx,rfl⟩) p.mkQ_surjective
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ hx => hx.2)
  · intro x hx
    let f := LinearMap.id - g ∘ₗ p.mkQ
    have he : f x = x := by
      have hx0 : p.mkQ x = 0 := by simpa
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hx0, map_zero, sub_zero]
    rw [←he]
    clear he hx
    induction x using h.induction with
    | d x hx =>
      apply Submodule.subset_span
      refine ⟨D.sub_mem hx (hg ⟨_,hx,rfl⟩), ?_⟩
      have : p.mkQ (f x) = 0 := by rw [show f x = x - g (p.mkQ x) from rfl, map_sub,hg', sub_self]
      simpa using this
    | add => rw [map_add]; apply Submodule.add_mem <;> assumption
    | smul => rw [map_smul]; apply Submodule.smul_mem; assumption

theorem defined_map (h : IsAlgForm D) (h' : IsAlgForm E)
    (f : M →ₗ[ℂ] N) (hf : ∀ ⦃x⦄, x ∈ D → f x ∈ E) (hp : DefinedOver D p) :
    DefinedOver E (p.map f) := by
  rw [h'.defined_iff]
  rintro σ _ ⟨x,hx,rfl⟩
  exact ⟨_, h.act_mem hp σ hx, (h.maps_iff h' f).mp hf σ x⟩

theorem defined_comap (h : IsAlgForm D) (h' : IsAlgForm E)
    (f : M →ₗ[ℂ] N) (hf : ∀ ⦃x⦄, x ∈ D → f x ∈ E)
    {q : Submodule ℂ N} (hq : DefinedOver E q) :
    DefinedOver D (q.comap f) := by
  rw [h.defined_iff]
  intro σ x hx
  rw [Submodule.mem_comap, (h.maps_iff h' f).mp hf]
  exact h'.act_mem hq σ hx

theorem defined_range (h : IsAlgForm D) (h' : IsAlgForm E)
    (f : M →ₗ[ℂ] N) (hf : ∀ ⦃x⦄, x ∈ D → f x ∈ E) :
    DefinedOver E f.range := by
  rw [LinearMap.range_eq_map]
  exact h.defined_map h' f hf h.defined_top

theorem lift (h : IsAlgForm D) (h' : IsAlgForm E)
    (f : M →ₗ[ℂ] N) (hf : ∀ ⦃x⦄, x ∈ D → f x ∈ E) {y} (hy : y ∈ E) (hr : y ∈ f.range) :
    ∃ x ∈ D, f x = y := by
  have hs := h'.comap f.range.subtype f.range.subtype_injective (by
    rw [Submodule.range_subtype]
    exact h.defined_range h' f hf)
  have e := h.surjective hs f.rangeRestrict (fun _ hx => hf hx)
    (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨x,hx,he⟩ := e.ge (show (⟨y,hr⟩ : f.range) ∈ _ from hy)
  exact ⟨x,hx,congrArg Subtype.val he⟩

theorem comap_equiv (h : IsAlgForm D) (e : N ≃ₗ[ℂ] M) :
    IsAlgForm (D.comap (e.toLinearMap.restrictScalars alg)) :=
  h.comap e.toLinearMap e.injective
    ((LinearMap.range_eq_top.mpr e.surjective).symm ▸ h.defined_top)

end IsAlgForm

theorem definedOver_bot : DefinedOver D ⊥ := by
  exact bot_unique (Submodule.span_le.mpr fun _ hx => hx.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
