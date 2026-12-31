module

public import OAI.NumberTheory.Langlands.FRep.Algebraic.Representation
public import OAI.NumberTheory.Langlands.LAG.GL
public import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Algebraic representations: operations and dense restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open LAG Module

variable {k : Type} [Field k] {G : Type*} [Group G] {X Y : FRep k G}

variable (k) in
/-- Tautological representation of the general linear group. -/
@[instance_reducible]
def taut (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    FRep k (Module.End k V)ˣ :=
  of (Units.coeHom _)

section Continuous

variable [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G]

lemma IsContinuous.continuous_asGroupHom
    [TopologicalSpace (Module.End k X)] [CompatibleTopology k (Module.End k X)]
    [ContinuousInv G] (hx : X.IsContinuous) :
    Continuous X.ρ.asGroupHom :=
  have h : Continuous X.ρ := continuous_linearMap hx
  Units.continuous_iff.mpr ⟨h, h.comp continuous_inv⟩

end Continuous

variable [Coord k G]

lemma algebraic_iff : X.Algebraic ↔ Regular k X.ρ :=
  regular_linearMap_iff.symm

lemma Algebraic.regular (h : X.Algebraic) : Regular k X.ρ :=
  algebraic_iff.mp h

lemma algebraic_iff_asGroupHom [RegularGroup k G] :
    X.Algebraic ↔ Regular k X.ρ.asGroupHom :=
  algebraic_iff.trans (regular_units_hom_iff (k := k) X.ρ.asGroupHom).symm

lemma algebraic_taut (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    (taut k V).Algebraic :=
  algebraic_iff.mpr regular_id.units_val

lemma Algebraic.regular_char (h : X.Algebraic) : Regular k X.char :=
  h.regular.linear (LinearMap.trace k X)

-- Several proofs adapted from our FRep.IsContinuous API.

theorem Algebraic.of_injective (h : Y.Algebraic)
    (i : X.Hom Y) (hi : Function.Injective i) : X.Algebraic := by
  obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  intro x f
  apply (h (i x) (f.comp p)).congr
  intro g
  rw [← i.isIntertwining _ _ g x]
  exact congrArg f (LinearMap.congr_fun hp _)

theorem Algebraic.of_surjective (h : X.Algebraic)
    (i : X.Hom Y) (hi : Function.Surjective i) : Y.Algebraic := by
  intro y f
  obtain ⟨x, rfl⟩ := hi y
  apply (h x (f.comp i.toLinearMap)).congr
  exact fun g ↦ congrArg f (i.isIntertwining _ _ g x)

theorem Iso.algebraic_iff (e : X.Iso Y) : X.Algebraic ↔ Y.Algebraic := by
  obtain ⟨e⟩ := e
  exact ⟨fun h ↦ h.of_surjective e.toIntertwiningMap e.surjective,
    fun h ↦ h.of_injective e.toIntertwiningMap e.injective⟩

theorem Algebraic.of_embeds (h : Y.Algebraic) (i : X.Embeds Y) : X.Algebraic := by
  obtain ⟨i, hi⟩ := i
  exact h.of_injective i hi

theorem Algebraic.sub (h : X.Algebraic) (S : X.Subrep) : (X.sub S).Algebraic :=
  h.of_injective ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩ Subtype.val_injective

theorem Algebraic.quot (h : X.Algebraic) (S : X.Subrep) : (X.quot S).Algebraic :=
  h.of_surjective ⟨S.toSubmodule.mkQ, fun _ ↦ rfl⟩ S.toSubmodule.mkQ_surjective

theorem Algebraic.of_subquotient (h : Y.Algebraic) (sq : X.IsSubquotient Y) :
    X.Algebraic := by
  obtain ⟨S, f, hf⟩ := sq
  exact (h.sub S).of_surjective f hf

theorem Algebraic.comp (h : X.Algebraic)
    {H : Type*} [Group H] [Coord k H] (f : H →* G) (hf : Regular k f) :
    (X.comp f).Algebraic :=
  fun x g ↦ (h x g).comp hf

@[simp]
theorem algebraic_trivial (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W] :
    (trivial k G W).Algebraic :=
  fun x f ↦ regular_const (y := f x)

@[simp]
theorem algebraic_zero : (0 : FRep k G).Algebraic := algebraic_trivial _

@[simp]
theorem algebraic_one : (1 : FRep k G).Algebraic := algebraic_trivial _

theorem Algebraic.twist (h : X.Algebraic)
    (χ : G →* k) (hχ : Regular k χ) : (X.twist χ).Algebraic := by
  intro x f
  refine (hχ.smul (h x f)).congr ?_
  exact fun g ↦ (f.map_smul (χ g) (X.ρ g x)).symm

@[simp]
theorem algebraic_line_iff (χ : G →* k) :
    (line χ).Algebraic ↔ Regular k χ := by
  refine ⟨fun h ↦ ?_, algebraic_one.twist χ⟩
  apply (h (1 : k) (LinearMap.id (R := k) (M := k))).congr
  exact fun g ↦ mul_one (χ g)

theorem Algebraic.prod (hx : X.Algebraic) (hy : Y.Algebraic) :
    (X.prod Y).Algebraic := by
  rintro ⟨x, y⟩ f
  refine ((hx x (f.comp (LinearMap.inl ..))).add (hy y (f.comp (LinearMap.inr ..)))).congr ?_
  intro g
  change f (X.ρ g x, 0) + f (0, Y.ρ g y) = f (X.ρ g x, Y.ρ g y)
  rw [← map_add]
  congr 1
  exact Prod.ext (add_zero _) (zero_add _)

theorem algebraic_pi {ι : Type} [Finite ι] {X : ι → FRep k G}
    (h : ∀ i, (X i).Algebraic) : (pi X).Algebraic := by
  classical
  let := Fintype.ofFinite ι
  intro x f
  refine (regular_finset_sum (s := Finset.univ) fun i _ ↦
    h i (x i) (f.comp (LinearMap.single k (fun i => (X i).V) i))).congr ?_
  intro g
  let y : ∀ i, (X i).V := (pi X).ρ g x
  change ∑ i, f (Pi.single i (y i)) = f y
  rw [← map_sum, Finset.univ_sum_single]

theorem Algebraic.copies (h : X.Algebraic) (n : ℕ) :
    (X.copies n).Algebraic :=
  algebraic_pi fun _ ↦ h

theorem Algebraic.tensor (hx : X.Algebraic) (hy : Y.Algebraic) :
    (X.tensor Y).Algebraic :=
  algebraic_iff.mpr (hx.regular.bilinear hy.regular
    (TensorProduct.mapBilinear (RingHom.id k) X Y X Y))

theorem Algebraic.dual [RegularGroup k G] (h : X.Algebraic) :
    X.dual.Algebraic := by
  intro x f
  obtain ⟨y, rfl⟩ := (evalEquiv k X).surjective f
  exact (h y x).comp RegularGroup.inv

theorem Algebraic.linHom [RegularGroup k G] (hx : X.Algebraic) (hy : Y.Algebraic) :
    (X.linHom Y).Algebraic := by
  have e : (X.dual.tensor Y).Iso (X.linHom Y) := ⟨.dualTensorHom _ _⟩
  exact e.algebraic_iff.mp (hx.dual.tensor hy)

end OAI.NumberTheory.Langlands.FRep

/-! ## Restriction along a dense homomorphism -/

namespace OAI.NumberTheory.Langlands.FRep

open LAG Function Set

variable {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
  {X : FRep k G} {f : H →* G}

lemma compSub_surjective_of_span
    (h : ∀ g, X.ρ g ∈ Submodule.span k (range (X.ρ ∘ f))) : Surjective (X.compSub f) := by
  intro T
  refine ⟨⟨T.toSubmodule, fun g x hx => ?_⟩, rfl⟩
  have hs : Submodule.span k (range (X.ρ ∘ f)) ≤
      (T.toSubmodule : Submodule k X).comap (LinearMap.applyₗ x) :=
    Submodule.span_le.mpr <| range_subset_iff.mpr fun a => T.apply_mem_toSubmodule a hx
  exact hs (h g)

lemma compSub_surjective_of_smul
    (h : ∀ g, ∃ a c, X.ρ g = (c : k) • X.ρ (f a)) : Surjective (X.compSub f) := by
  apply compSub_surjective_of_span
  intro g
  obtain ⟨a, c, hac⟩ := h g
  rw [hac]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

variable [Coord k G]

lemma Algebraic.compSub_surjective (hx : X.Algebraic) (h : ZDense k (range f)) :
    Surjective (X.compSub f) := by
  apply compSub_surjective_of_span
  intro g
  let S := Submodule.span k (range (X.ρ ∘ f))
  refine zClosure_minimal ?_ ((zClosed_submodule k S).preimage hx.regular) (h.mem_zClosure g)
  exact range_subset_iff.mpr fun a => Submodule.subset_span ⟨a, rfl⟩

lemma Algebraic.simple_comp_iff (hx : X.Algebraic) (h : ZDense k (range f)) :
    (X.comp f).Simple ↔ X.Simple :=
  X.simple_comp_iff_of_sub (hx.compSub_surjective h)

lemma Algebraic.semisimple_comp_iff (hx : X.Algebraic) (h : ZDense k (range f)) :
    (X.comp f).Semisimple ↔ X.Semisimple :=
  X.semisimple_comp_iff_of_sub (hx.compSub_surjective h)

end OAI.NumberTheory.Langlands.FRep
