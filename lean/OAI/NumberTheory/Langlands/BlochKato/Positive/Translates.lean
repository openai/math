module

public import OAI.NumberTheory.Langlands.BlochKatoPositiveCharacter
public import OAI.NumberTheory.Langlands.BlochKato.Positive.Radical
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic

/-!
# Pulling back class functions

P9 pos:translates. Regular functions on algebraic monodromy are matrix
coefficients of geometric representations (here: algebraic representations
whose Galois pullbacks are geometric). Their translates still give such
representations. And on restricting to the Galois group we get the translate
representation of the restriction; when the function is invariant by
conjugation we therefore have semisimplicity. As in the manuscript this gives
factorization through the quotient by the unipotent radical.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Positive

open FRep LAG

/-! ## Regular ⇒ coefficient -/

section

open scoped TensorProduct

private structure Src (H : Type) where val : H

variable {k : Type} [Field k]

private theorem regular_coefficient
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (H : Subgroup (Module.End k V)ˣ)
    (P : FRep k H → Prop) (pone : P 1)
    (py : P ((taut k V).comp H.subtype)) (pyd : P ((taut k V).comp H.subtype).dual)
    (pp : ∀ {A B}, P A → P B → P (A.prod B))
    (pt : ∀ {A B}, P A → P B → P (A.tensor B))
    {f : H → k} (hf : Regular k f) : f ∈ coefficients P := by
  -- Change coordinates on the same point set to show every regular
  -- function is a coefficient (same trick as LAG.Test.Detector).
  let R : Subalgebra k (Src H → k) :=
    { carrier := {g | (fun h => g ⟨h⟩) ∈ coefficients P}
      algebraMap_mem' := fun c => ⟨_, pone, c, LinearMap.id, fun _ => rfl⟩
      add_mem' := by
        rintro a b ⟨A, ha, x, L, ea⟩ ⟨B, hb, y, M, eb⟩
        exact ⟨_, pp ha hb, (x, y), L.coprod M,
          fun h => congrArg₂ (· + ·) (ea h) (eb h)⟩
      mul_mem' := by
        rintro a b ⟨A, ha, x, L, ea⟩ ⟨B, hb, y, M, eb⟩
        exact ⟨_, pt ha hb, x ⊗ₜ[k] y, TensorProduct.lift (L.smulRight M),
          fun h => congrArg₂ (· * ·) (ea h) (eb h)⟩ }
  have hmem (x : V) (L : Module.Dual k V) :
      (fun h : Src H => L (h.val.val.val x)) ∈ R :=
    ⟨_, py, x, L, fun _ => rfl⟩
  let : Coord k (Src H) := ⟨R, by
    rintro ⟨a⟩ ⟨b⟩ e
    refine congrArg Src.mk (Subtype.ext (Units.ext (LinearMap.ext (fun x => ?_))))
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    exact fun L => (map_sub ..).trans (sub_eq_zero.mpr (e _ (hmem x L)))⟩
  have hr : Regular k (fun h : Src H => h.val) := by
    rw [regular_subtype_iff, regular_units_iff, regular_linearMap_iff, regular_linearMap_iff]
    refine ⟨fun x L => regular_iff_mem.mpr (hmem x L), ?_⟩
    intro x L
    exact regular_iff_mem.mpr ⟨_, pyd, L, LinearMap.applyₗ x, fun _ => rfl⟩
  exact (hf.comp hr).mem

end

/-- For an algebraic translation representation, restriction to a
dense image gives the translation representation of the restriction. -/
theorem translates_dense
    {k H G : Type} [Field k] [Group H] [Coord k H] [Group G]
    {φ : G →* H} (d : ZDense k (Set.range φ))
    {f : H → k} (h : FiniteTranslates f) (a : (translateRep h).Algebraic)
    (r : FiniteTranslates (f ∘ φ)) :
    ((translateRep h).comp φ).Iso (translateRep r) := by
  let X := translateRep h
  refine translateRep_iso (X.comp φ) h.vec (h.ev 1) (fun g => h.ev_one_ρ_vec (φ g)) ?_ ?_ r
  · let S := Submodule.span k (Set.range fun g => X.ρ (φ g) h.vec)
    change S = ⊤
    rw [eq_top_iff, ← h.span_vec, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.Quotient.mk_eq_zero S,
      ← Module.forall_dual_apply_eq_zero_iff k]
    intro L
    apply d.mem_zClosure g (a h.vec (L ∘ₗ S.mkQ)).mem
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨x, rfl⟩),
      map_zero]
  · intro x hx
    refine Subtype.ext (funext fun g => ?_)
    change h.ev g x = 0
    rw [← one_mul g, ← h.ev_ρ]
    apply d.mem_zClosure g (a x (h.ev 1)).mem
    rintro _ ⟨g', rfl⟩
    exact hx g'

variable [PeriodRings] [GeoAPI]
  {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]

section

variable {H : Type} [Group H] [Coord (QpBar p) H]
  {Y : FRep (QpBar p) H} {φ : AbsGal F →* H}

/-- Auxiliary property: every regular function is a single coefficient of
the indicated kind. -/
def Generated (Y : FRep (QpBar p) H) (φ : AbsGal F →* H) : Prop :=
  ∀ {f : H → QpBar p}, Regular (QpBar p) f →
    f ∈ coefficients (fun A => A.Algebraic ∧ (A.comp φ).Geometric ∧
      ∀ g ∈ radical Y, Unipotent A g)

omit [GeoAPI] in
theorem Generated.continuous (h : Generated Y φ)
    (f : H → QpBar p) (hf : Regular (QpBar p) f) : Continuous (f ∘ φ) := by
  obtain ⟨A, ⟨_, geo, _⟩, x, L, e⟩ := h hf
  exact (geo.isContinuous x L).congr fun g => (e (φ g)).symm

omit [GeoAPI] in
theorem Generated.isRadical (h : Generated Y φ) (a : Y.Algebraic) :
    IsRadical Y (radical Y) := by
  refine isRadical_of_polynomial Y a ?_
  intro f hf g hg
  obtain ⟨A, ⟨_, _, u⟩, x, L, e⟩ := h hf
  obtain ⟨p, eq⟩ := (u g hg).polynomial (L ∘ₗ LinearMap.applyₗ x)
  exact ⟨p, fun n => (eq n).trans (e (g ^ n)).symm⟩

theorem Generated.translates [WeightFiltrationTheory]
    (h : Generated Y φ) (d : ZDense (QpBar p) (Set.range φ))
    {f : H → QpBar p} (hf : Regular (QpBar p) f) (hc : ∀ g x, f (g * x * g⁻¹) = f x) :
    (∃ h : FiniteTranslates f, (translateRep h).Semisimple) ∧
      ∃ F' : H ⧸ radical Y → QpBar p, ∀ g : H, f g = F' g := by
  obtain ⟨A, ⟨a, geo, u⟩, x, L, e⟩ := h hf
  have cl : GeoClass (f ∘ φ) := by
    constructor
    · intro g x
      simp only [Function.comp_apply, map_mul, map_inv, hc]
    · exact Submodule.subset_span ⟨_, geo, x, L, fun g => e (φ g)⟩
  have t := FiniteTranslates.of_coeff A x L (fun g => (e g).symm)
  have sq := translateRep_subquotient A x L (fun g => (e g).symm) t
  have at' := a.of_subquotient sq
  obtain ⟨r, -, ss, -⟩ := characters cl
  have ss' := (at'.semisimple_comp_iff d).mp
    ((translates_dense d t at' r).semisimple.mpr ss)
  refine ⟨⟨t, ss'⟩, Quotient.lift f ?_, fun _ => rfl⟩
  intro b c hbc
  have triv := trivial_action (radical Y) inferInstance ss'
    (fun g hg => (u g hg).subquotient sq) (QuotientGroup.leftRel_apply.mp hbc)
  rw [← mul_inv_cancel_left b c, ← t.ev_one_ρ_vec, ← t.ev_one_ρ_vec, map_mul,
    triv, mul_one]

end

theorem generated_taut
    {V : Type} [AddCommGroup V] [Module (QpBar p) V] [FiniteDimensional (QpBar p) V]
    (H : Subgroup (Module.End (QpBar p) V)ˣ) (φ : AbsGal F →* H)
    (geo : (((taut (QpBar p) V).comp H.subtype).comp φ).Geometric) :
    Generated ((taut (QpBar p) V).comp H.subtype) φ := by
  let Y := (taut (QpBar p) V).comp H.subtype
  have a : Y.Algebraic := (algebraic_taut V).comp _ regular_subtype_val
  intro f hf
  refine regular_coefficient H _ ?_ ?_ ?_ ?_ ?_ hf
  · exact ⟨algebraic_one, geometric_one, fun g _ => unipotent_one g⟩
  · exact ⟨a, geo, fun _ => unipotent_radical Y⟩
  · exact ⟨a.dual, by rw [comp_dual]; exact geo.dual, fun _ h => (unipotent_radical Y h).dual⟩
  · rintro A B ⟨x, y, z⟩ ⟨b, c, d⟩
    exact ⟨x.prod b, by rw [comp_prod]; exact y.prod c, fun g h => (z g h).prod (d g h)⟩
  · rintro A B ⟨x, y, z⟩ ⟨b, c, d⟩
    exact ⟨x.tensor b, by rw [comp_tensor]; exact y.tensor c, fun g h => (z g h).tensor (d g h)⟩

end OAI.NumberTheory.Langlands.BlochKato.Positive
