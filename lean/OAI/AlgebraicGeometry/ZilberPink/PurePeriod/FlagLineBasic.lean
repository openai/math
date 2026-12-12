module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Radius
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models

/-!
# FlagLine calculus

Rank-one lines on flags; linear operations on Forms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec

variable {s : PureDomain}

namespace PureDomain

/-- Flag in the orbit, not necessarily positive. -/
def Color (s : PureDomain) (H : Filtration s.n) : Prop :=
  ∃ A, IsUnit A ∧ push A (s.F s.o) = H

lemma color (s : PureDomain) (d) : s.Color (s.F d) :=
  ⟨_, (s.gauge d).unit, (s.gauge d).push⟩

lemma Color.move {H} (h : s.Color H) {A} (ha : IsUnit A) : s.Color (push A H) := by
  obtain ⟨B,hB,rfl⟩ := h
  exact ⟨_, ha.mul hB, push_mul ..⟩

end PureDomain

namespace FlagLine

variable (L : FlagLine s) {A : Mat s.n} {H : Filtration s.n}

lemma unit (ha : IsUnit A) : IsUnit (L.R A) := ha.map _

lemma inv (ha : IsUnit A) : L.R A⁻¹ = (L.R A)⁻¹ := by
  have : L.R A⁻¹ * L.R A = 1 := by rw [← map_mul, mat_inv_mul ha, map_one]
  rw [← one_mul (L.R A)⁻¹, ← this, mul_assoc, mat_mul_inv (L.unit ha), mul_one]

lemma bulb_move (h : s.Color H) (ha : IsUnit A) :
    L.flagSpace (Spec.push A H) = (L.flagSpace H).map (L.R A).mulVecLin := by
  obtain ⟨B,hb,rfl⟩ := h
  rw [← push_mul, L.push _ (ha.mul hb), L.push _ hb, map_mul, mulVecLin_mul,
    Submodule.map_comp]

lemma line_smul (g : s.G) (d) :
    L.line (g • d) = (L.line d).map (L.R (s.r g)).mulVecLin := by
  rw [line, s.eqvt]
  exact L.bulb_move (s.color _) (s.runit _)

lemma mem_move_iff (h : s.Color H) (ha : IsUnit A) {v} :
    L.R A *ᵥ v ∈ L.flagSpace (Spec.push A H) ↔ v ∈ L.flagSpace H := by
  rw [L.bulb_move h ha]
  exact mulVec_mem_push_iff (F := fun _ => L.flagSpace H) (p := 0) (L.unit ha)

lemma mem_smul_iff (g : s.G) (d) {v} :
    L.R (s.r g) *ᵥ v ∈ L.line (g • d) ↔ v ∈ L.line d := by
  rw [line, s.eqvt]
  exact L.mem_move_iff (s.color d) (s.runit _)

lemma finrank (h : s.Color H) : Module.finrank ℂ (L.flagSpace H) = 1 := by
  obtain ⟨A,ha,rfl⟩ := h
  rw [L.push _ ha]
  exact (finrank_push (L.unit ha) (fun _ => L.line s.o) 0).trans L.rank

lemma line_finrank (d) : Module.finrank ℂ (L.line d) = 1 :=
  L.finrank (s.color d)

lemma bulb_nonzero (h : s.Color H) : ∃ v ∈ L.flagSpace H, v ≠ 0 := by
  obtain ⟨v,hv,-⟩ := finrank_eq_one_iff'.mp (L.finrank h)
  exact ⟨_,v.property,Subtype.coe_ne_coe.mpr hv⟩

lemma bulb_mul (h : s.Color H) {u v}
    (hu : u ∈ L.flagSpace H) (h0 : u ≠ 0) (hv : v ∈ L.flagSpace H) :
    ∃ c : ℂ, c • u = v := by
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u,hu⟩ : L.flagSpace H)
    (Subtype.coe_ne_coe.mp h0)).mp (L.finrank h) ⟨v,hv⟩
  exact ⟨c,congrArg Subtype.val hc⟩

lemma line_nonzero (d) : ∃ v ∈ L.line d, v ≠ 0 :=
  L.bulb_nonzero (s.color d)

lemma line_mul {d u v} (hu : u ∈ L.line d) (h0 : u ≠ 0) (hv : v ∈ L.line d) :
    ∃ c : ℂ, c • u = v :=
  L.bulb_mul (s.color d) hu h0 hv

/-- Fixed generator at o. -/
def baseGenerator : L.m → ℂ := (L.line_nonzero s.o).choose

lemma baseGenerator_mem : L.baseGenerator ∈ L.line s.o := (L.line_nonzero s.o).choose_spec.1
lemma baseGenerator_ne : L.baseGenerator ≠ 0 := (L.line_nonzero s.o).choose_spec.2

/-- Fixed coefficient functional. -/
def baseFunctional : (L.m → ℂ) →L[ℂ] ℂ :=
  (Module.Projective.exists_dual_eq_one ℂ L.baseGenerator_ne).choose.toContinuousLinearMap

lemma baseFunctional_baseGenerator : L.baseFunctional L.baseGenerator = 1 :=
  (Module.Projective.exists_dual_eq_one ℂ L.baseGenerator_ne).choose_spec

lemma baseFunctional_smul_baseGenerator {v} (hv : v ∈ L.line s.o) : L.baseFunctional v • L.baseGenerator = v := by
  obtain ⟨c,rfl⟩ := L.line_mul L.baseGenerator_mem L.baseGenerator_ne hv
  rw [map_smul, baseFunctional_baseGenerator, smul_eq_mul, mul_one]

lemma contractions (p) :
    ∃ K : Set (Matrix s.n L.m ℂ), (∀ k ∈ K, Groups.IsRationalPoint qbar k) ∧
      ∀ H, s.Color H → ∀ v ∈ L.flagSpace H, v ≠ 0 →
        Submodule.span ℂ ((fun k => k *ᵥ v) '' K) = H p := by
  obtain ⟨K,hK,h⟩ := L.code p
  exact ⟨K,hK,by rintro H ⟨A,hA,rfl⟩; exact h A hA⟩

lemma flag_eq {F H} (hF : s.Color F) (hH : s.Color H)
    {v} (hv : v ≠ 0) (hf : v ∈ L.flagSpace F) (hh : v ∈ L.flagSpace H) : F = H := by
  funext p
  obtain ⟨K,-,h⟩ := L.contractions p
  exact (h _ hF _ hf hv).symm.trans (h _ hH _ hh hv)

lemma line_finite {v} (hv : v ≠ 0) : {d | v ∈ L.line d}.Finite := by
  by_cases h : ∃ x, v ∈ L.line x
  · obtain ⟨x,hx⟩ := h
    exact (s.fibers (s.F x)).subset fun d hd =>
      L.flag_eq (s.color d) (s.color x) hv hd hx
  · exact finite_empty.subset fun d hd => (h ⟨d,hd⟩).elim

variable {L} {Γ : Subgroup s.G} {f g : s.D → (L.m → ℂ)}

lemma Form.soft (hf : L.Form Γ f) : Soft ⊤ s.radius f :=
  (s.mod_iff).mp hf.moderate

lemma form_zero (L : FlagLine s) (Γ) : L.Form Γ (fun _ => 0) where
  mem _ := zero_mem _
  eqvt _ _ _ := (mulVec_zero _).symm
  hol _ := regAt_const
  moderate := s.mod_iff.mpr (.const 0)

lemma Form.add (hf : L.Form Γ f) (hg : L.Form Γ g) :
    L.Form Γ (fun d => f d + g d) where
  mem _ := add_mem (hf.mem _) (hg.mem _)
  eqvt _ h _ := by rw [mulVec_add, hf.eqvt _ h, hg.eqvt _ h]
  hol _ := (hf.hol _).add (hg.hol _)
  moderate := s.mod_iff.mpr (hf.soft.add hg.soft)

lemma Form.smul (hf : L.Form Γ f) (c : ℂ) :
    L.Form Γ (fun d => c • f d) where
  mem _ := Submodule.smul_mem _ _ (hf.mem _)
  eqvt _ h _ := by rw [mulVec_smul, hf.eqvt _ h]
  hol _ := regAt_const.smul (hf.hol _)
  moderate := s.mod_iff.mpr ((Soft.const c).smul hf.soft)

/-- Section space. -/
def formSpace (L : FlagLine s) (Γ : Subgroup s.G) : Submodule ℂ (s.D → (L.m → ℂ)) where
  carrier := Set.ofPred (L.Form Γ)
  zero_mem' := L.form_zero Γ
  add_mem' := Form.add
  smul_mem' c _ hf := Form.smul hf c

lemma mem_formSpace : f ∈ L.formSpace Γ ↔ L.Form Γ f := .rfl

lemma form (L : FlagLine s) (f : L.formSpace Γ) : L.Form Γ f.val := f.property

lemma Form.sub (hf : L.Form Γ f) (hg : L.Form Γ g) :
    L.Form Γ (fun d => f d - g d) :=
  (L.formSpace Γ).sub_mem hf hg

lemma Form.sum {ι : Type*} {s' : Finset ι} {f : ι → s.D → (L.m → ℂ)}
    (hf : ∀ i ∈ s', L.Form Γ (f i)) :
    L.Form Γ (fun d => ∑ i ∈ s', f i d) := by
  simp_rw [← Finset.sum_apply]
  exact (L.formSpace Γ).sum_mem hf

end FlagLine
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
