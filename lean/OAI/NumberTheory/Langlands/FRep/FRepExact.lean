module

public import OAI.NumberTheory.Langlands.FRep.Subrep
import Mathlib.RingTheory.Flat.Basic

/-!
# Operations on exact sequences
-/

public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

open Function

variable {X Y Z} {X' Y' Z' : FRep k G} {i : X.Hom Y} {p : Y.Hom Z}

/-! ### Additivity of characters -/

theorem ShortExact.exact_linear (h : ShortExact i p) :
    Exact i.toLinearMap p.toLinearMap := h.exact

/-- A linear splitting (not necessarily equivariant). -/
theorem ShortExact.exists_linear_splitting (h : ShortExact i p) :
    ∃ (r : Y →ₗ[k] X) (s : Z →ₗ[k] Y),
      r ∘ₗ i.toLinearMap = LinearMap.id ∧
      p.toLinearMap ∘ₗ s = LinearMap.id ∧
      i.toLinearMap ∘ₗ r + s ∘ₗ p.toLinearMap = LinearMap.id := by
  obtain ⟨s, hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.surjective)
  obtain ⟨e, he₁, he₂⟩ := h.exact_linear.splitSurjectiveEquiv h.injective ⟨s, hs⟩
  rw [he₁, he₂]
  refine ⟨(LinearMap.fst k _ _) ∘ₗ e.toLinearMap, e.symm.toLinearMap ∘ₗ LinearMap.inr k _ _,
    by ext; simp, by ext; simp, ?_⟩
  apply LinearMap.ext
  intro y
  apply e.injective
  simp

theorem SES.char (h : X.SES Y Z) : Y.char = X.char + Z.char := by
  obtain ⟨i, p, h⟩ := h
  obtain ⟨r, s, hr, hs, hrs⟩ := h.exists_linear_splitting
  funext g
  have hy : Y.ρ g =
      (Y.ρ g ∘ₗ i.toLinearMap) ∘ₗ r + (Y.ρ g ∘ₗ s) ∘ₗ p.toLinearMap := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_add, hrs, LinearMap.comp_id]
  rw [Pi.add_apply]
  unfold FRep.char
  rw [hy, map_add, LinearMap.trace_comp_comm' r, LinearMap.trace_comp_comm' p.toLinearMap,
    ← i.2 g, ← LinearMap.comp_assoc, hr, LinearMap.id_comp,
    ← LinearMap.comp_assoc, p.2 g, LinearMap.comp_assoc, hs, LinearMap.comp_id]

/-! ### Exact functors -/

variable (f : H →* G) (χ : G →* k) (W : FRep k G)

namespace ShortExact

theorem comp (h : ShortExact i p) : ShortExact (i.restrict f) (p.restrict f) :=
  ⟨h.injective, h.surjective, h.exact⟩

theorem twist (h : ShortExact i p) : ShortExact (i.twist χ) (p.twist χ) :=
  ⟨h.injective, h.surjective, h.exact⟩

theorem prod {j : X'.Hom Y'} {q : Y'.Hom Z'} (h : ShortExact i p) (h' : ShortExact j q) :
    ShortExact (i.prodMap j) (p.prodMap q) := by
  refine .of_dim (h.injective.prodMap h'.injective) (h.surjective.prodMap h'.surjective)
    (fun x => Prod.ext (h.zero x.1) (h'.zero x.2)) ?_
  rw [dim_prod, dim_prod, dim_prod, h.ses.dim, h'.ses.dim, add_add_add_comm]

theorem dual (h : ShortExact i p) : ShortExact p.dualMap i.dualMap := by
  refine .of_dim ((LinearMap.dualMap_injective_iff (f := p.toLinearMap)).mpr h.surjective)
    ((LinearMap.dualMap_surjective_iff (f := i.toLinearMap)).mpr h.injective) ?_ ?_
  · intro a
    apply LinearMap.ext
    intro x
    change Z.pair a (p (i x)) = 0
    rw [h.zero, map_zero]
  · rw [dim_dual, dim_dual, dim_dual, h.ses.dim, add_comm]

theorem lTensor (h : ShortExact i p) :
    ShortExact (W.idHom.tensorMap i) (W.idHom.tensorMap p) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := W) i.toLinearMap h.injective,
    LinearMap.lTensor_surjective (g := p.toLinearMap) W h.surjective,
    Module.Flat.lTensor_exact W h.exact_linear⟩

theorem rTensor (h : ShortExact i p) :
    ShortExact (i.tensorMap W.idHom) (p.tensorMap W.idHom) :=
  ⟨Module.Flat.rTensor_preserves_injective_linearMap (M := W) i.toLinearMap h.injective,
    LinearMap.rTensor_surjective (g := p.toLinearMap) W h.surjective,
    Module.Flat.rTensor_exact W h.exact_linear⟩

end ShortExact

namespace SES

theorem comp : X.SES Y Z → (X.comp f).SES (Y.comp f) (Z.comp f)
  | ⟨_, _, h⟩ => (h.comp f).ses

theorem twist : X.SES Y Z → (X.twist χ).SES (Y.twist χ) (Z.twist χ)
  | ⟨_, _, h⟩ => (h.twist χ).ses

theorem prod : X.SES Y Z → X'.SES Y' Z' → (X.prod X').SES (Y.prod Y') (Z.prod Z')
  | ⟨_, _, h⟩, ⟨_, _, h'⟩ => (h.prod h').ses

theorem dual : X.SES Y Z → Z.dual.SES Y.dual X.dual
  | ⟨_, _, h⟩ => h.dual.ses

theorem lTensor : X.SES Y Z → (W.tensor X).SES (W.tensor Y) (W.tensor Z)
  | ⟨_, _, h⟩ => (h.lTensor W).ses

theorem rTensor : X.SES Y Z → (X.tensor W).SES (Y.tensor W) (Z.tensor W)
  | ⟨_, _, h⟩ => (h.rTensor W).ses

end SES

namespace Embeds

theorem map_of_exact (h : X.Embeds Y) (F : FRep k G → FRep l H)
    (hF : ∀ {X Y Z : FRep k G}, X.SES Y Z → (F X).SES (F Y) (F Z)) :
    (F X).Embeds (F Y) :=
  let ⟨_, e⟩ := h.exists_ses
  (hF e).embeds

theorem comp (h : X.Embeds Y) : (X.comp f).Embeds (Y.comp f) :=
  h.map_of_exact _ (SES.comp f)

theorem twist (h : X.Embeds Y) : (X.twist χ).Embeds (Y.twist χ) :=
  h.map_of_exact _ (SES.twist χ)

theorem prod (h : X.Embeds Y) (h' : X'.Embeds Y') : (X.prod X').Embeds (Y.prod Y') :=
  let ⟨_, e⟩ := h.exists_ses
  let ⟨_, e'⟩ := h'.exists_ses
  (e.prod e').embeds

theorem tensor (h : X.Embeds Y) (h' : X'.Embeds Y') : (X.tensor X').Embeds (Y.tensor Y') :=
  (h.map_of_exact _ (SES.rTensor X')).trans (h'.map_of_exact _ (SES.lTensor Y))

end Embeds

namespace IsSubquotient

theorem map_of_exact (h : X.IsSubquotient Y) (F : FRep k G → FRep l H)
    (hF : ∀ {X Y Z : FRep k G}, X.SES Y Z → (F X).SES (F Y) (F Z)) :
    (F X).IsSubquotient (F Y) :=
  let ⟨_, _, _, e, d⟩ := h.exists_ses
  (hF d).isSubquotient_right.trans (hF e).isSubquotient_left

theorem comp (h : X.IsSubquotient Y) : (X.comp f).IsSubquotient (Y.comp f) :=
  h.map_of_exact _ (SES.comp f)

theorem twist (h : X.IsSubquotient Y) : (X.twist χ).IsSubquotient (Y.twist χ) :=
  h.map_of_exact _ (SES.twist χ)

theorem prod (h : X.IsSubquotient Y) (h' : X'.IsSubquotient Y') :
    (X.prod X').IsSubquotient (Y.prod Y') :=
  let ⟨_, _, _, e, d⟩ := h.exists_ses
  let ⟨_, _, _, e', d'⟩ := h'.exists_ses
  (d.prod d').isSubquotient_right.trans (e.prod e').isSubquotient_left

theorem dual (h : X.IsSubquotient Y) : X.dual.IsSubquotient Y.dual :=
  let ⟨_, _, _, e, d⟩ := h.exists_ses
  d.dual.isSubquotient_left.trans e.dual.isSubquotient_right

theorem tensor (h : X.IsSubquotient Y) (h' : X'.IsSubquotient Y') :
    (X.tensor X').IsSubquotient (Y.tensor Y') :=
  (h.map_of_exact _ (SES.rTensor X')).trans (h'.map_of_exact _ (SES.lTensor Y))

end IsSubquotient

end OAI.NumberTheory.Langlands.FRep
