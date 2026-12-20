module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Untruncated-to-corner linear algebra.

`U, V` are section spaces in an unbounded Laurent space `L`.
An intermediate lattice `I` has projection `p` to a finite-dimensional
corner. The hypotheses `Frame I V p` express compatibility with the
vertical lattice `V`; in particular these hypotheses do not involve
`U`. They give control of intersection and sum with arbitrary horizontal
`U` after truncation. Additional interpolation and injectivity hypotheses
on `U` then yield dimension formulas.
-/

@[expose] public section
noncomputable section

open Module Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Corner

variable {k L K : Type*} [Field k] [AddCommGroup L] [Module k L]
  [AddCommGroup K] [Module k K]

structure Frame (I V : Submodule k L) (p : L →ₗ[k] K) : Prop where
  sub : V ≤ I
  ker : ∀ x ∈ I, p x = 0 → x ∈ V
  surj : ∀ a : K, ∃ x ∈ I, p x = a

namespace Frame

variable {I V : Submodule k L} {p : L →ₗ[k] K} (h : Frame I V p)
  (U : Submodule k L)
local notation "Hk" => (Submodule.map p (U ⊓ I))
local notation "Vk" => V.map p
include h

lemma mem_vert {x} (hx : x ∈ I) : p x ∈ Vk ↔ x ∈ V := by
  refine ⟨?_, fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  exact (sub_add_cancel x y) ▸ V.add_mem
    (h.ker _ (I.sub_mem hx (h.sub hy)) (by rw [map_sub, he, sub_self])) hy

lemma obstruction_zero {x} (hx : x ∈ I) :
    p x ∈ Hk ⊔ Vk ↔ x ∈ U ⊔ V := by
  rw [Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨u,⟨hu,hui⟩,rfl⟩,v,hv,he⟩
    refine ⟨u,hu,x-u,(h.mem_vert (I.sub_mem hx hui)).mp ?_, add_sub_cancel ..⟩
    rwa [map_sub, ← he, add_sub_cancel_left]
  · rintro ⟨u,hu,v,hv,rfl⟩
    have hui : u ∈ I := by
      simpa using I.sub_mem hx (h.sub hv)
    exact ⟨_,⟨u,⟨hu,hui⟩,rfl⟩,_,⟨v,hv,rfl⟩,(map_add ..).symm⟩

lemma intersection :
    Hk ⊓ Vk = (U ⊓ V).map p := by
  apply le_antisymm
  · rintro _ ⟨⟨x,⟨hx,hxi⟩,rfl⟩,hxv⟩
    exact ⟨x,⟨hx,(h.mem_vert hxi).mp hxv⟩,rfl⟩
  exact le_inf (Submodule.map_mono (inf_le_inf_left _ h.sub)) (Submodule.map_mono inf_le_right)

variable {H : Type*} [AddCommGroup H] [Module k H]

/-- Under interpolation in the lattice, forming corner preserves
the obstruction space (here in dimension form). -/
lemma finrank_coker
    (interp : ∀ x, ∃ u ∈ U, x - u ∈ I)
    (B : L →ₗ[k] H) (surj : Surjective B)
    (ker : ∀ x, B x = 0 ↔ x ∈ U ⊔ V) :
    finrank k (K ⧸ (Hk ⊔ Vk)) = finrank k H := by
  let f := (Hk ⊔ Vk).mkQ ∘ₗ (p ∘ₗ I.subtype)
  let g := B ∘ₗ I.subtype
  have hf : Surjective f := (Hk ⊔ Vk).mkQ_surjective.comp <| by
    intro a; obtain ⟨x,hx,rfl⟩ := h.surj a; exact ⟨⟨x,hx⟩, rfl⟩
  have hg : Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := surj y
    obtain ⟨u,hu,hxu⟩ := interp x
    refine ⟨⟨x-u,hxu⟩, ?_⟩
    have zero := (ker u).mpr (Submodule.mem_sup_left hu)
    exact (B.map_sub x u).trans (by rw [zero, sub_zero])
  have eq : f.ker = g.ker := by
    ext x
    simp only [LinearMap.mem_ker, f, g, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ker]
    exact h.obstruction_zero U x.property
  rw [← (f.quotKerEquivOfSurjective hf).finrank_eq,
    ← (g.quotKerEquivOfSurjective hg).finrank_eq, eq]

lemma range_both {G : Type*} [AddCommGroup G] [Module k G]
    {s : G →ₗ[k] L} (hs : s.range = U ⊓ V) :
    (p ∘ₗ s).range = Hk ⊓ Vk := by
  rw [LinearMap.range_comp, hs, h.intersection U]

end Frame

/-- The horizontal numerical invariant via sections and obstruction dimensions. -/
lemma euler_eq [FiniteDimensional k K] (A B : Submodule k K)
    {h₀ h₁ : ℕ}
    (meet : finrank k (A ⊓ B : Submodule k K) = h₀)
    (gap : finrank k (K ⧸ (A ⊔ B)) = h₁) :
    (finrank k A : ℤ) + finrank k B = (h₀ - (h₁ : ℤ)) + finrank k K := by
  have h := A.finrank_sup_add_finrank_inf_eq B
  have h' := (A ⊔ B).finrank_quotient_add_finrank
  omega

end OAI.AlgebraicGeometry.FunctionFieldBSD.Corner
