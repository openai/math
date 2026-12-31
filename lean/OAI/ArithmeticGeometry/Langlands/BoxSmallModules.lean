module

public import OAI.ArithmeticGeometry.Langlands.RectangleBoundedModules
public import OAI.ArithmeticGeometry.Langlands.RectCoherent

/-!
# The abelian subcategory of box-small modules
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

namespace BoxSmall

open Algebra.Langlands

theorem finite (h : BoxSmall p M) : Module.Finite A M := by
  have := h.fp
  infer_instance

theorem bound_pos (h : BoxSmall p M) : ∃ n r, 0 < n ∧ 0 < r ∧ BoxBound p M n r := by
  obtain ⟨n,r,b⟩ := h.bound
  exact ⟨n+1, max r 1, Nat.succ_pos _, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    b.mono (Nat.le_succ _) (le_max_left ..)⟩

theorem len_ne_top (h : BoxSmall p M) : boxLen p M ≠ ∞ := by
  have := h.finite
  obtain ⟨_,_,b⟩ := h.bound
  exact b.len_ne_top

theorem coherent (h : BoxSmall p M) : BoxCoherent A M := by
  have := h.fp
  obtain ⟨n,r,b⟩ := h.bound
  obtain ⟨k,f,hf⟩ := b.cover
  exact ((boxCoherent_rect p n r).pi_const (Fin k)).of_surjective f hf
    (Module.FinitePresentation.fg_ker _ hf)

theorem equiv (h : BoxSmall p M) (e : M ≃ₗ[A] N) : BoxSmall p N := by
  obtain ⟨_,_,b⟩ := h.bound
  exact ⟨e.finitePresentation_iff.mp h.fp, _,_, b.of_surjective e.toLinearMap e.surjective⟩

theorem of_injective (h : BoxSmall p N) [Module.Finite A M] (f : M →ₗ[A] N)
    (hf : Injective f) : BoxSmall p M := by
  obtain ⟨_,_,b⟩ := h.bound
  exact ⟨h.coherent.fp_of_injective f hf, _,_, b.of_injective f hf⟩

theorem of_surjective (h : BoxSmall p M) (f : M →ₗ[A] N) (hf : Surjective f) (hk : f.ker.FG) :
    BoxSmall p N := by
  obtain ⟨_,_,b⟩ := h.bound
  have := h.fp
  exact ⟨Module.finitePresentation_of_surjective _ hf hk, _,_, b.of_surjective f hf⟩

theorem of_surjective_fp (h : BoxSmall p M) (f : M →ₗ[A] N) (hf : Surjective f)
    (hfp : Module.FinitePresentation A N) : BoxSmall p N := by
  obtain ⟨_,_,b⟩ := h.bound
  exact ⟨hfp, _,_, b.of_surjective f hf⟩

theorem submodule (h : BoxSmall p M) (hX : X.FG) : BoxSmall p X := by
  have := Module.Finite.of_fg hX
  exact h.of_injective _ X.subtype_injective

theorem quotient (h : BoxSmall p M) (hX : X.FG) : BoxSmall p (M ⧸ X) :=
  h.of_surjective _ X.mkQ_surjective (by rwa [ker_mkQ])

theorem fg (h : BoxSmall p X) : X.FG := Module.Finite.iff_fg.mp h.finite

theorem ker (hm : BoxSmall p M) (hn : BoxSmall p N) (f : M →ₗ[A] N) : BoxSmall p f.ker := by
  have := hm.finite
  exact hm.submodule (hn.coherent.fg_ker f)

theorem range (hn : BoxSmall p N) [Module.Finite A M] (f : M →ₗ[A] N) : BoxSmall p f.range :=
  hn.submodule (Module.Finite.iff_fg.mp (Module.Finite.range f))

theorem of_exact (hm : BoxSmall p M) (hp : BoxSmall p P) (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    BoxSmall p N := by
  have := hm.finite
  have := hp.finite
  have := Module.Finite.of_exact he hg
  obtain ⟨_,_,_,hr,hb⟩ := hm.bound_pos
  obtain ⟨_,_,_,hs,hc⟩ := hp.bound_pos
  exact ⟨(BoxCoherent.of_exact f g hf he hm.coherent hp.coherent).fp, _,_,
    BoxBound.of_exact f g he hb hc hr.le hs.le⟩

theorem prod (hm : BoxSmall p M) (hn : BoxSmall p N) : BoxSmall p (M × N) := by
  have := hm.fp
  have := hn.fp
  obtain ⟨_,_,bm⟩ := hm.bound
  obtain ⟨_,_,bn⟩ := hn.bound
  exact ⟨inferInstance, _,_, (bm.mono (le_max_left ..) (le_max_left ..)).prod
    (bn.mono (le_max_right ..) (le_max_right ..))⟩

variable (p M) in
theorem subsingleton [Subsingleton M] : BoxSmall p M :=
  ⟨inferInstance, 0, 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

theorem pi {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, AddCommGroup (D i)]
    [∀ i, Module A (D i)] (h : ∀ i, BoxSmall p (D i)) : BoxSmall p (∀ i, D i) := by
  choose n r b using fun i ↦ (h i).bound
  obtain ⟨n',hn⟩ := (Set.finite_range n).bddAbove
  obtain ⟨r',hr⟩ := (Set.finite_range r).bddAbove
  have := fun i ↦ (h i).fp
  exact ⟨inferInstance, n', r', BoxBound.pi fun i ↦
    (b i).mono (hn ⟨i,rfl⟩) (hr ⟨i,rfl⟩)⟩

theorem of_sub_quot (X : Submodule A M) (hx : BoxSmall p X) (hy : BoxSmall p (M ⧸ X)) :
    BoxSmall p M :=
  hx.of_exact hy X.subtype X.mkQ X.subtype_injective
    (fun x ↦ by rw [← LinearMap.mem_ker, ker_mkQ]; exact ⟨fun h ↦ ⟨⟨x,h⟩, rfl⟩,
      by rintro ⟨y,rfl⟩; exact y.2⟩) X.mkQ_surjective

theorem ofReal_boxReal (h : BoxSmall p M) :
    ENNReal.ofReal (boxReal p M) = boxLen p M :=
  ENNReal.ofReal_toReal h.len_ne_top

theorem real_exact (hm : BoxSmall p M) (hp : BoxSmall p P) (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    boxReal p N = boxReal p M + boxReal p P := by
  unfold boxReal
  rw [boxLen_exact f g hf he hg, ENNReal.toReal_add hm.len_ne_top hp.len_ne_top]

theorem subsingleton_of_len_zero (h : BoxSmall p M) (hz : boxLen p M = 0) :
    Subsingleton M := by
  have step (x : M) (hx : (p : A) • x = 0) : x = 0 := by
    let f := LinearMap.toSpanSingleton A M x
    have hgap : boxOut p ⊤ f.ker ≤ boxLen p M := by
      rw [← boxLen_range, boxLen_submodule]
      exact boxOut_le_boxLen ..
    obtain ⟨a,ha⟩ := boxPrincipal f.ker hx (h.coherent.fg_ker f)
    rw [hz, ha, boxOut_pair_p, ← boxVal_one p] at hgap
    have : (1 : A) ∈ f.ker := by
      rw [ha, mem_boxPair_p]
      exact hgap
    simpa only [one_smul] using (show (1 : A) • x = 0 from this)
  have steps (n : ℕ) (x : M) (hx : (p : A)^n • x = 0) : x = 0 := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_smul] at hx
      exact ih (step _ hx)
  obtain ⟨n,r,b⟩ := h.bound
  exact ⟨fun x y ↦ sub_eq_zero.mp (steps n (x-y) (b.pow _))⟩

theorem subsingleton_of_real_zero (h : BoxSmall p M) (hz : boxReal p M = 0) :
    Subsingleton M :=
  h.subsingleton_of_len_zero (by rw [← h.ofReal_boxReal, hz, ENNReal.ofReal_zero])

theorem surjective_of_range_len (hn : BoxSmall p N) [Module.Finite A M] (f : M →ₗ[A] N)
    (he : boxLen p N ≤ boxLen p f.range) : Surjective f := by
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  have h := hn.range f
  apply (hn.quotient h.fg).subsingleton_of_len_zero
  apply le_antisymm _ zero_le
  apply (ENNReal.add_le_add_iff_right h.len_ne_top).mp
  rwa [boxLen_quotient_add, zero_add]

theorem surjective_of_injective (hm : BoxSmall p M) (hn : BoxSmall p N) (f : M →ₗ[A] N)
    (hf : Injective f) (he : boxLen p N ≤ boxLen p M) : Surjective f := by
  have := hm.finite
  exact hn.surjective_of_range_len f (by rwa [boxLen_range_injective f hf])

theorem injective_of_surjective (hm : BoxSmall p M) (hn : BoxSmall p N) (f : M →ₗ[A] N)
    (hf : Surjective f) (he : boxLen p M ≤ boxLen p N) : Injective f := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  apply (hm.ker hn f).subsingleton_of_len_zero
  apply le_antisymm _ zero_le
  apply (ENNReal.add_le_add_iff_left hn.len_ne_top).mp
  rwa [← boxLen_range_surjective f hf, boxLen_range_add_ker, add_zero,
    boxLen_range_surjective f hf]

end BoxSmall
end OAI.ArithmeticGeometry.Langlands
