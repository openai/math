module

public import OAI.NumberTheory.Langlands.ED.Code.Grid

/-!
# Generic theta interpolation

An upper bound on dimension, and the shift-products contained in the
section space, already imply a sharp interpolation result. This is used
both for recognizing initial period behavior and for identifying
torsion codes after normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open Filter

variable {ι : Type}

def sample (S : Submodule K0 (P → K0)) (t : ι → P) : S →ₗ[K0] (ι → K0) where
  toFun f i := f.val (t i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sample_apply (S : Submodule K0 (P → K0)) (t : ι → P) (f : S) (i) :
    sample S t f i = f.val (t i) := rfl

variable [Division] [TorsionData]

def thetaProd [Fintype ι] (s : ι → P) (x : P) : K0 :=
  ∏ i, thetaFn (x+s i)

lemma thetaProd_apply [Fintype ι] (s : ι → P) (x : P) :
    thetaProd s x = ∏ i, thetaFn (x+s i) := rfl

def thetaSpan (ι : Type) [Fintype ι] (u : P) : Submodule K0 (P → K0) :=
  Submodule.span K0 {f | ∃ s : ι → P, ∑ i, s i = u ∧ f = thetaProd s}

lemma thetaProd_mem_thetaSpan [Fintype ι] {s : ι → P} {u} (h : ∑ i, s i = u) :
    thetaProd s ∈ thetaSpan ι u :=
  Submodule.subset_span (show thetaProd s ∈ {f | ∃ s : ι → P, ∑ i, s i = u ∧ f = thetaProd s}
    from ⟨s,h,rfl⟩)

/-- A degree-sized space containing the expected products. -/
structure Full (S : Submodule K0 (P → K0)) (d : ℤ) (u : P) : Prop where
  pos : 0 < d
  shifts {ι : Type} [Fintype ι] (s : ι → P) (hs : ∑ i, s i = u)
    (hc : d = Fintype.card ι) : thetaProd s ∈ S
  finite : FiniteDimensional K0 S
  finrank_le : Module.finrank K0 S ≤ d.toNat

lemma Full.thetaSpan_le {S d u} (h : Full S d u) [Fintype ι] (hc : d = Fintype.card ι) :
    thetaSpan ι u ≤ S := by
  rw [thetaSpan, Submodule.span_le]
  rintro f ⟨s,hs,rfl⟩
  exact h.shifts _ hs hc

variable [TorsionLaws]

lemma theta_zero_iff {x} : thetaFn x = 0 ↔ Period x := TorsionLaws.zero_iff x

lemma theta_not_zero_gen : ∀ᶠ x in gen, thetaFn x ≠ 0 :=
  gen_not_period.mono fun _ => mt theta_zero_iff.mp

lemma thetaProd_zero_iff [Fintype ι] {s : ι → P} {x} :
    thetaProd s x = 0 ↔ ∃ i, Period (x + s i) := by
  simp [thetaProd, Finset.prod_eq_zero_iff, theta_zero_iff]

lemma thetaProd_not_zero_gen [Fintype ι] (s : ι → P) : ∀ᶠ x in gen, thetaProd s x ≠ 0 := by
  simp only [ne_eq, thetaProd_zero_iff, not_exists, eventually_all]
  exact fun _ => (gen_add _).eventually gen_not_period

lemma thetaProd_ne [Fintype ι] (s : ι → P) : thetaProd s ≠ 0 := by
  obtain ⟨x,hx⟩ := (thetaProd_not_zero_gen s).exists
  exact fun h => hx (congrFun h x)

lemma thetaSpan_surj [Fintype ι] {u} {t : ι → P}
    (ht : Function.Injective (red ∘ t)) (hs : ¬Period (u + ∑ i, t i)) (y : ι → K0) :
    ∃ f ∈ thetaSpan ι u, ∀ i, f (t i) = y i := by
  classical
  let a := u + ∑ i, t i
  let s (i j) := (if i = j then a else 0) - t j
  let f i := thetaProd (s i)
  have hf (i) : f i ∈ thetaSpan ι u :=
    thetaProd_mem_thetaSpan (by simp [s, a, Finset.sum_sub_distrib])
  have hn (i) : f i (t i) ≠ 0 := by
    unfold f; rw [ne_eq, thetaProd_zero_iff]
    rintro ⟨j,hj⟩
    by_cases hij : i = j
    · subst j; exact hs (by simpa only [s, ↓reduceIte, add_sub_cancel] using hj)
    · apply hij
      apply ht
      exact red_eq_iff.mpr (by simpa only [s, ite_eq_right hij, zero_sub, ← sub_eq_add_neg] using hj)
  have hv (i j) (hij : i ≠ j) : f i (t j) = 0 :=
    thetaProd_zero_iff.mpr ⟨j, by simp [s,hij]⟩
  refine ⟨∑ i, (y i / f i (t i)) • f i,
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hf i)), fun i => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · exact div_mul_cancel₀ _ (hn i)
  · intro j _ hji; rw [Pi.smul_apply, hv _ _ hji, smul_zero]
  · simp

namespace Full

variable {S : Submodule K0 (P → K0)} {d : ℤ} {u : P}

lemma surj (h : Full S d u) [Fintype ι] {t : ι → P}
    (ht : Function.Injective (red ∘ t)) (hs : ¬Period (u + ∑ i, t i))
    (hc : d = Fintype.card ι) :
    Function.Surjective (sample S t) := by
  intro y
  obtain ⟨f,hf,e⟩ := thetaSpan_surj ht hs y
  exact ⟨⟨f,h.thetaSpan_le hc hf⟩, funext e⟩

lemma finrank (h : Full S d u) : Module.finrank K0 S = d.toNat := by
  have := h.finite
  apply le_antisymm h.finrank_le
  have hp := h.pos
  have : NeZero d.toNat := ⟨by omega⟩
  obtain ⟨t,ht,hs⟩ := exists_generic_sum (Fin d.toNat) ((gen_add' u).eventually gen_not_period)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective (h.surj ht hs (by rw [Fintype.card_fin]; omega))

lemma inj (h : Full S d u) [Fintype ι] {t : ι → P}
    (ht : Function.Injective (red ∘ t)) (hs : ¬Period (u + ∑ i, t i))
    (hc : d = Fintype.card ι) :
    Function.Injective (sample S t) := by
  have := h.finite
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (h.surj ht hs hc)
  rw [Module.finrank_fintype_fun_eq_card, h.finrank]
  omega

lemma eq (h : Full S d u) [Fintype ι] {t : ι → P}
    (ht : Function.Injective (red ∘ t)) (hs : ¬Period (u + ∑ i, t i))
    (hc : d = Fintype.card ι)
    {f g} (hf : f ∈ S) (hg : g ∈ S) (he : ∀ i, f (t i) = g (t i)) :
    f = g := congrArg Subtype.val
  (show (⟨f,hf⟩ : S) = ⟨g,hg⟩ from h.inj ht hs hc (funext he))

lemma eq_span (h : Full S d u) [Fintype ι] (hc : d = Fintype.card ι) :
    S = thetaSpan ι u := by
  have hp := h.pos
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨t,ht,hs⟩ := exists_generic_sum ι ((gen_add' u).eventually gen_not_period)
  apply le_antisymm _ (h.thetaSpan_le hc)
  intro f hf
  obtain ⟨g,hg,e⟩ := thetaSpan_surj ht hs (f ∘ t)
  rwa [← h.eq ht hs hc (h.thetaSpan_le hc hg) hf e]

lemma eq_of_gen (h : Full S d u) {f g} (hf : f ∈ S) (hg : g ∈ S)
    (he : f =ᶠ[gen] g) : f = g := by
  have hp := h.pos
  have : NeZero d.toNat := ⟨by omega⟩
  obtain ⟨t,ht,e,hs⟩ := exists_generic (Fin d.toNat) he
    ((gen_add' u).eventually gen_not_period)
  exact h.eq ht hs (by rw [Fintype.card_fin]; omega) hf hg e

end Full

lemma Full.eq_two {S u} (h : Full S 2 u)
    {f g} (hf : f ∈ S) (hg : g ∈ S)
    {x y} (hx : f x = g x) (hy : f y = g y)
    (hne : red x ≠ red y) (hs : ¬Period (u + (x+y))) : f = g := by
  let t : Fin 2 → P := ![x,y]
  apply h.eq (t := t) _ _ (by simp) hf hg
  · intro i; fin_cases i
    · exact hx
    · exact hy
  · intro i j; fin_cases i <;> fin_cases j <;> simp [t,hne,Ne.symm hne]
  · simpa [Fin.sum_univ_two, t] using hs

lemma section_full {d} (hd : 0 < d) : Full (sectionSpace d) d 0 where
  pos := hd
  shifts s hs hc := by rw [hc]; exact TorsionLaws.shifts s hs
  finite := TorsionLaws.finite _
  finrank_le := TorsionLaws.dim_le hd

lemma section_pair (a : P) :
    (fun x => thetaFn (x+a) * thetaFn (x-a)) ∈ sectionSpace 2 := by
  simpa [Fin.prod_univ_two, sub_eq_add_neg] using
    TorsionLaws.shifts ![a,-a] (by simp [Fin.sum_univ_two])

end OAI.NumberTheory.Langlands.ED.Code
