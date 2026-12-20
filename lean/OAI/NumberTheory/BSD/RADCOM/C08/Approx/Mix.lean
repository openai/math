module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.CutFacts
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Fintype

/-!
# Locality, random operators and color changes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open scoped BigOperators
open Set

namespace Colors

variable {I : Type} [Finite I] {s t : Set ℕ}

/-- Fresh colors away from finite set. -/
theorem fresh (hs : s.Finite) (I : Type) [Finite I] :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∉ s := by
  have hi := hs.infinite_compl
  let := hi.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat I
  let f := Infinite.natEmbedding ↥(sᶜ)
  exact ⟨fun i => ↑(f (g i)), Subtype.val_injective.comp (f.injective.comp hg), fun i => (f (g i)).2⟩

/-- Rename a finite palette while fixing a disjoint finite set. -/
theorem extend (hs : s.Finite) {f g : I → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfs : ∀ i, f i ∉ s) (hgs : ∀ i, g i ∉ s) :
    ∃ σ : Equiv.Perm ℕ, EqOn σ id s ∧ ∀ i, σ (f i) = g i := by
  let := Fintype.ofFinite I
  let : Fintype {x // x ∈ s} := hs.fintype
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Sum.elim f (Subtype.val : s → ℕ)) (Sum.elim g Subtype.val)
    (Sum.elim_injective.mpr ⟨hf, Subtype.val_injective,
      fun i b he => hfs i (he.symm ▸ b.2)⟩)
    (Sum.elim_injective.mpr ⟨hg, Subtype.val_injective,
      fun i b he => hgs i (he.symm ▸ b.2)⟩)
  exact ⟨σ, fun i hi => hσ (.inr ⟨i, hi⟩), fun i => hσ (.inl i)⟩

/-- Many disjoint fresh copies of a finite palette. -/
theorem copies (hs : s.Finite) (ht : t.Finite) (hd : Disjoint s t)
    (I : Type) [Finite I] :
    ∃ σ : I → Equiv.Perm ℕ,
      (∀ i, EqOn (σ i) id s) ∧
      (∀ i, Disjoint (s ∪ t) (σ i '' t)) ∧
      Pairwise (fun i j => Disjoint (σ i '' t) (σ j '' t)) := by
  let := ht.fintype
  obtain ⟨g, hg, hn⟩ := fresh (hs.union ht) (I × t)
  have he (i : I) := extend hs (g := fun x => g (i, x)) Subtype.val_injective
    (fun _ _ h => (Prod.mk.inj (hg h)).2)
    (fun x => disjoint_left.mp hd.symm x.2)
    (fun x hh => hn (i, x) (.inl hh))
  choose σ hσ hσg using he
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro i
    rw [disjoint_right]
    rintro _ ⟨x, hx, rfl⟩
    exact (hσg i ⟨x, hx⟩).symm ▸ hn (i, ⟨x, hx⟩)
  · intro i j ne
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact ne (Prod.mk.inj (hg ((hσg i ⟨x, hx⟩).symm.trans
      (he.symm.trans (hσg j ⟨y, hy⟩))))).1

end Colors

variable {R : Type*} [Ring R] [Lab R] {f g : R} {σ : Equiv.Perm ℕ}
  {s t : Set ℕ} {U : Cut R}

theorem Cut.Local.move (h : U.Local s) (hm : MapsTo σ s t) :
    (U.move σ).Local t := by
  obtain ⟨_, hf, rfl⟩ := h
  rw [Cut.move_im]
  exact (hf.move hm).im

@[simp] theorem Cut.move_symm (σ : Equiv.Perm ℕ) (U : Cut R) :
    (U.move σ.symm).move σ = U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  simp

/-- Ring commutator. -/
def cm (f g : R) := f*g - g*f

theorem out.cm_symm (f g : R) (U : Cut R) : out (cm f g) U = out (cm g f) U :=
  out.symmetry ..

theorem out.cm_move (σ : Equiv.Perm ℕ) (f g : R) (U : Cut R) :
    out (cm (ren σ f) (ren σ g)) (U.move σ) = out (cm f g) U := by
  simp only [cm, ← map_mul, ← map_sub, out.move]

/-- Block sum value. -/
def Cells.roll {I : Type*} [Fintype I] {j : ℕ} (C : Cells R I j)
    (v : I → R) : R := ∑ i, C.cell i * v i

section
variable {I : Type*} [Fintype I] {j : ℕ}

namespace Cells

/-- Computation on cell blocks with disjoint-local values. -/
structure By (C : Cells R I j) (f : R) (v : I → R) : Prop where
  spec (i) : As (C.cell i) f (v i)
  loc (i) : On {j}ᶜ (v i)

variable {C : Cells R I j} {v w : I → R}

theorem by_roll (C : Cells R I j) (h : ∀ i, On {j}ᶜ (v i)) :
    C.By (C.roll v) v :=
  ⟨fun i => as_sum C.meas _ _ ((C.loc i).comm (h i) disjoint_compl_right), h⟩

theorem by_const (C : Cells R I j) (hf : On {j}ᶜ f) : C.By f (fun _ => f) :=
  ⟨fun i => .refl ((C.loc i).comm hf disjoint_compl_right), fun _ => hf⟩

theorem By.mul (hf : C.By f v) (hg : C.By g w) : C.By (f*g) (fun i => v i * w i) :=
  ⟨fun i => (hf.spec i).mul (hg.spec i), fun i => (hf.loc i).mul (hg.loc i)⟩

theorem By.sub (hf : C.By f v) (hg : C.By g w) : C.By (f-g) (fun i => v i - w i) :=
  ⟨fun i => (hf.spec i).sub (hg.spec i), fun i => (hf.loc i).sub (hg.loc i)⟩

theorem By.cm (hf : C.By f v) (hg : C.By g w) :
    C.By (cm f g) (fun i => cm (v i) (w i)) :=
  (hf.mul hg).sub (hg.mul hf)

theorem By.sum (hf : C.By f v) : C.roll v = f := sum_of_as C.meas _ hf.spec

theorem By.eq (hf : C.By f v) (hg : C.By g w) (h : ∀ i, v i = w i) : f = g := by
  rw [← hf.sum, ← hg.sum, funext h]

theorem By.on (hf : C.By f v) (hj : j ∈ s) (h : ∀ i, On s (v i)) : On s f := by
  rw [← hf.sum]
  exact Lab.on_sum fun i _ => ((C.loc i).mono (singleton_subset_iff.mpr hj)).mul (h i)

theorem By.out (hf : C.By f v) (hU : U.Local {j}ᶜ) :
    out f U = 𝔼 i, out (v i) U := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact C.out_of_as v hf.spec hf.loc hU

end Cells
end

variable {I : Type*} [Fintype I]

/-- Weak random support test: commutation error dominated by expectation
of worst errors on each sample support. Target cut and other operator are
away from local random colors. -/
def Mix (patch : I → Set ℕ) (rand : Set ℕ) (f : R) : Prop :=
  ∀ ⦃U : Cut R⦄, U.Local randᶜ → ∀ ⦃g : R⦄, On randᶜ g → ∀ d : I → ℝ,
    (∀ i, ∀ x : R, On (patch i) x → out (cm x g) U ≤ d i) →
    out (cm f g) U ≤ 𝔼 i, d i

namespace Mix

variable {patch patch' : I → Set ℕ}

theorem mono (hf : Mix patch s f) (hp : ∀ i, patch i ⊆ patch' i) (hs : s ⊆ t) :
    Mix patch' t f := by
  intro U hU g hg d h
  exact hf (hU.mono (compl_subset_compl.mpr hs))
    (hg.mono (compl_subset_compl.mpr hs)) d
    (fun i x hx => h i x (hx.mono (hp i)))

theorem move (hf : Mix patch s f) (hp : ∀ i, MapsTo σ (patch i) (patch' i))
    (hs : MapsTo σ s t) : Mix patch' t (ren σ f) := by
  intro U hU g hg d h
  have hs' : MapsTo σ.symm tᶜ sᶜ := by
    intro x hx hx'
    exact hx (by simpa using hs hx')
  have he (x : R) := out.cm_move σ x (ren σ.symm g) (U.move σ.symm)
  simp only [Lab.ren_symm, Cut.move_symm] at he
  rw [he]
  exact hf (hU.move hs') (hg.move hs') d (fun i x hx => by
    rw [← he]
    exact h i _ (hx.move (hp i)))

theorem selector {j : ℕ} {C : Cells R I j} {v : I → R}
    (hf : C.By f v) (hj : j ∈ s) (hv : ∀ i, On (patch i) (v i)) :
    Mix patch s f := by
  intro U hU g hg d h
  have le : sᶜ ⊆ {j}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hj)
  rw [(hf.cm (C.by_const (hg.mono le))).out (hU.mono le)]
  exact Finset.expect_le_expect fun i _ => h i _ (hv i)

theorem average {J : Type*} [Fintype J] [Nonempty J] {j : ℕ} {C : Cells R J j} {v : J → R}
    (hf : C.By f v) (hj : j ∈ s) (hv : ∀ i, Mix patch s (v i)) :
    Mix patch s f := by
  intro U hU g hg d h
  have le : sᶜ ⊆ {j}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hj)
  rw [(hf.cm (C.by_const (hg.mono le))).out (hU.mono le)]
  exact Finset.expect_le Finset.univ_nonempty fun i _ => hv i hU hg d h

open Classical in
theorem cross (hf : Mix patch s f) (hg : Mix patch' t g)
    (hu : U.Local sᶜ) (hu' : U.Local tᶜ)
    (hfg : On sᶜ g) (hp : ∀ i, patch i ⊆ tᶜ) :
    out (cm f g) U ≤
      (𝔼 i, 𝔼 j, if Disjoint (patch i) (patch' j) then (0:ℝ) else 1) * mass U := by
  simp only [Finset.expect_mul]
  apply hf hu hfg
  intro i x hx
  rw [out.cm_symm]
  apply hg hu' (hx.mono (hp i))
  intro j y hy
  split
  · next hd =>
      have he : cm y x = 0 := sub_eq_zero.mpr (hy.comm hx hd.symm).eq
      rw [zero_mul, he]
      exact (out.le_rk ..).trans Lab.rk_zero.le
  · rw [one_mul]
    exact out.le ..

end Mix
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
