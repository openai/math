module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho

/-!
# Local assertion for the Lang–Weil step; additivity
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

variable (F : Frame K) (d : ℕ) (f : X ⟶ base K)

def scale (v : F.V) : ℝ := (F.q v : ℝ) ^ (-3/2 : ℝ)

abbrev hits (s : Set X) (v : FinitePrime K) :=
  { p : samples f v // p.1 default ∈ s }

def count (s : Set X) (v : FinitePrime K) : ℝ :=
  Nat.card (hits f s v) / (q v : ℝ)^d

def main (s : Set X) (v : F.V) : ℝ :=
  Nat.card (slots d f s (F.frob v)⁻¹) / (F.q v : ℝ)

def err (s : Set X) (v : F.V) : ℝ :=
  count d f s (F.index v) - main F d f s v

structure Local (s : Set X) : Prop where
  finite (σ) : Finite (slots d f s σ)
  charge : ∃ C, Charge d f s C
  bound : err F d f s =O[cofinite] scale F

variable {F d f} {s t : Set X}

theorem count_union [FiniteTypeZ X] (h : Disjoint s t) (v) :
    count d f (s ∪ t) v = count d f s v + count d f t v := by
  classical
  have := finite_samples f v
  let e : hits f (s ∪ t) v ≃ hits f s v ⊕ hits f t v :=
    Equiv.Set.union (h.preimage (fun p : samples f v => p.1 default))
  rw [count, Nat.card_congr e, Nat.card_sum, Nat.cast_add, add_div]
  rfl

theorem Local.union [FiniteTypeZ X] (hs : Local F d f s) (ht : Local F d f t)
    (h : Disjoint s t) : Local F d f (s ∪ t) := by
  classical
  have := hs.finite
  have := ht.finite
  let e (σ) : slots d f (s ∪ t) σ ≃ slots d f s σ ⊕ slots d f t σ :=
    Equiv.Set.union (h.preimage (fun p : cells d f σ => p.1.val))
  refine ⟨fun σ => Finite.of_equiv _ (e σ).symm, ?_, ?_⟩
  · obtain ⟨C, a, c⟩ := hs.charge
    obtain ⟨D, b, c'⟩ := ht.charge
    exact ⟨C.prod D, a.prod b, fun σ => by
      rw [Rho.char_prod, c, c', Nat.card_congr (e _), Nat.card_sum, Nat.cast_add]⟩
  · have ee : err F d f (s ∪ t) = err F d f s + err F d f t := by
      funext v
      simp only [Pi.add_apply, err, count_union h, main]
      rw [Nat.card_congr (e _), Nat.card_sum, Nat.cast_add]
      ring
    rw [ee]
    exact hs.bound.add ht.bound

section
omit [NumberField K]
theorem slots_empty (h : Disjoint s (crown d f)) (σ) : IsEmpty (slots d f s σ) :=
  ⟨fun z => Set.disjoint_left.mp h z.property z.1.1.property⟩

theorem exists_charge_empty (h : Disjoint s (crown d f)) : ∃ C, Charge d f s C := by
  have := slots_empty h
  exact ⟨.zero _, Rho.artin_zero, by simp⟩

end

theorem vertical {t : Set (base K)} (ht : IsClosed t) (h : zero K ∉ t)
    (hs : s ⊆ f ⁻¹' t) :
    Local F d f s := by
  have disj : Disjoint s (crown d f) :=
    Set.disjoint_left.mpr fun x hx h' =>
      h (((horizontal_iff f x).mp h'.1) ▸ (show f x ∈ t from hs hx))
  have := slots_empty disj
  refine ⟨fun _ => inferInstance, exists_charge_empty disj, .of_bound 0 ?_⟩
  filter_upwards [F.index.injective.tendsto_cofinite.eventually
    (avoids (finite_of_closed ht h))] with v hv
  have : IsEmpty (hits f s (F.index v)) := by
    refine ⟨fun p => hv ?_⟩
    rw [← special_apply _ default, ← p.1.property, Scheme.Hom.comp_apply]
    exact hs p.property
  simp [err, count, main]

theorem empty : Local F d f ∅ :=
  vertical isClosed_empty (Set.notMem_empty _) (Set.empty_subset _)

theorem not_horizontal {x : X} (h : ¬ Horizontal f x)
    (hs : s ⊆ closure ({x} : Set X)) : Local F d f s := by
  have hz : zero K ∉ closure ({f x} : Set (base K)) := by
    intro e
    have e' : zero K ⤳ f x := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
    exact h ((horizontal_iff f x).mpr ((specializes_iff_mem_closure.mpr e).antisymm e').eq)
  exact vertical isClosed_closure hz (hs.trans (closure_minimal
    (Set.singleton_subset_iff.mpr (subset_closure (s := {f x}) rfl))
    (isClosed_closure.preimage f.continuous)))

variable (F d f)

/-- Reduction to a horizontal stratum, possibly shrinking in it. -/
def Dense : Prop :=
  ∀ (x : X), Horizontal f x → Order.height x ≤ d →
    ∀ (U : Set X), IsOpen U → x ∈ U →
    ∃ s : Set X, IsLocallyClosed s ∧ x ∈ s ∧ s ⊆ closure {x} ∩ U ∧ Local F d f s

variable {F d f} [FiniteTypeZ X]

theorem Local.split {V : Set X} (h : Local F d f (s ∩ V))
    (h' : Local F d f (s ∩ Vᶜ)) : Local F d f s := by
  rw [← Set.inter_union_sdiff s V]
  exact h.union h' (Set.disjoint_left.mpr fun _ hx hx' => hx'.2 hx.2)

open TopologicalSpace

-- arrange disjoint strata for this additive application.
private theorem decompose (h : Dense F d f) (s : Closeds X) (hs : Thin d f s)
    (U : Set X) (ho : IsOpen U) : Local F d f (s ∩ U : Set X) := by
  have := FiniteTypeZ.noetherian X
  induction s using (wellFounded_lt (α := Closeds X)).induction generalizing U with
  | h s ih =>
    have recu {t V : Set X} (ht : IsClosed t) (hne : ¬ (s : Set X) ⊆ t) (hv : IsOpen V) :
        Local F d f (s ∩ t ∩ V : Set X) :=
      ih (s ⊓ ⟨t, ht⟩) (inf_lt_left.mpr hne) (fun x hx => hs x hx.1) _ hv
    rcases (s ∩ U : Set X).eq_empty_or_nonempty with e|hne
    · rw [e]
      exact empty
    by_cases hi : IsPreirreducible (s : Set X)
    · have hir : IsIrreducible (s : Set X) := ⟨hne.mono Set.inter_subset_left, hi⟩
      obtain ⟨x, hx⟩ : ∃ x, IsGenericPoint x (s : Set X) :=
        ⟨_, hir.isGenericPoint_genericPoint s.isClosed⟩
      by_cases hh : Horizontal f x
      · obtain ⟨t, hloc, hxt, ht, l⟩ := h x hh (hs x hx.mem hh) U ho
          ((hx.mem_open_set_iff ho).mpr hne)
        have hs' : (s : Set X) ⊆ closure t := by
          rw [← hx]
          exact closure_mono (Set.singleton_subset_iff.mpr hxt)
        rw [hx] at ht
        apply Local.split (V := coborder t)
        · have : (s ∩ U ∩ coborder t : Set X) = t := Set.Subset.antisymm
            (by
              intro y hy
              rw [← closure_inter_coborder (s := t)]
              exact ⟨hs' hy.1.1, hy.2⟩)
            (Set.subset_inter ht subset_coborder)
          rw [this]
          exact l
        · rw [Set.inter_right_comm]
          exact recu hloc.isOpen_coborder.isClosed_compl
            (fun e => e hx.mem (subset_coborder hxt)) ho
      · exact not_horizontal hh (by rw [hx]; exact Set.inter_subset_left)
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hi
      push Not at hi
      obtain ⟨t, t', ht, ht', hu, h₁, h₂⟩ := hi
      apply Local.split (V := t)
      · rw [Set.inter_right_comm]
        exact recu ht h₁ ho
      · have : (s ∩ U ∩ tᶜ : Set X) = (s : Set X) ∩ t' ∩ (U ∩ tᶜ) := Set.ext fun y =>
          ⟨fun hy => ⟨⟨hy.1.1, (hu hy.1.1).resolve_left hy.2⟩, hy.1.2, hy.2⟩,
            fun hy => ⟨⟨hy.1.1, hy.2.1⟩, hy.2.2⟩⟩
        rw [this]
        exact recu ht' h₂ (ho.inter ht.isOpen_compl)

theorem closed (h : Dense F d f) (hc : IsClosed s) (hs : Thin d f s) :
    Local F d f s := by
  rw [← Set.inter_univ s]
  exact decompose h ⟨s, hc⟩ hs _ isOpen_univ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.LW
