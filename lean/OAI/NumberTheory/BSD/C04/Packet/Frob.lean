module
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
import OAI.NumberTheory.BSD.AG.Metric.DyadFrob
import OAI.NumberTheory.ShaFiniteness.Twist.Grid
import OAI.NumberTheory.ShaFiniteness.Twist.Fixer

/-!
# Frobenius relabeling on finite grids

Given an additive copy of an entire level of the dyadic packet grid,
relabel on sufficiently fine sectors by permutations of this level.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

variable {p : Nat.Primes} {F : Amb}

/-- A spot on an algebraic field has an inducing pad. -/
theorem Spot.exists_inducing_pad [Algebra.IsAlgebraic ℚ F] (v : Spot F (some p)) :
    ∃ e : Pad p, ∀ x : F, ‖e x‖ = v.abs x := by
  obtain ⟨e, he⟩ := padRes_surjective F p v.rep
  refine ⟨e, fun x => ?_⟩
  change (Spot.finite (padRes F e)).abs x = _
  rw [he]
  change (Spot.mk v.rep).abs x = _
  rw [mk_rep]

variable {G : Type*} [AddGroup G] {N : ℕ} {f : G →+ Dyad}

private theorem perm_exists (hf : Function.Injective f)
    (hr : ∀ g, g ∈ Set.range f ↔ N • g = 0) (σ : Dyad ≃+ Dyad) :
    ∃ τ : G ≃+ G, ∀ x, σ (f x) = f (τ x) := by
  have h (e : Dyad ≃+ Dyad) (x : G) : e (f x) ∈ Set.range f := by
    rw [hr, ← map_nsmul, (hr _).mp ⟨_, rfl⟩, map_zero]
  choose u hu using h σ
  choose z hz using h σ.symm

  refine ⟨{ toFun := u
            invFun := z
            left_inv := fun x => hf (by rw [hz, hu, σ.symm_apply_apply])
            right_inv := fun x => hf (by rw [hu, hz, σ.apply_symm_apply])
            map_add' := fun x y => hf (by rw [hu, map_add, map_add, map_add, hu, hu]) },
    fun x => (hu x).symm⟩

variable {E : Geo}

/-- On a spot where the grid is defined, we have a permutation relabeling. -/
theorem Spot.exists_frob_grid [Normal ℚ F] (v : Spot F (some p))
    (hp : E.Good p) (hf : Function.Injective f)
    (hr : ∀ g, g ∈ Set.range f ↔ N • g = 0)
    (h : ∀ x : G, (f x : Pt) ∈ Defined E F) (i : ℤ) :
    ∃ τ : G ≃+ G, ∀ x, v.Frob E i (f x) (f (τ x)) := by
  obtain ⟨e, he⟩ := v.exists_inducing_pad
  obtain ⟨σ, hσ⟩ := perm_exists hf hr (dyadFrob E e)
  have h₁ (x) : v.Frob E 1 (f x) (f (σ x)) := by
    intro d hd
    rw [zpow_one]
    exact (dyadFrob_congr hp (fun y => (hd y).trans (he y).symm) (h x)).trans (hσ x)
  have h₂ (x) : v.Frob E (-1) (f x) (f (σ.symm x)) := by
    simpa using (h₁ (σ.symm x)).symm
  induction i with
  | zero => exact ⟨.refl G, fun _ => .refl⟩
  | succ _ ih =>
    obtain ⟨τ, k⟩ := ih
    exact ⟨τ.trans σ, fun x => (k x).trans (h₁ _)⟩
  | pred _ ih =>
    obtain ⟨τ, k⟩ := ih
    rw [sub_eq_add_neg]
    exact ⟨τ.trans σ.symm, fun x => (k x).trans (h₂ _)⟩

theorem exists_frob_grid (E : Geo) (hN : N ≠ 0) (hf : Function.Injective f)
    (hr : ∀ g, g ∈ Set.range f ↔ N • g = 0) :
    ∃ (F : Amb) (_ : NumberField F) (_ : IsGalois ℚ F),
      ∀ ⦃p⦄, E.Good p → ∀ (v : Spot F (some p)) (i : ℤ),
        ∃ τ : G ≃+ G, ∀ x, v.Frob E i (f x) (f (τ x)) := by
  have : NeZero N := ⟨hN⟩
  refine ⟨gridField E N, inferInstance, inferInstance, fun _ hp v =>
    v.exists_frob_grid hp hf hr (fun x => grid_defined E N (mem_grid.mpr ?_))⟩
  exact congrArg Subtype.val ((hr _).mp ⟨x, rfl⟩)

theorem ArithSys.exists_splits_frobTest (S : ArithSys) (hp : E.Good p)
    (hN : N ≠ 0) (hf : Function.Injective f)
    (hr : ∀ g, g ∈ Set.range f ↔ N • g = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → S.A.BarePlace),
      (S.place p).Splits w ∧ ∀ (k : ι) (i : ℤ),
        ∃ τ : G ≃+ G, ∀ x, S.FrobTest E p i (w k) (f x) (f (τ x)) := by
  obtain ⟨F, _, _, h⟩ := exists_frob_grid E hN hf hr
  refine ⟨_, inferInstance, _, S.splits F p, fun k i => ?_⟩
  obtain ⟨τ, hτ⟩ := h hp k i
  exact ⟨_, fun x => S.frobTest_spot (hτ x)⟩

end OAI.NumberTheory.BSD
