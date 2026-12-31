module

public import OAI.NumberTheory.Langlands.Duality.EulerBasic
import OAI.NumberTheory.Langlands.Duality.EulerLattice
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-! Additive formula for a nilpotent endomorphism with small kernel. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open FRep Function

variable {k G : Type} [Field k] [Group G]
variable {δ : FRep k G → ℤ}
variable {X Y Z : FRep k G}


private theorem lift (i : Y.Hom X) (hi : Injective i) (f : Z.Hom X)
    (h : ∀ x, f x ∈ Set.range i) :
    ∃ g : Z.Hom Y, ∀ x, i (g x) = f x := by
  choose g hg using h
  refine ⟨Hom.mk' _ _ ⟨⟨g, ?_⟩, ?_⟩ ?_, hg⟩
  · intros; apply hi; simp [hg]
  · intros; apply hi; simp [hg]
  · intros; apply hi; simp [hg, Hom.comm]


private theorem aux (hδ : IsAdditive δ) (N : X.Hom X)
    (i : Y.Hom X) (hi : Injective i) (he : ∀ x, N x = 0 → x ∈ Set.range i)
    (j : Z.Hom X) (hj : Injective j) (m : ℕ)
    (hm : ∀ x, (N ^ m) (j x) = 0) :
    Z.dim ≤ m * Y.dim ∧ (Z.dim = m * Y.dim → δ Z = m * δ Y) := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero] at hm
    have : Subsingleton Z := ⟨fun x y => hj ((hm x).trans (hm y).symm)⟩
    simp [Z.dim_eq_zero_iff.mpr this, hδ.zero_of_subsingleton Z]
  | succ m ih =>
    rw [pow_succ'] at hm
    obtain ⟨f, hf⟩ := lift i hi ((N ^ m).comp j) (fun x => he _ (hm x))
    let K := Z.sub f.ker
    let k0 : K.Hom Z := ⟨f.ker.toSubmodule.subtype, by intro; rfl⟩
    have hp (x : K) : (N ^ m) (j (k0 x)) = 0 := by
      have : f (k0 x) = 0 := x.property
      exact (hf (k0 x)).symm.trans (by rw [this, map_zero])
    obtain ⟨hd, hs⟩ := ih (j.comp k0) (hj.comp Subtype.val_injective) hp
    let d := Module.finrank k (LinearMap.range f.toLinearMap)
    have hlt : d ≤ Y.dim := Submodule.finrank_le _
    have hsum : d + K.dim = Z.dim := f.toLinearMap.finrank_range_add_finrank_ker
    rw [Nat.succ_mul]
    refine ⟨by omega, fun h => ?_⟩
    have surj : Surjective f.toLinearMap :=
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (show d = Y.dim by omega))
    have ses : K.SES Z Y := by
      refine ⟨k0, f, Subtype.val_injective, surj, fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, ?_⟩⟩
      rintro ⟨x, rfl⟩
      exact x.property
    rw [hδ ses, hs (by omega), Nat.cast_succ, add_mul, one_mul]

/-- If ker(N) is covered by a subrepresentation of minimal possible dimension,
an additive invariant on the whole representation is the nilpotence exponent
times the invariant on that subrepresentation. -/
theorem nilpotent (hδ : IsAdditive δ) (N : X.Hom X) (m : ℕ)
    (hn : N ^ m = 0) (i : Y.Hom X) (hi : Injective i)
    (he : ∀ x, N x = 0 → x ∈ Set.range i)
    (hd : X.dim = m * Y.dim) :
    δ X = m * δ Y :=
  (aux hδ N i hi he X.idHom injective_id m (by rw [hn]; intro; rfl)).2 hd

