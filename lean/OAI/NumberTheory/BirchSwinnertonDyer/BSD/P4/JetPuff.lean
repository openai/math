module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Puff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Precip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Steam

/-!
# Integral representatives in white coordinates of de Rham columns and rows
on leg slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Module Filter
variable {p : Nat.Primes}

namespace Vapor

variable (A : Primary) (a b : ℝ) (τ : ℕ) (c : ℝ)

def RepCol (v : A.dR p) (u : A.obj.ι → Brume p) : Prop :=
  ∀ k, of p a b τ (u k) = col A a b τ c v k ()

def RepRow (l : Dual ℚ_[p] (A.dR p)) (u : A.obj.ι → Brume p) : Prop :=
  ∀ k, of p a b τ (u k) = row A a b τ c l () k

lemma eventually_repCol (v : A.dR p) :
    ∀ᶠ n : ℕ in atTop, ∃ u, RepCol A a b τ c ((p ^ n : ℕ) • v) (Brume.ofMist p ∘ u) := by
  filter_upwards [eventually_matrixMist _ (hasMist_col A a b τ c v)] with n h
  obtain ⟨x,e⟩ := h
  refine ⟨fun k => x k (), fun k => ?_⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (R := Vapor p a b τ), Nat.cast_pow,
    show ((p:ℕ) : Vapor p a b τ) = p from rfl, e]
  rfl

lemma eventually_repRow (l : Dual ℚ_[p] (A.dR p)) :
    ∀ᶠ n : ℕ in atTop, ∃ u, RepRow A a b τ c ((p ^ n : ℕ) • l) (Brume.ofMist p ∘ u) := by
  filter_upwards [eventually_matrixMist _ (hasMist_row A a b τ c l)] with n h
  obtain ⟨x,e⟩ := h
  refine ⟨fun k => x () k, fun k => ?_⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (R := Vapor p a b τ), Nat.cast_pow,
    show ((p:ℕ) : Vapor p a b τ) = p from rfl, e]
  rfl

variable {A a b τ c}
variable {v : A.dR p} {l : Dual ℚ_[p] (A.dR p)} {u w : A.obj.ι → Brume p}

lemma RepRow.nsmul (h : RepRow A a b τ c l w) (n : ℕ) :
    RepRow A a b τ c (n • l) (n • w) := by
  intro k
  rw [Pi.smul_apply, map_nsmul, map_nsmul, h]
  rfl

lemma dot_rep (hu : RepCol A a b τ c v u) (hw : RepRow A a b τ c l w)
    (hb : b ≤ c) :
    of p a b τ (dotProduct w u) = algebraMap _ _ (l v) := by
  unfold RepCol RepRow at *
  simpa only [dotProduct, map_sum, map_mul, hu, hw, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Algebra.algebraMap_eq_smul_one] using
    congrArg (fun z => z () ()) (row_col A a τ v l hb)

variable {κ : Type} [Fintype κ] (d : Basis κ ℚ_[p] (A.dR p))
variable {U W : κ → A.obj.ι → Brume p}

lemma sum_rep (n : ℕ)
    (hu : ∀ m, RepCol A a b τ c (n • d m) (U m))
    (hw : ∀ m, RepRow A a b τ c (n • d.coord m) (W m))
    (hb : b ≤ c) (k j) :
    of p a b τ (∑ m, U m k * W m j) =
      of p a b τ (if k = j then (n*n : ℕ) else 0) := by
  have e : ∑ m, col A a b τ c (n • d m) * row A a b τ c (n • d.coord m) = n • n • 1 := by
    simp_rw [map_nsmul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum]
    rw [sum_col_row A a τ hb]
  unfold RepCol RepRow at *
  simp only [map_sum, map_mul, hu, hw]
  have h := congrArg (fun z => z k j) e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply,
    Matrix.one_apply] at h
  refine h.trans ?_
  split <;> simp

end Vapor

namespace Sense
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Preadditive LegTwist
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps : List (Cut (STw p I))} {i : I}

lemma Killed.moored_leg {l} (h : S.Killed ps (legCut i l)) : S.Moored ps i :=
  (S.moored_leg i l).res (by simp [h])

variable {A : Primary} {a b c : ℝ} {τ : ℕ}
variable {hab : a ≤ b} (hk : S.Killed ps (legCut i (τ • Leg.strip hab)))
variable (bg : Option (Wrd I))
variable {u w : A.obj.ι → Brume p}
variable {v : A.dR p} {l : Dual ℚ_[p] (A.dR p)}

lemma waft_eq (hu : Vapor.RepRow A a b τ c l u) (hw : Vapor.RepRow A a b τ c l w) :
    S.waft (.ins (.plus A) i c) bg (by simp) hk.moored_leg u =
      S.waft _ bg (by simp) hk.moored_leg w :=
  S.waft_congr _ _ _ _ (fun k => S.brume_eq_of_vapor _ _ (hk _) ((hu k).trans (hw k).symm))

lemma puff_waft_rep
    (hu : Vapor.RepCol A a b τ c v u) (hw : Vapor.RepRow A a b τ c l w)
    (hb : b ≤ c) {n : ℕ} (hn : l v = n) :
    S.puff (.ins (.plus A) i c) bg (by simp) hk.moored_leg u ≫
      S.waft (.ins (.plus A) i c) bg (by simp) hk.moored_leg w =
      n • 𝟙 _ := by
  rw [puff_waft]
  have h : Vapor.of p a b τ (dotProduct w u) = Vapor.of p a b τ (n • 1) := by
    rw [Vapor.dot_rep hu hw hb, hn]; simp
  refine (S.brume_eq_of_vapor _ _ (hk _) h).trans ?_
  rw [map_nsmul, map_one]
  rfl

lemma sum_waft_puff_rep
    {κ : Type} [Fintype κ] (d : Basis κ ℚ_[p] (A.dR p)) (n : ℕ)
    {U W : κ → A.obj.ι → Brume p}
    (hu : ∀ m, Vapor.RepCol A a b τ c (n • d m) (U m))
    (hw : ∀ m, Vapor.RepRow A a b τ c (n • d.coord m) (W m))
    (hb : b ≤ c) :
    ∑ m, S.waft (.ins (.plus A) i c) bg (by simp) hk.moored_leg (W m) ≫
      S.puff (.ins (.plus A) i c) bg (by simp) hk.moored_leg (U m) =
      (n*n) • 𝟙 _ := by
  let wht := S.white (.ins (.plus A) i c) bg (by simp) hk.moored_leg
  refine wht.ι_ext fun j => wht.π_ext fun k => ?_
  rw [comp_sum, sum_comp, comp_nsmul, Category.comp_id, nsmul_comp]
  have h := S.brume_eq_of_vapor (bg.getD 1) hk.moored_leg (hk _) (Vapor.sum_rep d n hu hw hb k j)
  rw [map_sum] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    unfold wht
    rw [ι_waft_assoc, Category.assoc, puff_π, map_mul]
    rfl
  · split
    · subst k
      rw [wht.ι_π, ← nsmul_one, map_nsmul, map_one]; rfl
    · rw [wht.ι_π_ne (Ne.symm ‹_›), smul_zero, map_zero]

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
