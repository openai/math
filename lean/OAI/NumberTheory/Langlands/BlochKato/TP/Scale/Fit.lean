module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.RadiusPi
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Bundling finite-stage conditions for pulse modules
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Set
variable {M : ℕ} {u v C : ℝ}
variable {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
variable {P : ℝ → Set V}

variable (E V) in
/-- Good reduction modulo a dividing M, with controlled size. -/
structure Fits (M : ℕ) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  clear : ∀ a b : ℕ, a*b ∣ M → ∀ x : V, a • x = 0 → ∃ y, b • y = x
  cost : ∀ a : ℕ, a ∣ M →
    E.h univ {x : V | ∃ y, a • y = x} ≤ ENNReal.ofReal (u * Real.log a)

variable {V' : Type} [AddCommGroup V'] [Module E.R V']

-- Pullback for costs.
private theorem h_le_preimage (f : V →ₗ[E.R] V')
    (S : Set V) (S' : Set V') (h : ∀ x, f x ∈ S' → x ∈ S) :
    E.h univ S ≤ E.h univ S' := by
  apply E.h_le.mpr
  intro x _
  refine le_trans (E.valid.anti ?_) (E.le_h (mem_univ (f x)) S')
  intro m hm
  exact h _ (by rw [E.equivar_linearMap]; exact hm)


theorem Fits.pull (f : V' →ₗ[E.R] V) (hf : Bijective f) (h : Fits E V M u) :
    Fits E V' M u where
  nonneg := h.nonneg
  clear a b d x hx := by
    obtain ⟨y,k⟩ := h.clear a b d (f x) (by rw [← map_nsmul,hx,map_zero])
    obtain ⟨y,rfl⟩ := hf.2 y
    exact ⟨y,hf.1 (by rw [map_nsmul,k])⟩
  cost a d := by
    refine (h_le_preimage f _ _ ?_).trans (h.cost a d)
    rintro x ⟨y,k⟩
    obtain ⟨y,rfl⟩ := hf.2 y
    exact ⟨y,hf.1 (by rw [map_nsmul,k])⟩

theorem Radius.pull (f : V' →ₗ[E.R] V) (hf : Bijective f)
    (h : Radius E M v C P) :
    Radius E M v C (fun r => f ⁻¹' P r) where
  nonneg := h.nonneg
  one_le := h.one_le
  zero := by simpa using h.zero
  stable hr m x hx := by
    rw [mem_preimage,E.equivar_linearMap]
    exact h.stable hr m hx
  mono hr k _ hx := h.mono hr k hx
  add hr x y hx hy := by
    rw [mem_preimage,map_add]
    exact h.add hr hx hy
  zsmul hr n hn _ hx := by
    rw [mem_preimage,map_zsmul]
    exact h.zsmul hr n hn hx
  detect hr n hn k x hx := hf.1 (by
    rw [mem_preimage,map_nsmul] at hx
    rw [map_nsmul,map_zero,h.detect hr hn k _ hx])
  cover hp hd _ hH := by
    refine (h_le_preimage f _ _ ?_).trans (h.cover hp hd hH)
    rintro x ⟨y,k⟩
    obtain ⟨y,rfl⟩ := hf.2 y
    exact ⟨y,by rw [mem_preimage,map_sub,map_nsmul]; exact k⟩

variable {I : Type} [Finite I] {X : I → Type} [∀ i, AddCommGroup (X i)]
  [∀ i, Module E.R (X i)]

open Point in
theorem Fits.pi (hM : 0 < M) {u : I → ℝ} (h : ∀ i, Fits E (X i) M (u i)) :
    Fits E (∀ i, X i) M (∑ᶠ i, u i) where
  nonneg := by
    let := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun i _ => (h i).nonneg
  clear a b d x hx := by
    choose y k using fun i => (h i).clear a b d (x i) (congrFun hx i)
    exact ⟨y,funext k⟩
  cost a hd := by
    let := Fintype.ofFinite I
    rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
    refine Force.h_le fun x _ => ?_
    have hi (i : I) : E.Force (u i * Real.log a) (fun m => ∃ y, a • y = m • x i) := by
      have : 1 ≤ (a:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hM
      exact Force.of_h (mul_nonneg (h i).nonneg (Real.log_nonneg this))
        ((h i).cost a hd) (mem_univ (x i))
    exact (Force.pi hi).imp fun _ g => ⟨fun i => (g i).choose, funext fun i => (g i).choose_spec⟩



private def piIso (A : ∀ i, Submodule E.R (X i)) :
    Submodule.pi univ A ≃ₗ[E.R] (∀ i, A i) where
  toFun x i := ⟨_,x.property i trivial⟩
  invFun y := ⟨fun i => y i,fun i _ => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Fits.pi_sub (hM : 0 < M) {A : ∀ i, Submodule E.R (X i)} {u : I → ℝ}
    (h : ∀ i, Fits E (A i) M (u i)) :
    Fits E (Submodule.pi univ A) M (∑ᶠ i, u i) :=
  Fits.pull (piIso A) (piIso A).bijective (Fits.pi hM h)

theorem Radius.pi_sub (hM : 0 < M) (hc : 1 ≤ C)
    {A : ∀ i, Submodule E.R (X i)} {v : I → ℝ} {P : ∀ i, ℝ → Set (X i)}
    (h : ∀ i, Radius E M (v i) C (fun r => (A i).subtype ⁻¹' P i r)) :
    Radius E M (∑ᶠ i, v i) C
      (fun r => (Submodule.pi univ A).subtype ⁻¹' {x | ∀ i, x i ∈ P i r}) :=
  Radius.pull (piIso A).toLinearMap (piIso A).bijective (Radius.pi hM hc h)
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
