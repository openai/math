module

public import OAI.ArithmeticGeometry.Langlands.LAND.Proto

/-! # A sequence of pressures along dyadic bit-lengths -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open Probability.Langlands


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type}

def peak (p : ℕ → Equiv.Perm I → ℝ → ℝ) (σ : Equiv.Perm I) (t : ℝ) : ℝ :=
  limsup (fun j ↦ p j σ t) atTop

structure Profile (r : Ruler E) (y : I → E) (p : ℕ → Equiv.Perm I → ℝ → ℝ) : Prop where
  nn (j σ t) : 0 ≤ p j σ t
  tail (σ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t → p j σ t ≤ roof (r.C/2 * travel y σ + δ) t
  swaps (σ k a b) : Swaps y σ k a b →
    peak p σ 0 = r.s k (b-a) * normalCall 1 0

structure Late (r : Ruler E) (y : I → E) (p : ℕ → Equiv.Perm I → ℝ → ℝ)
    (H δ : ℝ) (n : ℕ) : Prop where
  hp : Profile r y p
  hH : 0 < H
  hd : 0 < δ
  tail (σ t) (ht : 0 ≤ t) : p (2*n) σ t ≤ roof (r.C/2 * travel y σ + δ) t
  near (σ t) (ht : 0 ≤ t) (ht' : t ≤ 4*H) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ t ∧ t ≤ u + δ/4 ∧ p (2*n) σ u ≤ peak p σ u + δ/4


variable {r : Ruler E} {y : I → E} {p : ℕ → Equiv.Perm I → ℝ → ℝ}
    {H δ : ℝ} {n : ℕ}

lemma Profile.bound (hp : Profile r y p) (σ t) (ht : 0 ≤ t) :
    atTop.IsBoundedUnder (· ≤ ·) (fun j ↦ p j σ t) :=
  ⟨_, (hp.tail σ 1 one_pos).mono fun _ h ↦ h t ht⟩

lemma Profile.peak_le (hp : Profile r y p) (σ t) {d : ℝ}
    (h : ∀ᶠ j in atTop, p j σ t ≤ d) : peak p σ t ≤ d :=
  limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ ↦ hp.nn _ _ _)) h

lemma Profile.late [Finite I] (hp : Profile r y p) (hH : 0 < H) (hd : 0 < δ) :
    ∀ᶠ n in atTop, Late r y p H δ n := by
  let e := δ/4
  have he : 0 < e := by unfold e; positivity
  let g (i : Fin (⌊4*H/e⌋₊ + 1)) := (i.val : ℝ)*e
  have ev : ∀ᶠ j in atTop, ∀ σ i, p j σ (g i) < peak p σ (g i) + e := by
    refine eventually_all.mpr fun σ ↦ eventually_all.mpr fun i ↦ ?_
    exact eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he)
      (hp.bound σ _ (by unfold g; positivity))
  have tend : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  filter_upwards [tend.eventually ev, tend.eventually (eventually_all.mpr fun σ ↦ hp.tail σ δ hd)]
    with n near tail
  refine ⟨hp,hH,hd,tail,fun σ t ht ht' ↦ ?_⟩
  let i : Fin (⌊4*H/e⌋₊ + 1) := ⟨⌊t/e⌋₊,Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right ht' he.le))⟩
  refine ⟨g i, by unfold g; positivity, (le_div_iff₀ he).mp
    (Nat.floor_le (by positivity)), ?_, (near σ i).le⟩
  have h := (div_le_iff₀ he).mp (Nat.lt_floor_add_one (t/e)).le
  rw [add_mul, one_mul] at h
  exact h

end OAI.ArithmeticGeometry.Langlands.LAND
