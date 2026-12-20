module
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.HeckeWeil.AR.Bary
public import OAI.NumberTheory.HeckeWeil.AR.Flat

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Screen

open AR Web
open scoped BigOperators

section
variable {X : Type*} [Cone X] {S : Set X} {ι : Type*} [Fintype ι] [Nonempty ι]

open scoped RealCat in
lemma pair_bar (hs : MaxFlat S) {x : ι → X} {z : X}
    (hx : ∀ i, x i ∈ S) (hz : z ∈ S) :
    pair (bar x) z = 𝔼 i, pair (x i) z := by
  rw [← real_bar]
  apply (bar_rel (fun a b => a ∈ S ∧ pair a z = b) _ _ (fun i => ⟨hx i, rfl⟩)).2
  · exact (hs.closed.preimage continuous_fst).inter
      (isClosed_eq (by fun_prop) continuous_snd)
  · rintro a _ ⟨ha, rfl⟩ b _ ⟨hb, rfl⟩ t
    refine ⟨hs.flat.geoconvex ha hb t, ?_⟩
    rw [chord_eq_cadd, hs.flat.linear (hs.flat.dil_mem ha _) (hs.flat.dil_mem hb _) hz,
      pair_dil_left (sub_nonneg.mpr t.2.2), pair_dil_left t.2.1, real_chord]

lemma pair_bars (hs : MaxFlat S) {x y : ι → X}
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    pair (bar x) (bar y) = 𝔼 i, 𝔼 j, pair (x i) (y j) := by
  rw [pair_bar hs hx (bar_mem hs.closed hs.flat.geoconvex hy)]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [pair_comm, pair_bar hs hy (hx i)]
  simp only [pair_comm]

/-- If the differences are pairwise orthogonal with common squared
norm `d`, their average has squared norm `d / card`. -/
lemma dist_sq_bar [DecidableEq ι] (hs : MaxFlat S) {x y : ι → X}
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S)
    (d : ℝ) (orth : ∀ i j, pair (x i) (x j) + pair (y i) (y j)
      - pair (x i) (y j) - pair (y i) (x j) = if i = j then d else 0) :
    dist (bar x) (bar y) ^ 2 = d / Fintype.card ι := by
  calc
    _ = pair (bar x) (bar x) + pair (bar y) (bar y)
        - pair (bar x) (bar y) - pair (bar y) (bar x) := by
      rw [pair_comm (bar y) (bar x)]
      unfold pair
      simp only [dist_self]
      ring
    _ = _ := by
      rw [pair_bars hs hx hx, pair_bars hs hy hy, pair_bars hs hx hy, pair_bars hs hy hx]
      simp only [← Finset.expect_add_distrib, ← Finset.expect_sub_distrib, orth]
      have hh (i : ι) : (𝔼 j, if i = j then d else 0) = d / Fintype.card ι := by
        rw [Fintype.expect_eq_sum_div_card]; simp
      simp [hh]

lemma dil_bar (s : ℝ) (x : ι → X) :
    dil s (bar x) = bar (fun i => dil s (x i)) :=
  map_bar (by fun_prop) (dil_chord s) x

end

variable {F : Frame} {A B : F} {W : Web F}

lemma bar_ten [CompleteCat W] {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → W A) (y : ι → W B) :
    bar (fun i => x i ⊗ᵍ y i) = bar x ⊗ᵍ bar y :=
  (map_bar₂ (f := fun (a : W A) (b : W B) => a ⊗ᵍ b)
    (@continuous_ten F A B W) (@ten_chord F A B W _) x y).symm

variable [Lat W] [TrivialCenter W]

lemma pair_ten (x : W A) (y : W B) (x' : W A) (y' : W B) :
    pair (x ⊗ᵍ y) (x' ⊗ᵍ y') =
      pair x x' + pair y y' + len x * len y' + len y * len x' :=
  pair_ten_left_dev (center_dev _) (center_dev _) x' y'

lemma ten_flat [Conic W] {S : Set (W A)} {T : Set (W B)}
    (hs : ConeFlat S) (ht : ConeFlat T) :
    ConeFlat (Set.image2 (· ⊗ᵍ ·) S T) where
  zero_mem := ⟨_, hs.zero_mem, _, ht.zero_mem, by simp⟩
  dil_mem := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ t
    exact ⟨_, hs.dil_mem hx t, _, ht.dil_mem hy t, ten_dil ..⟩
  cadd_mem := by
    rintro _ _ ⟨_, h, _, g, rfl⟩ ⟨_, j, _, k, rfl⟩
    exact ⟨_, hs.cadd_mem h j, _, ht.cadd_mem g k, ten_cadd ..⟩
  linear := by
    rintro _ _ _ ⟨_, a, _, d, rfl⟩ ⟨_, b, _, e, rfl⟩ ⟨_, c, _, f, rfl⟩
    simp only [← ten_cadd, pair_ten, len_cadd, hs.linear a b c, ht.linear d e f]
    ring

end OAI.NumberTheory.HeckeWeil.G.Screen
