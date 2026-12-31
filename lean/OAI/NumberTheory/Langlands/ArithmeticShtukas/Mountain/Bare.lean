module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BeaconAPI

/-!
# Unnormalized visibility (P5, vert:visibility)

An aperture operation has a natural normalization factor, not necessarily
applied at the categorical level. Charge raw values extensionally, but
include the factor when computing path-ranks. Thus can transfer visibility
without keeping track of a scalar-action ("dress") through moves.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Detect.Signal

variable {C : TriCat.{0}}

/-- Quantitative visibility for a *bare* bow with normalization factor
`s`. `c`: cost, `R`: threshold, `l`: phase margin. -/
def BareBeam (P : ℝ → Price C) (G : Grid) (a : Bow C)
    (f : C → ℝ) (s R c l : ℝ) : Prop :=
  ∀ (i j : ℕ), 0 < j → R * (256*j)^G.g ≤ G.b^i →
    ∀ ⦃p X⦄, (P (G.b^i)).Icc (p+l) (p+1-l) X →
    |f X| ≤ (c * 2^i) * s^j * ρ (P (G.b^i)) a j p X

/-- There is *some* quantitative visibility with margin `7/16`. -/
def BareBeacon (P : ℝ → Price C) (G : Grid) (a : Bow C)
    (f : C → ℝ) (s : ℝ) : Prop :=
  ∃ R c, BareBeam P G a f s R c (7/16)

variable {P : ℝ → Price C} {G : Grid} {a : Bow C} {s : ℝ}
variable {f g : C → ℝ}

lemma BareBeacon.add (h : BareBeacon P G a f s) (k : BareBeacon P G a g s) :
    BareBeacon P G a (f+g) s := by
  obtain ⟨R, c, h⟩ := h
  obtain ⟨S, d, k⟩ := k
  refine ⟨max R S, c+d, ?_⟩
  intro i j hj ok p X narrow
  have hf := h i j hj ((mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans ok)
    narrow
  have kg := k i j hj ((mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)).trans ok)
    narrow
  simp only [Pi.add_apply, add_mul]
  exact (abs_add_le ..).trans (add_le_add hf kg)

lemma BareBeacon.zero : BareBeacon P G a 0 s :=
  ⟨0, 0, fun _ _ _ _ _ _ _ => by simp⟩

lemma BareBeacon.smul (h : BareBeacon P G a f s) (r : ℝ) :
    BareBeacon P G a (r • f) s := by
  obtain ⟨R, c, h⟩ := h
  refine ⟨R, |r| * c, ?_⟩
  intro i j hj ok p X narrow
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc |r|, mul_assoc |r|, mul_assoc |r|]
  exact mul_le_mul_of_nonneg_left (h i j hj ok narrow) (abs_nonneg _)

variable {R c l : ℝ}

lemma BareBeam.restrict (h : BareBeam P G a f s R c l) {S k : ℝ}
    (r : R ≤ S) (w : l ≤ k) : BareBeam P G a f s S c k := by
  intro i j hj ok p X narrow
  exact h i j hj ((mul_le_mul_of_nonneg_right r (by positivity)).trans ok)
    ⟨fun _ e => narrow.1 (e.trans_le (by gcongr)), (P _).low_mono narrow.2 (by gcongr)⟩

open Filter Topology

lemma BareBeam.limit {I : Type*} {L : Filter I} [L.NeBot] {z : I → C → ℝ}
    (h : ∀ᶠ i in L, BareBeam P G a (z i) s R c l)
    (e : ∀ X, Tendsto (z · X) L (𝓝 (f X))) :
    BareBeam P G a f s R c l := by
  intro i j hj ok p X narrow
  exact le_of_tendsto ((e X).abs) (h.mono fun _ hi => hi i j hj ok narrow)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
