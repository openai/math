module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing
public import OAI.NumberTheory.Langlands.BlochKato.Mirror

/-!
# Turning solar calibration

A positive, asymptotically bounded change of units preserves all the
point-of-hearing calibration hypotheses. When coupled with inversion
of relative leg positions this permits use of the checked leg list.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands.Cov EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {I : Type} {U : UFrame I} {X : I → Geo finiteKit}
  {Ω Ω' : I → Type}
  {e : ∀ i, Eye (X i) (Ω i)}
  {f : ∀ i, Ω' i → Ω i} {w : ∀ i, Ω' i}
  {b : ∀ i, Ω' i → ℝ} {b₀ r : ℝ}

section
variable {κ : Type} {E : κ → Type} {W : I → Type}
  [∀ i, CommRing (W i)] [∀ i, Finite (W i)] {c : Tapestry E W X}

theorem WeighsAt.change (h : WeighsAt U.f r c e (fun i => f i (w i))) (pos : 0 < b₀)
    (hb : Tendsto (fun i => b i (w i)) U.f (𝓝 b₀)) :
    WeighsAt U.f r c (fun i => (e i).change (f i) (b i)) w := by
  intro m _ _ S P Q t t₀ pos' ht
  have h' := hb.mul (h S P Q (div_pos pos' pos) (ht.div hb pos.ne'))
  rw [← mul_assoc, mul_div_cancel₀ _ pos.ne'] at h'
  exact h'

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem RingsAt.change {S : Stack E m} {T : Stack E n} {A M}
    (h : RingsAt U.f r c e (fun i => f i (w i)) S T A M) (pos : 0 < b₀)
    (hb : Tendsto (fun i => b i (w i)) U.f (𝓝 b₀)) :
    RingsAt U.f r c (fun i => (e i).change (f i) (b i)) w S T A M := by
  intro t ht a a₀ pos' ha
  have h' := hb.mul (h ht (mul_pos (inv_pos.mpr pos) pos') ((hb.inv₀ pos.ne').mul ha))
  rw [← mul_assoc, mul_left_comm b₀, mul_inv_cancel_left₀ pos.ne'] at h'
  apply h'.congr
  intro i
  dsimp [Eye.change]
  have eq :
      (b i (w i))⁻¹ •
        (Tone.single (graph (A i)).mulVec (a i) : Tone (Strip (W i) (m ⊕ n))) =
      Tone.single (graph (A i)).mulVec ((b i (w i))⁻¹ * a i) := by
    ext x y; simp [Tone.single]
  rw [mul_sub, eq]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {P : Pattern C D} {k : I → ℕ}

theorem Hears.change {pick : Crayon D k} {c : Loom P k X} {L : LegList C k}
    (h : Hears P U k r pick c e (fun i => f i (w i)) L) (pos : 0 < b₀)
    (hb : Tendsto (fun i => b i (w i)) U.f (𝓝 b₀))
    (hr : ∀ᶠ i in U.f, Resolves ((e i).change (f i) (b i))) :
    Hears P U k r pick c (fun i => (e i).change (f i) (b i)) w L where
  resolves := hr
  weighs := h.weighs
  atSite := h.atSite.change pos hb
  base := h.base
  leg hm := (h.leg hm).imp (fun ha => RingsAt.change ha pos hb)

theorem LegList.check_atPos (w : ∀ i, TimeGroup (C.G (k i))) :
    (atPos U k w).check = atPos U k (fun i => (w i)⁻¹) := by
  funext g z
  apply propext
  constructor
  · rintro ⟨e,hz,ht⟩
    refine ⟨?_, by simpa using hz, by simpa using ht.inv⟩
    funext i
    rw [C.record_inv, congrFun e i, inv_inv]
  · rintro ⟨rfl,hz,ht⟩
    exact ⟨by simp, by simp [hz], by simpa using ht.inv⟩

theorem LegList.check_around {p : Nat.Primes} (w : ∀ i, PhasePair (C.G (k i)) p) :
    (around U k w).check = around U k (fun i => (w i).swap) := by
  funext g z
  change (∃ n : ℤ, (atPos U k (fun i => C.leg (k i) n (w i))).check g z) = _
  simp_rw [check_atPos]
  unfold around Reel.leg
  simp_rw [← phaseLeg_swap]
  apply propext
  constructor
  · rintro ⟨n,hn⟩; exact ⟨-n,hn⟩
  · rintro ⟨n,hn⟩; exact ⟨-n, by simpa⟩

end OAI.NumberTheory.Langlands.BlochKato.Cal
