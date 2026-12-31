module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Drench

/-!
Distinct-edge subtraction by intersection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

variable [Fine K] [HaveEdgeGeometry] {R : Rates K} {p : Seam K}
variable {k l : ℕ} {x y : Pole K}

namespace Price

variable (h : Price (coin R) t W) (ne : i ≠ j) (hs : Hush R p)

include h in
omit [Fine K] [HaveEdgeGeometry] in
theorem showsSoak (ik : i ≠ k) (jk : j ≠ k)
    (g : Glass ((t.atBox C).w k) x y) (le : B ≤ C) (e : B k = C k) :
    Shows (W (cut C k x)) (W (cut C k y))
      (soak W i j p B) (soak W i j p (cut B k y)) :=
  h.toRect.showsSieve ik jk g le e (fun _ _ r => ⟨r.left,r.right⟩)

include h ne hs

theorem cross_pane (kl : k ≠ l) (ik : i ≠ k) (jk : j ≠ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    soak W i j p B ⊓ pane W B k l x y = pane (soak W i j p) B k l x y := by
  obtain ⟨z,g⟩ := glass ((t.atBox B).w k) hx
  have m := (h.showsSoak (p := p) ik jk g le_rfl rfl).pull
    (h.toRect.shows g (cut_le hy) (cut_away kl.symm))
  unfold pane
  rw [sup_comm, m, inf_comm, h.soak_pull ne hs (cut_le hy)]
  rw [inf_comm, h.soak_pull ne hs (cut_le hx), sup_comm]

theorem cross_sieve {te : Pole K → Pole K → Prop} (kl : k ≠ l)
    (diff : (i ≠ k ∧ j ≠ k) ∨ (i ≠ l ∧ j ≠ l)) (nn : ∀ x y, te x y → 0 ≤ x ∧ 0 ≤ y) :
    sieve (soak W i j p) k l te B = soak W i j p B ⊓ sieve W k l te B := by
  have g x y (r : te x y) :
      soak W i j p B ⊓ pane W B k l x y = pane (soak W i j p) B k l x y := by
    obtain ⟨hx,hy⟩ := nn x y r
    rcases diff with d|d
    · exact h.cross_pane ne hs kl d.1 d.2 hx hy
    rw [pane_swap, h.cross_pane ne hs kl.symm d.1 d.2 hy hx, pane_swap]
  refine le_antisymm (le_inf sieve_le (le_sieve.mpr
    ⟨sieve_le.trans sieve_le, fun x y r => ?_⟩)) (le_sieve.mpr ⟨inf_le_left, ?_⟩)
  · exact (sieve_hit r).trans ((g x y r).ge.trans inf_le_right)
  intro x y r
  rw [← g x y r]
  exact inf_le_inf le_rfl (sieve_hit r)

theorem cross {q : Seam K} (kl : k ≠ l)
    (diff : (i ≠ k ∧ j ≠ k) ∨ (i ≠ l ∧ j ≠ l)) :
    soak (soak W i j p) k l q B = soak W i j p B ⊓ soak W k l q B :=
  h.cross_sieve ne hs kl diff (fun _ _ r => ⟨r.left,r.right⟩)

end Price

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
