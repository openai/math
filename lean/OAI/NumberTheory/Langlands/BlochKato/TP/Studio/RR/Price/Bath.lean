module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Drench
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Dip

/-!
# Dip for a null seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A] [Clear E A]
variable [Fine K] [HaveEdgeGeometry]
  {R : Rates K} {t : Weight} {W : Box (Pole K) → Pebble E A}

theorem Price.dip (h : Price (coin R) t W) {i j : ℕ} (ne : i ≠ j)
    {p} (hs : Hush R p) (hp : 0 < p) :
    Dip t W (t.drench i j p) (soak W i j p) ⟨i,j,ne⟩ p.Grip p.mass p.flip.mass where
  rwW := h.toRect
  rwV := h.soak_rect ne hs
  fall := by
    refine ⟨?_, ?_, ?_,rfl,rfl⟩
    · change t.w i = _
      simp [t.drench_i ne]
    · change t.w j = _
      simp [t.drench_j ne]
    · intro k hk
      simp only [Chair.list, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact (t.drench_other hk.1 hk.2 p).symm
  fireL := (fire_grip hp).1
  fireR := (fire_grip hp).2
  sub _ := sieve_le
  pull := h.soak_pull ne hs
  hit _ _ g _ := sieve_hit g

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
