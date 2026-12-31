module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria

/-! # Restricting retained primes -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire

open Filter Packet

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {Q : EpochWire R G} {m m' : PrimeMotion P G} {w : ℝ}

lemma Budget.restrict {b : Cell G} {d : ℝ} {X Y : ℝ → ℝ → Q.bundle.Cut}
    (h : Q.Budget m b d X Y)
    (hs : m'.retained ⊆ m.retained) (he : ∀ p ∈ m'.retained, m'.h p = m.h p) :
    Q.Budget m' b d X Y := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [h] with n hn p hp t
  simpa only [mask, he p hp] using hn p (hs hp) t

lemma Good.restrict (h : Q.Good m w)
    (hs : m'.retained ⊆ m.retained) (he : ∀ p ∈ m'.retained, m'.h p = m.h p) :
    Q.Good m' w := by
  refine ⟨h.toReady, fun M => ?_⟩
  obtain ⟨adm, hf, h⟩ := h.close M
  refine ⟨adm, hf, ?_⟩
  intro x y hx hy ax ay b d hd
  obtain ⟨hearly, hlate⟩ := h x y hx hy ax ay b d hd
  exact ⟨fun hm => (hearly hm).restrict hs he, fun hm => (hlate hm).restrict hs he⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire
