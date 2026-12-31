module

public import OAI.NumberTheory.Langlands.BlochKato.Incr
public import OAI.NumberTheory.Langlands.BlochKato.Cok

/-!
# Projection laws

Vertical billing, and prefix cokernel projection. We package the
pointwise comparison as upper/lower lines: exact upper even with own
prefix triangle; lower with bounded error even with whole upper triangle.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Section Fam _root_.MeasureTheory

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {p : Nat.Primes} {M N : F.Model} {R : Radar F}

/-- Exact upper line. -/
def TipBound (R : Radar F) (p : Nat.Primes) (x : F.Generic) (M N : F.Model) :=
  ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → ∀ {t}, 0 ≤ t →
    cok (R.j p z) p s (M.tip x) (N.tip x) t ≤ e+ (t/s) * e+ (R.incr z s x M N)

structure ProjectionLaws (R : Radar F) : Prop where
  upper {p : Nat.Primes} (hp : p ∈ B.good) {M N : F.Model} (h : Move M N) {x} (hx : F.Regular x) :
    TipBound R p x M N
  lower {p : Nat.Primes} (hp : p ∈ B.good) {M N : F.Model} (h : Move M N) {x} (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s →
      Below s (fun t => loss (R.j p z) (M.tip x) (N.tip x)
        (F.triangle p s t N.val)) (e+ (R.incr z s x M N))
  vertical {M N : F.Model} (hm : M.Tame) (hn : N.Tame)
    {f} (hf : 0 ≤ f) (h : Near (B.rel f) M N) :
      (∫ y, Age.u y * Gauge.delta R.rel M N y ∂TimeGroup.kappa G) =
        N.charges true - M.charges true

lemma TipBound.top (h : TipBound R p ⊤ M N) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s → ∀ {t}, 0 ≤ t →
      cok (R.j p z) p s M.val N.val t ≤ e+ (t/s) * e+ (R.incr z s ⊤ M N) := by
  simpa [TipBound] using h

lemma ProjectionLaws.below [F.Sound] [RRAPI] (pr : ProjectionLaws R)
    (hp : p ∈ B.good) (h : Move M N) :
    ∀ᵐ z ∂legMeasure G p, ∀ {s}, 0 < s →
      Below s (cok (R.j p z) p s M.val N.val) (e+ (R.incr z s ⊤ M N)) := by
  simpa using! pr.lower hp h F.rr.regular_top

end OAI.NumberTheory.Langlands.BlochKato.Transverse
