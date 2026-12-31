module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Rough

/-!
# Broad slit criterion for later ultraproduct
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage


variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] {I C : Type}
    (X : Stage K I C) (w : Shape I) (v : Magazine C) (i j : I)

/-- Broad rough axioms sufficient for our bridge. Parameter S only used for Covers. -/
structure Streak (S : Site K) (slit : Light K → X.L) : Prop where
  mono {F G} (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
      (le : F ≤ G) : slit F ≤ slit G
  packet {F} (hf : S.Covers (w i) (w j) F) (k c) (A : Light K) (ha : A.mass ≤ v c) :
    rk (slit F ⊓ X.packet k c A) = rk (slit F) * rk (X.packet k c A)
  slide (c) (A F Y : Light K) (ha : A.mass ≤ v c) (hf : F.mass ≤ v c)
      (hy : S.Covers (w i) (w j) Y) (h : A.Clears F Y) :
    X.packet i c A ⊓ slit Y ≤ X.packet j c F ⊔ slit 0

/-- Also independent of rail-only built cuts. -/
structure Stripe (S : Site K) (slit : Light K → X.L) : Prop
    extends X.Streak w v i j S slit where
  free (F) {x} (hx : X.Built ∅ Set.univ x) :
    rk (slit F ⊓ x) = rk (slit F) * rk x

variable {X w v i j} {S D : Site K}

lemma Rough.streak (r : X.Rough w v S i j)
    (cov : ∀ {F}, D.Covers (w i) (w j) F → S.Covers (w i) (w j) F) :
    X.Streak w v i j D r.slit where
  mono hf hg le := r.mono _ _ (cov hf) (cov hg) le
  packet hf := r.packet _ (cov hf)
  slide c A F Y ha hf hy h := by
    simpa only [zero_add] using r.slide c A F Y 0 ha hf (by simpa using cov hy) h

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
