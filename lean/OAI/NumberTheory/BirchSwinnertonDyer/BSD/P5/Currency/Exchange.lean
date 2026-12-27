module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.LocalY
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GoodAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Opens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Records
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh

/-!
# Enlargement law on invariant pieces, including local vanishing test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory
open Common P4 Invariant Relative OpenPort P3 Germ
open scoped TensorProduct

open Delta Joint

/-- One-prime increment on invariant coefficients, plus local bounds. -/
structure Grant (S : Finset Nat.Primes) (X : Primary) (b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj))
    (E : Euler Nat.Primes) (σ : ℝ) : Prop where
  guarded : Guarded S
  entry : Entry S X
  idem : tcomp b b = b
  good : E.Good σ
  low : X.Low
  increment {B : Basin} (d : Datum B) (T : Finset Nat.Primes)
      (hT : S ⊆ T) (p : Nat.Primes) (hp : p ∉ T) :
    d.phi X b (insert p T) =ᵐ[volume]
      fun z => d.phi X b T z + 2 * d.degree * Real.log ‖E.D p z‖

/-- Without projection, package with a vanishing criterion for
the local cokernel object at any prime to be opened. -/
structure License (S : Finset Nat.Primes) (X : Primary) (E : Euler Nat.Primes) (σ : ℝ) : Prop
    extends Grant S X (1 ⊗ₜ 𝟙 _) E σ where
  test {B : Basin} (d : Datum B) (p : Nat.Primes) (hp : p ∉ S)
      (i : Precision.Index) (D : Disk) :
    IsZero (diskObj i D ((localPair d S guarded p hp).obj ⟨X,entry⟩) 2) ↔
      d.degree = 0 ∨ ∀ z ∈ D.set, E.D p z ≠ 0

variable {S : Finset Nat.Primes} (hs : Guarded S)

section Geo
variable {Z : GS ℚ} [Z.IsSplitSemiAV] {σ : ℝ} (hz : Entry S Z.primary)
    (he : Z.EulerCompatible σ) (hc : ∀ p ∉ S, Z.CrisCompatible p)

include hs hz he hc

theorem Grant.geo {b : ℂ ⊗[ℤ] End Z} (hb : IsIdempotentElem b) :
    Grant S Z.primary (Datum.gmask b) (Z.projEuler b) σ :=
  ⟨hs,hz, Datum.gmask_idem hb, he.proj_good hb, Z.low_primary,
  fun d _ hT p hp => geo_incrementY d (hs.subset hT) hp (hz.subset hT) he
    (hc p fun hm => hp (hT hm)) hb
    (d.plots _ _ (Datum.gmask_idem hb) default)
    (d.plots _ _ (Datum.gmask_idem hb) default)⟩

theorem License.geo : License S Z.primary Z.euler σ where
  toGrant := by
    rw [← Datum.gmask_one, ← he.proj_one]
    exact Grant.geo hs hz he hc .one
  test d p hp := geo_vanishY d hs hp hz he (hc p hp)

end Geo

include hs

section
variable (A : AV ℚ) (ha : Entry S A.toGS.primary)
include ha

omit hs in
private theorem cris : ∀ p ∉ S, A.CrisCompatible p :=
  fun p hp => A.crisCompatible p ((Entry.av_iff _ _).mp ha p hp)

theorem License.av : License S A.toGS.primary A.euler (-1/2) :=
  License.geo hs ha A.eulerCompatible (cris A ha)

theorem Grant.projected {b : ℂ ⊗[ℤ] End A.toGS} (hb : IsIdempotentElem b) :
    Grant S A.toGS.primary (Datum.gmask b) (A.projEuler b) (-1/2) :=
  Grant.geo hs ha A.eulerCompatible (cris A ha) hb

end

theorem License.torus : License S (GS.Gm ℚ).primary (GS.Gm ℚ).euler (-1) :=
  License.geo hs (fun p _ => (GS.crisCompatible_Gm p).cof_goodAt GS.eulerCompatible_Gm)
    GS.eulerCompatible_Gm fun p _ => GS.crisCompatible_Gm p

open P6.Interpolation

private theorem odd {p : Nat.Primes} (hp : p ∉ S) : p.val ≠ 2 := by
  intro e
  have e' : p = ⟨2,Nat.prime_two⟩ := Subtype.ext e
  exact hp (e'.symm ▸ hs.two_mem)

private theorem whole_plots {X : Primary} (hx : Entry S X) {B : Basin} (d : Datum B) :
    Plots default (𝟙 (d.folio hs hx)) (d.whole X S) := by
  rw [← d.blade_one hs hx]
  exact d.plots hs hx (Datum.whole_idem X) _

theorem License.circle : License S Primary.tate.gauss gaussian (-1) := by
  have hx : Entry S Primary.tate.gauss := fun _ hp => (Entry.tate S _ hp).gauss (odd hs hp)
  exact {
    guarded := hs
    entry := hx
    idem := Datum.whole_idem _
    good := gaussian_good
    low := Primary.low_tate.gauss
    increment := fun d _ hT _ hp =>
      have o := odd (hs.subset hT) hp
      circle_incrementY d (hs.subset hT) hp (hx.subset hT) o gaussian (ite_eq_right o)
        (whole_plots _ _ d) (whole_plots _ _ d)
    test := fun d _ hp => circle_vanishY d hs hp hx (odd hs hp) gaussian (ite_eq_right (odd hs hp)) }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency
