module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Ledger
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.HighQuote

/-!
# Ledger outcomes
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


namespace Ledger

open NumberTheory.Langlands

variable [R.Coherent] {u : UFrame ℕ} {d : Ledger u} {P : PrimePlaces R} {k : ℕ}

/-- Offer calculated via short-read limits. -/
lemma offer_iff {f : ℕ → Stair V.Cut k} {y : ℕ → V.Cut} {t : ℝ} {p : ℕ → ℝ}
    (ht : Tendsto (fun i => rk (y i)) u.f (𝓝 t))
    (hp : ∀ a, d.Reads (fun i =>
      (d.w i).read P ((f (roundOf i)).rung a) (y (roundOf i))) (p a)) :
    Falling d.base.f d.w (fun i => (d.w i).offer P (f (roundOf i)) (y (roundOf i))) ↔
      ∑ j ∈ Finset.range k, p (j+1) ≤ (k/2:ℝ) * t := by
  rw [← sub_nonpos]
  refine Reads.fall (Reads.sub (Reads.sum fun j _ => hp (j+1)) ?_)
  simpa [← mul_assoc] using d.lifted (ht.const_mul (k/2:ℝ))

def Blue (d : Ledger u) (P : PrimePlaces R) (a : ℝ) (y z : ℕ → V.Cut) : Prop :=
  d.Reads (fun i => (d.w i).split P a (y (roundOf i)) (z (roundOf i))) 0

private lemma settle {f : ℕ → Stair V.Cut k} {g : ℕ → Stair T.Cut k}
    {X z : ℕ → (V.tensor T).Cut} {r : ℝ}
    (hr : Tendsto (fun i => ((f i).tensor (team V T) (g i)).test (X i)) u.f (𝓝 r))
    (hb : d.Blue P (k+k : ℕ) X z)
    (hf : Falling d.base.f d.w (fun i =>
      (d.w i).ask P (f (roundOf i)) (g (roundOf i)) (X (roundOf i)) (z (roundOf i)))) :
    r ≤ 0 := by
  have h := ((d.lifted hr).sub (Reads.scale hb 2)).fall.mp hf
  simpa using h

lemma low [R.IsDense] {m : Stamp R} (hp : P.Valid) (h : m.Sound P)
    (hk : 0 < k) {f : ℕ → Stair V.Cut k} {g : ℕ → Stair T.Cut k}
    (hf : Safe d.base.f d.w P (fun i => f (roundOf i)))
    (hg : Safe d.base.f d.w P (fun i => g (roundOf i)))
    {X : ℕ → (V.tensor T).Cut} {r : ℝ}
    (hr : Tendsto (fun i => ((f i).tensor (team V T) (g i)).test (X i)) u.f (𝓝 r))
    {z : (V.tensor T).Cut}
    (hb : d.Blue P (k+k : ℕ) X (fun _ => z)) : r ≤ 0 :=
  settle hr hb (low_quote hp h hk d.refill hf hg z _)

variable {L : ℝ} (short : d.Short L)
include short

lemma high_offer {f : Stair V.Cut k} (hf : ∀ tr, Compass tr L → Fair tr P f)
    {y : ℕ → V.Cut} (hy : Cheap u.f y) :
    Falling d.base.f d.w (fun i => (d.w i).offer P f (y (roundOf i))) := by
  apply d.falls
  refine short.mono fun a ga => ga.mono fun b hb => ?_
  obtain ⟨c⟩ := hb
  exact hf _ c y (by rwa [d.seam])

lemma high {m : Stamp R} (hp : P.Valid) (hm : m.Sound P) (hk : 0 < k)
    (hv : V.Neutral) (ht : T.Neutral)
    {f : Stair V.Cut k} {g : Stair T.Cut k}
    (hf : ∀ tr, Compass tr L → Fair tr P f) (hg : ∀ tr, Compass tr L → Fair tr P g)
    {z : ℕ → (V.tensor T).Cut} (hz : Cheap u.f z)
    {X : (V.tensor T).Cut}
    (hb : d.Blue P (k+k : ℕ) (fun _ => X) z) :
    (f.tensor (team V T) g).test X ≤ 0 := by
  apply settle (f := fun _ => f) (g := fun _ => g) tendsto_const_nhds hb
  apply d.falls
  refine short.mono fun a ga => ga.mono fun b gb => ?_
  obtain ⟨c⟩ := gb
  exact high_quote hp hm hk (d.tiny a b) hv ht (hf _ c) (hg _ c)
    (z := z) (by rwa [d.seam]) (fun _ => X)

end Ledger

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
