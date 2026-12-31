module

import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TestLower

/-!
# Upper bound in `transfer:finite`: two strengthened variants
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

open FiniteTest

namespace Sample

variable {G : Type} [TopologicalSpace G] [Group G] {R : Arith} {P : PrimePlaces R}

/-- Approximate X by core data up to auxiliary masking.
Error e, distance price h. -/
def Proxy (s : Sample P G) (A : R.Bundle) (X : A.Cut) (h e : ℝ) : Prop :=
  ∃ (B : R.Bundle) (K : B.Cut) (W : (A.tensor B).Cut),
    0 < B.rank - rk K ∧ s.Core B K ∧ s.Core (A.tensor B) W ∧
    (tLeft A.gen).sub K ≤ W ∧
    h * dist W (X.boxPlus K) ≤ (B.rank - rk K) * e

variable {s : Sample P G} {A : R.Bundle} {X : A.Cut} {h e e' : ℝ}

lemma Proxy.mono (hp : s.Proxy A X h e) (hle : e ≤ e') :
    s.Proxy A X h e' :=
  let ⟨_,_,_,hr,hk,hw,hkw,h⟩ := hp
  ⟨_,_,_,hr,hk,hw,hkw,h.trans (mul_le_mul_of_nonneg_left hle hr.le)⟩

lemma Proxy.one (hp : s.Proxy A X h (h*e)) (hh : 0 < h) : s.Proxy A X 1 e := by
  obtain ⟨B,K,W,hr,hk,hw,hkw,h⟩ := hp
  rw [mul_left_comm, mul_le_mul_iff_right₀ hh] at h
  exact ⟨B,K,W,hr,hk,hw,hkw,by simpa⟩

end Sample

/-- Upper finite test estimates; error modulus `s.err m`. -/
class UpperAPI : Prop where
  /-- With an asymptotically free coefficient mask and a placed prior. -/
  upper_mask {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m) {A : R.Bundle} (ha : A.Neutral)
      {v : ℝ} (hv : 0 < v) (q : Trial G A) (hq : q.Valid s) (g : Profile G)
      {X : ℝ → A.Cut} (hx : A.IsMask X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ p : Placement G A, p.trial = q ∧
      rk ((tRight (k.T v).gen).sub (X n) ⊓
          (tLeft A.gen).sub (k.ker v (g.right (tauBack n))) ⊓ p.cut k s v) / k.mult ≤
        (A.degree + q.tilt.charges).capacity (X n) (v-g.mass) +
          q.error (s.err m) + A.rank * √q.squares + ε
  /-- Accounting with a premium to approximate an optimizer. -/
  premium {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
      {k : KernelSource R G} (hk : k.Good s m) {A : R.Bundle} (ha : A.Neutral)
      {v h : ℝ} (hv : 0 < v) (hh : 0 < h)
      (q : Trial G A) (hq : q.Valid s) {X : A.Cut} (hx : A.Rational X) {ε : ℝ} (hε : 0 < ε) :
    s.Proxy A X h (q.value (v+h) + q.value (v-h) - A.testBid q.tilt v X - q.value v +
      2 * q.error (s.err m) + 2 * A.rank * √q.squares + ε)

namespace KernelSource.Good

export UpperAPI (upper_mask premium)

variable [UpperAPI] [GermExactAPI]
  {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  {k : KernelSource R G} (hk : k.Good s m) {A : R.Bundle}
include hk

lemma upper (ha : A.Neutral) {v : ℝ} (hv : 0 ≤ v) (q : Trial G A) (hq : q.Valid s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Placement G A, p.trial = q ∧
      rk (p.cut k s v) / k.mult ≤ q.value v + q.error (s.err m) + A.rank * √q.squares + ε := by
  rcases hv.eq_or_lt with rfl|hv
  · let p : Placement G A := q.map fun i => (⟨i,1⟩ : Placed G A)
    refine ⟨p,by simp [p,Placement.trial,List.map_map,Function.comp_def], ?_⟩
    have hr : rk (p.cut k s 0) ≤ 0 := by
      refine (rk_mono le_top).trans ?_
      rw [Sb.rk_top]
      exact (R.rank_tensor ..).trans_le (by
        change A.rank * (k.T 0).rank ≤ _
        rw [hk.source.rank le_rfl,mul_zero,mul_zero])
    apply (div_nonpos_of_nonpos_of_nonneg hr hk.mult_pos.le).trans
    refine add_nonneg (add_nonneg (add_nonneg (Degree.profit_nonneg ..) (List.sum_nonneg ?_))
      (mul_nonneg (R.rank_nonneg _) (Real.sqrt_nonneg _))) hε.le
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg i.mass.prop (s.err_nonneg ..)
  · obtain ⟨n,p,hp,h⟩ := (hk.upper_mask ha hv q hq 0 ha.top_mask hε).exists
    exact ⟨p,hp,by simpa [hk.ker_zero hv.le, Trial.value,Degree.capacity_top] using h⟩

lemma premium_split [CoreAPI] (ha : A.Neutral) {v h : ℝ} (hv : 0 < v) (hh : 0 < h)
    {J : CutTilt A.Cut} (hJ : J.Uses (s.Core A))
    {X : A.Cut} (hx : A.Rational X) {ε : ℝ} (hε : 0 < ε) :
    let D := A.degree + J.charges
    s.Proxy A X h (D.capacity ⊤ (v+h) + D.capacity ⊤ (v-h) - A.testBid J v X -
      D.capacity ⊤ v + ε) := by
  have hp : 0 < ε/5 := by positivity
  obtain ⟨q,hq,he,hs,_⟩ := (Sample.small_err ha hk.sample hk.sample.action).subdivide_small hJ
    univ_mem A.rank hp
  have htestBid : A.testBid q.tilt v X = A.testBid J v X := by
    rw [← EReal.coe_eq_coe_iff, A.coe_testBid _ _ hx, A.coe_testBid _ _ hx, hq.charges]
  dsimp only
  apply (hk.premium ha hv hh q (hq.valid hJ) hx hp).mono
  simp only [Trial.value, hq.charges, Degree.capacity_top, htestBid]
  linarith only [he,hs]

end KernelSource.Good

lemma FiniteTestAPI.of_upper [UpperAPI] [CoreAPI] [SuccessiveAPI] [GermExactAPI] :
    FiniteTestAPI where
  estimates hs _ ha := ⟨_,Sample.small_err ha hs hs.action,fun hk =>
    ⟨fun hv => hk.lower ha hv, fun hv q hq => hk.upper ha hv q hq⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
