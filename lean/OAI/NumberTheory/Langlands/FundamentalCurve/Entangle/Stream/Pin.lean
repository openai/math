module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Stream
import OAI.NumberTheory.Langlands.Paid.Stake
import OAI.Optimization.Langlands.Soft

/-!
# Pinning in the ultralimit

Use a large charge at y, a recovering representative for Y. The axial
inequality along Y forces (X+Y)'s soft upper bound there to pay for both
X and Y. This gives additivity after relaxation.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

namespace Stream

open Optimization.Langlands

variable (S : Stream q ι) [∀ i, CutOK (L i)] [U.CI]

theorem soft (hx : X ∈ tests ι) (a : ∀ i, L i) {b : ℝ} (hb : S.cap X (q a) < b) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ i in U.f, ∀ x, (S.c i).reg x →
      (S.c i).d X x ≤ b / s i + k * rdist x (a i) := by
  let := Ranked.metricSpace M
  have hu : UpperSemicontinuous (S.cap X) := q.usc_relax _
  obtain ⟨k,hk,hz⟩ := soft_upper hu (S.cap_upper hx) hb
  refine ⟨k,hk,U.eventually_forall.mpr (fun x => ?_)⟩
  have ht := EReal.tendsto_coe.mpr (((q.tendsto_rdist x a).const_mul k).const_add b)
  filter_upwards [(S.tendsto_val X x).eventually_lt ht
    ((S.le X x).trans_lt (hz _))] with i hi
  intro g
  rw [S.on g, EReal.coe_lt_coe_iff] at hi
  unfold atCut at hi
  apply le_of_mul_le_mul_left _ (S.scale i)
  linarith [div_mul_cancel₀ b (S.scale i).ne']

open scoped NNReal

private theorem pin_one {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {c : Chart L ι} {κ e} (h : AX c κ e)
    (hx : X ∈ tests ι) (hy : Y ∈ tests ι)
    {x y} (gx : c.reg x) (gy : c.reg y)
    {k b : ℝ} (hk : 0 ≤ k) {N : ℝ≥0} (hn : 2*k ≤ N)
    (hb : ∀ z, c.reg z → c.d (X+Y) z ≤ b + k*rdist z y) :
    2*N*(c.d X x + c.d Y y - b) - (N:ℝ)^2*rdist x y ≤
      2*billRaw c.reg (c.d (X+Y)) + 4*k^2*rk (⊤ : L) - 2*e X Y := by
  have u := (h.paid hx).stake_lower gx y N
  have v := h.axial hx hy (J := [(N,y)]) (by simp [gy]) zero_lt_one
  simp [CutTilt.receipt] at v
  have w := (h.paid ((tests_cone ι).add hx hy)).stake_upper hk hb N hn
  linarith

private theorem val_pin (hx : X ∈ tests ι) (hy : Y ∈ tests ι)
    {a b} (e : q a = q b) {x y : ℝ} (ha : S.val X a = x) (hb : S.val Y b = y) :
    (↑(x+y) : EReal) ≤ S.cap (X+Y) (q b) := by
  by_contra! less
  obtain ⟨d,hd,gt⟩ := EReal.exists_between_coe_real less
  have hz := (tests_cone ι).add hx hy
  obtain ⟨k,hk,h⟩ := S.soft hz b hd
  obtain ⟨C,c⟩ := S.high_bill hz
  obtain ⟨E,g⟩ := S.low X hx Y hy
  let R := 2*C + 4*k^2*rk (q ⊤) - 2*E
  have key (N : ℝ) (hn : 2*k ≤ N) : 2*N*(x+y-d) ≤ R := by
    have lhs := ((((S.hit ha).add (S.hit hb)).sub_const d).const_mul (2*N)).sub
      ((q.tendsto_rdist a b).const_mul (N^2))
    rw [e,rdist_self,mul_zero,sub_zero] at lhs
    apply le_of_tendsto_of_tendsto lhs
      ((((q.tendsto_rk ⊤).const_mul (4*k^2)).const_add (2*C)).sub_const (2*E))
    have ga := S.regularly (show S.val X a ≠ ⊥ by rw [ha]; simp)
    have gb := S.regularly (show S.val Y b ≠ ⊥ by rw [hb]; simp)
    filter_upwards [ga, gb, h, c, g] with i a' b' hi ci gi
    have p := pin_one (N := ⟨N,by linarith⟩) (S.ax i) hx hy a' b' hk hn hi
    change 2*N*((S.c i).d X (a i)+(S.c i).d Y (b i)-d/s i)-N^2*rdist (a i) (b i) ≤ _ at p
    simp only [atCut,Pi.top_apply]
    linarith only [ci,gi,mul_le_mul_of_nonneg_left p (S.scale i).le,
      congrArg (fun z => N*z) (div_mul_cancel₀ d (S.scale i).ne')]
  have pos : 0 < 2*(x+y-d) := by linarith [EReal.coe_lt_coe_iff.mp gt]
  obtain ⟨N,hn⟩ := exists_gt (max (2*k) (R/(2*(x+y-d))))
  rw [max_lt_iff, div_lt_iff₀ pos] at hn
  linarith [key N hn.1.le]

omit [∀ i, CutOK (L i)] in
theorem cap_attain {z} (h : S.cap X z ≠ ⊥) :
    ∃ a, q a = z ∧ S.val X a = S.cap X z := by
  obtain ⟨a,h⟩ := (q.relaxes_relax _).exists_gets h
  exact ⟨a,h.lim,h.val⟩

theorem cap_add (hx : X ∈ tests ι) (hy : Y ∈ tests ι) (z) :
    S.cap (X+Y) z = S.cap X z + S.cap Y z := by
  apply le_antisymm
  · apply S.cap_le
    rintro a rfl
    rw [S.val_add hx hy]
    exact add_le_add (S.le _ _) (S.le _ _)
  · by_cases h : S.cap X z = ⊥
    · simp [h]
    by_cases k : S.cap Y z = ⊥
    · simp [k]
    obtain ⟨a,ea,ha⟩ := S.cap_attain h
    obtain ⟨b,eb,hb⟩ := S.cap_attain k
    obtain ⟨x,v⟩ := S.val_real hx (show S.val X a ≠ ⊥ by rwa [ha])
    obtain ⟨y,w⟩ := S.val_real hy (show S.val Y b ≠ ⊥ by rwa [hb])
    rw [← ha, ← hb, v, w, ← EReal.coe_add, ← eb]
    exact S.val_pin hx hy (ea.trans eb.symm) v w

end Stream
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
