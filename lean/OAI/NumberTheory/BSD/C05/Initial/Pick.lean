module

import OAI.NumberTheory.BSD.C05.Sep.Query

public import OAI.NumberTheory.BSD.MRP.Rich
public import OAI.NumberTheory.BSD.C05.Initial.Tint

public import OAI.NumberTheory.BSD.C05.Initial.SpanChange
public import OAI.NumberTheory.BSD.C05.Initial.Estimate
public import OAI.NumberTheory.BSD.C05.Initial.Pooled

import OAI.NumberTheory.BSD.C05.Sep.Charge
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect

/-!
# Picking a record for initialization

Here each matched pair has two outcomes and lanes have equal volume given
the old sector. The left outcomes are independent and unbiased, so the
record charge formed by summing their polarities is centered against any
sector function. The recording comparison therefore bounds its correlation
with flag score.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Stage.Obj Finset
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C05.Initial

open MRP

section
variable {P : Type} [Fintype P] {L : Type*} [RankLat L]

/-- The estimates we need on an initial flag, in unnormalized units. -/
structure Live (n : ℕ) (δ C ε : ℝ)
    {ι : Type} [Fintype ι] (a : Blocks L ι) (π : ι → Equiv.Perm P) (x : F L) (loss : ℝ) : Prop where
  cap : InCap (-(C * √n)) (C * √n) x
  width : 3 * δ * n * total L ≤ a.pooled n π x
  query {κ : Type} [Fintype κ] [LinearOrder κ] (y : Bits P) (q : Bits P → κ) :
    dist x ((a.coarsen fun i => q (y ∘ π i)).grF x) ^ 2 ≤ C ^ 2 * total L
  trace : loss ≤ ε * √n * total L

end

abbrev Rec (P : Type) := Record (Bool × P) Bool

variable {P : Type} [Fintype P]

/-- Trace charge from the left outcomes across both systems. -/
def temp (x : Bool × P → Bool) : ℝ :=
  (∑ i, polarity (x i)) / √(Fintype.card P)

theorem polarity_expect : 𝔼 a, polarity a = 0 := by simp [expect_eq_sum_div_card]

open EllipticRank.Inv.Palette in
theorem temp_expect [DecidableEq P] : 𝔼 x, temp (P := P) x = 0 := by
  simp only [temp, ← expect_div, expect_sum_comm]
  simp_rw [fun (i : Bool × P) => expect_coord (X := fun _ => Bool) i polarity]
  simp only [polarity_expect, sum_const_zero, zero_div]

theorem temp_var [DecidableEq P] [Nonempty P] :
    𝔼 x, temp (P := P) x ^ 2 = 2 := by
  have h : 0 < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [temp, div_pow, Real.sq_sqrt h.le, ← expect_div]
  rw [Sep.expect_pi_sum_sq _ (fun _ => polarity) (fun _ => polarity_expect)]
  simp [polarity_sq, h.ne']

variable {C : Stage} [C.Tensor]
variable {S : Type} [Fintype S] {Y : C.Obj} {ρ : S → Equiv.Perm (Bool × P)}

abbrev Report (Y : C.Obj) (ρ : S → Equiv.Perm (Bool × P)) :=
  Stencil Y (fun (r : Rec P) s => r.Compat (ρ s))

def FlatLaw (D : Report Y ρ) (X : S → C.Obj) : Prop :=
  ∃ m : S → ℝ, ∀ r a, (D.lanes X r a).vol = m a.val

namespace FlatLaw

variable {D : Report Y ρ} {X : S → C.Obj}
variable (h : FlatLaw D X)
include h

theorem centered_lanes [DecidableEq P] (w : S → ℝ) (z : (Bool × P → Bool) → ℝ)
    (hz : 𝔼 x, z x = 0) :
    ∑ r : Rec P, ∑ a : r.Compatible ρ, z r.left * w a.val * (D.lanes X r a).vol = 0 := by
  obtain ⟨m, hm⟩ := h
  simp_rw [hm]
  have hsum : ∑ x, z x = 0 := by rw [← Fintype.card_mul_expect, hz, mul_zero]
  rw [← Fintype.sum_sigma']
  refine (Fintype.sum_equiv (Record.equivCompatible ρ) _
    (fun p => z p.2 * w p.1 * m p.1) (fun _ => rfl)).trans ?_
  simp only [Fintype.sum_prod_type, ← sum_mul, hsum, zero_mul, sum_const_zero]

theorem centered [DecidableEq P] (z : (Bool × P → Bool) → ℝ)
    (hz : 𝔼 x, z x = 0) :
    ∑ r : Rec P, z r.left * (C.pi (D.lanes X r)).vol = 0 := by
  simp only [vol_pi, Finset.mul_sum]
  simpa only [mul_one] using h.centered_lanes (fun _ => 1) z hz

theorem center : ∑ r : Rec P, temp r.left * (C.pi (D.lanes X r)).vol = 0 := by
  classical
  exact h.centered temp temp_expect

variable [Nonempty P]

theorem variance :
    ∑ r : Rec P, temp r.left ^ 2 * (C.pi (D.lanes X r)).vol =
    2 * ∑ r : Rec P, (C.pi (D.lanes X r)).vol := by
  classical
  have g := h.centered (fun x => temp x ^ 2 - 2)
    (by rw [expect_sub_distrib, temp_var]; simp)
  simpa only [sub_mul, sum_sub_distrib, sub_eq_zero, Finset.mul_sum] using g

variable [C.Full]

theorem mean_bound (F : (C.pi X).Flt) (hL : D.Laws X)
    {ε : ℝ} (hB : D.Bounds F ε) :
    ∑ r : Rec P, temp r.left * len (D.grade F r) ≤
      ε * (√2 * ((C.pi X).vol * Y.vol)) := by
  classical
  have hv : ∑ r : Rec P, (C.pi (D.lanes X r)).vol = (C.pi X).vol * Y.vol := by
    simpa only [hL.gradeCut_top, Obj.len_top, mul_comm Y.vol] using hL.sum_len_gradeCut ⊤
  have g := hB.mean (fun r => temp r.left)
  rw [h.centered_lanes (sectorMean F) temp temp_expect, sub_zero, h.variance, hv] at g
  refine (le_abs_self _).trans (g.trans_eq (congrArg (ε * ·) ?_))
  rw [mul_left_comm _ (2 : ℝ), ← sq, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_sq (mul_nonneg (C.pi X).vol_nonneg Y.vol_nonneg)]

end FlatLaw


open Filter MeasureTheory Topology

/-- Account of trace costs against varying length `f t s`
at width `4 - t * k`, score level `s`.
`d0` is the trace of the D part of the border matrix.
Units unnormalized. -/
structure Bill (d0 : ℝ) (f : ℝ → ℝ → ℝ) where
  cost : ℝ → ℝ
  integrable : Integrable cost
  nonneg (s) : 0 ≤ cost s
  variation (s) : ∃ d, HasDerivWithinAt (fun t => f t s) d (Set.Ici 0) 0 ∧
    cost s ≤ -(d + d0 * f 0 s)

namespace Bill
variable {d0 : ℝ} {f : ℝ → ℝ → ℝ}

def loss (b : Bill d0 f) : ℝ := ∫ s, b.cost s

theorem loss_nonneg (b : Bill d0 f) : 0 ≤ b.loss := integral_nonneg b.nonneg

def empty (hf : ∀ s, ∀ᶠ t in 𝓝[≥] 0, f t s = 0) : Bill d0 f where
  cost := 0
  integrable := integrable_zero ..
  nonneg _ := le_rfl
  variation s := by
    have h := (hf s).self_of_nhdsWithin Set.self_mem_Ici
    exact ⟨0, (hasDerivWithinAt_const ..).congr_of_eventuallyEq (hf s) h, by simp [h]⟩

end Bill

def axesCount (P : Type) [Fintype P] := 4 * Fintype.card P

def diagonal (r : Rec P) : ℝ :=
  axesCount P * tintSq P / 4 - temp r.left

section
variable [Nonempty P] [C.Full] {D : Report Y ρ} {X : S → C.Obj}

theorem FlatLaw.bound (h : FlatLaw D X) (F : (C.pi X).Flt) (hL : D.Laws X)
    {ε : ℝ} (hB : D.Bounds F ε)
    (f : Rec P → ℝ → ℝ → ℝ) (b : ∀ r, Bill (diagonal r) (f r))
    (shortcut : ∀ s, ∃ u, ∀ᶠ t in 𝓝[≥] 0,
      ∑ r, f r t s = u * (4 - t * tintSq P) ^ axesCount P)
    (zero : ∀ r s, f r 0 s = len (cut (D.grade F r) s)) :
    ∑ r, (b r).loss ≤ ε * (√2 * ((C.pi X).vol * Y.vol)) := by
  apply le_trans _ (h.mean_bound F hL hB)
  refine trace_account shortcut (fun r => (b r).variation) h.center ?_ ?_
    (fun r => (b r).integrable) (fun _ => rfl)
  · intro r
    simp only [zero]
    exact integrable_tail _
  · intro r
    simp only [zero]
    exact len_eq_cut _

end


def liveδ (K : ℝ) := 1 / (12 * K)
def liveC (K : ℝ) := max K (8 * √(32 * K ^ 3))
def budget (K ε : ℝ) := ε / (32 * K ^ 2 * √2)

variable {K ε : ℝ}

theorem liveδ_pos (hK : 0 < K) : 0 < liveδ K := by unfold liveδ; positivity
theorem liveC_pos (hK : 0 < K) : 0 < liveC K := hK.trans_le (le_max_left ..)
theorem budget_pos (hK : 0 < K) (he : 0 < ε) : 0 < budget K ε := by unfold budget; positivity

private theorem eq1 (hK : 0 < K) (ε : ℝ) {n : ℝ} (hn : 0 < n) (v : ℝ) :
    budget K ε * √n * (√2 * v) =
    n / (2 * K) * (ε * √n) / (8 * (2 * K * n)) * v := by
  rw [budget]
  field_simp
  ring

private theorem eq2 (hK : 0 < K) {n : ℝ} (hn : 0 < n) :
    8 * (2 * K * n) * K / (n / (2 * K)) = 32 * K ^ 3 := by
  field_simp
  ring


private theorem query_bound (hK : 0 < K) {cost mass d : ℝ} (hm : 0 ≤ mass)
    (hc : cost ≤ 32 * K ^ 3 * mass) (hd : 0 ≤ d) (hb : d ≤ 8 * √cost) :
    d ^ 2 ≤ liveC K ^ 2 * mass := by
  have : d ≤ liveC K * √mass := calc
    _ ≤ 8 * √(32 * K ^ 3 * mass) :=
      hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num))
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ hd this 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hm])

variable [C.Full] [C.Rational] {n : ℕ}

omit [C.Tensor] in
private theorem live
    {X : S → C.Obj} {π : S → Equiv.Perm P} {F : (C.pi X).Flt}
    (hK : 0 < K)
    (cap : InCap (-(K * √n)) (K * √n) F)
    (width : n / (2 * K) / 2 * (C.pi X).vol ≤ (sectors X).pooled n π F)
    (cost : permCost π F ≤ 32 * K ^ 3 * (C.pi X).vol)
    {loss} (trace : loss ≤ ε * √n * (C.pi X).vol) :
    Live n (liveδ K) (liveC K) ε (sectors X) π F loss where
  cap := by
    have h : K * √n ≤ liveC K * √n :=
      mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)
    exact cap.mono (neg_le_neg h) h
  width := by
    have h : 3 * liveδ K * n = n / (2 * K) / 2 := by
      unfold liveδ
      field_simp
      ring
    rw [total_cut, h]
    exact width
  query y q := by
    rw [total_cut]
    exact query_bound hK (C.pi X).vol_nonneg cost dist_nonneg
      (dist_query_le π y q F)
  trace := by rw [total_cut]; exact trace

theorem pick (r : Sep.Record C K n)
    (D : Report Y (r.liftPerm Bool))
    (hn : 0 < n) (hK : 0 < K) (he : 0 < ε) (hY : 0 < Y.vol)
    (flat : FlatLaw D r.X) (out : D.RichOut r (budget K ε))
    (f : Rec r.P → ℝ → ℝ → ℝ) (b : ∀ t, Bill (diagonal t) (f t))
    (shortcut : ∀ s, ∃ u, ∀ᶠ t in 𝓝[≥] 0,
      ∑ i, f i t s = u * (4 - t * tintSq r.P) ^ axesCount r.P)
    (zero : ∀ i s, f i 0 s = len (cut (D.grade r.flag i) s)) :
    ∃ t, 0 < (C.pi (D.lanes r.X t)).vol ∧
      Live n (liveδ K) (liveC K) ε (sectors (D.lanes r.X t)) (r.π ∘ Subtype.val)
        (D.grade r.flag t) (b t).loss := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have mass : ∑ t, (C.pi (D.lanes r.X t)).vol = (C.pi r.X).vol * Y.vol := by
    simpa only [out.laws.gradeCut_top, Obj.len_top, mul_comm Y.vol]
      using out.laws.sum_len_gradeCut ⊤
  obtain ⟨t,ht,hw,hc,hl⟩ := select
    (mass := fun t => (C.pi (D.lanes r.X t)).vol)
    (width := fun t =>
      (sectors _).pooled n (r.π ∘ Subtype.val) (D.grade r.flag t))
    (bits := fun t => permCost (r.π ∘ Subtype.val) (D.grade r.flag t))
    (loss := fun t => (b t).loss)
    (a := 2 * K * n) (c := n / (2 * K)) (ε := ε * √n)
    (by positivity) hK (by positivity) (by positivity) (fun _ => Obj.vol_nonneg _)
    (fun _ => permCost_nonneg ..) (fun _ => Bill.loss_nonneg _) (fun t => by
      rw [← total_cut]
      exact Blocks.pooled_le_of_inCap _ _ _ _ hK.le (out.cap t))
    (by rw [mass]; exact mul_pos r.vol_pos hY)
    (by rw [mass, mul_comm, ← mul_div_assoc]; exact out.lower)
    (by rw [mass, mul_comm K]; exact out.cost)
    (by
      rw [mass, ← eq1 hK ε hn']
      exact flat.bound _ out.laws out.bounds f b shortcut zero)
  rw [eq2 hK hn'] at hc
  exact ⟨t, ht, live hK (out.cap t) hw hc hl⟩

end OAI.NumberTheory.BSD.C05.Initial

namespace OAI.NumberTheory.BSD.MRP.Stencil

variable {C : Stage} [C.Tensor] [C.Full] {K ε : ℝ} {n : ℕ}
  {r : Sep.Record C K n} {R : Type} [Fintype R] [LinearOrder R]
  {Y Z : C.Obj} {ok : R → r.S → Prop} [∀ t s, Decidable (ok t s)]
  {D : Stencil Y ok} {D' : Stencil Z ok} {e : Y ≅ₒ Z}

theorem Ranges.richOut (h : D.Ranges D' e) (hD : D.RichOut r ε) (l : D'.Laws r.X) :
    D'.RichOut r ε := by
  apply RichOut.build l (h.bounds hD.laws l _ hD.bounds)
  simp only [← e.vol_eq, h.grade_pooled hD.laws l]
  exact hD.lower

end OAI.NumberTheory.BSD.MRP.Stencil
