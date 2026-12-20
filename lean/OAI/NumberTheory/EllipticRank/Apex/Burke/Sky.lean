module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Storm

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Die Finset

variable {l m n : ℕ} {I : Type}

/-- Rate-conversion margin. -/
structure Wet (l m n : ℕ) (a b q : ℝ) : Prop where
  q_pos : 0 < q
  q_le : q ≤ 1/10
  n_pos : 0 < n
  plenty : n ≤ q^2 * (l:ℝ)
  high : 1/q ≤ a
  b_pos : 0 < b
  reach : (l:ℝ) * (a+b) ≤ m*b

/-- Parameters: bulk means a on X, b on Y, small q, adequate margin
for the expected bonus. Boundary means: C vertical, D rain
horizontal, U drain horizontal. -/
structure Sky (l m n : ℕ) where
  a : ℝ
  b : ℝ
  q : ℝ
  wet : Wet l m n a b q

namespace Sky
variable (s : Sky l m n)

def C := (1+s.q)*s.a
def D := s.C*s.b/(1+s.C+s.b)
def U := (1+s.C)/s.q

/-- Means chosen for product-law preservation (`Strip.stable`). -/
theorem rates :
    0 < s.C ∧ 0 < s.D ∧ 0 < s.U ∧
    ratio s.D = ratio s.C * ratio s.b ∧
    ratio s.a = ratio s.C * ratio s.U := by
  obtain ⟨qp,ql,_,_,ha,bp,_⟩ := s.wet
  have ap : 0 < s.a := by cash
  have cp : 0 < s.C := by cash unfold [C]
  have dp : 0 < s.D := by cash unfold [D]
  have up : 0 < s.U := by
    cash unfold [U]
  simp only [ratio,max_eq_left cp.le,max_eq_left dp.le,max_eq_left bp.le,
    max_eq_left ap.le,max_eq_left up.le]
  refine ⟨cp,dp,up,?_,?_⟩
  · field_simp
    unfold D; field_simp; ring
  · field_simp
    unfold U; field_simp; unfold C; ring

def md := m * s.D
def lc := l * s.C
def slopeD := 1 / (s.q * s.md)
def slopeC := 1 / (s.q * s.lc)
def loss := 8 * s.q * l * s.a

include s in
theorem counts : 0 < (l:ℝ) ∧ 0 < (m:ℝ) := by
  rcases s.wet with ⟨_,_,_,_,_,_,_⟩
  constructor <;> cash

/-- Rain increments approximately cover exit vertical decrements
in mean. -/
theorem funding : (1+s.q)*s.lc ≤ (1-s.q)*s.md + s.loss := by
  obtain ⟨q,ql,_,_,ha,bp,pay⟩ := s.wet
  have cp := s.rates.1
  have w : 1+s.C+s.b ≤ (1+2*s.q)*(s.a+s.b) := by cash unfold [C]
  have h : s.lc ≤ (1+2*s.q)*s.md := by
    unfold lc md D
    rw [←mul_div_assoc,←mul_div_assoc,
      le_div_iff₀ (show 0 < 1+s.C+s.b by positivity)]
    calc
      _ ≤ l*s.C*((1+2*s.q)*(s.a+s.b)) := by gcongr
      _ ≤ _ := by cash
  cash unfold [lc,C,loss]

private theorem curve (a x : ℝ) (ha : 0 < a) : x ≤ a + 1/a*x^2 := by
  field_simp
  nlinarith [sq_nonneg (x-a)]

/-- Thus charge height deficit to drains and squared fluctuations
plus fixed loss. -/
theorem deficit (d u c : ℝ) (un : 0 ≤ u) :
    max (u+c-d) 0 ≤ u + s.slopeC*(c-s.lc)^2 + s.slopeD*(d-s.md)^2 + s.loss := by
  obtain ⟨cp,dp,_⟩ := s.rates
  obtain ⟨lp,mp⟩ := s.counts
  have qp := s.wet.q_pos
  have ap := lt_of_lt_of_le (by positivity) s.wet.high
  have dpos : 0 < s.md := by unfold md; positivity
  have cpos : 0 < s.lc := by unfold lc; positivity
  unfold slopeC slopeD
  refine max_le ?_ (by unfold loss; positivity)
  linarith only [curve (s.q*s.md) (-(d-s.md)) (by positivity),
    curve (s.q*s.lc) (c-s.lc) (by positivity), s.funding]

/-- Estimate total charge in expectation. -/
theorem mean_fee :
    n*s.U + s.slopeC * (l*(s.C*(s.C+1))) +
      s.slopeD * (m*(s.D*(s.D+1))) + s.loss ≤ 20 * s.q * l * s.a := by
  obtain ⟨q,ql,_,_,_,bp,_⟩ := s.wet
  obtain ⟨cp,dp,_⟩ := s.rates
  obtain ⟨lp,mp⟩ := s.counts
  rw [show s.slopeC * (l*(s.C*(s.C+1))) = (s.C+1)/s.q by
        unfold slopeC lc; field_simp,
      show s.slopeD * (m*(s.D*(s.D+1))) = (s.D+1)/s.q by
        unfold slopeD md; field_simp]
  have d : s.D ≤ s.C := by cash unfold [D]
  have c : s.C + 1 ≤ 2*s.a := by cash unfold [C]
  have u : n * s.U ≤ 2*s.q*l*s.a := by
    rw [U, ← mul_div_assoc,div_le_iff₀ q]
    calc
      _ ≤ (s.q^2*l)*(2*s.a) := by gcongr; cash
      _ = _ := by ring
  have ex : (s.C+1)/s.q ≤ 2*s.q*l*s.a := by cash
  cash unfold [loss]

/-- Means including boundary data. -/
def cumulus (A : I → ℝ) : Patch.World I l m n → ℝ :=
  Sum.elim A (Sum.elim (fun _ => s.C) (Sum.elim (fun _ => s.D) (fun _ => s.U)))

end Sky

theorem iid_enlarge {I J : Type} [Fintype I] [Fintype J]
    (A : I → ℝ) (B : J → ℝ) {f : State I → ℝ} {a : ℝ}
    (h : (iid A).Mean f a) :
    (iid (Sum.elim A B)).Mean (fun z => f (z ∘ Sum.inl)) a := by
  apply pull (Equiv.sumArrowEquivProdArrow I J ℕ) _ (h.fst (iid B))
  intro z
  simp only [iid,Die.pi,Die.pair,Fintype.prod_sum_type]
  rfl

namespace Patch

variable [Fintype I] (P : Patch I l m n)

/-- Expected maximum marks nearly full X mean. Integrate `gather`:
deficit controlled by `mean_fee`, using preservation for exit variables. -/
theorem storm {A : I → ℝ} (h : ∀ i, 0 ≤ A i) (s : Sky l m n)
    (hx : ∀ i j, A (P.x i j) = s.a)
    (hy : ∀ i k, A (P.y i k) = s.b)
    {p : ℝ} (hp : (iid A).Mean (fun z => (P.win z:ℝ)) p) :
    (1-20*s.q) * l * n * s.a ≤ p := by
  let B := s.cumulus A
  obtain ⟨cp,dp,up,dr,ur⟩ := s.rates
  have nn : ∀ i, 0 ≤ B i := by
    rintro (_|(_|(_|_)))
    · exact h _
    · exact cp.le
    · exact dp.le
    · exact up.le
  have stable : Stable B P.season := by
    unfold season middle
    change Stable B (P.last.flow .drain ∘ P.first.flow .rain)
    refine Stable.comp (A := B) (f := P.last.flow .drain) (g := P.first.flow .rain)
      (P.last.stable .drain ?_) (P.first.stable .rain ?_)
    · intro i k; change ratio (A (P.x i k)) = _
      rw [hx]; exact ur
    · intro i k; change ratio s.D = _ * ratio (A (P.y i k))
      rw [hy]; exact dr
  have d : (iid B).Mean (fun z => (P.drops z - s.md)^2) (m*(s.D*(s.D+1))) := by
    have t := iid_second nn P.first.ih
    have e (j) : B (P.first.h j) = s.D := rfl
    simpa [e,drops,Sky.md] using t
  have u : (iid B).Mean P.drains (n*s.U) := by
    have e (j) : B (P.last.h j) = s.U := rfl
    unfold drains
    simpa [e] using iid_first nn P.last.h
  have c : (iid B).Mean (fun z => (P.exit z - s.lc)^2) (l*(s.C*(s.C+1))) := by
    have t := stable.mean
      (v := fun z => ((∑ i, (z (P.last.v i):ℝ)) - ∑ i, B (P.last.v i))^2) (iid_second nn P.last.iv)
    have e (j) : B (P.last.v j) = s.C := rfl
    simpa [e,exit,Sky.lc] using t
  have w : (iid B).Mean (fun z => (P.win (z ∘ Sum.inl):ℝ)) p :=
    iid_enlarge (f := fun z => (P.win z:ℝ)) A _ hp
  have x : (iid B).Mean (fun z => ∑ i, ∑ j, (z (P.last.bulk i j):ℝ)) (l*(n*s.a)) := by
    have e i j : B (P.last.bulk i j) = s.a := hx i j
    simpa [e] using Mean.sum (fun i => iid_first nn (P.last.bulk i))
  have fee := ((u.add (c.scale s.slopeC)).add (d.scale s.slopeD)).add
    (mean_const (iid B) s.loss)
  have cmp := x.le (w.add (fee.scale n)) fun z =>
    (P.gather z).trans (by
      apply add_le_add le_rfl
      rw [mul_comm _ (n:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (s.deficit _ _ _ (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  linarith only [cmp,mul_le_mul_of_nonneg_left s.mean_fee (Nat.cast_nonneg n)]

end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
