module
public import OAI.NumberTheory.BSD.C04.G.Planner.Route
public import OAI.NumberTheory.BSD.C04.G.S.Cert

/-!
# Realizing a course by a certificate

Here we formulate the remaining quantitative obligation for the
planner: given symmetric credits, bound the average cost at
**canonical** placements, on central cells. Such a bound feeds
through this file to a good certificate. Also handle nonsymmetric
credits by unsymmetrizing at the level of whole certificates.

Only uses the score identities and one-bin estimate as hypotheses,
and the given plan's result.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open Finset Function
open scoped BigOperators

variable {b : GRW} {r : Round b}

variable {j : r.J} {z : ℝ}

namespace Cert

variable (c : r.Cert j z)

/-- Relabel the whole certificate. -/
def relabel (π : r.Shuffle) : r.Cert j z :=
  { c with
    addr := fun l x ↦ (c.addr l x).move π
    labels := fun l i ↦ π i (c.labels l i)
    valid := fun l {_} h ↦ (c.valid l h).move _
    order := fun l {_ _} h h' hf hne ↦ (c.order l h h' hf hne).imp (·.move _) (·.move _)
    tracks := fun l {_} h ↦ (c.tracks l h).move _
    sep := by
      intro s hs
      obtain ⟨B,hb,hb',h⟩ := c.sep s hs
      refine ⟨B,hb,hb',?_⟩
      intro l hl l' hl' ω hω ω' hω'
      obtain ⟨q,hq,hkey,hne⟩ := h l hl l' hl' ω hω ω' hω'
      exact ⟨q,hq,fun x hx y hy ↦
        congrArg (Prod.map id (Addr.move π)) (hkey x hx y hy),hne⟩ }

lemma Q_averaged (w : r.Credit) (l : c.Leaf) :
    c.Q w.averaged l = 𝔼 π, (c.relabel π).Q w l := by
  simp only [Q, relabel, Addr.cells_move, Credit.rate_averaged,
    mul_expect, ← expect_div, ← expect_sum_comm]
  rfl

variable {c}

/-- Undo label symmetrization. -/
lemma Good.unsym {w : r.Credit} {err} (hc : c.Good w.averaged err) :
    ∃ d : r.Cert j z, d.Good w err := by
  obtain ⟨π,-,hπ⟩ := exists_min_image univ
    (fun π ↦ ∑ l, c.prob l * (c.relabel π).Q w l) univ_nonempty
  refine ⟨c.relabel π,hc.nonneg,hc.mass,?_⟩
  refine (le_expect univ_nonempty hπ).trans (le_trans ?_ hc.budget)
  simp only [Q_averaged, mul_expect, expect_sum_comm]
  exact le_rfl

end Cert


namespace Course

variable (r) (z)

/-- Choice weight. -/
def unitProb : ℝ := r.pz z * r.eps ^ b.D * (1 - 1 / r.k)

lemma unitProb_nonneg : 0 ≤ unitProb r z := by
  have hp : 0 ≤ r.pz z := MeasureTheory.measureReal_nonneg
  have he := r.eps_pos
  have hk : 0 ≤ 1 - 1 / (r.k:ℝ) := by money
  unfold unitProb
  positivity

variable (j)

/-- Group weight. -/
def groupProb : ℝ :=
  unitProb r z * ∏ i, (r.quota j i:ℝ)

private lemma product_loss :
    1 - (r.k:ℝ)^(-0.2:ℝ) ≤
      (1-1/(r.k:ℝ)) * (1 - b.D * (5 / (r.k:ℝ))) * (1-1/(r.k:ℝ)) := by
  ring_nf
  money

/-- Total probability lower bound. -/
lemma mass_total {err : ℝ}
    (hpz : r.pz 0 * Real.exp (-z) * (1-1/r.k) ≤ r.pz z)
    (he : (r.k:ℝ)^(-0.2:ℝ) ≤ err) :
    r.a j 0 * Real.exp (-z) * (1-err) ≤
      groupProb r j z * Fintype.card (Fin r.n × r.Blocks) := by
  have hp : 0 ≤ r.pz 0 := MeasureTheory.measureReal_nonneg
  have hp' : 0 ≤ r.pz z := MeasureTheory.measureReal_nonneg
  have hm := r.mult_pos j 0
  have hk : 0 ≤ 1 - 1 / (r.k:ℝ) := by money
  have hq : 0 ≤ 1 - b.D * (5 / (r.k:ℝ)) := by money
  unfold a pstar

  refine (mul_le_mul_of_nonneg_left
    ((sub_le_sub_left he (1:ℝ)).trans (product_loss r)) (by positivity)).trans ?_
  calc
    _ = r.n * (r.pz 0 * Real.exp (-z) * (1-1/r.k)) *
        (r.mult j 0 * (1 - b.D * (5 / (r.k:ℝ)))) * (1-1/r.k) := by ring
    _ ≤ r.n * r.pz z * ((∏ i, (r.quota j i:ℝ)) * (r.k * r.eps)^b.D) * (1-1/r.k) := by
      gcongr ?_ * ?_ * ?_ * _
      exact r.quota_prod j
    _ = _ := by
      simp [groupProb, unitProb, Blocks, mul_pow]
      ring

variable {r j z} {P : r.Plan j}

/-- Leaf weights giving constant mass per group. -/
structure Prob (R : P.Result z) where
  mass : P.Leaf → ℝ
  nonneg (l) : 0 ≤ mass l
  le (l) : mass l ≤ R.S.P.real (R.event l)
  group (g) : ∑ l : P.Leaf with l.choice.group = g, mass l = groupProb r j z

lemma prob_exists (hP : P.Balanced) (R : P.Result z) : Nonempty (Prob R) := by
  obtain ⟨mass,h0,h1,hm⟩ := R.thin (fun _ ↦ unitProb r z) (fun _ ↦ unitProb_nonneg ..) (fun _ ↦ le_rfl)
  refine ⟨mass,h0,h1,fun g ↦ ?_⟩
  rw [PlanAux.fiber_flat _ _ mass _ hm, hP.group_card, Nat.cast_prod]
  rfl

variable (r) (j)

/-- Score facts needed to generate a certificate. -/
structure Stats : Prop where
  mean_pos : 0 < r.mean j
  score_nonneg (bin g m) : 0 ≤ r.score j bin g m
  vol_nonneg (m) : 0 ≤ r.vol m
  mean (bin g) : ∑ m, r.score j bin g m * r.vol m = r.mean j
  second (bin g) : ∑ m, r.score j bin g m ^ 2 * r.vol m = r.sd j ^ 2

variable {r j}

/-- Score weights on target exposures only. -/
def wt (l : P.Leaf) : r.Atom → ℝ
  | (_,tag,m) => if tag = none then r.score j l.choice.bin l.hit m else 0

private lemma sum_target (f : r.Atom → ℝ)
    (h : ∀ x, x.2.1 ≠ none → f x = 0) :
    ∑ x, f x = ∑ k, ∑ m, f (k,none,m) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_option]
  exact sum_congr rfl fun k _ ↦ add_eq_left.mpr
    (sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ h _ (by simp))

variable [r.Room] {C : r.Course} {R : P.Result z}

/-- Certificate from any covered plan result and weights. -/
def cert (hs : Stats r j) (hc : C.Covers P) (p : Prob R) : r.Cert j z where
  Leaf := P.Leaf
  Atom := r.Atom
  S := R.S
  fac := Prod.fst
  addr := C.route
  active := Plan.Leaf.active
  wt := wt
  labels l := l.choice.labels
  bin l := l.choice.bin
  hit l := l.hit
  event := R.event
  prob := p.mass
  valid _ := hc.valid
  order _ := hc.before
  var l x _ := by rw [R.cov, cells, ite_eq_left rfl]
  orth _ _ _ _ _ h := by rw [R.cov, ite_eq_right h]
  wt_nonneg l x := by
    simp only [wt]
    split
    · exact hs.score_nonneg ..
    · exact le_rfl
  support l x h := by
    rcases x with ⟨_,_ | tag,_⟩
    · trivial
    · simp [wt] at h
  tracks l x h := by
    rcases x with ⟨_,_ | tag,_⟩
    · exact C.tracks _ _ _
    · simp [wt] at h
  wt_le l x _ := by
    rw [cells, wt]
    split
    · exact le_rfl
    · exact hs.score_nonneg ..
  mean l := by
    rw [sum_target]
    · simp [wt, cells, hs.mean]
    · intro x h; simp [wt, h]
  second l := by
    rw [sum_target]
    · simp [wt, cells, hs.second]
    · intro x h; simp [wt, h]
  meas := R.meas
  prob_nonneg := p.nonneg
  prob_le := p.le
  high l ω h := by
    rw [sum_target]
    · exact R.hit l ω h
    · intro x h; simp [wt, h]
  sep := R.sep _ hc.causal

lemma cert_p (hs : Stats r j) (hc : C.Covers P) (p : Prob R) :
    (cert hs hc p).p = groupProb r j z * Fintype.card (Fin r.n × r.Blocks) := by
  change ∑ l, p.mass l = _
  simpa using PlanAux.pay_flat _ _ _ p.group (fun _ ↦ 1)

/-- The remaining canonical-cost obligation.
The `-1`s mean we're charging full cost 1 outside the center. -/
structure Budget (j : r.J) (C : r.Course) (w : r.Credit)
    (s : Fin r.n → Finset r.Cells) (err : ℝ) : Prop where
  err_lower : (r.k:ℝ)^(-0.2:ℝ) ≤ err
  central {bin m} : m ∈ s bin → ∀ i, m i ∈ (C i bin m).center
  score {bin m} : m ∈ s bin → ∀ g, r.score j bin g m = r.raw j m
  bound :
    (𝔼 bin, 𝔼 u, ∑ m ∈ s bin, r.raw j m * r.vol m *
      (w.rate (C.canonical bin m u) b.D - 1)) ≤
    r.mean j * (w.root - 1 + err)

private def delta (j : r.J) (C : r.Course) (w : r.Credit)
    (s : Fin r.n → Finset r.Cells) (g : Fin r.n × r.Blocks) : ℝ :=
  ∑ m ∈ s g.1, r.raw j m * r.vol m * (w.rate (C.canonical g.1 m g.2) b.D - 1)

variable (hs : Stats r j) (hc : C.Covers P)
  {w : r.Credit} (hw : w.Symmetric) {s : Fin r.n → Finset r.Cells} {err : ℝ}
  (h : Budget j C w s err)

include hs hc hw h

private lemma target_sum (l : P.Leaf) (k) :
    ∑ m, r.score j l.choice.bin l.hit m * r.vol m * w.rate (C.route l (k,none,m)) b.D ≤
      r.mean j + delta j C w s l.choice.group := by
  rw [← hs.mean l.choice.bin l.hit, ← sub_le_iff_le_add', ← sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ s l.choice.bin,
        (r.score j l.choice.bin l.hit m * r.vol m * w.rate (C.route l (k,none,m)) b.D -
          r.score j l.choice.bin l.hit m * r.vol m) := by
      rw [← neg_le_neg_iff, ← sum_neg_distrib, ← sum_neg_distrib]
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun m _ _ ↦ neg_nonneg.mpr ?_)
      have hv : (C.route l (k,none,m)).Valid := hc.valid trivial
      exact sub_nonpos.mpr <| mul_le_of_le_one_right
        (mul_nonneg (hs.score_nonneg ..) (hs.vol_nonneg _))
        (w.rate_mem le_rfl (fun i _ ↦ hv i)).2
    _ = _ := by
      refine sum_congr rfl fun m hm ↦ ?_
      change m ∈ s l.choice.bin at hm
      rw [hc.central l k (h.central hm), hw.rate, h.score hm]
      rw [mul_sub, mul_one]
      rfl

private lemma cert_Q (p : Prob R) (l : P.Leaf) :
    (cert hs hc p).Q w l ≤ (r.mean j + delta j C w s l.choice.group) / r.mean j := by
  have hk : 0 < (r.copies:ℝ) := by exact_mod_cast r.copies_pos
  unfold Cert.Q
  rw [← div_div]
  refine div_le_div_of_nonneg_right ?_ hs.mean_pos.le
  rw [div_le_iff₀ hk]
  change (∑ x, wt l x * r.vol (C.route l x).cells * w.rate (C.route l x) b.D) ≤ _
  rw [sum_target]
  · simp only [cells]
    refine (sum_le_sum (fun k _ ↦ target_sum hs hc hw h l k)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  · intro x hx; simp [wt,hx]

/-- Canonical bound suffices to get the certificate. -/
theorem realize (R : P.Result z)
    (hpz : r.pz 0 * Real.exp (-z) * (1-1/r.k) ≤ r.pz z) :
    ∃ c : r.Cert j z, c.Good w err := by
  obtain ⟨p⟩ := prob_exists hc.balanced R
  refine ⟨cert hs hc p, ⟨(le_trans (by positivity) h.err_lower), ?_, ?_⟩⟩
  · rw [cert_p]
    exact mass_total _ _ _ hpz h.err_lower
  · let f (g : Fin r.n × r.Blocks) := (r.mean j + delta j C w s g) / r.mean j
    calc
      _ ≤ ∑ l, p.mass l * f l.choice.group :=
        sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (cert_Q hs hc hw h p l) (p.nonneg l)
      _ = (cert hs hc p).p * 𝔼 g, f g := by
        rw [cert_p]
        exact PlanAux.pay_flat _ _ _ p.group f
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun l _ ↦ p.nonneg l)
        unfold f
        rw [← expect_div, div_le_iff₀ hs.mean_pos, expect_add_distrib,
          Fintype.expect_const, PlanAux.expect_prod]
        exact (add_le_add le_rfl h.bound).trans (by apply le_of_eq; ring)

end Course
end OAI.NumberTheory.BSD.C04.G.Round
