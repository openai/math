module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Stacking
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.SampleMass
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.CompiledOrders

/-!
# Absolute issuing

Adapts OAI.NumberTheory.Transcendence Tail.SeedCompilation, Tail.Issue.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds SeedCompilation DiagramBounds ResidueTerms OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena Nonstandard

namespace Sizing
open Packing

def substitute (f : PaddingForm) (l : Recipe) (side : ResidueForm) : Recipe :=
  ⟨cookMenu l.pile l.menu (f.form side), f.anc side, cookPile l.pile (f.form side)⟩

def price (P H : ℝ) := P^2 * H + 4

lemma form {f : PaddingForm} {side : ResidueForm} {P H : ℝ}
    (hP : mass f.raw ≤ P) (hH : mass side ≤ H) :
    mass (f.form side) ≤ price P H := by
  rw [PaddingForm.form,mass]
  exact add_le_add_left ((pad ..).trans (mul_le_mul
    (pow_le_pow_left₀ (mass_nonneg _) hP 2) hH (mass_nonneg _) (sq_nonneg _))) _

lemma oven_le {f : PaddingForm} {side : ResidueForm} {P H J : ℝ} (hJ : 0 ≤ J)
    (hP : mass f.raw ≤ P) (hH : mass side ≤ H)
    (hs : f.side = .tile J) {l : Recipe} {L : ℝ} (hL : weight l ≤ L) :
    weight (substitute f l side) ≤ price P H * (L+5) + J + P*H + 8 := by
  have spill' := (spill f.raw side).trans
    (mul_le_mul hP hH (mass_nonneg _) ((mass_nonneg _).trans hP))
  have cooked : mass (f.form side) * (weightedMass l.menu + 5 + size l.pile) ≤ price P H * (L+5) := by

    unfold weight at hL
    exact mul_le_mul (form hP hH) (by linarith [mass_nonneg l.side])
      (by linarith [weightedMass_nonneg l.menu, pile_min l.pile]) ((mass_nonneg _).trans (form hP hH))
  dsimp only [weight,substitute]
  rw [PaddingForm.anc,hs,mass,mass,max_eq_left hJ]
  linarith [weightedMass_bound l.pile l.menu (f.form side), cook_size l.pile (f.form side)]

def sizeFee (N : ℕ) := (N : ℝ) * N

def minJ (ε T : ℝ) (N : ℕ) :=
  ResidueBound.depth (ε/16) (sizeFee N) T

def cutoff (ε T J : ℝ) (N : ℕ) :=
  ResidueBound.start (ε/16) (sizeFee N) T J (N*N)

def priceCeil (ε T J : ℝ) (N : ℕ) :=
  price (sampleBound (ε/16) (sizeFee N) T J) (stackBound T J 1 N)

def bill (ε T J t : ℝ) (N : ℕ) :=
  let D := sizeFee N
  let P := sampleBound (ε/16) D T J
  let H := stackBound T J 1 N
  (priceCeil ε T J N * (stackBound T J t N + 5) + J + P*H + 8) +
  (D + P * (D + D))

def bound (ε T J t q : ℝ) (N : ℕ) : ℕ :=
  ⌈bill ε T J t N + 2*J + q + 32⌉₊

@[fun_prop] lemma price_budgeted :
    Budgeted fun x : ℝ × ℝ =>
      price x.1 x.2 := by
  unfold price
  fun_prop (disch := positivity)

@[fun_prop] lemma sizeFee_budgeted :
    Budgeted fun x : ℕ =>
      sizeFee x := by
  unfold sizeFee
  fun_prop (disch := positivity)

@[fun_prop] lemma minJ_budgeted :
    Budgeted fun x : ℝ × ℝ × ℕ =>
      minJ x.1 x.2.1 x.2.2 := by
  unfold minJ
  fun_prop (disch := positivity)

@[fun_prop] lemma cutoff_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℕ =>
      cutoff x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold cutoff
  fun_prop (disch := positivity)

@[fun_prop] lemma priceCeil_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℕ =>
      priceCeil x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold priceCeil
  fun_prop (disch := positivity)

@[fun_prop] lemma bill_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℝ × ℕ =>
      bill x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  unfold bill
  fun_prop (disch := positivity)

@[fun_prop] lemma bound_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℕ =>
      bound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  unfold bound
  fun_prop (disch := positivity)

variable [Digit] [OperatorBounds] [Stabilize.{1,1}] (I : Unit → Type) [∀ i, Finite (I i)] (N : ℕ)

/-- Full guarantee on issuing from a stage. Includes recipe format threshold
for jobs, at any probe temperature. -/
structure Inclusive (ε T J : ℝ) (s : Stage) : Prop where
  start : s.s = cutoff ε T J N
  δ : s.δ = ε/16/24
  factor : s.factor ≤ priceCeil ε T J N
  issue (t : unitInterval) (ht : 0 < (t:ℝ)) (ht' : (t:ℝ) ≤ 1/2) :
    ∃ (v : Invoice I N) (r : SeedCompilation.Room), r.t = t ∧ Issued v T J 0 ε s r ∧
      ∀ (q : ℝ) (_ : 0 ≤ q) (d : ℕ), bound ε T J t q N ≤ d →
        large d r.recipe J q r.budget

theorem inclusive [Arena.Facts] [Claims] {ε T J : ℝ}
    (he : 0 < ε) (hT : 0 ≤ T) (hj : minJ ε T N ≤ J) (hJ : 0 ≤ J) :
    ∃ s, Inclusive I N ε T J s := by
  let D := sizeFee N
  obtain ⟨f, wf, wcoef, wraw, wside, h⟩ :=
    Packing.sample_bound (show 0 < ε/16 by positivity) hT D (N*N) hj
  obtain ⟨side, seats⟩ := Basket.ready I T J N hT hJ
  have wmass : mass side ≤ stackBound T J 1 N := by
    obtain ⟨l,rfl,w⟩ := seats 1
    exact (side_le _).trans (packed hT hJ w)

  let b := f.form side
  let s : Stage := ⟨ε/16, J, T, cutoff ε T J N, ε/16/24, f.raw, b, by positivity⟩
  refine ⟨s, rfl, rfl, (leaves_le_mass b).trans (form wraw wmass), fun t ht ht' => ?_⟩
  obtain ⟨l, hs, w⟩ := seats t
  let r : SeedCompilation.Room := ⟨t, l, substitute f l side, D+f.coef*(D+D)⟩
  have hn : 0 ≤ D := by unfold D sizeFee; positivity
  have budget : weight r.recipe + r.budget ≤ bill ε T J t N :=
    add_le_add (oven_le hJ wraw wmass wside (packed hT hJ w))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right wcoef (by positivity)))
  suffices ord : CanOrder I N s r by
    obtain ⟨v, sign, sec⟩ := invoice ord
    refine ⟨v, r, rfl, ⟨sign, sec, rfl, rfl, rfl, ht, ht', ?_⟩,
      fun q hq d hd => hefty hJ hq (by dsimp [r]; positivity) _ _ ?_⟩
    · simp only [mul_zero]; positivity
    · apply le_trans _ ((Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈_⌉₊ ≤ d from hd)))
      gcongr
  -- As SeedCompilation.open_day
  intro R Y _ _ k hk m hm p hp hr
  obtain ⟨g, arranged, wg, sg, pack⟩ := w m.src p hr
  obtain ⟨u, wrap, wu, est⟩ := h m.pat g.anc hm.rank_le
  rw [← wg] at hs
  change g.anc.form = side at hs
  rw [hs] at wu
  have ef : u.pot.form = b := wu.form
  have wx : width m.src.Z ≤ D * Real.log k := hm.width_le hk
  have ux : width m.src.Z ≤ D * √(Real.log k)^2 := by
    rwa [Real.sq_sqrt (Real.log_nonneg hk)]
  refine ⟨u.dish g.pile g.meal,
    ⟨g, u, arranged, wg, sg, wrap, ef, rfl,
      fun G _ cap large => est G cap large ux⟩,
    hp, ?_, ?_, ?_⟩
  · unfold r
    rw [PaddedSeed.dish_recipe, ef, wu.side, ← wg]
    rfl
  · rw [width_prod]
    change width Y + width u.W ≤ (D + f.coef*(D+D)) * _
    rw [add_mul, mul_assoc f.coef, add_mul D D]
    refine add_le_add (m.pat.width_le.trans wx)
      (wu.width.trans (mul_le_mul_of_nonneg_left ?_ wf.le))
    rw [width_prod]
    exact add_le_add wx (le_trans sg wx)
  · intro A G F mask _ r song gates e hot hc inputs
    have cap := m.src.caps_emit hT hc.tune
    refine ⟨_, est G cap hc.large ux hc.self, ?_⟩
    have t := RecoveryOrders.Tracks.cooked hot
      (pack r hot gates song hc.tune e inputs) u.pot
    rw [congrArg ResidueForm.leaves ef] at t
    exact t

end Sizing
end OAI.AlgebraicGeometry.ZilberPink.Lengths
