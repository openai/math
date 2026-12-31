module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Token

/-!
# AV Peel: assembling digits; per-row estimate

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Real Finset

section

variable {s : Shore K} {w : Weather} {ι : Type} [Fintype ι]

private lemma size (w : Weather) (hd : Fintype.card ι = w.d)
    (I : Finset (ℕ × ι)) (i : ℕ) :
    ((I.filter (fun t => block t.1 = i)).card : ℝ) ≤ (w.toll i).many := by
  have sub : I.filter (fun t => block t.1 = i) ⊆ Ico ((i-1)^2) (i^2) ×ˢ univ := by
    intro t ht
    obtain rfl := (mem_filter.mp ht).2
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨lower_square _, upper_square _⟩, mem_univ _⟩
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  rw [card_product, Nat.card_Ico, card_univ, hd, Nat.cast_mul]
  have l : i^2 - (i-1)^2 ≤ 2*i := by
    cases i <;> simp
    nlinarith
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (Nat.cast_nonneg (α:=ℝ) w.d)).trans
  simp only [Weather.toll, Climate.count, idx, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) w.d]

namespace Chart

variable {g : s.Rig w.C}

private lemma batch_digits {F} (b : s.Chart w F) (hd : Fintype.card ι = w.d)
    (I : Finset (ℕ × ι)) (u : ℕ × ι → s.A)
    (hu : ∀ t ∈ I, block t.1 ≤ w.last)
    (one : ∀ t ∈ I, Single (b.atStage (block t.1)) g (u t))
    {e : s.A} (tail : Batch (b.atStage 0) g e) :
    ∃ v : ℕ → s.A, (∀ i ≤ w.last, Batch (b.atStage i) g (v i)) ∧
      ∑ i ∈ range (w.last+1), v i = (∑ t ∈ I, u t) + e := by
  refine ⟨fun i => (∑ t ∈ I with block t.1 = i, u t) + if i = 0 then e else 0, ?_, ?_⟩
  · intro i hi
    by_cases iz : i = 0
    · subst i
      simpa [Nat.ne_of_gt (block_pos _)] using tail
    · simp only [ite_eq_right iz, add_zero]
      apply (b.safe i hi).batch _ _ (size w hd I i)
      intro t ht
      obtain ⟨ht', rfl⟩ := mem_filter.mp ht
      exact one _ ht'
  · rw [sum_add_distrib, sum_fiberwise_of_maps_to]; simp
    exact fun t ht => mem_range.mpr (Nat.lt_succ_iff.mpr (hu _ ht))

variable {c : Comb K} {a : Code c ι} {sample : ι → c.I → ℤ}

lemma baskets (b : s.Chart w a.total) (hd : Fintype.card ι = w.d)
    (hc : c.OK g.R) (code : a.OK sample w.n w.h w.L w.μ)
    (y : ι → s.A) (echo : ∀ j, s.Echoes w (y j))
    {x e} (tail : Batch (b.atStage 0) g e)
    (hx : x ∈ s.W (w.fee w.last) 0)
    (hit : ∀ i, x - (∑ j, sample j i • y j) ∈ s.Z (w.fee w.last) 0 (c.F i)) :
    ∃ v : ℕ → s.A, (∀ i ≤ w.last, Batch (b.atStage i) g (v i)) ∧
      x + e - ∑ i ∈ range (w.last+1), v i ∈ s.J (w.fee w.last) w.h a.total := by
  let I : Finset (ℕ × ι) := range (40*w.n) ×ˢ univ
  have bit (t) (ht : t ∈ I) : t.1 < 40*w.n := mem_range.mp (mem_product.mp ht).1
  have d := fun (t : ℕ × ι) (ht : t ∈ I) => b.digit g hc code (bit t ht) t.2 (echo t.2)
  choose! u z one ag hz read using d
  obtain ⟨v, batch, sum⟩ := b.batch_digits hd I u (fun t ht => w.stage (bit t ht)) one tail
  refine ⟨_, batch, ?_⟩
  rw [sum, add_sub_add_right_eq_sub]
  have trunc : (∑ t ∈ I, z t) - ∑ t ∈ I, u t ∈ s.J (w.fee w.last) w.h a.total := by
    rw [← sum_sub_distrib]
    exact J_anti g.lit b.gentle hc.large.gentle (a.total_le hc) (sum_mem ag)

  let := g.valid
  rw [← sub_add_sub_cancel x (∑ t ∈ I, z t)]
  apply add_mem _ trunc
  apply Z_le_J
  -- Detect the Z-read on good teeth
  refine Z_teeth hc g.lit (sub_mem hx (sum_mem hz)) _ ?_
  intro i hi
  have split : (∑ t ∈ I,
      (if a.bit t.1 t.2 i then a.z t.1 t.2 else 0) • y t.2) =
      ∑ j, sample j i • y j := by
    rw [sum_product_right]
    refine sum_congr rfl fun j _ => ?_
    rw [code.split j i hi, sum_smul]
  rw [← sub_sub_sub_cancel_right _ _ (∑ j, sample j i • y j)]
  apply sub_mem (hit i)
  rw [← split, ← sum_sub_distrib]
  exact sum_mem (fun t ht => read t ht i hi)

end Chart

end

/-! ### Per-row estimate -/

variable {ι : Type} [Fintype ι]

/-- Agreement on seam: x−(movement+error), through absolute depth h.
Paying fee n^5. Movement itself specializes per tooth. -/
def Agreement (s : Shore K) (w : Weather) (c : Comb K)
    (sample : ι → c.I → ℤ) (x : s.A) (y : ι → s.A) : Prop :=
  ∃ z r : s.A,
    z ∈ s.W ((w.n:ℝ)^5) 0 ∧
    (∀ i, z - (∑ j, sample j i • y j) ∈ s.Z ((w.n:ℝ)^5) 0 (c.F i)) ∧
    s.Cheap ((w.n:ℝ)^5) w.error r ∧
    w.q • x - (z+r) ∈ s.J ((w.n:ℝ)^5) w.h c.P

variable {s : Shore K} {w : Weather} (g : s.Rig w.C)

include g in
private lemma both {t} (hi : s.High t) {u} (low : u ∈ s.low t w.fringe) :
    w.q • u ∈ s.low t (exp (w.toll 0).r) ∧ -(w.q • u) ∈ s.low t (exp (w.toll 0).r) := by
  have e (z : ℤ) (hz : |(z:ℝ)| = w.q) : z • u ∈ s.low t (exp (w.toll 0).r) := by
    have f := (g.swatch.ball hi).zsmul w.fringe_one z low
    rw [hz, max_eq_left w.q1] at f
    have four : 1 ≤ 4*(w.q:ℝ) := by linarith only [w.q1]
    exact (g.swatch.ball hi).mono (one_le_mul_of_one_le_of_one_le four w.fringe_one)
      (w.fringe_pay.trans (exp_le_exp.mpr (w.fair (Nat.zero_le _)).space)) f
  constructor
  · simpa using e w.q (by simp)
  · simpa using e (-(w.q:ℤ)) (by simp)

/-- The finite Peel estimate in site coordinates. t skinny critical box;
x consists of a target in t plus a low tail u in a larger output box v.
x satisfies movement agreement with column inputs y. -/
theorem estimate {c : Comb K} {sample : ι → c.I → ℤ} {x u : s.A} {y : ι → s.A}
    (hd : Fintype.card ι = w.d) (hc : c.OK g.R)
    (pattern : Pattern c sample w.n w.h w.L w.μ)
    (ag : s.Agreement w c sample x y) (echo : ∀ j, s.Echoes w (y j))
    {t v} (goal : s.Goal w t) (out : s.Placed 0 0 v) (le : t ≤ v)
    (main : x-u ∈ s.X t) (low : u ∈ s.low v w.fringe)
    {p} (spare : p ≠ sky) :
    s.D.E.Force w.cost (fun m => m • (w.q • x) ∈ s.low v w.ball) := by
  obtain ⟨a, code⟩ := pattern
  let b : s.Chart w a.total :=
    ⟨g.toWarm, t, goal, p, spare, a.gentle hc, code.enough,
      (Profile.moment_le_moment (a.total_le hc)).trans code.bounded⟩
  have hi := high_mono goal.high le
  obtain ⟨pos, neg⟩ := both g hi low
  have start := b.safe 0 (Nat.zero_le _)
  have tail := start.batch_cheap g
    (x := -(w.q • u)) ⟨v, (by rw [b.dock.free]; exact out), hi, neg⟩

  obtain ⟨z, r, wz, hz, err, e⟩ := ag
  obtain ⟨d, batch, h⟩ := b.baskets hd hc code y echo tail
    (W_grow g.lit w.fee_top le_rfl wz)
    (fun i => Z_grow g.lit (hc.small i).gentle w.fee_top le_rfl (hz i))
  have a1 := b.safe _ le_rfl
  have k : s.Carry (b.atStage w.last) w.h (w.q • (x-u) - ∑ i ∈ range (w.last+1), d i) := by
    apply a1.carry g (x := r)
    · exact (err.grow g w.error_one w.fee_top).mono g w.error_one
        ((w.error_room le_rfl).trans (exp_le_exp.mpr a1.space))
    · apply J_anti g.lit a1.gentle b.gentle (b.seam_le _)
      have r1 := J_anti g.lit b.gentle hc.large.gentle (a.total_le hc)
        (J_grow g.lit hc.large.gentle w.fee_top e)
      let d' := ∑ i ∈ range (w.last+1), d i
      rw [show r - (w.q • (x-u) - d') =
        -((w.q • x - (z+r)) + (z + -(w.q • u) - d')) by rw [smul_sub]; abel]
      exact neg_mem (add_mem r1 h)

  have atT := nsmul_mem main w.q
  have core := peel _ _ b.safe (fun i _ => b.step i) b.dock atT
    (goal.place.leW g.lit atT) d batch k
  have r0 : (b.atStage 0).r ≤ (b.atStage 0).out w.C := by
    unfold Toll.out
    linarith only [start.loss g]
  have p1 := Holds.of g hi start.r pos
  have paid := (core.larger g goal.high le).add g hi (p1.mono g hi r0 le_rfl)
  rw [add_zero, smul_sub, sub_add_cancel] at paid
  exact (paid.force.mono w.total_le).imp
    (fun _ hv => (g.swatch.ball hi).mono (one_le_exp paid.radius) w.end_radius hv)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
