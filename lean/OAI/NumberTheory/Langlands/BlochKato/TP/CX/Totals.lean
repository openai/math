module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowGrowth
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Rank
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Rays

/-!
# Volume budget on a left ray pocket
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Analysis.Langlands

open Function Studio Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {E : Point}

private theorem level_pol : POL (uf.cls rightLevel) := by
  change POL (N^22)
  growth

variable {p : Panel K} {d : HD I K} {x : ℕ} {a A : HP I K}

local notation "w0" => Bed.w (p.P.bed p.b)
local notation "W" => Bed.w (p.bed I) d

theorem Pocket.from_chop (bp : p.OK)
    (h : Chop I.oneBlock A a) (wide : Enough (HP.width A))
    (rect : d.2 = 0) (high : ∀ i, 0 ≤ W i) (low : ∀ i, Enough (W i))
    (crit : W x = HP.width a) :
    Pocket p d := by
  refine ⟨rect, high, ?_⟩
  let s := insert x ((p.bed I).shift d).support
  have xs : x ∈ s := Finset.mem_insert_self ..
  let b n := rightLevel n ^ (s.erase x).card / ∏ j ∈ s, p.b j
  have be : POL (uf.cls b) := by
    let m := (∏ j ∈ s, p.b j)⁻¹
    rw [show uf.cls b = (uf.cls rightLevel) ^ (s.erase x).card * uf.std m by
      ultra with n; exact div_eq_mul_inv ..]
    growth [level_pol]

  have bd : ∀ᶠ n in uf.f, ∀ j ∈ s, ∀ i, 0 ≤ w0 (reps d n i) j ∧
      w0 (reps d n i) j ≤ rightLevel n := by
    apply (eventually_all_finset s).mpr
    intro j _
    have dw := (draw d).w p.P p.b j
    filter_upwards [(draw_zero.le dw).mp (high j), level (low j), dw.eventually]
      with n hn hw he i
    exact ⟨hn i, (he i).symm.trans_le (hw i)⟩
  apply (Moderate.mul level_pol be).of_abs_le
  ultra
  filter_upwards [bd, (((draw d).w p.P p.b x).eq (draw a).width).mp crit, h.total,
    level wide, (draw A).width.eventually, ((draw d).shift p.P p.b).support]
    with n hd hc ht hw he hs
  have base : 0 < ∏ j ∈ s, p.b j := Finset.prod_pos (fun j _ => bp j)
  have bn : 0 ≤ b n := div_nonneg (pow_nonneg (by unfold rightLevel; positivity) _) base.le
  rw [finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ i, |tray p.P p.b (reps d n i)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, Pole.width (reps a n i) * b n := by
      apply Finset.sum_le_sum
      intro i _
      unfold tray
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := s), Finset.prod_div_distrib,
        ← Finset.mul_prod_erase _ _ xs]
      · rw [max_eq_left (hd _ xs i).1, abs_of_nonneg (div_nonneg
          (mul_nonneg (hd _ xs i).1 (Finset.prod_nonneg fun _ _ => le_max_right ..)) base.le)]

        rw [← hc i, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (hd _ xs i).1
        apply div_le_div_of_nonneg_right _ base.le
        rw [← Finset.prod_const]
        apply Finset.prod_le_prod₀ (fun _ _ => le_max_right ..)
        intro j hj
        obtain ⟨h₁,h₂⟩ := hd j (Finset.mem_erase.mp hj).2 i
        exact max_le h₂ (h₁.trans h₂)
      · intro j hj
        by_contra h
        have eq : ((p.P.bed p.b).shift (reps d n i)) j = 0 :=
          Finsupp.notMem_support_iff.mp fun u => h (Finset.mem_insert_of_mem (hs i u))
        apply hj
        dsimp only
        rw [Bed.w, eq, add_zero]
        change max (p.b j) 0 / _ = 1
        rw [max_eq_left (bp j).le, div_self (bp j).ne']
    _ ≤ _ := by
      have ht' : (∑ i, reps a n i) = reps A n (I.first n) := by
        simpa [Batch.oneBlock] using ht (I.first n)
      rw [← Finset.sum_mul, ← map_sum, ht', ← he (I.first n)]
      exact (mul_le_mul_of_nonneg_right (hw _) bn).trans (le_abs_self _)

/-- A little larger than all fixed multiples of cubeFee; still kills polynomial cost. -/
abbrev slack {I : ℕ → Type} : HB I := HB.natScale * HB.cubeFee

theorem slack_nonneg : 0 ≤ (slack : HB I) :=
  mul_nonneg HB.natScale_nonneg HB.cubeFee_nonneg

theorem slack_small : (slack : HB I) ≪ₚ 1 := by
  simpa using HB.pico_natScale_mul_cubeFee (I := I) 1

theorem slack_covers : HB.cubeFee ≪ₚ (slack : HB I) := by
  simpa using (HB.one_pico_natScale (I := I)).mul_right HB.cubeFee_nonneg

theorem one_enough : Enough (1 : HB I) :=
  .of_le (one_le_pow₀ HB.natScale_ge_one) (pow_nonneg HB.natScale_nonneg _)

open scoped Studio.Slices

theorem slack_laid : Laid I.all (slack : HB I) := by
  unfold slack
  ultra; simp

theorem pol_probe {z : HB I} (hz : 0 ≤ z) (h : Enough z) : POL (probe I z) := by
  apply Moderate.of_abs_le level_pol
  unfold probe
  ultra
  filter_upwards [level h, (draw_zero.le (draw z)).mp hz] with n hn hw
  rw [abs_of_nonneg (hw _)]
  exact (hn _).trans (le_abs_self _)

theorem negligible_slack : Negligible N (probe I slack) := by
  rw [probe_draw (HB.draw_natScale.mul HB.draw_cubeFee)]
  growth [huge_N]

theorem Sticker.empty_slack {X : Hull E I K}
    (h : Sticker p.P p.b X) (bp : p.OK)
    (rect : d.2 = 0) (high : ∀ i, 0 ≤ W i)
    (low : ∀ i, Enough (W i)) (thin : W x = slack) :
    X.dot ∅ d 0 = ⊥ :=
  h.trivial_poly bp rect high x (thin.symm ▸ negligible_slack)
    (fun i => pol_probe (high i) (low i))

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
