module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Noise
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.ToneFourier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.SafeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Realizing packet white estimates

Given an estimate in positive orientation on a family f,
with noise indices as inputs and no additional output labels,
Wick realization yields a pointwise estimate in sup mode with
Bernstein cost 1.5 times the upper frequency.

Also simultaneously for polynomially many such estimates.

Mechanism: `Space.whitePoint` turns each point evaluation into a white
bound, the parameters still free. `WickOK` realizes simultaneously
in these parameters, and `simultaneous` combines polynomially many tests.
To get back an estimate at every point, test on a polynomial net in each
echo sector — in fact use nets at all polynomial scales via countable
intersection. Thus we can use mere packet regularity in extending off
the net, without any frequency restrictions on the net spacing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

open scoped Accelerate FastAdditive

public section
noncomputable section
set_option autoImplicit false

open scoped Dominance

open Filter

lemma Few.vec {K : Scale} {A : ℋ Type} [∀ [Cur], Fintype A]
    (ha : Few K A) (n : ℕ) : Few K (Fin n → A) := /-impl-/ by
  unfold Few at *
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  obtain ⟨a, ha⟩ := ha
  exact (ha.pow n).modt

variable [Run]
attribute [local instance] Run.curr

lemma Few.echo : Few N (Fin per) := /-impl-/ by
  simp only [Few, Fintype.card_fin]
  exact N_per.bd.modt

/-! ## Test grids (also for line moments in Cov)

At any polynomial scale get a moderate-cardinality net in any
positive-radius cube. Coordinates use the strictly positive grid
(mirror for negative points), clipped to the radius; thus excluding 0
as convenient when testing DSS fields. -/

namespace CubeNet

@[expose] def step (e : ℝ) : ℋ ℝ := N.val ^ e

lemma pos (e : ℝ) [Cur] : 0 < step e := /-impl-/ Real.rpow_pos_of_pos N.pos _

abbrev Bin (e : ℝ) [Cur] := Fin (⌊(step e)⁻¹⌋₊ + 1)
abbrev Code (e : ℝ) [Cur] := Fin 4 → Bool × Bin e

-- begin internal

private lemma fewBin (e : ℝ) : Few N (Bin e) := by
  let t : ℋ ℝ := ↑⌊(step e)⁻¹⌋₊
  have hs : N.Mag e (step e) := N.pow_mag e
  have hd : N.g.Dom t (step e)⁻¹ := Gauge.Dom.of_le <| Ev.all <| by
    intro
    simp only [t, Real.norm_natCast]
    exact (Nat.floor_le (inv_nonneg.mpr (pos _).le)).trans (le_abs_self _)
  simp only [Few, Bin, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  change N.Modt (t + 1)
  dominance only [hs, hd]

-- end internal

lemma few (e : ℝ) : Few N (Code e) := /-impl-/
  ((Few.const Bool).prod (fewBin e)).vec 4

/-- Punctured grid point at radius R. -/
def point {e : ℝ} [Cur] (R : ℝ) (j : Code e) : X 4 := fun i =>
  let v := min (((j i).2.val + 1 : ℝ) * (step e * R)) R
  if (j i).1 then v else -v

lemma info {e : ℝ} [Cur] {R : ℝ} (hR : 0 < R) (j : Code e) :
    point R j ≠ 0 ∧ ‖point R j‖ ≤ R := /-impl-/ by
  have h (i : Fin 4) : 0 < |point R j i| ∧ |point R j i| ≤ R := by
    have := pos e
    have h : 0 < min (((j i).2.val + 1 : ℝ) * (step e * R)) R := by positivity
    simp only [point, apply_ite abs, abs_neg, ite_self, abs_of_pos h]
    exact ⟨h, min_le_right ..⟩
  exact ⟨fun he => (abs_pos.mp (h 0).1) (congrFun he 0),
    (pi_norm_le_iff_of_nonneg hR.le).mpr fun i => (h i).2⟩

lemma net (e : ℝ) [Cur] {R : ℝ} (hR : 0 < R) {x : X 4} (hx : ‖x‖ ≤ R) :
    ∃ j : Code e, ‖point R j - x‖ ≤ step e * R := /-impl-/ by
  have hs := pos e
  let d : ℝ := step e * R
  have hd : 0 < d := mul_pos hs hR
  have hi (i) : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
  refine ⟨fun i => (decide (0 ≤ x i), ⟨⌊|x i| / d⌋₊, ?_⟩), ?_⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ((div_le_iff₀ hd).mpr ?_))
    simpa [d, inv_mul_cancel_left₀ hs.ne'] using hi i
  rw [pi_norm_le_iff_of_nonneg hd.le]
  intro i
  let v := min ((⌊|x i| / d⌋₊ + 1 : ℝ) * d) R
  have hlo : |x i| ≤ v :=
    le_min ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)).le (hi _)
  have hhi : v ≤ |x i| + d := by
    refine (min_le_left ..).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add_left ((le_div_iff₀ hd).mp (Nat.floor_le (by positivity))) d
  change |(if decide (0 ≤ x i) then v else -v) - x i| ≤ d
  simp only [decide_eq_true_eq, abs_le]
  split
  · rename_i h
    rw [abs_of_nonneg h] at hlo hhi
    constructor <;> linarith only [hlo, hhi, hd]
  · rename_i h
    rw [abs_of_neg (not_le.mp h)] at hlo hhi
    constructor <;> linarith only [hlo, hhi, hd]

end CubeNet

/-! ## Realization

Against moderate derivatives, the grids at exponents -n test a bound at all
points (`of_net`). Also the number of required echo indices is small
(`Few.echo`), so this works for packets. -/

namespace WickOK

open CubeNet -- internal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {J P A : ℋ Type} [∀ [Cur], Fintype J]
    [∀ [Cur], Nonempty P]
    [∀ [Cur], Fintype A] [∀ [Cur], Nonempty A]
variable {w : ℋ ((J → ℝ) → A → ℝ)} (hw : WickOK N w)
    (hA : Few N A)
include hw hA

-- begin internal

section
omit hw hA

omit [FiniteDimensional ℝ E] in
private lemma of_net {f : ℋ (X 4 → E)} {e : ℝ} (hf : N.RegT f)
    (h : ∀ (n : ℕ) (p : ℋ (Code (-n))), N.Bd e (f (point 4 p))) (x : ℋ (X 4)) :
    N.Bd e (f x) := by
  obtain ⟨b, hb⟩ := hf.cBd 1
  obtain ⟨n, hn⟩ := exists_nat_gt (b - e)
  let y : ℋ (X 4) := Torus.Fold.rep x
  have hy [Cur] := net (-n) (by norm_num) (x := y)
    ((Torus.norm_le_of_mem_cube (Torus.Fold.rep_mem _)).trans Real.pi_le_four)
  let p : ℋ (Code (-n)) := hy.choose
  have hp : Ev (‖y - point 4 p‖ ≤ step (-n) * 4) :=
    Ev.all (by intro; rw [norm_sub_rev]; exact hy.choose_spec)
  have hD : N.g.Dom (f y - f (point 4 p)) (N.val ^ b * ‖y - point 4 p‖) :=
    Gauge.dom_segment fun z _ =>
      ⟨hb.mono fun h => h.reg.differentiable (by simp) z,
        fun i => Gauge.Dom.of_le (hb.mono fun h => (h.bound [i] le_rfl z).trans (le_abs_self _))⟩
  have he : Ev (f y = f x) := hf.per.mono fun h => h x _
  have hm : N.Mag (-n) (step (-n)) := N.pow_mag _
  have hd : N.Bd e (f y - f (point 4 p)) := by dominance only [hD, hm, hn, hp]
  exact (hd.add (h n p)).congr (he.mono fun h => by simpa)

omit [FiniteDimensional ℝ E] in
private lemma cost_of_net {a b e : ℝ} {f : ℋ (X 4 → E)} (hf : Packet a b f)
    (h : ∀ (n : ℕ) (p : ℋ (Code (-n))) (s : ℋ (Fin per)),
      N.Bd e (DSS.loc DSS.χ s.val f (point 4 p))) :
    Cost a b .sup e f := by
  refine ⟨fun _ _ _ => hf, fun s =>
    (PriceT.sup_iff.mpr ⟨fun _ _ _ => hf.band s, ?_⟩).tone⟩
  intro _ y
  let : Unique (Unit × Unit) := ⟨inferInstance, fun _ => Subsingleton.elim ..⟩
  refine (of_net (hf.band s).reg ?_ y).norm.congr (Ev.all (by intro; symm; rw [rss_unique]))
  intro n p
  -- Here ZMod per is also Fin per, as per is a successor.
  let t : ℋ (ZMod per) := s
  refine (h n p t).congr ?_
  evt [hf.echo] with he
  change DSS.loc DSS.χ ((s : ZMod per).val) f (point 4 p) = _
  rw [ZMod.val_intCast, Int.emod_def, mul_comm]
  simpa only [Int.cast_id] using congrFun
    ((he.loc_periodic DSS.χ).sub_int_mul_eq (x := s) (s / per)) (point 4 p)

private lemma lift {e : ℝ} {y : ℋ E}
    (h : ∀ k, N.Bd e (Complex.ofReal (Auer.proj E k y))) :
    N.Bd e y := by
  have hb : N.Bd e (∑ k, ‖Auer.proj E k y‖) :=
    Scale.Bd.sum _ fun k _ => (h k).norm.congr (Ev.all (by simp))
  have hd : N.g.Dom y (∑ k, ‖Auer.proj E k y‖) :=
    Gauge.Dom.of_le (Ev.all ((Auer.norm_le_sum _).trans (le_abs_self _)))
  dominance only [hb, hd]

end

open DSS in
private lemma safe_point {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    (hI : Few N I) (f : ℋ (I → P → A → X 4 → E)) (n : ℕ) (L : E →L[ℝ] ℂ) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ i : ℋ I,
      ∀ {a b e : ℝ},
        Price a b .pos e (fun p j (_ : Unit) => f i p j) →
        ∀ (p : ℋ P) (q : ℋ (Code (-n))) (s : ℋ (Fin per)),
          N.Bd (e+1.5*b) (L (loc χ s.val (∑ j, w x j • f i p j) (point 4 q))) := by
  filter_upwards [hw.simultaneous (hI.prod ((few (-n)).prod Few.echo)) (fun z p j _ =>
    L (loc χ z.2.2.val (f z.1 p j) (point 4 z.2.1)))] with x hx
  intro i a b e hf p q s
  have hf0 : Price 0 b .pos e (fun p j (_ : Unit) => f i p j) :=
    ⟨fun p j _ => (hf.packet p j ()).max_zero.mono (le_max_right ..) le_rfl, hf.tone⟩
  have ht := (hf0.loc_std s.val).clm L
  refine (hx (i, q, s) _ (Space.whitePoint hA (.const _) ht.band ht.tone (point 4 q)) p).congr
    (Ev.all ?_)
  simp [loc_sum window_χ, window_χ.loc_smul, Complex.real_smul]

-- end internal

/-- Simultaneous estimate with adaptive index and exponents. -/
theorem realize_many {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    (hI : Few N I)
    (f : ℋ (I → P → A → X 4 → E)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ i : ℋ I,
      ∀ {a b e : ℝ},
        Price a b .pos e (fun p j (_ : Unit) => f i p j) →
        ∀ p : ℋ P, Cost a b .sup (e + 1.5*b) (∑ j, w x j • f i p j) := /-impl-/ by
  filter_upwards [hw.bd hA,
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun k =>
    hw.safe_point hA hI f n (Complex.ofRealCLM.comp (Auer.proj E k))] with x hm hx
  intro i a b e hf p
  refine cost_of_net (Packet.finsetSum (by simpa using! hA) (fun j _ =>
    (hf.packet p j ()).smul ?_)) fun n q s => lift fun k => hx n k i hf p q s
  have hd : N.g.Dom (w x j) ‖w x‖ :=
    Gauge.Dom.of_le (Ev.all ((norm_le_pi_norm _ _).trans (le_abs_self _)))
  dominance only [hd, hm]

theorem realize {a b e : ℝ}
    {f : ℋ (P → A → X 4 → E)} (hf : Price a b .pos e (fun p j (_ : Unit) => f p j)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J,
      ∀ p : ℋ P, Cost a b .sup (e + 1.5*b) (∑ j, w x j • f p j) := /-impl-/ by
  filter_upwards [hw.realize_many hA (.const Unit) (fun _ => f)] with _ hx
  exact hx () hf

-- begin internal

-- Surject onto moderate level indices via the same bins.

omit hw hA in
private lemma cover (k : ℋ ℕ) (hk : N.Modt (DSS.level k)) :
    ∃ n : ℕ, ∃ i : ℋ (Bin (-n)), Ev (i.val = k) := by
  obtain ⟨b, hb⟩ := hk
  obtain ⟨n, hn⟩ := exists_nat_gt b
  refine ⟨n, ⟨min k _, Nat.lt_succ_of_le (min_le_right ..)⟩, ?_⟩
  evt [hb _ hn] with h
  apply min_eq_left
  refine Nat.le_floor (le_trans ?_ (le_trans h ?_))
  · refine le_trans ?_ (le_abs_self _)
    unfold DSS.level
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  · rw [step, Real.rpow_neg N.pos.le, inv_inv]

-- end internal

theorem realize_dy₂ (f : ℋ (ℕ → ℕ → P → A → X 4 → E)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J,
      ∀ k l : ℋ ℕ, N.Modt (DSS.level k) → N.Modt (DSS.level l) →
      ∀ {a b e : ℝ},
        Price a b .pos e (fun p j (_ : Unit) => f k l p j) →
        ∀ p : ℋ P, Cost a b .sup (e + 1.5*b) (∑ j, w x j • f k l p j) := /-impl-/ by
  filter_upwards [eventually_countable_forall.mpr fun m : ℕ =>
    eventually_countable_forall.mpr fun n : ℕ =>
    hw.realize_many hA ((fewBin (-m)).prod (fewBin (-n)))
      (fun z => f z.1.val z.2.val)] with x hx
  intro k l hk hl a b e hf p
  obtain ⟨m, i, hi⟩ := cover k hk
  obtain ⟨n, j, hj⟩ := cover l hl
  refine (hx m n (i, j) (hf.congr ?_) p).congr ?_
  all_goals
    evt [hi, hj]
    simp [hi, hj]

theorem realize_dy (f : ℋ (ℕ → P → A → X 4 → E)) :
    ∀ᶠ (x : ℋ (J → ℝ)) in safe N J, ∀ k : ℋ ℕ, N.Modt (DSS.level k) →
      ∀ {a b e : ℝ},
        Price a b .pos e (fun p j (_ : Unit) => f k p j) →
        ∀ p : ℋ P, Cost a b .sup (e + 1.5*b) (∑ j, w x j • f k p j) := /-impl-/ by
  filter_upwards [hw.realize_dy₂ hA (fun k _ => f k)] with x hx
  exact fun k hk => hx k k hk hk

end WickOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
