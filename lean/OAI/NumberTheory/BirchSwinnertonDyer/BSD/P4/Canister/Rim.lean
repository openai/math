module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Tandem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Flask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Shoulder and expansion choices
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filling

/-- Adjustable slowly varying polynomial. -/
structure Meter where
  g : ℤ → ℤ
  poly : Poly (↑) (fun i => (g i : ℝ))
  pos (i) : 1 ≤ g i
  near (i j) (h : |j - i| ≤ 2) : 10000 * g j ≤ 10004 * g i
  step {i} (hi : 0 ≤ i) : g i ≤ g (i + 1)

namespace Meter

open Filter Topology

/-- Same shifted-power trick as in Soundings, here with a smaller
allowance for variation. -/
lemma dominates {f : ℤ → ℝ} (hf : Poly (↑) f) :
    ∃ m : Meter, ∀ i, f i ≤ m.g i := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨n, hn⟩ := P.power
  have a : Tendsto (fun z : ℤ => (1 + 2 / (z : ℝ)) ^ n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_intCast_atTop_atTop)).pow n
  obtain ⟨z, hz, c⟩ := ((eventually_ge_atTop 2).and
    (a.eventually (ge_mem_nhds (show (1 : ℝ) < 1.0004 by norm_num)))).exists
  have l : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have p : (0 : ℝ) < z := by linarith
  let g (i) := (z+|i|) ^ n
  have grow : ∀ i, f i ≤ g i := fun i => by
    unfold g; push_cast
    refine (le_abs_self _).trans ((hP i).trans ((hn _ (abs_nonneg _)).trans ?_))
    gcongr
  refine ⟨⟨g, ?_, fun i => have := abs_nonneg i; one_le_pow₀ (by omega), ?_, ?_⟩, grow⟩
  · unfold g
    push_cast
    growth_bound
  · intro i j e
    suffices (g j : ℝ) ≤ 1.0004 * g i by
      exact_mod_cast show 10000 * (g j : ℝ) ≤ 10004 * g i by linarith
    unfold g
    push_cast
    have d : |(j : ℝ)| - |(i : ℝ)| ≤ 2 := (abs_sub_abs_le_abs_sub ..).trans (by exact_mod_cast e)
    calc
      _ ≤ ((1 + 2 / z) * ((z : ℝ)+|(i : ℝ)|)) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_mul, mul_add (2 / (z : ℝ)), div_mul_cancel₀ _ p.ne']
        linarith [show 0 ≤ 2 / (z : ℝ)*|(i : ℝ)| by positivity]
      _ ≤ _ := by rw [mul_pow]; gcongr
  · intro i hi
    unfold g
    rw [abs_of_nonneg hi, abs_of_nonneg (show 0 ≤ i + 1 by omega)]
    exact pow_le_pow_left₀ (by omega) (by omega) _

variable (m : Meter)

/-- Shoulder offset. -/
def shoulder (i) := 10000 * m.g i

/-- Degree offset. We use index i on residue terms, i-1 on
disk terms, so same offset on a fiber term. -/
def swell (i) := 100 * m.g i * (|i|+1)

lemma poly_shoulder : Poly (↑) (fun i => (m.shoulder i : ℝ)) := by
  have := m.poly
  unfold shoulder
  push_cast
  growth_bound

lemma poly_swell : Poly (↑) (fun i => (m.swell i : ℝ)) := by
  have := m.poly
  unfold swell
  push_cast
  growth_bound

lemma near' {i j} (h : |j - i| ≤ 2) : 9996 * m.g i ≤ m.shoulder j := by
  have := m.near j i (by rwa [abs_sub_comm])
  unfold shoulder
  linarith [m.pos i]

lemma shoulder_nonneg (i) : 0 ≤ m.shoulder i := by unfold shoulder; linarith [m.pos i]

lemma swell_ge (i) : 100 * m.g i ≤ m.swell i :=
  le_mul_of_one_le_right (by linarith [m.pos i]) (by linarith [abs_nonneg i])

lemma swell_nonneg (i) : 0 ≤ m.swell i := by linarith [m.swell_ge i, m.pos i]

lemma swell_step {i} (hi : 0 ≤ i) : m.swell i + 100 * m.g i ≤ m.swell (i + 1) := by
  rw [swell, swell, abs_of_nonneg hi, abs_of_nonneg (show 0 ≤ i + 1 by omega), ← mul_add_one]
  gcongr; exact m.step hi

variable {p : Nat.Primes} (r : Radius p)

/-- Paired weights b. -/
def b (i) (k : Bin p) := max 0 (wt (fast r) k - m.shoulder i)

/-- Unpaired weights b', indexed first by original disk degree, then lane. -/
def wide (n i) (k : Bin p) :=
  max (m.b r i k) (wt (slow r) k + m.swell (n - 1))

def hot (i : ℤ) (n : ℕ) : Set (Bin p) := {k | m.b r i k > 1000 * n}

lemma b_nonneg (i) : 0 ≤ m.b r i := fun _ => le_max_left ..

lemma b_le (i) : m.b r i ≤ wt (fast r) :=
  fun _ => max_le (wt_nonneg (fast_pos r).le _) (sub_le_self _ (m.shoulder_nonneg i))

lemma b_wide (n i) : m.b r i ≤ m.wide r n i := fun _ => le_max_left ..

lemma wide_le (n i k) : m.wide r n i k ≤ wt (fast r) k + m.swell (n - 1) :=
  max_le ((m.b_le r i k).trans (le_add_of_nonneg_right (m.swell_nonneg _)))
    (add_le_add_left (wt_mono (slow_lt r).le _) _)

/-- Common depth estimate around lane i. -/
def flick (i : ℤ) (n : ℕ) : ℝ :=
  (9996 * (m.g i : ℝ) + 1000 * n) / fast r

lemma flick_eq (i n) : fast r * m.flick r i n = 9996 * (m.g i : ℝ) + 1000 * n :=
  mul_div_cancel₀ _ (fast_pos _).ne'

lemma hot_eval {i k n} (h : k ∈ m.hot r i n) :
    m.b r i k = wt (fast r) k - m.shoulder i := by
  change m.b r i k > 1000 * n at h
  unfold b at *
  omega

lemma hot_aft {i j} (h : |j - i| ≤ 2) (n) :
    m.hot r j n ⊆ aft p (m.flick r i n) := by
  intro k e
  have hk : 1000 * n ≤ m.b r j k := le_of_lt e
  rw [m.hot_eval r e] at hk
  refine (div_le_iff₀' (fast_pos _)).mpr (le_trans ?_ (Int.floor_le _))
  exact_mod_cast (show _ ≤ wt (fast r) k by have := m.near' h; omega)

/-- Lower bound for admissible tail cutoffs. -/
def low (i : ℤ) : ℝ :=
  ((m.shoulder i : ℝ) + 1 + m.swell i + m.swell (i - 1)) * 500 / fast r

lemma poly_low : Poly (↑) (m.low r) := by
  have := m.poly_swell
  have := m.poly_shoulder
  have h : Poly (↑) (fun i => (m.swell (i - 1) : ℝ)) :=
    (m.poly_swell.comp (fun i => i - 1)).mono (by
      push_cast
      growth_bound)
  unfold low
  growth_bound

lemma low_cost (i) : (m.g i : ℝ) + 2 ≤ m.low r i := by
  have l : (m.g i : ℝ) ≥ 1 := by exact_mod_cast m.pos i
  have s j : 0 ≤ (m.swell j : ℝ) := by exact_mod_cast m.swell_nonneg j
  apply (le_div_iff₀ (fast_pos _)).mpr
  unfold shoulder
  push_cast
  nlinarith [fast_le r, s i, s (i - 1)]

lemma deep {i k} (h : m.low r i ≤ dep k) :
    k ∈ m.hot r i 0 ∧ ∀ n, n = i ∨ n = i + 1 → m.wide r n i k = m.b r i k := by
  have w : slow r = 0.998 * fast r := rfl
  have v := (div_le_iff₀' (fast_pos _)).mp h
  have x : wt (slow r) k + m.swell i + m.swell (i - 1) + 1 + m.shoulder i ≤ wt (fast r) k := by
    apply Int.le_floor.mpr
    push_cast
    unfold wt
    rw [w]
    linarith [Int.floor_le (0.998 * fast r * dep k)]
  have := m.swell_nonneg i
  have := m.swell_nonneg (i - 1)
  constructor
  · have := wt_nonneg (slow_pos r).le k
    simp only [hot, b, _root_.Set.mem_ofPred_eq]
    omega
  · rintro n (rfl|rfl)
    · unfold wide b
      omega
    · unfold wide b
      rw [add_sub_cancel_right]
      omega

end Meter

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

open Local P3.Paired

lemma subobj_sup [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y : C} (s : BinSum X Y)
    (A B : Subobject X) (u v : Subobject Y) :
    s.subobj (A ⊔ B) (u ⊔ v) = s.subobj A u ⊔ s.subobj B v := by
  simp only [BinSum.subobj, push_sup]
  ac_rfl

lemma subobj_inf [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {X Y : C} (s : BinSum X Y)
    (A B : Subobject X) (u v : Subobject Y) :
    s.subobj (A ⊓ B) (u ⊓ v) = s.subobj A u ⊓ s.subobj B v := by
  simp only [BinSum.subobj_eq_pull, pull_inf]
  ac_rfl

-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

namespace Plan

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H} (P : Plan r j A)

abbrev box (i) := (P.lane i).box r.cut

abbrev dry (i) := P.shelf i 0

abbrev dew (i) := P.shelf i (wt (slow r))

abbrev mist (i) := P.shelf i (wt (fast r))

variable (m : Meter)

abbrev pot (i) := P.shelf i (m.b r i)

abbrev saucer (n i) := P.shelf i (m.wide r n i)

abbrev steam (n : ℕ) (i) := (P.box i).piece (m.b r i) (m.hot r i n)

lemma pot_fits (i) : (P.box i).Fits (m.b r i) :=
  ⟨0, fun k => by rw [add_zero]; exact m.b_le r i k⟩

lemma dry_pot (i) : P.dry i ≤ P.pot m i := (P.box i).shelf_mono (m.b_nonneg r i)

lemma pot_saucer (n i) : P.pot m i ≤ P.saucer m n i :=
  (P.box i).shelf_mono (m.b_wide r n i)

lemma mist_pot (i) : scale p (m.shoulder i) (P.mist i) ≤ P.pot m i := by
  rw [Carton.scale_shelf]
  exact Carton.shelf_mono _ fun _ => le_max_right ..

lemma steam_pot (n i) : P.steam m n i ≤ P.pot m i := Carton.piece_le_shelf ..

lemma pot_split (i) : P.pot m i = P.dry i ⊔ P.steam m 0 i := by
  refine le_antisymm ?_ (sup_le (P.dry_pot m i) (P.steam_pot ..))
  refine ((P.box i).shelf_split _ (m.hot r i 0)).le.trans ?_
  refine sup_le le_sup_right (le_sup_of_le_left ?_)
  refine le_trans ?_ ((P.box i).piece_univ 0).le
  exact (P.box i).piece_mono (Set.subset_univ _) (by simp [Meter.hot])

lemma saucer_split (n i) :
    P.saucer m n i = P.pot m i ⊔ scale p (-m.swell (n - 1)) (P.dew i) := by
  rw [Carton.scale_shelf]
  simp only [sub_neg_eq_add]
  exact Carton.shelf_max ..

lemma steam_flick {i k} (h : |k - i| ≤ 2) (n) :
    P.steam m n k ≤ scale p (9996 * m.g i) ((P.lane k).nozzle r.cut (m.flick r i n)) := by
  rw [Carton.scale_piece]
  refine Carton.piece_mono _ (m.hot_aft r h n) fun d hd => ?_
  rw [m.hot_eval r hd]
  have := m.near' h
  omega

lemma saucer_tail {i S} (hi : m.low r i ≤ S) {n} (hn : n = i ∨ n = i + 1) :
    P.saucer m n i ⊓ (P.lane i).tail r.cut S ≤ P.steam m 0 i :=
  (P.box i).piece_mono (w := m.wide r n i) (s := aft p S)
    (fun _ h => (m.deep r (hi.trans h)).1)
    (fun _ h => ((m.deep r (hi.trans h)).2 n hn).le)

end Plan

namespace Plan

variable {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair C ℤ} {A : PairedSlot p H} (P : Plan r j A)

abbrev bin := std P.Y

abbrev Dry (i) := P.bin.total P.dry i

abbrev Dew (i) := P.bin.total P.dew i

abbrev Mist (i) := P.bin.total P.mist i

abbrev BasicD := (Blocks.basic P.Y).d P.bin

variable (m : Meter)

abbrev Pot (i) := P.bin.total (P.pot m) i

abbrev Saucer (i) := P.bin.total (P.saucer m i) i

abbrev Steam (n i) := P.bin.total (P.steam m n) i

lemma Pot_split (i) : P.Pot m i = P.Dry i ⊔ P.Steam m 0 i := by
  unfold Pot Sums.total
  rw [pot_split, pot_split, subobj_sup]

lemma Saucer_split (i) :
    P.Saucer m i = P.Pot m i ⊔ scale p (-m.swell (i - 1)) (P.Dew i) := by
  unfold Saucer Sums.total
  rw [saucer_split, saucer_split, subobj_sup, scale_subobj]

lemma dew_mist (i) : P.dew i ≤ P.mist i :=
  Carton.shelf_mono _ (wt_mono (slow_lt _).le)

lemma Dew_Mist (i) : P.Dew i ≤ P.Mist i :=
  BinSum.subobj_mono _ (P.dew_mist _) (P.dew_mist _)

lemma volume_zero (i) : P.volume i 0 = P.Mist i := by
  unfold volume Stock.nozzle
  rw [Stock.barrel_zero, Stock.barrel_zero]

lemma Mist_Pot (i) : scale p (10004 * m.g i) (P.Mist (i + 1)) ≤ P.Pot m (i + 1) := by
  rw [scale_subobj]
  refine BinSum.subobj_mono _ ((scale_anti _ ?_ _).trans (P.mist_pot ..))
    ((scale_anti _ ?_ _).trans (P.mist_pot ..)) <;> exact m.near _ _ (by simp)

lemma Steam_flick (i n) :
    P.Steam m n i ≤ scale p (9996 * m.g i) (P.volume i (m.flick r i n)) := by
  rw [scale_subobj]
  exact BinSum.subobj_mono _ (P.steam_flick m (by simp) n)
    (P.steam_flick m (by simp) n)

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
