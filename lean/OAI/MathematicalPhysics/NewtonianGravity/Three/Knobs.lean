module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Order of choices in the encounter theorem (§CL)

We use `∀ᶠ k in hierarchy` to bookkeep dependencies among **fixed** exponents, constants
and truncation orders (`k : Knobs`). For example: an exponent γ must be chosen sufficiently
small depending on accuracy P, which is arbitrary after the choice of an exponent β > 0.
This is *outside* asymptotics in the large parameter L; for those one uses ordinary filters.

`k.hiq i` is an arbitrarily large positive rational knob at rank i (later ranks are large
compared to functions of earlier ranks); `k.loq i` its reciprocal. `k.hi` and `k.lo` are their
casts to ℝ; `k.ord` gives positive integer knobs. Names like `k.A`, `k.b` document shared
choices.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter

@[ext] structure Knobs where
  get : ℕ → Set.Ici (1 : ℚ)

namespace Knobs

instance : Inhabited Knobs := ⟨⟨fun _ ↦ ⟨1, Set.mem_Ici.mpr le_rfl⟩⟩⟩

def hiq (k : Knobs) (i : ℕ) : ℚ := k.get i

def loq (k : Knobs) (i : ℕ) : ℚ := (k.hiq i)⁻¹

noncomputable def hi (k : Knobs) (i : ℕ) : ℝ := k.hiq i

noncomputable def lo (k : Knobs) (i : ℕ) : ℝ := k.loq i

def ord (k : Knobs) (i : ℕ) : ℕ := ⌈k.hiq i⌉₊

section

variable (k : Knobs) (i : ℕ)

lemma one_le_hiq : 1 ≤ k.hiq i := (k.get i).2
lemma loq_le_one : k.loq i ≤ 1 := inv_le_one_of_one_le₀ (k.one_le_hiq i)

lemma hiq_pos : 0 < k.hiq i := zero_lt_one.trans_le (k.one_le_hiq i)
lemma loq_pos : 0 < k.loq i := inv_pos.mpr (k.hiq_pos i)

lemma ord_pos : 0 < k.ord i := Nat.ceil_pos.mpr (k.hiq_pos i)

lemma one_le_hi : 1 ≤ k.hi i := by unfold hi; exact_mod_cast k.one_le_hiq i
lemma lo_le_one : k.lo i ≤ 1 := by unfold lo; exact_mod_cast k.loq_le_one i

lemma hi_pos : 0 < k.hi i := Rat.cast_pos.mpr (k.hiq_pos i)
lemma lo_pos : 0 < k.lo i := Rat.cast_pos.mpr (k.loq_pos i)

lemma lo_eq_inv : k.lo i = (k.hi i)⁻¹ := Rat.cast_inv _

end

open Lean Meta Mathlib.Meta.Positivity in
@[positivity Knobs.hiq _ _, Knobs.loq _ _, Knobs.hi _ _, Knobs.lo _ _, Knobs.ord _ _]
meta def positivityKnob : PositivityExt where
  eval _ p? e := match p? with
  | none => pure .none
  | some _ => do
    let e' ← withReducible <| whnf e
    let nm ← match e'.getAppFn.constName? with
      | some ``hiq => pure ``hiq_pos
      | some ``loq => pure ``loq_pos
      | some ``hi => pure ``hi_pos
      | some ``lo => pure ``lo_pos
      | some ``ord => pure ``ord_pos
      | _ => throwError "not a knob"
    pure (.positive (mkAppN (mkConst nm) e'.getAppArgs))

end Knobs

/-- Keep the k prefix (ranks < i), use the l tail. Kept/used coordinates are
definitionally equal when ranks reduce to numerals. -/
def hybrid (i : ℕ) (k l : Knobs) : Knobs where
  get j := bif i.ble j then l.get j else k.get j

theorem hybrid_lt {i j : ℕ} (h : j < i) (k l : Knobs) :
    (hybrid i k l).get j = k.get j := by
  simp [hybrid, Bool.cond_eq_ite, Nat.ble_eq, h.not_ge]

theorem hybrid_ge {i j : ℕ} (h : i ≤ j) (k l : Knobs) :
    (hybrid i k l).get j = l.get j := by
  simp [hybrid, Bool.cond_eq_ite, Nat.ble_eq, h]

namespace Knobs

/-- Agree at all ranks < i. -/
def Agree (k l : Knobs) (i : ℕ) : Prop := ∀ j < i, k.get j = l.get j

lemma Agree.mono {k l : Knobs} {i j : ℕ} (h : k.Agree l i) (hj : j ≤ i) :
    k.Agree l j := fun a ha => h a (ha.trans_le hj)

lemma Agree.symm {k l : Knobs} {i : ℕ} (h : k.Agree l i) :
    l.Agree k i := fun a ha => (h a ha).symm

/-- A strategy chooses a lower bound for each knob using earlier knobs. -/
structure Strategy where
  atRank : Knobs → Knobs
  stable : ∀ {k l : Knobs} {i : ℕ}, k.Agree l i → (atRank k).get i = (atRank l).get i

def Strategy.valid (s : Strategy) (k : Knobs) := ∀ i, (s.atRank k).get i ≤ k.get i

instance : Inhabited Strategy := ⟨⟨fun _ => default, fun _ => rfl⟩⟩

def Strategy.both (s t : Strategy) : Strategy where
  atRank k := ⟨fun i => max ((s.atRank k).get i) ((t.atRank k).get i)⟩
  stable := fun h => congrArg₂ max (s.stable h) (t.stable h)

/-- Any prefix consistent with the strategy can be completed. -/
theorem Strategy.complete (s : Strategy) (k : Knobs) (r : ℕ)
    (hk : ∀ i < r, (s.atRank k).get i ≤ k.get i) :
    ∃ l : Knobs, l.Agree k r ∧ s.valid l := by
  let step (i : ℕ) (prev : ∀ j, j < i → Set.Ici (1 : ℚ)) :=
    if i < r then k.get i else
      (s.atRank ⟨fun j => if h : j < i then prev j h else k.get j⟩).get i
  let l : Knobs := ⟨fun i => Nat.strongRecOn i step⟩
  have hl (i) : l.get i = step i (fun j _ => l.get j) := Nat.strongRecOn_eq step i
  have ha : l.Agree k r := fun i hi => (hl i).trans (ite_eq_left hi)
  refine ⟨l, ha, fun i => ?_⟩
  by_cases hi : i < r
  · rw [s.stable (ha.mono hi.le), ha i hi]
    exact hk i hi
  · rw [hl, show step i _ = _ from ite_eq_right hi]
    apply le_of_eq
    apply s.stable
    intro j hj
    simp only [dite_eq_left hj]

end Knobs

open Knobs

/-- Large sets of knobs are those forced by a strategy. -/
def hierarchy : Filter Knobs where
  sets := {X | ∃ s : Strategy, ∀ k, s.valid k → k ∈ X}
  univ_sets := ⟨default, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨s, hs⟩ h
    exact ⟨s, fun k hk => h (hs k hk)⟩
  inter_sets := by
    rintro _ _ ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s.both t, fun k hk => ⟨
      hs k (fun i => le_trans (le_max_left _ _) (hk i)),
      ht k (fun i => le_trans (le_max_right _ _) (hk i))⟩⟩

theorem eventually_hierarchy {P : Knobs → Prop} :
    (∀ᶠ k in hierarchy, P k) ↔ ∃ s : Strategy, ∀ k, s.valid k → P k := Iff.rfl

instance : hierarchy.NeBot := by
  refine ⟨fun h => ?_⟩
  have : ∀ᶠ _ in hierarchy, False := h.symm ▸ eventually_bot
  obtain ⟨s, hs⟩ := eventually_hierarchy.mp this
  obtain ⟨k, -, hk⟩ := s.complete default 0 (fun _ h => (Nat.not_lt_zero _ h).elim)
  exact hs k hk

/-- Force a lower bound at a rank, depending only on earlier coordinates. -/
theorem eventually_above (i : ℕ) (b : Knobs → Set.Ici (1 : ℚ))
    (dep : ∀ k l : Knobs, k.Agree l i → b k = b l) :
    ∀ᶠ k in hierarchy, b k ≤ k.get i := by
  let s : Strategy := {
    atRank k := ⟨fun j => if j = i then b k else ⟨1, Set.mem_Ici.mpr le_rfl⟩⟩
    stable := by
      intro k l j h
      dsimp only
      by_cases e : j = i
      · subst j; simp only [↓reduceIte]; exact dep _ _ h
      simp only [ite_eq_right e] }
  exact ⟨s, fun k hk => by simpa [s] using hk i⟩

lemma hybrid_congr {r : ℕ} {k l : Knobs} (h : k.Agree l r) (m : Knobs) :
    hybrid r k m = hybrid r l m := by
  apply Knobs.ext; funext i
  rcases lt_or_ge i r with h' | h'
  · rw [hybrid_lt h', hybrid_lt h']; exact h _ h'
  · rw [hybrid_ge h', hybrid_ge h']

lemma hybrid_agree {r i : ℕ} (k : Knobs) {l l' : Knobs} (h : l.Agree l' i) :
    (hybrid r k l).Agree (hybrid r k l') i := by
  intro j hj
  rcases lt_or_ge j r with h' | h'
  · rw [hybrid_lt h', hybrid_lt h']
  · rw [hybrid_ge h', hybrid_ge h']; exact h _ hj

private lemma eventually_diag (r : ℕ) (T : Knobs → Strategy) (u : Knobs → Knobs)
    (hu : ∀ k, (T k).valid (u k)) :
    ∀ᶠ k in hierarchy, let p := hybrid r k default; (T p).valid (hybrid r (u p) k) := by
  let s : Strategy := {
    atRank k := let p := hybrid r k default
                hybrid r default ((T p).atRank (hybrid r (u p) k))
    stable := by
      intro k l i h
      dsimp only
      rcases lt_or_ge i r with h' | h'
      · rw [hybrid_lt h', hybrid_lt h']
      rw [hybrid_ge h', hybrid_ge h', hybrid_congr (h.mono h')]
      exact Strategy.stable _ (hybrid_agree _ h) }
  refine ⟨s, fun k hk => ?_⟩
  let p := hybrid r k default
  change (T p).valid _
  intro i
  rcases lt_or_ge i r with h | h
  · rw [hybrid_lt h, (T p).stable (l := u p) (fun j hj => hybrid_lt (hj.trans h) ..)]
    exact hu _ _
  · rw [hybrid_ge h]
    simpa only [s, hybrid_ge h] using hk i

theorem hierarchy_split (r : ℕ) {P : Knobs → Prop} :
    (∀ᶠ k in hierarchy, P k) ↔ ∀ᶠ k in hierarchy, ∀ᶠ l in hierarchy, P (hybrid r k l) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := eventually_hierarchy.mp h
    refine ⟨s, fun k hk => ?_⟩
    let t : Strategy := ⟨fun l => s.atRank (hybrid r k l),
      fun h => s.stable (hybrid_agree k h)⟩
    refine ⟨t, fun l hl => hs _ (fun i => ?_)⟩
    rcases lt_or_ge i r with h' | h'
    · rw [hybrid_lt h', s.stable (l := k) (fun j hj => hybrid_lt (hj.trans h') ..)]
      exact hk _
    · rw [hybrid_ge h']
      exact hl _
  intro h
  classical
  let good (p : Knobs) := ∀ᶠ l in hierarchy, P (hybrid r p l)
  let T (p : Knobs) := if hp : good p then (eventually_hierarchy.mp hp).choose else default
  have hu (p) : ∃ u, (T p).valid u := by
    exact (eventually_hierarchy.mpr ⟨T p, fun _ hu => hu⟩).exists
  let u p := (hu p).choose
  filter_upwards [h, eventually_diag r T u (fun p => (hu p).choose_spec)] with k hk hk'
  let p := hybrid r k default
  have a : p.Agree k r := fun _ hi => hybrid_lt hi ..
  have hp : good p := hk.mono fun l hl => (hybrid_congr a l).symm ▸ hl
  have val : (eventually_hierarchy.mp hp).choose.valid (hybrid r (u p) k) := by
    rw [← show T p = _ from dite_eq_left hp]
    exact hk'
  have hP := (eventually_hierarchy.mp hp).choose_spec _ val
  have e : hybrid r p (hybrid r (u p) k) = k := by
    apply Knobs.ext; funext i
    rcases lt_or_ge i r with h' | h'
    · rw [hybrid_lt h']; exact a _ h'
    · rw [hybrid_ge h', hybrid_ge h']
  exact e ▸ hP

lemma tendsto_knob_hiq (i : ℕ) : Tendsto (fun k => k.hiq i) hierarchy atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have h := eventually_above i
    (fun _ => ⟨max b 1, Set.mem_Ici.mpr (le_max_right _ _)⟩) (fun _ _ _ => rfl)
  exact h.mono fun _ hk => le_trans (le_max_left _ _) hk

lemma tendsto_knob_hi (i : ℕ) : Tendsto (fun k => k.hi i) hierarchy atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨q, hq⟩ := exists_rat_gt b
  filter_upwards [tendsto_atTop.mp (tendsto_knob_hiq i) q] with k hk
  exact hq.le.trans (Rat.cast_le.mpr hk)

lemma tendsto_knob_ord (i : ℕ) : Tendsto (fun k => k.ord i) hierarchy atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [tendsto_atTop.mp (tendsto_knob_hiq i) b] with k hk
  exact Nat.cast_le.mp (hk.trans (Nat.le_ceil _))

theorem project_knob (i : ℕ) {P : ℚ → Prop} :
    (∀ᶠ k in hierarchy, P (k.hiq i)) ↔ ∀ᶠ q in atTop, P q := by
  refine ⟨fun h => ?_, (tendsto_knob_hiq i).eventually⟩
  obtain ⟨s, hs⟩ := eventually_hierarchy.mp h
  obtain ⟨k, -, hk⟩ := s.complete default 0 (fun j hj => (Nat.not_lt_zero _ hj).elim)
  refine eventually_atTop.mpr ⟨k.hiq i, fun q hq => ?_⟩
  let m := hybrid i k ⟨fun _ => ⟨q, Set.mem_Ici.mpr ((k.one_le_hiq i).trans hq)⟩⟩
  have a : m.Agree k i := fun _ hj => hybrid_lt hj ..
  have e : m.hiq i = q := by rw [hiq, hybrid_ge le_rfl]
  have valid : ∀ j < i + 1, (s.atRank m).get j ≤ m.get j := by
    intro j hj
    have hj' := Nat.le_of_lt_succ hj
    rw [s.stable (a.mono hj')]
    apply le_trans (hk _)
    rcases hj'.eq_or_lt with rfl | lt
    · change k.hiq _ ≤ m.hiq _
      rw [e]; exact hq
    · exact le_of_eq (a.symm _ lt)
  obtain ⟨l, ha, hl⟩ := s.complete m _ valid
  have : l.hiq i = q := by rw [hiq, ha _ (Nat.lt_succ_self i)]; exact e
  exact this ▸ hs l hl

/-! ## Coarse bounds for pointwise comparisons (cf. `cost`, `rates`) -/

namespace Knobs

local notation "C" => 1000000000000

/-- Fixed numerical gaps (factor 10^12) between all successive knobs. -/
class Strong (k : Knobs) : Prop where
  large (i) : C < k.hi i
  gap_hi (i j) : i < j → C * k.hi i < k.hi j

theorem eventually_strong : ∀ᶠ k in hierarchy, Strong k := by
  -- strategy requiring immediate growth above the previous knob
  have hc : (1 : ℚ) ≤ C := by decide +kernel
  let s : Strategy := {
    atRank k := ⟨fun
      | 0 => ⟨C + 1, Set.mem_Ici.mpr (hc.trans (le_add_of_nonneg_right zero_le_one))⟩
      | i + 1 => ⟨C * k.hiq i + 1, Set.mem_Ici.mpr (le_add_of_nonneg_left
          (mul_nonneg (zero_le_one.trans hc) (k.hiq_pos i).le))⟩⟩
    stable := by
      intro k l i h; cases i with
      | zero => rfl
      | succ i =>
        have e : k.hiq i = l.hiq i := congrArg Subtype.val (h i (Nat.lt_succ_self _))
        exact Subtype.ext (congrArg (fun x => C * x + 1) e) }
  refine eventually_hierarchy.mpr ⟨s, fun k hk => ?_⟩
  have z : C + 1 ≤ k.hiq 0 := hk 0
  have step (i) : C * k.hiq i < k.hiq (i + 1) := by
    have : C * k.hiq i + 1 ≤ k.hiq (i + 1) := hk (i + 1)
    exact (lt_add_of_pos_right _ zero_lt_one).trans_le this
  have mono : Monotone k.hiq := monotone_nat_of_le_succ fun i =>
    le_trans (le_mul_of_one_le_left (k.hiq_pos i).le hc) (step i).le
  constructor
  · intro i
    have : C < k.hiq i :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le (z.trans (mono (Nat.zero_le i)))
    unfold hi
    exact_mod_cast this
  · intro i j hij
    have : C * k.hiq i < k.hiq j := (step i).trans_le (mono hij)
    unfold hi
    exact_mod_cast this

theorem cost_pair_eq (k : Knobs) (i) : k.hi i * k.lo i = 1 := by
  rw [k.lo_eq_inv, mul_inv_cancel₀ (k.hi_pos i).ne']

theorem cost_ord_bounds (k : Knobs) (i) : k.hi i ≤ k.ord i ∧ (k.ord i : ℝ) < k.hi i + 1 := by
  unfold hi ord
  constructor
  · exact_mod_cast Nat.le_ceil (k.hiq i)
  · exact_mod_cast Nat.ceil_lt_add_one (k.hiq_pos i).le

variable {k : Knobs} [Strong k]

theorem Strong.small (i) : C * k.lo i < 1 := by
  rw [← k.cost_pair_eq i]
  exact mul_lt_mul_of_pos_right (Strong.large i) (k.lo_pos i)

theorem Strong.gap_lo (i j) (h : i < j) : C * k.lo j < k.lo i := by
  rw [k.lo_eq_inv, k.lo_eq_inv, ← div_eq_mul_inv, ← one_div,
    div_lt_div_iff₀ (k.hi_pos j) (k.hi_pos i), one_mul]
  exact Strong.gap_hi i j h

end Knobs

/-! ## Named knobs

Rank table. "hi" knobs request sufficiently large exponents; "lo" knobs are sufficiently
small. All can be requested *independently* subject to order of ranks and "sufficiently".

```
1000 lo A       Encounter exponent. s=A/1000 separate abbreviation.
2000 lo η       geometry
3000 hi PT      terminal requested precision (reserved)
4000 hi PTin    terminal allowed input precision exponent (reserved)
5000 hi PM      measurement precision & loss
6000 hi bin     sensor bin precision
7000 hi grid    mesh depth coefficient
8000 hi PI      implementation requested precision
10000 hi gate   scheduled gate implementation precision
11000 hi letter shared letter precision
12000 hi tick   bottom tick accuracy
15000 lo mem    protected storage rate
16000 lo sch    schedule blocks count budget
17000 lo pad    padding ticks/letter budget
18000 lo symRate symbol generation rate
19000 lo prog   expanded virtual circuit length budget & gate description rate
20000 lo req    requested prediction/decoding rate
29000 hi syn    synthesis accuracy
30000 lo tiny   allowance for late losses o_*
31000 lo ρ      parabolic scale
32000 lo ν      header rate
35000 lo ey     yaw exponent
38000 ord K     long segment count
41000 lo b      depth
50000 hi thru   through accuracy
```

Intermediate ranks are available. For instance, use reserve precision/rate knobs at
ranks between 20000 and 29000 for predicting terminal maps (increasing ranks going upstream),
and between 32000 and 35000 for header setting computations.
-/

namespace Knobs

variable (k : Knobs)

noncomputable abbrev A := k.lo 1000
noncomputable abbrev η := k.lo 2000
noncomputable abbrev PT := k.hi 3000
noncomputable abbrev PTin := k.hi 4000
noncomputable abbrev PM := k.hi 5000
noncomputable abbrev bin := k.hi 6000
noncomputable abbrev grid := k.hi 7000
noncomputable abbrev PI := k.hi 8000
noncomputable abbrev gate := k.hi 10000
noncomputable abbrev letter := k.hi 11000
noncomputable abbrev tick := k.hi 12000
noncomputable abbrev mem := k.lo 15000
noncomputable abbrev sch := k.lo 16000
noncomputable abbrev pad := k.lo 17000
noncomputable abbrev symRate := k.lo 18000
noncomputable abbrev prog := k.lo 19000
noncomputable abbrev req := k.lo 20000
noncomputable abbrev syn := k.hi 29000
noncomputable abbrev tiny := k.lo 30000
noncomputable abbrev ρ := k.lo 31000
noncomputable abbrev ν := k.lo 32000
noncomputable abbrev ey := k.lo 35000
abbrev K := k.ord 38000
noncomputable abbrev b := k.lo 41000
noncomputable abbrev thru := k.hi 50000
noncomputable abbrev s := k.A / 1000

end Knobs
end OAI.MathematicalPhysics.NewtonianGravity.Three
