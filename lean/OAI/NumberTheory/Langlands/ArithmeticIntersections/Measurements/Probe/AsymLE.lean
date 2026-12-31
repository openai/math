module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.StateLimit

/-!
# Asymptotic comparison of probes

`WeakLE F x y` says that x is eventually below y up to arbitrarily small
price errors, in the strong sense using probe shifts. Also:
approximating a sequence of probes by states.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe

open Filter Topology
open scoped ENNReal

variable {ι : Type*} {F : Filter ι} {D : ι → ProbeData}

section
variable {L M : ι → Type}
variable [∀ i, Finite (L i)] [∀ i, Finite (M i)]
variable {x y z : ∀ i, Probe (D i) (L i)}

/-- Asymptotic comparison `x ≤ y`. -/
def WeakLE (F : Filter ι) (x y : ∀ i, Probe (D i) (L i)) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ i in F, x i ≤ (y i).shift r

theorem WeakLE.of_eventually (h : ∀ᶠ i in F, x i ≤ y i) : WeakLE F x y :=
  fun _ hr => h.mono fun _ h => h.trans (le_shift _ (by exact_mod_cast hr.le))

theorem WeakLE.of_le (h : x ≤ y) : WeakLE F x y := .of_eventually (.of_forall h)

@[simp] theorem WeakLE.refl : WeakLE F x x := .of_le le_rfl

theorem WeakLE.trans (h : WeakLE F x y) (h' : WeakLE F y z) : WeakLE F x z := by
  intro r hr
  filter_upwards [h _ (half_pos hr), h' _ (half_pos hr)] with i h₁ h₂
  simpa only [← EReal.coe_add, add_halves] using le_shift_trans h₁ h₂

theorem WeakLE.mul {x' y'} (h : WeakLE F x y) (h' : WeakLE F x' y') :
    WeakLE F (x * x') (y * y') := by
  intro r hr
  filter_upwards [h _ (half_pos hr), h' _ (half_pos hr)] with i h₁ h₂
  simpa only [Pi.mul_apply, ← EReal.coe_add, add_halves] using le_shift_mul h₁ h₂

theorem WeakLE.shift (h : WeakLE F x y) (a : ι → ℝ) :
    WeakLE F (fun i => (x i).shift (a i)) (fun i => (y i).shift (a i)) := by
  intro r hr
  filter_upwards [h r hr] with i hi
  rw [shift_shift, add_comm, ← shift_shift]
  exact shift_mono hi le_rfl

theorem weakLE_shift_left (a : ι → ℝ) :
    WeakLE F (fun i => (x i).shift (a i)) y ↔
      WeakLE F x (fun i => (y i).shift (-(a i) : ℝ)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [-EReal.coe_neg, ← EReal.coe_add] using h.shift (-a)
  · simpa [-EReal.coe_neg, ← EReal.coe_add] using h.shift a

theorem WeakLE.pull (h : WeakLE F x y) (f : ∀ i, M i → L i) :
    WeakLE F (fun i => pull (f i) (x i)) (fun i => pull (f i) (y i)) :=
  fun r hr => (h r hr).mono fun i hi => by simpa using pull_mono (f i) hi

theorem WeakLE.of_pos
    (h : ∀ r : ℝ, 0 < r → WeakLE F x (fun i => (y i).shift r)) :
    WeakLE F x y :=
  fun r hr => (h _ (half_pos hr) _ (half_pos hr)).mono fun i hi => by
    simpa only [shift_shift, ← EReal.coe_add, add_halves] using hi

/-- Approximate comparison both ways. -/
structure Approx (F : Filter ι) (x y : ∀ i, Probe (D i) (L i)) : Prop where
  le : WeakLE F x y
  ge : WeakLE F y x

@[simp] theorem Approx.refl : Approx F x x := ⟨.refl,.refl⟩

theorem Approx.symm (h : Approx F x y) : Approx F y x := ⟨h.ge,h.le⟩

theorem Approx.trans (h : Approx F x y) (h' : Approx F y z) : Approx F x z :=
  ⟨h.le.trans h'.le, h'.ge.trans h.ge⟩

theorem Approx.mul {x' y'} (h : Approx F x y) (h' : Approx F x' y') :
    Approx F (x * x') (y * y') :=
  ⟨h.le.mul h'.le, h.ge.mul h'.ge⟩

theorem Approx.shift (h : Approx F x y) (a : ι → ℝ) :
    Approx F (fun i => (x i).shift (a i)) (fun i => (y i).shift (a i)) :=
  ⟨h.le.shift _, h.ge.shift _⟩

theorem Approx.pull (h : Approx F x y) (f : ∀ i, M i → L i) :
    Approx F (fun i => pull (f i) (x i)) (fun i => pull (f i) (y i)) :=
  ⟨h.le.pull _, h.ge.pull _⟩

theorem weakLE_iff_gap : WeakLE F x y ↔ Tendsto (fun i => gap (y i) (x i)) F (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h e he
    obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    filter_upwards [h r (ENNReal.ofReal_pos.mp hr)] with i hi
    exact (gap_le_ofReal hi).trans hr'.le
  · intro h r hr
    filter_upwards [h _ (ENNReal.ofReal_pos.mpr hr)] with i hi
    exact (gap_le_ofReal_iff hr.le).mp hi

end

variable {L : Type} [Finite L] {x : ∀ i, Probe (D i) L}

@[simp] theorem weakLE_const [F.NeBot] {d : ProbeData} (x y : Probe d L) :
    WeakLE F (fun _ => x) (fun _ => y) ↔ x ≤ y :=
  ⟨fun h => le_of_le_shift fun r hr => (h r hr).exists.choose_spec,
   fun h => .of_le fun _ => h⟩

variable {U : Ultrafilter ι} {u v : ∀ i, State (D i) L}

theorem weakLE_state :
    WeakLE U (fun i => (v i).val) (fun i => (u i).val) ↔ State.Free U u v := by
  rw [weakLE_iff_gap, State.free_iff]
  rfl

theorem weakLE_gapLim_le {a : ℝ} (ha : 0 ≤ a) :
    WeakLE U (fun i => (v i).val) (fun i => (u i).val.shift a) ↔
      State.gapLim U u v ≤ ENNReal.ofReal a := by
  constructor
  · intro h
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    refine le_trans ?_ hr'.le
    have har : a < r := lt_of_not_ge fun h => hr.not_ge (ENNReal.ofReal_le_ofReal h)
    refine State.gapLim_le ?_
    filter_upwards [h _ (sub_pos.mpr har)] with i hi
    exact gap_le_ofReal (by simpa [shift_shift, ← EReal.coe_add, -EReal.coe_sub] using hi)

  · intro h r hr
    have ht : State.gapLim U u v < ENNReal.ofReal (a+r) := lt_of_le_of_lt h (by
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith)
    filter_upwards [(State.tendsto_gap ..).eventually (gt_mem_nhds ht)] with i hi
    rw [shift_shift, ← EReal.coe_add]
    exact (gap_le_ofReal_iff (by linarith)).mp hi.le

section Round

variable {d : ProbeData}

/-- A single probe can be rounded with errors controlled by its state defects. -/
private theorem exists_round (x : Probe d L) :
    ∃ s : State d L, (∀ l, x.point l ≠ ⊤) → ∀ r : ℝ, 0 ≤ r → 1 ≤ x.shift r →
      x * x ≤ x.shift r → (x ≤ s.val.shift r ∧ s.val ≤ x.shift r) := by
  by_cases hp : ∀ l, x.point l ≠ ⊤
  swap
  · exact ⟨⊥,fun h => (hp h).elim⟩
  by_cases ht : gap x (x * x) = ∞
  · refine ⟨⊥,fun _ _ _ _ h => False.elim ?_⟩
    exact ENNReal.ofReal_ne_top (top_unique (ht ▸ gap_le_ofReal h))
  let c := (gap x (x * x)).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hc' : x * x ≤ x.shift c :=
    (gap_le_ofReal_iff hc).mp (by simp [c, ENNReal.ofReal_toReal ht])
  let y := x.shift (-c : ℝ)
  have hm : y * y ≤ y := by
    simp only [y, mul_shift, shift_mul]
    apply shift_mono _ le_rfl
    simpa using (shift_le_iff (-c)).mpr (by simpa using hc')
  have hm' : (1 ⊔ y) * (1 ⊔ y) ≤ 1 ⊔ y := by
    conv_lhs => rw [sup_eq_iSup]
    simp only [iSup_mul, mul_iSup]
    simp only [iSup_bool_eq, Bool.cond_true, Bool.cond_false]
    simp [hm.trans (le_sup_right (a := 1))]
  have hp' (l) : point (1 ⊔ y) l ≠ ⊤ := by
    rw [sup_eq_iSup, point_iSup, iSup_bool_eq]
    simp [y]
    exact EReal.add_ne_top (hp l) (by simp)
  refine ⟨State.mk' _ le_sup_left hm' hp', fun _ r hr h1 h2 => ?_⟩

  have hcr : c ≤ r := (ENNReal.toReal_le_of_le_ofReal hr (gap_le_ofReal h2))
  constructor
  · exact (show x ≤ y.shift c by simp [y, -EReal.coe_neg, ← EReal.coe_add]).trans
      (shift_mono le_sup_right (by exact_mod_cast hcr))
  · exact sup_le h1 (shift_mono le_rfl (by exact_mod_cast (show -c ≤ r by linarith)))

end Round

/-- Probe sequence satisfying the state axioms up to asymptotic error
(and with point values eventually less than top) is close to a state sequence. -/
theorem approx_state (h1 : WeakLE F 1 x) (hm : WeakLE F (x * x) x)
    (hp : ∀ l, ∀ᶠ i in F, (x i).point l ≠ ⊤) :
    ∃ s : ∀ i, State (D i) L, Approx F x (fun i => (s i).val) := by
  choose s hs using fun i => exists_round (x i)
  refine ⟨s, ?_, ?_⟩
  · intro r hr
    filter_upwards [eventually_all.mpr hp, h1 r hr, hm r hr] with i hp h1 hm
    exact (hs i hp r hr.le h1 hm).1
  · intro r hr
    filter_upwards [eventually_all.mpr hp, h1 r hr, hm r hr] with i hp h1 hm
    exact (hs i hp r hr.le h1 hm).2

theorem point_ne_top_of_shift {d : ProbeData} {x y : Probe d L} {l}
    {r : ℝ} (h : x ≤ y.shift r) (hp : y.point l ≠ ⊤) : x.point l ≠ ⊤ := by
  refine ((point_mono h l).trans_lt ?_).ne
  rw [point_shift]
  exact lt_top_iff_ne_top.mpr (EReal.add_ne_top hp (by simp))

theorem isState_approx_const {d : ProbeData} {x : ι → Probe d L} [F.NeBot]
    (h1 : WeakLE F 1 x) (hm : WeakLE F (x * x) x)
    (hp : ∀ l, ∀ᶠ i in F, (x i).point l ≠ ⊤)
    {p : Probe d L} (ha : Approx F x (fun _ => p)) :
    ∃ s : State d L, s.val = p := by
  have pp := (ha.ge.mul ha.ge).trans (hm.trans ha.le)
  refine ⟨State.mk' p ((weakLE_const ..).mp (h1.trans ha.le)) ((weakLE_const ..).mp pp)
    (fun l => ?_), rfl⟩
  obtain ⟨i,hi,hp⟩ := ((ha.ge _ one_pos).and (hp l)).exists
  exact point_ne_top_of_shift hi hp

/-- Convenient extension of limits to a total function on sequences of probes. -/
def netLimit {d : ProbeData} (p : ℕ → Probe d L) : Probe d L :=
  ⨅ n, ⨆ m, ⨆ (_ : n ≤ m), p m

theorem netLimit_le {d : ProbeData} {p : ℕ → Probe d L} {q} (n)
    (h : ∀ m ≥ n, p m ≤ q) : netLimit p ≤ q :=
  iInf_le_of_le n (iSup₂_le h)

theorem le_netLimit {d : ProbeData} {p : ℕ → Probe d L} {q} (n)
    (h : ∀ m ≥ n, q ≤ p m) : q ≤ netLimit p :=
  le_iInf fun k => le_iSup₂_of_le _ (le_max_left k n) (h _ (le_max_right k n))

private theorem forall_eventually_diagonal {n : ι → ℕ} {p : ι → ℕ → Prop}
    (h : ∀ m : ι → ℕ, (∀ i, n i ≤ m i) → ∀ᶠ i in F, p i (m i)) :
    ∀ᶠ i in F, ∀ m ≥ n i, p i m := by
  have this (i) : ∃ m ≥ n i, p i m → ∀ k ≥ n i, p i k := by
    by_cases he : ∀ k ≥ n i, p i k
    · exact ⟨_,le_rfl,fun _ => he⟩
    · push Not at he
      obtain ⟨k,hk,hp⟩ := he
      exact ⟨k,hk,fun h => (hp h).elim⟩
  choose m hm hp using this
  exact (h m hm).mono hp

/-- To compare a probe sequence to a (componentwise) limit of probes, one can
compare it to diagonals through the matrix of approximants. -/
theorem approx_netLimit {p : ∀ i, ℕ → Probe (D i) L} (n : ι → ℕ)
    (h : ∀ m : ι → ℕ, (∀ i, n i ≤ m i) → Approx F x (fun i => p i (m i))) :
    Approx F x (fun i => netLimit (p i)) where
  le r hr := by
    have h' : ∀ᶠ i in F, ∀ m ≥ n i, x i ≤ (p i m).shift r :=
      forall_eventually_diagonal fun _ hm => (h _ hm).le _ hr
    filter_upwards [h'] with i hi
    have : (x i).shift (-r : ℝ) ≤ netLimit (p i) :=
      le_netLimit (n i) fun m hm => (shift_le_iff _).mpr (by simpa using hi m hm)
    simpa using (shift_le_iff _).mp this
  ge r hr := by
    have h' : ∀ᶠ i in F, ∀ m ≥ n i, p i m ≤ (x i).shift r :=
      forall_eventually_diagonal fun _ hm => (h _ hm).ge _ hr
    exact h'.mono fun _ hi => netLimit_le _ hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe

