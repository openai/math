module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Sums over station sites

A sum in the station lattice is integral against the counting measure `siteZ`.
For a function f use

`∫ᶻ i, f i ∂siteZ`.

It represents a finite sum on the level of sequences when `Lifts f`.
We give elementary manipulations here, including two telescoping principles.
Full sum manipulations require `[SiteTheory]`; for generic properties
(Fubini, integration of arcs, ...) see also the integration API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open Ultra ZoomCalc

section
variable [Request] [Design] [Block] [Loom]

/-! ## Internal site model -/

namespace Site

/-- Last ordinary site. -/
@[expose] def last : Site := ⟨Loom.N, Loom.N_int, Loom.N_pos.le, le_rfl⟩

@[simp] theorem le_last (i : Site) : i ≤ last := i.le_N

variable {i j : Site} {n : Hy ℕ} {x : Hy ℝ}

theorem reads_round (hx : Reads i x) :
    Reads i (↑(round x).toNat) := by
  have h := round_reads i.int hx
  have h0 : Reads (0 : K) (↑(0 : ℤ)) := by simpa only [Int.cast_zero] using Reads.zeroK
  exact reads_iff.mpr (h.congr (((h0.le_int_iff h).mp i.nonneg).mono
    fun g => by rw [← Int.cast_natCast, Int.toNat_of_nonneg g]))

/-- Raw natural number index of a site. -/
def tick (i : Site) : Hy ℕ := (round (rep i)).toNat

theorem reads_tick (i : Site) : Reads i (↑(tick i)) := reads_round (.rep i)

@[expose] def stop : Hy ℕ := tick last

theorem reads_stop : Reads Loom.N (↑stop) := reads_tick last

theorem reads_nat_iff : Reads i (↑n) ↔ Ev (n = tick i) := by
  constructor
  · intro h
    simpa only [round_natCast, Int.natCast_inj] using ((eq_ev h (reads_tick i)).mp rfl)
  · exact fun h => (reads_tick i).congr (h.mono fun e => congrArg _ e.symm)

theorem le_tick : i ≤ j ↔ Ev (tick i ≤ tick j) := by
  simpa only [round_natCast, Int.ofNat_le] using le_ev (reads_tick i) (reads_tick j)

theorem lt_tick : i < j ↔ Ev (tick i < tick j) := by
  simpa only [round_natCast, Int.ofNat_lt] using lt_ev (reads_tick i) (reads_tick j)

theorem eq_tick : i = j ↔ Ev (tick i = tick j) := by
  simpa only [round_natCast, Int.natCast_inj] using eq_ev (reads_tick i) (reads_tick j)

theorem tick_le_stop (i : Site) : Ev (tick i ≤ stop) := le_tick.mp (le_last i)

theorem tick_round (hx : Reads i x) : Ev ((round x).toNat = tick i) :=
  reads_nat_iff.mp (reads_round hx)

theorem tick_zero : Ev (tick 0 = 0) := by
  simpa using (tick_round (i := 0) Reads.zeroK).mono Eq.symm

theorem tick_sound (hn : Ev (n ≤ stop)) : ∃ i : Site, Ev (n = tick i) := by
  have h₁ : Ev (0 ≤ (n : ℝ)) := .of_forall (Nat.cast_nonneg _)
  have h₂ := hn.mono fun h => (Nat.cast_le (α := ℝ)).mpr h
  obtain ⟨a, ha⟩ := (reads_stop.moderate.of_bound (.of_le h₁ h₂)).exists_value
  have ia : IntK a := ⟨n, by simpa only [Int.cast_natCast] using ha⟩
  exact ⟨⟨a, ia, ha.nonneg h₁, ha.le reads_stop h₂⟩, reads_nat_iff.mp ha⟩

section
variable {A R : Type} [Reps A R] {f : Site → A} {g : Hy (ℕ → R)}

/-- Criterion to represent a function; use only exact integer inputs. -/
@[expose] def Ticks (f : Site → A) (g : Hy (ℕ → R)) : Prop :=
  ∀ i, Reads (f i) (g (tick i))

theorem Ticks.modelsOn (hg : Ticks f g) :
    ModelsOn f (fun x => g (round x).toNat) Set.univ :=
  fun i _ _ hx => (hg i).congr ((tick_round hx).mono fun e => congrArg _ e.symm)

theorem Ticks.lifts (hg : Ticks f g) : Lifts f := ⟨_, hg.modelsOn⟩

theorem ticks_of_modelsOn {r : Hy (ℝ → R)} (h : ModelsOn f r Set.univ) :
    Ticks f (fun n => r n) := fun i => h (Set.mem_univ _) (reads_tick i)

theorem lifts_iff_ticks : Lifts f ↔ ∃ g : Hy (ℕ → R), Ticks f g :=
  ⟨fun ⟨_, h⟩ => ⟨_, ticks_of_modelsOn h⟩, fun ⟨_, h⟩ => h.lifts⟩

end

/-! ## The rule -/

@[expose] def rule : Hy (Rule ℝ) where
  Index := ℕ
  indices := Finset.range (stop + 1)
  x n := n
  weight _ := 1

theorem compactModel :
    CompactModel (Set.univ : Set Site) (Rule.set rule) where
  sound {x} hx := by
    have h : Ev (∃ n : ℕ, n ≤ stop ∧ ↑n = x) := hx.mono fun h =>
      let ⟨_, hn, e⟩ := h
      ⟨_, Nat.le_of_lt_succ (Finset.mem_range.mp hn), e⟩
    obtain ⟨n, hn⟩ := ev_exists.mp h
    obtain ⟨i, hi⟩ := tick_sound (hn.mono And.left)
    exact ⟨i, Set.mem_univ _, (reads_nat_iff.mpr hi).congr (hn.mono And.right)⟩
  complete {i} _ :=
    ⟨_, (tick_le_stop i).mono (fun h => ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩),
     reads_tick i⟩

theorem compact : CompactZ (Set.univ : Set Site) := ⟨_, compactModel⟩

theorem rule_mass [UIdx] : Rule.mass rule = stop + (1 : ℝ) := by
  simp [Rule.mass, rule]

theorem rule_valid : Rule.Valid (Set.univ : Set Site) rule where
  signed := .of_forall (.inl fun _ _ => zero_le_one)
  nodes := compactModel.sound
  mass := by
    simp only [rule_mass]
    exact reads_stop.moderate.add (.const _)

end Site

/-- Counting measure on the sites. -/
@[expose] def siteZ : MeasureZ Site := .ofRule Set.univ Site.rule

@[simp] theorem siteZ_set : siteZ.set = Set.univ := rfl

end

class SiteTheory : Prop where
  siteZ_samples [Request] [Design] [Block] [Loom] : Samples siteZ Site.rule
  read [Request] [Design] [Block] [Loom]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : Site → A} {g : Hy (ℝ → R)} :
    ModelsOn f g Set.univ → Reads (integralZ siteZ f) (Rule.eval Site.rule g)
  price [Request] [Design] [Block] [Loom]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : Site → A} {p q : ℝ} :
    Price q siteZ.mass → Lifts f → (∀ i, Price p (f i)) → Price (p + q) (integralZ siteZ f)

export SiteTheory (siteZ_samples)

variable [SiteTheory]
variable [Request] [Design] [Block] [Loom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

instance : siteZ.Finite where
  compact_set := Site.compact
  exists_samples := ⟨_, siteZ_samples⟩

section
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

variable {f : Site → A}

/-- Sum on representatives, via the exact-input criterion. -/
theorem Site.Ticks.reads_siteZ {g : Hy (ℕ → R)} (h : Ticks f g) :
    Reads (integralZ siteZ f) (∑ n ∈ Finset.range (stop + 1), g n) := by
  simpa [Rule.eval, rule] using SiteTheory.read h.modelsOn

theorem reads_siteZ {g : Hy (ℝ → R)} (h : ModelsOn f g Set.univ) :
    Reads (integralZ siteZ f) (∑ n ∈ Finset.range (Site.stop + 1), g n) :=
  (Site.ticks_of_modelsOn h).reads_siteZ

theorem siteZ_mass : siteZ.mass = Loom.N + 1 := by
  have h : Site.Ticks (fun _ => (1 : K)) (fun _ => 1) := fun _ => .one
  apply h.reads_siteZ.eq (Site.reads_stop.add .one)
  exact .of_forall (by simp)

theorem siteZ_mass_pos : 0 < siteZ.mass := by
  rw [siteZ_mass]
  exact add_pos Loom.N_pos one_pos

theorem siteZ_mass_price : ExactPrice (-Jj) siteZ.mass := by
  have hp : 0 < Jj := Nat.cast_pos.mpr (c_pos (by decide))
  rw [siteZ_mass]
  exact Loom.N_price.add (Price.one.high (neg_neg_of_pos hp))

theorem siteZ_const (x : A) :
    ∫ᶻ _ : Site, x ∂siteZ = (Loom.N + 1) • x := by
  rw [integralZ_const, siteZ_mass]

theorem price_siteZ {p : ℝ} (hf : Lifts f) (h : ∀ i, Price p (f i)) :
    Price (p - Jj) (integralZ siteZ f) :=
  SiteTheory.price siteZ_mass_price.price hf h

theorem intK_siteZ {f : Site → K} (hf : Lifts f) (hi : ∀ i, IntK (f i)) :
    IntK (integralZ siteZ f) := by
  obtain ⟨g, hg⟩ := Site.lifts_iff_ticks.mp hf
  have h : Site.Ticks f (fun n => ↑(round (g n))) :=
    fun i => round_reads (hi i) (hg i)
  exact ⟨∑ n ∈ Finset.range (Site.stop + 1), round (g n),
    by simpa only [Int.cast_sum] using h.reads_siteZ⟩

theorem liftsOn_siteZ {X T : Type} [Reps X T] {U : Set X} {f : X → Site → A}
    (h : LiftsOn (fun p : X × Site => f p.1 p.2) {p | p.1 ∈ U}) :
    LiftsOn (fun x => integralZ siteZ (f x)) U :=
  let ⟨g, hg⟩ := h
  ⟨fun x => ∑ n ∈ Finset.range (Site.stop + 1), g (x, n),
   fun a ha x hx => reads_siteZ (g := fun y => g (x, y))
     (fun i _ _ hy => hg (a := (a, i)) ha (hx.pair hy))⟩

end

/-! ## Sparse support -/

private theorem siteZ_spike_k (i : Site) :
    ∫ᶻ j, (if j = i then (1 : K) else 0) ∂siteZ = 1 := by
  have h : Site.Ticks (fun j => if j = i then (1 : K) else 0)
      (fun n => if n = i.tick then 1 else 0) :=
    fun _ => reads_ite Site.eq_tick .one .zero
  exact h.reads_siteZ.eq .one (i.tick_le_stop.mono fun hi => by simp [Nat.lt_succ_of_le hi])

@[simp] theorem siteZ_spike (i : Site) (x : A) :
    ∫ᶻ j, (if j = i then x else 0) ∂siteZ = x :=
  calc
    _ = ∫ᶻ j, (if j = i then (1 : K) else 0) • x ∂siteZ :=
      integralZ_congr fun _ _ => by split <;> simp
    _ = x := by rw [integralZ_smul_const, siteZ_spike_k, one_smul]

theorem siteZ_single {f : Site → A} (i : Site) (h : ∀ j, j ≠ i → f j = 0) :
    integralZ siteZ f = f i := by
  refine Eq.trans (integralZ_congr ?_) (siteZ_spike i _)
  intro j _
  dsimp only
  split
  · exact congrArg _ ‹_›
  · exact h j ‹_›

theorem siteZ_finset (f : Site → A) (s : Finset Site) :
    ∫ᶻ i, (if i ∈ s then f i else 0) ∂siteZ = ∑ i ∈ s, f i := by
  have e : (fun i => if i ∈ s then f i else 0) =
      (fun i => ∑ j ∈ s, if i = j then f j else 0) :=
    funext fun i => by simp
  rw [e, integralZ_sum]
  simp only [siteZ_spike]

theorem siteZ_of_support {f : Site → A} (s : Finset Site) (h : ∀ i ∉ s, f i = 0) :
    integralZ siteZ f = ∑ i ∈ s, f i := by
  refine Eq.trans (integralZ_congr ?_) (siteZ_finset f s)
  intro i _
  dsimp only
  split
  · rfl
  · exact h i ‹_›

/-! ## Partial sums -/

omit [SiteTheory] in
theorem lifts_site_lt {B S : Type} [Zero B] [Reps B S] {f : Site → B}
    (h : Lifts f) : Lifts (fun p : Site × Site => if p.2 < p.1 then f p.2 else 0) :=
  let ⟨g, hg⟩ := h
  ⟨fun x => if round x.2 < round x.1 then g x.2 else rep (0 : B),
   fun _ _ _ hx => reads_ite (Site.lt_ev hx.snd hx.fst)
     (hg (Set.mem_univ _) hx.snd) (.rep _)⟩

omit [SiteTheory] in
theorem lifts_site_le {B S : Type} [Zero B] [Reps B S] {f : Site → B}
    (h : Lifts f) : Lifts (fun p : Site × Site => if p.2 ≤ p.1 then f p.2 else 0) :=
  let ⟨g, hg⟩ := h
  ⟨fun x => if round x.2 ≤ round x.1 then g x.2 else rep (0 : B),
   fun _ _ _ hx => reads_ite (Site.le_ev hx.snd hx.fst)
     (hg (Set.mem_univ _) hx.snd) (.rep _)⟩

theorem siteZ_past_add (f : Site → A) (i : Site) :
    (∫ᶻ j, (if j < i then f j else 0) ∂siteZ) + f i =
      ∫ᶻ j, (if j ≤ i then f j else 0) ∂siteZ := by
  rw [← siteZ_spike i (f i), ← integralZ_add]
  refine integralZ_congr fun j _ => ?_
  rcases lt_trichotomy j i with h | rfl | h
  · rw [ite_eq_left h, ite_eq_right h.ne, add_zero, ite_eq_left h.le]
  · simp
  · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_right h.ne', add_zero, ite_eq_right (not_le_of_gt h)]

theorem siteZ_past_one (i : Site) :
    ∫ᶻ j, (if j < i then (1 : K) else 0) ∂siteZ = (i : K) := by
  have h : Site.Ticks (fun j => if j < i then (1 : K) else 0)
      (fun n => if n < i.tick then 1 else 0) :=
    fun _ => reads_ite Site.lt_tick .one .zero
  refine h.reads_siteZ.eq (Site.reads_iff.mp i.reads_tick) (i.tick_le_stop.mono fun hi => ?_)
  rw [← Finset.sum_filter]
  have e : {n ∈ Finset.range (Site.stop + 1) | n < i.tick} = Finset.range i.tick :=
    Finset.ext fun _ => by
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun h => lt_of_lt_of_le h (hi.trans (Nat.le_succ _))
  rw [e]
  simp

theorem siteZ_through_one (i : Site) :
    ∫ᶻ j, (if j ≤ i then (1 : K) else 0) ∂siteZ = (i : K) + 1 := by
  rw [← siteZ_past_add, siteZ_past_one]

/-! ## Telescoping along sites -/

namespace Site

variable {i j : Site}

omit [SiteTheory] in
theorem tick_succ :
    (i : K) + 1 = j ↔ Ev (i.tick + 1 = j.tick) := by
  have h : Reads ((i : K) + 1) (↑((i.tick : ℤ) + 1)) := by
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact (reads_iff.mp (reads_tick i)).add .one
  have hj : Reads (j : K) (↑(j.tick : ℤ)) := by
    simp only [Int.cast_natCast]
    exact reads_tick j
  simpa only [← Int.natCast_add_one, Int.natCast_inj] using h.eq_int_iff hj

omit [SiteTheory] in
theorem exists_succ (hi : i ≠ last) : ∃ j : Site, (i : K) + 1 = j := by
  have h := lt_tick.mp ((le_last i).lt_of_ne hi)
  obtain ⟨j, hj⟩ := tick_sound (h.mono fun e => Nat.succ_le_of_lt e)
  exact ⟨j, tick_succ.mpr hj⟩

end Site

open Site (stop)

/-- Across adjacent sites the after-value is the before-value.
Only the before-values have to be known liftable in advance. -/
theorem siteZ_tel_aux [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {a b : Site → A} (ha : Lifts a)
    (h : ∀ i j : Site, (i : K) + 1 = j → b i = a j) :
    Lifts (fun i => b i - a i) ∧
    ∫ᶻ i, b i - a i ∂siteZ = b Site.last - a 0 := by
  obtain ⟨x, hx⟩ := Site.lifts_iff_ticks.mp ha
  let z : Hy R := rep (b Site.last)
  have hz : Reads (b Site.last) z := .rep _
  let y : Hy (ℕ → R) := fun n => if n < stop then x (n + 1) else z
  have hy : Site.Ticks b y := by
    intro i
    by_cases hi : i = Site.last
    · subst i
      exact hz.congr (.of_forall (ite_eq_right (lt_irrefl _)).symm)
    obtain ⟨j, hj⟩ := Site.exists_succ hi
    rw [h i j hj]
    apply (hx j).congr
    filter_upwards [Site.tick_succ.mp hj, j.tick_le_stop] with k e hle
    have lt : i.tick < stop := Nat.lt_of_succ_le ((le_of_eq e).trans hle)
    exact ((ite_eq_left lt).trans (congrArg _ e)).symm
  have hw : Site.Ticks (fun i => b i - a i) (fun i => y i - x i) :=
    fun i => (hy i).sub (hx i)
  refine ⟨hw.lifts, ?_⟩
  have hx₀ : Reads (a 0) (x 0) :=
    (hx 0).congr (Site.tick_zero.mono fun e => congrArg _ e)
  rw [integralZ_sub]
  refine (hy.reads_siteZ.sub hx.reads_siteZ).eq (hz.sub hx₀) (.of_forall ?_)
  intro k
  rw [Finset.sum_range_succ y, Finset.sum_range_succ']
  have e : ∑ n ∈ Finset.range stop, y n = ∑ n ∈ Finset.range stop, x (n + 1) :=
    Finset.sum_congr rfl fun _ hn => ite_eq_left (Finset.mem_range.mp hn)
  have e' : y stop = z := ite_eq_right (lt_irrefl _)
  rw [e, e', add_sub_add_left_eq_sub]

section
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem siteZ_tel {a b : Site → A} (ha : Lifts a)
    (h : ∀ i j : Site, (i : K) + 1 = j → b i = a j) :
    ∫ᶻ i, b i - a i ∂siteZ = b Site.last - a 0 :=
  (siteZ_tel_aux ha h).2

theorem price_siteZ_tel {r : ℝ} {a b : Site → A} (ha : Lifts a)
    (h : ∀ i j : Site, (i : K) + 1 = j → b i = a j)
    (hprice : ∀ i, Price r (b i - a i)) :
    Price (r - Jj) (b Site.last - a 0) := by
  obtain ⟨h₁, h₂⟩ := siteZ_tel_aux ha h
  exact h₂ ▸ price_siteZ h₁ hprice

end

/-! ## Telescoping site-by-site changes to a phase -/

namespace Phase
variable (p q : Phase)

section
omit [SiteTheory]

/-- With q in place of p at sites strictly before i. -/
@[expose] def changeBefore (i : Site) : Phase :=
  ⟨fun j => if j < i then q j else p j,
   ⟨fun y => if round y < round (rep i) then rep q y else rep p y,
    fun _ _ _ h => reads_ite (Site.lt_ev h (.rep i)) (.rep q h) (.rep p h)⟩⟩

theorem changeBefore_apply (i j : Site) :
    p.changeBefore q i j = if j < i then q j else p j := rfl

theorem lifts_changeBefore : Lifts (p.changeBefore q) :=
  ⟨fun x y => if round y < round x then rep q y else rep p y,
   fun _ _ _ hi _ _ hj => reads_ite (Site.lt_ev hj hi) (.rep q hj) (.rep p hj)⟩

@[simp] theorem changeBefore_zero : p.changeBefore q 0 = p :=
  ext fun j => ite_eq_right (not_lt_of_ge (Site.coe_le_coe.mp j.nonneg))

theorem changeBefore_add_single (i j : Site) :
    (p.changeBefore q i + single i (q i - p i)) j =
      if j ≤ i then q j else p j := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [add_apply, single_ne h.ne, add_zero, changeBefore_apply, ite_eq_left h, ite_eq_left h.le]
  · rw [add_apply, single_same, changeBefore_apply, ite_eq_right (lt_irrefl _),
      ite_eq_left le_rfl, add_sub_cancel]
  · rw [add_apply, single_ne h.ne', add_zero, changeBefore_apply,
      ite_eq_right (not_lt_of_ge h.le), ite_eq_right (not_le_of_gt h)]

end

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {p q} {f : Phase → A}

theorem tel_aux (hl : Lifts (fun i => f (p.changeBefore q i))) :
    let g (i : Site) :=
      f (p.changeBefore q i + single i (q i - p i)) - f (p.changeBefore q i)
    Lifts g ∧ integralZ siteZ g = f q - f p := by
  let u := fun i => p.changeBefore q i + single i (q i - p i)
  have elast : u Site.last = q := ext fun i =>
    (p.changeBefore_add_single q _ _).trans (ite_eq_left i.le_last)
  have e (i j : Site) (hj : (i : K) + 1 = j) : f (u i) = f (p.changeBefore q j) := by
    refine congrArg _ (ext fun k => ?_)
    have t : k ≤ i ↔ k < j := by
      rw [← Site.coe_le_coe, ← Site.coe_lt_coe, ← hj]
      exact ⟨fun h => h.trans_lt (lt_add_one _), fun h =>
        le_of_not_gt fun h' => h.not_ge (i.int.add_one_le k.int h')⟩
    change (p.changeBefore q i + single i (q i - p i)) k = _
    rw [changeBefore_add_single, changeBefore_apply]
    simp only [t]
  have t := siteZ_tel_aux hl (b := fun i => f (u i)) e
  rw [elast, changeBefore_zero] at t
  exact t

/-- Exact telescoping principle: to go from `f p` to `f q`, sum one-site changes.
The necessary liftability assumption is only on this path. -/
theorem tel (hl : Lifts (fun i => f (p.changeBefore q i))) :
    f q - f p =
      ∫ᶻ i, f (p.changeBefore q i + single i (q i - p i)) - f (p.changeBefore q i) ∂siteZ :=
  (tel_aux hl).2.symm

theorem price_tel {r : ℝ} (hl : Lifts (fun i => f (p.changeBefore q i)))
    (h : ∀ i, Price r
      (f (p.changeBefore q i + single i (q i - p i)) - f (p.changeBefore q i))) :
    Price (r - Jj) (f q - f p) := by
  rw [tel hl]
  exact price_siteZ (tel_aux hl).1 h

@[simp] theorem siteZ_single_val (i : Site) (w : Word) :
    integralZ siteZ (single i w) = w := siteZ_spike i w

theorem price_of_single {r : ℝ} (hf : Lifts f)
    (h : ∀ θ i w, Price r (f (θ + single i w) - f θ)) (x y : Phase) :
    Price (r - Jj) (f x - f y) := by
  obtain ⟨G, hG⟩ := hf
  obtain ⟨u, hu⟩ := y.lifts_changeBefore x
  exact price_tel
    ⟨fun z => G (u z), fun _ hi _ hz => hG (Set.mem_univ _) (hu hi hz)⟩
    (fun _ => h ..)

theorem const_of_single (hf : Lifts f)
    (h : ∀ θ i w, f (θ + single i w) = f θ) (x y : Phase) :
    f x = f y :=
  eq_of_price fun r => by
    rw [← add_sub_cancel_right r Jj]
    exact price_of_single hf (fun θ i w => by rw [h, sub_self]; exact .zero) x y

end Phase

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
