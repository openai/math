module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Probes
public import OAI.MathematicalPhysics.NewtonianGravity.One.SE.Specs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Radial
import OAI.MathematicalPhysics.NewtonianGravity.One.SC.Flight
import OAI.MathematicalPhysics.NewtonianGravity.One.SD.Flight
import OAI.MathematicalPhysics.NewtonianGravity.One.SE.Proof
import OAI.MathematicalPhysics.NewtonianGravity.One.Kinematic.Launch
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop

/-!
# Testing persistence at a record

Final dynamical argument for the radial speed limit (Paper I, end of SE).
We use a variant record statistic. We look at velocities of centers of
separated subsets and measure excess by

    speed^q / radius^p

for *effective* speeds (separation × speed² large). We assume we're
at a record, scaled so the speed there is ~ 1. We prove protection:
on a trajectory meeting the genericity condition at this scale
there can be no much higher speeds later, tested at the record separation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.SA

open Ul Set
open scoped Gauge

section
variable [World] {ι : Type} [Fintype ι] {d : ℕ} {m : Mass ι}

/-- Some separated subset achieves at least a given speed. -/
@[expose, ultra] public def High (m : Mass ι) (z : Ul (Phase ι d)) (δ x : Ul ℝ) : Prop :=
  ∃ S, USep z.fst δ S ∧ x ≤ un (m.uc S z.snd)

omit [Fintype ι] in
public theorem High.weaken {z : Ul (Phase ι d)} {δ δ' x x' : Ul ℝ}
    (h : High m z δ x) (hδ : δ' ≤ δ) (hx : x' ≤ x) :
    High m z δ' x' :=
  let ⟨S, hs, h⟩ := h
  ⟨S, ⟨hs.1, fun i hi j hj => hδ.trans (hs.2 i hi j hj)⟩, hx.trans h⟩

open scoped SE

/-- Hypotheses at the record (with `r` the record time). -/
public structure Record (c : SE.Context) (A : UArc m d) (r : Ul ℝ) : Prop where
  centered : A.Centered
  radial (t) (ht : t ∈ A.I) : 0 ≤ m.uRS (A.z t)
  energy : A.energy ≺⟦c.g⟧ 1
  initial : un (A.v A.lo) ≺⟦c.g⟧ 1
  far : 1 ≺⟦c.g⟧ uminSep (A.q A.lo)
  mem : r ∈ A.I
  radius : A.R r ≍₀ c.L
  witness : ∃ S, USep (A.q r) c.X S ∧ 1 ≼₀ un (m.uc S (A.v r))
  test {t x} (ht : t ∈ Icc A.lo r) (hx : 0 < x) (high : High m (A.z t) (c.X / x ^ 2) x) :
    x ≼₀ 1 ∧ (1 ≼⟦c.f⟧ x → c.L ≼⟦c.f⟧ A.R t)

omit [World] in
@[expose] public def Protects (p : ℕ) (m : Mass ι) {κ : Type}
    (P : κ → ℝ → Probe (Phase ι d × ℝ)) : Prop :=
  ∀ [World] {c : SE.Context} {A : UArc m d} {r D : Ul ℝ},
    Record c A r → c.L ^ p ≺⟦c.g⟧ D →
    Funded D (fun i => std (P i) c.L) A →
    Funded D (fun i => std (P i) c.L) A.reverse →
    ¬ High m (A.z A.hi) c.X c.B

variable {A : UArc m d} {c : SE.Context} {r : Ul ℝ}

namespace Record

variable (h : Record c A r)
include h

lemma sub : Icc A.lo r ⊆ A.I := Icc_subset_Icc le_rfl h.mem.2

lemma radius_le [Nontrivial ι] (t) (ht : t ∈ Icc A.lo r) : A.R t ≼₀ c.L :=
  (Gauge.of_le _ (A.R_nonneg _) (A.monotoneOn_R h.radial (h.sub ht) h.mem ht.2)).trans h.radius.1

lemma cap (t) (ht : t ∈ Icc A.lo r) (S) (sep : USep (A.q t) (c.X/4) S) :
    un (m.uc S (A.v t)) ≼₀ 1 := by
  by_contra big
  have high : High m (A.z t) (c.X/4) (un (m.uc S (A.v t))) := ⟨S, sep, le_rfl⟩
  exact big (h.test ht (by utrop [big]) (high.weaken (by utrop [big]) le_rfl)).1

end Record

/-! ## Cases handled by SC -/

omit [World] in
lemma protect_SC [DecidableEq ι] {p : ℕ} (total : m.total = 1)
    (case : Fintype.card ι = 5 ∧ d = 2 ∧ p = 2 ∨ Fintype.card ι = 6 ∧ d = 3 ∧ p = 4) :
    Protects p m (SC.flightProbe (m := m) (d := d)) := by
  intro _ c A r D h budget fund _ high
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have b : SC.Budget (Fintype.card ι) c.g c.L D := by
    refine ⟨c.L_pos, c.large, fun hn => ?_, fun hn => ?_⟩
    · rw [show p = 2 by omega] at budget
      utrop [budget, c.log_le]
    · rw [show p = 4 by omega] at budget
      utrop [budget, c.log_le]
  obtain ⟨S, sep, bad⟩ := high
  have bound := (SC.flight total (by omega) (by omega) b c.X_pos (by utrop) c.X_le fund
    (h.energy.mono bot_le) (h.initial.mono bot_le) h.far h.mem
    (fun t ht => (h.radius_le t ht).mono bot_le) h.cap).2
    ⟨r, right_mem_Icc.mpr h.mem.1, h.witness⟩ A.hi A.hi_mem h.mem.2
  exact c.B_big ((Gauge.of_le _ c.B_pos.le bad).trans (bound.2 S sep))

/-! ## Five bodies in space -/

namespace Record

variable [Nontrivial ι] (h : Record c A r)
include h

/-- Radius at launch is already comparable to the record radius
at the fine scale. We use only the very early expansion. Also
note the width bound on the binary at launch. -/
lemma launch_scale {s : Sites m Bool} {a} (ha : a ∈ Icc A.lo r)
    (start : s.Opening c.g (A.q a) (A.v a))
    (gap : un (s.uY (A.q a)) ≍₀ c.X) (speed : un (s.uY (A.v a)) ≍⟦c.f⟧ 1) :
    A.R a ≍⟦c.f⟧ c.L ∧ un (s.ux (A.q a)) ≼⟦c.f⟧ 1 := by
  have early {b} (hb : b ∈ A.I) (le : a ≤ b) (dt : b - a ≼⟦c.g⟧ 1) :
      SB.Early s c.g A a b :=
    SB.Short.early ⟨h.sub ha, hb, le, start, by utrop [h.energy, speed],
      fun i => by utrop [dt, start.vel i, start.large]⟩
  have e := early (h.sub ha) le_rfl (by rw [sub_self]; utrop)
  refine ⟨⟨(h.radius_le _ ha).mono bot_le, ?_⟩, by utrop [e.binary, speed]⟩

  -- Run until record, or for duration X³. Look for speed at separation X².
  let b := min (a + c.X^3) r
  have ab : a ≤ b := le_min (le_add_of_nonneg_right (by utrop)) ha.2
  have br : b ≤ r := min_le_right ..
  have hb := h.sub ⟨ha.1.trans ab, br⟩
  have dt : b - a ≼⟦c.g⟧ 1 := by
    have : b - a ≤ c.X^3 := sub_le_iff_le_add'.mpr (min_le_left ..)
    trop [this, sub_nonneg.mpr ab]
  obtain ⟨t, ht, S, sep, move⟩ := Kinematic.move A (h.sub ha) hb ab (pow_pos c.X_pos 2)
  let x := un (m.uc S (A.v t))

  suffices x ≼⟦c.f⟧ 1 ∧ c.L ≼⟦c.f⟧ A.R b by
    utrop [this, dt, move, A.R_asymp b, A.R_asymp a]

  by_cases fast : 1 ≼⟦c.f⟧ x
  · -- Effective. Apply the record condition.
    have tm : t ∈ Icc A.lo r := ⟨ha.1.trans ht.1, ht.2.trans br⟩
    have high : High m (A.z t) (c.X^2) x := ⟨S, sep, le_rfl⟩
    have hit := h.test tm (show 0 < x by utrop [fast]) (high.weaken (by utrop [fast]) le_rfl)
    exact ⟨hit.1.mono bot_le, (hit.2 fast).trans (Gauge.of_le _ (A.R_nonneg t)
      (A.monotoneOn_R h.radial (h.sub tm) hb ht.2))⟩

  -- Slow speed implies we reached record time.
  rcases br.eq_or_lt with eq | lt
  · exact ⟨(show x ≺⟦c.f⟧ 1 from fast).le, eq.symm ▸ h.radius.2.mono bot_le⟩
  exfalso
  have dur : b - a = c.X^3 := by
    have eq : b = a + c.X^3 := (min_choice ..).resolve_right lt.ne
    rw [eq, add_sub_cancel_left]
  have bound := s.uY_bound (A.q b - A.q a)
  have sub : s.uY (A.q b - A.q a) = s.uY (A.q b) - s.uY (A.q a) := by
    transfer; exact map_sub (s.Y (d := d)) _ _
  rw [sub] at bound
  utrop [move, dur, fast, (early hb ab dt).separation.1, gap, speed, bound]

lemma seed (total : m.total = 1) (n : Fintype.card ι = 5)
    (stage : SE.Stage c A) :
    ∃ s a, a ≤ r ∧ SE.Seed c A a s := by
  let T := A.subarc h.mem.1 le_rfl h.mem.2
  obtain ⟨S, sep, reach⟩ := h.witness
  obtain ⟨s, a, l⟩ := Kinematic.launch total Bool (by rw [n]; rfl) T
    c.X_pos (inv_pos.mpr c.B_pos) (by utrop) c.X_le
    (show un (A.v A.lo) ≺₀ c.B⁻¹ by utrop [h.initial])
    (show A.energy ≺₀ _ by utrop [h.energy])
    (fun t ht => stage.modes (h.sub ht) ((h.radius_le t ht).mono bot_le)) h.cap
    ⟨r, T.hi_mem, S, sep, show _ ≤ un (m.uc S (A.v r)) by utrop [reach]⟩

  have bound : un (s.uY (T.v a)) ≼₀ 1 := by
    utrop <Sites.uY, Sites.uedge> [l.bounded .A, l.bounded .B]
  have speed : un (s.uY (T.v a)) ≍⟦c.f⟧ 1 := by utrop [bound, l.speed]
  obtain ⟨radius, binary⟩ := h.launch_scale l.mem l.opening l.gap speed
  have tiny : c.B⁻¹ ≺₀ 1 := by utrop
  exact ⟨s, a, l.mem.2, {
    stage with
    mem := h.sub l.mem
    radial := h.radial
    initial := h.initial.mono c.fg
    earlier := fun ht hta _ sep =>
      (l.earlier ⟨ht.1, hta.le.trans l.mem.2⟩ hta.le sep).trans_lt tiny
    radius := radius
    gap := l.gap
    binary := binary
    outward := l.opening.outward
    bounded := bound
    speed := speed
    rest := fun i => (l.rest i).trans_lt tiny
  }⟩

lemma protect (total : m.total = 1) (n : Fintype.card ι = 5)
    (stage : SE.Stage c A) :
    ¬ High m (A.z A.hi) (c.X / c.B) c.B := by
  obtain ⟨s, a, le, seed⟩ := h.seed total n stage
  have pro := seed.protection
  by_cases fast : 1 ≼₀ un (s.uY (A.v a))
  · rintro ⟨S, sep, high⟩
    exact c.B_big ((Gauge.of_le _ c.B_pos.le high).trans
      (pro.fast fast A.hi_mem seed.mem.2 sep))

  -- Slow opening. By expansion through the horizon,
  -- we must still be within this horizon at record time.
  have dt : r - a ≼⟦c.f⟧ c.L := by
    obtain ⟨t, eq⟩ : ∃ t, t - a = c.B * c.L / un (s.uY (A.v a)) :=
      ⟨_, add_sub_cancel_right ..⟩
    have pos : 0 ≤ t - a := by utrop [eq]
    have short : t - a ≼⟦c.f⟧ c.L := by utrop [eq, seed.speed]
    rcases le_total r t with rt | tr
    · trop [short, sub_nonneg.mpr le, sub_le_sub_right rt a]
    exfalso
    have at_ := sub_nonneg.mp pos
    have ht : t ∈ Icc A.lo r := ⟨seed.mem.1.trans at_, tr⟩
    utrop [pro.expansion (h.sub ht) at_ short, eq, seed.speed, h.radius_le t ht]

  -- But record speed contradicts low speeds after a slow opening.
  obtain ⟨S, sep, reach⟩ := h.witness
  exact False.elim (pro.slow fast h.mem le dt ⟨sep.1, fun i hi j hj =>
    le_trans (by utrop) (sep.2 i hi j hj)⟩ reach)

/-! ### Stop at an encounter with a large test -/

omit [World] h in
lemma barrier (m : Mass ι) {k : ℝ} (hk : 0 < k) :
    ∃ f : Phase ι d → ℝ, Continuous f ∧
      ∀ z x, x ≤ f z ↔ ∃ S, Sep z.1 x S ∧ x * k ≤ ‖m.center S z.2‖ := by
  classical
  let T := Finset.univ.filter (fun S : Finset ι => S.Nonempty)
  have nt : T.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
  let I (S : Finset ι) := Option ({i // i ∈ S} × {j // j ∉ S})
  let test (S) : I S → Phase ι d → ℝ
    | none => fun z => ‖m.center S z.2‖ / k
    | some (i, j) => fun z => ‖z.1 i - z.1 j‖
  let g (S) (z) := Finset.univ.inf' Finset.univ_nonempty (fun i => test S i z)
  have cont (S) (i) : Continuous (test S i) := by
    rcases i with _ | ⟨i, j⟩
    · exact ((m.center S).continuous.comp continuous_snd).norm.div_const k
    · exact (((continuous_apply i.val).comp continuous_fst).sub
        ((continuous_apply j.val).comp continuous_fst)).norm
  refine ⟨_, Continuous.finset_sup'_apply (f := g) nt (fun S _ =>
    Continuous.finset_inf'_apply _ fun i _ => cont S i), ?_⟩
  intro z x
  rw [Finset.le_sup'_iff]
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, true_implies, g, Finset.le_inf'_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨S, ⟨hS, fun i hi j hj => h (some (⟨i, hi⟩, ⟨j, hj⟩))⟩, (le_div_iff₀ hk).mp (h none)⟩
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS.1, ?_⟩
    rintro (_ | ⟨i, j⟩)
    · exact (le_div_iff₀ hk).mpr h
    · exact hS.2 _ i.2 _ j.2

abbrev segment {a} (ha : a ∈ A.I) : UArc m d := A.subarc ha.1 le_rfl ha.2

omit [Nontrivial ι] in
lemma restrict {a} (ha : a ∈ A.I) (hra : r ≤ a) : Record c (segment ha) r :=
  { h with
    centered := h.centered.subarc ha.1 le_rfl ha.2
    radial := fun t ht => h.radial t ⟨ht.1, ht.2.trans ha.2⟩
    mem := ⟨h.mem.1, hra⟩ }

lemma stop (high : High m (A.z A.hi) c.X c.B) :
    ∃ a, ∃ ha : a ∈ A.I, Record c (segment ha) r ∧
      High m (A.z a) (c.X / c.B) c.B ∧
      ∀ t ∈ Icc A.lo a, ∀ S, USep (A.q t) (2 * (c.X / c.B)) S →
        un (m.uc S (A.v t)) ≼₀ c.B := by
  -- Stop at a speed challenge at slightly weaker separation, so we have
  -- an a priori ceiling. Use a continuous barrier to do this.
  let δ := c.X / c.B
  let k := c.B / δ
  have pk : 0 < k := by utrop
  obtain ⟨f, cont, test⟩ : ∃ f : Ul (ℝ → ℝ),
      (∀ t ∈ A.I, UContinuousAt (fun t => f t) t) ∧
      ∀ t x, x ≤ f t ↔ High m (A.z t) x (x * k) := by
    transfer [pk, @A.derivAt]
    intro pk hd
    obtain ⟨b, cb, test⟩ := barrier (d := d) m pk
    exact ⟨_, fun t ht => ⟨trivial, cb.continuousAt.comp (hd _ ht).continuousAt⟩, fun _ => test _⟩
  have hit t : δ ≤ f t ↔ High m (A.z t) δ c.B := by
    rw [test, mul_div_cancel₀ _ (by utrop : δ ≠ 0)]

  have low (t) (ht : t ∈ Icc A.lo r) : f t < δ :=
    lt_of_not_ge fun ge => c.B_big
      (h.test ht c.B_pos (((hit t).mp ge).weaken (by utrop) le_rfl)).1
  obtain ⟨a, ha, eq, pre⟩ := ufirst A.le cont (fun _ _ => UContinuousAt.const δ)
    (low _ ⟨le_rfl, h.mem.1⟩).le ((hit _).mpr (high.weaken (by utrop) le_rfl))
  have ra : r ≤ a := le_of_not_gt fun lt => (low _ ⟨ha.1, lt.le⟩).ne eq
  refine ⟨a, ha, h.restrict ha ra, (hit _).mp eq.ge, fun t ht S sep => ?_⟩
  have top : f t ≤ δ := by
    rcases ht.2.eq_or_lt with eq' | lt
    · rw [eq', eq]
    exact (pre t ⟨ht.1, lt⟩).le
  by_contra big
  have bad := (test t (2 * δ)).mpr ⟨S, sep, show _ ≤ un (m.uc S (A.v t)) by utrop [big]⟩
  utrop [bad, top]

end Record

open Flux

omit [World] in
lemma protect_five [DecidableEq ι] (total : m.total = 1) (n : Fintype.card ι = 5) :
    Protects 1 m (Sum.elim (Third.probe m) (SD.flightProbe (m := m))) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro _ c A r D h budget fund back high
  rw [pow_one] at budget
  obtain ⟨a, ha, recd, hit, cap⟩ := h.stop high
  refine recd.protect total n {
    centered := recd.centered
    energy := recd.energy
    cap := fun ht _ sep => cap _ ht _ sep
    flight := SD.flight c.L_pos c.large c.log_le budget recd.energy
      ((fund.reindex Sum.inr).subarc _ _ _)
    flight_rev := SD.flight c.L_pos c.large c.log_le budget recd.energy
      ((back.reindex Sum.inr).subarc (neg_le_neg ha.1) (neg_le_neg ha.2) le_rfl)
    modes := ?_
  } hit

  -- Use third-mode exclusion on prefixes.
  intro t ht size
  have mem : t ∈ A.I := ⟨ht.1, ht.2.trans ha.2⟩
  let T := Record.segment mem
  change A.R t ≼⟦c.f⟧ c.L at size
  apply twoModes_of_gap
  refine Third.twoModes (A := T) (.inl n) (.inr rfl) c.L_pos (by rw [ite_eq_left n]; exact budget)
    ((fund.reindex Sum.inl).subarc _ _ _) h.energy.le h.far ?_
    (show 0 < 2 * (c.X / c.B) by utrop) (by utrop) ?_ t T.hi_mem
  · intro x hx
    have le := A.monotoneOn_R h.radial ⟨hx.1, hx.2.trans mem.2⟩ mem hx.2
    exact (Gauge.of_le _ (A.R_nonneg _) le).trans (size.mono c.fg)
  · intro x hx S sep
    exact ((cap x ⟨hx.1, hx.2.trans ht.2⟩ S sep).mono bot_le).trans (c.B_le.mono c.fg)

end

/-- For each case, finitely many probes giving protection: with funding beyond
the scale L^p, after a record, no high speed challenge. -/
public theorem exists_protection {n d p q : ℕ} (pace : Pace n d p q)
    {m : Mass (Fin n)} (total : m.total = 1) :
    ∃ tag : Type, ∃ P : tag → ℝ → Probe (Phase (Fin n) d × ℝ),
      Finite tag ∧ Protects p m P := by
  cases pace
  · exact ⟨_, _, inferInstance, protect_five total (Fintype.card_fin _)⟩
  · exact ⟨_, _, inferInstance, protect_SC total (.inr ⟨Fintype.card_fin _, rfl, rfl⟩)⟩
  · exact ⟨_, _, inferInstance, protect_SC total (.inl ⟨Fintype.card_fin _, rfl, rfl⟩)⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.SA
