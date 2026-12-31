module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop.Listen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.EngineRetarded
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local

/-!
# Listening applications: playthrough of chamber signals

* Integrate the Song theorem over output slice times.
* Score source packets both for separated chains and the retarded step.
  They admit a common treatment, hearing a chain only on the retarded
  side of the time diagonal.
* Apply silence to remote and high tests.
* Upgrade high spatial exclusion to preservation of type.
* Complete Act3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Filter Set MeasureTheory SpK
open scoped ContDiff Topology

attribute [local instance] WKB.makeMaster makeLatency makeGait makeTempo makeGraphite

local notation "sm" => Budget.level YY

/-! ## Integrating in listening time -/

def listens (X f : CFld) (t : ℝ) : ℂ :=
  testSlice X t (sliceAt f t)

structure Lines (X : CFld) (f : ℝ → ℂ) : Prop where
  integrable : Integrable f
  dry {t : ℝ} : sliceAt X t = 0 → f t = 0

lemma listens_lines {X f : CFld} (h : Integrable (fun z => star (X z) ⬝ᵥ f z)) :
    Lines X (listens X f) where
  dry ht := testSlice_zero ht _
  integrable := by
    have ht := integrable_tx h
    refine ht.integral_prod_left.congr ?_
    filter_upwards [ht.prod_right_ae] with t ht
    exact (intV_eq ht).symm

lemma slice_star {X : CFld} {t : ℝ} : sliceAt (star X) t = 0 ↔ sliceAt X t = 0 :=
  star_eq_zero (R := VecFld)

lemma Lines.duo {X : CFld} {f g : ℝ → ℂ} (hf : Lines X f) (hg : Lines (star X) g) :
    Lines X (fun t => f t + star (g t)) ∧
      (∫ t, f t) + star (∫ t, g t) = ∫ t, f t + star (g t) := by
  have i : Integrable (fun t => star (g t)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg.integrable
  refine ⟨⟨hf.integrable.add i, fun {_} ht => ?_⟩, ?_⟩
  · rw [hf.dry ht, hg.dry (slice_star.mpr ht), star_zero, add_zero]
  · exact (congrArg (_ + ·) (integral_conj (μ := volume) (f := g)).symm).trans
      (integral_add hf.integrable i).symm

lemma Lines.limit {X : CFld} {f : ℝ → ℂ} (hf : Lines X f) {a : ℝ}
    (h : ∀ t, sliceAt X t ≠ 0 → t ∈ Ioc (a-1) (a+1)) :
    ∫ t in a-1..a+1, f t = ∫ t, f t :=
  (intervalIntegral.integral_of_le (by linarith : a-1 ≤ a+1)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      hf.dry (by_contra (mt (h t) ht)))

section
variable [Scale] {l r σ t : Hy ℝ} {y z : Hy (V 4)} {A : Hy Beam} {X f : Hy CFld}

def Act (X : Hy CFld) (t : Hy ℝ) : Prop := Ev (sliceAt X t ≠ 0)

lemma mic_time (m : Mic σ z y) : y 0 - z 0 ≺[sm] 1 := by ugrow [m.time.tiny]

lemma mic_hall (h : InHall l r z) (m : Mic σ z y) : InHall l r y :=
  ⟨h.1.mic m.sp, h.2.move (mic_time m)⟩

variable [TestAPI]

lemma Act.near (ht : Act X t) (hx : BoxTest σ A X) :
    t - A.time ≺[sm] 1 := by
  obtain ⟨x, h⟩ : ∃ x : Hy (V 3), Ev (X (tx t x) ≠ 0) :=
    ev_exists.mp (ht.mono fun h => Function.ne_iff.mp h)
  simpa only [tx_zero, Beam.time] using mic_time (hx.supp h)

lemma Act.short (ht : Act X t) (hx : BoxTest σ A X) :
    Ev (A.time-1 < t ∧ t < A.time+1) := by
  have h : Ev (|t-A.time| < 1) := by ugrow [ht.near hx]
  filter_upwards [h] with i h
  exact ⟨sub_lt_iff_lt_add.mpr (by linarith [(abs_lt.mp h).1]),
    by linarith [(abs_lt.mp h).2]⟩

variable [Fact Scale.Ok]

/-- Estimate a chamber pairing by listening slice by slice. No assumptions
outside the packet. -/
lemma listen_all {R : Hy (ℝ → ℂ)} (hx : BoxTest σ A X)
    (hc : InHall l r A.x) (hf : Src l r f) (hr : Ev (Lines X R))
    (h : ∀ t : Hy ℝ, Act X t → Same (listens X f t) (R t)) :
    Same (pair X f) (∫ t, R t) := by
  have ht : Ev (∀ t, sliceAt X t ≠ 0 → t ∈ Ioc (A.time-1) (A.time+1)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun a => (Act.short a hx).mono fun h => ⟨h.1, h.2.le⟩
  have i := hx.pair_integrable (f := f)
    (fun y m => (hf (mic_hall hc m)).mono fun h => h.1.continuousAt)
  have k := i.mono listens_lines
  refine (Same.of_eq (filter_all _ =>
    (pair_testSlice ¡i).trans ((¡k).limit ¡ht).symm)).trans ?_
  refine Same.trans ?_ (Same.of_eq (filter_all _ => (¡hr).limit ¡ht))
  refine Same.integral (.of_forall (by intro; linarith)) ?_
    (k.mono fun k => k.integrable.intervalIntegrable)
    (hr.mono fun r => r.integrable.intervalIntegrable) ?_
  · ugrow [show Ev (A.time+1 - (A.time-1) = 2) from .of_forall (by intro; ring)]
  · intro t _
    by_cases ht : Ev (sliceAt X t = 0)
    · exact Same.of_eq (filter_all _ => ((¡k).dry ¡ht).trans ((¡hr).dry ¡ht).symm)
    exact h t (ev_not.mpr ht)

lemma hear_none (hx : BoxTest σ A X) (hc : InHall l r A.x) (hf : Src l r f)
    (h : ∀ t : Hy ℝ, Act X t → Same (listens X f t) 0) :
    ‖pair X f‖ ≺[powb] 1 :=
  ((listen_all (R := fun _ => 0) hx hc hf
    (.of_forall ⟨integrable_zero .., fun _ => rfl⟩) h).trans
    (Same.of_eq (.of_forall (integral_zero ..)))).norm

end

/-! ## Pair timing

Fix output time t. Use a reference grid J that fits on all active source
slices s ≤ t (after replacing endpoints). Even the one-step case is of
this form. Then we can arrange a listening grid G ending at t, starting
sufficiently early for all the slices to be in its **first step**. Thus
whenever they count, this recovers the strike on the reference grid. -/

section

structure Accord (C : Studio) (J : Grid) (Y : CFld) (t : ℝ) (G : Grid) : Prop where
  fits : G.Fits C
  stop : G.stop = t
  dry (s : ℝ) : s ≤ G.start → sliceAt Y s = 0
  match_first (s : ℝ) : s ≤ t → sliceAt Y s ≠ 0 →
    s ≤ G.time (G.lo+1) ∧ G.ends s t = J.ends s t

variable {C : Studio} {J G : Grid} {t : ℝ} {X Y : CFld}

protected lemma Accord.star (h : Accord C J Y t G) : Accord C J (star Y) t G :=
  ⟨h.fits, h.stop, fun s hs => slice_star.mpr (h.dry s hs),
    fun s hs hx => h.match_first s hs (mt slice_star.mpr hx)⟩

lemma accord_early (hy : Continuous Y) {a : ℝ} (fit : (J.ends a t).Fits C)
    (h : ∀ s, s ≤ t → sliceAt Y s ≠ 0 → (J.ends s t).Fits C) :
    ∃ b, Accord C J Y t ((J.ends a t).ends b t) := by
  let S := {s | (J.ends s t).Fits C}
  let b := sInf S
  have least : IsLeast S b :=
    ((J.closed_fits C).preimage (continuous_id.prodMk continuous_const)).isLeast_csInf
      ⟨a, fit⟩ ⟨C.lo, fun s (hs : (J.ends s t).Fits C) => (J.ends_start s t) ▸ hs.lo_le⟩
  refine ⟨b, ?_⟩
  rw [Grid.ends_ends]
  have stop := J.ends_stop b t fit.1
  have f : (J.ends b t).Fits C := least.1
  refine ⟨f, stop, ?_, ?_⟩
  · intro s hs
    have le := (hs.trans f.start_le_stop).trans_eq stop
    rw [Grid.ends_start] at hs
    funext x
    have closed : IsClosed {u | sliceAt Y u x = 0} :=
      isClosed_eq (hy.comp ((txCLE 3).continuous.comp
        (continuous_id.prodMk continuous_const))) continuous_const
    have g : Iio s ⊆ {u | sliceAt Y u x = 0} := by
      intro u (hu : u < s)
      have e : sliceAt Y u = 0 := by
        by_contra hn
        exact hu.not_ge (hs.trans (least.2 (h _ (hu.le.trans le) hn)))
      exact congrFun e x
    exact closure_minimal g closed (by rw [closure_Iio]; exact self_mem_Iic)
  · intro s hs hy
    have m := h s hs hy
    refine ⟨?_, Grid.ends_ends ..⟩
    simpa [Grid.ends_time] using (m.2 _ m.lo_mem).2.1

/-- Positive branch of the retarded chain, output on slice t. -/
def knock (F : Sym) (J : Grid) (X Y : CFld) (t : ℝ) : ℂ :=
  ∫ s in Iic t, F.strike 1 J X Y s t

structure Rhythm (F : Sym) (J : Grid) (X Y : CFld) : Prop where
  slice (t : ℝ) : IntegrableOn (fun s => F.strike 1 J X Y s t) (Iic t)
  full : Integrable (knock F J X Y)

variable {F : Sym}

lemma Rhythm.lines (h : Rhythm F J X Y) : Lines X (knock F J X Y) where
  integrable := h.full
  dry ht := by simp only [knock, Sym.strike, hit, testSlice_zero ht, integral_zero]

namespace Accord
variable (h : Accord C J Y t G)
include h

lemma total : ∫ s in G.start..G.stop, F.strike 1 J X Y s t = knock F J X Y t := by
  rw [intervalIntegral.integral_of_le h.fits.start_le_stop, h.stop]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    Ioc_subset_Iic_self (fun s hs => ?_)).symm
  exact by_contra fun hn => (Sym.strike_support hn).1
    (h.dry _ (le_of_not_gt fun lt => hs.2 ⟨lt, hs.1⟩))

lemma interval (r : Rhythm F J X Y) :
    IntervalIntegrable (fun s => F.strike 1 J X Y s t) volume G.start G.stop := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.fits.start_le_stop, h.stop]
  exact (r.slice _).mono_set Ioc_subset_Iic_self

lemma paid {i : ℕ} (hi : i ∈ G.steps) {s : ℝ}
    (hs : s ∈ Ioc (G.time i) (G.time (i+1))) :
    F.strike 1 J X Y s t = response X F G i Y s := by
  have cue : Cue C G i := ⟨h.fits, hi⟩
  by_cases hy : sliceAt Y s = 0
  · simp only [response, Sym.strike, hit, hy, map_zero]
  obtain ⟨le, e⟩ := h.match_first _ ((cue.subset ⟨hs.1.le, hs.2⟩).2.trans_eq h.stop) hy
  have idx : i = G.lo := by
    by_contra ne
    exact hs.1.not_ge (le.trans (h.fits.mono (Nat.le_succ _) (cue.lo.lt_of_ne (Ne.symm ne))
      cue.hi.le))
  have d : J.ends s t = during G i s := by rw [←e, during, idx, h.stop]; rfl
  rw [Sym.strike, hit, d, response, ear, LinearMap.comp_apply, cue.stop, h.stop]

end Accord
end

def bar : Grid := ⟨fun _ => 0, 0, 1⟩

lemma bar_sparse : Grid.Sparse bar := by
  intro i j hij
  refine .of_le (.of_forall (Nat.cast_nonneg _)) ?_
  filter_upwards [hij] with _ h
  simp only [bar, sub_self, zero_add]
  exact_mod_cast (Nat.sub_le _ _).trans h.2.2

lemma bar_fits {C : Studio} {s t : ℝ} (h : C.Slot s t) :
    (bar.ends s t).Fits C := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  simp [bar, Grid.mem_steps, Grid.ends_time, h]

section
variable {C : Hy Studio} {J : Hy Grid} {Y : Hy CFld} {t : Hy ℝ}

/-- Choose a good listening grid recovering the reference chain in the test.
If the input is active in the retarded range, start the grid as early
as possible, preserving spacing using any active input slice. -/
lemma arrange (hy : Ev (Continuous Y)) (ht : Ev (C.Slot t t))
    (h : ∀ s : Hy ℝ, Ev (s ≤ t) → Act Y s → Grid.Good (J.ends s t) C) :
    ∃ G : Hy Grid, Grid.Good G C ∧ Ev (Accord C J Y t G) := by
  by_cases ha : ∃ a : Hy ℝ, Ev (a ≤ t) ∧ Act Y a
  · obtain ⟨a, h₁, h₂⟩ := ha
    have g := h a h₁ h₂
    have fits : Ev (∀ s, s ≤ t → sliceAt Y s ≠ 0 → (J.ends s t).Fits C) :=
      ev_forall.mpr fun s => ev_imp.mpr fun e => ev_imp.mpr fun k => (h s e k).fits
    obtain ⟨b, hb⟩ : ∃ b : Hy ℝ, Ev (Accord C J Y t ((J.ends a t).ends b t)) :=
      ev_exists.mp (filter_all _ => accord_early ¡hy ¡g.fits ¡fits)
    exact ⟨_, g.sparse.good_ends (hb.mono Accord.fits), hb⟩
  · have e : Ev (∀ s ≤ t, sliceAt Y s = 0) := by
      refine ev_forall.mpr fun s => ev_imp.mpr fun k => ?_
      by_contra n
      exact ha ⟨s, k, ev_not.mpr n⟩
    refine ⟨_, bar_sparse.good_ends (ht.mono bar_fits), ?_⟩
    filter_upwards [e, ht] with i e ht
    exact ⟨bar_fits ht, bar.ends_stop _ _ Nat.zero_lt_one,
      by rw [Grid.ends_start]; exact e, fun _ le ne => (ne (e _ le)).elim⟩

end

/-! ### Rhythms -/

section
variable {C : Studio} {F : Sym} {J : Grid} {X Y : CFld}

lemma bar_strike (s t : ℝ) :
    F.strike 1 bar X Y s t = (F.kernel 1 true s t).hit X Y s t := by
  rw [Sym.strike, F.chain_one _ _ _ rfl]
  simp [bar, Grid.ends_time, Grid.start, Grid.stop]

lemma bar_total : (∫ t, knock F bar X Y t) = F.retarded 1 true X Y := by
  simp only [knock, bar_strike, Sym.retarded]

lemma bar_rhythm (h : F.Safe C 1 X Y) : Rhythm F bar X Y := by
  constructor
  · intro t
    simp only [bar_strike]
    exact h.inner _ _
  · unfold knock
    simp only [bar_strike]
    exact h.integrable _

lemma stage_knock (h : F.Slices 0 C 1 J X Y) (t : ℝ) :
    knock F J X Y t = listens X (F.act 1 J Y) t := by
  rw [listens, h.act_testSlice]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
  by_contra hn
  obtain ⟨a, b⟩ := Sym.strike_support hn
  have f := h.hosts _ _ a b
  apply hs
  simpa only [mem_Iic, Grid.ends_start, J.ends_stop s t f.1] using f.start_le_stop

lemma stage_total (h : F.Slices 0 C 1 J X Y) :
    (∫ t, knock F J X Y t) = pair X (F.act 1 J Y) := by
  simp only [stage_knock h, listens, pair_testSlice h.pair_integrable]

lemma stage_rhythm (h : F.Slices 0 C 1 J X Y) : Rhythm F J X Y := by
  constructor
  · intro t
    have c : Continuous (fun s => F.strike 1 J X Y s t) :=
      h.strike_cd.continuous.comp (f := fun s => (s, t)) (continuous_id.prodMk continuous_const)
    exact (c.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (times_compact h.hy.compact)
        (fun s (hn : F.strike 1 J X Y s t ≠ 0) =>
          slice_time (Sym.strike_support hn).1))).integrableOn
  · exact (funext (stage_knock h)).symm ▸ (listens_lines h.pair_integrable).integrable

lemma hosts_star (h : J.Hosts C X Y) : J.Hosts C (star X) (star Y) :=
  fun s t a b => h s t (mt slice_star.mpr a) (mt slice_star.mpr b)

lemma ret_star (h : C.Retards X Y) : C.Retards (star X) (star Y) :=
  fun s t st a b => h s t st (mt slice_star.mpr a) (mt slice_star.mpr b)

end

/-! ## Packet sources -/

open Hinge

section
variable [Scale]
  {q : Hy Roll} {X Y : Hy CFld} {u t : Hy ℝ}

/-- Centered in time well within the listening window. -/
def Centered (l r : Hy ℝ) (A : Hy Beam) : Prop :=
  Inner A.x ∧ Ev (A.time ∈ Icc (l+1) (r-1))

variable {l r σ : Hy ℝ} {A : Hy Beam}

omit [Scale] in
lemma Centered.hall (h : Centered l r A) : InHall l r A.x :=
  ⟨h.1, Halo.of_mem (h.2.mono fun h =>
    ⟨(le_add_of_nonneg_right zero_le_one).trans h.1, h.2.trans (sub_le_self _ zero_le_one)⟩)⟩

lemma Act.interval [TestAPI] (ht : Act X t) (hx : BoxTest σ A X) (hc : Centered l r A) :
    Ev (l < t ∧ t ≤ r) := by
  filter_upwards [ht.short hx, hc.2] with i s c
  exact ⟨(le_sub_iff_add_le.mpr c.1).trans_lt s.1, s.2.le.trans (le_sub_iff_add_le.mp c.2)⟩

def Seated (l r : Hy ℝ) (X : Hy CFld) : Prop :=
  ∃ (σ : Hy ℝ) (A : Hy Beam), BoxTest σ A X ∧ Centered l r A

variable [TestAPI]

lemma Seated.foot (h : Seated l r X) : Ev (Foot 0 X) :=
  let ⟨_, _, b, _⟩ := h
  Shop.foot b

lemma Seated.src (h : Seated l r X) : Src l r X := by
  obtain ⟨σ, A, hx, hc⟩ := h
  intro z _
  refine ev_and.mpr ⟨hx.smooth.mono fun d => d.contDiffAt, ev_imp.mpr fun e => ?_⟩
  by_contra hn
  have a : Act X (z 0) := (ev_not.mpr hn).mono sliceActive
  exact (filter_all _ => (¡(a.interval hx hc)).1.not_ge ¡e).exists.choose_spec

variable [Fact Scale.Ok]

protected lemma Seated.star (h : Seated l r X) : Seated l r (star X) :=
  let ⟨_, _, b, c⟩ := h
  ⟨_, _, b.conj, c⟩

lemma focused_low (hy : Focused σ u A Y) (hu : Ev (u ≤ 1.1)) : Low 1.1 Y := by
  refine ⟨0, .const _, fun z =>
    (hy.test.typed hy.std (hy.pos.mono (·.le)) hy.freq z).mono ?_ (.of_forall le_rfl)⟩
  filter_upwards [hy.lt, hu] with i h k
  refine max_le (h.elim (fun e => e.le.trans ?_) (fun e => e.le.trans k)) k
  norm_num [b]

end

section
variable [Scale] [Attic] [Clock] [Drum] {q : Hy Roll} {u t : Hy ℝ}
  {X Y : Hy CFld} {J : Hy Grid}

lemma accord_score [Built] {G : Hy Grid} {p : Hy ℝ}
    (a : Ev (Accord q.small J Y t G)) (r : Ev (Rhythm q.narrow J X Y)) :
    Score q p u G X Y (fun s => q.narrow.strike 1 J X Y s t) where
  integrable := filter_all _ => (¡a).interval ¡r
  track hi hs := .inl (filter_all _ => (¡a).paid ¡hi ¡hs)

variable [Green]

/-- A comparison observable. The aperture condition is required only for X. -/
structure TestPair (q : Hy Roll) (u : Hy ℝ) (X Y : Hy CFld) : Prop where
  neg : Negative q
  out : Seated q.l q.r X
  input : Seated q.l q.r Y
  low : Low 1.1 Y
  listener : Listener q u X

namespace TestPair

variable (h : TestPair q u X Y)
include h

lemma alt : Alt q 1.1 Y Y := by
  have := Fact.mk h.neg.ok
  obtain ⟨_, d, y⟩ := h.low
  exact fun _ _ => ⟨⟨_, d, fun _ => typed_slice (y _)⟩, fun _ _ => .of_forall rfl⟩

variable [TestAPI]

lemma song : Song q 1.1 Y :=
  let ⟨_, d, y⟩ := h.low
  ⟨h.neg, h.input.src, .of_forall (by intro; norm_num), .const _, _, d, fun _ _ => y _⟩

variable [EngineTheory] [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]

omit [TestAPI] in
lemma slices {X' Y' : Hy CFld}
    (x : Seated q.l q.r X') (y : Seated q.l q.r Y') (hw : Ev (J.Hosts q.small X' Y')) :
    Ev (q.narrow.Slices 0 q.small 1 J X' Y') :=
  let ⟨_, _, hx, _⟩ := x
  let ⟨_, _, hy, _⟩ := y
  h.neg.engine.slices hx hy hw .one (.const _)

lemma safe {X' Y' : Hy CFld}
    (x : Seated q.l q.r X') (y : Seated q.l q.r Y') (hw : Ev (q.small.Retards X' Y')) :
    Ev (q.narrow.Safe q.small 1 X' Y') := by
  have reg : Ev (RegularOne q.small q.narrow) :=
    h.neg.engine.regular (p := 0) .one (.const _)
  have w : Ev (q.narrow.Well 0 q.small 1 bar) :=
    h.neg.engine.well (p := 0) .one (.const _)
  exact filter_all _ => ⟨(¡w).toEnvelope, ¡x.foot, ¡y.foot, ¡hw, ¡reg⟩

variable [Act1] [Theory] [Built] [Geo.TravelAPI]

/-- Slice test and integration. -/
lemma both (shape : ∀ s t : Hy ℝ, Ev (s ≤ t) → Act Y s → Act X t →
      Grid.Good (J.ends s t) q.small)
    (r : Ev (Rhythm q.narrow J X Y)) (r' : Ev (Rhythm q.narrow J (star X) (star Y))) :
    Same (pair X (q.output Y))
      ((∫ t, knock q.narrow J X Y t) + star (∫ t, knock q.narrow J (star X) (star Y) t)) := by
  obtain ⟨_, _, x, c⟩ := h.out
  have := Fact.mk h.neg.ok
  refine Same.trans ?_ (Same.of_eq (filter_all _ => ((¡r).lines.duo (¡r').lines).2.symm))
  apply listen_all x c.hall (src_w h.neg.showing h.input.src)
    (filter_all _ => ((¡r).lines.duo (¡r').lines).1)
  intro t ht
  obtain ⟨G, g, a⟩ := arrange (h.input.foot.mono fun f => f.smooth.continuous)
    (filter_all _ => ⟨(¡(ht.interval x c)).1.le, le_rfl, (¡(ht.interval x c)).2,
      (sub_self t).trans_le (¡step_pos).le⟩)
    (fun s e y => shape s t e y ht)
  have k : Hush q Y G.start := fun z hz => by
    filter_upwards [a, hz] with i a hz
    simpa [sliceAt] using congrFun (a.dry _ hz.1.2) (sp z)
  have play := h.song.hear g k h.listener h.alt
    (accord_score a r) (accord_score (a.mono Accord.star) r')
  exact (Same.of_eq (filter_all _ =>
    congrArg (listens X (q.output Y)) (¡a).stop.symm)).trans
    (play.trans (Same.of_eq (filter_all _ =>
      congrArg₂ _ (¡a).total (congrArg _ (¡a).star.total))))

lemma separated (hw : Grid.Welcomes J q.small X Y) :
    Same (pair X (q.output Y))
      (pair X (q.narrow.act 1 J Y) + star (pair (star X) (q.narrow.act 1 J (star Y)))) := by
  have := Fact.mk h.neg.ok
  have s := h.slices h.out h.input hw.hosts
  have s' := h.slices h.out.star h.input.star (hw.hosts.mono hosts_star)
  exact (h.both (fun a b _ => hw a b) (s.mono stage_rhythm) (s'.mono stage_rhythm)).trans
    (Same.of_eq (filter_all _ => congrArg₂ _ (stage_total ¡s) (congrArg _ (stage_total ¡s'))))

lemma retarded (hw : Ev (q.small.Retards X Y)) :
    Same (pair X (q.output Y))
      (q.narrow.retarded 1 true X Y + star (q.narrow.retarded 1 true (star X) (star Y))) := by
  have := Fact.mk h.neg.ok
  have s := h.safe h.out h.input hw
  have s' := h.safe h.out.star h.input.star (hw.mono ret_star)
  refine (h.both ?_ (s.mono bar_rhythm) (s'.mono bar_rhythm)).trans
    (Same.of_eq (.of_forall (congrArg₂ _ bar_total (congrArg _ bar_total))))
  exact fun _ _ e y x => bar_sparse.good_ends (filter_all _ => bar_fits ((¡hw) _ _ ¡e ¡y ¡x))

end TestPair

lemma testPair [TestAPI] {σ τ v : Hy ℝ} {A B : Hy Beam} (neg : Negative q)
    (hx : FocusedHigh σ u A X) (hu : Ev (b/4 ≤ u)) (xc : Centered q.l q.r A)
    (inset : ∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp A.x) ≤ d ∧ d < q.r1))
    (hy : Focused τ v B Y) (hv : Ev (v ≤ 1.1)) (yc : Centered q.l q.r B) :
    TestPair q u X Y := by
  have := Fact.mk neg.ok
  refine ⟨neg, ⟨_, _, hx.test, xc⟩, ⟨_, _, hy.test, yc⟩, focused_low hy hv,
    ⟨_, _, hx, ?_⟩, hu.mono fun h => lt_of_lt_of_le (by norm_num [floorRate, b]) h⟩
  obtain ⟨d, s, e⟩ := inset
  refine Inside.of s neg.border.std1 ?_ (e.mono (·.2)) (e.mono (·.1))
  exact neg.border.range.mono fun h =>
    ⟨h.1, (h.2.1.trans h.2.2).le.trans (by norm_num [Rcpu])⟩

end

/-! ## Silence criterion

For a source of type p, test the response at any packet with high spatial
frequency. We show the test is negligible if either:

* that frequency is above p;
* the source is absent except in the remote past of the packet.

For each output slice at which we listen, we are free to set the
right endpoint there. The window may need narrowing or even extension
into its halo; the sources and exact responses are available, and we
find the needed aperture, sketch and grid anew. Then the source can
be scored as zero throughout, on both branches. -/

section
variable [Scale] [Attic] [Clock] [Drum] [Built] {q : Hy Roll}
  {X g : Hy CFld} {u p : Hy ℝ} {G : Hy Grid}

lemma quiet_score (good : Grid.Good G q.small)
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc q.l q.r) → Silent u p s G.stop (sliceAt g s)) :
    Score q p u G X g 0 where
  integrable := .of_forall intervalIntegrable_const
  track hi hs := .inr ⟨.of_forall rfl, h _ (by
    filter_upwards [good.slot hi, hs] with i z s
    exact ⟨z.1.trans s.1.le, s.2.trans z.2.2.1⟩)⟩

/-- Silence condition on source at output right end. -/
def Mute (l r u p : Hy ℝ) (f : Hy CFld) : Prop :=
  Ev (u ≤ p) → ∀ y : Hy (V 4), InHall l r y →
    Ev (r-y 0 < (wait-1)*L) → Ev (f y = 0)

variable [Green] [TestAPI] [EngineTheory] [VaultOK] [ClockOK] [DrumOK] [CbLow]
  [ActualLease] [Act1] [Theory] [Geo.TravelAPI]

lemma Song.quiet {f : Hy CFld} (h : Song q p f) (x : Listener q u X) (m : Mute q.l q.r u p f) :
    Same (listens X (q.output f) q.r) 0 := by
  let G : Hy Grid := (Grid.bridge step q.l q.r).ends q.l q.r
  have good : Grid.Good G q.small :=
    Grid.bridge_stage (h.neg.showing.le.mono fun h => ⟨le_rfl, h, le_rfl⟩)
      (by simp; ugrow []) (by simp; ugrow [])
  have stop : Ev (G.stop = q.r) := .of_forall (Grid.ends_stop _ _ _ (Grid.bridge_lt ..))
  have k : Hush q f G.start := by simpa only [G, Grid.ends_start] using h.hush
  have silence : ∀ s : Hy ℝ, Ev (s ∈ Icc q.l q.r) →
      Silent u p s G.stop (sliceAt (drape q f) s) := by
    intro s hs le d
    suffices Ev (∀ y, drape q f (tx s y) = 0) from this.mono fun e => funext e
    refine ev_forall.mpr fun y => ?_
    by_cases e : Ev (q.aperture (sp (tx s y)) = 0)
    · filter_upwards [e] with i e
      rw [drape, e, zero_smul]
    have hf := m le (tx s y)
      ⟨h.neg.aperture_inner (ev_not.mpr e), .of_mem (by simpa using hs)⟩
      (by filter_upwards [d, stop] with i d a; simpa [a] using d)
    filter_upwards [hf] with i e
    rw [drape, e, smul_zero]
  refine (Same.of_eq (stop.mono fun e => congrArg _ e.symm)).trans
    ((h.hear good k x h.alt_drape (quiet_score good silence)
      (quiet_score good (fun s a le d => (silence s a le d).mono slice_star.mpr))).trans
    (Same.of_eq (.of_forall (by intro; simp))))

end

lemma border_exists {z : Hy (V 4)} (h : Inner z) :
    ∃ a c : Hy ℝ, Border a c ∧ Inside a (sp z) := by
  obtain ⟨r, s, f⟩ := h
  let a : Hy ℝ := (max 0.12 r + Rcpu)/2
  have sa : Std YY a := s.map (fun r => (max 0.12 r + Rcpu)/2)
  have e : Ev (0.12 < a ∧ r < a ∧ a < Rcpu) := by
    filter_upwards [f] with i h
    have m := max_lt (by norm_num [Rcpu] : 0.12 < Rcpu) h.1
    exact ⟨(le_max_left ..).trans_lt (left_lt_add_div_two.mpr m),
      (le_max_right ..).trans_lt (left_lt_add_div_two.mpr m), add_div_two_lt_right.mpr m⟩
  refine ⟨_, _, ⟨sa, sa.map (fun x => (x+Rcpu)/2), ?_⟩,
    Inside.of s sa (e.mono fun h => ⟨h.1, h.2.2.le.trans (by norm_num [Rcpu])⟩)
      (e.mono (·.2.1)) (f.mono (·.2))⟩
  filter_upwards [e] with i h
  exact ⟨h.1, left_lt_add_div_two.mpr h.2.2, add_div_two_lt_right.mpr h.2.2⟩

section
variable [Clock] [Scale]
  {n : Hy Fld} {l r p d σ u t : Hy ℝ} {f X : Hy CFld} {A : Hy Beam}

/-- Source experiment (can be performed without choosing an aperture or sketch). -/
structure Concert (n : Hy Fld) (l r p d : Hy ℝ) (f : Hy CFld) : Prop where
  showtime : Showing n l r
  src : Src l r f
  cost : Cost l r p d f
  stdP : Std YY p
  range : Ev (1 ≤ p ∧ p ≤ 1.1)
  stdD : Std YY d

namespace Concert

variable (h : Concert n l r p d f)
include h

lemma narrow [ClockOK] (ht : Halo l r t) (e : Ev (l ≤ t)) : Concert n l t p d f :=
  let k := h.showtime.halo_left
  ⟨h.showtime.narrow k ht e, h.src.narrow k ht, h.cost.narrow k ht, h.stdP, h.range, h.stdD⟩

variable [Drum] [Green] [Act1] [TestAPI]

omit [TestAPI] in
lemma w_src : Src l r (w n l f) := src_w h.showtime h.src

lemma early (hx : BoxTest σ A X) (hc : InHall l r A.x) (e : Ev (t ≤ l)) :
    Same (listens X (w n l f) t) 0 := by
  suffices Ev (∀ x, star (X (tx t x)) ⬝ᵥ w n l f (tx t x) = 0) from
    Same.of_eq (this.mono fun m => (intV_congr m).trans intV_zero)
  refine ev_forall.mpr fun x => ?_
  by_cases a : Ev (X (tx t x) = 0)
  · filter_upwards [a] with i b
    rw [b, star_zero, zero_dotProduct]
  filter_upwards [h.w_src (mic_hall hc (hx.supp (ev_not.mpr a))), e] with i m e
  rw [m.2 (by simpa), dotProduct_zero]

variable [Attic] [EngineTheory] [VaultOK] [ClockOK] [DrumOK] [CbLow]
  [ActualLease] [Theory] [Built] [Geo.TravelAPI] [Volume] [Act2]

lemma finish (hx : FocusedHigh σ u A X) (hu : Ev (floorRate < u)) (hc : Inner A.x)
    (m : Mute l r u p f) :
    Same (listens X (w n l f) r) 0 := by
  obtain ⟨r1, r2, b, a⟩ := border_exists hc
  obtain ⟨_, r3, r4, P, j, neg, _⟩ := sketch_exists h.showtime b
  let q : Hy Roll := ⟨n, l, r, r1, r2, r3, r4, P, j⟩
  have s : Song q p f := ⟨neg, h.src, h.range, h.stdP, d, h.stdD, h.cost⟩
  exact s.quiet ⟨⟨_, _, hx, a⟩, hu⟩ m

lemma quiet (hx : FocusedHigh σ u A X) (hu : Ev (floorRate < u))
    (hc : InHall l r A.x)
    (far : Ev (u ≤ p) → ∀ y : Hy (V 4), InHall l r y → Ev (f y ≠ 0) →
      Ev (y 0 + wait*L ≤ A.time)) :
    ‖pair X (w n l f)‖ ≺[powb] 1 := by
  have := Fact.mk h.showtime.ok
  refine hear_none hx.test hc h.w_src ?_
  intro t ht
  by_cases le : Ev (t ≤ l)
  · exact h.early hx.test hc le
  have near : Halo l r t := hc.2.move (ht.near hx.test)
  apply (h.narrow near ((ev_not.mpr le).mono fun a => (not_le.mp a).le)).finish hx hu hc.1
  intro e y hy d
  have one : Ev (1 ≤ L) := by ugrow [h.showtime.ok.one_strict_L, h.showtime.ok.L_pos]
  by_contra n
  have k := far e y (hy.trans h.showtime.halo_left near) (ev_not.mpr n)
  have : Ev False := by
    filter_upwards [k, d, one, ht.short hx.test] with i k d m s
    linarith only [k, d, m, s.1]
  exact this.exists.choose_spec

end Concert
end

/-! ## Type preservation

If frequencies above the type are found, we have a thin packet test
hearing the wave. By ellipticity this frequency must be fully visible
spatially, which contradicts silence. Together with the coarse price and
type this exclusion gives the desired type. -/

section
variable [Scale] [Clock] [Drum] [Green] [Act1] [NeumannAPI]
  {n : Hy Fld} {l r p d u P a : Hy ℝ} {f X : Hy CFld} {A : Hy Beam}

namespace Concert
variable (h : Concert n l r p d f)
include h

local notation "wout" => w n l f

lemma spatial [ClockOK] (a0 : Std YY a) (coarse : Cost l r P a wout)
    (hc : InHall l r A.x) (hx : ThinTest A X)
    (hu : Freq A.k u) (hi : Ev (p < u)) (hear : 1 ≲[powb] ‖pair X wout‖) :
    Freq (sp A.k) u := by
  have := Fact.mk h.showtime.ok
  have le : Ev (thinWidth ≤ p) := h.range.mono fun h =>
    (by norm_num [thinWidth, b] : thinWidth ≤ 1).trans h.1
  refine NeumannAPI.spatial h.showtime.valid (h.showtime.inCh hc) hu hx h.stdP
    (le.and hi) (a0.map₂ h.stdD min) ?_ hear
  intro y e
  have m := mic_hall hc e
  exact ⟨(h.w_src m).mono (·.1), ((coarse m).mono_cost (.of_forall (min_le_left ..))).val,
    (((h.cost m).mono_cost (.of_forall (min_le_right ..))).congr (Mic.eventuallyEq (p := 0)
      (fun z hz => linWave_w h.showtime h.src (mic_hall m hz))))⟩

variable [Attic] [EngineTheory] [VaultOK] [ClockOK] [DrumOK] [CbLow]
  [ActualLease] [Theory] [Built] [Geo.TravelAPI] [Volume] [Act2]
  [TestAPI] [ThinAPI]

lemma ceiling (a0 : Std YY a) (coarse : Cost l r P a wout)
    (hc : InHall l r A.x) (hx : ThinTest A X)
    (hu : Freq A.k u) (hear : 1 ≲[powb] ‖pair X wout‖) : Ev (u ≤ p) := by
  by_contra hn
  have hi := (ev_not.mpr hn).mono fun e => not_le.mp e
  have high : Ev (1 < u) := filter_all _ => (¡h.range).1.trans_lt ¡hi
  have test : FocusedHigh thinWidth u A X :=
    ⟨⟨.const _, .of_forall (by norm_num [thinWidth, b]),
      .of_forall (.inl (by norm_num [thinWidth, b])), hu, hx.boxTest⟩,
      high.mono (fun e => (by norm_num [b] : b/10 ≤ 1).trans e.le),
      h.spatial a0 coarse hc hx hu hi hear⟩
  exact (h.quiet test (high.mono fun e => (by norm_num [b, floorRate] : floorRate ≤ 1).trans_lt e)
    hc (fun le => (hn le).elim)) hear

lemma cost_w [FocusTheory] : ∃ a : Hy ℝ, Std YY a ∧ Cost l r p a wout := by
  have ok := h.showtime.ok
  have := Fact.mk ok
  obtain ⟨P, P0, _, coarse⟩ := coarse_w h.showtime
  obtain ⟨a, a0, c⟩ := coarse h.src h.cost h.stdP h.range h.stdD
  refine ⟨a, a0, ?_⟩
  intro z hz
  have typed : MicTyped thinWidth P wout z := ⟨a, a0, fun _ m => c (mic_hall hz m)⟩
  have pos : Ev (0 ≤ thinWidth) := .of_forall (by norm_num [thinWidth, b])
  have le := h.range.mono fun e => (by norm_num [thinWidth, b] : thinWidth ≤ 1).trans e.1
  refine FocusTheory.typed_of_foundK ℂ ok (.const _) pos P0 a0 h.stdP le typed
    (fun _ m => (c (mic_hall hz m)).val) ?_
  intro k r sr found
  have time := FocusTheory.freq found ok (.const _) pos sr P0 typed
  obtain ⟨u, hu⟩ := Freq.exists ok ((time.mono sub_le_powb).trans
    (ok.powb_rpow (P0.map (fun x => -max thinWidth x))).1)
  obtain ⟨X, hx, v⟩ := (ThinTest.found_iff (b := ⟨z, k⟩) (f := wout) ok sr (fun _ m =>
    let z := mic_hall hz m
    ⟨(h.w_src z).mono (fun e => e.1.continuousAt),
      ((c z).val.mono sub_le_powb).trans (ok.powb_rpow a0).1⟩)).mp found
  have hi := h.ceiling (A := ⟨z, k⟩) a0 c hz hx hu ((ok.powb_rpow sr).2.trans (v.mono sub_le_powb))
  exact hu.bound.trans (ok.rpow_le (hi.mono neg_le_neg))

end Concert
end

/-! ## Wave playback contract -/

variable [Attic] [Clock] [Drum] [Green] [Act1] [Volume] [Act2]
  [EngineTheory] [VaultOK] [ClockOK] [DrumOK] [CbLow] [ActualLease]
  [Theory] [Built] [BuiltOK] [Geo.TravelAPI]
  [TestAPI] [ThinAPI] [FocusTheory] [NeumannAPI]

theorem makeAct3 : Act3 where
  cost_w window src cost p r d := Concert.cost_w ⟨window, src, cost, p, r, d⟩
  remote_w window src cost d := by
    intro _ _ _ _ hx hu c t far
    apply Concert.quiet ⟨window, src, cost, .const _, .of_forall (by norm_num), d⟩ hx
      (hu.mono (fun e => lt_of_lt_of_le (by norm_num [floorRate, b]) e))
      (Centered.hall ⟨c.2, t⟩) (fun _ => far)
  pair_w := by
    intro
    apply every_sketch
    intro q neg _ _ _ _ hx hu c t inset _ _ _ _ hy hv c' t' _ w
    exact (testPair neg hx hu ⟨c.2, t⟩ inset hy hv ⟨c'.2, t'⟩).separated w
  retarded_w := by
    intro
    apply every_sketch
    intro q neg _ _ _ _ hx hu c t inset _ _ _ _ hy hv c' t' w
    exact (testPair neg hx hu ⟨c.2, t⟩ inset hy hv ⟨c'.2, t'⟩).retarded w
  wait_ge := latency_ge
  wait_std := latency_std

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.Shop.makeAct3

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Shop
