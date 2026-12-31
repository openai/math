module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.ZSignal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Bell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Sounding the height of the screen

Part of the transfer of the inherited metric to arbitrary stages.
Here we start the analysis of persistent claims: through late stages
the width charges are zero but we need retained tameness, width
and inequalities at the zoom in use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZSignal ZoomCalc.KGrow KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Block scales -/

section
variable [Request] [Design] [Block]

private theorem photon_power [UIdx] : photonWidth = d ^ T.sVal :=
  (Real.rpow_sub d_pos _ _).symm

namespace Port

variable [Zoom]

theorem s_pow (p : Port) : p.s = p.pow T.sVal := by
  simp only [s, pow, photon_power]

namespace Scale
variable {p : Port}

theorem reads_s (h : p.Scale) : Reads p.s (p.atWorld photonWidth) := by
  simpa only [p.s_pow, photon_power] using h.reads_pow T.sVal

theorem s_pos (h : p.Scale) : 0 < p.s := p.s_pow.symm ▸ h.pos_pow T.sVal

theorem reads_gap (h : p.Scale) : Reads p.gap (p.atWorld (ADS.d ^ width)) :=
  h.reads_pow _

theorem reads_m (h : p.Scale) : Reads p.m (p.atWorld ADS.m) := h.reads_pow (ADS.s 800)
theorem reads_h (h : p.Scale) : Reads p.h (p.atWorld ADS.h) := h.reads_pow T.hVal
end Scale

end Port

theorem standard_s : standard.s = T.sZ := standard.s_pow.trans (standard_pow _)
theorem standard_m : standard.m = mon (s 800) := standard_pow (s 800)
theorem standard_gap : standard.gap = mon width := standard_pow _

/-- Persist a lower bound against a fixed finite constant. -/
theorem Persists.above (b : ℝ) :
    Persists (fun p => K.real b < p.pow (-1)) := by
  apply of_flashes
  · rw [standard_pow]
    kgrow []
  · apply Persists.scale.mono
    intro _ p h
    zsignal [h.reads_pow]

end

/-! ## Height domain -/

private theorem small_vector (x : V 3) (hx : x ⬝ᵥ x ≤ 2) : ‖x‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have h : x i * x i ≤ 2 :=
    (Finset.single_le_sum (f := fun i => x i * x i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hx
  exact ⟨by karith [h, sq_nonneg (x i+2)], by karith [h, sq_nonneg (x i-2)]⟩

section
open scoped ZoomCalc.ZRead
variable [Zoom]

theorem readsDot {ι : Type} [Fintype ι] {a b : ι → K} {x y : Hy (ι → ℝ)}
    (hx : Reads a x) (hy : Reads b y) : Reads (a ⬝ᵥ b) (x ⬝ᵥ y) :=
  .sum fun i _ => (hx i).mul (hy i)

variable {n : KV 3}

theorem height_size (hn : n ∈ heightDom) : Cart.size n ≤ 2 := by
  obtain ⟨x, hx⟩ := exists_reads n
  change High 0 (n ⬝ᵥ n - 1) at hn
  have hlt : n ⬝ᵥ n < 2 := by kgrow [hn]
  have ev : Ev (x ⬝ᵥ x < 2) := (readsDot hx hx).ev_lt (by zread) hlt
  exact hx.size.le (by zread) (ev.mono fun h => small_vector _ h.le)

theorem height_unit (hn : n ⬝ᵥ n = 1) : n ∈ heightDom := by
  change High 0 (n ⬝ᵥ n - 1)
  rw [hn, sub_self]
  exact .zero

private theorem size_nonneg (n : KV 3) : 0 ≤ Cart.size n := by
  obtain ⟨_, hx⟩ := exists_reads n
  exact Reads.zero.le hx.size (.of_forall (norm_nonneg _))

theorem height_price (hn : n ∈ heightDom) : Price 0 n := by
  obtain ⟨_, hx⟩ := exists_reads n
  rw [hx.price_norm_iff, ← hx.size.price_iff]
  kgrow [size_nonneg n, height_size hn]

theorem height_disc {r : ℝ} (hr : 0 ≤ r) (hn : n ∈ heightDom) :
    disc r n ⊆ heightDom := by
  intro y hy
  have hp := height_price hn
  have ht : High 0 (y-n) := High.mono hy hr
  change High 0 (y ⬝ᵥ y - 1)
  change High 0 (n ⬝ᵥ n - 1) at hn
  rw [← sub_add_cancel y n, add_dotProduct, dotProduct_add, dotProduct_add]
  rw [add_sub_assoc, add_sub_assoc]
  zprice [ht, hp, hn]
end

/-! ## Carrying the height -/

section Height
variable [Request] [Design] [Block]

private def deck [UIdx] : Set (V 3) :=
  {n | |n ⬝ᵥ n - 1| ≤ d ^ (1:ℝ)}

private theorem deck_small [UIdx] {x : V 3} (hx : x ∈ deck) : ‖x‖ ≤ 2 := by
  change |x ⬝ᵥ x - 1| ≤ d ^ (1:ℝ) at hx
  have h := (abs_le.mp hx).2
  rw [Real.rpow_one] at h
  exact small_vector _ (by karith [h, d_lt_one])

private theorem deck_compact [UIdx] : IsCompact deck :=
  (isCompact_closedBall (0 : V 3) 2).of_isClosed_subset
    (isClosed_le (((continuous_id.dotProduct continuous_id).sub continuous_const).abs)
      continuous_const)
    (fun _ h => mem_closedBall_zero_iff.mpr (deck_small h))

private theorem deck_reads {x : Hy (V 3)} (hx : Ev (x ∈ deck)) :
    ∃ n ∈ heightDom, Reads n x := by
  have m : Moderate ‖x‖ := (Moderate.const 2).of_bound
    (.of_le (.of_forall (norm_nonneg _)) (hx.mono deck_small))
  obtain ⟨n, hr⟩ := m.exists_norm_value (A := KV 3)
  have hl := ((readsDot hr hr).sub .one).abs.le (T.mon_reads 1) hx
  exact ⟨_, (Price.of_mon hl).high zero_lt_one, hr⟩

private theorem deck_late [Zoom] {p : Port} (h : p.Future)
    {n : KV 3} (hn : n ∈ heightDom) {x : Hy (V 3)} (hr : Reads n x) :
    Ev (x ∈ p.atWorld deck) := by
  have hp := h.toScale
  suffices lt : |n ⬝ᵥ n - 1| < p.pow 1 by
    exact (((readsDot hr hr).sub .one).abs.ev_lt (hp.reads_pow _) lt).mono le_of_lt
  have low := (hp.exact_pow 1).low
  rw [h.dw, zero_mul] at low
  simpa only [abs_of_pos (hp.pos_pow _)] using High.abs_lt hn low

variable [Morn]

structure Port.Hull [Zoom] (p : Port) : Prop where
  model : ModelsOn p.height (p.atWorld Morn.heightR) heightDom
  tame : TameZ (p.atWorld Morn.heightR) heightDom
  hol : ∀ n ∈ heightDom, Hol p.height (disc p.azimuth n)

structure Port.Crowned [Zoom] (p : Port) : Prop extends p.Hull where
  size : ∀ n, n ⬝ᵥ n = 1 →
    0.05 * p.s < p.height n ∧ p.height n < (0.24 - 1.9 * p.pow (ADS.s 270)) * p.s

variable [Morn.Ready]

private theorem height_cargo : Cargo Morn.heightR deck := by
  have ev : Ev (d ^ (1:ℝ) < 0.01) :=
    (T.mon_reads _).ev_lt (readsScientific ..) (by kgrow [])
  have g := Morn.Ready.height_ok
  refine ⟨.of_forall fun [_] => deck_compact, ?_, ?_⟩
  · exact (g.real.and ev).mono fun ⟨h, e⟩ _ hx => (h _ (lt_of_le_of_lt hx e)).1
  · intro x hx j
    obtain ⟨_, hn, hr⟩ := deck_reads hx
    exact (g.tame hn hr j).2

variable [TransferTheory]

theorem standard_height : Set.EqOn standard.height Morn.height heightDom :=
  let h := Morn.Ready.height_ok
  h.tame.models_shadowZ.uniq h.models

private theorem persists_hull : Persists (fun p => p.Hull) := by
  constructor
  · have h := Morn.Ready.height_ok
    refine ⟨h.tame.models_shadowZ, h.tame, fun n hn => ?_⟩
    rw [Port.azimuth, show standard.dw = 1 from rfl, one_mul]
    exact (h.reg.hol n hn).congr
      (standard_height.symm.mono (height_disc h.reg.width hn))
  refine (Later.future.and height_cargo.later_light).mono ?_
  rintro _ p ⟨h, l⟩
  have r := l.rateZ (U := heightDom) fun _ hn _ hr =>
    (deck_late h hn hr).mono Access.of_mem
  refine ⟨r.tame.models_shadowZ, r.tame, fun n hn => ?_⟩
  rw [Port.azimuth, h.dw, zero_mul]
  exact (r.mono (height_disc le_rfl hn)).hol_shadowZ

private theorem early_crown : standard.Crowned := by
  refine ⟨persists_hull.early, fun n hn => ?_⟩
  rw [standard_s, standard_pow, standard_height (height_unit hn)]
  have hs : 0 < T.sZ := mon_pos _
  obtain ⟨lo, hi⟩ := Morn.Ready.height_ok.size n hn
  exact ⟨by karith [lo, hs], by karith [hi, mul_pos (mon_pos (s 270)) hs]⟩

theorem persists_crowned : Persists (fun p => p.Crowned) := by
  suffices s : Persists (fun p => ∀ n, n ⬝ᵥ n = 1 →
      0.05 * p.s < p.height n ∧ p.height n < (0.24 - 1.9 * p.pow (ADS.s 270)) * p.s) by
    exact (persists_hull.and s).mono fun _ h => ⟨h.1, h.2⟩
  apply Persists.of_flashes early_crown.size
  refine ((Persists.scale.and persists_hull).and (Persists.above 2)).mono ?_
  rintro _ p ⟨⟨h, g⟩, e⟩
  apply Flashes.all h (fun r => r.size) (-1)
  · intro n hn
    push Not at hn
    rw [map_ofNat] at e
    exact (height_size (height_unit hn.1)).trans_lt e
  intro _ _ r
  zsignal [readsScientific, @readsDot, h.reads_s, h.reads_pow, g.model, r]
    <;> exact height_unit ‹_›

end Height

/-! ## Measuring periods -/

private theorem reads_squeeze [Zoom] {a b : K} {x y z : Hy ℝ}
    (hx : Reads a x) (hy : Reads b y) (hz : Ev (x ≤ z ∧ z ≤ y)) :
    Reads (K.of z) z ∧ a ≤ K.of z ∧ K.of z ≤ b := by
  have m : Moderate (z-x) := (hy.sub hx).moderate.of_bound
    (.of_le (hz.mono fun h => sub_nonneg.mpr h.1) (hz.mono fun h => by gcongr; exact h.2))
  have m : Moderate z := by simpa only [sub_add_cancel] using m.add hx.moderate
  exact ⟨m.reads, hx.le m.reads hz.left, m.reads.le hy hz.right⟩

theorem wrap [Zoom] (x : K) {b : K} (hb : 0 < b) :
    ∃ i, IntK i ∧ |x + i * b| ≤ b := by
  obtain ⟨i, hi, h, g⟩ := IntK.exists_floor (x/b)
  rw [le_div_iff₀ hb] at h
  rw [div_lt_iff₀ hb] at g
  exact ⟨-i, hi.neg, abs_le.mpr ⟨by karith [h, hb], by karith [g]⟩⟩

variable [Request] [Design] [Block]

/-- Space for time and angle remainders. -/
abbrev hold : ℝ := -(s 900 : ℝ)

/-- Lower exponent at the long period. -/
abbrev longPrice : ℝ := -(s 800 : ℝ) * s 225

namespace Port
variable [Zoom] {p : Port}

theorem Scale.m_pos (h : p.Scale) : 0 < p.m := h.pos_pow (ADS.s 800)
theorem Scale.gap_pos (h : p.Scale) : 0 < p.gap := h.pos_pow _

theorem Scale.s_cost (h : p.Scale) : ExactPrice (p.dw * T.sVal) p.s :=
  p.s_pow.symm ▸ h.exact_pow _

theorem Scale.m_cost (h : p.Scale) : ExactPrice (p.dw * ADS.s 800) p.m :=
  h.exact_pow _

theorem Scale.gap_cost (h : p.Scale) : ExactPrice p.w p.gap :=
  h.exact_pow _

variable [Bell] [AlmanacTables]

structure Floats (p : Port) : Prop extends p.Scale where
  reads_slow : Reads p.slow (p.atWorld Bell.slow)
  reads_multiple : Reads p.multiple (p.atWorld AlmanacTables.multiple)
  reads_cutgap : Reads p.cutgap (p.atWorld AlmanacTables.gap)
  slow : p.slow ∈ Set.Icc p.m (5 * p.m)
  multiple : p.multiple ∈ Set.Icc 1 (p.pow longPrice)
  cutgap_pos : 0 < p.cutgap

namespace Floats

theorem slow_pos (h : p.Floats) : 0 < p.slow := h.m_pos.trans_le h.slow.1

theorem slow_mem (h : p.Floats) :
    p.slow ∈ Set.Icc (p.m / 10) (10 * p.m) :=
  ⟨by karith [h.slow.1, h.m_pos], by karith [h.slow.2, h.m_pos]⟩

theorem step_pos (h : p.Floats) : 0 < p.step :=
  div_pos (mul_pos zero_lt_two K.pi_pos) h.slow_pos

theorem multiple_pos (h : p.Floats) : 0 < p.multiple :=
  zero_lt_one.trans_le h.multiple.1

theorem period_pos (h : p.Floats) : 0 < p.period := mul_pos h.multiple_pos h.step_pos

theorem reads_step (h : p.Floats) :
    Reads p.step (p.atWorld (2 * Real.pi / Bell.slow)) :=
  .div (.mul (.ofNat _) (.real _)) h.reads_slow h.slow_pos.ne'

theorem reads_period (h : p.Floats) :
    Reads p.period (p.atWorld Harbor.period) :=
  h.reads_multiple.mul h.reads_step

theorem multiple_int (h : p.Floats) : IntK p.multiple := by
  obtain ⟨n, hn⟩ := ev_exists.mp (show Ev (∃ z : ℤ, p.atWorld AlmanacTables.multiple = z) from
    p.sees (q := ∃ z : ℤ, AlmanacTables.multiple = z) AlmanacTables.int)
  exact ⟨n, h.reads_multiple.congr hn⟩

theorem slow_cost (h : p.Floats) : ExactPrice (p.dw * ADS.s 800) p.slow := by
  kgrow [h.m_pos, h.m_cost, h.slow.1, h.slow.2]

theorem multiple_cost (h : p.Floats) : Price (p.dw * longPrice) p.multiple :=
  (h.exact_pow _).price.of_le h.multiple_pos.le h.multiple.2

theorem period_cost (h : p.Floats) :
    Price (p.dw * longPrice - p.dw * ADS.s 800) p.period := by
  unfold period step
  kgrow [h.multiple_cost, h.slow_cost]

end Floats
end Port

variable [Bell] [AlmanacTables]

omit [Bell] in
private theorem multiple_test [UIdx] :
    1 ≤ AlmanacTables.multiple ∧ AlmanacTables.multiple ≤ d ^ longPrice := by
  unfold longPrice
  rw [neg_mul, Real.rpow_neg d_pos.le, Real.rpow_mul d_pos.le, Real.rpow_natCast _ (s 225)]
  exact AlmanacTables.multiple_bounds

omit [Bell] in
private theorem cutgap_test [UIdx] :
    d ^ ((s 800 : ℝ) * 2.2) ≤ AlmanacTables.gap ∧
    AlmanacTables.gap ≤ d ^ ((s 800 : ℝ) * 1.7) := by
  simp only [Real.rpow_mul d_pos.le]
  exact AlmanacTables.gap_bounds

theorem Port.Scale.floats [Wave.Seat] [Tuned] [Zoom] {p : Port}
    (h : p.Scale) : p.Floats := by
  have sl := reads_squeeze h.reads_m ((Reads.ofNat 5).mul h.reads_m)
    (z := p.atWorld Bell.slow) (p.sees (q := ADS.m ≤ Bell.slow ∧ Bell.slow ≤ 5*ADS.m) Tuned.bounds)
  have mu := reads_squeeze Reads.one (h.reads_pow longPrice)
    (z := p.atWorld AlmanacTables.multiple) (.of_forall fun [_] => @multiple_test _ _ _ _ p.world)
  have gp := reads_squeeze (h.reads_pow ((ADS.s 800 : ℝ) * 2.2)) (h.reads_pow ((ADS.s 800 : ℝ) * 1.7))
    (z := p.atWorld AlmanacTables.gap) (.of_forall fun [_] => @cutgap_test _ _ _ _ p.world)
  exact ⟨h, sl.1, mu.1, gp.1, sl.2, mu.2, (h.pos_pow _).trans_le gp.2.1⟩

/-! ## Basic conditions for using the legacy -/

variable [Morn]

structure Port.Sound [Zoom] (p : Port) : Prop extends p.Floats, p.Crowned where
  small : p.s < 0.0001
  gap_small : p.gap < 0.000001 * p.s
  room : 1000000 * (1 + p.period) < p.pow hold

omit [Morn] in
private theorem early_room (h : standard.Floats) :
    1000000 * (1 + standard.period) < standard.pow hold := by
  have hp := h.period_cost
  rw [show standard.dw = 1 from rfl] at hp
  rw [standard_pow]
  kgrow [hp]

theorem persists_sound [Wave.Seat] [Tuned] [Morn.Ready] [TransferTheory] :
    Persists (fun p => p.Sound) := by
  have g := Persists.scale.mono (Q := fun p => p.Floats) fun _ h => h.floats
  suffices b : Persists (fun p =>
      p.s < 0.0001 ∧ p.gap < 0.000001 * p.s ∧ 1000000 * (1 + p.period) < p.pow hold) by
    exact ((g.and persists_crowned).and b).mono
      fun _ ⟨⟨f, c⟩, s, b, r⟩ => ⟨f, c, s, b, r⟩
  apply Persists.of_flashes
  · rw [standard_s, standard_gap]
    unfold width
    exact ⟨by kgrow [], by kgrow [], early_room g.early⟩
  refine g.mono ?_
  intro _ p f
  have h := f.toScale
  zsignal [h.reads_s, h.reads_gap, h.reads_pow, f.reads_period, readsScientific]

namespace Port.Sound
variable [Zoom] {p : Port}

theorem height_mem (h : p.Sound) (n : KV 3) (hn : n ⬝ᵥ n = 1) :
    p.height n ∈ Set.Icc (0.05 * p.s) ((0.24 - 1.9 * p.pow (ADS.s 270)) * p.s) :=
  ⟨(h.size n hn).1.le, (h.size n hn).2.le⟩

theorem height_interval (h : p.Sound) (n : KV 3) (hn : n ⬝ᵥ n = 1) :
    0 < p.height n ∧ p.height n < 0.0001 := by
  rcases h.size n hn with ⟨a, b⟩
  constructor
  · karith [a, h.s_pos]
  · karith [b, h.small, mul_pos (h.pos_pow (ADS.s 270)) h.s_pos]

theorem room_small (h : p.Sound) : 1000000 < p.pow hold := by
  karith [h.room, h.period_pos]

end Port.Sound

/-! ## Signal detection on a full period

To transfer a strict inequality for every point in some aperture,
it suffices to give the signal in a large window, and show that testing
through that window indeed suffices. -/

variable {D R : Type} [NormedAddCommGroup R]

def Signal.window (s : Signal (D × R)) : Signal D :=
  Signal.all hold <|
    Signal.either (Signal.positive fun u z =>
      letI := u; ‖z.2‖ - 100000 * (1 + period)) s

variable [NormedSpace ℝ R]
  [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A] [Reps A R] [RepsCart A R] [HasSupNorm A R]
  {p : Port} {z : Hy D} {Q : A → Prop} {s : Signal (D × R)}

def Port.limit (p : Port) : K := 100000 * (1 + p.period)

theorem Flashes.window (hp : p.Sound)
    (reduce : (∀ a, Cart.size a ≤ p.limit → Q a) → ∀ a, Q a)
    (h : ∀ a (x : Hy R), Reads a x → Flashes p (Q a) (z, x) s) :
    Flashes p (∀ a, Q a) z (Signal.window s) := by
  refine Flashes.congr ?_ ⟨reduce, fun g x _ => g x⟩
  apply Flashes.all hp.toScale (fun r => r.size)
  · intro a fa
    push Not at fa
    refine fa.1.trans_lt ?_
    unfold Port.limit
    karith [hp.room, hp.period_pos]
  intro a x r
  refine Flashes.imp (Flashes.not_le hp.toScale ?_) fun _ => h a x r
  exact r.size.sub ((Reads.ofNat _).mul (Reads.one.add hp.reads_period))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
