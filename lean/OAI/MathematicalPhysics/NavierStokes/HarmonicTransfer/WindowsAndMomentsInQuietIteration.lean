module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTransit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PopulationEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Probe
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MajorantIntegralBudgets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Windows and moments in the quiet iteration

Compose `window` with the label taking one back along a trial velocity.
Paper II A13 (nominal continuum). Also handles the simpler standalone
emission with no window. Apply the window calculus to probes
adapted to the stripes. Aim: the `Dye` contract.

Primitive bounds in q and across the layer at plain rates. On the
extended slab use the memory calculus: along a stripe the windows
are thin (the estimates must work also very early); testing a
complete strip integral with axial derivatives is possible with no
loss by integrating in q obliquely. For standalone emission only
plain bounds are needed, including for partial strip primitives.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.AxisymmetricTransport.Forge

open Analysis.AsymptoticField Packet Memory
open scoped FastPack

variable [Scale]
open Set

/-! ## Windows -/

section

open Filter Topology

variable (b : Block) (i : Strip)

/-- Minimum length of good variation along the label. -/
def run := if padded b i then ‖P‖ * ‖Qcut‖ else ‖L0‖

theorem run_min : ‖P‖ * ‖Qcut‖ ≤ run b i := by unfold run; split <;> tfast

theorem one_run : 1 ≤ run b i := le_trans (by tfast) (run_min b i)

variable [Challenge]

theorem norm_window (q z) : ‖window b i q z‖ ≤ 1 := by
  unfold window
  split
  · exact norm_sail z
  split
  · exact norm_fastProfile _
  rw [norm_one]

private theorem sail_width (z : 𝓡) :
    JetBound {d | ‖d‖ ≤ max ‖L0‖ ‖z‖} sail z ‖sail z‖ := by
  rcases le_or_gt ‖z‖ ‖L0‖ with h|h
  · rw [max_eq_left h]; exact sail_rel z
  unfold sail
  split
  · rw [taper_eq_zero h]
    exact (JetBound.const 0).congr <|
      (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono fun _ => taper_eq_zero
  · exact JetBound.const _

omit [Challenge] in
theorem pq_norm {q : 𝓡} (hq : ‖q‖ = 1) : ‖P * q‖ = ‖P‖ := by rw [norm_mul, hq, mul_one]

omit [Challenge] in
theorem pq_ne {q : 𝓡} (hq : ‖q‖ = 1) : P * q ≠ 0 :=
  norm_pos_iff.mp (by rw [pq_norm hq]; tfast)

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] {u : E} {D : Set E}

theorem regularOn_window {q z : E → 𝓡} (hq : RegularOn q D) (hz : RegularOn z D)
    (hne : ∀ x ∈ D, ‖q x‖ = 1) : RegularOn (fun x => window b i (q x) (z x)) D := by
  unfold window
  split
  · exact regular_sail.comp hz (mapsTo_univ ..)
  split
  · exact regular_fastProfile.comp (hz.div ((RegularOn.const _).mul hq)
      (fun x hx => pq_ne (hne x hx))) (mapsTo_univ ..)
  exact RegularOn.const _

theorem regular_window {q : 𝓡} (hq : ‖q‖ = 1) : Regular (window b i q) :=
  regularOn_window b i (.const q) .id (fun _ _ => hq)

variable {b i} in
theorem window_lands (hw : Challenge.goal = .wide)
    (hs : banked b i ∨ padded b i) {q z} (hq : ‖q‖ = 1) (hn : window b i q z ≠ 0) :
    (banked b i ∧ ‖z‖ ≤ ‖L0‖) ∨ (padded b i ∧ ‖z‖ ≤ ‖P‖ * ‖s1‖) := by
  rcases hs with hb | hb
  · rw [window, ite_eq_left hb, sail, ite_eq_left hw] at hn
    exact .inl ⟨hb, le_of_not_gt fun h => hn (taper_eq_zero h)⟩
  · rw [window, ite_eq_right (not_banked hb), ite_eq_left (And.intro hb hw)] at hn
    have h := fastProfile_support hn
    rw [norm_div, pq_norm hq, div_le_iff₀ (by tfast), mul_comm] at h
    exact .inr ⟨hb, h⟩

theorem window_path {q z : E → 𝓡} (hq₀ : ‖q u‖ = 1) (hq : JetBound D q u 1)
    (hz : JetBound D z u (max (run b i) ‖z u‖)) :
    JetBound D (fun e => window b i (q e) (z e)) u ‖window b i (q u) (z u)‖ := by
  unfold window
  split
  · rename_i hb
    rw [run, ite_eq_right (not_padded hb)] at hz
    exact (sail_width _).comp hz.map
  split
  · rename_i hp
    rw [run, ite_eq_left hp.1] at hz
    have hj := (JetBound.const P).mul hq
    rw [mul_one] at hj
    refine (fastProfile_rel _).comp
      ((hz.div hj (pq_ne hq₀) (pq_norm hq₀).ge).mono ?_).map
    rw [norm_div, pq_norm hq₀]
    cost_le
  exact JetBound.const _

theorem window_rig {q : 𝓡} (hq : ‖q‖ = 1) (z₀ : 𝓡) :
    RigOn (window b i q) (Metric.ball z₀ 1) :=
  rigOn_ball_of_cjet zero_lt_one ((regular_window b i hq).mono (subset_univ _)) fun z _ =>
    (window_path b i (q := fun _ => q) hq ((JetBound.const q).mono hq.le)
      (JetBound.id (le_max_right ..) (fun _ h => le_max_of_le_left (le_trans h (one_run b i))))).mono
        (norm_window _ _ q z)

theorem window_short (hn : Challenge.goal = .narrow) (q z) : window b i q z = 1 := by
  simp [window, sail, hn]

variable [Layout] [LayoutBounds]

/-- Prototype axial label for testing window derivatives.
Correct in the nominal setting up to the small displacement.
Irrelevant in standalone emission because window is constant. -/
def ξ := (Itin.cyl b i).A

variable {w : Span} [CellCap w.slab]

/-- Window as a function of a displacement trial. -/
def paint (δ : w.slab.Qpkt) (x : TZYQ) :=
  window b i x.2 (ξ b i x + cre (δ 0 x))

theorem reg_paint (δ : w.slab.Qpkt) : RegularOn (paint b i δ) w.slab.qSlab.dom := by
  have hv : RegularOn (fun x : TZYQ => design b i x.2) w.slab.qSlab.dom :=
    (LayoutBounds.reg b i).comp (by fun_prop) (mapsTo_univ ..)
  have ha : RegularOn (ξ b i) w.slab.qSlab.dom :=
    .sub (by fun_prop) (.mul (by fun_prop) hv)
  exact regularOn_window b i (by fun_prop) (ha.add (δ 0).reg.cre)
    (fun _ hx => norm_of_mem_qBand hx.2)

theorem norm_paint (δ : w.slab.Qpkt) (x : TZYQ) :
    ‖paint b i δ x‖ ≤ 1 :=
  norm_window ..

theorem paint_slide (a : Basis w) (d) {x} (hx : x ∈ w.slab.qSlab.dom) :
    paint b i (d b i) x =
      window b i x.2 (Frame.z x + cre (a.slide d b i 0 x)) := by
  unfold paint
  cases hw : Challenge.goal with
  | narrow => rw [window_short _ _ hw, window_short _ _ hw]
  | wide =>
    rw [a.slide_apply _ _ _ hx, a.v_apply b i hx, origin, rest, ite_eq_left hw, ite_eq_left hw,
      ← map_mul, map_add, cre_ofReal, zero_sub, neg_mul, ← add_assoc, ← sub_eq_add_neg]
    rfl

theorem paint_path {δ : w.slab.Qpkt} (hδ : Price δ Clock.offset) {g : E → TZYQ}
    (hx : g u ∈ w.slab.qSlab.dom) (hg : PositiveOrderJetBound D g u (whenAt (g u)).dirQ)
    (hv : Challenge.goal = .wide →
      CJetOffset D (ξ b i ∘ g) u (max (run b i) ‖ξ b i (g u)‖)) :
    JetBound D (paint b i δ ∘ g) u ‖paint b i δ (g u)‖ := by
  unfold Function.comp paint
  cases hw : Challenge.goal with
  | narrow =>
    simp only [window_short b i hw]
    exact JetBound.const _
  | wide =>
    have hq := norm_of_mem_qBand hx.2
    have hj := ((hδ.jet hx 0).comp hg).cre.mono
      (le_trans (by cost_le) (one_run b i))
    refine window_path b i (q := fun e => (g e).2) hq ?_ ?_
    · exact (hg.snd.toOffset (by tfast) |>.mono (by tfast)).cjet hq.le
    · refine (((hv hw).cjet (le_max_right ..)).add hj).mono
        (max_le (max_le (le_max_left ..) ?_) (le_max_left ..))
      simpa only [add_sub_cancel_right] using um_sub
        (le_max_right _ ‖ξ b i (g u) + cre (δ 0 (g u))‖) (le_max_of_le_left hj.norm)

omit [Challenge] in
theorem ξ_offset {x : TZYQ} (hx : x.2 ∈ qBand.dom) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 < r) (hr' : r ≤ 1) {p : Set TZYQ} {q : Set 𝓡} {v : ℝ} (hv : 0 ≤ v)
    (hp : PositiveOrderJetBound p id x
      ((({d | ‖d‖ ≤ s} ×ˢ {d | ‖d‖ ≤ v}) ×ˢ q) ×ˢ {d | ‖d‖ ≤ r})) :
    CJetOffset p (ξ b i) x (max v (max (s * ‖P‖) (r * ‖P‖ * ‖x.1.1.1‖))) := by
  have ht := hp.fst.fst.fst.toOffset hs
  have hz := hp.fst.fst.snd.toOffset hv
  let c := Itin.cyl b i
  have hi := Chart.Path.v_gain c (hp.snd.toOffset hr.le) hx hr hr'
  have hN := c.speed _ hx
  have hi' := hi.mono (mul_le_mul_of_nonneg_left (max_le (by tfast) hN) hr.le)
  refine hz.sub ((ht.mul hi').mono (max_le_max ?_ (mul_comm ..).le))
  exact mul_le_mul_of_nonneg_left
    (max_le (mul_le_of_le_one_left (norm_nonneg _) hr') hN) hs

section Late
variable [Scope w] {δ : w.slab.Qpkt} {x : TZYQ}

theorem fits_paint (hδ : Price δ Clock.offset) :
    w.slab.qSlab.RealFits w.slab.qSlab.cap (paint b i δ) 1 := by
  refine .pack subset_rfl (reg_paint b i δ) fun x hx => ?_
  have hj := PositiveOrderJetBound.id (x := x) w.slab.qSlab.zero_mem_cap subset_rfl
  refine (paint_path b i hδ hx (hj.mono ((whenAt x).cap_dirQ w)) ?_).mono (norm_paint ..)
  intro hw
  have hr := CellCap.radius_pos (a := w.slab)
  have ht : ‖x.1.1.1‖ ≤ ‖w.hi - w.lo‖ := by
    refine (time_le hx.1.1.1).trans ?_
    rw [Extended.r hw]
    have h : x.1.1.1 ∈ w.tile.dom := hx.1.1.1
    rw [Scope.extended (w := w) hw] at h ⊢
    exact Extended.time_ok.bound _ h
  refine (ξ_offset b i hx.2 (by tfast) hr (CellCap.radius_le.trans (by tfast))
    (by tfast) hj).mono (le_max_of_le_left (le_trans ?_ (run_min b i)))
  refine max_le (by tfast) (max_le (by tfast) ?_)
  exact (mul_le_mul_of_nonneg_left ht (mul_nonneg hr.le (norm_nonneg _))).trans
    ((Scope.small (w := w)).trans (by tfast))

/-- Emission scale. -/
def Recent (c : Clock) := ‖c.scale‖ ≤ ‖Qcut‖

omit [Layout] [LayoutBounds] in
theorem Short.recent (hn : Challenge.goal = .narrow) (t) : Recent (tick t) := by
  rw [Short.tick_eq hn]
  unfold Recent
  tfast

omit [Layout] [LayoutBounds] in
theorem recent {t} (ht : t ∈ timeTile.dom) : Recent (tick t) := by
  cases hw : Challenge.goal with
  | narrow => exact Short.recent hw _
  | wide =>
    unfold Recent
    rw [Extended.raw hw]
    exact max_le ((Time.norm_le ht).trans (by tfast)) le_rfl

theorem paint_recent (hδ : Price δ Clock.offset) (hx : x ∈ w.slab.qSlab.dom)
    (hl : Recent (whenAt x)) :
    JetBound (whenAt x).dirQ (paint b i δ) x ‖paint b i δ x‖ := by
  have hj := PositiveOrderJetBound.id (x := x) (whenAt x).dirQ_zero subset_rfl
  refine paint_path b i hδ hx hj fun _ => ?_
  refine (ξ_offset b i hx.2 (by cost_le) (by tfast) (by tfast)
    (by cost_le) hj).mono (le_max_of_le_left (le_trans ?_ (run_min b i)))
  have ht : ‖x.1.1.1‖ ≤ (whenAt x).r := time_le hx.1.1.1
  cost_le [ht, hl]
end Late

theorem disc_paint [Scope w] {δ : 𝓡 → w.slab.Qpkt} (hδ : Disc δ)
    (h : ∀ t, ‖t‖ < 1 → Price (δ t) Clock.offset) :
    Disc (fun t => realPkt w.slab.qSlab (paint b i (δ t))) := by
  refine Pack.disc_iff.mpr fun j => ?_
  by_cases hj : j = 0
  · subst j
    refine TrigonometricField.disc_iff.mpr fun x hx => ?_
    have hd := TrigonometricField.disc_iff.mp (Pack.disc_iff.mp hδ 0) x hx
    have hp : Disc (fun t => paint b i (δ t) x) := by
      refine window_rig b i (norm_of_mem_qBand hx.2) (ξ b i x)
        ((Disc.const _).add (hd.map cre)) (fun t ht => ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact ((norm_cre_le _).trans ((h t ht).apply hx 0)).trans_lt (by cost_le)
    exact (hp.map (algebraMapCLM 𝓡 𝓒)).congr fun t ht => ((fits_paint b i (h t ht)).val hx).symm
  simp only [realPkt, Pack.single_of_ne hj]
  exact Disc.const _

/-! ## Amplitudes -/

variable [KPop] [DPop] [PadPop]

def amp (x : TZYQ) := amplitude b i x.1.2 x.2

section Amp
omit [Layout] [LayoutBounds]

omit [KPop] [DPop] [PadPop] in
theorem dust_nonneg : 0 ≤ dust := by
  unfold dust
  split
  · exact le_rfl
  · exact (cpowN_pos _).le

theorem amp_wide (hw : Challenge.goal = .wide) (x) :
    amp b i x = filmPop b i x.1.2 x.2 := by
  rw [amp, amplitude, dust, ite_eq_left hw, add_zero]

variable [FilmPopBounds]

theorem norm_amp (x) : ‖amp b i x‖ = max ‖filmPop b i x.1.2 x.2‖ ‖dust‖ :=
  norm_add_of_nonneg (FilmPopBounds.nonneg ..) dust_nonneg

variable {b i} in
theorem amp_cap {x : TZYQ} (hy : x.1.2 ∈ yBand.dom) :
    ‖amp b i x‖ ≤ ‖K‖⁻¹ ^ 2 := by
  rw [norm_amp]
  exact max_le (FilmPopBounds.norm_le b i hy _) (norm_dust.trans (by tfast))

theorem amp_le {x} (hy : x.1.2 ∈ yBand.dom) : ‖amp b i x‖ ≤ 1 :=
  (amp_cap hy).trans (by tfast)

theorem jet_amp {x} (hy : x.1.2 ∈ yBand.dom) :
    JetBound (whenAt x).dirQ (amp b i) x ‖amp b i x‖ := by
  rw [norm_amp]
  have hj := PositiveOrderJetBound.id (x := x) (whenAt x).dirQ_zero subset_rfl
  refine ((FilmPopBounds.cjet b i hy x.2).comp (f := fun z : TZYQ => (z.1.2, z.2))
    ((hj.fst.snd.prod hj.snd).mono ?_)).add (.const _)
  rintro ⟨y, q⟩ ⟨hy', hq⟩
  have hy' : ‖y‖ ≤ ‖P‖⁻¹ := hy'
  have hq : ‖q‖ ≤ ‖B‖⁻¹ := hq
  change ‖y‖ ≤ ‖shadeFloor‖ ∧ ‖q‖ * ‖K * C‖ ≤ 1
  exact ⟨hy'.trans (by tfast), by cost_le [hq]⟩

variable (w) in
theorem fits_amp : w.slab.qSlab.RealFits w.slab.qSlab.cap (amp b i) 1 :=
  .pack subset_rfl
    (((FilmPopBounds.reg b i).comp (f := fun z : TZYQ => (z.1.2, z.2))
      (by fun_prop) (mapsTo_univ ..)).add (.const _))
    (fun x hx => ((jet_amp b i hx.1.2).mono_set ((whenAt x).cap_dirQ w)).mono (amp_le b i hx.1.2))

end Amp

/-! ## Generating mask and mass -/

def mask (a : Basis w) (d : w.slab.Vol) : w.slab.Vol :=
  fun c j => (realPkt w.slab.qSlab (paint c j (d c j))) * (1 + dz (a.slide d c j))

def mass (a : Basis w) (d : w.slab.Vol) : w.slab.Vol :=
  fun c j => realPkt w.slab.qSlab (amp c j) * mask a d c j

section
variable [Scope w]

theorem disc_mass (a : Basis w) {d} (hd : Disc d)
    (h : ∀ t, ‖t‖ < 1 → Each (d t) Clock.offset) : Disc (fun t => mass a (d t)) := by
  refine Disc.pi₂ fun b i => (Disc.const _).mul ?_
  have hf := hd.apply₂ b i
  refine (disc_paint b i hf (fun t ht => h t ht b i)).mul ((Disc.const _).add ?_)
  exact ((Disc.const _).add hf).map (dz.restrictScalars 𝓡)

variable [FilmPopBounds]

theorem dyed (a : Basis w) {d} (hd : Each d Clock.offset) :
    Dyed (a.slide d) (mask a d) (mass a d) := by
  have hp b i := fits_paint b i (hd b i)
  have hs b i : Single (mask a d b i) :=
    (hp b i).single.mul (.add .one (a.price_dz_slide hd b i).single)
  have ha b i := fits_amp b i w
  refine ⟨hs, fun b i => (ha b i).single.mul (hs b i), ?_, ?_⟩
  · intro b i x hx
    rw [mask, (hp b i).sole.mul_apply]
    rw [Pack.add_apply, ← Pack.single_zero_one, Pack.single_self, TrigonometricField.mul_apply,
      TrigonometricField.add_apply, TrigonometricField.one_apply,
        (hp b i).val hx, paint_slide b i a d hx]
  · intro b i x hx
    rw [mass, (ha b i).sole.mul_apply, TrigonometricField.mul_apply, (ha b i).val hx]
    rfl

end

/-! ## A loaded lane and its estimates -/

structure Loaded (δ j h m : w.slab.Qpkt) : Prop where
  δ_price : Price δ Clock.offset
  j_price : Price j (fun _ => ‖P‖⁻¹ ^ 2)
  single_h : Single h
  single_m : Single m
  h_eq {x} : x ∈ w.slab.qSlab.dom →
    h 0 x = paint b i δ x * (1 + j 0 x)
  m_eq {x} : x ∈ w.slab.qSlab.dom →
    m 0 x = amp b i x * h 0 x

theorem Dyed.loaded {a : Basis w} {d h m} (hy : Dyed (a.slide d) h m)
    (hd : Each d Clock.offset) :
    Loaded b i (d b i) (dz (a.slide d b i)) (h b i) (m b i) :=
  ⟨hd b i, a.price_dz_slide hd b i, hy.single_mask b i, hy.single_m b i,
    fun hx => by rw [hy.mask_apply b i hx, paint_slide b i a d hx], hy.m_apply b i⟩

theorem Primed.loaded {a : Basis w} {d} (hd : Primed a d) :
    Loaded b i (d.del b i) (dz (d.shift b i)) (d.masked b i) (d.m b i) := by
  have hy := hd.dye
  rw [hd.shift_eq] at hy ⊢
  exact hy.loaded b i hd.offset

def wash (δ : w.slab.Qpkt) (x) := ‖amp b i x‖ * ‖paint b i δ x‖

theorem wash_le (δ : w.slab.Qpkt) (x) : wash b i δ x ≤ ‖amp b i x‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (norm_paint ..)

namespace Loaded

variable {b i} {δ j h m : w.slab.Qpkt} (s : Loaded b i δ j h m) {x : TZYQ}

include s

theorem δ_small (hx : x ∈ w.slab.qSlab.dom) : ‖cre (δ 0 x)‖ ≤ ‖P‖⁻¹ :=
  (norm_cre_le _).trans ((s.δ_price.apply hx 0).trans (by cost_le))

theorem j_jet (hx : x ∈ w.slab.qSlab.dom) :
    JetBound (whenAt x).dirQ (fun y => 1 + j 0 y) x 1 :=
  ((JetBound.const 1).add (s.j_price.jet hx 0)).mono (by rw [norm_one]; tfast)

theorem h_le (hx : x ∈ w.slab.qSlab.dom) : ‖h 0 x‖ ≤ ‖paint b i δ x‖ := by
  rw [s.h_eq hx, norm_mul, norm_algebraMap']
  exact mul_le_of_le_one_right (norm_nonneg _) (s.j_jet hx).norm

theorem m_le (hx : x ∈ w.slab.qSlab.dom) : ‖m 0 x‖ ≤ wash b i δ x := by
  rw [s.m_eq hx, norm_mul, norm_algebraMap']
  exact mul_le_mul_of_nonneg_left (s.h_le hx) (norm_nonneg _)

theorem h_recent [Scope w] (hx : x ∈ w.slab.qSlab.dom) (hl : Recent (whenAt x)) :
    JetBound (whenAt x).dirQ (h 0) x ‖paint b i δ x‖ :=
  (((paint_recent b i s.δ_price hx hl).ofReal.mul (s.j_jet hx)).mono (mul_one _).le).congr
    (eventually_of_mem (w.slab.qSlab.isOpen.mem_nhds hx) fun _ => s.h_eq)

variable [FilmPopBounds]

theorem m_recent [Scope w] (hx : x ∈ w.slab.qSlab.dom) (hl : Recent (whenAt x)) :
    JetBound (whenAt x).dirQ (m 0) x (wash b i δ x) :=
  ((jet_amp b i hx.1.2).ofReal.mul (s.h_recent hx hl)).congr
    (eventually_of_mem (w.slab.qSlab.isOpen.mem_nhds hx) fun _ => s.m_eq)

end Loaded

section Stripe

omit [KPop] [DPop] [PadPop] [Challenge]

theorem width_eq (x) :
    chart.width (Itin.cyl b i) x = max (run b i) ‖ξ b i x‖ := by
  unfold Chart.width
  have hl : chart.length (Itin.cyl b i) = run b i := by
    simp only [Chart.length, chart, Itin.cyl_μ, Itin.slope, run]
    split
    · rw [ite_eq_right (by tfast : ‖P‖ ≠ 1)]
    · rw [norm_one, ite_eq_left rfl, max_eq_right (by tfast)]
  rw [hl]
  simp [Chart.bar, chart, ξ]

theorem not_hot (x) : ¬ chart.Hot (Itin.cyl b i) x := by simp [Chart.Hot, chart]

end Stripe

variable {b i} [FilmPopBounds]

theorem stripe (hw : Challenge.goal = .wide) {x} (ha : amp b i x ≠ 0) :
    x.2 ∈ (Itin.cyl b i).stripe := by
  rw [amp_wide _ _ hw] at ha
  exact ⟨FilmPopBounds.sites ha,
    Icc_subset_Icc (by norm_num) (by norm_num) (FilmPopBounds.support ha)⟩

/-- Nominal estimate on the trial mass: it is seen on the memory probes,
with relative cost (window times amplitude). -/
theorem Loaded.mem {δ j h m : w.slab.Qpkt} (s : Loaded b i δ j h m)
    (hw : Challenge.goal = .wide) {x} (hx : x ∈ w.slab.qSlab.dom) :
    Pays (chart.key (Itin.cyl b i) x) m (wash b i δ x) := by
  rw [s.single_m.sole.single]
  refine Pays.single_zero hx (.of_probe ((m 0).jet hx).reg ?_)
  intro E _ _ _ _ _ _ D g u hD hg
  obtain rfl : g u = x := hg.hit
  have hm : PositiveOrderJetBound D g u (whenAt (g u)).dirQ :=
    (Extended.dirQ hw _).symm ▸ hg.map
  have haj := ((jet_amp b i hx.1.2).comp hm).ofReal
  have he := hg.tendsto.eventually (eventually_mem_set.mpr (w.slab.qSlab.isOpen.mem_nhds hx))
  by_cases ha : amp b i (g u) = 0
  · rw [ha, norm_zero] at haj
    rw [wash, ha, norm_zero, zero_mul]
    refine (Asymptotic.CJet.mul_left_flat haj (((h 0).jet hx).reg.comp hg.reg)).congr ?_
    filter_upwards [he] with _ hz using (s.m_eq hz).trans (mul_comm ..)
  have hc := hg.cool (stripe hw ha) (not_hot b i _)
  have hp := paint_path b i s.δ_price hx hm fun _ =>
    hc.mono ((div_le_self (chart.width_pos _ _).le chart.B_one).trans_eq (width_eq b i _))
  have hh := hp.ofReal.mul ((s.j_jet hx).comp hm)
  rw [mul_one] at hh
  refine (haj.mul hh).congr ?_
  filter_upwards [he] with v hv
  rw [s.m_eq hv, s.h_eq hv, Function.comp_apply]

end

/-! ## Concentration of the moments -/

private theorem shortBudget {k : Band} {l r} (hl : l ∈ k.dom) (hr : r ∈ k.dom)
    {n} (hn : 0 ≤ n) : Budget l r (fun _ => n) n :=
  (Budget.const l r hn).mono
    (mul_le_of_le_one_left hn (k.diam hl hr))

variable [Challenge] {w : Span} [CellCap w.slab] {b : Block} {i : Strip}

/-- Thickness gain for testing one strip. -/
def thickness (b : Block) (i : Strip) := if banked b i then thin else fastMass

def gain (b : Block) (i : Strip) (c : Clock) := c.disperse * thickness b i

omit [Challenge] in
theorem gain_nonneg (b i c) : 0 ≤ gain b i c := by
  unfold gain thickness
  split <;> cost_le

section Support

variable [KPop] [DPop] [PadPop] [FilmPopBounds]

theorem amp_fast [PadPopBounds] (h : ¬ banked b i) {x : TZYQ}
    (hy : x.1.2 ∈ yBand.dom) : ‖amp b i x‖ ≤ fastMass := by
  rw [norm_amp]
  refine max_le ?_ (norm_dust.trans (by tfast))
  by_cases hn : filmPop b i x.1.2 x.2 = 0
  · rw [hn, norm_zero]; tfast
  obtain ⟨_, rfl⟩ := padded_iff.mp ((FilmPopBounds.sites hn).resolve_left h)
  exact (PadPopBounds.padPop_le b hy _).trans (by tfast)

private theorem budget_amp [BankPopBounds] [PadPopBounds] {x : TZY}
    (hy : x.2 ∈ yBand.dom) {l r} (hl : l ∈ qBand.dom) (hr : r ∈ qBand.dom) :
    Budget l r (fun q => ‖amp b i (x, q)‖) (thickness b i) := by
  unfold thickness
  split
  · rename_i hb
    obtain rfl : i = .rc := (banked_iff.mp hb).2
    have hh := BankPopBounds.is_bankPop b
    have hb : Budget l r (fun q => ‖bankPop b q‖) ‖hM‖ :=
      ⟨_, hh.reg.ni.mono (subset_univ _), fun q _ => ⟨hh.nonneg q, le_rfl⟩,
        hh.intervalIntegral_le l r⟩
    exact ((hb.max (shortBudget hl hr (norm_nonneg dust))).mono
      (max_le (by tfast) (norm_dust.trans (by tfast)))).of_le fun _ _ => (norm_amp ..).le
  · rename_i hb
    exact (shortBudget hl hr (by tfast)).of_le fun _ _ => amp_fast hb hy

variable [Layout] [LayoutBounds] {δ j h m : w.slab.Qpkt}

omit [FilmPopBounds] in
theorem wash_ne {x} (ha : wash b i δ x ≠ 0) :
    amp b i x ≠ 0 ∧ paint b i δ x ≠ 0 := by
  simpa [wash] using mul_ne_zero_iff.mp ha

namespace Loaded

variable (s : Loaded b i δ j h m) (hw : Challenge.goal = .wide) {x : TZYQ}

include s hw

omit hw [FilmPopBounds] in
private theorem undo (hx : x ∈ w.slab.qSlab.dom)
    {R : ℝ} (hR : ‖P‖⁻¹ ≤ R) (he : ‖ξ b i x + cre (δ 0 x)‖ ≤ R) :
    ‖ξ b i x‖ ≤ R := by
  simpa using um_sub he ((s.δ_small hx).trans hR)

theorem lands (hx : x ∈ w.slab.qSlab.dom) (ha : wash b i δ x ≠ 0) :
    (banked b i ∧ ‖ξ b i x‖ ≤ ‖L0‖) ∨ (padded b i ∧ ‖ξ b i x‖ ≤ ‖P‖ * ‖s1‖) := by
  obtain ⟨ha, hp⟩ := wash_ne ha
  rcases window_lands hw (stripe hw ha).1 (norm_of_mem_qBand hx.2) hp with h | h
  · exact .inl ⟨h.1, s.undo hx (by tfast) h.2⟩
  · exact .inr ⟨h.1, s.undo hx (by tfast) h.2⟩

private theorem focus (hx : x ∈ w.slab.qSlab.dom) (ha : wash b i δ x ≠ 0)
    (ht : 0 < ‖x.1.1.1‖) :
    ‖x.2 - x.1.1.2 / (x.1.1.1 * Itin.slope b i)‖ ≤ ‖L0‖ / ‖x.1.1.1‖ := by
  have hz : ‖ξ b i x‖ ≤ ‖L0‖ := (s.lands hw hx ha).elim And.right
    (fun h => h.2.trans (by tfast))
  have hs := stripe hw (wash_ne ha).1
  have hm : 1 ≤ ‖Itin.slope b i‖ := by unfold Itin.slope; split <;> tfast
  have hn := mul_ne_zero (norm_pos_iff.mp ht)
    (norm_pos_iff.mp (zero_lt_one.trans_le hm))
  rw [ξ, Atlas.A, Itin.cyl_v, Itin.design_eq b i hs, ← mul_assoc] at hz
  rw [norm_sub_rev, div_sub' hn, norm_div, norm_mul]
  exact div_le_div₀ (norm_nonneg _) hz ht (le_mul_of_one_le_right ht.le hm)

omit hw

theorem budget [BankPopBounds] [PadPopBounds] {x : TZY} (hx : x ∈ w.slab.ySlab.dom)
    {l r} (hl : l ∈ qBand.dom) (hr : r ∈ qBand.dom) :
    Budget l r (fun q => wash b i δ (x, q)) (gain b i (tick x.1.1)) := by
  rcases le_or_gt ‖(tick x.1.1).scale‖ (‖L0‖ ^ 2) with he | he
  · have h : (tick x.1.1).disperse = 1 := min_eq_left (by cost_le [he])
    rw [gain, h, one_mul]
    exact (budget_amp hx.2 hl hr).of_le fun _ _ => wash_le ..
  have hw : Challenge.goal = .wide := by
    cases hv : Challenge.goal with
    | narrow =>
      rw [Short.tick_eq hv] at he
      exact (he.not_ge (by tfast)).elim
    | wide => rfl
  have hv : ‖(tick x.1.1).scale‖ = ‖x.1.1‖ := by
    rw [Extended.raw hw] at he ⊢
    change ‖L0‖ ^ 2 < max ‖x.1.1‖ ‖Qcut‖ at he
    change max ‖x.1.1‖ ‖Qcut‖ = _
    exact max_eq_left (by cost_le [he])
  have ht : 0 < ‖x.1.1‖ := (lt_trans (by tfast) he).trans_le hv.le
  refine Budget.decay (x.1.2 / (x.1.1 * Itin.slope b i)) (‖L0‖ / ‖x.1.1‖)
    (div_pos (by tfast) ht) (gain_nonneg ..) ?_
  intro q hq
  by_cases ha : wash b i δ (x, q) = 0
  · rw [ha, mul_zero]; exact gain_nonneg ..
  have hq' := qBand.ordConnected.uIcc_subset hl hr hq
  rw [max_eq_left (s.focus hw (x := (x, q)) ⟨hx, hq'⟩ ha ht)]
  have hm := (wash_le b i δ (x, q)).trans (amp_le b i hx.2)
  refine (mul_le_of_le_one_right (by positivity) hm).trans ?_
  rw [← hv]
  unfold gain thickness
  split <;> cost_le [he]

end Loaded

omit [Layout] [LayoutBounds] in
private theorem partial_fee [PadPopBounds] (hn : Challenge.goal = .narrow)
    {x} (hy : x.1.2 ∈ yBand.dom) :
    ‖B‖⁻¹ * ‖amp b i x‖ ≤ gain b i (tick x.1.1.1) := by
  rw [Short.tick_eq hn]
  unfold gain thickness
  split
  · cost_le [amp_cap (b := b) (i := i) hy]
  · rename_i hb
    cost_le [amp_fast hb hy]

end Support

/-! ## Strip primitive -/

variable {p q : Clock → ℝ}

structure PerStrip (g : w.slab.Qpkt) (p : Clock → ℝ) : Prop where
  full : Price (intQ g) p
  part : Challenge.goal = .narrow → ∀ i, Price (priQ i g) p

theorem PerStrip.mono {g : w.slab.Qpkt} (h : PerStrip g p) (hl : ∀ c, p c ≤ q c) :
    PerStrip g q :=
  ⟨h.full.mono hl, fun hn i => (h.part hn i).mono hl⟩

namespace Loaded

variable [KPop] [DPop] [PadPop] [FilmPopBounds] [Layout] [LayoutBounds] [Scope w]
  {δ j h m : w.slab.Qpkt} (s : Loaded b i δ j h m)

include s

private theorem plain (hn : Challenge.goal = .narrow) {x} (hx : x ∈ w.slab.qSlab.dom) :
    Pays (key x) m (wash b i δ x) := by
  rw [s.single_m.sole.single]
  exact Pays.single_zero hx (.box (s.m_recent hx (Short.recent hn _)))

variable [BankPopBounds] [PadPopBounds]

theorem perStrip (theory : Challenge.goal = .wide → Theory)
    {f : w.slab.Qpkt} (hf : Price f p) (hp : ∀ c, 0 ≤ p c) :
    PerStrip (m * f) (fun c => gain b i c * p c) := by
  have hg := s.single_m.mul hf.single
  let r := ‖B‖⁻¹
  have hr : 0 ≤ r := by tfast
  have local_fee (hn : Challenge.goal = .narrow) (x : TZY) (hx : x ∈ w.slab.ySlab.dom)
      (q) (hq : q ∈ qBand.dom) :
      Pays (key (x, q)) (m * f) (wash b i δ (x, q) * p (tick x.1.1)) := by
    have hu : (x, q) ∈ w.slab.qSlab.dom := ⟨hx, hq⟩
    have h := (s.plain hn hu).mul (hf.pays hu)
    exact h
  constructor
  · refine ⟨vert_intQ.preservesSingle hg, fun {x} hx => ?_⟩
    have hb := (s.budget hx qBand.lo_mem qBand.hi_mem).mul_const (hp (tick x.1.1))
    cases hw : Challenge.goal with
    | narrow =>
      exact Pays.intQ_box (tick x.1.1).dirY_zero hr (local_fee hw x hx) hb
    | wide =>
      have := theory hw
      have hc : chart.TimeOK w := by
        rw [Scope.extended (w := w) hw]
        exact Extended.time_ok
      rw [Extended.keyY_eq hw]
      refine Pays.intQ_budget (a := Itin.cyl b i) (hc.good _ hx.1.1) ?_ hb
      intro q hq
      have hu : (x, q) ∈ w.slab.qSlab.dom := ⟨hx, hq⟩
      have he := hf.pays hu
      rw [Extended.keyQ_eq hw] at he
      exact (s.mem hw hu).mul (he.to_mem _)
  · intro hn k
    refine ⟨(vert_priQ k).preservesSingle hg, ?_⟩
    rintro ⟨x, q⟩ ⟨hx, hq⟩
    have hz := (tick x.1.1).dirY_zero
    have he : r * (wash b i δ (x, q) * p (tick x.1.1)) ≤
        gain b i (tick x.1.1) * p (tick x.1.1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (wash_le ..) hr).trans (partial_fee hn hx.2)) (hp _)
    rw [priQ]
    split
    · exact (Pays.hiQ_box hz hr (local_fee hn x hx) hq
        ((s.budget hx hq qBand.hi_mem).mul_const (hp _))).mono (max_le le_rfl he)
    · exact (Pays.loQ_box hz hr (local_fee hn x hx) hq
        ((s.budget hx qBand.lo_mem hq).mul_const (hp _))).mono (max_le le_rfl he)

end Loaded

/-! ## Assembly through layers -/

theorem strip_full {g : Strip → w.slab.Qpkt} (hp : ∀ c, 0 ≤ p c)
    (hg : ∀ i, PerStrip (g i) p) : Price (totalQ g) p := by
  rw [totalQ_apply]
  exact Price.sum (fun _ _ => hp _) (fun i _ => (hg i).full)

theorem strip_start (hn : Challenge.goal = .narrow) {g : Strip → w.slab.Qpkt}
    (hp : ∀ c, 0 ≤ p c) (hg : ∀ i, PerStrip (g i) p) (i) :
    Price (startQ i g) p := by
  rw [startQ_apply]
  refine Price.add_same (Price.liftQ ?_) ((hg i).part hn i)
  exact Price.sum (fun _ _ => hp _) (fun j _ => (hg j).full)

namespace Price

omit [CellCap w.slab]

variable {g : w.slab.Ypk}

theorem intY (hg : Price g p) (b) : Price (intY b g) p := by
  refine ⟨(vert_intY b).preservesSingle hg.single, fun {x} hx => ?_⟩
  have h (y) (hy : y ∈ yBand.dom) := hg.pays (x := (x, y)) ⟨hx, hy⟩
  exact Pays.intY_box (tick x.1).dir_zero (show 0 ≤ ‖P‖⁻¹ by tfast) h b
    (shortBudget zero_mem_yBand b.len_mem (h _ b.len_mem).nonneg)

theorem priY (hg : Price g p) : Price (priY g) p := by
  refine ⟨vert_priY.preservesSingle hg.single, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have h (y) (hy : y ∈ yBand.dom) := hg.pays (x := (x, y)) ⟨hx, hy⟩
  have hn := (h y hy).nonneg
  exact (Pays.priY_box (tick x.1).dir_zero (show 0 ≤ ‖P‖⁻¹ by tfast) h hy
    (shortBudget zero_mem_yBand hy hn)).mono
      (max_le le_rfl (mul_le_of_le_one_left hn (by tfast)))

theorem lowY (hg : Price g p) (b) : Price (lowY b g) p := by
  rw [lowY_apply]
  split
  · exact zero.mono_at fun _ hx => hg.nonneg hx
  · exact hg.priY

theorem em_sub (hg : Price g p) :
    Price (emY g - g) (fun c => ‖eta‖ / yBand.radius * p c) :=
  ⟨(vert_emY.preservesSingle hg.single).sub hg.single, fun {x} hx =>
    Pays.emY_sub_box (fun y hy => hg.pays (x := (x.1, y)) ⟨hx.1, hy⟩)
      (Clock.dirY_zero _) hx.2⟩

theorem em (hg : Price g p) : Price (emY g) p := by
  rw [← sub_add_cancel (emY g) g]
  exact (hg.em_sub.mono_at fun _ hx =>
    mul_le_of_le_one_left (hg.nonneg hx) (by tfast)).add_same hg

end Price

omit [CellCap w.slab] in
theorem full {g : Block → w.slab.Ypk} (hp : ∀ c, 0 ≤ p c) (hg : ∀ b, Price (g b) p) :
    Price (totalY g) p := by
  rw [totalY_apply]
  exact Price.sum (fun _ _ => hp _) (fun b _ => (hg b).intY b)

omit [CellCap w.slab] in
theorem prefixY {g : Block → w.slab.Ypk} (hp : ∀ c, 0 ≤ p c) (hg : ∀ b, Price (g b) p)
    (b) : Price (startY b g) p := by
  rw [startY_apply]
  refine Price.add_same (Price.liftY ?_) ((hg b).lowY b)
  exact Price.sum (fun _ _ => hp _) (fun b _ => (hg b).intY b)

def sectionMass (g : w.slab.Vol) :=
  if Challenge.goal = .wide then cells g else effV g

def fragment (g : w.slab.Vol) (b i) :=
  if Challenge.goal = .wide then 0 else startQ (a := w.slab) i (g b)

theorem total_eq (g : w.slab.Vol) : total g = totalY (sectionMass g) := by
  cases h : Challenge.goal with
  | narrow =>
    rw [sectionMass, ite_eq_right (by rw [h]; decide), total_narrow h, totalV_apply]
  | wide =>
    rw [sectionMass, ite_eq_left h, total_wide h]

theorem column_eq (g : w.slab.Vol) (b i) : column g b i =
    liftQ (a := w.slab) (startY (a := w.slab) b (sectionMass g)) + eta • fragment g b i := by
  rw [sectionMass, fragment]
  cases h : Challenge.goal with
  | narrow =>
    rw [column_narrow h, mount_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
  | wide =>
    rw [column_wide h, continuum_apply, ite_eq_left rfl, ite_eq_left rfl, smul_zero, add_zero]

theorem sectionMass_eq (g : w.slab.Vol) (b) : sectionMass g b =
    if Challenge.goal = .wide then cells g b else emY (cells g b) := by
  unfold sectionMass
  split
  · rfl
  · rw [effV_apply, effY_apply, cells_apply]

structure Stack (g : w.slab.Vol) (p : Clock → ℝ) : Prop where
  nonneg (c) : 0 ≤ p c
  perStrip (b : Block) (i : Strip) : PerStrip (g b i) p

namespace Stack

variable {g : w.slab.Vol} (h : Stack g p)

include h

theorem cells (b) : Price (cells g b) p := by
  rw [cells_apply]
  exact strip_full h.nonneg (h.perStrip b)

theorem sectionMass (b) : Price (sectionMass g b) p := by
  rw [sectionMass_eq]
  split
  · exact h.cells b
  · exact (h.cells b).em

theorem fragment (b i) : Price (fragment g b i) p := by
  unfold Forge.fragment
  cases hw : Challenge.goal with
  | narrow =>
    rw [ite_eq_right (by decide)]
    exact strip_start hw h.nonneg (h.perStrip b) i
  | wide =>
    rw [ite_eq_left rfl]
    exact Price.zero.mono h.nonneg

theorem load : Load g p where
  all := by
    rw [total_eq]
    exact full h.nonneg h.sectionMass
  col b i := by
    rw [column_eq]
    exact (prefixY (g := Forge.sectionMass g) h.nonneg h.sectionMass b).liftQ.add_same
      (((h.fragment b i).smul eta).mono fun c => mul_le_of_le_one_left (h.nonneg c) (by tfast))

end Stack

variable [Layout] [LayoutBounds] [KPop] [DPop] [PadPop]
  [BankPopBounds] [PadPopBounds] [FilmPopBounds] [Scope w]

theorem stack (theory : Challenge.goal = .wide → Theory) {δ j h m : w.slab.Vol}
    (s : ∀ b i, Loaded b i (δ b i) (j b i) (h b i) (m b i))
    (hp : ∀ c, 0 ≤ p c) (hq : ∀ c, 0 ≤ q c) {f : w.slab.Vol}
    (hf : ∀ b i, banked b i → Price (f b i) p) (hall : Each f q) :
    Stack (m * f) (loadFee p q) where
  nonneg c := mul_nonneg (by cost_le)
    (le_max_of_le_left (mul_nonneg (by tfast) (hp c)))
  perStrip b i := by
    by_cases hb : banked b i
    · refine ((s b i).perStrip theory (hf b i hb) hp).mono fun c => ?_
      rw [gain, thickness, ite_eq_left hb, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_left ..) (by cost_le)
    · refine ((s b i).perStrip theory (hall b i) hq).mono fun c => ?_
      rw [gain, thickness, ite_eq_right hb, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) (by cost_le)

theorem dye (theory : Challenge.goal = .wide → Theory) (a : Basis w) :
    Nonempty (Dye a) :=
  ⟨⟨mask a, mass a, dyed a, disc_mass a, by
    intro d hd p q hp hq f hf hall
    exact (stack theory (fun b i => (dyed a hd).loaded b i hd) hp hq hf hall).load⟩⟩

theorem Primed.stack (theory : Challenge.goal = .wide → Theory)
    {a : Basis w} {d} (hd : Primed a d) : Stack d.m (fun _ => 1) where
  nonneg _ := zero_le_one
  perStrip b i := by
    rw [← mul_one (d.m b i)]
    refine ((hd.loaded b i).perStrip theory Price.one (fun _ => zero_le_one)).mono fun c => ?_
    unfold gain thickness
    split <;> cost_le

end HarmonicTransfer.AxisymmetricTransport.Forge

end

end OAI.MathematicalPhysics.NavierStokes
