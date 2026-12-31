module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SyncJoin
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbol
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LaneTrack
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Probe
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Cutting over to emission

Paper II §A16. Around the seam to emission, Pre fields obey Memory
bounds. The tiny seam correction consists simply of the Pre correction
cut off in time. We verify that cutting preserves these bounds in the
emission slab, including that the **tile caps** for this new slab work.

We use a smooth time cut, equal to one on Early times and vanishing a
little before Pre's right endpoint. So at Early times in the emitting
slab all derivatives match exactly. No internalization of predicates
like Early is needed.

Then we meet the compact-speed phase calculus. On the cylinder at
emission times, Memory implies

* for sheet fields (or strips with no heat), the wide macro bounds;
* for strips that may heat, compact-speed bounds.

We carry the startup weights along as well. For the rate tests where
there is heat we speed up the axial probe as necessary and pay in
the free-phase gauge. We get the joint radial test because the
memory phase does **not** change on that probe.

Thus we obtain exactly the membership in the classes needed later
for the evolution. See Marked.track (strips) and Marked.sheet.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.ContinuationToEmission.Border

open Analysis.AsymptoticField Set Filter Topology Memory Packet
open FocusingFixedPoint (win chart memBox)
open scoped FastPack

variable [Scale]

abbrev early : Set 𝓡 := {t | Early t}
def endTime := FocusingFixedPoint.stop - emissionTimescale / 4
abbrev late : Set 𝓡 := Ioi endTime

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {a b : Tile X}

/-- Uniform memory bound on a real (star-symmetric) packet. -/
structure Marked (k : X → Key X) (p : Packet a) (m : ℝ) : Prop where
  real : star p = p
  pays : ∀ x ∈ a.dom, Pays (k x) p m

variable {k : X → Key X} {p q : Packet a} {m n : ℝ}

theorem Marked.nonneg (h : Marked k p m) : 0 ≤ m := by
  obtain ⟨x, hx⟩ := a.nonempty
  exact (h.pays x hx).nonneg

theorem Marked.mul (hp : Marked k p m) (hq : Marked k q n) : Marked k (p * q) (m * n) :=
  ⟨by rw [star_mul, hp.real, hq.real, mul_comm],
    fun x hx => (hp.pays x hx).mul (hq.pays x hx)⟩

variable [Frame X]

private theorem sync_pays {r : Packet b} {s : Set 𝓡} (hs : IsOpen s)
    (h : Sync s p r) {k : Key X} (hp : Pays k p m)
    (hx : k.x ∈ b.dom) (ht : Frame.t k.x ∈ s) : Pays k r m :=
  ⟨hx, fun i => Key.Sees.congr (hp.sees i) <| EventuallyEq.rfl.mul
    ((h i).eventuallyEq hs hp.mem hx ht).symm⟩

/-- Cutoff for joining tiles. -/
structure Cut (a b : Tile X) where
  edge : Packet a
  first : Sync early edge (1 : Packet a)
  last : Sync late edge (0 : Packet a)
  join : TimeJoin a b b univ late

namespace Cut

/-- Cut the input over to emission. -/
def clip (c : Cut a b) (p : Packet a) : Packet b :=
  c.join.packet (c.edge * p) 0

/-- Certificate the cutoff is adapted to the rates and the target cap. -/
structure Fits (c : Cut a b) (k : X → Key X) : Prop where
  center (x) : (k x).x = x
  edge : Marked k c.edge 1
  cap {p : Packet a} {m : ℝ} : Marked k p m → ∀ i, TimeJoin.Admits b univ (p i)

namespace Fits

variable {c : Cut a b} (h : c.Fits k)
include h

theorem taper (hp : Marked k p m) : Marked k (c.edge * p) m := by
  simpa using h.edge.mul hp

theorem extension (hp : Marked k p m) : c.join.MatchPkt (c.edge * p) 0 (c.clip p) := by
  refine c.join.match_packet ?_ (h.cap (h.taper hp)) (fun _ => .of_subset Subset.rfl)
  have h₀ := c.last.mul (Sync.refl (f := p))
  rw [zero_mul] at h₀
  exact (h₀.left Sync.zero).mono inter_subset_right

theorem sync (hp : Marked k p m) : Sync early p (c.clip p) := by
  have he := c.first.mul (Sync.refl (f := p))
  rw [one_mul] at he
  exact he.symm.left ((h.extension hp).1.mono (subset_univ _))

theorem marked (hp : Marked k p m) : Marked k (c.clip p) m := by
  have hm := h.taper hp
  have e := h.extension hp
  constructor
  · exact c.join.eq_pkt hm.real (star_zero _) ⟨e.1.star, e.2.star⟩ e
  · intro x hx
    have mem : (k x).x ∈ b.dom := by rwa [h.center]
    rcases c.join.cover hx with he | he
    · exact sync_pays c.join.left e.1 (hm.pays _ he.1) mem trivial
    · exact sync_pays c.join.right e.2 ((Pays.zero mem).mono hp.nonneg) mem
        (by rw [h.center]; exact he.2)

theorem disc {p : 𝓡 → Packet a} (dp : Disc p) (hp : ∀ z, ‖z‖ < 1 → Marked k (p z) m) :
    Disc (fun z => c.clip (p z)) :=
  c.join.disc_pkt ((Disc.const c.edge).mul dp) (Disc.const _)
    (fun z hz => h.extension (hp z hz))

end Fits
end Cut
end

/-! ## The cut -/

open ThroughLayer in
theorem sheet_join : TimeJoin win.slab slab slab univ late where
  left := isOpen_univ
  right := isOpen_Ioi
  ni := NearlyInternalOn.id.fst
  split := by
    refine ⟨endTime, FocusingFixedPoint.stop, sub_lt_self _ (div_pos (cpowN_pos _) (by norm_num)), ?_,
      fun _ hx ht => ⟨hx, ht⟩⟩
    intro x hx ht
    refine ⟨⟨?_, trivial⟩, trivial⟩
    by_cases he : Early x.1
    · exact Segment.mem_pre (Segment.last_sub_full hx.1) he
    · exact win.sub ⟨pre_start_le_time_start.trans
        (le_of_not_gt fun h => he (early_start.mono h.le)), ht.le⟩

/-- Seam switch. -/
def switch (t : 𝓡) := 1 - Time.step endTime t

theorem switch_one (t) (ht : Early t) : switch t = 1 := by
  rw [switch, Time.step_zero _, sub_zero]
  have shift {t} (h : Early t) : Early (t + emissionTimescale / 4) :=
    h.shift_le (by rw [add_sub_cancel_left]; exact div_le_self (cpowN_pos _).le (by norm_num))
  rw [endTime, FocusingFixedPoint.stop, mul_comm emissionTimescale,
    le_sub_iff_add_le, le_sub_iff_add_le]
  exact ((shift (shift ht)).lt 10).le

theorem switch_zero (t) (ht : t ∈ late) : switch t = 0 := by
  rw [switch, Time.step_one (le_of_lt ht), sub_self]

open ThroughLayer in
theorem profile : FocusingFixedPoint.Profile switch (fun _ => 1) where
  reg := (RegularOn.const _).sub ((Time.regular_step _).mono (subset_univ _))
  bounded := ⟨_, fun _ _ => le_rfl⟩
  jet t ht := by
    by_cases h : Early t
    · have he : switch =ᶠ[𝓝 t] fun _ => 1 :=
        Eventually.mono (isOpen_early.mem_nhds h) switch_one
      exact ((JetBound.const _).mono norm_one.le).congr he
    · have le := Time.norm_le (Segment.mem_last (s := .pre) ht h)
      exact (((JetBound.const _).sub (Time.jet_step _ _)).mono
        (max_le norm_one.le le_rfl)).mono_set (fun _ hx => le_trans hx le)

def sheet : Cut win.slab slab where
  edge := FocusingFixedPoint.clock switch
  join := sheet_join
  first := profile.one switch_one
  last := profile.zero switch_zero

theorem sheet_fits : sheet.Fits chart.box where
  center _ := rfl
  edge := ⟨profile.real, fun _ => profile.pays⟩
  cap _ _ := TimeJoin.Admits.of_subset Subset.rfl

def lane : Cut win.slab.qSlab qSlab where
  edge := liftQ (liftY sheet.edge)
  join := (sheet_join.prod yBand.tile).prod_of_subset Subset.rfl Subset.rfl
  first := by
    have h := sheet.first.liftY.liftQ
    rwa [liftY_one, liftQ_one] at h
  last := by simpa only [map_zero] using sheet.last.liftY.liftQ

private theorem lane_real : star lane.edge = lane.edge := by
  change star (liftQ (liftY sheet.edge)) = liftQ (liftY sheet.edge)
  rw [← vert_liftQ.star, ← vert_liftY.star, sheet_fits.edge.real]

theorem S_time {t} (ht : t ∈ timeTile.dom) : chart.S t = ‖emissionTimescale‖ :=
  max_eq_right (Time.norm_le ht)

attribute [local instance] Memory.differential

private theorem lane_cap {m : ℝ} {p : win.slab.Qpkt} {a : Atlas}
    (h : Marked (chart.key a) p m) (j : Label) :
    TimeJoin.Admits qSlab univ (p j) := by
  refine ⟨m, fun x hx hx' _ => ?_⟩
  have paid := h.pays _ hx'
  have cap : yBand.radius * ‖P‖ * chart.S x.1.1.1 ≤ ‖K‖⁻¹ := by
    rw [S_time hx.1.1.1]
    change Real.exp (-1e26) * ‖P‖ * ‖emissionTimescale‖ ≤ _
    tfast
  exact ((paid.sees j).cjet_cap hx'.2 yBand.radius_pos.le cap).mono
    (mul_le_of_le_one_right h.nonneg (LWeight.le _ _))

theorem lane_fits (a : Atlas) : lane.Fits (chart.key a) where
  center _ := rfl
  edge := ⟨lane_real, fun _ hx =>
    (((sheet_fits.edge.pays _ hx.1.1).liftY hx.1.2).liftQ hx.2).to_mem a⟩
  cap := lane_cap

/-! ## Geometry at emission

We use this also beyond the seam. Having `‖t‖ ≤ ‖T‖` is crucial:
ordinary box probes suffice at *all* cool points, even in a stripe.
And hot points can only occur with `‖z‖ ≤ ‖T‖`.
-/

theorem height {x} (hx : x ∈ slab.dom) : chart.Z x = max ‖emissionTimescale‖ (min ‖P‖ ‖x.2‖) := by
  rw [FocusingFixedPoint.chart_Z, S_time hx.1]

theorem branch (a : Atlas) (x) : chart.branch a x = chart.b a := by
  funext z
  rw [FocusingFixedPoint.chart_branch, FocusingFixedPoint.chart_b]

theorem plain {x} {a : Atlas} {f : Qpkt} {m}
    (h : Pays (chart.key a x) f m)
    (hc : ¬ chart.Hot a x) : Pays (chart.boxQ x) f m := by
  have hx : x ∈ qSlab.dom := h.mem
  exact h.exterior (fun _ => ⟨hc, by rw [S_time hx.1.1.1]; exact chart.le_width a x⟩)

theorem hot_small {a : Atlas} {x} (hx : x ∈ qSlab.dom) (h : chart.Hot a x) :
    ‖Frame.z x‖ ≤ ‖emissionTimescale‖ := by
  change ‖x.1.1.2‖ ≤ _
  simpa only [FocusingFixedPoint.chart_bar, S_time hx.1.1.1] using h.bar_z

/-! ## Plain probes give wide macro bounds -/

open Width HarmonicTransfer.Frame

attribute [-simp] norm_cpowN

theorem time_cost {a} (ha : a ∈ timeTile.dom) : chart.τ a ≤ ‖Om‖ := by
  rw [Chart.τ, S_time ha]
  change ‖B‖ / ‖emissionTimescale‖ ≤ _
  tfast

open ThroughLayer Segment in
theorem axial_cost {x} (hx : x ∈ slab.dom) : chart.ζ x ≤ zRate .wide x.2 := by
  -- Same focusing rate as at the start of emission
  have e := z_le (z := x.2) (last_sub_full Time.start_mem)
  rw [Focusing.axial (Or.inr early_start), Time.norm_start] at e
  rw [Chart.ζ, height hx]
  exact e

theorem dir {x} (hx : x ∈ slab.dom) {v : TZ}
    (ht : ‖t v‖ ≤ ‖Om‖⁻¹) (hz : ‖z v‖ ≤ (zRate .wide (z x))⁻¹) :
    v ∈ chart.dir x :=
  ⟨ht.trans (inv_anti₀ (chart.τ_pos _) (time_cost hx.1)),
    hz.trans (inv_anti₀ (chart.ζ_pos _) (axial_cost hx))⟩

theorem dirQ {x} (hx : x ∈ qSlab.dom) {v : TZYQ}
    (ht : ‖t v‖ ≤ ‖Om‖⁻¹) (hz : ‖z v‖ ≤ (zRate .wide (z x))⁻¹)
    (hy : v.1.2 = 0) (hq : ‖v.2‖ ≤ chart.B⁻¹) :
    v ∈ chart.dirQ x :=
  ⟨⟨dir hx.1.1 ht hz, hy.symm ▸ norm_zero.trans_le chart.y_pos.le⟩, hq⟩

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {b : Tile X}

variable {k : Key X} {m : ℝ} {p : Packet b} {j : Label}

theorem weight_ne (h : Pays k p m) (hne : p j k.x ≠ 0) : k.weight.w j ≠ 0 := by
  intro he
  exact hne (norm_le_zero_iff.mp ((h.weight j).trans (by rw [he, mul_zero])))

variable [Frame X]

theorem pale {D : X → Set X} (h : Marked (fun x => Key.box (D x) x) p m)
    (incl : ∀ x ∈ b.dom, ∀ u v : 𝓡, ‖u‖ ≤ ‖Om‖⁻¹ → ‖v‖ ≤ (zRate .wide (z x))⁻¹ →
      u • et + v • ez ∈ D x) :
    Pale .wide p m := by
  have t0 : ‖(0 : 𝓡)‖ ≤ ‖Om‖⁻¹ := by simp
  have z0 (x) : ‖(0 : 𝓡)‖ ≤ (zRate .wide x)⁻¹ := by simp [(zRate_pos ..).le]
  have jet (j) {x} (hx : x ∈ b.dom) : JetBound (D x) (p j) x m :=
    ((h.pays _ hx).cjet (by simpa using incl _ hx 0 0 t0 (z0 _)) j).mono
      (by split; exact le_rfl; exact h.nonneg)
  refine .of_low (Packet.norm_le fun j x hx => (h.pays x hx).norm j) h.real ?_
    (fun j => ?_) (fun j => ?_)
  · intro j hj
    exact TrigonometricField.ext fun x hx => of_not_not fun ne => weight_ne
      (h.pays x hx) ne (ite_eq_right hj)
  · exact ⟨m, fun x hx => TrigonometricField.rateAt_of_jet hx (tRate_pos _) (jet j hx)
      (fun u hu => by simpa using incl x hx u 0 hu (z0 _))⟩
  · exact ⟨m, fun x hx => TrigonometricField.rateAt_of_jet hx (zRate_pos _ _) (jet j hx)
      (fun v hv => by simpa using incl x hx 0 v t0 hv)⟩

end

theorem Marked.sheet {p : Skt} {m} (h : Marked chart.box p m) : Pale .wide p m :=
  pale h (fun _ hx _ _ hu hv => dir hx (by simpa) (by simpa))

/-! ## Compact-speed probes -/

open Compact (chirp Central radial radialRate xRate envRate)
open Compact (arm env_wide q_ne)

variable {x : TZYQ} {j : Label}

/-- Axial rate to pay on a dephased compact-speed coefficient. -/
abbrev slow (x : TZYQ) := min (envRate .wide x) (xRate .wide (z x) x.2)

theorem axial_slow (x : TZYQ) : zRate .wide (z x) ≤ slow x := by
  refine le_min ?_ (Compact.z_le_x ..)
  rw [env_wide]; exact zRate_le ..

theorem fast_slow (hz : ‖z x‖ ≤ ‖emissionTimescale‖) (hq : Central x.2) : ‖Om‖ ≤ slow x := by
  classical
  rw [slow, env_wide, xRate, ite_eq_left ⟨rfl, hz, hq⟩]
  exact le_min (by tfast) (le_max_right ..)

/-- Transverse part of axial displacement, annihilating joint dilations of z and q (q ≠ 0). -/
def slip (x : TZYQ) : TZYQ →L[𝓡] 𝓡 := z - (z x / x.2) • ContinuousLinearMap.snd _ _ _

theorem slip_eq (x v) : slip x v = z v - (z x / x.2) * v.2 := by rfl

variable [Layout] [LayoutBounds]

abbrev Hot (b : Block) (i : Strip) := chart.Hot (Itin.cyl b i)
abbrev phase (b : Block) (i : Strip) := chart.b (Itin.cyl b i)

variable {b : Block} {i : Strip} {p : Qpkt} {m : ℝ}

theorem hot_phase (h : Hot b i x) {y : TZYQ} (hq : y.2 ≠ 0) :
    phase b i y = z y / y.2 - t y := by
  have hm : Itin.slope b i = 1 := h.μ
  have hs : x.2 ∈ Itin.stripe b i := h.stripe
  rw [phase, FocusingFixedPoint.chart_b, Atlas.A,
    Itin.cyl_v, Itin.design_eq b i hs, hm, one_mul, sub_div,
    mul_div_cancel_right₀ _ hq]
  rfl

/-- Joint probes: when hot, probe t fast and pay a fast axial rate only
transversely. Then the phase of memory varies slowly enough. -/
def window (b : Block) (i : Strip) (x : TZYQ) : Set TZYQ :=
  {v ∈ chart.dirQ x | Hot b i x → ‖t v‖ ≤ ‖Om‖⁻¹ ∧ ‖slip x v‖ ≤ ‖Om‖⁻¹}

theorem win0 : 0 ∈ window b i x := ⟨chart.dirQ_zero _, fun _ => by simp⟩

private theorem probe (hx : x ∈ qSlab.dom) (hot : Hot b i x) :
    chart.Probe (Itin.cyl b i) x (window b i x) id x := by
  have pos : 0 ≤ ‖Om‖⁻¹ := by positivity
  have d := PositiveOrderJetBound.id (x := x) (win0 (b := b) (i := i) (x := x)) Subset.rfl
  have path : chart.Path x (window b i x) id x := ⟨rfl, d.mono (fun _ hv => hv.1)⟩
  refine ⟨path, fun _ cool => (cool hot).elim, fun _ => ?_⟩
  have ht : CJetOffset (window b i x) t x ‖Om‖⁻¹ :=
    (d.clm t (fun _ hv => (hv.2 hot).1)).toOffset pos
  have hs : JetBound (window b i x) (slip x) x ‖Om‖⁻¹ :=
    (d.clm (slip x) (fun _ hv => (hv.2 hot).2)).cjet
      (by simp [slip_eq, q_ne hx])
  refine ((((hs.mul_one_right (path.inv_q hx.2)).toOffset.add_const
    (z x / x.2)).sub ht).mono (max_le le_rfl le_rfl)).congr ?_
  filter_upwards [qSlab.isOpen.mem_nhds hx] with y hy
  -- z(y) / q(y) equals z(x) / q(x) plus the slip divided by q(y).
  rw [branch, Function.comp_id, id_eq, ← phase, hot_phase hot (q_ne hy),
    slip_eq, sub_mul, mul_assoc, mul_inv_cancel₀ (q_ne hy), mul_one, sub_add_cancel, div_eq_mul_inv]

/-! ### The free-gauge test

Test `chirp * coefficient`. At a hot point this is exactly Memory
demodulation locally; at a cool point we have low label (no chirp) or a zero jet.
-/

theorem chirp_dem (hx : x ∈ qSlab.dom) (hot : Hot b i x)
    (j : Label) (f : TrigonometricField qSlab) :
    (chirp j * f : TrigonometricField qSlab) =ᶠ[𝓝 x] (memBox b i x).dem j f := by
  filter_upwards [qSlab.isOpen.mem_nhds hx, Compact.ev_near (hot_small hx hot)] with y hy h
  rw [TrigonometricField.mul_apply, Compact.chirp_apply j hy h, Key.dem,
    memBox, chart.phase_hot _ hot, branch, Compact.phase, ← hot_phase hot (q_ne hy)]

theorem test (h : Marked (memBox b i) p m)
    (j : Label) (hx : x ∈ qSlab.dom) :
    JetBound (window b i x) (chirp j * p j : TrigonometricField qSlab) x m := by
  have paid := h.pays x hx
  by_cases hot : Hot b i x
  · exact (((paid.sees j).congr (chirp_dem hx hot j _)).probe win0 (probe hx hot)).mono
      (mul_le_of_le_one_right h.nonneg (LWeight.le ..))
  have jet := ((plain paid hot).cjet (chart.dirQ_zero _) j).mono_set
    (show window b i x ⊆ _ from fun _ hv => hv.1)
  split at jet
  · rename_i hl
    rw [Compact.chirp_one hl.ω_eq, one_mul]
    exact jet
  · exact (Asymptotic.CJet.mul_left_flat jet ((chirp j).jet hx).reg).mono h.nonneg

/-! ### Testing at compact-speed rates -/

theorem heated (h : Marked (memBox b i) p m) (hx : x ∈ qSlab.dom)
    (hl : ¬Label.low j) (ne : p j x ≠ 0) : Hot b i x ∧ Itin.License x.2 j := by
  have hn := weight_ne (h.pays x hx) ne
  by_cases hot : Hot b i x
  · rw [memBox, chart.weight_hot _ hot, Itin.cyl_weight] at hn
    exact ⟨hot, Itin.license_of_weight_ne hn⟩
  · rw [memBox, chart.weight_cool _ hot] at hn
    exact (hn (ite_eq_right hl)).elim

theorem probe_dir (hx : x ∈ qSlab.dom) {v : TZYQ}
    (ht : ‖t v‖ ≤ ‖Om‖⁻¹) (hz : ‖z v‖ ≤ (zRate .wide (z x))⁻¹)
    (hy : v.1.2 = 0) (hq : ‖v.2‖ ≤ chart.B⁻¹)
    (sl : Hot b i x → ‖slip x v‖ ≤ ‖Om‖⁻¹) :
    v ∈ window b i x :=
  ⟨dirQ hx ht hz hy hq, fun hot => ⟨ht, sl hot⟩⟩

theorem win_t (hx : x ∈ qSlab.dom) (a : 𝓡) (ha : ‖a‖ ≤ ‖Om‖⁻¹) :
    a • et ∈ window b i x := by
  refine probe_dir hx ?_ ?_ (by simp [et_prod]) ?_ ?_ <;>
    simp [slip_eq, ha, chart.B_pos.le, (zRate_pos ..).le]

theorem win_z (hx : x ∈ qSlab.dom) (a : 𝓡) (ha : ‖a‖ ≤ (slow x)⁻¹) :
    a • ez ∈ window b i x := by
  refine probe_dir hx (by simp) ?_ (by simp [ez_prod]) (by simp [chart.B_pos.le]) ?_
  · simpa using ha.trans (inv_anti₀ (zRate_pos ..) (axial_slow _))
  · intro hot
    simpa [slip_eq] using ha.trans (inv_anti₀ (by tfast)
      (fast_slow (hot_small hx hot) hot.2.2.1))

theorem win_radial (hx : x ∈ qSlab.dom) (a : 𝓡)
    (ha : ‖a‖ ≤ (radialRate .wide (z x))⁻¹) : a • radial x ∈ window b i x := by
  refine probe_dir hx (by simp) ?_ (by simp [Compact.radial_eq, ez_prod, Compact.eQ]) ?_ ?_
  · rw [map_smul, norm_smul, Compact.z_radial]
    have hn : zRate .wide (z x) ≤ Compact.normalRate .wide (z x) := le_max_right ..
    trop [ha, Compact.arm_normal .wide x, hn, zRate_pos .wide (z x), Compact.rad_pos .wide (z x)]
  · simpa [Compact.norm_q hx] using ha.trans (inv_anti₀ chart.B_pos (Compact.rad_le ..))
  · intro hot
    rw [map_smul]
    simp [slip_eq, arm, hot_small hx hot, q_ne hx]

/-- Uniform (frozen) memory bound gives compact-speed symbol structure. -/
theorem Marked.symbol (h : Marked (memBox b i) p m) :
    CompactSym .wide p := by
  intro j
  have ht : TrigonometricField.Rate et (fun _ => Width.wide.tRate) (chirp j * p j) :=
    ⟨_, fun _ hx => TrigonometricField.rateAt_of_jet hx (tRate_pos _) (test h j hx) (win_t hx)⟩
  have hz : TrigonometricField.Rate ez slow (chirp j * p j) :=
    ⟨_, fun _ hx => TrigonometricField.rateAt_of_jet hx ((zRate_pos ..).trans_le (axial_slow _))
      (test h j hx) (win_z hx)⟩
  have hr : Compact.Radial .wide (chirp j * p j) :=
    ⟨_, fun _ hx => TrigonometricField.rateAt_of_jet hx
      (Compact.rad_pos ..) (test h j hx) (win_radial hx)⟩
  have re : star (chirp j) * (chirp j * p j) = p j := by
    rw [mul_left_comm, Compact.chirp_cancel]
  rw [← re]
  apply Compact.beam ht hz hr
  intro x hx ne
  by_cases hl : Label.low j
  · refine ⟨fun hk => (hk (κ_wide_low hl)).elim, ?_⟩
    rw [Compact.detune, κ_wide_low hl, hl.ω_eq, sub_zero, zero_mul, norm_zero]
    exact (Compact.env_pos ..).le
  rw [TrigonometricField.mul_apply] at ne
  obtain ⟨hot, l⟩ := heated h hx hl (right_ne_zero_of_mul ne)
  rw [env_wide]
  exact ⟨fun _ => hot_small hx hot, l⟩

/-! ## Startup weight

Only charged, hence high, labels need attention. The retarded
weight is evaluated here at minus the memory phase. Detuning and
compact support put that within a small shift of the beam clock.
-/

theorem over (h : Marked (memBox b i) p m) : WOver p pWeight univ (.const m) := by
  intro x hx _
  have paid := h.pays _ hx
  refine .const_of_K paid.norm ?_
  intro j hk hn
  obtain ⟨hot, l⟩ := heated h hx hk.not_low hn
  rw [mul_comm]
  refine (paid.weight j).trans (mul_le_mul_of_nonneg_left ?_ paid.nonneg)
  rw [memBox, chart.weight_hot _ hot, Itin.cyl_weight]
  refine Itin.weight_le.trans ?_
  change (rampWeight (-phase b i x)).eval j ≤ _
  rw [hot_phase hot (q_ne hx), neg_sub]
  exact ramp_early_charge (hot_small hx hot) (Compact.norm_q hx) (le_trans l (by tfast))

theorem detuned (h : Marked (memBox b i) p m) (ne : track b i ≠ .compact) :
    Pale .wide p m := by
  have box : Marked chart.boxQ p m := by
    refine ⟨h.real, fun x hx => plain (h.pays x hx) (fun hot => ne ?_)⟩
    rcases AxisymmetricTransport.banked_iff.mp hot.2.1 with ⟨rfl | rfl, rfl⟩ <;> rfl
  exact pale box fun _ hx _ _ hu hv => dirQ hx (by simpa) (by simpa)
    (by simp [et_prod, ez_prod]) (by simp [chart.B_pos.le])

/-- Memory bound gives the appropriate estimates on the realized layer field:
compact-speed or ordinary macro bounds with weight, according to detuning. -/
theorem Marked.track (h : Marked (memBox b i) p m) :
    TrackFit .wide (track b i) p.playQ m := by
  rcases eq_or_ne (HarmonicTransfer.track b i) .compact with eq | ne
  · rw [eq]
    apply (h.symbol.trainBound (over h)).fit
    exact (deckQ.play_star _).symm.trans (congrArg _ h.real)
  exact (detuned h ne).fit_detuned ne

end HarmonicTransfer.ContinuationToEmission.Border

end

end OAI.MathematicalPhysics.NavierStokes
