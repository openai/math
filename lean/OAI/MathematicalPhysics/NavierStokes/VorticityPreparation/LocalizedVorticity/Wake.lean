module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wake.Rule
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.Assemble

/-!
# Purity through a wash

We prove wake clearance directly on wash trajectories. Then we set
up the aperture to produce a cable with this extra property.

## Cleaning up the wake

After a transfer there can be contamination on long axial tubes;
after marking, in some small spots. Wash sends this, up to a priced
error, into cores at the sinks whose cube had contamination. Here
we use sparse transverse spacing, and close our ducts at clean
right ends. No need to modify the wash.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity

open scoped FastNormed FastVector

namespace Wake

open Wash

/-! ### Chart in wash (cell) coordinates -/

structure Chart (L B : ℝ) (p : Cycle.Taper) : Prop extends p.Valid where
  full_tow (v) : ‖v‖ ≤ L → v 1 ≤ L / 20 → p.shift v = 1
  kicks (v) : p.gain v ≠ 0 → ‖v‖ ≤ B
  quiet (x) : ‖x - harbor L‖ ≤ (1 / 50) * L → p.shift x = 0

structure Wave (N L B : ℝ) (p : Cycle.Taper) (W : ℕ → VF) (M : ℝ) : Prop
    extends Chart L B p, Slab N W M where
  long : N ^ 20 ≤ L
  step : ∀ t < steps N, ∀ v, ‖v‖ ≤ L → ∀ y, ‖y - v‖ ≤ N ^ 5 →
    Cycle.ApproxAt N (design N) (p.shift v) (p.gain v) (W t) (W (t + 1)) y

structure Sweep (N L B : ℝ) (p : Cycle.Taper) (W : ℕ → VF) (M R b : ℝ) : Prop
    extends Wave N L B p W M, Thin N L (Dirty R (W 0) b) where
  width : (19 / 100) * L ≤ R ∧ R ≤ (1 / 5) * L
  paid : dust N * M ≤ b

variable {N L B M R b : ℝ} {x y v w : R3} {p : Cycle.Taper} {W : ℕ → VF} {t : ℕ}

variable [Big N]

namespace Sweep

variable (h : Sweep N L B p W M R b)
local notation "A" => Dirty R (W 0) b
include h

theorem paid_nn : 0 ≤ b := by pay [h.paid, h.nonneg]

theorem tiny5 : N ^ 5 ≤ (1 / 100000) * L := by pay [big N, h.long]
theorem tiny : N ≤ (1 / 100000) * L := by pay [big N, h.long]

theorem paid_dust : dust N ^ 100 * M ≤ b := by pay [big N, h.paid, h.nonneg]

/-- Any covering cube at a dirty point sees full drift, and was touched. -/
theorem locate (ht : t ≤ steps N) (hx : x ∈ Box (R - N ^ 5))
    (hn : N ^ 50 * b < ‖W t x‖)
    (hv : LatticePoint N v) (hc : x ∈ Cube N v) :
    Drift N W (p.gain v) (Cube N v) ∧ Touch N A v := by
  have hxL := Box.norm hx
  have box {y} (hy : ‖y - x‖ ≤ N ^ 5) : y ∈ Box R := fun i => abs_le.mpr (by
    constructor <;> tiny_linarith only [abs_le.mp ((coord y x i).trans hy), abs_le.mp (hx i)])
  -- First locate dirt using stability on the large patch regardless of drift.
  have hxL' : ‖x‖ ≤ L := by
    tiny_linarith only [hxL, h.width, h.tiny, pos N, show 0 ≤ N ^ 5 by pay [big N]]
  have : ∃ y, ‖y - x‖ ≤ N ^ 5 ∧ b < ‖W 0 y‖ := by
    by_contra! hall
    refine hn.not_ge (point_stable x ht h.paid_nn (fun j hj => (h.sol j (hj.le.trans ht)).cont)
      (h.shift x) (h.gain x) (h.either x) hall (fun _ hj _ hy => ?_))
    exact near (h.step _ (hj.trans_le ht) _ hxL' _ hy) (h.bound _ (hj.le.trans ht)) h.paid_dust
  obtain ⟨y, hy, hd⟩ := this
  have hy₁ := h.span y ⟨box hy, hd⟩ 1
  -- Thus full drift at this cube, where we can now use cube stability.
  have hv₁ : v 1 ≤ L / 20 := by
    tiny_linarith only [abs_le.mp (hc 1), abs_le.mp ((coord y x 1).trans hy),
      hy₁, h.tiny, h.tiny5, pos N]
  have hvL : ‖v‖ ≤ L :=
    (Box.norm (box (by rw [norm_sub_rev]; pay [cube_norm hc, big N]))).trans
      (by tiny_linarith only [h.width, h.tiny, pos N])
  have drift : Drift N W (p.gain v) (Cube N v) := by
    intro t ht z hz
    rw [← h.full_tow v hvL hv₁]
    exact h.step t ht v hvL z (by pay [cube_norm hz, big N])
  refine ⟨drift, hv, ?_⟩
  by_contra! clean
  refine hn.not_ge (h.empty ht hv (h.gain v) drift h.paid_dust (fun z hz => ?_) x hc)
  by_contra! hn
  refine clean z hz ⟨box ?_, hn⟩
  refine err_via v ?_
  rw [norm_sub_rev v]
  pay [cube_norm hc, cube_norm hz, big N]

theorem vent (ht : t ≤ steps N) (hv : Touch N A v)
    (hx : x ∈ Box (R - N ^ 5))
    (hx' : x ∈ Vent N (L / 10 - v 0) v) : ‖W t x‖ ≤ N ^ 50 * b := by
  by_contra! hn
  obtain ⟨w, hw, hc, ho⟩ := vent_cube hx'
  have hwt := (h.locate ht hx hn hw hc).2
  rcases ho with ⟨i, hi, hne⟩ | ho
  · have hfar := h.sparse hwt hv i hi hne
    have hh := abs_sub_le (w i) (x i) (v i)
    rw [abs_sub_comm (w i) (x i)] at hh
    tiny_linarith (α := ℝ) only [hh, hc i, hx'.1.tr i hi, hfar, pos N]
  · obtain ⟨y, hy, ha⟩ := hwt.hit
    tiny_linarith (α := ℝ) only [ho, abs_le.mp (hc 0), abs_le.mp (hy 0),
      h.span y ha 0, h.tiny, pos N]

theorem duct_box (hx : x ∈ Box (R - loss N)) (hc : x ∈ Cube N v)
    (hd : Duct N (L / 10 - v 0) v y) : y ∈ Box (R - N ^ 5) := by
  have hgap : N ^ 5 + 3 * N ≤ loss N := by pay [big N]
  intro i
  apply abs_le.mpr
  by_cases hi : i = 0
  · subst i
    constructor
    · tiny_linarith only [abs_le.mp (hc 0), abs_le.mp (hx 0), hd.lo, hgap, pos N]
    · tiny_linarith only [hd.hi, h.width, h.tiny5, h.tiny, pos N]
  · constructor <;> tiny_linarith only [abs_le.mp (hc i), abs_le.mp (hx i),
      abs_le.mp (hd.tr i hi), hgap, pos N]

/-- Dirt that survives the wash (with this price) in the retained
box must be very near a sink in the kick-producing region, whose
cube was touched. -/
theorem survives (hx : x ∈ Box (R - loss N)) (hn : L ^ 200 * b < ‖W (steps N) x‖) :
    ∃ v, WashSink N v ∧ ‖v‖ ≤ B ∧ Touch N A v ∧ ‖x - v‖ < 4 * D N := by
  obtain ⟨v, hv, hc⟩ := cube_cover N x
  have hx' : x ∈ Box (R - N ^ 5) := Box.mono (sub_le_sub_left (by pay [big N]) _) hx
  obtain ⟨drift, touch⟩ := h.locate le_rfl hx'
    (by pay [hn, h.paid_nn, h.long, big N]) hv hc
  -- Close the duct at L/10.
  have hf : Focus N W M v (p.gain v) (L ^ 200 * b) := by
    have hr : 4 * N ≤ L / 10 - v 0 ∧ L / 10 - v 0 ≤ L := by
      obtain ⟨y, hy, ha⟩ := touch.hit
      constructor
      · tiny_linarith only [abs_le.mp (hy 0), h.span y ha 0, h.tiny, pos N]
      · tiny_linarith only [abs_le.mp (hy 0), abs_le.mp (ha.1 0), h.width, h.tiny, pos N]
    refine ⟨h.toSlab, hv, drift, h.gain v, ?_, _, hr.1, ?_⟩
    · pay [h.paid, h.nonneg, h.long, big N]
    · intro t ht y hy
      pay [hr, h.vent ht touch (h.duct_box hx hc hy.1) hy, h.paid_nn, h.long, big N]
  have : ¬(p.gain v ≠ 0 → WashSink N v → 4 * D N ≤ ‖x - v‖) := fun ho =>
    hn.not_ge (hf.outer hc ho)
  push Not at this
  obtain ⟨hg, hs, hx⟩ := this
  exact ⟨v, hs, h.kicks v hg, touch, hx⟩

end Sweep

/-! ### Near contraction in the quiet region -/

open _root_.MeasureTheory
private theorem quiet_est {f : VF} (hf : Continuous f)
    (hp : ∀ x ∈ pre N 0 y, ‖f x‖ ≤ b) :
    ‖Cycle.target N (design N) 0 0 f y‖ ≤ b := by
  have hpath (x) : (design N).path 0 x = x := by
    ext
    simp [Cycle.Design.path, Cycle.Design.map]
  have e : Cycle.target N (design N) 0 0 f y = Cycle.filterK N 1 f y := by
    ext i : 1
    rw [← congrFun ((kernel N).filt_proj hf i 1) y,
      Cycle.KernelOK.filt_center zero_lt_one]
    simp [Cycle.target, Cycle.obs, Cycle.sense, Cycle.Design.slope, hpath]
  rw [e]
  refine (kernel N).filt_le zero_le_one (fun x hx => hp x ?_)
  change ‖y - (design N).path 0 x‖ ≤ D N
  rw [hpath, norm_sub_rev]
  pay [big N, hx, radius_le N]

theorem Wave.shield (h : Wave N L B p W M)
    (hr : R ≤ (1 / 50) * L)
    (hb : dust N * M ≤ b)
    (h0 : ∀ x, ‖x - harbor L‖ ≤ R → ‖W 0 x‖ ≤ b)
    (hx : ‖x - harbor L‖ ≤ R - loss N) :
    ‖W (steps N) x‖ ≤ b + N ^ (-100 : ℝ) * b := by
  have hb0 : 0 ≤ b := by pay [hb, h.nonneg]
  have hL : 0 ≤ L := by pay [big N, h.long]
  let c (t : ℕ) := b + (t : ℝ) * (N ^ (-500 : ℝ) * b)
  have hu (t : ℕ) (ht : t ≤ steps N) (y : R3) (hy : ‖y - harbor L‖ ≤ R - t * (4 * N)) :
      ‖W t y‖ ≤ c t := by
    induction t generalizing y with
    | zero =>
        simpa [c] using h0 y (by simpa using hy)
    | succ t ih =>
        have ht' : t < steps N := ht
        have hyr : ‖y - harbor L‖ ≤ R := hy.trans (sub_le_self _ (by pay [big N]))
        have hyL : ‖y‖ ≤ L :=
          (norm_le_norm_sub_add _ (harbor L)).trans (by
            rw [harbor_norm hL]
            tiny_linarith only [hyr, hr, hL])
        have hp (z) (hz : z ∈ pre N 0 y) : ‖W t z‖ ≤ c t := by
          apply ih ht'.le
          rw [Nat.cast_succ, add_mul] at hy
          tiny_linarith only [norm_sub_le_norm_sub_add_norm_sub z y (harbor L), hy,
            pre_disp ⟨le_rfl, zero_le_one⟩ hz]
        have hc : 0 ≤ c t := by unfold c; pay [hb0, big N]
        have hq := h.quiet y (hyr.trans hr)
        have hs := (h.either y).resolve_left (by simp [hq])
        have hn := Wash.near (h.step t ht' y hyL y (by
          rw [sub_self, norm_zero]
          pay [big N])) (h.bound t ht'.le) le_rfl
        rw [hq, hs] at hn
        refine norm_via _ ((add_le_add (hn _ hc hp)
          (quiet_est (h.sol t ht'.le).cont hp)).trans ?_)
        rw [add_comm, show c (t + 1) = c t + N ^ (-500 : ℝ) * b by
          unfold c
          rw [Nat.cast_succ, add_mul, one_mul, add_assoc]]
        apply add_le_add le_rfl
        have htN : (t : ℝ) ≤ steps N := by exact_mod_cast ht'.le
        unfold c
        pay [hb, big N, h.nonneg, htN]
  refine (hu _ le_rfl x (hx.trans (sub_le_sub_left (by pay [big N]) _))).trans ?_
  exact add_le_add le_rfl (by pay [hb0, big N])

end Wake
end VorticityPreparation.LocalizedVorticity

/-!
## The two-width aperture

Gear: ball plateau for the drift (with a hole for the harbor),
plus narrower central plateau to switch on kicks.
-/

namespace VorticityPreparation.LocalizedVorticity

open scoped FastNormed FastVector

namespace Wake

open Wash Lens

/-- Coordinate `o` is measured in units of 5 L. -/
def gear (u : ℝ) (o : R3) : ℝ :=
  cutBall 0 1 2 o - cutBall (harbor (1 / 5)) (1 / 250) (1 / 125) o +
    cutBall 0 u (2 * u) o

variable {N L B : ℝ} [Big N]

/-! ### Gear estimates -/

omit [Big N] in
theorem harbor_dist (hL : 0 < L) (x : R3) :
    dist ((5 * L)⁻¹ • x) (harbor (1 / 5)) = (5 * L)⁻¹ * ‖x - harbor L‖ := by
  have e : harbor (1 / 5) = (5 * L)⁻¹ • harbor L := by
    rw [harbor, harbor, smul_smul]
    congr 1
    field_simp
  rw [e, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by pay [hL])]

omit [Big N] in
theorem gear_full {u : ℝ} (hu : 0 < u) (hs : u ≤ 1 / 1000) (o) (ho : ‖o‖ ≤ u) :
    2 ≤ gear u o := by
  have h : (1 : ℝ) / 125 ≤ dist o (harbor (1 / 5)) := by
    have h := norm_le_norm_sub_add (harbor (1 / 5)) o
    rw [harbor_norm (by pay), norm_sub_rev] at h
    rw [dist_eq_norm]
    tiny_linarith only [ho, h, hs]
  rw [gear, cutBall_one (by pay) (by rw [dist_zero_right]; pay [ho, hs]),
    cutBall_zero (by pay) (by pay) h,
    cutBall_one (by pay [hu]) (by rwa [dist_zero_right])]
  norm_num

theorem gear_ok {u : ℝ} (hu : N ^ (-2 : ℝ) ≤ u) (hs : u ≤ 1 / 1000) :
    Cycle.GearOK N (gear u) := by
  have hp : 0 < u := by pay [hu, big N]
  refine ⟨gear_full hp hs 0 (by simpa using hp.le), ?_, ?_⟩
  · intro o ho
    rw [gear,
      cutBall_zero (by pay) (by pay) (by rwa [dist_zero_right]),
      cutBall_zero (a := 0) (by pay [hp]) (by pay [hp])
        (by rw [dist_zero_right]; pay [ho, hs]),
      add_zero, sub_nonpos]
    exact cutBall_nonneg
  · intro k o
    have a : JetBoundAt k 2 ((N ^ (100 : ℝ))⁻¹) (cutBall 0 1 2) o 36 :=
      (jetAt_cutBall (by pay) (by pay)).shrink (by norm_num; pay [big N])
    have b : JetBoundAt k 2 ((N ^ (100 : ℝ))⁻¹) (cutBall (harbor (1 / 5)) (1 / 250) (1 / 125)) o 36 :=
      (jetAt_cutBall (by pay) (by pay)).shrink (by norm_num; pay [big N])
    have c : JetBoundAt k 2 ((N ^ (100 : ℝ))⁻¹) (cutBall 0 u (2 * u)) o 36 :=
      (jetAt_cutBall (by pay [hp]) (by pay [hp])).shrink (by
        rw [show 2 * u - u = u by tiny_linarith only]
        pay [hu, big N])
    exact ((a.sub b).add c).weaken (by pay [big N])

abbrev mouth (L B : ℝ) := B / (100 * L)

omit [Big N] in
theorem gear_chart (hb : 0 < B) (hl : 1000 * B ≤ L) {t : Cycle.Taper}
    (ht : t.Follows (5 * L) (gear (mouth L B))) : Chart L B t := by
  have hp : 0 < L := by pay [hb, hl]
  have hu : 0 < mouth L B := by pay [hb, hp]
  have hv : mouth L B < 2 * mouth L B := by pay [hu]
  refine ⟨ht.toValid, ?_, ?_, ?_⟩
  · intro x hxL hx
    have sep : L / 20 ≤ ‖x - harbor L‖ := by
      have h := abs_le.mp (coord x (harbor L) 1)
      have e : harbor L 1 = L / 8 := by simp [harbor]
      rw [e] at h
      tiny_linarith only [h, hx, hp]
    apply ht.shift_on
    rw [gear, cutBall_one (by pay) (by rw [dist_zero_right]; pay [hxL, hp]),
      cutBall_zero (by pay) (by pay) (by
        rw [harbor_dist hp, le_inv_mul_iff₀ (by pay [hp])]
        tiny_linarith only [sep, hp]),
      sub_zero]
    exact le_add_of_nonneg_right cutBall_nonneg
  · intro x hn
    by_contra! hx
    apply hn
    apply ht.gain_off
    rw [gear, cutBall_zero hu.le hv (by rw [dist_zero_right]; pay [hb, hp, hx]), add_zero]
    exact sub_le_iff_le_add.mpr (cutBall_le_one.trans (le_add_of_nonneg_right cutBall_nonneg))
  · intro x hx
    have hx' : L / 10 ≤ ‖x‖ := by
      have h := norm_le_norm_sub_add (harbor L) x
      rw [harbor_norm hp.le, norm_sub_rev] at h
      tiny_linarith only [h, hx, hp]
    apply ht.shift_off
    rw [gear, cutBall_zero hu.le hv (by rw [dist_zero_right]; pay [hb, hp, hx', hl]),
      cutBall_one (a := harbor (1 / 5)) (by pay) (by
        rw [harbor_dist hp, inv_mul_le_iff₀ (by pay [hp])]
        tiny_linarith only [hx, hp]),
      add_zero, sub_nonpos]
    exact cutBall_le_one

/-! ### Physical experiments -/

variable {p : Cell} {r : Rig} {R : ℝ} {c : Cal p.N} {t : Aperture p R}

structure SetUp (p : Cell) (L B : ℝ) {R : ℝ} (t : Aperture p R) : Prop
    extends Chart L B t.toTaper where
  long : p.N ^ 20 ≤ L
  outer : L ≤ t.outer

section
variable [Big p.N]

theorem rule (ha : SetUp p L B t) (hs : Stage p R) {F}
    (h : Experiment p R c (steps p.N) F t) :
    Rule p L B (F 0) (F (steps p.N)) := by
  have e (j) : glass p (F j) = cells p F j := (p.unpack_origin _).symm
  intro M hb
  rw [e, e]
  have w : Wave p.N L B t.toTaper (cells p F) (p.N ^ 60 * M) := {
    toChart := ha.toChart
    long := ha.long
    sol := h.sol
    bound := fun i hi _ => h.stable hs le_rfl hb i hi _
    step := by
      intro i hi v hv y hy
      exact (h.works i hi).inside v (hv.trans ha.outer) y (by pay [hy, big p.N]) }
  exact ⟨w.bound _ le_rfl,
    fun paid wid inlet _ hx => w.shield wid paid inlet hx,
    fun paid wid thin _ hx =>
      Sweep.survives (p := t.toTaper) ⟨w, thin, wid, paid⟩ hx.1 hx.2⟩

theorem dispense {t : Aperture p (seat p B)}
    (hp : Lab p r (seat p B)) (ha : SetUp p L B t)
    (h : Production p r (seat p B) c t) : Supply p r L B := by
  obtain ⟨k, hk⟩ := c.exists_kit
  refine ⟨k, hk.good, ?_⟩
  intro ι _ x hs hc a b len
  have hw := WashPorts.center hc
  obtain ⟨s, tiled, rfl, rfl⟩ := h a b len
  refine ⟨_, rfl, rfl, tiled.works hp hs hw, ?_⟩
  intro e v he hv
  have test : Wash.Test _ _ _ _ _ _ _ e v := ⟨hp, tiled, hs, he, hv⟩
  refine ⟨test.result hw hk, ?_⟩
  intro f hf
  obtain ⟨F, exp, rfl, last⟩ := tiled.reach hf (test.success.reach hf)
  have hF := rule ha hp.toStage exp
  rw [last] at hF
  exact hF

theorem supply_of
    (hb : 0 < B) (hw : 1000 ≤ p.h * B) (hl : 1000 * B ≤ L) (hu : L ≤ p.N * B)
    (hr : p.h * L ≤ R)
    (h : ∀ S ∈ Icc 1 R, Lab p r S) :
    Supply p r L B := by
  have hL : 0 < L := by pay [hb, hl]
  have hs := h (p.h * L) ⟨by pay [hb, hl, hw], hr⟩
  have hseat : seat p B ≤ p.h * L := by pay [hb, hl, hw]
  have hr := h (seat p B) ⟨by pay [hw], hseat.trans hr⟩
  have hm : p.N ^ (-2 : ℝ) ≤ mouth L B := by pay [hb, hL, hu, big p.N]
  have hm' : mouth L B ≤ 1 / 1000 := by pay [hb, hl]
  have me : seat p B / (p.h * L) = mouth L B := by
    unfold seat mouth
    field_simp [hs.cell.1.ne']
  obtain ⟨c, _, ht⟩ := calibration (gear_ok hm hm')
  obtain ⟨t, wid, fol, prod⟩ := hr.compile hs hseat ht
    (fun o ho => gear_full (by pay [hb, hL]) hm' o (ho.trans_eq me))
  have e : plateau p (p.h * L) = 5 * L := by
    unfold plateau; field_simp [hs.cell.1.ne']
  rw [e] at fol
  refine dispense hr ⟨gear_chart hb hl fol, ?_, ?_⟩ prod
  · pay [hb, hw, hl, big p.N, hs.cell, hs.gap]
  · rw [wid, Wash.outer, e]; pay [hL]

end

open Analysis.AsymptoticField

private theorem subscale [Scale] {p : RepresentativeSequence Cell} {r R a g s b}
    (h : PocketScale p r R a g s b)
    {S : RepresentativeSequence ℝ} (hs : Ev i, S i ∈ Icc 1 (R i)) : PocketScale p r S a g s b :=
  { h with
    radius := (hs.and h.radius).mono fun _ ⟨hi, hr⟩ => ⟨hi.1, hi.2.trans hr.2⟩
    within := by
      filter_upwards [hs, h.within, h.seat] with i hi hw hm
      exact (mul_le_mul_of_nonneg_left hi.2 (zero_le_one.trans hm.2.2.1)).trans hw }

theorem wakeAPI [Block.Theory] [PocketCutAPI]
    [Stroke.Theory] [Passive.Theory] : WakeAPI where
  supply := by
    obtain ⟨C, hC, k⟩ := labs
    refine ⟨C, hC, ?_⟩
    intro _ p r R a g s b h hg
    have hall : Ev i, ∀ S ∈ Icc 1 (R i), Lab (p i) (r i) S := by
      nonstandard
      exact fun S hs => k (subscale h hs) hg
    filter_upwards [hall, h.tendsto_N.eventually big_eventually] with i ha hr
    exact fun hb hw hl hu hr => supply_of hb hw hl hu hr ha

end Wake
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
