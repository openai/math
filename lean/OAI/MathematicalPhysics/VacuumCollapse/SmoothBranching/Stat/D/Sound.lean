module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts

/-!
# Running the iteration

Deterministic estimates for V.D2.

* `Venue.Active.solution`: support and exact solution on slices.
* `Venue.Active.carried`: verification of the wave carrier hypothesis
  (unclipped evolution accuracy for the final iterate).
* `resonant`: these properties and the stacked operator estimates.
* Stability under nudges.
* `Venue.Active.field_stamp`: push/merge to real fields on the cylinder.
* `Venue.Active.defect`: verification of the wave equation.
* `Venue.makeLaunch`: assembly of `LaunchAPI` from this and remaining
  estimates about the Picard construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open scoped Ultra.Grow

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open EAlg Set Troupe

local notation "N" => Freq.N

section

variable {I J : Type} [Fintype I] [Fintype J]

theorem hat_play (K : ℝ) (a : ℝ → MSym 3 I J)
    (f : V 4 → I → ℂ) (t : ℝ) :
    sliceHat (play K a f) t = op K 0 (a t) (sliceHat f t) := by
  simp only [sliceHat, play_tx, vanalyze_act]

omit [Fintype J] in
theorem play_send (K : ℝ) (a : ℝ → MSym 3 SymIx J)
    (f : ComplexField) :
    play K a f = Wave.send K a f := play_apply ..

variable [PacketAPI] {A B : Hy ℝ} {f : Hy (V 4 → I → ℂ)}

theorem slice_iff_hat {b : Budget} :
    Slice b f A ↔ ∀ t : Hy ℝ, OBall b 1 (sliceHat f t) A :=
  ⟨fun h t => vanalyze_oball_iff.mpr fun L => h L t,
    fun h L t => vanalyze_oball_iff.mp (h t) L⟩

variable [Freq]

theorem point_of_hat (hf : Low N f) (hA : Tame A)
    (y : Hy (V 4)) (hv : OBall subpow 1 (sliceHat f (y 0)) A) :
    ‖f y‖ ≲ₛ N ^ (1.5 : ℝ) * A := by
  have h := (hf.slice (y 0)).bernstein Freq.high.scale hA (vanalyze_oball_iff.mp hv) (sp y)
  simpa only [tx_sp, show ((3:ℕ):ℝ)/2 = 1.5 by norm_num] using h

theorem Wave.Narrow.play_slice [SymbolAPI]
    {c : Hy Chart} {a : Hy (ℝ → MSym 3 I J)}
    (ha : Wave.Narrow c N (knee N) A a) (hA : Tame A)
    (hf : Slice subpow f B) :
    Slice subpow (play capFreq a f) (A * B) := by
  refine slice_iff_hat.mpr fun t => ?_
  simp only [hat_play]
  exact (ha.op_bd hA t 0).ap (slice_iff_hat.mp hf t)

end

/-! ## The Picard iterates -/

namespace Venue

variable [Freq]

/-- Small factor gained on each iteration difference. -/
def gain [UIdx] (δ : ℝ) : ℝ := N * radius N δ

variable {δ : ℝ}

theorem gain_tame (δ : ℝ) : Tame (gain δ) :=
  Freq.tame.mul (radius_tame _)

theorem gain_small (hd : 0 < δ) : gain δ ≺ₛ 1 := by
  unfold gain
  fgrow [Freq.large, fee_radius hd]

theorem gain_steps (hd : 0 < δ) :
    gain δ ^ steps δ ≲ₛ N ^ (-600 : ℝ) := by
  have h : (600:ℝ) ≤ (steps δ : ℝ) * δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  unfold gain radius
  refine .of_le (Freq.huge.pos.mono fun h => by positivity) ?_
  have hl : Ev (1 ≤ N) := by fgrow [Freq.huge.pos, Freq.large]
  filter_upwards [Freq.huge.pos, hl] with _ hp hn
  rw [mul_comm, ← Real.rpow_add_one hp.ne', ← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

variable [Wave.Data] [Duhamel]
variable {v : Family Venue} {u : Hy Seed} {x : Family (Arr NoiseSlot)}

variable [Later] [Wave.API] [Wave.CenterAPI] [PacketAPI] [DuhamelAPI]

theorem Valid.solve_slice (h : Valid v) (j : Hy ℤ)
    {a : Hy Prelude} {f : Hy ComplexField}
    (ha : TReg a) (hf : Low N f) {A : Hy ℝ} (hA : Tame A)
    (ha' : OBall subpow 1 (vanalyze a) A) (hf' : Slice subpow f A) :
    Slice subpow (Duhamel.solve (Wave.box v.c N) ((v.s j).G 0) (a, f)) A := by
  obtain ⟨W, he⟩ := h.evolution j
  have hend := he.solve_cost (τ := Tariff.basic subpow Unit) (u := fun _ => a) (f := fun _ => f)
    (fun _ => ha) (fun _ => hf) hA
    (Tariff.fieldCost_basic.mpr ⟨hA.nz, fun _ => ha'⟩)
    (Tariff.sliceCost_basic.mpr ⟨hA.nz, fun t _ => slice_iff_hat.mp hf' t⟩)
  exact slice_iff_hat.mpr fun t => (Tariff.sliceCost_basic.mp hend).2 t ()

namespace Active

variable (h : Active v δ u) (j : Hy ℤ)
include h

variable [HardAPI] [SymbolAPI] [TravelAPI]
variable (hx : OBall subpow 1 x 1)
include hx

theorem tour (n : ℕ) : Tour v.c ((v.s j).sound n u x) := by
  induction n with
  | zero => simp only [Score.sound_zero]; exact .zero
  | succ n ih =>
    simp only [Score.sound_succ]
    exact h.solve_tour j (h.hits j hx)
      (Tour.play h.valid (h.extra j) (gain_tame δ) ih)

theorem source (n : ℕ) :
    Tour v.c (play capFreq ((v.s j).extra u) ((v.s j).sound n u x)) :=
  Tour.play h.valid (h.extra j) (gain_tame δ) (h.tour j hx n)

theorem solution (n : ℕ) :
    RingSolution N (Wave.box v.c N) ((v.s j).G 0) ((v.s j).beginWith u x)
      (play capFreq ((v.s j).extra u) ((v.s j).sound n u x)) ((v.s j).sound (n+1) u x) := by
  simp only [Score.sound_succ]
  obtain ⟨W, he⟩ := h.evolution j
  exact he.solution (h.hits j hx).packed.reg (h.source j hx n).packet.low

theorem volume (n : ℕ) : Slice subpow ((v.s j).sound n u x) 1 := by
  induction n with
  | zero => simp only [Score.sound_zero]; exact .zero
  | succ n ih =>
    simp only [Score.sound_succ]
    refine h.solve_slice j (h.hits j hx).packed.reg (h.source j hx n).packet.low .one ?_ ?_
    · simp only [analyze_begin]; exact (h.first_bd j).ap_one hx
    · have g : Slice subpow _ (gain δ * 1) := (h.extra j).play_slice (gain_tame δ) ih
      simpa only [mul_one] using g.trans (by fgrow [gain_small h.pos])

theorem gains (n : ℕ) :
    Slice subpow ((v.s j).sound n u x - (v.s j).sound (n+1) u x) (gain δ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact (h.volume j hx 0).sub (h.volume j hx 1)
  | succ n ih =>
    have hv := (h.extra j).play_slice (gain_tame δ) ih
    simp only [map_sub] at hv
    refine (h.solve_slice j (a := 0) .zero
      ((h.source j hx n).packet.low.sub (h.source j hx (n+1)).packet.low)
      ((gain_tame δ).pow (n+1)) ?_ (by simp only [pow_succ']; exact hv)).congr ?_
    · simp only [map_zero]; exact .zero
    · refine .of_forall ?_
      intro
      conv_rhs => congr <;> rw [Score.sound_succ]
      rw [← map_sub (Duhamel.solve ..), Prod.mk_sub_mk, sub_self]
      rfl

local notation "z" => Score.sound (v.s j) (depth δ) u x
local notation "gapTerm" => pd 0 z - play capFreq (Score.gen (v.s j) u) z
local notation "changeTerm" => play capFreq (Score.extra (v.s j) u) (Score.sound (v.s j) (steps δ) u x - z)

variable {t : Hy ℝ}

theorem defect_low : Low N gapTerm :=
  ((h.tour j hx _).packet.low.pd 0).sub
    ((h.gen j).play_packet Freq.tame (h.tour j hx _).packet.low).low

theorem defect_fuzz (ht : Ev (t ∈ propCap)) :
    (fun x' => (gapTerm) (tx t x')) ≋ (fun x' => changeTerm (tx t x')) := by
  have hp := ht.mono fun ht => cap_sub ht
  have hm := h.valid.age_le_mid (in_interval_small hp)
  have he := (h.solution j hx (steps δ)).equation_fuzz (θ := 0)
    knee_gap (h.valid.age_subpow (in_interval_small hp)) ht
    ((h.base.gen j).reg Freq.tame t) (.of_forall rfl)
    ((h.tour j hx _).hits hp).packed ((h.source j hx _).hits hp).packed
    (fun _ hk _ => Wave.ann_of_mid h.valid Freq.high (by norm_num) (by ugrow [hm, hk]))
  refine (he.sub (Fuzz.refl (fun x' => play capFreq ((v.s j).gen u) z (tx t x')))).trans
    (Fuzz.of_eq (.of_forall ?_))
  intro
  funext x'
  simp only [Pi.sub_apply, Pi.add_apply, ← play_tx, depth,
    map_sub, Score.extra, LinearMap.sub_apply]
  abel

theorem defect_volume (ht : Ev (t ∈ propCap)) :
    OBall subpow 1 (sliceHat gapTerm t) (N ^ (-600 : ℝ)) := by
  have hm : TReg changeTerm := ((h.extra j).play_packet (gain_tame δ)
    ((h.tour j hx _).packet.low.sub (h.tour j hx _).packet.low)).reg
  have hv : Slice subpow changeTerm (gain δ * gain δ ^ steps δ) :=
    (h.extra j).play_slice (gain_tame δ) (h.gains j hx _)
  have hc : OBall subpow 1 (sliceHat changeTerm t) (N ^ (-600 : ℝ)) :=
    (slice_iff_hat.mp hv t).trans (by ugrow [gain_steps h.pos, (gain_small h.pos).bound])
  have hd : Dust (sliceHat gapTerm t - sliceHat changeTerm t) :=
    (((h.defect_low j hx).reg.slice t).fuzz_dist (hm.slice t)).mp (h.defect_fuzz j hx ht)
  have hdc : OBall subpow 1 (sliceHat gapTerm t - sliceHat changeTerm t) (N ^ (-600 : ℝ)) := by
    obtain ⟨r,hr,hr'⟩ := hd
    exact ⟨r, hr, by fgrow [hr', Freq.huge.pos, Freq.tame]⟩
  simpa only [sub_add_cancel] using hdc.add hc

theorem carried :
    Wave.Carried v.c N ((v.s j).gen u) z := by
  have hz := h.tour j hx (depth δ)
  have hit {t : Hy ℝ} (ht : Ev (t ∈ propCap)) := hz.hits (ht.mono fun ht => cap_sub ht)
  refine ⟨hz.packet.low, fun y => ?_, fun ht => ?_, fun ht => (hit ht).reach, ?_⟩
  · have hh := point_of_hat hz.packet.low .one y (slice_iff_hat.mp (h.volume j hx _) _)
    fgrow [hh, Freq.huge.pos, Freq.large]
  · exact (hit ht).packed.mono_budget (h.valid.age_le_mid
      (in_interval_small (ht.mono fun ht => cap_sub ht)))
  · intro y ht
    simp only [← play_send]
    have hh := point_of_hat (h.defect_low j hx)
      (Freq.tame.rpow_posBase Freq.huge.pos _) y (h.defect_volume j hx ht)
    simp only [Pi.sub_apply] at hh
    fgrow [hh, Freq.huge.pos, Freq.large]

end Active
end Venue

/-! ## Stacking -/

theorem hat_sub {I : Type} (f g : V 4 → I → ℂ) (t : ℝ) :
    sliceHat (f - g) t = sliceHat f t - sliceHat g t :=
  map_sub vanalyze ..

section

variable {Ω I : Type} [Finite Ω]

theorem tracks_ext {A B : Op Ω I} (he : ∀ s : Ω, A (unit s) = B (unit s)) :
    A = B :=
  (inSupp_univ A).ext (inSupp_univ B) (finite_univ) fun _ s _ => congrFun (he s) _

theorem out_of_unit {A : Op Ω I} {S : Set I} (h : ∀ s, Supported S (A (unit s))) :
    OutSupp S A :=
  tracks_ext fun s => (h s).proj

theorem stack_apply (f : Arr Ω →ₗ[ℂ] V 4 → I → ℂ) (t : ℝ) (x : Arr Ω) :
    stack (fun s => f (unit s)) t x = sliceHat (f x) t :=
  DFunLike.congr_fun (tracks_ext (B := vanalyze ∘ₗ LinearMap.pi
    (fun x => LinearMap.proj (tx t x)) ∘ₗ f) (fun s => stack_unit _ t s)) x

end

theorem out_deriv {Ω I : Type} {A B : ℝ → Op Ω I} {S : Set I}
    (hd : OpDerivOn univ A B) (hs : ∀ t, OutSupp S (A t)) (t : ℝ) :
    OutSupp S (B t) := by
  refine .of_write fun x i hi => ?_
  have hh : HasDerivAt (fun r => A r x i) (B t x i) t :=
    (hd x i t trivial).hasDerivAt Filter.univ_mem
  rw [show (fun r => A r x i) = fun _ => 0 from funext fun r => (hs r).write x i hi] at hh
  exact hh.unique (hasDerivAt_const _ _)

variable [Freq]

theorem vol_unit {Ω : Hy Type} (s : Family Ω) :
    OBall subpow 1 (unit s) 1 :=
  .of_ball (.of_forall (ball_unit 1 s))

section

variable {I : Type} [Fintype I]

theorem stack_deriv {z : Family (Tracks NoiseSlot I)}
    (hz : ∀ s : Family NoiseSlot, TReg (z s)) :
    Ev (OpDerivOn univ (stack z) (stack' z)) := by
  have hd : Ev (∀ s t k, HasDerivAt (fun r => sliceHat (z s) r k)
      (sliceHat (pd 0 (z s)) t k) t) :=
    ev_forall'.mpr fun s => (hz s).sliceHat_deriv
  filter_upwards [hd] with _ h
  refine OpDerivOn.of_entry ?_ finite_univ
    (fun _ _ => inSupp_univ _) (fun _ _ => inSupp_univ _)
  intro k s t _
  change HasDerivWithinAt (fun r => stack _ r (unit s) k) (stack _ t (unit s) k) _ _
  simp only [stack_unit]
  exact (h s t k).hasDerivWithinAt

theorem stack'_apply {f : Family (Arr NoiseSlot →ₗ[ℂ] V 4 → I → ℂ)}
    (hd : Ev (OpDerivOn univ (stack (fun s => f (unit s))) (stack' (fun s => f (unit s)))))
    {x : Family (Arr NoiseSlot)} (hx : TReg (f x)) (t : Hy ℝ) :
    Ev (stack' (fun s => f (unit s)) t x = sliceHat (pd 0 (f x)) t) := by
  filter_upwards [hd, hx.sliceHat_deriv] with _ h h'
  funext k
  have hh := (h x k t trivial).hasDerivAt Filter.univ_mem
  simp only [stack_apply] at hh
  exact hh.unique (h' t k)

end

namespace Venue.Active

variable [Wave.Data] [Duhamel]
variable [Later] [Wave.API] [Wave.CenterAPI] [PacketAPI] [DuhamelAPI]
variable [HardAPI] [SymbolAPI] [TravelAPI]
variable {v : Family Venue} {δ : ℝ} {u : Hy Seed}

variable (h : Active v δ u) (j : Hy ℤ)
include h

local notation "soundMap" => Score.sound (v.s j) (depth δ) u
local notation "tracks" => Backstage.state (v.stage δ) u j

theorem deriv : Ev (OpDerivOn univ (stack tracks) (stack' tracks)) :=
  stack_deriv fun s => (h.tour j (vol_unit s) _).packet.reg

theorem support : Ev (∀ t, OutSupp (Wave.box v.c N) (stack tracks t)) := by
  have hs : Ev (∀ s t, Supported (Wave.box v.c N) (sliceHat (tracks s) t)) :=
    ev_forall'.mpr fun s => (h.solution j (vol_unit s) _).support
  filter_upwards [hs] with _ h t
  refine out_of_unit fun s => ?_
  rw [stack_unit]
  exact h s t

theorem stack_zero : Ev (stack tracks 0 = (v.s j).first u) := by
  suffices Ev (∀ s, stack tracks 0 (unit s) = (v.s j).first u (unit s)) from
    this.mono tracks_ext
  refine ev_forall'.mpr fun s => ?_
  filter_upwards [(h.solution j (vol_unit s) (steps δ)).initial] with _ hi
  rw [stack_unit]
  rw [analyze_begin] at hi
  exact hi.trans ((v.first_support ..).write _).proj

theorem resonant :
    Resonant v.c ((v.s j).gen u) tracks where
  carried s := h.carried j (vol_unit s)
  deriv := h.deriv j
  support := by
    filter_upwards [h.deriv j, h.support j] with _ hd hs t
    exact ⟨hs t, out_deriv hd hs t⟩
  bound t := .of_ap_one fun x hx =>
    (slice_iff_hat.mp (h.volume j hx _) t).congr (.of_forall (stack_apply soundMap t x).symm)
  packed ht s := ((h.tour j (vol_unit s) _).hits (ht.mono fun ht => cap_sub ht)).packed
  defect {t} ht := by
    refine .of_ap_one fun x hx => ((h.defect_volume j hx ht).trans ?_).congr ?_
    · fgrow [Freq.huge.pos, Freq.large]
    · have hz : TReg (soundMap x) := (h.tour j hx _).packet.reg
      filter_upwards [stack'_apply (f := soundMap) (h.deriv j) hz t] with _ hd
      rw [hat_sub, hat_play, ← stack_apply, ← hd]
      rfl

theorem fitted [Wave.Stitches] (s : Family NoiseSlot) :
    Wave.Fitted v.c N v.d j (v.m j) (v.f j) u.1 (tracks s) :=
  Wave.Stitches.stitch (h.ready j)
    (h.small.metric.mono (fee_radius h.pos).bound) ((h.resonant j).carried s)

theorem music_packet (n : ℕ) (r : PartRole) (s : Family NoiseSlot) :
    Packet N ((v.s j).music n r u (unit s)) := by
  simp only [Score.music_apply]
  exact (h.sing j r).play_packet .one (h.tour j (vol_unit s) n).packet.low

end Venue.Active

/-! ## Stability -/

namespace Venue

def swap [UIdx] (v : Venue) (d : Core) (m : ℤ → Wave.MassSym) : Venue :=
  { v with d, m }

variable [Wave.Data]

theorem G_crateOp [UIdx] (v : Venue) (j : ℤ) (u : Seed) (t : ℝ) :
    (v.s j).G u t =
      crateOp (fence v.c) (op capFreq 0 ((v.s j).gen u t)) := by
  rw [crateOp_eq, hatch_fence]
  rfl

structure Pairing (v : Family Venue) (d : Hy Core) (m : Hy (ℤ → Wave.MassSym))
    (δ : ℝ) (u u' : Hy Seed) : Prop where
  left : Active v δ u
  right : Active (v.swap d m) δ u'
  nudge : Nudge v.d d
  funds (j : Hy ℤ) : Wave.FundsNear v.c (v.m j) (m j)
  fuzz : u.1 ≋ u'.1
  beg : Ev (u.2 = u'.2)

namespace Pairing
variable {v : Family Venue} {d : Hy Core} {m : Hy (ℤ → Wave.MassSym)} {δ : ℝ} {u u' : Hy Seed}
variable (h : Pairing v d m δ u u') (j : Hy ℤ)

local notation "rVenue" => Venue.swap v d m
include h

theorem base : Pairing v d m δ 0 0 :=
  ⟨h.left.base, h.right.base, h.nudge, h.funds, .refl _, .of_forall rfl⟩

variable [Later]

theorem page : (v.s j).page u ≋ ((rVenue).s j).page u' := by
  have hb := h.nudge.launch.add
    (Fuzz.of_eq (h.beg.mono fun e => congrArg Function.uncurry e))
  have he := start_fuzz h.left.valid h.left.launch h.right.launch hb j
  intro z
  change Tiny (dist (strike _ _ _ _ z) (strike _ _ _ _ z))
  simp only [strike_apply]
  exact he _

variable [Wave.API]

theorem all (t : Hy ℝ) :
    (v.s j).gen u t ≋ ((rVenue).s j).gen u' t ∧
      v.jets j u t ≋ (rVenue).jets j u' t ∧
      v.toll j t ≋ (rVenue).toll j t := by
  refine Wave.API.nudge (h.left.ready j) (h.right.ready j) (h.left.fine j)
    (h.right.fine j) h.nudge (h.funds j) ?_ j t
  simpa only [Chart.film_pull] using!
    (h.left.valid.film_good j Wave.enter_width).pull_fuzz h.fuzz

theorem sing (r : PartRole) (t : Hy ℝ) :
    (v.s j).sing r u t ≋ ((rVenue).s j).sing r u' t := by
  cases r with
  | wave => exact Fuzz.clm_pres valueProj.toContinuousLinearMap (h.all j t).2.1
  | mass => exact (h.all j t).2.2

variable [HardAPI]

omit [Wave.API] in
theorem first : DustOp ((v.s j).first u - ((rVenue).s j).first u') := by
  have hd := opening_dust v.c (h.left.tag_bd j) ((h.left.page j).sub (h.right.page j)) .one
    (Fuzz.sub_zero_iff.mpr (h.page j))
  simp only [map_sub] at hd
  simp only [first_eq]
  exact hd

theorem G (t : Hy ℝ) : DustOp ((v.s j).G u t - ((rVenue).s j).G u' t) := by
  have hr := ((h.left.gen j).reg Freq.tame t).sub ((h.right.gen j).reg Freq.tame t)
  have hd := crateOp_bd (S := fence v.c) (hr.op_dust knee_high.scale 0
    (fun x ξ _ => (h.all j t).1.norm_sub (x, ξ)))
  simp only [map_sub] at hd
  simp only [G_crateOp]
  exact hd

variable [PacketAPI] [SymbolAPI]
variable {x : Family (Arr NoiseSlot)} (hx : OBall subpow 1 x 1)
include hx

omit [Wave.API] in
theorem begin :
    (v.s j).beginWith u x ≋ ((rVenue).s j).beginWith u' x := by
  apply ((h.left.hits j hx).packed.reg.fuzz_dist (h.right.hits j hx).packed.reg).mpr
  simp only [analyze_begin]
  exact (h.first j).ap_one (hx.mono subpow_le_poly)

variable [Wave.CenterAPI] [Duhamel] [DuhamelAPI] [TravelAPI]

theorem sound (n : ℕ) :
    (v.s j).sound n u x ≋ ((rVenue).s j).sound n u' x := by
  obtain ⟨_, he⟩ := h.left.evolution j
  obtain ⟨_, he'⟩ := h.right.evolution j
  induction n with
  | zero => simp only [Score.sound_zero]; exact .refl _
  | succ n ih =>
    simp only [Score.sound_succ]
    refine he.solve_fuzz he' (h.left.hits j hx).packed.reg (h.right.hits j hx).packed.reg
      (h.left.source j hx n).packet.low (h.right.source j hx n).packet.low
      (fun t _ => h.base.G j t) (h.begin j hx) ?_
    exact (h.left.extra j).play_fuzz (gain_tame δ) (h.right.extra j)
      (fun t => (h.all j t).1.sub (h.base.all j t).1)
      (h.left.tour j hx n).packet.reg (h.right.tour j hx n).packet.reg ih

theorem music (n : ℕ) (r : PartRole) :
    (v.s j).music n r u x ≋ ((rVenue).s j).music n r u' x := by
  simp only [Score.music_apply]
  exact (h.left.sing j r).play_fuzz .one (h.right.sing j r)
    (h.sing j r) (h.left.tour j hx n).packet.reg
    (h.right.tour j hx n).packet.reg (h.sound j hx n)

end Pairing
end Venue

/-! ## From the torus to the cylinder -/

open Chart

section
variable {c : Hy Chart}

def projector (c : Chart) (j : ℤ) : Film :=
  (c.film j 0 (1/10)).withCut (lamp c)

omit [Freq] in
theorem projector_level (c : Chart) (j : ℤ) : (projector c j).Level :=
  film_level c j 0 (1/10)

omit [Freq] in
theorem solo_push (c : Chart) (j : ℤ) (f : ComplexField) :
    solo c j f = (projector c j).push f :=
  funext fun x => (solo_apply ..).trans ((projector c j).push_apply f x).symm

variable [Later] (hc : Valid c)
include hc

theorem screen_lamp : Screen c.D⁻¹ (lamp c) := by
  refine (hc.screen lamp_width).mul (ξ := fun z => c.damp (z 0)) (fun z => ?_)
  refine NiceAt.one_iff.mpr ((hc.damp_jet z).mono (.of_le
    (.of_forall ((c.damp_pos _).le)) (.of_forall (c.damp_le_one _))))

theorem projector_good (j : Hy ℤ) : Film.Good (projector c j) :=
  (hc.film_good j lamp_width).withCut (screen_lamp hc) (.of_forall (by
    intro
    refine closure_mono ?_
    intro x hx he
    apply hx
    change (c.cut 0 (1/10)) x = 0 at he
    rw [lamp, he, zero_mul]))

theorem chorus_fuzz {f g : Hy (ℤ → ComplexField)} (h : ∀ j : Hy ℤ, f j ≋ g j) :
    chorus c f ≋ chorus c g := by
  intro x
  simp only [chorus_apply, solo_push, dist_eq_norm, ← Finset.sum_sub_distrib]
  apply tiny_norm_hsum ((hc.rows_sub x).mono subpow_le_poly)
  intro j _
  exact ((projector_good hc j).push_fuzz (h j)).norm_sub x

variable [BridgeAPI] {A : Hy ℝ}

theorem solo_stamp (j : Hy ℤ) {f : Hy ComplexField} (hf : Stamp True N f A) :
    CStamp True N (solo c j f) A := by
  simp only [solo_push]
  exact (projector_good hc j).push_stamp hf

theorem chorus_stamp {f : Hy (ℤ → ComplexField)} (hf : ∀ j : Hy ℤ, Stamp True N (f j) A) :
    CStamp True N (chorus c f) A := by
  simp only [chorus_eq_pushes]
  refine .pushes_of_push hc lamp_width fun j => ?_
  simp only [← solo_eq_push]
  exact solo_stamp hc j (hf j)

theorem chorus_bill {I : Hy Type} [Testable I] {τ : Tariff subpow I}
    {f : Family (ℤ → I → ComplexField)} (hf : ∀ j : Hy ℤ, τ.Bill True N (f j) A) :
    τ.CBill True N (fun i => chorus c (fun j => f j i)) A := by
  simp only [chorus_eq_pushes]
  refine Tariff.CBill.pushes_of_push (f := fun j i y => c.damp (y 0) • f j i y)
    hc lamp_width (fun j => ?_)
  simp only [← solo_eq_push, solo_push]
  exact (projector_good hc j).push_bill (.of_forall (projector_level ..)) (hf j)

end

theorem rows_sum {E : Type} [SeminormedAddCommGroup E] [Later] {c : Hy Chart} {A : Hy ℝ}
    (hc : Valid c) (x : Hy (V 4))
    {f : Hy (ℤ → E)} (h : ∀ j : Hy ℤ, ‖f j‖ ≲ₛ A) :
    ‖∑ j ∈ c.rowsAt x, f j‖ ≲ₛ A :=
  .trans (GRel.norm_hsum_const fun j _ => h j) (by ugrow [hc.rows_sub x])

namespace Venue

theorem tame_noise : Tame (noiseWeight N) := Freq.tame.rpow_posBase Freq.huge.pos _

theorem tame_factor : Tame (noiseWeight N / N) := tame_noise.div Freq.tame

theorem factor : noiseWeight N / N ≲ₛ 1 := by
  unfold noiseWeight
  fgrow [Freq.huge.pos, Freq.large]

variable [Wave.Data] [Duhamel]

section
variable [UIdx] (v : Venue) (δ : ℝ) (j : ℤ) (u : Seed) (r : PartRole) (s : NoiseSlot)

theorem emit_eq : (v.stage δ).emit r u j s = (v.s j).music (depth δ) r u (unit s) := rfl

theorem emit_send : (v.stage δ).emit r u j s =
    Wave.send capFreq ((v.s j).sing r u) ((v.stage δ).state u j s) := by
  rw [emit_eq, Score.music_apply, play_send]
  rfl

theorem phrase_send : (v.stage δ).phrase v.c r u j s =
    Wave.see v.c j (Wave.send capFreq ((v.s j).sing r u) ((v.stage δ).state u j s)) := by
  rw [Backstage.phrase, emit_send]
  exact funext fun x => solo_apply ..

theorem field_eq : (v.cast δ).field r u s =
    (noiseWeight N / N) • twiceReal (chorus v.c (fun j => (v.stage δ).emit r u j s)) :=
  Backstage.toTroupe_field ..

end

variable [Later] [Wave.API] [Wave.CenterAPI] [PacketAPI] [DuhamelAPI]
variable [HardAPI] [SymbolAPI] [TravelAPI]
variable {v : Family Venue} {δ : ℝ} {u : Hy Seed}

theorem Pairing.field {d : Hy Core} {m : Hy (ℤ → Wave.MassSym)} {u' : Hy Seed}
    (h : Pairing v d m δ u u') (r : PartRole) (s : Family NoiseSlot) :
    (v.cast δ).field r u s ≋ ((v.swap d m).cast δ).field r u' s := by
  simp only [field_eq]
  have hh := Fuzz.clm_pres twiceRe.toContinuousLinearMap
    (chorus_fuzz h.left.valid (f := fun j => (v.stage δ).emit r u j s)
      (g := fun j => ((v.swap d m).stage δ).emit r u' j s)
      (fun j => h.music j (vol_unit s) (depth δ) r))
  intro x
  simp only [Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact (hh.norm_sub x).mul_left (by fgrow [tame_factor])

namespace Active

variable (h : Active v δ u)
include h

theorem emit_stamp (j : Hy ℤ) (r : PartRole) (s : Family NoiseSlot) :
    Stamp True N ((v.stage δ).emit r u j s) (N ^ (1.5 : ℝ)) := by
  have hp := h.music_packet j (depth δ) r s
  have hs : Slip True N ((v.stage δ).emit r u j s) 1 := by
    refine ⟨Freq.high.scale, .one, hp.bundle, ?_⟩
    simp only [emit_eq, Score.music_apply]
    exact ((h.sing j r).play_slice .one (h.volume j (vol_unit s) _)).trans (by ugrow [])
  simpa only [mul_one, show ((3:ℕ):ℝ)/2 = 1.5 by norm_num] using hs.stamp

variable [BridgeAPI]

theorem field_stamp (r : PartRole) (s : Family NoiseSlot) :
    CStamp True N ((v.cast δ).field r u s) N⁻¹ := by
  simp only [field_eq]
  have hh := chorus_stamp h.valid (f := fun j => (v.stage δ).emit r u j s)
    fun j => h.emit_stamp j r s
  exact ((hh.map twiceRe.toContinuousLinearMap).rsmul (.refl _) tame_factor).trans
    (by unfold noiseWeight; fgrow [Freq.huge.pos]) Freq.tame.inv

theorem field_packet (r : PartRole) (s : Family NoiseSlot) :
    CPacket N ((v.cast δ).field r u s) :=
  (h.field_stamp r s).bundle.packet trivial Freq.high

theorem wave_cd : Ev (∀ s x, x ≠ 0 → ContDiffAt ℝ 2 ((v.cast δ).wave u s) x) :=
  ev_forall'.mpr fun s => ((h.field_stamp .wave s).nice.cd Freq.tame.nz 2).mono
    fun h _ => h.contDiffAt

theorem slot_nice (j : Hy ℤ) (s : Family NoiseSlot) :
    CNice subpow N (N ^ (1.5 : ℝ)) (fun x => (v.stage δ).slot N v.c u j x s) :=
  (solo_stamp h.valid j (h.emit_stamp j .wave s)).nice.phys_inv Freq.high.scale.lower

theorem slot_continuous (j : Hy ℤ) :
    Ev (∀ s, ContinuousOn (fun x => (v.stage δ).slot N v.c u j x s) {x | x ≠ 0}) :=
  ev_forall'.mpr fun s => ((h.slot_nice j s).cd Freq.tame.nz 0).mono fun h _ hx =>
    (h.contDiffAt hx).continuousAt.continuousWithinAt

variable [Wave.Stitches]

omit [BridgeAPI] in
theorem slot (j : Hy ℤ) (s : Family NoiseSlot) (x : Hy (V 4)) :
    ‖(v.stage δ).slot N v.c u j x s -
      Wave.see v.c j (Wave.send capFreq (v.jets j u) ((v.stage δ).state u j s)) x‖
      ≲ₛ N ^ (-500 : ℝ) := by
  simp only [Backstage.slot, phrase_send]
  exact ((h.fitted j s).jet x).trans (by fgrow [Freq.huge.pos, Freq.large])

omit [BridgeAPI] in
theorem local_defect (j : Hy ℤ) (s : Family NoiseSlot) (x : Hy (V 4)) :
    ‖(v.stage δ).localDefect v.c v.d u j s x‖ ≲ₛ N ^ (-500 : ℝ) := by
  simp only [Backstage.localDefect, phrase_send]
  exact ((h.fitted j s).equation x).trans (by fgrow [Freq.huge.pos, Freq.large])

theorem defect (s : Family NoiseSlot) :
    CNice subpow N (N ^ (-500 : ℝ)) ((v.cast δ).defect v.d u s) := by
  have hn := Freq.high.scale.lower
  have hw : CNice subpow N 1 u.1 :=
    (h.small.metric.mono_freq knee_high.scale.tame.nz knee_dist.bound).mono
      (by fgrow [fee_radius h.pos, Freq.large])
  have hl : CNice subpow N (N⁻¹ * N^2) ((v.cast δ).defect v.d u s) :=
    (h.bg.insertOp sharp_le hn hw (h.field_stamp .wave s).nice).add
      ((h.field_stamp .mass s).nice.mono (by fgrow [hn]))
  refine hl.improve hn (by fgrow [Freq.tame, Freq.huge.pos]) fun x => ?_
  have hs := Pay.rsmul factor (Pay.map twiceRe.toContinuousLinearMap
    (rows_sum h.valid x (f := fun j => (v.stage δ).localDefect v.c v.d u j s x)
      fun j => h.local_defect j s x))
  simp only [one_mul] at hs
  refine .trans (.of_ev_eq ?_) hs
  exact h.valid.works.mono fun hc =>
    congrArg norm ((v.stage δ).defect_eq N hc v.d u s le_rfl)

theorem audition (j : Hy ℤ)
    (hs : Shadow v.c v.d j δ u ((v.stage δ).state u j)) :
    Audition v.c v.d j (v.m j) (v.f j) δ u (v.stage δ) where
  fine := h.fine j
  resonant := h.resonant j
  shadow := hs
  wave := .of_forall (fun [_] _ => v.emit_send ..)
  mass := .of_forall (fun [_] _ => v.emit_send ..)
  slot x s := h.slot j s x
  continuous := h.slot_continuous j

end Active
end Venue
end

/-! ## Assembly

The remaining tasks in launching the waves are organized as
estimates on this Picard construction:

* Tame estimates when slots are left open (`MaskKit`).
* The covariance estimate (`ShadowKit`).
* Evaluating the mean for slow backgrounds (`SmoothKit`).
* Stability of the mean in a more stringent norm (`RoughKit`).
-/

section
namespace Venue

open Ultra Micro Render Troupe
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

class MaskKit [Wave.Data] [Duhamel] : Prop where
  prices [Freq] [Later] {v : Family Venue} {δ : ℝ} {T : Hy Type} [∀ [UIdx], Nonempty T]
      {u : Family (T → Seed)} :
    Valid v → 0 < δ → δ < 1 → Batch δ u → OpenEst δ (v.cast δ) u

class ShadowKit [Wave.Data] [Duhamel] : Prop where
  bounds [Freq] [Later] {v : Family Venue} {δ : ℝ} {u : Hy Seed} :
    Active v δ u → ∀ j : Hy ℤ, Shadow v.c v.d j δ u ((v.stage δ).state u j)

class RoughKit [Wave.Data] [Duhamel] : Prop where
  stable [Freq] [Later] {v : Family Venue} {ag δ : ℝ} {u : Hy Seed}
      (hv : Active v δ u) (ha : GoodAg ag) (hd : GoodDelta ag δ)
      (hu : Troupe.Strong δ u) {w : Hy Tensor} (hw : Ev (w = u.1) ∨ Ev (w = 0))
      {B : Hy ℝ} (hB : Ev (N ≤ B)) (π : Penalty v.d B) :
    π.Cost ((v.cast δ).mean v.d w u - (v.cast δ).mean v.d 0 0) (radius N δ)

variable [Wave.Data] [Duhamel]

def Clear [Freq] (v : Family Venue) (ag δ : ℝ) : Prop :=
  ∀ ⦃u : Hy Seed⦄, Slow ag δ u → ∀ x : Hy (V 4),
    ‖(v.cast δ).mean v.d u.1 u x + mist v.d u.1 u.2 x‖ ≲ₛ N ^ (-1.8 : ℝ)

class SmoothKit : Prop where
  mean [Freq] [Later] {K : Hy (Set Core)} (v : Family (Core → Venue))
      (h : ∀ ⦃d : Hy Core⦄, Ev (d ∈ K) → Valid (v d)) :
    ∃ a : ℝ, 0 < a ∧ ∀ ag δ : ℝ, GoodAg ag → ag ≤ a → GoodDelta ag δ →
      ∀ ⦃d : Hy Core⦄, Ev (d ∈ K) → Clear (v d) ag δ

omit [Wave.Data] [Duhamel] in
theorem delta_lt {ag δ : ℝ} (ha : GoodAg ag) (hd : GoodDelta ag δ) :
    δ < 1 := by
  have h := ha.2
  unfold gap at h
  linarith [hd.2]

variable [Wave.API] [Wave.CenterAPI] [Wave.Stitches] [PacketAPI] [HardAPI] [SymbolAPI]
variable [DuhamelAPI] [TravelAPI] [BridgeAPI] [MaskKit] [ShadowKit] [RoughKit]

private theorem package [Freq] [Later] {v : Family Venue} {ag δ : ℝ}
    (hv : Valid v) (ha : GoodAg ag) (hd : GoodDelta ag δ) (hc : Clear v ag δ) :
    GoodOne v.d ag δ (v.cast δ) ∧ Scene v.c v.d v.m v.P δ (v.stage δ) := by
  have g {u : Hy Seed} (hu : Small δ u) : Active v δ u :=
    ⟨hv, hd.1, delta_lt ha hd, hu⟩
  refine ⟨{
    packet := fun r _ hu => (g hu).field_packet r
    defect := fun hu => (g hu).defect
    rough := fun hu => RoughKit.stable (g hu.toSmall) ha hd hu
    smooth := fun hu => hc hu
    batch := fun hu => MaskKit.prices hv hd.1 (delta_lt ha hd) hu
  }, {
    exact := hv.exact δ
    reserve := (hv.reserve δ).mono (fun h => h .wave)
    singer := hv.singer
    ready := hv.ready
    audition := fun hu j => (g hu).audition j (ShadowKit.bounds (g hu) j)
    wave := fun hu => (g hu).wave_cd
  }⟩

theorem Setup.launch [Mass.BrightTheory] [Mass.ForceTheory] [Freq] [Later]
    {K : Hy (Set Core)} {P : Hy ℕ} {op : Hy Divider} {c : Hy Chart}
    {p : Family (Palette NoiseSlot Note)} {ag δ : ℝ}
    (hs : Setup K c P op p) (hg : GoodAg ag) (hδ : GoodDelta ag δ)
    (hc : ∀ ⦃d : Hy Core⦄, Ev (d ∈ K) → Clear (build c P op p d) ag δ) :
    Troupe.Good K P ag δ (fun d => (build c P op p d).cast δ) ∧
      ∀ ⦃d : Hy Core⦄, Ev (d ∈ K) →
        Scene c d (Mass.budget c d (op.face d)) P δ ((build c P op p d).stage δ) := by
  let v : Family (Core → Venue) := build c P op p
  have both {d : Hy Core} (hd : Ev (d ∈ K)) :=
    package (hs.get hd) hg hδ (hc hd)
  refine ⟨{
    exact := hs.exact δ
    reserve := ev_forall.mpr fun _ => ev_imp.mpr fun hd => (hs.get hd).reserve δ
    one := fun _ hd => (both hd).1
    near := ?_
  }, fun _ hd => (both hd).2⟩
  intro d d' u u' hd hd' hn hu hu' hf he
  have h : Pairing (v d) d' (v d').m δ u u' :=
    ⟨⟨hs.get hd, hδ.1, delta_lt hg hδ, hu⟩,
     ⟨hs.get hd', hδ.1, delta_lt hg hδ, hu'⟩, hn, hs.near hd hd' hn, hf, he⟩
  exact h.field

theorem makeLaunch [SmoothKit] [Mass.BrightTheory] [Mass.ForceTheory] : LaunchAPI where
  perform := by
    intro _ _ K P op c hk hc hday ho
    obtain ⟨p, hs⟩ := Setup.choose hk hc hday ho
    let v : Family (Core → Venue) := build c P op p
    obtain ⟨a, ha, hm⟩ := SmoothKit.mean v (K := K) fun _ hd => hs.get hd
    exact ⟨a, ha, fun ag δ hg ht hδ =>
      ⟨(fun d => (v d).stage δ), hs.launch hg hδ (hm ag δ hg ht hδ)⟩⟩

end Venue
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Venue.makeLaunch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
