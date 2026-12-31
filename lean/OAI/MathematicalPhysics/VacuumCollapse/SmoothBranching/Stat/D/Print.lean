module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.StageLight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Stress from the change in the print

Final piece of V.D3. Here we prove rough stability for paired stress,
completing the LaunchAPI proofs.

* `Shutter`: a time cutoff, one around times when charts are used.
  All covariance expansions used for charging are made global after
  this cutoff. `Print.develop` applies it.
* `live`: actual diagonal (with full jet readout symbol at the hard
  cutoff), before chart transfer. `face`: principal print with
  unperturbed classical spectrum (frozen background!) at the clock
  time, and still using full readout symbols. `tilt`: diagonal of
  the covariance difference with leading-order readout.
* After cutoff we have small differences. First `live - face` on
  base data is small. Under rough perturbation the change of
  `live - face` equals `tilt` up to a very small remainder. To
  prove this we use the pulse calculus and horizontal jump bound.
  The change of `face` is faint, meaning small even at the level
  of first derivatives in a slice norm.
* `tilt` itself has the structure required to charge by angular
  division. The slope in time of its covariance, modulo principal
  generator action, is small too.
* Therefore `charge_pair` applies after chart transfer. This pays
  for the change in stress of the photo (developed, transferred
  `live`). The actual paired mean differs very little from this
  stress; this is *also* inexpensive by direct payment. Here we
  never need compact Fourier support of the actual mean.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Set EAlg StageLight
open scoped ContDiff

local notation "N" => Freq.N
local notation "κ" => knee N
local notation "ε" => Freq.N⁻¹
local notation "a₀" => noiseWeight N

/-! ### A final time cut

We use a smooth periodic clock with values always in `propCap`, and a
mask consistent with this clock. This allows us to make comparison
terms global without requiring propagation of the classical spectrum
to later times. No change in the wave itself.
-/

namespace Shutter
open Cyl

def b : ContDiffBump (0 : ℝ) := ⟨0.1105, 0.111, by norm_num, by norm_num⟩
def a : ContDiffBump (0 : ℝ) := ⟨0.11, 0.1105, by norm_num, by norm_num⟩

def mark (t : ℝ) := wrap (n := 1) (fun _ => t) 0
def shade (t : ℝ) := a (mark t)
def tick (t : ℝ) := b (mark t) * mark t

theorem rep (t : ℝ) : ∃ k : ℤ, t + k = mark t := by
  obtain ⟨k,e⟩ := exists_wrap_grid (n := 1) (fun _ => t)
  exact ⟨k 0,congrFun e 0⟩

theorem mark_per : Function.Periodic mark 1 := by
  intro t
  rw [mark,show (fun _ : Fin 1 => t + 1) = (fun _ => t) + grid 1 by ext; simp [grid],
    wrap_grid]; rfl

theorem fog_per : Function.Periodic shade 1 := by intro; rw [shade,shade,mark_per]
theorem tick_per : Function.Periodic tick 1 := by intro; rw [tick,tick,mark_per]

theorem small {c : ContDiffBump (0 : ℝ)} {t : ℝ} (h : c t ≠ 0) : |t| ≤ c.rOut :=
  (lt_of_not_ge fun e => h (c.zero_of_le_dist (by simpa using e))).le

theorem tick_mem (t : ℝ) : tick t ∈ propCap := by
  by_cases h : b (mark t) = 0
  · rw [tick,h,zero_mul]
    exact zero_mem_propCap
  have z : |tick t| ≤ 1/9 := by
    rw [tick,abs_mul,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans ((small h).trans (by norm_num [b]))
  rw [propCap,neg_div]
  exact abs_le.mp z

theorem one_rule (c : ContDiffBump (0 : ℝ)) {t : ℝ} (h : |t| ≤ c.rIn) :
    c t = 1 := c.one_of_mem_closedBall (by simpa)

theorem aperture_settings {c : Chart} (hc : c.Works) {y : V 4} (hy : lamp c y ≠ 0) :
    shade (y 0) = 1 := by
  have g : |y 0| ≤ a.rIn := (aperture hc hy).1.trans (by norm_num [a])
  rw [shade, mark, wrap_eq (by simpa using g.trans_lt (by norm_num [a]))]
  exact one_rule _ g

theorem off {t : ℝ} (h : shade t = 0) : deriv shade t = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun _ => h.symm ▸ a.nonneg)

theorem shift {X : Type} {f : ℝ → X} (p : Function.Periodic f 1)
    {t : ℝ} (h : shade t ≠ 0) : f (tick t) = f t := by
  obtain ⟨k,e⟩ := rep t
  rw [tick,one_rule _ (small h),one_mul,← e]
  simpa using p.int_mul k t

theorem cd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ∀ t, f t ≠ 0 → |t| ≤ 1/4) :
    ContDiff ℝ ∞ (fun t => f (mark t)) := by
  have g : Short (fun x : V 1 => f (x 0)) := by
    intro x h; apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    rintro ⟨_|i,b⟩
    · exact s _ h
    · omega
  exact (g.contDiff_wrap (by fun_prop)).comp (show ContDiff ℝ ∞ (fun t : ℝ => fun _ : Fin 1 => t) by fun_prop)

theorem fog_cd : ContDiff ℝ ∞ shade :=
  cd a.contDiff (fun _ h => (small h).trans (by norm_num [a]))

theorem tick_cd : ContDiff ℝ ∞ tick :=
  cd (b.contDiff.mul contDiff_id)
    (fun _ h => (small (left_ne_zero_of_mul h)).trans (by norm_num [b]))

variable [Freq]

theorem slow {f : ℝ → ℝ} (p : Function.Periodic f 1) (d : ContDiff ℝ ∞ f) :
    Nice subpow 1 1 f := by
  intro t
  let k : Hy ℤ := (rep t).choose
  refine NiceAt.one_iff.mpr ((AllJetAt.comp_add_left (E := ℝ) (Int.cast k)
    (.of_compact (isCompact_Icc (a := -(1/2)) (b := 1/2)) (fun _ _ => d.contDiffAt)
      (.of_forall (fun [_] => ?_)))).congr ?_)
  · rw [add_comm,(rep t).choose_spec]
    exact abs_le.mp ((norm_le_pi_norm _ 0).trans (norm_wrap _))
  · exact .of_forall fun [_] => Filter.Eventually.of_forall fun z =>
      (by dsimp only; rw [add_comm]; symm; simpa using p.int_mul k z)

theorem ticking : Nice subpow 1 1 tick := slow tick_per tick_cd
theorem foggy : Nice subpow 1 1 shade := slow fog_per fog_cd

def veil (y : V 4) := shade (y 0)

theorem veil_stamp [PacketAPI] : Stamp False 1 veil 1 := by
  refine (foggy.comp_clm (ContinuousLinearMap.proj (0 : Fin 4))).stamp .one .one
    (.of_forall fun [_] y k => ?_)
  change shade (y 0 + ↑(k 0)) = _
  simpa using fog_per.int_mul (k 0) (y 0)

variable {f : Hy (ℝ → PS 3 → ℝ)}

theorem tick_sample
    (h : ∀ t : Hy ℝ, Ev (t ∈ propCap) → TCompactBand N 1 1 f t)
    (ξ : Hy (V 3)) :
    Nice subpow 1 1 (fun y : V 4 => f (tick (y 0)) (sp y,ξ)) := by
  intro y
  have r := ticking.comp_clm (ContinuousLinearMap.proj (0 : Fin 4)) y
  let e : Hy (V 4 → ℝ × PS 3) := fun z => (tick (y 0 + z 0)-tick (y 0),sp z,0)
  have a : AllJetAt subpow 1 e 0 := by
    apply AllJetAt.prodMk
    · apply AllJetAt.sub
      · simpa [NiceAt] using r
      · exact .const (ticking.val _)
    · exact ((AllJetAt.id (.const _)).map (spCLM 3)).prodMk .zero
  have z : Ev (e 0 = 0) := .of_forall fun [_] => by simp [e]
  have d := ((h _ (.of_forall (tick_mem (y 0)))).good (sp y) ξ).jet
  simp only [NiceAt]
  simpa [e, sp_add] using a.comp_left (d.congr_point (z.mono Eq.symm))

end Shutter

open Shutter

namespace StageLight

section
variable {E : Type}

def snap (u : ℝ → PS 3 → E) (ξ : V 3) (y : V 4) := u (y 0) (sp y,ξ)

theorem snap_joint (u : ℝ → PS 3 → E) (ξ : V 3) :
    snap u ξ = fun y => asJoint u (y,tx 0 ξ) := by ext; simp [snap,asJoint]

theorem snap_per {u : ℝ → PS 3 → E} (h : Function.Periodic u 1)
    (p : ∀ t ξ, TPer (fun x => u t (x,ξ))) (ξ : V 3) :
    TPer (snap u ξ) := by
  rw [snap_joint]; exact per_asJoint_iff.mpr ⟨h,p⟩ _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Freq]
  {c : Hy Chart} {q A : Hy ℝ} {u : Hy (ℝ → PS 3 → E)}

theorem snap_stamp [PacketAPI] (h : Wave.Narrow c N q A u) (a : Tame A) (s : Scale q)
    (ξ : Hy (V 3)) : Stamp False q (snap u ξ) A := by
  refine Nice.stamp (fun y => ?_) s a (h.per.mono fun p => p ξ)
  simp only [snap_joint]
  exact (good_asJoint.mpr ((h.band _).good _ _)).nice_x

end

end StageLight

/-! ### Comparing the wave diagonal with the principal print -/

namespace Print

open scoped Matrix

variable [Freq]

abbrev Feed := ℝ → Pickup
abbrev Bank := ℝ → ChordOp

section
variable [UIdx]

/-- Left and right factors through an operator. -/
def pair (c : Chart) (u v : Pickup) (C : ChordOp) (x : V 3) : Lens :=
  glimpse N x x ((playOp c 0 u ∘ₗ C) ∘ₗ adj (playOp c 0 v))

/-- And through a symbol. -/
def mark (c : Chart) (u v : Pickup) (b : Voice) (x : V 3) : Lens :=
  readout c x (fun z => u z * b z * (v z)ᴴ)

def diff (c : Chart) (u v : Pickup) (C : ChordOp) (b : Voice) :=
  pair c u v C - mark c u v b

variable (c : Chart) (u v : Pickup) (C : ChordOp) (b : Voice)

/-- Sum splitting to allow a factor with better spatial
derivatives to be placed on the right. -/
theorem pair_diff :
    pair c u u C - pair c v v C =
    pair c u (u-v) C + pair c (u-v) v C := by
  funext x
  simp [pair,adj_sub,LinearMap.comp_sub,LinearMap.sub_comp]

theorem mark_diff :
    mark c u u b - mark c v v b =
    mark c u (u-v) b + mark c (u-v) v b := by
  funext x
  simp [mark,readout,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib,smul_sub]

theorem diff_diff :
    diff c u u C b - diff c v v C b =
    diff c u (u-v) C b + diff c (u-v) v C b := by
  rw [diff,diff,sub_sub_sub_comm,pair_diff,mark_diff,diff,diff]
  abel

theorem split (C₀ : ChordOp) (p : Pickup) :
    diff c u u C b - diff c v v C₀ b - pair c p p (C-C₀) =
    diff c u (u-v) C₀ b + diff c (u-v) v C₀ b +
      (pair c u (u-p) (C-C₀) + pair c (u-p) p (C-C₀)) := by
  rw [← diff_diff, ← pair_diff]
  have z : pair c u u (C-C₀) = pair c u u C - pair c u u C₀ :=
    funext fun x => (capture_sub c x u C C₀).symm
  rw [z]
  unfold diff
  abel

end

section
variable [Later] [SymbolAPI]
variable {c : Hy Chart} {A B R : Hy ℝ}
  {u v : Hy Pickup} {C : Hy ChordOp}

theorem pair_cost (hu : Shell c κ A u) (hv : Shell c κ B v)
    (h : Price c .hs C R) :
    OTor subpow (pair c u v C) (A * R * B) :=
  (((hu.price 0).comp_right h).comp (hv.price 0).star).kernel_diag (light_fence hu.valid)

variable [HardAPI] [PacketAPI]

theorem diff_cost {m : Hy (V 3 → ℝ)} {b : Hy Voice}
    (t : Tone c C b) (mood : Tempo .hs m 1)
    (hu : Shell c κ A u) (hv : Pulse c m B v) :
    OTor subpow (diff c u v C b) (A * B * ε) :=
  ((hu.mul (t.shell.elbow knee_high.lower)).mul hv.star.toShell).middle
    ((t.pair mood hu hv).trans (by ugrow []))
    ((hu.tame.mul hv.tame).mul Freq.tame.inv)

theorem split_cost {m : Hy (V 3 → ℝ)} {b : Hy Voice} {p : Hy Pickup} {C₀ : Hy ChordOp}
    (t : Tone c C₀ b) (mood : Tempo .hs m 1)
    (hu : Shell c κ 1 u) (hv : Shell c 1 1 v) (hp : Shell c κ 1 p)
    (hvu : Pulse c m R (u-v)) (hup : Shell c κ ε (u-p))
    (h : Price c .hs (C-C₀) R) :
    OTor subpow (diff c u u C b - diff c v v C₀ b - pair c p p (C-C₀)) (R * ε) := by
  simp only [split]
  exact (((diff_cost t mood hu hvu).trans (by ugrow [])).add
      ((diff_cost t mood hvu.toShell (hv.pulse mood)).trans (by ugrow []))).add
    (((pair_cost hu hup h).trans (by ugrow [])).add
      ((pair_cost hup hp h).trans (by ugrow [])))

end

abbrev PrintField := V 4 → Lens
abbrev Proxy := ℝ → V 3 → Lens

def shown [UIdx] (u : Feed) (C : Bank) : PrintField :=
  fun y => vivid (sp y) (u (y 0)) (C (y 0))

def positive [UIdx] (c : Chart) (u v : Feed) (b : ℝ → Voice) : PrintField :=
  fun y => mark c (u (y 0)) (v (y 0)) (b (tick (y 0))) (sp y)

omit [Freq] in
def develop : PrintField →ₗ[ℝ] PrintField where
  toFun g y := veil y • g y
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' a g := funext fun y => smul_comm _ a (g y)

structure Reflects (g : Hy PrintField) (P : Hy Proxy) : Prop where
  low : Low N g
  near {t : Hy ℝ} : Ev (t ∈ propCap) → Ev (tick t = t) → (fun x => g (tx t x)) ≋ P t

namespace Reflects

variable {g g' : Hy PrintField} {P P' : Hy Proxy}

theorem sub (h : Reflects g P) (h' : Reflects g' P') : Reflects (g-g') (P-P') where
  low := h.low.sub h'.low
  near ht he := (h.near ht he).sub (h'.near ht he)

theorem slice (h : Reflects g P) {t : Hy ℝ} (ht : Ev (t ∈ propCap)) (he : Ev (tick t = t))
    {R : Hy ℝ} (r : Tame R) (cost : OTor subpow (P t) R) :
    OTor subpow (fun x => g (tx t x)) R := by
  let f : Hy (V 3 → Lens) := fun x => g (tx t x)
  have a : TReg f := h.low.reg.slice t
  have b : OTor subpow (f - P t) R :=
    .of_bound ((a.per.and cost.per).mono fun u => u.1.sub u.2)
      ((a.cont.and cost.continuous).mono fun u => u.1.sub u.2)
      (fun x => by fgrow [(h.near ht he).norm_sub x,r.2])
  simpa using b.add cost

theorem slip [PacketAPI] (h : Reflects g P)
    {R : Hy ℝ} (r : Tame R) (cost : ∀ t : Hy ℝ, Ev (t ∈ propCap) → OTor subpow (P t) R) :
    Slip False N (develop g) R := by
  have z := (Faint.slow veil_stamp).stamp.low
  refine ⟨Freq.high.scale,r,(z.bilinear (.lsmul ℝ ℝ) h.low).bundle,.of_otor fun t => ?_⟩
  change OTor subpow (fun x => shade t • g (tx t x)) R
  by_cases v : Ev (shade t = 0)
  · refine OTor.zero.congr (v.mono fun e => funext fun x => ?_)
    rw [e,zero_smul]; rfl
  have p := ev_not.mpr v
  have ht : Ev (tick t ∈ propCap) := .of_forall (tick_mem _)
  have b := h.slice ht (p.mono fun e => shift tick_per e) r (cost _ ht)
  refine ((b.rsmul (a := shade t) (s := 1)
    (.of_le (.of_forall a.nonneg) (.of_forall a.le_one))).trans (by ugrow [])).congr ?_
  filter_upwards [p,h.low.reg.per] with _ e per
  funext x
  rw [Pi.smul_apply, shift (f := fun t => g (tx t x)) (fun t => clock_step per t x) e]

end Reflects

theorem faint_develop [PacketAPI] {A : Hy ℝ} {g : Hy PrintField} (h : Faint g A) :
    Faint (develop g) A := by
  simpa only [one_mul] using!
    (Faint.slow veil_stamp).bilinear (.lsmul ℝ ℝ) h

variable [PacketAPI] [Later]

theorem faint_positive {A B : Hy ℝ} {c : Hy Chart} (hc : Chart.Valid c)
    {u v : Hy Feed} {b : Hy (ℝ → Voice)}
    (ha : ∀ ξ : Hy (V 3), Faint (snap u ξ) A)
    (hv : ∀ ξ : Hy (V 3), Faint (snap v ξ) B)
    (hb : ∀ ξ : Hy (V 3), Faint (snap (b ∘ tick) ξ) 1) :
    Faint (positive c u v b) (A * B) := by
  let m : Hy (Λ 3 → PrintField) := fun k y =>
    snap u (freq k) y * snap (b ∘ tick) (freq k) y * (snap v (freq k) y)ᴴ
  refine (Faint.samples (v := m) hc ?_).congr (.of_forall fun [_] => funext fun y => ?_)
  · intro k
    simpa only [mul_one] using! ((ha (freq k)).bilinear cmatMulL (hb (freq k))).bilinear
      cmatMulL ((hv (freq k)).map adjCLM)
  · rw [Pi.smul_apply,Finset.sum_apply]; rfl

end Print

open Print

namespace Venue

variable [Freq] [Wave.Data] [Later] [PacketAPI]
    {v : Family Venue} {δ : ℝ} {u : Hy Seed}

namespace Active

variable (h : Active v δ u) (j : Hy ℤ)
include h

theorem bass_faint [TransportAPI] (ξ : Hy (V 3)) :
    Faint (snap ((v.bass j) ∘ tick) ξ) 1 := by
  let r : Hy (ℝ → PS 3 → ℝ) := song v.c N v.d.g v.d.launch j
  have hr (t : Hy ℝ) (ht : Ev (t ∈ propCap)) : TCompactBand N 1 1 r t :=
    h.singer.compact j (ht.mono fun b => cap_sub b)
  have a : Stamp False 1 (snap (r ∘ tick) ξ) 1 :=
    (tick_sample hr ξ).stamp .one .one <|
      (hr 0 (.of_forall zero_mem_propCap)).per.mono fun p =>
        snap_per (tick_per.comp r) (fun _ => p _) ξ
  exact (Faint.slow a).map (ContinuousLinearMap.toSpanSingleton ℝ 1)

local notation "J" => Venue.jets v j
local notation "R" => radius N δ

variable [Wave.API]

local notation "P" => Division.Slot.J (blade v.c N v.d j)

omit [PacketAPI] in
theorem muted : Wave.Narrow v.c N 1 1 (J 0) := by
  simp only [Venue.jets,read_zero]
  exact ((h.law j).base sharp_le le_rfl).2.full.toNarrow

omit [PacketAPI] in
theorem lower_jet : Wave.Narrow v.c N 1 ε (J 0 - P) := by
  simp only [Venue.jets,read_zero]
  exact ((h.law j).base sharp_le le_rfl).2.lower.toNarrow

theorem jet0_faint (ξ : Hy (V 3)) : Faint (snap (J 0) ξ) 1 :=
  .slow (snap_stamp (h.muted j) .one .one _)

variable (pace : Pace v δ j u .hs 1)
include pace

theorem jet_diff_faint (ξ : Hy (V 3)) : Faint (snap (J u - J 0) ξ) R := by
  have r := radius_tame δ
  have a := (snap_stamp (h.deltaJets j) r knee_high.scale ξ).broaden Freq.high.scale
    knee_gap.gap.bound
  refine ⟨a,fun i => ⟨a.scale,r,(a.pd i).bundle,.of_otor fun t => ?_⟩⟩
  obtain ⟨m,b⟩ := pace t
  have cost : OTor subpow m 1 := b.bound
  have d := (a.pd i).low.reg.slice t
  refine (cost.dom_mul (s := R) d.per d.cont (fun x => ?_)).trans (by ugrow [])
  have z := ((h.beat_est j b x ξ).2.1 i).val
  simp only [Real.norm_eq_abs]
  exact z.trans (by ugrow [])

theorem jet_faint (ξ : Hy (V 3)) : Faint (snap (J u) ξ) 1 := by
  refine (((h.jet_diff_faint j pace ξ).trans ?_ .one).add
    (h.jet0_faint j ξ)).congr (.of_forall ?_)
  · have z := gain_small h.pos
    unfold gain at z
    ugrow [z,Freq.large]
  · intro; ext y : 1
    exact sub_add_cancel ..

end Active

section
variable [UIdx] (v : Venue) (δ : ℝ) (j : ℤ) (u : Seed)

def face : PrintField := positive v.c (v.jets j u) (v.jets j u) (v.bass j)

variable [Duhamel]

def live : PrintField := shown (v.jets j u) (v.cloud δ j u)

def tilt : PrintField := shown (blade v.c N v.d j).J (v.cloud δ j u - v.cloud δ j 0)

end

namespace Active

variable (h : Active v δ u) (j : Hy ℤ)
include h
variable [Wave.API]

local notation "J" => Venue.jets v j
local notation "R" => radius N δ
local notation "P" => Division.Slot.J (blade v.c N v.d j)

section
variable [TransportAPI]

theorem face0_faint : Faint (v.face j 0) 1 := by
  simpa only [one_mul] using! faint_positive h.valid
    (h.jet0_faint j) (h.jet0_faint j) (h.bass_faint j)

variable (pace : Pace v δ j u .hs 1)
include pace

theorem face_faint : Faint (v.face j u) 1 := by
  simpa only [one_mul] using! faint_positive h.valid
    (h.jet_faint j pace) (h.jet_faint j pace) (h.bass_faint j)

theorem face_diff_faint : Faint (v.face j u - v.face j 0) R := by
  have e := faint_positive h.valid (h.jet_faint j pace) (h.jet_diff_faint j pace)
    (h.bass_faint j)
  have f := faint_positive h.valid (h.jet_diff_faint j pace) (h.jet0_faint j) (h.bass_faint j)
  simp only [one_mul] at e
  simp only [mul_one] at f
  refine (e.add f).congr (.of_forall fun [_] => funext fun y => ?_)
  exact (congrFun (mark_diff v.c (J u (y 0)) (J 0 (y 0)) (v.bass j (tick (y 0))))
    (sp y)).symm

end

variable [Wave.CenterAPI] [HardAPI] [SymbolAPI] [Duhamel] [DuhamelAPI] [TravelAPI]

local notation "C" => Venue.cloud v δ j

theorem shown_low {p : Hy Feed} (hp : Wave.Narrow v.c N κ 1 p) :
    Low N (shown p (C u)) := by
  let f : Family (NoiseSlot → V 4 → Jets ℂ) := fun s => Wave.send capFreq p (v.z δ j u s)
  have a (s : Family NoiseSlot) : Low N (f s) := by
    have t := h.tour j (vol_unit s) (depth δ)
    simpa only [play_send] using! (hp.play_packet .one t.packet.low).low
  let r : Family (NoiseSlot → PrintField) := fun s y => silkscreen (f s y) (f s y)
  have b : Low N (a₀ ^ 2 • ∑ s, r s) :=
    (Low.hsum (by simp only [Finset.card_univ]; exact (noise_cost.mono subpow_le_poly).trans (by ugrow [Freq.tame.1]))
      (fun s _ => (a s).bilinear silkscreen (a s))).const_smul (tame_noise.1.pow 2 |>.trans (by ugrow []))
  refine b.congr (.of_forall fun [_] => funext fun y => ?_)
  rw [Pi.smul_apply,Finset.sum_apply]
  exact (vivid_eq y p _).symm

theorem showing {p : Hy Feed} (hp : Wave.Narrow v.c N κ 1 p) :
    Reflects (shown p (C u)) (fun t => pair v.c (p t) (p t) (C u t)) where
  low := h.shown_low j hp
  near _ _ x := by
    simp only [shown,sp_tx,tx_zero]
    conv => enter [1,i]; rw [dist_comm,dist_eq_norm]
    exact (hp.shell h.valid knee_gap .one _).print (h.price j _) x

theorem tilting : Reflects (v.tilt δ j u)
    (fun t => pair v.c (P t) (P t) (C u t - C 0 t)) := by
  have p := bend (narrow_J h.toValid j)
  convert (h.showing j p).sub (h.base.showing j p) using 1
  · funext _ y; exact (vivid_sub ..).symm
  · funext _ t x; exact (capture_sub ..).symm

theorem difference (f : Faint (v.face j u) 1) :
    Reflects (v.live δ j u - v.face j u)
      (fun t => diff v.c (J u t) (J u t) (C u t) (v.bass j t)) := by
  have a : Reflects (v.face j u) (fun t => Print.mark v.c (J u t) (J u t) (v.bass j t)) :=
    ⟨f.stamp.low, fun _ he => .of_eq (he.mono fun e => funext fun x => by
      simp [face,positive,e])⟩
  exact (h.showing j (h.jets j)).sub a

variable [TransportAPI] [EgorovAPI] (pace : Pace v δ j u .hs 1)
include pace

theorem small_tilt : Slip False N (develop (v.tilt δ j u)) R := by
  refine (h.tilting j).slip (radius_tame δ) (fun t ht => ?_)
  have p := (bend (narrow_J h.toValid j)).shell h.valid knee_gap .one t
  exact (pair_cost p p (h.jump j pace ht)).trans (by ugrow [])

theorem small_base : Slip False N (develop (v.live δ j 0 - v.face j 0)) ε := by
  refine (h.base.difference j (h.face0_faint j)).slip Freq.tame.inv (fun t ht => ?_)
  obtain ⟨_,m⟩ := pace t
  have p := (h.muted j).shell h.valid Freq.high.gap .one t
  exact (diff_cost (h.tone j ht) m.toTempo
    (p.elbow knee_high.lower) (p.pulse m.toTempo)).trans (by ugrow [])

theorem small_split : Slip False N
    (develop ((v.live δ j u - v.face j u) - (v.live δ j 0 - v.face j 0) - v.tilt δ j u))
    (R * ε) := by
  refine (((h.difference j (h.face_faint j pace)).sub
    (h.base.difference j (h.face0_faint j))).sub (h.tilting j)).slip
    ((radius_tame δ).mul Freq.tame.inv) (fun t ht => ?_)
  obtain ⟨_,m⟩ := pace t
  have d := h.pulse_jets j m
  refine split_cost (h.tone j ht) m.toTempo (h.jet_shell j _)
    ((h.muted j).shell h.valid Freq.high.gap .one t)
    ((bend (narrow_J h.toValid j)).shell h.valid knee_gap .one t)
    d ?_ ((h.jump j pace ht).trans (by ugrow []))
  have g := d.toShell.trans (show R ≲ₛ ε by
    have z := gain_small h.pos
    unfold gain at z
    ugrow [z,Freq.large]) Freq.tame.inv
  simpa only [Pi.sub_apply,sub_add_sub_cancel] using!
    g.add ((bend (h.lower_jet j)).shell h.valid knee_gap Freq.tame.inv t)

end Active
end Venue

/-! ### Horizontal noise correlation -/

namespace Venue

variable [Freq] [Wave.Data] [Duhamel]

section
variable {v : Family Venue} {δ : ℝ} {u : Hy Seed}
variable [Wave.API] [Wave.CenterAPI] [HardAPI] [Later] [PacketAPI] [SymbolAPI]
  [DuhamelAPI] [TravelAPI]

namespace Active

variable (h : Active v δ u) (j : Hy ℤ)
include h

local notation "z" => Venue.z v δ j u

theorem z_low (s : Family NoiseSlot) : Low N (z s) :=
  (h.tour j (vol_unit s) _).packet.low

theorem cloud_per : Ev (Function.Periodic (v.cloud δ j u) 1) := by
  have p : Ev (∀ s, TPer (z s)) := ev_forall'.mpr fun s => (h.z_low j s).reg.per
  refine p.mono fun p t => congrArg gramOp (tracks_ext fun s => ?_)
  rw [stack_unit, stack_unit]
  exact congrArg _ (funext (clock_step (p s) t))

theorem stack_nice (i : Hy (Λ 3 × SymIx)) (s : Family NoiseSlot) :
    Nice subpow N 1 (fun t => Micro.mat (stack z t) i s) := by
  refine Speed.nice ?_ Freq.tame.nz .one (fun t => ?_)
  · obtain ⟨A,a,b⟩ := (h.z_low j s).speed Freq.high.scale
    refine ⟨A,a,(b.sliceHat Freq.tame.nz i).congr (.of_forall fun [_] => funext fun t => ?_)⟩
    change _ = stack _ _ (unit _) _
    rw [stack_unit]; rfl
  · simpa using (h.stack_loud j t).ob.mat_le i s

theorem cloud_speed (i k : Hy (Λ 3 × SymIx)) :
    Speed N (fun t => Micro.mat (v.cloud δ j u t) i k) := by
  let f : Family (NoiseSlot → ℝ → ℂ) :=
    fun s t => Micro.mat (stack z t) i s * star (Micro.mat (stack z t) k s)
  have b (s : Family NoiseSlot) : Nice subpow N (1*1) (f s) :=
    (h.stack_nice j i s).bilinear (.mul ℝ ℂ)
      ((h.stack_nice j k s).map Complex.conjCLE.toContinuousLinearMap)
  refine ((Nice.hsum (f := f) (w := fun _ => 1*1)
    (s := Finset.univ) (fun s _ => b s)).speed ?_).congr
    (.of_forall fun [_] => funext fun t => ?_)
  · simpa only [one_mul,abs_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
      (noise_cost.mono subpow_le_poly).trans (by ugrow [Freq.tame.1])
  · rw [cloud,gramOp,mat_comp_sum (t := univ) (.inr ?_),Finset.sum_apply]
    · simp [mat_adj,f]
      exact Fintype.sum_equiv (Equiv.Set.univ _).symm _ _ (fun _ => rfl)
    · exact outSupp_univ _

end Active
end
end Venue

namespace Shutter
open Division

def light (r t : ℝ) : ℂ := ↑(r * shade t)
def light' (r t : ℝ) : ℂ := ↑(r * deriv shade t)

def frame (r : ℝ) (C : Bank) : Bank := fun t => light r t • C t

section
variable {C D : Bank} (h : OpDerivOn univ C D)
include h

theorem dop_frame (r t : ℝ) :
    dop (frame r C) t = light' r t • C t + light r t • D t := by
  ext x i
  have g : HasDerivAt (light r) (light' r t) t :=
    (((fog_cd.differentiable (by simp) t).hasDerivAt).const_mul r).ofReal_comp
  exact tdiff_eq_of_hasDerivAt (g.mul (hasDerivWithinAt_univ.mp (h x i _ trivial)))

theorem derivative_per (p : Function.Periodic C 1) :
    Function.Periodic D 1 := by
  intro t
  ext x i
  have g (y) := hasDerivWithinAt_univ.mp (h x i y trivial)
  exact ((g (t+1)).comp_add_const t 1).unique (by simpa only [show ∀ t, C (t+1) = C t from p] using g t)

theorem defect_frame (s : Division.Slot) (K r t : ℝ) :
    s.defect K (frame r C) t =
    light' r t • C t + light r t • (D t - action (s.G K t) (C t)) := by
  rw [Slot.defect,sub_sub,dop_frame h]
  change _ - action _ (light r t • C t) = _
  rw [map_smul,smul_sub,← add_sub_assoc]

end

variable [Freq]

theorem diag_frame [UIdx] (s : Division.Slot) (C : Bank) :
    s.diag capFreq (frame (a₀^2) C) = develop (shown s.J C) := by
  funext y
  change physKernelL (sp y) (sp y)
    (_ ∘ₗ (light _ _ • _) ∘ₗ _) = shade (y 0) • (a₀ ^ 2 • physKernelL (sp y) (sp y) _)
  rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul,
    light,mul_comm,Complex.coe_smul, mul_smul]; rfl

variable {r : Hy ℝ}

theorem light_bd (t : Hy ℝ) : ‖light r t‖ ≲ₛ r := by
  simp only [light,Complex.norm_real,norm_mul,Real.norm_eq_abs]
  ugrow [foggy.val t]

theorem light'_bd (t : Hy ℝ) : ‖light' r t‖ ≲ₛ r := by
  have g := ((foggy.fderiv (.of_forall one_ne_zero)).map
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).val t
  simp only [light',Complex.norm_real,norm_mul,Real.norm_eq_abs]
  change |deriv shade t| ≲ₛ _ at g
  ugrow [g]

theorem light_speed (hr : Tame r) : Speed N (light r) := by
  have a : Speed 1 shade := ⟨_,.one,foggy⟩
  have b := a.mono (.of_forall one_ne_zero) Freq.high.lower
  exact ((Speed.const (v := r) (by simp only [Real.norm_eq_abs]; ugrow [hr.1])).bilinear
    (.mul ℝ ℝ) b).map Complex.ofRealCLM

/-- Bulk bound needed inside the aperture. -/
structure Budgeted (C : Hy Bank) (A : Hy ℝ) : Prop where
  per : Ev (Function.Periodic C 1)
  cap {t : Hy ℝ} : Ev (t ∈ propCap) → Bulk subpow rafters .hs (C t) A

variable {A : Hy ℝ} {C D : Hy Bank}

theorem Budgeted.cost (h : Budgeted C A) (t : Hy ℝ) {w : Hy ℂ}
    (hw : ‖w‖ ≲ₛ r) (supp : Ev (shade t = 0 → w = 0)) :
    Bulk subpow rafters .hs (w • C t) (r * A) := by
  refine ((h.cap (.of_forall (tick_mem t))).smul hw).congr ?_
  filter_upwards [supp,h.per] with _ e p
  by_cases v : shade t = 0
  · rw [e v,zero_smul,zero_smul]
  · rw [shift p v]

theorem Budgeted.frame_cost (h : Budgeted C A) (t : Hy ℝ) :
    Bulk subpow rafters .hs (frame r C t) (r * A) :=
  h.cost t (light_bd _) (.of_forall fun [_] z => by simp [light,z])

def gap [UIdx] (s : Division.Slot) (C D : Bank) : Bank :=
  fun t => D t - action (s.G capFreq t) (C t)

open Venue

theorem correlation {s : Hy Division.Slot}
    (h : Budgeted C A) (der : Ev (OpDerivOn univ C D)) (p : Ev (Function.Periodic s.g 1))
    (defect : ∀ t : Hy ℝ, Ev (t ∈ propCap) → Bulk subpow rafters .hs (gap s C D t) A)
    (speed : ∀ i j : Hy (Λ 3 × SymIx), Speed N (fun t => Micro.mat (C t) i j))
    (small : Slip False N (develop (shown s.J C)) A) :
    Division.Slot.Correlation s (frame (a₀^2) C) (a₀ * A) where
  periodic := h.per.mono fun p t => by simp [frame,light,fog_per t,p t]
  capped := ev_forall.mpr fun t => by
    simpa only [Crate,hatch_rafters] using (h.frame_cost (r := a₀^2) t).crate
  speed i j := by
    simp only [frame,mat_smul]
    exact ((light_speed (tame_noise.pow 2)).bilinear (.mul ℝ ℂ)
      (speed i j)).mono Freq.tame.nz (by ugrow [Freq.large])
  tame := tame_noise.mul small.tame
  cost t := (h.frame_cost t).hb.trans (by ugrow [tame_noise.nz])
  defect t := by
    have g : Budgeted (gap s C D) A := by
      refine ⟨?_,fun {_} => defect _⟩
      filter_upwards [der,h.per,p] with _ d f u
      intro t
      simp [gap, derivative_per d f t, f t, Slot.G,u t]
    have b : Bulk subpow rafters .hs (s.defect capFreq (frame (a₀^2) C) t) (a₀^2 * A) :=
      ((h.cost t (light'_bd _) (.of_forall fun [_] z => by simp [light',off z])).add
        (g.frame_cost t)).congr (der.mono fun d => (defect_frame d ..).symm)
    exact b.hb.trans (by ugrow [tame_noise.nz])
  low := by simp only [diag_frame]; exact small.low
  slice := by
    simp only [diag_frame]
    exact small.slice.trans (by unfold bern noiseWeight; ugrow [Freq.huge.pos])

end Shutter

namespace Venue.Active

variable [Freq] [Wave.Data] [Wave.API] [Later] [HardAPI] [SymbolAPI]
variable {v : Family Venue} {δ : ℝ} {u : Hy Seed}
  (h : Active v δ u) (j : Hy ℤ)
include h

local notation "lampSlot" => blade v.c N v.d j
local notation "R" => radius N δ

theorem blade_gap (t : Hy ℝ) :
    Bulk subpow rafters .op ((v.s j).G u t - (blade v.c N v.d j).G capFreq t) 1 := by
  refine (((h.gen_jump j t).wide h.valid).trans (gain_small h.pos).bound).sub_trans ?_
  have s := h.base.gen_shell j t
  simp only [G_play]
  refine Bulk.sub_trans (e := .op) ⟨(((s.price 0).wide h.valid).sub (s.wide 0)).crate, (s.dust 0).pay .one⟩ ?_
  simp only [Division.Slot.G,← map_sub]
  have a := ((h.baseLeft j sharp_le le_rfl).lower.toNarrow.shell
    h.valid Freq.high.gap ?_ t).wide 0
  refine (a.trans h.valid.dSub.1).congr (.of_forall fun [_] => congrArg _ (funext fun z => ?_))
  simp [blade]
  exact ⟨h.valid.dSub.1.mono subpow_le_poly,h.valid.dSub.2.mono subpow_le_poly⟩

variable [PacketAPI] [TransportAPI] [Wave.CenterAPI] [Wave.PolarBase]
  [Duhamel] [DuhamelAPI] [TravelAPI] [EgorovAPI]

theorem corr (pace : Pace v δ j u .hs 1) :
    Division.Slot.Correlation lampSlot
      (frame (a₀^2) (v.cloud δ j u - v.cloud δ j 0)) (a₀ * R) := by
  have budget : Budgeted (v.cloud δ j u - v.cloud δ j 0) R := by
    refine ⟨((h.cloud_per j).and (h.base.cloud_per j)).mono fun p => p.1.sub p.2,?_⟩
    exact fun ht => ((h.jump j pace ht).wide h.valid).trans (by ugrow [])
  refine correlation budget
    (((h.cloud_deriv j).and (h.base.cloud_deriv j)).mono fun p => p.1.sub p.2)
    (slot_good h.toValid j).periodic_g (fun t ht => ?_) (fun i k => ?_)
    (h.small_tilt j pace)
  · have a := (Price.wide ((h.jump_drift j pace).defect ht) h.valid).trans (show R*1 ≲ₛ R by ugrow [])
    unfold Shutter.gap; refine a.sub_trans ?_
    simp only [← action_sub_left]
    exact ((budget.cap ht).act (h.blade_gap j t)).trans (by ugrow [])
  · simp only [Pi.sub_apply,mat_sub]
    exact (h.cloud_speed j i k).sub (h.base.cloud_speed j i k)

end Venue.Active

/-! ### Final charges and assembly -/

theorem shutter_effect {c : Chart} (hc : c.Works) (Y : ℤ → PrintField) :
    album c Y = album c (fun j => develop (Y j)) := by
  funext x
  rw [album_apply,album_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases z : lamp c (c.coords j x) = 0
  · simp [z]
  · change _ = (_ : ℝ) • shade _ • Y j _
    rw [aperture_settings hc z,one_smul]

namespace Venue
variable [Freq] [Wave.Data]

def leading [UIdx] (v : Venue) (u : Seed) :=
  album v.c (fun j => develop (v.face j u))

variable [Duhamel]

def photo [UIdx] (v : Venue) (δ : ℝ) (u : Seed) :=
  album v.c (fun j => develop (v.live δ j u))

def change [UIdx] (v : Venue) (δ : ℝ) (u : Seed) :=
  album v.c (fun j => develop (v.tilt δ j u))

namespace Active
variable [Wave.API] [Later] [HardAPI] [PacketAPI] [SymbolAPI]
  [Wave.CenterAPI] [DuhamelAPI] [TravelAPI] [BridgeAPI]
variable {v : Family Venue} {δ : ℝ} {u : Hy Seed}
  (h : Active v δ u)
include h

local notation "R" => radius N δ

omit [Duhamel] [Wave.API] [Later] [HardAPI] [PacketAPI] [SymbolAPI]
  [Wave.CenterAPI] [DuhamelAPI] [TravelAPI] [BridgeAPI] in
theorem tiny_radius : R ≲ₛ ε := by
  have z := gain_small h.pos
  unfold gain at z
  ugrow [z,Freq.large]

section
variable [Wave.Stitches] {w : Hy Tensor} (hw : CFaint w (radius N δ))

theorem likeness (x : Hy (V 4)) :
    ‖v.picture δ u x - v.photo δ u x‖ ≲ₛ R*ε := by
  refine pay_chain ((h.picture_quality x).trans (by dgrow [freq_hints, freq_le h.upper.le])) ?_
  refine .trans (.of_ev_eq
    (h.valid.works.mono fun g => congrArg (fun z : PrintField =>
      ‖album v.c (v.recording δ u) x - z x‖)
      (shutter_effect g (fun j => v.live δ j u)).symm)) ?_
  simp only [← Pi.sub_apply, ← map_sub]
  refine album_bound h.valid x fun j y _ => ?_
  simp only [Pi.sub_apply,recording,live,shown]
  fgrow [(h.jet_shell j (y 0)).print (h.price j (y 0)) (sp y),((radius_tame δ).mul Freq.tame.inv).2]

include hw

omit [Wave.Stitches] in
theorem mean_low : CLow N ((v.cast δ).mean v.d w u) := by
  refine CBundle.low (tight := False) (CBundle.hsum ?_ fun s _ => ?_)
  · simp only [Finset.card_univ]
    exact (noise_cost.mono subpow_le_poly).trans (by ugrow [Freq.tame.1])
  · have a := h.field_stamp .wave s
    exact (a.quadOp a h.bg (.low Freq.high.scale (.refl _) (.refl _))).bundle.add
      ((hw.stamp.cubicOp a a h.bg (.low Freq.high.scale (.refl _) (.refl _))
        (.low Freq.high.scale (.refl _) (.refl _))).bundle.const_smul (.const 3))

variable [SliceFeeAPI]

theorem retouch (low : CLow N (v.photo δ u)) {B : Hy ℝ}
    (π : Penalty v.d B) (hB : N ≲ₛ B) :
    π.Cost ((v.cast δ).mean v.d w u - printPair (dial v.d w) (v.photo δ u)) R := by
  have r := radius_tame δ
  have t := r.mul Freq.tame.inv
  have f := ((hw.dial_drift h.bg).stamp.trans
    (by ugrow [h.tiny_radius,Freq.large]) .one).add
    (CFaint.slow (h.bg.dial_calm.stamp .one .one)).stamp
  simp only [sub_add_cancel] at f
  have a : CLow N (printPair (dial v.d w) (v.photo δ u)) := by
    obtain ⟨_,g⟩ := low.bundle.exists_stamp Freq.high.scale
    exact (f.bilinear exposeRaw g (.low Freq.high.scale (.refl _) (.refl _))).low
  refine charge_error π hB r
    ((((h.mean_low hw).sub a).nice Freq.high.scale t (fun x => ?_)).stamp Freq.high.scale t).slip
  have g := expose_est (f.nice.val x) (h.likeness x)
  simp only [one_mul,map_sub] at g
  refine .trans (.of_ev_eq ((h.picture_mean δ w u).mono fun e => ?_)) g
  rw [e]; rfl

end

variable [TransportAPI] [Wave.PolarBase] [SliceFeeAPI] [LPAPI] [Division.LocalAPI] [EgorovAPI]

theorem change_cost (hs : Troupe.Strong δ u) {B : Hy ℝ}
    (π : Penalty v.d B) (hB : N ≲ₛ B) :
    π.Cost (printPair (forefront v.d.g) (v.change δ u)) R := by
  have a := angular (s := blade v.c N v.d)
    (T := fun j => frame (a₀^2) (v.cloud δ j u - v.cloud δ j 0))
    h.valid h.bg hB π (fun j => slot_good h.toValid j) (fun j => h.corr j (h.fast j hs))
  simp only [diag_frame] at a
  exact π.trans a (by unfold bern noiseWeight; ugrow [Freq.huge.pos])

variable [Wave.Stitches]

theorem stable (hs : Troupe.Strong δ u) {w : Hy Tensor} (hw : CFaint w R)
    (hz : CFaint (0 : Hy Tensor) R) {B : Hy ℝ} (π : Penalty v.d B) (hB : N ≲ₛ B) :
    π.Cost ((v.cast δ).mean v.d w u - (v.cast δ).mean v.d 0 0) R := by
  have pos0 : CFaint (v.leading 0) 1 :=
    album_faint h.valid (fun j => faint_develop (h.face0_faint j))
  have step : CFaint (v.leading u - v.leading 0) R := by
    simp only [leading,← map_sub]
    apply album_faint h.valid
    intro j
    simp only [Pi.sub_apply,← map_sub]
    exact faint_develop (h.face_diff_faint j (h.fast j hs))
  have small : CSlip False N (v.change δ u) R :=
    album_slip h.valid (fun j => h.small_tilt j (h.fast j hs))
  have b : CSlip False N (v.photo δ 0 - v.leading 0) ε := by
    simp only [photo,leading,← map_sub]
    apply album_slip h.valid
    intro j
    simp only [Pi.sub_apply,← map_sub]
    exact h.small_base j (h.fast j hs)
  have d : CSlip False N
      (v.photo δ u - v.photo δ 0 - v.change δ u - (v.leading u - v.leading 0)) (R*ε) := by
    simp only [photo,leading,Venue.change,← map_sub]
    apply album_slip h.valid
    intro j
    simp only [Pi.sub_apply,← map_sub]
    refine (h.small_split j (h.fast j hs)).congr (.of_forall fun [_] => congrArg _ ?_)
    abel
  have low0 : CLow N (v.photo δ 0) := by simpa using b.low.add pos0.stamp.low
  have low : CLow N (v.photo δ u) := by
    simpa using ((d.low.add step.stamp.low).add small.low).add low0
  have cost := charge_pair h.bg hw h.tiny_radius π hB pos0 step small (h.change_cost hs π hB) b d
  simpa using π.sub (π.add (h.retouch hw low π hB) cost) (h.base.retouch hz low0 π hB)

end Active
end Venue

namespace Venue
section
variable [Freq] [Later] [BridgeAPI] [PacketAPI]
  {δ : ℝ} {u : Hy Seed}

theorem faint_input (h : Troupe.Strong δ u) : CFaint u.1 (radius N δ) := by
  have a := (h.metric.stamp knee_high.scale (radius_tame δ)).broaden
    Freq.high.scale knee_gap.gap.bound
  exact ⟨a,fun i => ⟨a.scale,a.tame,(a.rpd i).bundle,h.gradient i⟩⟩

end

theorem makeRoughKit [Wave.Data] [Duhamel]
    [Wave.API] [Wave.CenterAPI] [Wave.PolarBase] [Wave.Stitches]
    [PacketAPI] [BridgeAPI] [SliceFeeAPI] [LPAPI] [Division.LocalAPI]
    [TransportAPI] [DuhamelAPI] [TravelAPI] [SymbolAPI] [HardAPI] [EgorovAPI] :
    RoughKit where
  stable := by
    intro _ _ _ _ δ _ hv _ _ hu _ hw _ hB π
    have hz : CFaint (0 : Hy Tensor) (radius N δ) :=
      faint_input (u := 0) .zero
    refine hv.stable hu ?_ hz π (.of_le (Freq.huge.pos.mono le_of_lt) hB)
    rcases hw with h|h
    · exact (faint_input hu).congr (h.mono Eq.symm)
    · exact hz.congr (h.mono Eq.symm)

end Venue

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Venue.makeRoughKit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
