module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatEgAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.LaunchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.SeedBounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Bulk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay

/-!
# Choosing the score

The actual launch algorithm (V.D2). We describe its setup for one
background via `Venue`. All the data can be chosen internally from
the background (and globally fixed parameters including a palette).

* Exact choice of Picard iteration, and verification of exact
  properties, e.g. echo identities at a fixed background.
* Basic estimates on the iteration inputs.
* Smooth evolution inputs (`Console`, `ray_budget`, `echo_valid`).
* Hits for sharp propagation across a Duhamel step.
  Frequencies of all hits at a slice are in an age annulus; non-tiny
  positions have reach. Thus Duhamel travel only needs control on
  the good rays. This propagates the same property for the next
  iteration.
* Verification of these properties at launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Micro Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open EAlg Set Troupe

local notation "N" => Freq.N
variable [Freq]

/-- Local background data. -/
structure Venue [UIdx] where
  c : Chart
  d : Core
  m : ℤ → Wave.MassSym
  P : ℕ
  palette : Palette NoiseSlot Note

namespace Venue

def steps (δ : ℝ) : ℕ := ⌈600 / δ⌉₊
def depth (δ : ℝ) : ℕ := steps δ + 1

section

variable [UIdx] (v : Venue)

def pool : Set NoiseSlot := {ω | ω.1 = false}

abbrev read (j : ℤ) (u : Seed) : Tensor := Wave.enter v.c j u.1
abbrev toll (j : ℤ) := Wave.fee v.c N (v.m j)

variable [Wave.Data]

def f (j : ℤ) := Wave.make v.c N v.d j (v.m j)

def jets (j : ℤ) (u : Seed) := (v.f j).J (v.read j u)

def s (j : ℤ) : Score NoiseSlot where
  dye := v.palette.dye j
  tag := v.palette.tag j
  K := capFreq
  box := Wave.box v.c N
  page u := strike v.c N j (v.d.launch + u.2)
  gen u := (v.f j).F (v.read j u)
  sing
    | .wave => fun u => (v.f j).H (v.read j u)
    | .mass => fun _ => v.toll j

variable [Duhamel]

def stage (δ : ℝ) := Score.stage v.s (depth δ)

def cast (δ : ℝ) := (v.stage δ).toTroupe N v.c

end

/-- Properties throughout the algorithm on a fixed background. -/
structure Valid [Wave.Data] (v : Family Venue) : Prop where
  day : Mass.Day v.c v.d
  ready (j : Hy ℤ) : Wave.Ready v.c N v.d (v.m j)
  apart : Ev (∀ x, Backstage.Apart v.P (v.c.rowsAt x))
  coherent : ∃ m : ℕ, Ev (Score.Coherent v.P m pool v.s)

/-- Properties when applying to a small insertion. -/
structure Active [Wave.Data] (v : Family Venue) (δ : ℝ) (u : Hy Seed) : Prop
    extends Valid v where
  pos : 0 < δ
  upper : δ < 1
  small : Small δ u

section

variable [Wave.Data] {v : Family Venue}
namespace Valid
variable (h : Valid v)
include h

theorem valid : Chart.Valid v.c := h.day.valid

theorem bg : Background v.d := h.day.background

theorem tag (j : Hy ℤ) : Ev (Tag (v.s j).dye (Wave.box v.c N) (v.s j).tag) := by
  obtain ⟨_, hc⟩ := h.coherent
  exact hc.mono fun h => h.tags j

theorem alg (j : Hy ℤ) : ∃ m : ℕ, Ev (Score.Algebraic m (v.s j)) := by
  obtain ⟨m, hc⟩ := h.coherent
  exact ⟨m, hc.mono fun h => h.alg j⟩

theorem law [Wave.API] [Later] (j : Hy ℤ) :
    Wave.Law v.c N v.d j (v.m j) (v.f j) :=
  (h.ready j).law j

variable [Duhamel] (δ : ℝ)

theorem exact : ∃ k : ℕ, Ev ((v.stage δ).Exact v.P k) := by
  obtain ⟨m, hc⟩ := h.coherent
  exact ⟨_, hc.mono fun g => g.exact _⟩

theorem reserve : Ev (∀ k u ω, ω.1 = true → (v.cast δ).field k u ω = 0) := by
  obtain ⟨m, hc⟩ := h.coherent
  filter_upwards [hc] with _ g k u ω hω
  exact g.off _ _ _ _ _ (fun e => Bool.noConfusion (hω.symm.trans e))

end Valid

namespace Active
variable {δ : ℝ} {u : Hy Seed} (h : Active v δ u)
include h

theorem base : Active v δ 0 := ⟨h.toValid, h.pos, h.upper, .zero⟩

end Active
end

/-! ## Uniform choice -/

section

def valueProj : Matrix JetIx SymIx ℂ →ₗ[ℝ] Matrix SymIx SymIx ℂ where
  toFun A := Matrix.of fun i a => A (.val, i) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def valuePart : Wave.Synth →ₗ[ℝ] Verse :=
  LinearMap.pi fun t => LinearMap.pi fun z =>
    valueProj ∘ₗ LinearMap.proj z ∘ₗ LinearMap.proj t

variable [Wave.Data] [Wave.API]

def degree : ℕ := Wave.API.poly.choose

variable [UIdx] (v : Venue)

omit [Wave.API] in
theorem sing_wave (j : ℤ) (u : Seed) :
    (v.s j).sing .wave u = valuePart (v.jets j u) := rfl

private theorem algebraic (j : ℤ) : Score.Algebraic degree (v.s j) := by
  have h : LinePoly 1 (v.read j) :=
    LinePoly.linear (Wave.enter v.c j ∘ₗ LinearMap.fst ℝ Tensor Launch)
  obtain ⟨hF, hJ⟩ : LinePoly degree (v.f j).F ∧ LinePoly degree (v.f j).J :=
    Wave.API.poly.choose_spec ..
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((LinePoly.const v.d.launch).add (LinePoly.linear (LinearMap.snd ℝ Tensor Launch))).map
      (strike v.c N j)
  · intro u w
    exact congrArg (fun a => strike v.c N j (v.d.launch + a)) (add_zero u.2)
  · exact (hF.comp h).mono (Nat.mul_one degree).le
  · rintro (_|_)
    · exact ((hJ.comp h).mono (Nat.mul_one degree).le).map valuePart
    · exact LinePoly.const (v.toll j)

theorem coherent (hp : v.palette.Ok v.P (Wave.box v.c N) pool)
    (hd : Loops v.P v.d) (hm : ∀ j k, (v.P : ℤ) ∣ k → v.m (j+k) = v.m j) :
    Score.Coherent v.P degree pool v.s := by
  refine ⟨v.algebraic, hp.tags, hp.disjoint, hp.reserve, ?_⟩
  intro k hk u j
  have he : scroll k v.d = v.d := by
    obtain ⟨i, rfl⟩ := hk
    rw [mul_comm]
    exact hd.scroll_mul i
  have hl : scroll k v.d.launch = v.d.launch := congrArg Core.launch he
  have hf : v.f j = v.f (j+k) := by
    rw [f, f, hm _ _ hk, ← Wave.API.scroll, he]
  have hr (a : Seed) : v.read j (scroll k a) = v.read (j+k) a :=
    Wave.enter_scroll ..
  have hg (a : Seed) : (v.s j).gen (scroll k a) = (v.s (j+k)).gen a := by
    change (v.f _).F _ = (v.f _).F _
    rw [hf, hr]
  refine ⟨(hp.echo _ hk j).symm, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> rw [add_comm k j]
  · change strike _ _ _ (_ + scroll k u.2) = strike _ _ _ _
    rw [← strike_scroll, map_add (scroll k), hl]
  · exact hg u
  · simpa only [map_zero] using hg 0
  · rintro (_|_)
    · change (v.f _).H _ = (v.f _).H _
      rw [hf, hr]
    · exact congrArg (Wave.fee v.c N) (hm _ _ hk).symm

end

end Venue

/-! ## The fence -/

section
variable [UIdx]

open Classical in
def fence (c : Chart) : Finset (Λ 3) :=
  (freqBall 3 (100 * c.buffer * N)).filter fun k => freq k ∈ Wave.ann c N 100

theorem mem_fence {k : Λ 3} {c : Chart} :
    k ∈ fence c ↔ freq k ∈ Wave.ann c N 100 := by
  classical
  rw [fence, Finset.mem_filter, and_iff_right_iff_imp, mem_freqBall]
  intro h
  have hb := Wave.buffer_pos c
  have hl : 0 < rad (freq k) / N := (inv_pos.mpr (by positivity)).trans_le h.1
  have hp : 0 < N := by
    by_contra! hn
    exact (div_nonpos_of_nonneg_of_nonpos (rad_nonneg _) hn).not_gt hl
  exact (norm_le_rad _).trans ((div_le_iff₀ hp).mp h.2)

attribute [irreducible] fence

theorem hatch_fence (c : Chart) :
    hatch (fence c) SymIx = Wave.box c N :=
  Set.ext fun _ => (and_iff_left trivial).trans mem_fence

theorem finite_box (c : Chart) : (Wave.box c N).Finite := by
  rw [← hatch_fence]
  exact finite_hatch ..

end

theorem light_fence [Later] {c : Hy Chart} (hc : Chart.Valid c) :
    LightGate subpow (fence c) :=
  .of_freq fun _ h =>
    (Wave.freq_of_ann hc Freq.high (by norm_num) (h.mono fun h => mem_fence.mp h)).1

namespace Venue

def build [UIdx] (c : Chart) (P : ℕ) (op : Divider) (p : Palette NoiseSlot Note)
    (d : Core) : Venue :=
  ⟨c, d, Mass.budget c d (op.face d), P, p⟩

structure Setup (K : Hy (Set Core)) (c : Hy Chart) (P : Hy ℕ) (op : Hy Divider)
    (p : Family (Palette NoiseSlot Note)) : Prop where
  regime : Regime K P
  valid : Chart.Valid c
  day ⦃d : Hy Core⦄ : Ev (d ∈ K) → Mass.Day c d
  divider : Divider.Good op
  colors : Ev (p.Ok P (Wave.box c N) pool)

namespace Setup
variable [Later] {K : Hy (Set Core)} {c : Hy Chart} {P : Hy ℕ} {op : Hy Divider}

theorem choose (hk : Regime K P) (hc : Chart.Valid c)
    (hd : ∀ ⦃d : Hy Core⦄, Ev (d ∈ K) → Mass.Day c d) (ho : Divider.Good op) :
    ∃ p : Family (Palette NoiseSlot Note), Setup K c P op p := by
  have hf := (light_fence hc).rank SymIx
  simp only [hatch_fence, noiseWeight] at hf
  have hn : Ev ((Real.sqrt ((Wave.box c N).ncard : ℝ))^2 = (Wave.box c N).ncard) :=
    .of_forall (Real.sq_sqrt (Nat.cast_nonneg _))
  obtain ⟨p, hp⟩ := hk.palette (s := Wave.box c N) (.of_forall (finite_box c))
    (by fgrow [hf, hn, Freq.large, Freq.huge.pos])
  exact ⟨p, hk, hc, hd, ho, hp⟩

variable {p : Family (Palette NoiseSlot Note)} (h : Setup K c P op p)
include h

variable [Wave.Data] [Wave.API]

omit [Later] in
theorem coherent : Ev (∀ d ∈ K, Score.Coherent P degree pool (build c P op p d).s) := by
  refine ev_forall.mpr fun d => ev_imp.mpr fun hd => ?_
  filter_upwards [h.colors, h.valid.works, h.regime.loops hd, h.divider.exact]
    with _ hp hc hd ho
  apply Venue.coherent (build c P op p d) hp hd
  intro j k hk
  change Mass.budget _ _ _ _ = Mass.budget _ _ _ _
  rw [← Mass.budget_scroll hc, ← ho.face_scroll]
  change (P : ℤ) ∣ k at hk
  obtain ⟨i, rfl⟩ := hk
  rw [mul_comm, hd.scroll_mul]

omit [Later] in
theorem exact [Duhamel] (δ : ℝ) :
    ∃ n : ℕ, Ev (∀ d ∈ K, Exact P n ((build c P op p d).cast δ)) := by
  refine ⟨Score.degree degree (depth δ + 1), ?_⟩
  filter_upwards [h.coherent, h.valid.works] with _ he hc d hd
  exact ((he d hd).exact _).troupe hc _

variable [Mass.BrightTheory] [Mass.ForceTheory] {d d' : Hy Core}

theorem get (hd : Ev (d ∈ K)) : Valid (build c P op p d) where
  day := h.day hd
  ready j := by
    have g := h.day hd
    exact ⟨g.valid, Freq.high, g.background, g.paid (h.divider.smooth g.background) j⟩
  apart := h.regime.apart_rows h.valid
  coherent := ⟨degree, by filter_upwards [h.coherent, hd] with _ he hd using he d hd⟩

omit [Wave.Data] [Wave.API] in
theorem near (hd : Ev (d ∈ K)) (hd' : Ev (d' ∈ K)) (hn : Nudge d d') (j : Hy ℤ) :
    Wave.FundsNear c ((build c P op p d).m j) ((build c P op p d').m j) := by
  have g := h.day hd
  have g' := h.day hd'
  exact g.payNear g' hn (h.divider.smooth g.background) (h.divider.smooth g'.background)
    (h.divider.near g.background g'.background hn) j

end Setup
end Venue

/-! ## Linear images of generated symbols -/

namespace Wave

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {c : Hy Chart} {p q A : Hy ℝ}

def mapSym (L : E →L[ℝ] F) : Sym E →ₗ[ℝ] Sym F :=
  LinearMap.pi fun t => LinearMap.pi fun z =>
    L.toLinearMap ∘ₗ LinearMap.proj z ∘ₗ LinearMap.proj t

theorem Narrow.mapSym {a : Hy (Sym E)} (h : Narrow c p q A a) (L : E →L[ℝ] F) :
    Narrow c p q A (mapSym L a) where
  per := h.per.mono fun h ξ => (h ξ).map L
  supp := h.supp.mono fun h t z hz => h t z (fun e => hz ((congrArg L e).trans (map_zero _)))
  band t := {
    per := (h.band t).per.mono fun h s ξ => (h s ξ).map L
    good x ξ := AllJetAt.map L ((h.band t).good x ξ)
    supp _ _ hs := (h.band t).supp (hs.mono fun hz =>
      closure_mono (by exact fun _ hm he => hm ((congrArg L he).trans (map_zero _))) hz)
  }

theorem Made.mapSym {u : Hy (Tensor → Sym E)} (h : Made c p A (@u)) (L : E →L[ℝ] F) :
    Made c p A (fun w => mapSym L (u w)) := by
  induction h with
  | start a ha => exact .start _ (ha.mapSym L)
  | @draw u m hu ih =>
    have he [UIdx] (w : Tensor) :
        Wave.mapSym L (Wave.draw p m u w) = Wave.draw p m (fun w => Wave.mapSym L (u w)) w :=
      funext fun _ => funext fun _ => map_smul L ..
    simp only [he]
    exact ih.draw m
  | add _ _ ih jh =>
    simp only [Pi.add_apply, _root_.map_add]
    exact ih.add jh

theorem Generated.mapSym {u : Hy (Tensor → Sym E)} (h : Generated c p A (@u)) (L : E →L[ℝ] F) :
    Generated c p A (fun w => mapSym L (u w)) := by
  obtain ⟨v, k, hv, h⟩ := h
  exact ⟨_, k, hv.mapSym L, h.mono fun h w ha hb => congrArg _ (h w ha hb)⟩

end Wave

namespace Venue

variable [Wave.Data]

def instrument [UIdx] (v : Venue) (j : ℤ) : PartRole → Tensor → Verse
  | .wave => (v.f j).H
  | .mass => fun _ => v.toll j

theorem sing_eq [UIdx] (v : Venue) (j : ℤ) (r : PartRole) :
    (v.s j).sing r = v.instrument j r ∘ v.read j := by cases r <;> rfl

variable [Wave.API] [Later]

theorem Valid.toll {v : Family Venue} (h : Valid v) (j : Hy ℤ) :
    Wave.Narrow v.c N 1 1 (v.toll j) :=
  ((h.law j).fee subpow sharp_le le_rfl).toNarrow

theorem Valid.generated {v : Family Venue} (h : Valid v) (j : Hy ℤ) (r : PartRole) :
    Wave.Generated v.c N 1 (v.instrument j r) := by
  cases r with
  | wave =>
    exact (h.law j).generateJ.mapSym valueProj.toContinuousLinearMap
  | mass =>
    exact ⟨_, 0, .start _ (h.toll j), .of_forall (fun [_] _ _ _ => rfl)⟩

end Venue

/-! ## Rough inputs -/

theorem knee_dist : knee N ≺ₛ N := by dgrow [freq_hints]

theorem knee_gap : Gap N (knee N) := ⟨Freq.high.scale, knee_high.scale, knee_dist⟩

namespace Wave

theorem enter_nice [Later] {c : Hy Chart} {q R : Hy ℝ} {w : Hy Tensor}
    (hc : Chart.Valid c) (hq : Scale q) (hw : CNice subpow q R w) (j : Hy ℤ) :
    Nice subpow q R (enter c j w) := by
  simpa only [Chart.film_pull] using
    (hc.film_good j enter_width).pull_nice le_rfl hq.lower hw

theorem Narrow.via_knee {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Hy Chart} {a : Hy (Sym E)} {A : Hy ℝ} (h : Narrow c N 1 A a) :
    Narrow c N (knee N) A a :=
  ⟨h.per, h.supp, fun t =>
    (h.band t).rescale (Freq.huge.pos.mono fun h => h.ne') ev_one_ne ⟨.rfl, .rfl⟩ knee_high.scale.lower⟩

end Wave

namespace Venue

variable [Wave.Data]

omit [Wave.Data] in
theorem read_zero [UIdx] (v : Venue) (j : ℤ) : v.read j 0 = 0 :=
  map_zero (Wave.enter v.c j)

namespace Active

variable [Later] {v : Family Venue} {δ : ℝ} {u : Hy Seed} (h : Active v δ u) (j : Hy ℤ)
include h

theorem fine :
    Wave.Fine N (knee N) (radius N δ) (v.read j u) :=
  ⟨knee_high.scale, knee_dist, radius_tame _, (fee_radius h.pos).bound,
    Wave.enter_nice h.valid knee_high.scale h.small.metric j,
    .of_forall (Wave.enter_per v.c j u.1)⟩

omit [Later] in
theorem launch : LightCost sharp (v.d.launch + u.2) 1 :=
  h.bg.launch.add (h.small.launch_base h.pos)

variable [Wave.API]

theorem response : Wave.Response v.c N (knee N) (radius N δ) (v.read j u) (v.f j) :=
  (h.law j).response (h.fine j)

theorem gen : Wave.Narrow v.c N (knee N) N ((v.s j).gen u) :=
  (h.response j).F

theorem jets : Wave.Narrow v.c N (knee N) 1 (v.jets j u) :=
  (h.response j).J

theorem sing (r : PartRole) : Wave.Narrow v.c N (knee N) 1 ((v.s j).sing r u) := by
  cases r with
  | wave => exact (h.jets j).mapSym valueProj.toContinuousLinearMap
  | mass => exact (h.toll j).via_knee

theorem extra : Wave.Narrow v.c N (knee N) (N * radius N δ) ((v.s j).extra u) := by
  change Wave.Narrow _ _ _ _ ((v.f j).F (v.read j u) - (v.f j).F (v.read j 0))
  simp only [read_zero]
  exact (h.response j).ΔF

theorem deltaJets : Wave.Narrow v.c N (knee N) (radius N δ) (v.jets j u - v.jets j 0) := by
  simp only [Venue.jets, read_zero]
  exact (h.response j).ΔJ

end Active

/-! ## Smooth inputs and opening up the packet evolution

On the base and on very slow perturbations, we set up Egorov at
the actual metric, with its real transported scalar observable.
For rough perturbations we will always treat covariance variation
from the base, thus no rough Egorov theorem is needed.
-/

structure Tuned (v : Family Venue) (j : Hy ℤ) (u : Hy Seed) (g : Hy Tensor) (F : Hy Launch) :
    Prop where
  singer : Singer v.c N g F
  strike : Ev ((v.s j).page u = strike v.c N j F)
  left : Wave.Left v.c N subpow (Wave.phase v.c N g j) ((v.s j).gen u)
  bright : Wave.Bright v.c N subpow (Wave.plane v.c N v.d j g) (v.jets j u)

structure Console (v : Family Venue) (j : Hy ℤ) (u : Hy Seed) (g : Hy Tensor) (F : Hy Launch)
    (W : Hy Wave.Gen) : Prop extends Tuned v j u g F where
  centered : Wave.Centered v.c N (Wave.phase v.c N g j) ((v.s j).gen u) W

namespace Valid

variable {v : Family Venue} (h : Valid v)
include h

theorem pilot : Chart.Pilot v.c v.d.g := h.day.calibrated.base

theorem singer : Singer v.c N v.d.g v.d.launch := ⟨h.pilot, Freq.huge.pos, h.bg.launch⟩

variable [Later] [Wave.API]

theorem tuned {u : Hy Seed} (hu : SoftSeed u) (j : Hy ℤ) :
    Tuned v j u (v.d.g + u.1) (v.d.launch + u.2) := by
  obtain ⟨hl, hb⟩ := (h.law j).smooth _ sharp_le le_rfl hu.metric
  refine ⟨⟨?_, Freq.huge.pos, h.bg.launch.add hu.launch_base⟩, .of_forall rfl, hl, hb⟩
  refine h.day.calibrated.vary (h.bg.g.add hu.metric_base) fun x => ?_
  simp only [Pi.add_apply, add_sub_cancel_left]
  fgrow [hu.metric.val x, sharp_le, Freq.large]

theorem baseTuned (j : Hy ℤ) : Tuned v j 0 v.d.g v.d.launch := by
  simpa only [Prod.fst_zero, Prod.snd_zero, add_zero] using h.tuned .zero j

theorem baseLeft (j : Hy ℤ) {b : Budget} (hb : sharp ≤ b) (hs : b ≤ subpow) :
    Wave.Left v.c N b (Wave.phase v.c N v.d.g j) ((v.s j).gen 0) := by
  change Wave.Left _ _ _ _ ((v.f j).F (v.read j 0))
  simp only [read_zero]
  exact ((h.law j).base hb hs).1

end Valid

variable {v : Family Venue} {j : Hy ℤ} {u : Hy Seed} {g : Hy Tensor} {F : Hy Launch}

theorem Tuned.console [Later] [Wave.CenterAPI] (h : Tuned v j u g F) :
    ∃ W : Hy Wave.Gen, Console v j u g F W := by
  obtain ⟨W, hW⟩ := Wave.CenterAPI.center h.singer.pilot.valid Freq.high h.left
  exact ⟨W, h, hW⟩

namespace Console

open Chart

variable {W : Hy Wave.Gen} {t s : Hy ℝ} {z : Hy (PS 3)}

local notation "H₀" => v.c.ham g j
local notation "Ω₀" => Wave.box v.c N

variable (h : Console v j u g F W)
include h

theorem valid : Chart.Valid v.c := h.singer.pilot.valid

theorem ring : RingEvolution N Ω₀ W ((v.s j).G u) where
  high := Freq.high
  ring t _ := h.centered.ring t
  gen := h.centered.quant.mono fun he t _ =>
    congrArg (fun T => projOp Ω₀ ∘ₗ T ∘ₗ projOp Ω₀) (he t).symm

theorem smooth : HamSmooth H₀ := h.singer.pilot.smooth j

theorem trip (hs : Ev (s ∈ uIcc 0 t)) (ht : Ev (t ∈ propInterval))
    (hr : Reach v.c s z.1) (hz : ‖z.2‖ ≐[age v.c t] N) : Trip v.c H₀ s z t := by
  refine h.singer.pilot.trip j hs ht hr ?_
  have hn : Ev (‖z.2‖ ≠ 0) := by ugrow [hz, Freq.huge.pos]
  exact hn.mono fun hn => norm_ne_zero_iff.mp hn

variable [Later]

theorem ray_budget {b : Budget} (hb : age v.c t ≤ b) (hb' : b ≤ subpow)
    (hl : Wave.Left v.c N b (Wave.phase v.c N g j) ((v.s j).gen u))
    (hs : Ev (s ∈ uIcc 0 t)) (ht : Ev (t ∈ propInterval))
    (hr : Reach v.c s z.1) (hz : ‖z.2‖ ≐[age v.c t] N) :
    GoodRay b v.c.D N H₀ Ω₀ W s z t := by
  have hm := h.valid.age_le_mid (in_interval_small ht)
  have ha := h.trip hs ht hr hz
  have hfreq {r : Hy ℝ} (hr : Ev (r ∈ uIcc s t)) :
      ‖(ray H₀ s z r).2‖ ≐[b] N ∧ ‖(ray H₀ s z r).2‖ ≐[mid v.c] N := by
    constructor <;> ugrow [hz, ha.freq hr, hb, hm]
  refine ⟨fun _ hr => (hfreq hr).1, ?_, ?_, ?_⟩
  · exact fun _ _ ha₁ ha₂ => ha.flow hb Freq.huge.pos (by ugrow [hb, hz]) ha₁ ha₂
  · intro r hr
    exact Wave.matches_ham h.valid Freq.high (hfreq hr).2
      (h.centered.good b ((sharp_le_age ..).trans hb) hb' hl _ _ (hfreq hr).1)
  · exact fun _ hr => Wave.box_clear h.valid Freq.high (hfreq hr).2

theorem ray_good (hs : Ev (s ∈ uIcc 0 t)) (ht : Ev (t ∈ propInterval))
    (hr : Reach v.c s z.1) (hz : ‖z.2‖ ≐[age v.c t] N) :
    GoodRay subpow 1 N H₀ Ω₀ W s z t :=
  (h.ray_budget (h.valid.age_subpow (in_interval_small ht)) le_rfl h.left hs ht hr hz).rescale
    (h.valid.dPos.mono fun h => h.ne') (Freq.huge.pos.mono fun h => h.ne') h.valid.dSub.1

end Console
end Venue

/-! ## The two-term covariance calculation -/

open Chart

section
variable {t s : Hy ℝ}

omit [Freq] in
theorem prop_between (ht : Ev (t ∈ propInterval)) (hs : Ev (s ∈ uIcc 0 t)) :
    Ev (s ∈ propInterval) := by
  filter_upwards [ht, hs] with _ ht hs
  exact uIcc_subset_Icc (cap_sub zero_mem_propCap) ht hs

theorem age_between {c : Hy Chart} (hc : Valid c) (hs : Ev (s ∈ uIcc 0 t)) :
    age c s ≤ age c t := by
  have he : Ev (|s| ≤ |t|) := hs.mono fun hs => by
    simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hs
  exact hc.age_mono (by ugrow [he])

end

namespace Venue.Console

variable [Later] [Wave.Data] [TransportAPI] [EgorovAPI]
variable {v : Family Venue} {j : Hy ℤ} {u : Hy Seed} {g : Hy Tensor} {F : Hy Launch}
variable {W : Hy Wave.Gen} {t : Hy ℝ} (h : Console v j u g F W)

local notation "H₀" => v.c.ham g j
local notation "Ω₀" => Wave.box v.c N
local notation "q₀" => song v.c N g F j
local notation "r₀" => echoTerm H₀ W 0 q₀

include h

theorem echo_valid (ht : Ev (t ∈ propInterval)) :
    EchoValid N Ω₀ W ((v.s j).G u) H₀ 0 t q₀ r₀ := by
  apply h.ring.two_term h.smooth (.of_forall (cap_sub zero_mem_propCap)) ht
  · exact fun _ hs => h.singer.compact _ (prop_between ht hs)
  · exact (h.singer.transport j).mono fun he s _ => he s
  · intro s _ z hz
    obtain ⟨-, hr, hf⟩ := h.singer.origin hz
    exact h.ray_good (.of_forall left_mem_uIcc) ht hr
      (by ugrow [hf, sharp_le_age v.c t])

private theorem echo_origin (ht : Ev (t ∈ propInterval)) {z : Hy (PS 3)}
    (hz : Ev ((t, z) ∈ tsupport (Function.uncurry r₀))) :
    Ev (z.2 ≠ 0) ∧ Reach v.c 0 (ray H₀ t z 0).1 ∧
      ‖(ray H₀ t z 0).2‖ ≐[age v.c t] N := by
  obtain ⟨hn, hs⟩ := ev_and.mp (((h.echo_valid ht).support.and hz).mono fun p => p.1 z p.2)
  obtain ⟨s, hs⟩ := ev_exists.mp hs
  obtain ⟨-, hr, hf⟩ := h.singer.origin (ev_and.mp hs).2
  have he : Ev (ray H₀ s (ray H₀ t z s) 0 = ray H₀ t z 0) := by
    filter_upwards [hn, h.smooth 4] with _ hn hh
    have ha : Hamilton univ 3 H₀ := ⟨isOpen_univ, isPreconnected_univ, by decide, hh⟩
    exact ha.ray_ray trivial hn trivial trivial
  exact ⟨hn, hr.congr (.of_forall rfl) (he.mono fun he => by rw [he]),
    by ugrow [hf, he.mono (fun e => congrArg (fun z => ‖z.2‖) e), sharp_le_age v.c t]⟩

theorem echo_supp (ht : Ev (t ∈ propInterval)) {z : Hy (PS 3)}
    (hz : Ev ((t, z) ∈ tsupport (Function.uncurry r₀))) :
    ‖z.2‖ ≐[age v.c t] N := by
  obtain ⟨hn, hr, hf⟩ := h.echo_origin ht hz
  have hz' := (h.trip (.of_forall left_mem_uIcc) ht hr hf).freq (.of_forall right_mem_uIcc)
  have he : Ev (‖(ray H₀ 0 (ray H₀ t z 0) t).2‖ = ‖z.2‖) := by
    filter_upwards [hn, h.smooth 4] with _ hn hh
    have ha : Hamilton univ 3 H₀ := ⟨isOpen_univ, isPreconnected_univ, by decide, hh⟩
    rw [ha.ray_back trivial hn trivial]
  ugrow [hf, hz', he]

/-- On the base background, one extra symbol estimate on the generator
pays for sharp control of the first imaginary correction. -/
theorem echo_good (ht : Ev (t ∈ propInterval))
    (hl : Wave.Left v.c N (age v.c t) (Wave.phase v.c N g j) ((v.s j).gen u))
    (x ξ : Hy (V 3)) :
    TGoodAt (age v.c t) v.c.D N 1 N⁻¹ r₀ t x ξ := by
  by_cases hz : Ev ((t, x, ξ) ∈ tsupport (Function.uncurry r₀))
  · obtain ⟨hn, hr, hf⟩ := h.echo_origin ht hz
    have hb := h.valid.age_subpow (in_interval_small ht)
    exact (h.echo_valid ht).fine hb (h.valid.dPos.mono fun h => h.ne')
      (by simpa only [sub_zero] using h.valid.elapsed t) (z := (x, ξ)) hn
      (h.ray_budget le_rfl hb hl (.of_forall left_mem_uIcc) ht hr hf)
      fun s hs => (h.singer.good j (prop_between ht hs) _ _).mono_budget (age_between h.valid hs)
  · exact TGoodAt.zero.congr
      ((ev_not.mpr hz).mono fun hz => notMem_tsupport_iff_eventuallyEq.mp hz)

end Venue.Console

/-! ## Sharp-frequency travel for individual packets -/

structure Hits (c : Hy Chart) (t : Hy ℝ) (z : Hy Prelude) : Prop where
  packed : Packed (age c t) N z
  reach {x : Hy (V 3)} : ¬ Tiny ‖z x‖ → Reach c t x

structure Tour (c : Hy Chart) (z : Hy ComplexField) : Prop where
  packet : Packet N z
  hits {t : Hy ℝ} : Ev (t ∈ propInterval) → Hits c t (fun x => z (tx t x))

section
variable {c : Hy Chart} {t s : Hy ℝ} {a : Hy Prelude} {f : Hy ComplexField}

theorem Hits.zero : Hits c t 0 :=
  ⟨.zero, fun hx => (hx (by simp only [Pi.zero_apply, norm_zero]; fgrow [])).elim⟩

theorem Tour.zero : Tour c 0 := ⟨.zero, fun _ => .zero⟩

theorem Hits.fuzz [PacketAPI] {w : Hy Prelude}
    (ha : Hits c s a) (hw : TReg w) (he : a ≋ w) : Hits c s w :=
  ⟨ha.packed.fuzz hw he, fun {x} hx => ha.reach fun ht => hx (by
    have hl : Ev (‖w x‖ ≤ ‖a x‖ + dist (a x) (w x)) :=
      .of_forall (by intro; rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub ..)
    fgrow [hl, he x, ht])⟩

variable [Later]

private theorem hits_halo (hc : Valid c) (hs : Ev (s ∈ uIcc 0 t)) (ht : Ev (t ∈ propInterval))
    (ha : Hits c s a) {z : Hy (PS 3)} (hz : PhaseHalo N a z) :
    Reach c s z.1 ∧ ‖z.2‖ ≐[age c t] N := by
  obtain ⟨⟨x, hx, hxz⟩, k, hk, hkz⟩ := hz
  refine ⟨(ha.reach hx).near hc (by fgrow []) hxz, norm_of_gap (x := freq k) ?_ ?_⟩
  · ugrow [ha.packed.spect hk, age_between hc hs]
  · have e : Ev (‖z.2 - freq k‖ = ‖freq k - z.2‖) := .of_forall (norm_sub_rev ..)
    ugrow [e, hkz, hc.age_subpow (in_interval_small ht)]

private theorem hits_depart (hc : Valid c) (ha : Hits c 0 a) (hf : Tour c f)
    (ht : Ev (t ∈ propInterval)) {z : Hy (PS 3)} (hd : Departure N a f t s z) :
    Ev (s ∈ uIcc 0 t) ∧ Reach c s z.1 ∧ ‖z.2‖ ≐[age c t] N := by
  rcases hd with ⟨he,hz⟩ | ⟨hs,hz⟩
  · obtain ⟨hr,hf⟩ := hits_halo hc (.of_forall left_mem_uIcc) ht ha hz
    change Ev (s = 0) at he
    exact ⟨he.mono (fun e => by rw [e]; exact left_mem_uIcc),
      hr.congr (he.mono Eq.symm) (.of_forall rfl), hf⟩
  · exact ⟨hs, hits_halo hc hs ht (hf.hits (prop_between ht hs)) hz⟩

end

private theorem freq_close {x y : Hy (V 3)} {b : Budget} (hb : b ≤ subpow)
    (hx : ‖x‖ ≐[b] N) (he : ‖x - y‖ ≺ₛ N ∨ ‖x + y‖ ≺ₛ N) :
    ‖y‖ ≐[b] N := by
  have aux (z : Hy (V 3)) (he : ‖x - z‖ ≺ₛ N) : ‖z‖ ≐[b] N := by
    have h : Ev (‖z - x‖ = ‖x - z‖) := .of_forall (norm_sub_rev ..)
    apply norm_of_gap hx
    ugrow [h, he, hb]
  rcases he with h|h
  · exact aux y h
  · simpa only [norm_neg] using aux (-y) (by simpa only [sub_neg_eq_add])

namespace Venue.Valid

variable [Later] [Wave.Data] [Wave.API] [Wave.CenterAPI]
variable {v : Family Venue} (h : Valid v) (j : Hy ℤ)
include h

theorem evolution :
    ∃ W : Hy Wave.Gen, RingEvolution N (Wave.box v.c N) W ((v.s j).G 0) := by
  obtain ⟨W, hc⟩ := (h.baseTuned j).console
  exact ⟨W, hc.ring⟩

variable [Duhamel] [DuhamelAPI] [TravelAPI]

theorem solve_tour {a : Hy Prelude} {f : Hy ComplexField}
    (ha : Hits v.c 0 a) (hf : Tour v.c f) :
    Tour v.c (Duhamel.solve (Wave.box v.c N) ((v.s j).G 0) (a, f)) := by
  obtain ⟨W, hc⟩ := (h.baseTuned j).console
  have hp := (hc.ring.solution ha.packed.reg hf.packet.low).packet
  refine ⟨hp, fun {t} ht => ?_⟩
  have hh := hc.ring.travel hc.smooth ha.packed.reg hf.packet.low ht (fun _ _ hd => by
    obtain ⟨hs, hr, hz⟩ := hits_depart h.valid ha hf ht hd
    exact hc.ray_good hs ht hr hz)
  refine ⟨⟨hp.reg.slice t, ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨s, z, hd, he⟩ := hh.spect hk
    obtain ⟨hs, hr, hz⟩ := hits_depart h.valid ha hf ht hd
    have hz' := (hc.trip hs ht hr hz).freq (.of_forall right_mem_uIcc)
    exact freq_close (h.valid.age_subpow (in_interval_small ht)) (by ugrow [hz', hz]) he
  · intro x hx
    obtain ⟨s, z, hd, he⟩ := hh.pos hx
    obtain ⟨hs, hr, hz⟩ := hits_depart h.valid ha hf ht hd
    exact ((hc.trip hs ht hr hz).reach (.of_forall right_mem_uIcc)).near
      h.valid (by fgrow []) he

end Venue.Valid

/-! ## Playing -/

omit [Freq] in
theorem play_apply {I J : Type} [Fintype I] (K : ℝ) (a : ℝ → MSym 3 I J)
    (f : V 4 → I → ℂ) : play K a f =
      fun y => act K 0 (a (y 0)) (fun x => f (tx (y 0) x)) (sp y) := by
  funext y
  exact (congrArg (play K a f) (tx_sp y)).symm.trans (play_tx ..)

namespace Wave.Narrow

variable {I J : Type} [Fintype I] [Fintype J]
variable {c : Hy Chart} {A : Hy ℝ}
variable {a : Hy (ℝ → MSym 3 I J)}
variable (ha : Narrow c N (knee N) A a) (hA : Tame A)
include ha hA

theorem reg (t : Hy ℝ) : SymReg (knee N) (a t) :=
  ((ha.band t).slice.band Freq.high.scale knee_high.scale hA).reg

theorem op_bd [SymbolAPI] (t : Hy ℝ) (θ : ℝ) :
    OBd subpow 1 1 (op capFreq θ (a t)) A :=
  ((ha.band t).slice.band Freq.high.scale knee_high.scale hA).op_bd knee_gap hA
    ((ha.band t).slice.concentrated) θ

theorem joint : Band N (knee N) A (asJoint a) := by
  refine TCompactBand.band_joint ha.band ?_ Freq.high.scale knee_high.scale hA
  filter_upwards [ha.per] with _ hp t
  funext z
  rcases z with ⟨x, ξ⟩
  have e : tx t x + grid (Pi.single 0 1) = tx (t + 1) x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [grid]
  simpa only [e, tx_zero, sp_tx] using hp ξ (tx t x) (Pi.single 0 1)

variable [PacketAPI] [HardAPI]

theorem play_packet {f : Hy (V 4 → I → ℂ)} (hf : Low N f) :
    Packet N (play capFreq a f) := by
  have hl : Low N (play capFreq a f) := by
    simp only [play_apply]
    exact (ha.joint hA).reg.act_joint_low knee_high.scale knee_dist.bound Freq.high.cap 0 hf
  apply hl.packet_of_slice
  intro t
  simp only [play_tx]
  exact (ha.reg hA t).act_packet_of_concentrated knee_gap
    (ha.band t).slice.concentrated 0 (hf.reg.slice t)

theorem play_fuzz {f g : Hy (V 4 → I → ℂ)} {a' : Hy (ℝ → MSym 3 I J)}
    (ha' : Narrow c N (knee N) A a') (he : ∀ t : Hy ℝ, a t ≋ a' t)
    (hf : TReg f) (hg : TReg g) (he' : f ≋ g) :
    play capFreq a f ≋ play capFreq a' g := by
  simp only [play_apply]
  intro y
  let t : Hy ℝ := y 0
  have h := (ha.reg hA t).act_fuzz knee_high.scale 0 (hf.slice t) (hg.slice t) (fun x => he' _)
  exact (h.trans ((ha.reg hA t).act_left_fuzz (ha'.reg hA t) knee_high.scale (hg.slice t)
    (fun _ _ _ _ => by simp only [← dist_eq_norm]; exact he t _))) (sp y)

end Wave.Narrow

theorem Tour.play [PacketAPI] [HardAPI] [SymbolAPI] [Later]
    {c : Hy Chart} {A : Hy ℝ} {a : Hy Verse} {f : Hy ComplexField}
    (hc : Valid c) (ha : Wave.Narrow c N (knee N) A a) (hA : Tame A)
    (hf : Tour c f) : Tour c (play capFreq a f) := by
  refine ⟨ha.play_packet hA hf.packet.low, fun {t} ht => ?_⟩
  simp only [play_tx]
  have hh := hf.hits ht
  have hb := hc.age_subpow (in_interval_small ht)
  refine ⟨(ha.reg hA t).act_packed knee_high.scale knee_dist hb 0 hh.packed, ?_⟩
  intro x hx
  by_contra hn
  apply hx
  apply (ha.band t).slice.ballSym.left_point_tiny Freq.high.scale knee_high.scale hA hh.packed.reg
  intro y hy
  by_contra hv
  exact hn ((hh.reach hv).near hc (by fgrow []) (by fgrow [hy, Freq.large]))

/-! ## Opening notes -/

section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Freq] [Fintype I] in
theorem rowId_apply {n : ℕ} (a : PS n → ℝ) (z : PS n) :
    rowId (ι := I) a z = a z • 1 := rfl

theorem rowId_compact {a : Hy (PS 3 → ℝ)} {p q A : Hy ℝ}
    (ha : CompactBand p q A a) :
    CompactBand p q A (rowId (ι := I) a) :=
  ha.map (ContinuousLinearMap.toSpanSingleton ℝ (1 : Matrix I I ℂ))

end

section

def opening [UIdx] (c : Chart) (tag : Op NoiseSlot Note) :
    (PS 3 → ℝ) →ₗ[ℝ] Op NoiseSlot Note where
  toFun a := boxGen capFreq (Wave.box c N) (rowId a) ∘ₗ tag
  map_add' _ _ := by rw [map_add, map_add, LinearMap.add_comp]
  map_smul' r _ := by rw [map_smul, LinearMap.map_smul_of_tower, LinearMap.smul_comp]; rfl

theorem opening_eq [UIdx] (c : Chart) (tag : Op NoiseSlot Note) (a : PS 3 → ℝ) :
    opening c tag a = boxGen capFreq (Wave.box c N) (rowId a) ∘ₗ tag := rfl

theorem opening_support [UIdx] (c : Chart) (tag : Op NoiseSlot Note) (a : PS 3 → ℝ) :
    OutSupp (Wave.box c N) (opening c tag a) :=
  (box_boxGen _ _ (rowId a)).out.comp tag

theorem opening_analyze [UIdx] (c : Chart) (tag : Op NoiseSlot Note)
    (a : PS 3 → ℝ) (x : Arr NoiseSlot) :
    vanalyze (vsynth (opening c tag a x)) = opening c tag a x :=
  vanalyze_vsynth' (((opening_support ..).write x).finSupp (finite_box c)).summable

theorem Venue.first_eq [Wave.Data] [UIdx] (v : Venue) (j : ℤ) (u : Seed) :
    (v.s j).first u = opening v.c (v.s j).tag ((v.s j).page u) := rfl

private theorem opening_realize [UIdx] {c : Chart} {tag : Op NoiseSlot Note}
    (ht : OutSupp (Wave.box c N) tag) (a : PS 3 → ℝ) (x : Arr NoiseSlot) :
    vsynth (opening c tag a x) =
      realize (projOp (Wave.box c N)) (act capFreq (1/2) (rowId a) (vsynth (tag x))) := by
  have h := ht.write x
  rw [realize_apply, vanalyze_act, vanalyze_vsynth' (h.finSupp (finite_box c)).summable]
  conv_rhs => rw [← h.proj]
  rfl

attribute [irreducible] opening

variable {c : Hy Chart} {tag : Family (Op NoiseSlot Note)}

theorem opening_bd [PacketAPI] [SymbolAPI] [Later] (hc : Valid c)
    (ht : OBd subpow 1 1 tag 1)
    {a : Hy (PS 3 → ℝ)} {A : Hy ℝ} (ha : CompactBand N 1 A a) (hA : Tame A) :
    OBd subpow 1 1 (opening c tag a) A := by
  simp only [opening_eq]
  have hb := (rowId_compact (I := SymIx) ha).band Freq.high.scale .one hA
  exact ((hb.boxGen_bd Freq.high.gap hA (Wave.box_gate hc Freq.high)).comp ht).trans (by ugrow [])

theorem opening_crateOp [UIdx] (c : Chart) (tag : Op NoiseSlot Note) (a : PS 3 → ℝ) :
    opening c tag a =
      crateOp (fence c) (op capFreq (1/2) (rowId a)) ∘ₗ tag := by
  rw [opening_eq, crateOp_eq, hatch_fence]
  rfl

theorem opening_dust [HardAPI] (c : Hy Chart) (ht : OBd subpow 1 1 tag 1)
    {a : Hy (PS 3 → ℝ)} {A : Hy ℝ} (ha : CompactBand N 1 A a) (hA : Tame A)
    (he : a ≋ 0) :
    DustOp (opening c tag a) := by
  have hb := (rowId_compact (I := SymIx) ha).band Freq.high.scale .one hA
  have hd := hb.reg.op_dust .one (1/2) fun x ξ _ => by
    simp only [rowId_apply, norm_smul]
    fgrow [he.norm (x, ξ)]
  simp only [opening_crateOp]
  exact ((crateOp_bd hd).comp (ht.mono subpow_le_poly)).trans (by ugrow [])

end

section
variable [Later] [PacketAPI] [HardAPI] [SymbolAPI]
variable {c : Hy Chart} {F : Hy Launch}

private theorem strikeHits (hc : Valid c) (hF : LightCost sharp F 1)
    (j : Hy ℤ) {f : Hy Prelude} (hf : Packet N f) :
    Hits c 0 (act capFreq (1/2) (rowId (strike c N j F)) f) := by
  let a : Hy (MSym 3 SymIx SymIx) := rowId (strike c N j F)
  have hb : Band N 1 1 a :=
    (rowId_compact ((hF.mono sharp_le).compact_strike hc Freq.huge.pos j)).band
      Freq.high.scale .one .one
  have support (x ξ : Hy (V 3)) (hv : ¬ Tiny ‖a (x, ξ)‖) :
      Reach c 0 x ∧ ‖ξ‖ ≐[age c 0] N := by
    have hm : Ev ((x, ξ) ∈ tsupport (strike c N j F)) :=
      (visible_ne_zero hv).mono fun h => subset_tsupport _ (fun he => h (by
        rw [show a _ = _ from rowId_apply _ _, he, zero_smul]))
    obtain ⟨hr, hu⟩ := hF.supp_strike hc Freq.huge.pos hm
    exact ⟨hr, by ugrow [hu, sharp_le_age c 0]⟩
  have hs := hc.age_subpow (t := 0) (by ugrow [])
  refine ⟨⟨hb.reg.act_reg .one _ hf.reg, ?_⟩, ?_⟩
  · intro k hk
    obtain ⟨_, x, ξ, -, h, -, -, he⟩ := hb.reg.act_foot .one _ hf.reg hk
    apply freq_close hs (support x ξ h).2
    rcases he with he|he
    · left; fgrow [he, Freq.large]
    · right; fgrow [he, Freq.large]
  · intro x hx
    by_contra hn
    apply hx
    apply hb.reg.act_point_tiny Freq.high.gap .one (hb.on_packet hf Freq.high.scale)
    intro k _ y ξ hy _
    by_contra hv
    exact hn ((support y ξ hv).1.near hc (by fgrow []) (by fgrow [hy, Freq.large]))

end

namespace Venue

variable [Wave.Data]

theorem first_support [UIdx] (v : Venue) (j : ℤ) (u : Seed) :
    OutSupp (Wave.box v.c N) ((v.s j).first u) := by
  rw [first_eq]; exact opening_support ..

theorem analyze_begin [UIdx] (v : Venue) (j : ℤ) (u : Seed) (x : Arr NoiseSlot) :
    vanalyze ((v.s j).beginWith u x) = (v.s j).first u x :=
  vanalyze_vsynth' ((((v.first_support ..).write x).finSupp (finite_box v.c)).summable)

variable {v : Family Venue}

theorem Valid.tag_bd (h : Valid v) (j : Hy ℤ) : OBd subpow 1 1 (v.s j).tag 1 :=
  ⟨1, (h.tag j).mono Tag.bd, .rfl⟩

namespace Active
variable [Later] {δ : ℝ} {u : Hy Seed} (h : Active v δ u) (j : Hy ℤ)
include h

theorem page : CompactBand N 1 1 ((v.s j).page u) :=
  (h.launch.mono sharp_le).compact_strike h.valid Freq.huge.pos j

variable [PacketAPI] [SymbolAPI]

theorem first_bd : OBd subpow 1 1 ((v.s j).first u) 1 := by
  simp only [first_eq]
  exact opening_bd h.valid (h.tag_bd j) (h.page j) .one

theorem hits [HardAPI] {x : Family (Arr NoiseSlot)} (hx : OBall subpow 1 x 1) :
    Hits v.c 0 ((v.s j).beginWith u x) := by
  have gate := Wave.box_gate h.valid Freq.high
  let f : Hy Prelude := vsynth ((v.s j).tag x)
  have hf : Packet N f :=
    gate.packet Freq.high ((h.tag j).mono fun h => h.out.write _)
      (((h.tag_bd j).ap_one hx).mono subpow_le_poly)
  let g : Hy Prelude := act capFreq (1/2) (rowId ((v.s j).page u)) f
  have hg : Hits v.c 0 g := strikeHits h.valid h.launch j hf
  refine hg.fuzz ?_ (.symm (Fuzz.trans (g := realize (projOp (Wave.box v.c N)) g) ?_ ?_))
  · exact (gate.packet Freq.high (.of_forall ((v.first_support ..).write _))
      (((h.first_bd j).ap_one hx).mono subpow_le_poly)).reg
  · refine Fuzz.of_eq ((h.tag j).mono fun hh => ?_)
    rw [Score.beginWith, first_eq]
    exact opening_realize hh.out ..
  · apply hg.packed.reg.fuzz_proj
    intro k hk i
    exact Wave.ann_of_mid h.valid Freq.high (a := 100) (by norm_num)
      (by ugrow [hg.packed.spect hk, h.valid.age_le_mid (t := 0) (by ugrow [])])

end Active
end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
