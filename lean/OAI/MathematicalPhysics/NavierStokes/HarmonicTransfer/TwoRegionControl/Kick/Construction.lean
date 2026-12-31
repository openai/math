module

public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Assemble
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Stitch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CW.Patch.Upgrade
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Scene
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Workshop
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Kick

open Program Analysis.AsymptoticField Asymptotic.CW AsymptoticSynthesis Workshop
open Real (exp)
open scoped FastCol FastVJet

section Macro
variable [Scale] [Params]

/-- Main intermediate result; pulse in window units. -/
structure Block (L R : ℝ) where
  control : Wind → Wave 2
  active {v} : Motor v L L → Active 0 1 (control v) (e 181)
  post {v} : Motor v L L → ∃ P,
    Post v (fun t => VJet.ceval (control v t)) P minusBall R ∧ MinusSize P ∧
    ∀ t ∈ I, ∀ x ∈ minusBall,
      CJetOffset (closedBall 0 R⁻¹) (P t) x (e 211)⁻¹
  lip {v v' D} : Motor v L L → Motor v' L L →
    (∀ t x, ‖v t x - v' t x‖ ≤ D) →
    ∀ t, ‖control v t - control v' t‖ ≤ e 181 * D
  disc (v : 𝓡 → Wind) :
    (∀ w, ‖w‖ < 1 → Motor (v w) L L) → (∀ t x, Disc (fun w => v w t x)) →
    ∀ t, Disc (fun w => control (v w) t)

/-- Fix a grid. L: prescribed motor cost. N: one-piece synthesis cost.
Slice duration has sharp norm N⁻⁴. A = N⁻³ pays for short velocity,
and is also our jet radius for snapshot geometry. Final spatial cost R. -/
structure Stage where
  a : ℝ
  R : ℝ
  g : Patch.Mesh
  pos : 0 < a
  lo : e 211 ≤ exp a
  cost : exp a ≤ exp (AsymptoticSynthesis.cost * a)
  margin : exp (AsymptoticSynthesis.cost * a) ^ 5 ≤ R
  hi : R ≤ e 181
  cut : wi 0.5 < 1
  step : ‖g.d‖ = (exp (AsymptoticSynthesis.cost * a) ^ 4)⁻¹

namespace Stage

variable (s : Stage)

abbrev L := exp s.a
abbrev N := exp (AsymptoticSynthesis.cost * s.a)
abbrev A := (s.N ^ 3)⁻¹
abbrev W := cpowN s.a

lemma big : 1 < s.L := Real.one_lt_exp_iff.mpr s.pos
lemma L_pos : 0 < s.L := Real.exp_pos _
lemma N_pos : 0 < s.N := Real.exp_pos _
lemma invL : s.L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s.big.le
lemma tight : s.L⁻¹ ≤ (e 211)⁻¹ := inv_anti₀ (Real.exp_pos _) s.lo
lemma A_pos : 0 < s.A := inv_pos.mpr (pow_pos s.N_pos _)
lemma small : s.A < s.L⁻¹ := by trop [s.big, s.cost]
lemma weight : ‖s.g.d‖ * s.L ≤ s.A := by trop [s.cost, s.step]
lemma postage : s.N / ‖s.g.d‖ ≤ e 181 := by trop [s.step, s.margin, s.hi]

lemma workspace : 1 ≤ s.W := by
  apply le_of_lt
  apply col_lt (cpowN_pos _).le
  rw [norm_one, norm_cpowN]
  exact s.big

end Stage

/-! ## Short slices -/

namespace Stage

variable (s : Stage)

/-- Slowed velocity: same slice endpoint, stationary outside unit time. -/
def slow (v : Wind) (i : Hyper ℕ) (t : 𝓡) (x : AsymptoticVector3) :=
  stepDot t • s.g.piece v i (cstep t) x

def travel (v i) := Tiny.travel (s.slow v i)

lemma rad : 0 ≤ s.L⁻¹ := (inv_pos.mpr s.L_pos).le

variable {v : Wind} (hv : Motor v s.L s.L)

lemma silent (v i) {t} (h : t ∉ Ioo (0 : 𝓡) 1) : s.slow v i t = 0 := by
  funext x; rw [slow, stepDot_silent h, zero_smul, Pi.zero_apply]

include hv

lemma piece_regular (i) : Regular (uncurry (s.g.piece v i)) :=
  (RegularOn.const s.g.d).smul (hv.reg.after (show
    Regular (fun q : 𝓡 × AsymptoticVector3 => (s.g.stamp i q.1, q.2)) from by
      unfold Timeline.stamp; fun_prop))

lemma piece_jet (i t x) :
    JetBound (closedBall 0 s.L⁻¹) (s.g.piece v i t) x s.A :=
  ((JetBound.const s.g.d).smul ((hv.jet (s.g.stamp i t, x)).right fun w hw => by
    simpa [Prod.norm_def] using hw)).mono s.weight

lemma piece_div (i t x) : cdiv univ (s.g.piece v i t) x = 0 := by
  unfold Patch.Mesh.piece
  rw [cdiv_smul_post, hv.div, smul_zero]

lemma good (i) : Tiny.Good I minusBall s.L⁻¹ s.A (s.g.piece v i) where
  nonneg := s.A_pos.le
  small := s.small
  stable hx hy := mem_closedBall_zero_iff.mpr
    (um_transfer (mem_closedBall_zero_iff.mp hx) hy.le s.invL)
  interval := ordConnected_Icc
  time ht h := False.elim (h ht)
  ni := (s.piece_regular hv i).ni.mono (subset_univ _)
  reg t _ := (s.piece_regular hv i).after ((RegularOn.const t).prod RegularOn.id)
  jet t _ x _ := s.piece_jet hv i t x

lemma slow_regular (i) : Regular (uncurry (s.slow v i)) :=
  (regular_stepDot.after RegularOn.id.fst).smul ((s.piece_regular hv i).after
    ((regular_cstep.after RegularOn.id.fst).prod RegularOn.id.snd))

lemma slow_div (i t x) : cdiv univ (s.slow v i t) x = 0 := by
  unfold slow
  rw [cdiv_smul_post, s.piece_div hv, smul_zero]

lemma slow_supp (i t) {x} (hx : 1 < clen x) : s.slow v i t x = 0 := by
  have hz (u) : v u x = 0 := by
    apply not_ne_iff.mp
    intro hn
    have h := norm_mono zero_le_one hx.le
    rw [norm_one, norm_clen] at h
    exact s.cut.not_ge (h.trans (hv.supp hn).2)
  rw [slow, Patch.Mesh.piece, hz, smul_zero, smul_zero]

lemma slow_jet {i} (hi : i < s.g.n) (q) :
    JetBound (closedBall 0 s.L⁻¹) (uncurry (s.slow v i)) q s.A := by
  have hiq := CJetOffset.id_closedBall q s.rad
  have ht := hiq.fst.mono s.invL
  have dot := (jetNorm_stepDot q.1).comp (ball_map ht)
  have σ := (cjet_cstep q.1).comp ht.toMap
  have weight' : ‖s.g.dur i‖ * 1 ≤ s.L⁻¹ := by
    rw [s.g.dur_eq i hi]
    exact (mul_le_mul_of_nonneg_left s.big.le (norm_nonneg _)).trans
      (s.weight.trans s.small.le)
  have hh := (((JetBound.const (s.g.dur i)).mul σ).mono weight').toOffset.const_add (s.g.t i)
  have arg := (hh.prod hiq.snd).mono (max_le le_rfl le_rfl)
  have base := (hv.jet _).comp (ball_map arg)
  exact (dot.smul ((JetBound.const s.g.d).smul base)).mono ((one_mul _).trans_le s.weight)

variable {i : Hyper ℕ}

lemma fuel (hi : i < s.g.n) : Tiny.Fuel s.L⁻¹ s.A 1 (s.slow v i) where
  small := s.small
  reg := s.slow_regular hv i
  jet := s.slow_jet hv hi
  sol := s.slow_div hv i
  supp := s.slow_supp hv i
  silent := s.silent v i

lemma displ (hi : i < s.g.n) (t x) : ‖(s.travel v i).f t x - x‖ ≤ s.A :=
  (s.fuel hv hi).good.step_small (mem_univ 0) (mem_univ t) trivial

lemma finish (hi : i < s.g.n) :
    EqOn ((s.travel v i).f 1) (Tiny.step (s.g.piece v i) 0 1) minusBall := by
  intro x hx
  have b := s.good hv i
  let y (t) := Tiny.step (s.g.piece v i) 0 (cstep t) x
  have hz : (0 : 𝓡) ∈ I := left_mem_Icc.mpr zero_le_one
  have path := b.traj hz hx
  have hm : MapsTo cstep univ I := fun t _ => ⟨cstep_nonneg t, cstep_le_one t⟩
  have path' : CTraj (s.slow v i) y univ :=
    ⟨path.ni.comp regular_cstep.ni hm, fun t ht =>
      (path.deriv _ (hm ht)).scomp t (hasDerivAt_cstep t).hasDerivWithinAt hm⟩
  have h := (s.fuel hv hi).good.unique ordConnected_univ (subset_univ _)
    y (mapsTo_univ _ _) path' (mem_univ 0) (mem_univ 1)
  dsimp only [y] at h
  rw [cstep_zero_of_nonpos le_rfl, cstep_one_of_one_le le_rfl, b.start hz hx] at h
  exact h.symm

end Stage

/-! ## Simultaneous synthesis -/

namespace Stage

variable (s : Stage)

/-- Motor input is discrete: synthesis lets us vary it for sensitivity,
but joint regularity is only needed in slice index and spacetime. -/
local instance discreteWind : Model Wind (fun _ => Wind) := .discrete _

abbrev Frame := Wind × Hyper ℕ

def pool : Set Frame := {j | Motor j.1 s.L s.L ∧ j.2 < s.g.n}

abbrev reel (j : Frame) := s.travel j.1 j.2

lemma family : AsymptoticSynthesis.Family s.a s.a 1 s.W s.pool s.reel where
  nonneg := s.pos.le
  budget := le_rfl
  one_le := le_rfl
  workspace := s.workspace
  norm_r := norm_one.trans_le s.big.le
  norm_W := (norm_cpowN _).le
  size := .inr s.pos
  request _ hj := (s.fuel hj.1 hj.2).request s.big.le rfl
  ni_v := by
    have arg : NearlyInternalOn
      (fun q : Frame × 𝓡 × AsymptoticVector3 => s.g.stamp q.1.2 (cstep q.2.1))
        (s.pool ×ˢ univ) :=
      s.g.niOn_stamp NearlyInternalOn.id.fst.snd
        (regular_cstep.ni.after NearlyInternalOn.id.snd.fst) (fun _ h => h.1.2)
    have vel : NearlyInternalOn (fun q : Frame × 𝓡 × AsymptoticVector3 =>
        q.1.1 (s.g.stamp q.1.2 (cstep q.2.1)) q.2.2) (s.pool ×ˢ univ) := by
      apply NearlyInternalOn.discrete_cases .mv NearlyInternalOn.id.fst.fst
      intro v
      by_cases hv : Motor v s.L s.L
      · exact ((hv.reg.ni.after (arg.prod NearlyInternalOn.id.snd.snd)).mono
          (fun _ h => h.1)).congr fun _ h => by rw [← h.2]; rfl
      · exact (NearlyInternalOn.const 0).congr fun _ h => (hv (h.2 ▸ h.1.1.1)).elim
    exact (regular_stepDot.ni.after NearlyInternalOn.id.snd.fst).smul
      ((NearlyInternalOn.const s.g.d).smul vel)

lemma reel_lip {v v' D}
    (h : ∀ t x, ‖v t x - v' t x‖ ≤ D) (i t x) :
    ‖(s.reel (v, i)).v t x - (s.reel (v', i)).v t x‖ ≤ D := by
  dsimp only [reel, travel, Tiny.travel, slow, Patch.Mesh.piece]
  rw [← smul_sub, ← smul_sub]
  exact um_smul_left (jetNorm_stepDot t).norm
    (um_smul_left (by trop [s.big, s.cost, s.step]) (h _ _))

structure Cast where
  play : Frame → AsymptoticSynthesis.Piece
  works : AsymptoticSynthesis.Works AsymptoticSynthesis.cost s.a s.a 1 s.W s.pool s.reel play

lemma exists_cast : Nonempty s.Cast := by
  obtain ⟨g, hg⟩ := AsymptoticSynthesis.synthesize s.family
  exact ⟨⟨g, hg⟩⟩

end Stage

/-! ## Pulses -/

namespace Stage.Cast

attribute [local instance] discreteWind
variable {s : Stage} (c : s.Cast)

abbrev pulse (v i) := (c.play (v, i)).cmd

def sound (v) := s.g.stitch (c.pulse v)

variable {v : Wind} (hv : Motor v s.L s.L)

include hv

lemma success (i) (hi : i < s.g.n) :
    AsymptoticSynthesis.Success AsymptoticSynthesis.cost s.a s.a 1 s.W
      (s.travel v i) (c.play (v, i)) :=
  c.works.success (v, i) ⟨hv, hi⟩

lemma tape : s.g.Tape (c.pulse v) s.N where
  one_le := s.big.le.trans s.cost
  active {i} hi := by
    have h := c.success hv i hi
    refine ⟨h.regular_cmd, fun t => ?_, fun ht => by_contradiction fun h' => ht (h.quiet h')⟩
    have r := h.rate_cmd t
    unfold AsymptoticSynthesis.Rate at r
    rw [Real.exp_neg] at r
    exact r.mono_set fun _ => mem_closedBall_zero_iff.mp
  ni := c.works.ni_cmd.comp
    (((NearlyInternalOn.const v).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    fun _ h => ⟨⟨hv, h.1⟩, trivial⟩

lemma active : Active 0 1 (c.sound v) (e 181) :=
  (c.tape hv).stitch_active.weaken s.postage

lemma sound_lip {v' D} (hv' : Motor v' s.L s.L)
    (h : ∀ t x, ‖v t x - v' t x‖ ≤ D) (t) :
    ‖c.sound v t - c.sound v' t‖ ≤ e 181 * D := by
  refine (s.g.stitch_lip (D := s.N * D) ?_ t).trans ?_
  · intro i hi u
    exact (Works.lip c.works (j := (v, i)) (k := (v', i)) ⟨hv, hi⟩ ⟨hv', hi⟩ (s.reel_lip h i) u).1
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right s.postage ((norm_nonneg _).trans (h 0 0))

omit hv in
lemma sound_disc (v : 𝓡 → Wind) (hv : ∀ w, ‖w‖ < 1 → Motor (v w) s.L s.L)
    (h : ∀ t x, Disc (fun w => v w t x)) (t) :
    Disc (fun w => c.sound (v w) t) :=
  s.g.stitch_disc (c := fun w => c.pulse (v w))
    (fun i hi => Works.disc_cmd c.works s.family (fun w => (v w, i)) (fun w hw => ⟨hv w hw, hi⟩)
      (fun t x => (Disc.const (stepDot t)).smul
        ((Disc.const s.g.d).smul (h (s.g.stamp i (cstep t)) x)))) t

end Stage.Cast

/-! ## Playback -/

namespace Stage.Cast
attribute [local instance] discreteWind

variable {s : Stage} (c : s.Cast)

def scene (v i t) := (c.play (v, i)).f t

def music (v t) := VJet.ceval (c.sound v t)

variable {v : Wind} (hv : Motor v s.L s.L) {i : Hyper ℕ}

include hv

lemma scene_size (hi : i < s.g.n) (t x) :
    max ‖c.scene v i t x‖ s.L⁻¹ = max ‖x‖ s.L⁻¹ := by
  have h := (c.success hv i hi).radial_sharp t x
  rw [Real.exp_neg] at h
  have e := um_max_eq h
  rw [norm_clen, norm_clen] at e
  exact e.trans (um_max_eq ((s.displ hv hi _ x).trans s.small.le))

lemma scene_maps (hi : i < s.g.n) (t) : MapsTo (c.scene v i t) minusBall minusBall := by
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  apply (le_max_left _ _).trans
  rw [c.scene_size hv hi]
  exact max_le (mem_closedBall_zero_iff.mp hx) s.invL

variable [HarmCol]

lemma wave (hi : i < s.g.n) {t} (ht : t ∈ I) {x} (hx : x ∈ minusBall) :
    s.g.piece (c.music v) i t (c.scene v i t x) =
      (c.play (v, i)).v t (c.scene v i t x) := by
  have hr : clen (c.scene v i t x) ≤ s.W := by
    apply le_of_lt
    apply col_lt (cpowN_pos _).le
    rw [norm_clen, norm_cpowN]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp (c.scene_maps hv hi t hx)) s.big
  rw [Patch.Mesh.piece, music, sound, (c.tape hv).stitch_stamp hi ht, pulse,
    VJet.ceval_smul, smul_inv_smul₀ s.g.d_pos.ne',
    (c.success hv i hi).wave _ hr]

lemma traj (hi : i < s.g.n) {x} (hx : x ∈ minusBall) :
    CTraj (s.g.piece (c.music v) i) (fun t => c.scene v i t x) I := by
  have h := c.success hv i hi
  refine ⟨(h.regular_f.ni.after (NearlyInternalOn.id.prod (NearlyInternalOn.const x))).mono
    (subset_univ _), ?_⟩
  intro t ht
  rw [c.wave hv hi ht hx]
  exact (h.ode t x).hasDerivWithinAt

lemma playback :
    s.g.Playback v (c.music v) minusBall s.L⁻¹ s.A (c.scene v) where
  good {i} _ := s.good hv i
  ni_v := hv.reg.ni.mono (subset_univ _)
  ni_G := c.works.ni_f.comp
    (((NearlyInternalOn.const v).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
    fun _ h => ⟨⟨hv, h.1⟩, trivial⟩
  start {i} hi := by rw [scene, (c.success hv i hi).start]; exact eqOn_refl _ _
  finish {i} hi := by
    have h := c.success hv i hi
    rw [scene, h.endpoint]
    exact s.finish hv hi
  traj hi _ hx := c.traj hv hi hx

end Stage.Cast

/-! ## Spatial geometry -/

namespace Stage

omit [Params] in
lemma room : IsOpen minusBall := IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

variable (s : Stage)

/-- Higher-amplitude estimate from synthesis. Feeds the scene snapshot. -/
structure Gross (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn f minusBall
  large (x) (hx : x ∈ minusBall) : JetBound (closedBall 0 s.A) f x s.N

lemma gross {f : Wind} (hf : Regular (uncurry f)) (t)
    (h : ∀ {x}, ‖x‖ ≤ s.L → AsymptoticSynthesis.Rate
      (AsymptoticSynthesis.cost * s.a) (f t) x) : s.Gross (f t) where
  reg := hf.after ((RegularOn.const t).prod RegularOn.id)
  large x hx := by
    have hh := h ((mem_closedBall_zero_iff.mp hx).trans s.big.le)
    rw [AsymptoticSynthesis.Rate, Real.exp_neg] at hh
    exact hh.mono_set fun _ hx => (mem_closedBall_zero_iff.mp hx).trans
      (by trop [s.big, s.cost])

lemma Gross.lip {s : Stage} {f} (h : s.Gross f) {x y} (hx : x ∈ minusBall) (hy : y ∈ minusBall) :
    ‖f x - f y‖ ≤ s.R * ‖x - y‖ := by
  apply (h.reg.lip_of_cjet room (fun _ h => seg_closedBall' hy hx h) s.A_pos h.large).trans
  trop [s.big, s.cost, s.margin]

/-- Spatial snapshot estimates. -/
structure Snapshot (f : AsymptoticVector3 → AsymptoticVector3) : Prop extends Gross s f where
  size (x) (hx : x ∈ minusBall) : max ‖f x‖ s.L⁻¹ = max ‖x‖ s.L⁻¹
  det (x) (hx : x ∈ minusBall) : (jacobianWithin univ f x).det = 1
  co {x y} (hx : x ∈ minusBall) (hy : y ∈ minusBall) : ‖x - y‖ ≤ s.R * ‖f x - f y‖

namespace Snapshot
variable {s} {f : AsymptoticVector3 → AsymptoticVector3} (h : s.Snapshot f) {x : AsymptoticVector3}
include h

lemma smaller (hx : x ∈ minusBall) : CJetOffset (closedBall 0 s.R⁻¹) f x s.L⁻¹ :=
  CJetOffset.narrow_ball (h.large x hx).toOffset
    (by trop [s.margin, s.big, s.cost]) (by trop [s.margin, s.big, s.cost])
    (by trop [s.margin, s.cost])

lemma jet (hx : x ∈ minusBall) : JetBound (closedBall 0 s.R⁻¹) f x 1 := by
  apply ((h.smaller hx).mono s.invL).cjet
  exact (le_max_left _ _).trans
    ((h.size x hx).trans_le (max_le (mem_closedBall_zero_iff.mp hx) s.invL))

lemma lower (hx : x ∈ minusBall) : ‖x‖ ≤ max ‖f x‖ (e 211)⁻¹ := by
  trop [h.size x hx, s.tight]

lemma upper (hx : x ∈ minusBall) : ‖f x‖ ≤ max ‖x‖ (e 211)⁻¹ := by
  trop [h.size x hx, s.tight]

lemma adjust {v} (hv : Motor v s.L s.L) (i) {u} (hu : u ∈ I) :
    s.Snapshot (f ∘ Tiny.step (s.g.piece v i) u 0) := by
  let F := Tiny.step (s.g.piece v i) u 0
  have z : (0 : 𝓡) ∈ I := left_mem_Icc.mpr zero_le_one
  have b := s.good hv i
  have m := b.step_mapsTo hu z
  exact {
    reg := h.reg.comp (b.step_reg hu z) m
    large x hx := by
      have d := ((b.step_jet hu z hx).mono_set
        (closedBall_subset_closedBall s.small.le)).toOffset
      have j : CJetOffset (closedBall 0 s.A) F x s.A :=
        ((d.add (CJetOffset.id_closedBall x s.A_pos.le)).mono (max_le le_rfl le_rfl)).congr
          (Filter.Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
      exact (h.large _ (m hx)).comp (ball_map j)
    size x hx := (h.size _ (m hx)).trans
      (um_max_eq ((b.step_small hu z hx).trans s.small.le))
    det _ hx := det_jacobianWithin_comp_one (h.det _ (m hx))
      (b.det_step (fun t _ y _ => s.piece_div hv i t y) hu z hx)
    co := fun hx hy => (b.step_iso hu z hx hy).symm.trans_le (h.co (m hx) (m hy))
  }

end Snapshot

variable {s}

namespace Cast

variable (c : s.Cast) {v : Wind} (hv : Motor v s.L s.L)
include hv

lemma snapshot {i} (hi : i < s.g.n) (t) : s.Snapshot (c.scene v i t) := by
  have h := c.success hv i hi
  have a := s.gross h.regular_f t (h.space_f le_rfl _)
  have b := s.gross h.regular_b t (h.space_b le_rfl _)
  exact {
    toGross := a
    size x _ := c.scene_size hv hi t x
    det x _ := h.det _ x
    co := fun {x y} hx hy => by
      have m := c.scene_maps hv hi t
      unfold scene at m ⊢
      have e := b.lip (m hx) (m hy)
      rwa [h.left_inv _ x, h.left_inv _ y] at e
  }

lemma snapshot_post {t} (ht : t ∈ I) : s.Snapshot (s.g.post v (c.scene v) t) :=
  s.g.post_at ht fun i hi u hu => (c.snapshot hv hi u).adjust hv i hu

lemma post [HarmCol] : Post v (c.music v) (s.g.post v (c.scene v)) minusBall s.R where
  ni := (c.playback hv).post_ni
  reg _ ht := (c.snapshot_post hv ht).reg
  jet _ ht _ := (c.snapshot_post hv ht).jet
  det _ ht := (c.snapshot_post hv ht).det
  tracks := (c.playback hv).post_tracks
  start := (c.playback hv).post_zero
  finish := (c.playback hv).post_one
  lip _ ht := (c.snapshot_post hv ht).lip
  co _ ht := (c.snapshot_post hv ht).co

end Cast

theorem block [HarmCol] (s : Stage) : Nonempty (Block s.L s.R) := by
  obtain ⟨c⟩ := s.exists_cast
  exact ⟨{
    control := c.sound
    active := c.active
    post := fun hv => ⟨_, c.post hv, {
      lower := fun _ ht _ => (c.snapshot_post hv ht).lower
      upper := fun _ ht _ => (c.snapshot_post hv ht).upper
    }, fun _ ht _ hx => ((c.snapshot_post hv ht).smaller hx).mono s.tight⟩
    lip := fun hv hv' => c.sound_lip hv hv'
    disc := c.sound_disc
  }⟩

end Stage

end Macro

/-! ## Budgets via exponent separation -/

section
variable [p : Params] [FarApart]

omit [Params] [FarApart] in
lemma affordable : ∀ᶠ p in separated, 5 * AsymptoticSynthesis.cost ≤ p.B 0 :=
  (show Earlier 0 (fun _ => 5 * AsymptoticSynthesis.cost) from fun _ _ _ => rfl).eventually_lt_B.mono
    (fun _ => le_of_lt)

variable [Scale]

lemma fitting (hc : 5 * AsymptoticSynthesis.cost ≤ p.B 0) {i j}
    (lo : p.S 211 ≤ p.S i) (mid : p.B 0 * p.S i ≤ p.S j) (hi : p.S j ≤ p.S 181) :
    ∃ s : Stage, s.L = e i ∧ s.R = e j := by
  have eu : 1 ≤ e i := Real.one_le_exp_iff.mpr (p.S_pos _).le
  have up' : e i ≤ exp (AsymptoticSynthesis.cost * p.S i) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_left (p.S_pos _).le AsymptoticSynthesis.cost_ge)
  obtain ⟨g, hg⟩ := Patch.Mesh.exists_mesh (inv_pos.mpr (pow_pos (Real.exp_pos _) 4))
    (inv_le_one_of_one_le₀ (one_le_pow₀ (eu.trans up')))
  refine ⟨{
    a := p.S i
    R := e j
    g := g
    pos := p.S_pos _
    lo := Real.exp_le_exp.mpr lo
    cost := up'
    margin := ?_
    hi := Real.exp_le_exp.mpr hi
    cut := Real.exp_lt_one_iff.mpr (by separate)
    step := hg
  }, rfl, rfl⟩
  rw [← Real.exp_nat_mul, ← mul_assoc, Nat.cast_ofNat]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hc (p.S_pos _).le).trans mid)

lemma Rates.fits (hc : 5 * AsymptoticSynthesis.cost ≤ p.B 0) {L R} (h : Rates L R) :
    ∃ s : Stage, s.L = L ∧ s.R = R := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fitting hc le_rfl (by separate) (by separate)
  · exact fitting hc (by separate) (by separate) le_rfl

end

section

variable [Scale] [Params] {L R : ℝ}

/-! ## Minus -/

section

variable [FarApart] [HarmCol] [HarmColShift] {a z r : 𝓡} {p : AsymptoticVector3}

/-- Space and time adapter. -/
lemma adapter (hlt : a < z)
    (hd : (e 184)⁻¹ ≤ ‖z - a‖) (hr : 1 ≤ ‖r‖) (hc : ‖r‖ ≤ e 184) (hp : ‖p‖ ≤ ‖r‖) :
    ∃ P : Coef 2 →L[𝓡] Coef 2, ‖P‖ ≤ e 183 ∧
      ∀ j x, (z - a) • r⁻¹ • VJet.ceval (P j) (p + r • x) = VJet.ceval j x := by
  have hn : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr)
  let m := r * ((z - a)⁻¹ * r)
  refine ⟨m • VJet.cdown r (-(r⁻¹ • p)), ?_, ?_⟩
  · unfold m
    trop [hd, hr, hc, hp, VJet.norm_cdown_le 2 hr (-(r⁻¹ • p))]
  · intro j x
    unfold m
    rw [smul_apply, VJet.ceval_smul, VJet.ceval_cdown, mul_smul,
      inv_smul_smul₀ hn, mul_smul, smul_inv_smul₀ (sub_pos.mpr hlt).ne', smul_inv_smul₀ hn,
      smul_add, inv_smul_smul₀ hn, neg_add_cancel_left]

lemma Block.minus (f : Block L R) (hlt : a < z)
    (hd : (e 184)⁻¹ ≤ ‖z - a‖) (hr : 1 ≤ ‖r‖) (hc : ‖r‖ ≤ e 184) (hp : ‖p‖ ≤ ‖r‖) :
    Nonempty (Minus a z r p L R) := by
  obtain ⟨P, dues, eval⟩ := adapter hlt hd hr hc hp
  let ship v t := P (f.control v (untick a z t))
  refine ⟨{
    control := ship
    disc v hv h t := (Disc.const P).clm_apply (f.disc v hv h (untick a z t))
    active := fun hv => Scene.retime dues hlt hd (f.active hv) (by trop []) (by trop [])
    post := ?_
    lip := ?_
  }⟩
  · intro v hv
    obtain ⟨g, hg, size, -⟩ := f.post hv
    have he : minusVel a z r p (ship v) = fun t => VJet.ceval (f.control v t) :=
      funext fun t => funext fun x => by rw [minusVel]; unfold ship; rw [untick_tick hlt, eval]
    exact ⟨g, he.symm ▸ hg, size⟩
  · intro v v' D hv hv' h t
    unfold ship
    rw [← map_sub]
    have hn := (norm_nonneg _).trans (h 0 0)
    trop [hn, dues, f.lip hv hv' h (untick a z t)]

end

/-! ## Plus

Use the play from the block as a nominal trajectory. Working in units
of k, run a patch upgrade across the window. This replaces low-degree
commands, to account for interpolation errors and for background
velocity. The upgrade is spatially controlled and makes no difference
to the end result.
-/

section

abbrev k := width 0.3

lemma k_ne : k ≠ 0 := (cpowN_pos _).ne'

def inputL : Coef 2 →L[𝓡] Coef 2 :=
  k⁻¹ • VJet.cscale k

def down (u : Patch.Pulse) : Patch.Pulse := fun t => inputL (u t)

def zoom (G : Wind) : Wind := fun t x => k • G t (k⁻¹ • x)

abbrev room := ball (0 : AsymptoticVector3) (wi 0.3)

lemma into {x} (hx : x ∈ room) : k⁻¹ • x ∈ Patch.B := by
  apply mem_ball_zero_iff.mpr
  trop [mem_ball_zero_iff.mp hx]

variable [HarmColShift]

lemma scale_traj [HarmCol] {u : Patch.Pulse} {y J}
    (hy : CTraj (fun t => VJet.ceval (u t)) y J) :
    CTraj (fun t => VJet.ceval (down u t)) (fun t => k⁻¹ • y t) J where
  ni := (NearlyInternalOn.const _).smul hy.ni
  deriv t ht := by
    change HasDerivWithinAt _ (VJet.ceval (k⁻¹ • VJet.cscale k (u t)) _) _ _
    rw [VJet.ceval_smul, VJet.ceval_cscale, smul_inv_smul₀ k_ne]
    exact (hy.deriv t ht).const_smul k⁻¹

variable [FarApart]

lemma input_cost : ‖inputL‖ ≤ e 194 := by
  unfold inputL
  trop [VJet.norm_cscale_le 2 k]

abbrev budget := e 180

lemma valid (f : Block L R) {v} (hv : Motor v L L) : Patch.Input (down (f.control v)) budget where
  ni := ((f.active hv).reg.ni.mono (subset_univ _)).clm inputL
  amp t _ := by
    unfold down
    trop [input_cost, (f.active hv).norm_le t]

end

variable [FarApart]

omit [Scale] in
lemma tighter : (e 211)⁻¹ < wi 0.3 := by trop []

lemma subdomain : plusBall ⊆ minusBall :=
  closedBall_subset_closedBall (by trop [])

lemma maps {P} (h : MinusSize P) {t} (ht : t ∈ I) :
    MapsTo (P t) plusBall room := by
  intro x hx
  apply mem_ball_zero_iff.mpr
  apply lt_of_le_of_lt (h.upper t ht x (subdomain hx))
  exact max_lt (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) (by trop [])) tighter

variable [HarmCol] [HarmColShift] [Capacity]
variable {i : Interp} {a z : 𝓡}

/-- Postmap for the actual performance: compose the nominal one with the patch
postmap, converted back to side units. -/
lemma compose (s : Scene a z k) {b v P G : Wind} {u c : Wave 2}
    (hP : Post v (fun t => VJet.ceval (u t)) P minusBall R) (hs : MinusSize P)
    (hj : ∀ t ∈ I, ∀ x ∈ minusBall, CJetOffset (closedBall 0 R⁻¹) (P t) x (e 211)⁻¹)
    (h : Patch.Replaces (Scene.err a z k i) (Scene.toPatch a z k b) (down u)
      (budget / Scene.tau ^ 2) c G) :
    ∃ Q, Post v (plusVel i a z (Scene.push a z k c) b) Q plusBall R ∧ PlusSize Q := by
  -- Zoom the patch postmap.
  have ni : NearlyInternalOn (uncurry (zoom G)) (I ×ˢ room) :=
    (NearlyInternalOn.const k).smul (h.chart.ni.comp (S := I ×ˢ room)
      (f := fun q => (q.1, k⁻¹ • q.2)) (by fun_prop) (fun _ hy => ⟨hy.1, into hy.2⟩))
  have reg t (ht : t ∈ I) : RegularOn (zoom G t) room :=
    (RegularOn.const k).smul ((h.chart.plate _ ht).reg.comp (by fun_prop) (fun _ => into))
  have jet {t} (ht : t ∈ I) {x} (hx : x ∈ room) :
      JetBound (closedBall 0 (wi 0.3)) (zoom G t) x (wi 0.3) :=
    (Scene.cjet_zoom (by trop []) (by trop [])
      ((h.chart.plate _ ht).jetNorm _ (into hx)) k).mono (by trop [])
  have det {t} (ht : t ∈ I) {x} (hx : x ∈ room) : (jacobianWithin univ (zoom G t) x).det = 1 := by
    unfold zoom
    rw [jacobianWithin_smul_left, jacobianWithin_comp_smul,
      smul_inv_smul₀ k_ne, (h.chart.plate _ ht).det _ (into hx)]
  have iso {t} (ht : t ∈ I) {x y} (hx : x ∈ room) (hy : y ∈ room) :
      ‖zoom G t x - zoom G t y‖ = ‖x - y‖ := by
    rw [zoom, zoom, ← smul_sub, norm_smul, (h.chart.plate _ ht).iso (into hx) (into hy),
      ← smul_sub, norm_smul, norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr k_ne)]
  have endpoint {t} (ht : t ∈ I) (eh : EqOn (G t) id Patch.B) (ep : EqOn (P t) id minusBall) :
      EqOn (zoom G t ∘ P t) id plusBall := by
    intro x hx
    rw [comp_apply, zoom, eh (into (maps hs ht hx)), id_eq, smul_inv_smul₀ k_ne]
    exact ep (subdomain hx)

  -- Compose, on a smaller ball so that we fit.
  refine ⟨fun t => zoom G t ∘ P t, ?_, fun _ ht _ hx => (jet ht (maps hs ht hx)).norm⟩
  exact {
    ni := ni.comp (NearlyInternalOn.id.fst.prod (hP.ni.mono (fun _ hq => ⟨hq.1, subdomain hq.2⟩)))
      (fun _ hq => ⟨hq.1, maps hs hq.1 hq.2⟩)
    reg t ht := (reg t ht).comp ((hP.reg t ht).mono subdomain) (maps hs ht)
    jet t ht x hx := ((jet ht (maps hs ht hx)).comp
      (ball_map ((hj t ht x (subdomain hx)).mono tighter.le))).mono (by trop [])
    det t ht x hx := det_jacobianWithin_comp_one
      (det ht (maps hs ht hx)) (hP.det t ht x (subdomain hx))
    tracks hJ ho x hm hx := s.traj i (h.tracks hJ ho _
      (fun _ ht => into (maps hs (hJ ht) (hm ht)))
      (scale_traj (hP.tracks hJ ho x (fun _ ht => subdomain (hm ht)) hx)))
    start := endpoint ⟨le_rfl, zero_le_one⟩ h.chart.start hP.start
    finish := endpoint ⟨zero_le_one, le_rfl⟩ h.end_eq hP.finish
    lip t ht _ _ hx hy := (iso ht (maps hs ht hx) (maps hs ht hy)).trans_le
      (hP.lip t ht (subdomain hx) (subdomain hy))
    co t ht _ _ hx hy := by
      rw [comp_apply, comp_apply, iso ht (maps hs ht hx) (maps hs ht hy)]
      exact hP.co t ht (subdomain hx) (subdomain hy)
  }

lemma Block.plus (f : Block L R) (i : Interp) {a z : 𝓡}
    (hlt : a < z) (hd : (e 184)⁻¹ ≤ ‖z - a‖) (ht : Icc a z ⊆ swTime) :
    Nonempty (Plus i a z L R) := by
  have s : Scene a z k := ⟨by trop [], by trop [], hlt, ht, hd⟩
  obtain ⟨U⟩ := Patch.upgrade (s.good i) (show 1 ≤ budget by trop [])
  exact ⟨{
    control b v := Scene.push a z k (U.control (Scene.toPatch a z k b) (down (f.control v)))
    active := fun hb hv => by
      obtain ⟨_, h⟩ := U.solves (s.background hb) (valid f hv)
      exact s.active h.pulse (by trop []) (by trop [])
    post := fun hb hv => by
      obtain ⟨_, hP, hs, hj⟩ := f.post hv
      obtain ⟨_, h⟩ := U.solves (s.background hb) (valid f hv)
      exact compose s hP hs hj h
    disc b v hb db hv dv :=
      Scene.push_disc (U.disc _ _
        (fun _ hw => ⟨s.background (hb _ hw), valid f (hv _ hw)⟩)
        (s.background_disc db)
        (fun t _ => (Disc.const inputL).clm_apply (f.disc v hv dv t)))
    lip := by
      intro b b' v v' D hb hv hb' hv' db dv t
      have hn := (norm_nonneg _).trans (dv 0 0)
      refine (s.push_lip (U.lip (A := budget * D) (s.background hb) (valid f hv)
        (s.background hb') (valid f hv') ?_ ?_) t).trans (by trop [hn])
      · exact fun _ ht _ hx => (s.background_lip db ht hx).trans (by trop [hn])
      · intro t _
        rw [down, down, ← map_sub]
        trop [hn, input_cost, f.lip hv hv' dv t]
  }⟩

end

/-! ## Conclusion -/

public theorem theoremKick [HarmCol] [HarmColShift] : WStep (FarApart) (: API) := by
  refine affordable.mono fun p hp => ?_
  intro _ _
  exact {
    minus := fun h haz hd hr hrr hc => by
      obtain ⟨s, rfl, rfl⟩ := h.fits hp
      obtain ⟨f⟩ := s.block
      exact f.minus haz hd hr hrr hc
    plus := fun i _ _ _ _ h haz hd ht => by
      obtain ⟨s, rfl, rfl⟩ := h.fits hp
      obtain ⟨f⟩ := s.block
      exact f.plus i haz hd ht
  }

end HarmonicTransfer.TwoRegionControl.Kick

end

end OAI.MathematicalPhysics.NavierStokes
