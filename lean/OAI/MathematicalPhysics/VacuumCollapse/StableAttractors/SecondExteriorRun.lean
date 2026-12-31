module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorMount
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.SecondExteriorUpgrade
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Restore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCorrectAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.First
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRescale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Correcting the exterior WKB solution

After applying WKB (`Weaves`), we finish via nonlinear wave correction:
* WKB packets give training, hence a retarded estimate;
* we have ample room on losses (run correction with scale K^1000);
* the correction is small through two derivatives, so compatible with
  extracting packets in the sense needed for Stock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

namespace Surgery
open scoped Source.Config

open Set Filter
open scoped Topology

open Cyl ER Focus Robust.Train Weaving

open scoped Matrix.Norms.Elementwise

/-- Exponent allowed in packet geometry for upgrading the retarded estimate. -/
public def Fine (δ : ℝ) : Prop :=
  ∀ {b : Correct.Rig} {K : Scale} {a : ℋ TenF}, b.Trained →
    b.Training K δ a → Ev (b.Retarded a (K.val^4))

public lemma exists_fine : ∃ δ > 0, Fine δ := Correct.Rig.retarded_upgrade

public lemma Rim.Atlas.trained {c : Source.Config} [c.Ready] {r : Rim} {s : Station c}
    (u : r.Atlas s) : (r.rig s).Trained :=
  ⟨u.sound, by
    simpa only [Nat.cast_one] using! u.stable u.one.le u.buffer le_rfl (by budget c [])⟩

namespace Rack
open scoped Dominance Price

variable {c : Source.Config} {j : Job c} {r : Rim}
  {d : Rack j} {K : Scale}
  {x : ℋ (X 4)} {y : X 4}
local notation "rl" => (d.loom r)
local notation "gm" => (r.metric j.root.toCoreModel)
local notation "rig0" => (r.rig j.root)

@[expose] public section

def order (c : Source.Config) := 6*c.M + 400

/-- Input: seeded loom (`u` is the trace from the collar). -/
structure Start (d : Rack j) (r : Rim) (K : Scale) (u : ℋ TenF) (s : ℋ Cloth) : Prop
    extends d.Ready r where
  initial : Ev ((d.loom r K.val).Seed K.val d.n s)
  matching : Ev (EqOn ((d.loom r K.val).emit K.val s) u (d.loom r K.val).ring)

/-- Output: exterior solution, with packets. -/
structure Product (j : Job c) (r : Rim) (K : Scale) (u e : ℋ TenF) : Prop
    extends Addon j.root r K u e where
  packet : ∀ y, Stock.Packet e (tube r.R) (r.metric j.root.toCoreModel) y
  clear (x : ℋ (X 4)) : Ev (x ∈ tube r.R) →
    (¬ K.Lo (-0.03) (max 0 (gap (j.root.H Side.outer) x))) →
    ∀ y, Cv x y → CvJet 2 e x (r.metric j.root.toCoreModel) y

end

variable {u : ℋ TenF} {s b : ℋ Cloth}

/-! ### Preparing the nonlinear correction -/

/-- Intermediate stage: WKB complete. -/
structure Run (d : Rack j) (r : Rim) (K : Scale) (u : ℋ TenF) (s b : ℋ Cloth) : Prop
    extends d.Start r K u s where
  fine : ∃ δ, d.ε ≤ δ ∧ Fine δ
  final : Ev ((d.loom r K.val).Final K.val (order c) s b)

local notation "paint" => (Loom.emit (rl K.val) K.val b)
local notation "R" => (r.R)

abbrev Buffer (r : Rim) := tube (r.R + r.d/4)

namespace Run

variable (h : d.Run r K u s b)
include h

lemma sub : Buffer r ⊆ tube (R+r.d) :=
  fun _ hx => le_trans hx (show R+r.d/4 ≤ R+r.d by price only [h.atlas.width])

lemma more : tube R ⊆ Buffer r :=
  fun _ hx => le_trans hx (show R ≤ R+r.d/4 by price only [h.atlas.width])

lemma per [c.Ready] : Ev (Periodic paint j.root.L) := by
  evt [h.final, h.deck K] with hf ha
  exact hf.emit_per ha.board K.val

lemma reg : Ev (COn (order c) paint (Buffer r)) := by
  evt [h.final] with hf
  exact fun x hx => (hf.high _ le_rfl x (h.sub hx)).smooth

lemma low (hx : Ev (x ∈ Buffer r)) (w) (hw : w.length ≤ 1) :
    K.Bd (-0.15) (pds w (paint - gm) x) := by
  intro b hb
  evt [h.final, hx] with hf hx
  exact ((hf.low x (h.sub hx)).bound w hw).trans
    (Real.rpow_le_rpow_of_exponent_le K.one_lt.le hb.le)

lemma close (hx : Ev (x ∈ Buffer r)) :
    K.Bd (-0.15) (paint x - gm x, grad4 (paint - gm) x) := by
  have h0 : K.Bd (-0.15) (paint x - gm x) := h.low hx [] (by simp)
  have h1 : K.Bd (-0.15) (grad4 (paint - gm) x) :=
    Scale.Bd.pi fun i => h.low hx [i] (by simp)
  dominance

lemma high (hx : Ev (x ∈ Buffer r)) (w) (hw : w.length ≤ order c) :
    K.Bd (w.length+1) (pds w paint x) := by
  intro b hb
  evt [h.final, hx] with hf hx
  refine ((hf.high _ hw x (h.sub hx)).bound w le_rfl).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by push_cast; exact hb.le)

lemma training [c.Ready] {δ : ℝ} (he : d.ε ≤ δ) : (rig0).Training K δ paint where
  smooth := h.reg.mono fun g => g.lower (by unfold order; norm_cast; omega)
  periodic := h.per
  close x hx := (h.close hx).mono (by norm_num)
  poly _ hx w hw := ⟨_, h.high hx w (by unfold order; omega)⟩
  packets := by
    evt [h.deck K, h.final] with a hf
    have hh : d.cost K.val ≤ K.val ^ δ :=
      Real.rpow_le_rpow_of_exponent_le K.one_lt.le he
    exact fun T _ => packets h.toReady K.one_lt.le a (by unfold order; omega) hf hh T

variable [c.Ready]

lemma retarded : Ev ((rig0).Retarded paint (K.val^4)) := by
  obtain ⟨δ, he, f⟩ := h.fine
  exact f h.atlas.trained (h.training he)

omit [c.Ready] in
lemma collar : Ev (∃ z < (rig0).r, ∀ x ∈ tube R,
    z ≤ rad x → (rig0).law.F paint x = 0) := by
  evt [h.final, h.initial] with hf hi
  have wd := h.atlas.width
  refine ⟨R-0.15*r.d, show _ < R-r.d/8 by price only [wd], fun x hx he => ?_⟩
  change rad x ≤ R at hx
  have hring : x ∈ (rl K.val).ring :=
    show |rad x - R| ≤ 0.30*r.d by price only [he, hx, wd]
  have hr : (rl K.val).stop < rad x := by change R - 0.2*r.d < _; price only [he, wd]
  have eq : paint =ᶠ[𝓝 x] (rl K.val).emit K.val s :=
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hr)).mono hf.agree
  have hn : x ∉ repeatSet j.root.L (tailRoom 0 j.root.L (j.root.H .outer)) := fun hmem => by
    price only [he, wd, h.atlas.small hmem, h.atlas.ample]
  exact (h.atlas.nozzle.bare hn paint).trans <|
    (Frozen.F_congr_at eq rfl).trans <|
    (h.atlas.nozzle.bare hn _).symm.trans <| hi.exact x hring

end Run

open MeasureTheory

variable {L : Scale}

namespace Run
variable (h : d.Run r K u s b)
include h

lemma vol (w : List (Fin 4)) (hw : w.length ≤ (rig0).q) (t : ℋ ℝ) :
    K.Bd (-6000) (norm2 (rig0).vol
      (Wave.slice (pds w ((rig0).law.F paint)) t)) := by
  let C := norm2 (rig0).vol (fun _ => (1:ℝ))
  have : IsFiniteMeasure (rig0).vol :=
    ⟨by simpa [Correct.Rig.vol] using (ball_compact (rig0).R).measure_lt_top (μ := volume)⟩
  have hw' : w.length ≤ order c :=
    hw.trans (show 6*c.M ≤ 6*c.M+400 by omega)
  have he : Ev (‖norm2 (rig0).vol (Wave.slice (pds w ((rig0).law.F paint)) t)‖ ≤
      K.val ^ (-6000:ℝ) * C) := by
    evt [h.final] with hf
    rw [Real.norm_of_nonneg (norm2_nonneg ..)]
    refine norm2_le_mul_ae (Real.rpow_nonneg K.pos.le _) (memLp_const _) ?_
    filter_upwards [ae_restrict_mem (ball_compact R).measurableSet] with y hy
    simp only [norm_one, mul_one]
    exact (hf.resid _ (tube_mem_cons.mpr hy)).bound w hw'
  dominance

omit h in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Powers.valeq {r : ℝ} (hl : K.Powers r L) :
    @Scale.val L = fun [Cur] => K.val ^ r := funext fun _ => hl.eq

omit h in
lemma floor (hl : K.Powers 1000 L) :
    Ev (L.val ^ (-0.15:ℝ) ≤ K.val ^ (-0.1:ℝ)) :=
  Ev.all (by intro; rw [hl.pow]; exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by norm_num))

lemma fixable [c.Ready] (hl : K.Powers 1000 L) :
    (rig0).Ready L paint (K.val^4) (K.val^(-4000:ℝ)) (K.val^(-0.1:ℝ)) where
  smooth := h.reg.mono fun g => g.lower (by budget c [] [order, Rim.rig])
  periodic := h.per
  collar := h.collar
  small := by rw [hl.lo]; dominance only
  floor := floor hl
  slow := by
    refine .of_slow h.atlas.sound (floor hl) fun x hx => ⟨?_, ?_⟩
    · refine .of_iso_cost (.of_ev ?_) fun w hw _ => ?_
      · evt [hx, h.reg] with hx g; exact (g _ hx).lower (by budget c [] [order, Rim.rig])
      have hn : w.length ≤ order c := by dsimp [Rim.rig] at hw; norm_cast at hw; unfold order; omega
      refine .of_le ((h.high hx w hn (1000*0.01 + 1000*0.01*w.length)
        (by price only)).mono ?_)
      intro _ h
      rw [hl.pow, ← Real.rpow_mul_natCast K.pos.le, ← Real.rpow_add K.pos]
      exact h.trans (le_abs_self _)
    · exact .of_le ((h.close hx (-0.1) (by norm_num)).mono fun h => h.trans (le_abs_self _))
  fast := .refl
  loss := Ev.all ⟨one_le_pow₀ K.one_lt.le, by
    rw [hl.pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by norm_num)⟩
  retarded := h.retarded
  tiny := Ev.all ⟨Real.rpow_pos_of_pos K.pos _, by
    rw [← Real.rpow_natCast, ← Real.rpow_neg L.pos.le, hl.pow]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by norm_num)⟩
  resid w hw t := by
    refine Scale.Bd.cv_of_neg (K := K) (b := -1) ?_ (by norm_num)
    rw [hl.valeq]
    dominance +defeq only [h.vol w hw t]

end Run

/-! ### Reading an exterior packet -/

namespace Echo

def angle (l : Loom) (u : Cloth) := l.graft 0 u.φ

def tone (l : Loom) (u : Cloth) : X 4 × ℝ → Ten ℝ := Function.uncurry
  (l.graft 0 (fun t => Function.curry (u.V t)))

variable {l : Loom} {u : Cloth} {x : X 4}

lemma default (hx : x ∉ l.lit) (z) : tone l u (x, z) = 0 := by
  simp only [tone, Function.uncurry, Loom.Board.graft_default hx]; rfl

lemma here (a : l.Board) {p} (hp : l.HasTile x p) (z) :
    tone l u (x, z) = u.V p.1 (l.echo p.2 x, z) := by
  simp only [tone, Function.uncurry, a.graft_here hp]; rfl

lemma eval (a : l.Board) (h : l.Neat u) (k) :
    l.emit k u = u.b + Stock.chirp k (angle l u) (tone l u) := by
  funext x
  unfold Loom.emit
  by_cases hx : x ∈ l.lit
  · obtain ⟨p, hp⟩ := hx
    simp only [a.graft_here hp, Cloth.packet, Packet.wave, Loom.periodic_echo h.periodic,
      Pi.add_apply, Stock.chirp, here a hp, angle, add_zero]
  · simp [Loom.Board.graft_default hx, Stock.chirp, default hx]

lemma lab {t : Tube} {A : ℝ} (h : Jets 2 t.coord x A) : Jets 2 (t.lab 0) x A := by
  let p : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.succ 0)
  refine ⟨p.contDiff.comp_contDiffAt x h.smooth, fun w hw => ?_⟩
  change ‖pds _ (fun y => p (t.coord y)) _‖ ≤ _
  rw [pds_clm p w (h.smooth.lower (by exact_mod_cast hw))]
  exact le_trans (norm_le_pi_norm (pds w t.coord x) (Fin.succ 0)) (h.bound _ hw)

lemma add {f g : ScalF} {A B : ℝ} (h : Jets 2 (f-g) x A) (k : Jets 2 g x B) :
    Jets 2 f x (A+B) := by
  rw [← sub_add_cancel f g]
  refine ⟨h.smooth.add k.smooth, fun w hw => ?_⟩
  change ‖pds w (fun y => (f-g) y + g y) x‖ ≤ _
  rw [pds_add _ (h.smooth.lower (by exact_mod_cast hw))
    (k.smooth.lower (by exact_mod_cast hw))]
  exact (norm_add_le ..).trans (add_le_add (h.bound _ hw) (k.bound _ hw))

-- No need for good phase where dark; it can jump there.

lemma dichotomy (a : l.Board) {k} (hk : 1 ≤ k) {q} (hq : 2 ≤ q)
    (hc : ∀ t ∈ l.tiles, ∀ x ∈ t.image, Jets 2 t.coord x l.H)
    (h : l.Tame u q (k ^ (-0.20:ℝ))) (x : X 4) :
    Dark (tone l u) x ∨ (Jets 2 (angle l u) x (1+l.H) ∧
      ∀ z, Jets 2 (tone l u) (x, z) (k^(-0.20:ℝ))) := by
  by_cases hx : x ∈ l.lit
  swap
  · exact .inl ((a.near_dark hx).mono fun _ h => default h)
  obtain ⟨⟨t, m⟩, hp⟩ := hx
  have he := (l.cont_echo m).continuousAt (x := x)
  by_cases hm : l.hem t (l.echo m x)
  · left
    filter_upwards [a.local_tiles x, he.eventually (h.dark _ hp.1 _ hp.2 hm)] with y loc hd z
    by_cases hy : y ∈ l.lit
    · obtain ⟨p, hy⟩ := hy
      have e := a.unique hp (loc p hy)
      subst p
      exact (here a hy _).trans (hd z)
    · exact default hy z
  have anchors : ∀ᶠ y in 𝓝 x, l.HasTile y (t, m) :=
    (he.eventually (a.inside hp.1 hp.2 hm)).mono fun _ hy => ⟨hp.1, hy⟩
  let v : X 4 := X.cons (m*l.L) 0
  right
  refine ⟨?_, fun z => ?_⟩
  · refine Copies.jets v (f := u.φ t) ?_
      (anchors.mono fun _ hy => a.graft_here hy)
    exact add (Loom.jets_mono (h.phase _ hp.1 _ hp.2) hq
      (Real.rpow_le_one_of_one_le_of_nonpos hk (by norm_num))) (lab (hc _ hp.1 _ hp.2))
  · refine Copies.jets (v, 0) (f := u.V t) ?_ ?_
    · refine Loom.jets_mono (h.fast _ hp.1 _ hp.2 (z+0)) hq ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hk) _)
        ((a.tile _ hp.1).wt_le hp.2)
    · filter_upwards [continuous_fst.continuousAt.eventually anchors] with y hy
      exact (here a hy y.2).trans (by cases y; simp [Loom.echo, v])

end Echo

local notation "motive" => (Echo.angle (rl K.val) b)
local notation "note" => (Echo.tone (rl K.val) b)

lemma Ready.fine_cost (h : d.Ready r) : d.ε ≤ 0.005 := by
  price only [h.big, h.small]

lemma Run.chirp [c.Ready] (h : d.Run r K u s b) (x : ℋ (X 4)) :
    Stock.Chirp K motive note x := by
  have dich : Ev (Dark note x ∨ (Jets 2 motive x (1+d.cost K.val) ∧
      ∀ z, Jets 2 note (x, z) (K.val ^ (-0.20:ℝ)))) := by
    evt [h.loom_ready K, h.final] with a f
    exact Echo.dichotomy a.toBoard K.one_lt.le (by unfold order; omega)
      (fun _ ht _ hx => Loom.jets_mono (a.coord _ ht _ hx) (by have := h.big; omega))
      f.toTame _
  rcases Ev.or_iff.mp dich with dark | both
  · exact .inl dark
  refine .inr ⟨d.cost K.val, h.cost K 1,
    (Proof.jet_sym (both.mono (·.1)) ?_).drift,
    Proof.jet_sym (both.mono (·.2 _)) ?_⟩
  · unfold cost
    dominance only [h.pos]
  · unfold cost
    dominance only [h.fine_cost]

/-! ### After correction -/
section After

variable [c.Ready] (h : d.Run r K u s b) (hl : K.Powers 1000 L)
  {v : ℋ TenF} (fix : (r.rig j.root).Correction L
    ((d.loom r K.val).emit K.val b) v (K.val^(-4000:ℝ)))
include h hl fix

lemma addon : Addon j.root r K u (paint+v) := by
  apply Addon.of_correction h.atlas.sound (h.fixable hl) fix
  evt [h.final, h.matching] with hf he
  intro x hx
  have ha := h.atlas.width
  rw [hf.agree x (show R - 0.2*r.d < _ by price only [hx, ha])]
  exact he (show |rad x - R| ≤ 0.30*r.d from hx.trans (by price only [ha]))

lemma slow (hx : Ev (x ∈ tube R)) (hc : Cv x y) : CvJet 2 (b.b+v) x gm y := by
  have hj : Ev (Jets (order c) (b.b - gm) x (K.val ^ (-0.20:ℝ))) := by
    evt [hx, h.final] with hx hf; exact hf.slow _ (h.sub (h.more hx))
  have hy := hc.mem_closed (tube_closed R) hx
  have hg : CAt 2 gm y := (h.atlas.g_reg y
    (le_trans (h.sub (h.more hy)) h.atlas.fits)).lower (by budget c [])
  refine (CvJet.fixed hg hc).perturb_scale (K := K) (s := K.val ^ (-0.20:ℝ)) ?_ (by dominance only)
  simp only [add_sub_right_comm]
  have hb := Proof.jet_sym (K := K) hj Gauge.Dom.refl
  refine (hb.lower (by norm_cast; unfold order; omega)).add ?_
  refine (fix.point x).of_ordinary.decost (n := 2) (by budget c [] [Rim.rig]) fun n hn => ?_
  rw [hl.valeq]
  dominance only [hn]

lemma product : Product j r K u (paint+v) := by
  refine ⟨addon h hl fix, fun y => ⟨K, motive, note, .of_forall fun _ x hx hc =>
    ⟨h.chirp x, (slow h hl fix hx hc).congr ?_ .rfl⟩⟩, ?_⟩
  · evt [h.final, h.deck K] with hf a
    rw [Echo.eval a.board hf.toNeat, add_right_comm, add_sub_cancel_right]
  intro x hx hn y hc
  have hd : Ev (x ∉ (rl K.val).lit) := by
    refine Ev.not_iff.mpr fun hmem => hn (Scale.Lo.of_ge ?_)
    evt [hmem, h.deck K] with hmem a
    have he := h.gap_lit a hmem
    refine le_trans ?_ ((he.le.trans (le_max_right 0 _)).trans (le_abs_self _))
    unfold cost
    rw [← Real.rpow_neg K.pos.le]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by price only [h.fine_cost])
  refine (slow h hl fix hx hc).congr ?_ .rfl
  evt [hd, h.deck K] with hd a
  exact ((rl K.val).emit_dark a.board hd _ _).add .rfl

end After

public theorem Start.finish [c.Ready] (h : d.Start r K u s)
    (hf : ∃ δ, d.ε ≤ δ ∧ Fine δ) (hw : Loom.Weaves d.n (order c)) :
    ∃ e : ℋ TenF, Product j r K u e := by
  obtain ⟨b, hb⟩ := h.apply_weaves K hw h.initial
  have hr : d.Run r K u s b := ⟨h, hf, hb⟩
  have hl := K.powers 1000 (by norm_num)
  obtain ⟨v, hv⟩ := h.atlas.sound.correct (hr.fixable hl)
  exact ⟨_, product hr hl hv⟩

end Rack

end Surgery

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
