module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Sample
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Bare pair match

On one flight, match given the layout variables, placements and a
*far* triple pole in gauges. Return tips and the data to propagate
the pole inward. Equations express the propagation of the triple
momentum.

After definitions, we estimate on samples, i.e. on late stages
with two observations at once. The `Pace` condition controls the
cost of change (fee) with the following main uses:

* general variations; take fee `d` for all inputs except roll,
  `M d` for roll. Then `ψ` and `zerr` have fee `M d`.
* true mass, same placement across the observations: other inputs
  fee `d`. Then `ψ` and `zerr` have fee `M ε² d` even on far-out flights,
  with `ε` the exponential rate at the near depth.
* likewise, with roll fee only `b`, between central rate times `d` and
  `d`. Momenta have fee `b`. Later used for the near-affine behavior in
  the center equations.

The small size and fee gains rely on:

* using the frame on a half, hence very small tilts along it;
* matching with near-axis data (small offsets `thin`); some
  dependencies only through rectangular errors at zero offset;
* the layout assumptions of exponentially small speed shifts;
* the pair solution vs test bound, not charging wide placement error.

Applications can use the formulas in `Stage.Laws` at late stages, and
the estimates on samples. Pace builders for these uses: `Sample.general`,
`Sample.genuine`.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Filter Set NC Predict
open Three (Dim)
open scoped RealInnerProductSpace Topology FastNormed FastBox FastBoxCLM FastCoord FastMatch

variable {D : Dim} {r : ℕ} {B : Study D r}

/-- Local input for a flight. -/
abbrev Bare (D : Dim) := (Mass D.Body × ℝ) × Both (Wide D) × ℝ × ℝ

def Bare.m (x : Bare D) := x.1.1
def Bare.u (x : Bare D) := x.1.2
def Bare.W (x : Bare D) := x.2.1
def Bare.φ (x : Bare D) := x.2.2.1
def Bare.z (x : Bare D) := x.2.2.2

def Study.band (B : Study D r) (i : ℤ) : Wide D := (B.terminal i).band
def Study.site (B : Study D r) (e : Edge) (s : Slot) := B.col.site (s.enc e)

namespace Stage

variable (g : Stage B) (e : Edge) (x : Bare D)

structure Fits : Prop where
  m : ‖x.m - B.m‖ ≤ g.δ
  u : x.u ∈ Icc (-1) 1
  W (s : Slot) : ‖s.get x.W - B.band (s.enc e)‖ ≤ g.δ
  φ : |x.φ| ≤ 4 * g.σ
  z : |x.z| ≤ g.σ

/-! ## The definitions: pair solve -/

def col (s : Slot) := B.col.wish g.w.tape e (s.side e.side)
def wish (s : Slot) := g.scene.wish x.1 e (s.side e.side)
def ray (s : Slot) := g.scene.ray x.1 e (s.side e.side)
def U := g.scene.half x.1 e.side
def tilt (s : Slot) := g.scene.tilt x.1 e (s.side e.side)

/-- Triple action, in encounter units. -/
def A (s : Slot) := B.spin (B.site e s) * (g.wish e x s).action
def ratio (s : Slot) := g.A e x s / (g.wish e x s).circ

/-- Angular data. The scalar `z` gives a rescaled axial component
of the triple momentum at the far encounter. -/
def thin : Gauge.Thin D.d :=
  (both (g.tilt e x), g.eps (e.i+1)^2 * (x.z / g.A e x .far))

def bulk : Gauge.Bulk D.d := (both (g.ratio e x), x.φ, g.U e x)

def need := B.gauge.need (g.thin e x, g.bulk e x)

def ask : Test.Ask D.d :=
  (((both (fun s => (g.wish e x s).speed), g.need e x),
    both fun s => B.param (B.site e s) x.m),
    both fun s => s.get x.W ((g.test e).acc s).out)

def answer := (g.test e).proc.answer (g.w.n e.near) (g.ask e x)

/-- Shape and twist from coupled solve. -/
def detail : Gauge.Detail D.d :=
  (both (fun s => (s.get (g.answer e x).1.2).2), (g.answer e x).1.1.2)

def kit : Gauge.Kit D.d := (g.thin e x, g.bulk e x, g.detail e x)

def decor := B.gauge.decor (g.test e).flip (g.kit e x)

/-! ## Local outputs -/

def tip (s : Slot) : Tip D.d :=
  ((s.get (g.answer e x).1.1.1, s.get (g.answer e x).1.2),
    (g.decor e x).pole s, (g.decor e x).yaw s, (g.decor e x).yaw s - s.get (g.answer e x).2)

def ψ := (g.decor e x).shift

/-- Defect between binary and triple momentum in circular units;
projected into common axes. -/
def H (s : Slot) := (g.decor e x).G - g.ratio e x s • B.gauge.proj ((g.decor e x).pole s)

/-- Triple momentum in encounter units (projected). -/
def J (s : Slot) := g.A e x s • B.gauge.proj ((g.decor e x).pole s)

/-- Axial state increment. A difference of small quantities, even
on approximate inputs. In half axes. -/
def zerr :=
  (g.wish e x .near).circ * (
    ⟪g.U e x (g.H e x .near), g.tilt e x .near⟫ -
    ⟪g.U e x (g.H e x .far), g.tilt e x .far⟫) / g.eps e.i ^ 2

/-- Error scale for pair match relative to test. -/
def err := g.σ ^ 4 * B.ρ ^ e.i + g.M * dist x.m B.m

variable {g e x}

theorem Fits.box (h : g.Fits e x) (hg : g.Good) : x.1 ∈ box B.m B.rad :=
  ⟨Metric.mem_closedBall.mpr (dist_eq_norm_sub x.m B.m ▸ h.m.trans hg.radius), h.u⟩

end Stage

abbrev Stage.cost (g : Stage B) (e : Edge) := (g.test e).proc.cost

/-! ## Conclusions on a flight -/

namespace Stage

/-- Ratio of the Green-function weights, near to far. -/
def mu (g : Stage B) (e : Edge) := B.ρ ^ 2 / (g.w.out e).2

variable (g : Stage B) (e : Edge) (x : Bare D)

abbrev Solved :=
  (g.test e).toTest.Solved B.t.l (g.w.n e.near) (g.ask e x) (g.answer e x)

/-- Conclusions of matching on one flight. Includes NC safeguards. -/
structure Laws : Prop where
  circ (s) : g.σ ≤ (g.wish e x s).circ
  A (s) : g.σ ≤ g.A e x s
  ratio (s) : g.ratio e x s ∈ Icc g.δ g.δ⁻¹
  param (s) : Safe g.σ (B.param (B.site e s)) x.m
  need : Safe g.σ B.gauge.need (g.thin e x, g.bulk e x)
  patch : g.ask e x ∈ (g.test e).toTest.patch (g.cost e)
  decor : Safe g.σ (B.gauge.decor (g.test e).flip) (g.kit e x)
  solved : g.Solved e x
  read : Gauge.Read B.gauge (g.test e).flip (g.kit e x) g.δ (g.decor e x) (g.ray e x)
  bound (s : Slot) : ‖g.tip e x s‖ ≤ Model.readCost g.w B.k (s.enc e)

variable {g e x}

/-! ## Pointwise formulas -/

theorem Solved.pair (h : g.Solved e x) :
    Gauge.Pairing B.gauge (g.test e).flip (g.kit e x) :=
  ⟨h.shape, h.area⟩

theorem kit_ratio (s) : (g.kit e x).ratio s = g.ratio e x s := Slot.get_both ..

theorem kit_tilt (s) : (g.kit e x).tilt s = g.tilt e x s := Slot.get_both ..

theorem ray_image (s) :
    g.U e x (g.ray e x s) = axis D.d 0 + g.tilt e x s :=
  (add_sub_cancel ..).symm

namespace Laws
variable (hl : g.Laws e x)
include hl

theorem hits :
    (∀ s, Hit g.δ (g.tip e x s) (parity ((g.test e).flip s))
      (g.ratio e x s) (g.wish e x s).speed (g.ray e x s)) ∧
    ((g.tip e x .near).rays (parity ((g.test e).flip .near)) (g.ratio e x .near)).2 =
      ((g.tip e x .far).rays (parity ((g.test e).flip .far)) (g.ratio e x .far)).2 := by
  obtain ⟨hh, hs⟩ := hl.read.hit (g.tip e x) (fun s => by cases s <;> rfl)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨fun s => ?_, hs⟩
  have he : (g.tip e x s).orbit.1 = (g.wish e x s).speed :=
    (hl.solved.speed s).trans (Slot.get_both ..)
  rw [← he, ← kit_ratio]
  exact hh s

theorem momentum (s) : ⟪g.H e x s, g.ray e x s⟫ = 0 := by
  unfold H
  rw [← kit_ratio]
  exact hl.read.momentum s

theorem far :
    (g.tip e x .far).pole = B.gauge.pose (g.U e x, x.φ,
      g.eps (e.i+1)^2 * (x.z / g.A e x .far)) := hl.read.far

theorem J (s) :
    g.J e x s = (g.wish e x s).circ • ((g.decor e x).G - g.H e x s) := by
  unfold Stage.J H Stage.ratio
  rw [sub_sub_cancel, smul_smul, mul_div_cancel₀ _ (g.sig.trans_le (hl.circ s)).ne']

theorem column (hg : g.Good) (hm : x.m = B.m) (s : Slot) :
    OnColumn ((g.test e).site s) ((g.test e).acc s)
      (g.w.n (s.enc e)) (s.get x.W) (g.tip e x s) := by
  have he : (((g.test e).site s).plant.p, (s.get x.W) ((g.test e).acc s).out, (g.tip e x s).root)
      = Test.loc s (g.ask e x) (g.answer e x).1.1 := by
    simp only [Test.loc, ask, Slot.get_both, hm, B.valid.param, (hg.fits.test e).site]
    rfl
  rw [hg.n_slot]
  refine ⟨hl.solved.narrow s, ?_, ?_⟩
  · rw [he]
    exact hl.solved.orbit s
  · rw [he, ← hl.solved.yaw s]
    rfl

theorem axial (hd : D.d = 3) :
    ⟪g.U e x (g.J e x .far), axis D.d 0⟫ = g.eps (e.i+1)^2 * x.z := by
  have he : ⟪g.U e x (B.gauge.proj ((g.decor e x).pole .far)), axis D.d 0⟫ =
      g.eps (e.i+1)^2 * (x.z / g.A e x .far) := hl.read.axial hd
  rw [Stage.J, map_smul, real_inner_smul_left, he, mul_left_comm,
    mul_div_cancel₀ _ (g.sig.trans_le (hl.A .far)).ne']

variable (hg : g.Good) (hf : g.Fits e x)
include hg hf

theorem tilt (s) :
    ⟪g.U e x (g.H e x s), axis D.d 0⟫ = -⟪g.U e x (g.H e x s), g.tilt e x s⟫ := by
  let R : V D.d →ₗᵢ[ℝ] V D.d :=
    ⟨(g.U e x).toLinearMap, (hg.scene.isRot _ (hf.box hg) e.side).norm_map⟩
  rw [eq_neg_iff_add_eq_zero, ← inner_add_right, ← ray_image]
  exact (R.inner_map_map ..).trans (hl.momentum s)

variable (hm : x.m = B.m)
include hm

/-- Common binary momentum cancels after conversion to same units. -/
theorem balance :
    g.J e x .near - (g.w.out e).2⁻¹ • g.J e x .far =
      (g.wish e x .near).circ • (g.H e x .far - g.H e x .near) := by
  have hc : (g.wish e x .far).circ = (g.w.out e).2 * (g.wish e x .near).circ := by
    have h := hg.scene.circ x.u hf.u e
    rw [← hm] at h
    exact h
  have hp := (g.sig.trans_le (hl.circ .far)).ne'
  rw [hc] at hp
  rw [hl.J, hl.J, hc, smul_smul, inv_mul_cancel_left₀ (left_ne_zero_of_mul hp),
    ← smul_sub, sub_sub_sub_cancel_left]

/-- Express near pole from the far variables. Use balance and rewrite
the axial defect via the tilts (`H` dot ray vanishes). -/
theorem near :
    (g.tip e x .near).pole = B.gauge.pose (g.U e x, x.φ + g.ψ e x,
      g.eps e.i ^ 2 * ((g.mu e * x.z + g.zerr e x) / g.A e x .near)) := by
  refine hl.read.near.trans ?_
  rcases D.hd with hd | hd
  · exact (B.valid.gauge.pose_plane hd _).trans (B.valid.gauge.pose_plane hd _).symm
  refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
  change ⟪g.U e x (B.gauge.proj ((g.decor e x).pole .near)), axis D.d 0⟫ = g.eps e.i ^ 2 * _
  rw [← mul_div_assoc, eq_div_iff (g.sig.trans_le (hl.A .near)).ne', mul_comm,
    ← real_inner_smul_left, ← map_smul, ← Stage.J,
    sub_eq_iff_eq_add.mp (hl.balance hg hf hm), map_add, map_smul, map_smul, map_sub,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    hl.axial hd, g.eps_step, hl.tilt hg hf, hl.tilt hg hf, zerr, mu,
    mul_add (g.eps e.i ^ 2), mul_div_cancel₀ _ (pow_pos (g.eps_pos _) _).ne']
  ring

end Laws
end Stage

/-! ## Control from the layout -/

namespace Stage
variable {g : Stage B} {e : Edge} {x : Bare D}
variable (h : g.Fits e x) (hg : g.Good)
include h hg

theorem Fits.actual (s) :
    dist (g.wish e x s) (g.scene.wish (B.m, x.u) e (s.side e.side)) ≤ B.C * dist x.m B.m := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub x.m]
  have hc := (hg.scene.wish e (s.side e.side)).lip _ (h.box hg) (B.m, x.u)
    ⟨Metric.mem_closedBall_self B.radPos.le, h.u⟩
  rwa [Prod.norm_def (x.1 - _), show (x.1 - (B.m, x.u)).2 = 0 from sub_self x.u,
    norm_zero, max_eq_left (norm_nonneg _)] at hc

theorem Fits.close (s) :
    dist (g.wish e x s) (g.col e s) ≤ B.C * dist x.m B.m + B.C * B.col.rate ^ g.w.c := by
  refine (dist_triangle ..).trans (add_le_add (h.actual hg s) ?_)
  rw [dist_eq_norm_sub]
  exact (hg.scene.close e _).bound _ h.u

theorem Fits.speed (s) :
    dist (g.wish e x s).speed (g.col e s).speed ≤
      B.C * dist x.m B.m + B.C * B.col.rate ^ (g.w.c + e.i) := by
  have hf (u v : Wish) : dist u.speed v.speed ≤ dist u v := by
    rw [Prod.dist_eq]; exact le_max_left ..
  refine (dist_triangle ..).trans (add_le_add ((hf ..).trans (h.actual hg s)) ?_)
  rw [dist_eq_norm_sub]
  exact (hg.scene.speed e _).bound _ h.u

end Stage

/-! ## Estimates on samples -/

namespace Sample

/-- Pace across echoes:

* d: rough fee;
* b: fee on momenta, possibly better;
* p: fee as entering paired solve;
* M p: fee as leaving paired solve, also for the two increments.

`ε = eps_i` may be much smaller than the central `zeroRate`. -/
structure Pace {E : Echo} (g : Sample B E) (e : E.Base → Edge) (x : E → Bare D)
    (d b p : E → ℝ) : Prop where
  fits : ∀ᶠ (a : E) in E.l, (g a).Fits (e a) (x a)
  pre : E.Small (fun a => (g a).eps (e a).i ^ 2 * d a) p
  post : E.Small (fun a => (g a).M * p a) b
  rough : E.Small b d
  rotate : E.Small (fun a => (g a).zeroRate ^ 4 * d a) b
  u : E.Fee (fun a => (x a).u) d
  z : E.Fee (fun a => (x a).z) d
  φ : E.Fee (fun a => (x a).φ) b
  m : E.Fee (fun a => (x a).m) p
  W : E.Fee (fun a => (x a).W) p
  wish (s) : E.Fee (fun a => (g a).wish (e a) (x a) s) b
  speed (s) : E.Fee (fun a => ((g a).wish (e a) (x a) s).speed) p

variable {E : Echo} {g : Sample B E} {e : E.Base → Edge} {x : E → Bare D}
variable {d b p : E → ℝ} (h : g.Pace e x d b p)

section
variable (g)

theorem layoutRate (i : E.Base → ℕ) :
    E.Small (fun a => B.C * B.col.rate ^ ((g a).w.c + i a))
      (fun a => (g a).eps (i a) ^ 4) := by
  growth [fun a : E => (g a).rate (i a),
    fun a : E => pow_pos B.valid.col.rate.1 ((g a).w.c + i a)]

theorem centralRate :
    E.Small (fun a => B.C * B.col.rate ^ (g a).w.c)
      (fun a => (g a).zeroRate ^ 4) :=
  g.layoutRate (fun _ => 0)

theorem high : ∀ᶠ (a : E) in E.l, 1 ≤ (g a).M := .of_forall fun _ => (g _).high

theorem epsLim (e : E.Base → Edge) :
    E.Lim (fun a => (g a).eps (e a).i) 0 := by
  growth [g.eps (fun a => (e a).i), g.zeroRate]

end

local notation "ε" => (fun a : E => Stage.eps (g a) (Edge.i (e a)))

namespace Pace
include h

theorem box : ∀ᶠ a in E.l, (x a).1 ∈ box B.m B.rad :=
  (h.fits.and g.good).mono fun _ ha => ha.1.box ha.2

theorem finer : E.Small p b := by growth [h.post, g.high]

theorem mass : E.Track (fun a => (x a).m) B.m p :=
  ⟨by growth [h.fits.mono (fun _ h => h.m), g.delta], h.m⟩

theorem first : E.Fee (fun a => (x a).1) d :=
  (h.m.weaken (h.finer.trans h.rough)).pair h.u

theorem farRoll : E.Track (fun a => (x a).φ) 0 b :=
  ⟨by growth [h.fits.mono (fun _ h => h.φ), g.sig], h.φ⟩

theorem axial : E.Track (fun a => (x a).z) 0 d :=
  ⟨by growth [h.fits.mono (fun _ h => h.z), g.sig], h.z⟩

theorem half :
    E.Carry (fun a => (g a).U (e a) (x a) - 1) (fun a => (g a).zeroRate ^ 4) d :=
  (h.first.cost (fun a y => (g a).scene.half y (e a).side - 1)
    (g.good.mono fun _ h => h.scene.half _) h.box).weaken g.centralRate

theorem tilt (s) :
    E.Carry (fun a => (g a).tilt (e a) (x a) s) (fun a => ε a ^ 4) d :=
  (h.first.cost (fun a y => (g a).scene.tilt y (e a) (s.side (e a).side))
    (g.good.mono fun _ h => h.scene.tilt _ _) h.box).weaken (g.layoutRate fun a => (e a).i)

theorem Urate :
    E.Track (fun a => (g a).U (e a) (x a)) 1 (fun a => (g a).zeroRate ^ 4 * d a) := by
  simpa only [sub_add_cancel, zero_add] using
    (h.half.track (by growth [g.zeroRate])).add (.const 1)

theorem U : E.Track (fun a => (g a).U (e a) (x a)) 1 b :=
  h.Urate.weaken h.rotate

theorem close (s) :
    E.Lim (fun a => (g a).wish (e a) (x a) s - (g a).col (e a) s) 0 := by
  growth [(h.fits.and g.good).mono (fun _ h => h.1.close h.2 s),
    h.mass.lim, g.centralRate, g.zeroRate]

theorem positive (s) :
    ∃ c : Wish, (0 < c.action ∧ 0 < c.circ) ∧ E.Track (fun a => (g a).wish (e a) (x a) s) c b := by
  let I := Icc B.col.B⁻¹ B.col.B
  have hc : IsCompact (I ×ˢ (I ×ˢ I)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨c, hc, ht⟩ := E.compact hc (fun a => (g a).col (e a) s) (.of_forall fun a =>
    let hw := B.valid.col.box (g a).w.tape (e a) (s.side (e a).side)
    ⟨hw.speed, hw.action, hw.circ⟩)
  have hp := inv_pos.mpr B.valid.col.pos
  exact ⟨c, ⟨hp.trans_le hc.2.1.1, hp.trans_le hc.2.2.1⟩, ht.other (h.close s), h.wish s⟩

theorem circ (s) :
    ∃ y > 0, E.Track (fun a => ((g a).wish (e a) (x a) s).circ) y b := by
  obtain ⟨_, hc, ht⟩ := h.positive s
  exact ⟨_, hc.2, ht.snd.snd⟩

theorem A (s) : ∃ y > 0, E.Track (fun a => (g a).A (e a) (x a) s) y b := by
  obtain ⟨c, hc, ht⟩ := h.positive s
  obtain ⟨j, hj⟩ := E.finite (fun a => B.site (e a) s)
  refine ⟨_, mul_pos (B.valid.spin j) hc.1,
    ((Echo.Track.const (B.spin j)).mul ht.snd.fst).cong ?_⟩
  exact hj.mono fun a ha => by rw [← ha]; rfl

theorem ratio (s) : ∃ y > 0, E.Track (fun a => (g a).ratio (e a) (x a) s) y b := by
  obtain ⟨_, ha, ha'⟩ := h.A s
  obtain ⟨_, hc, hc'⟩ := h.circ s
  exact ⟨_, div_pos ha hc, ha'.div hc' hc.ne'⟩

theorem bulk :
    ∃ c : Both ℝ, (∀ s : Slot, 0 < s.get c) ∧
      E.Track (fun a => (g a).bulk (e a) (x a)) (c, 0, 1) b := by
  obtain ⟨y, hy, hy'⟩ := h.ratio .near
  obtain ⟨z, hz, hz'⟩ := h.ratio .far
  exact ⟨(y, z), fun | .near => hy | .far => hz, (hy'.pair hz').pair (h.farRoll.pair h.U)⟩

theorem thin : E.Carry (fun a => (g a).thin (e a) (x a)) (fun a => ε a ^ 2) d := by
  obtain ⟨_, ha, ha'⟩ := h.A .far
  refine (((h.tilt .near).pair (h.tilt .far)).weaken (by growth [g.epsLim e])).pair ?_
  refine ((h.axial.div (ha'.weaken h.rough) ha.ne').scale
    (fun a => (g a).eps ((e a).i + 1) ^ 2)).weaken ?_
  growth [fun a : E => (g a).eps_step (e a).i]

theorem thinTrack :
    E.Track (fun a => (g a).thin (e a) (x a)) 0 (fun a => ε a ^ 2 * d a) :=
  h.thin.track (by growth [g.epsLim e])

theorem need :
    E.Carry (fun a => (g a).need (e a) (x a) - (axis D.d 0, 0)) (fun a => ε a ^ 2) d ∧
    ∀ᶠ (a : E) in E.l, Safe (g a).σ B.gauge.need
      ((g a).thin (e a) (x a), (g a).bulk (e a) (x a)) := by
  obtain ⟨_, hc, ht⟩ := h.bulk
  have hw := B.valid.gauge.works (fun _ => false) hc (by norm_num : (0:ℝ) < 1/2000)
    (by norm_num)
  constructor
  · refine h.thinTrack.rect (by simpa only [sub_zero] using h.thin.1) (ht.weaken h.rough)
      hw.need.analyticAt ?_
    exact (ht.lim.eventually hw.need_vertical).mono fun _ ha => by rw [ha]; rfl
  · exact Echo.Lim.safe (h.thinTrack.lim.prodMk_nhds ht.lim) g.sig hw.need

theorem needFee : E.Fee (fun a => (g a).need (e a) (x a)) p := by
  simpa only [sub_add_cancel] using
    (h.need.1.2.weaken h.pre).add (.const (axis D.d 0, 0))

end Pace

/-! ## Coupling inputs -/

local notation "K" => (fun a : E => Stage.cost (g a) (e a))
local notation "ω" => (fun a : E => Stage.err (g a) (e a) (x a))

theorem cap (g : Sample B E) (e : E.Base → Edge) :
    ∀ᶠ (a : E) in E.l, 1 ≤ (g a).cost (e a) ∧ (g a).cost (e a) ≤ (g a).M :=
  g.good.mono fun _ ha => ⟨(ha.fits.test _).solution.cost, (ha.fits.test _).cap⟩

theorem decay (_g : Sample B E) (i : E.Base → ℕ) :
    ∀ᶠ (a : E) in E.l, 0 < B.ρ ^ i a ∧ B.ρ ^ i a ≤ 1 :=
  .of_forall fun _ => ⟨pow_pos B.rate _, pow_le_one₀ B.rate.le B.rate_lt.le⟩

namespace Pace
include h

theorem error : E.Small ω (fun a => (g a).σ ^ 4) := by
  unfold Stage.err
  growth [h.fits.mono (fun _ h => h.m), g.margin, g.high, g.decay (fun a => (e a).i)]

end Pace

section
variable (g e x)

theorem errMass :
    E.Small (fun a => dist (x a).m B.m) (fun a => ω a / K a) := by
  unfold Stage.err
  growth [g.cap e, g.decay (fun a => (e a).i)]

theorem errTwist : E.Small (fun a => (g a).σ ^ 4 * B.ρ ^ (e a).i) ω := by
  unfold Stage.err
  growth [g.high, g.decay (fun a => (e a).i)]

theorem errEps : E.Small (fun a => ε a ^ 2) (fun a => ω a / K a) := by
  growth [g.cap e, g.errTwist e x, g.eps_mul (fun a => (e a).i), g.epsLim e, g.rates]

end

namespace Pace
include h

theorem speedNear (s) :
    E.Near (fun a => ((g a).wish (e a) (x a) s).speed)
      (fun a => s.get ((g a).test (e a)).speeds) (fun a => ω a / K a) := by
  apply Echo.Near.trans (g := fun a => ((g a).col (e a) s).speed)
  · growth [(h.fits.and g.good).mono (fun _ h => h.1.speed h.2 s),
      g.layoutRate (fun a => (e a).i), g.errMass e x, g.errEps e x, g.epsLim e]
  · have hm : ∀ᶠ (a : E) in E.l,
        K a * |((g a).col (e a) s).speed - s.get ((g a).test (e a)).speeds| ≤
          (g a).σ ^ 4 * B.ρ ^ (e a).i :=
      g.good.mono fun _ h => (h.fits.test _).mismatch s
    growth [hm, g.cap e, g.errTwist e x]

theorem param (s : Slot) :
    E.Near (fun a => B.param (B.site (e a) s) (x a).m)
      (fun a => (((g a).test (e a)).site s).plant.p) (fun a => ω a / K a) ∧
    E.Fee (fun a => B.param (B.site (e a) s) (x a).m) p ∧
    ∀ᶠ (a : E) in E.l, Safe (g a).σ (B.param (B.site (e a) s)) (x a).m := by
  obtain ⟨j, hj⟩ := E.finite (fun a => B.site (e a) s)
  have hn := B.valid.paramNC j
  refine ⟨?_, (h.mass.post hn.analyticAt).fee.cong
    (hj.mono fun _ ha => by rw [ha]), ?_⟩
  · obtain ⟨C, S, hS, hl⟩ := hn.analyticAt.contDiffAt.exists_lipschitzOnWith
    have hd : ∀ᶠ (a : E) in E.l, dist (B.param (B.site (e a) s) (x a).m)
        (((g a).test (e a)).site s).plant.p ≤ C * dist (x a).m B.m := by
      filter_upwards [hj, g.good, h.mass.lim.eventually hS] with a ha hg hm
      rw [(hg.fits.test _).site]
      change dist _ (B.station (B.site (e a) s)).plant.p ≤ _
      rw [ha, ← B.valid.param]
      exact hl.dist_le_mul _ hm _ (mem_of_mem_nhds hS)
    growth [hd, g.errMass e x]
  · exact ((h.mass.lim.safe g.sig hn).and hj).mono fun _ h => h.2.symm ▸ h.1

theorem askNear :
    E.Near (fun a => ((g a).ask (e a) (x a)).1) (fun a => ((g a).test (e a)).toTest.ask.1)
      (fun a => ω a / K a) := by
  have hn : E.Near (fun a => (g a).need (e a) (x a)) (fun _ => (axis D.d 0, 0))
      (fun a => ε a ^ 2) := h.need.1.1
  exact (((h.speedNear .near).pair (h.speedNear .far)).pair (hn.weaken (g.errEps e x))).pair
    ((h.param .near).1.pair (h.param .far).1)

theorem patch : ∀ᶠ (a : E) in E.l,
    (g a).ask (e a) (x a) ∈ ((g a).test (e a)).toTest.patch (K a) := by
  have hf : ∀ᶠ (a : E) in E.l,
      dist ((g a).ask (e a) (x a)).1 ((g a).test (e a)).toTest.ask.1 < (K a)⁻¹ := by
    growth [h.askNear, h.error, g.cap e, g.sig]
  have hw : ∀ᶠ (a : E) in E.l, (g a).δ < (K a)⁻¹ := by
    growth [g.margin, g.cap e, g.sig]
  filter_upwards [hf, hw, h.fits, g.good] with a hf hw hx hg
  rw [Test.patch, Metric.mem_ball, Prod.dist_eq]
  refine max_lt hf (lt_of_le_of_lt (Slot.dist_le fun s => ?_) hw)
  rw [Stage.ask, Test.ask]
  dsimp only
  rw [Slot.get_both, Slot.get_both, (hg.fits.test _).site]
  refine (dist_le_pi_dist ..).trans ?_
  rw [dist_eq_norm_sub]
  exact hx.W s

theorem ask : E.Fee (fun a => (g a).ask (e a) (x a)) p := by
  have hw (s : Slot) : E.Fee (fun a => s.get (x a).W (((g a).test (e a)).acc s).out) p := by
    refine h.W.of_dist (C := 1) (.of_forall fun a => ?_)
    rw [one_mul]
    exact (dist_le_pi_dist (s.get (x a).W) (s.get (x a.alt).W) _).trans (s.dist_get_le ..)
  exact ((((h.speed .near).pair (h.speed .far)).pair h.needFee).pair
    ((h.param .near).2.1.pair (h.param .far).2.1)).pair ((hw .near).pair (hw .far))

/-! ## Coupling estimates -/

theorem solved : ∀ᶠ (a : E) in E.l, (g a).Solved (e a) (x a) :=
  (g.good.and h.patch).mono fun _ h => (h.1.works _).solves _ h.2

/-- The key approximation: match output (excluding yaw) differs
from test ideal by O(ω), where

* ω (`Stage.err`) is O(σ⁴).
* At true mass it is σ⁴ times the geometric decay `ρ^i`.

This uses speed mismatch controlled by test-dependent cost K,
already included in test selection. Errors due to mass change can
pay even the page cost M (an upper bound on K); errors due to
nonzero tilts etc. can pay it too by sufficiently large central
size. Importantly we need no additive error due to wide placement. -/
theorem answerNear :
    E.Near (fun a => ((g a).answer (e a) (x a)).1)
      (fun a => ((g a).test (e a)).toTest.ideal) ω := by
  have he : ∀ᶠ (a : E) in E.l, dist ((g a).answer (e a) (x a)).1
      ((g a).test (e a)).toTest.ideal ≤ K a * (ε a ^ 4 +
        dist ((g a).ask (e a) (x a)).1 ((g a).test (e a)).toTest.ask.1) := by
    filter_upwards [g.good, h.patch, g.cap e] with a hg hp hc
    exact ((hg.works _).close _ hp).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (hg.lag _) _) (zero_le_one.trans hc.1))
  growth [he, h.askNear, g.errEps e x, g.epsLim e]

theorem answerFee :
    E.Fee (fun a => ((g a).answer (e a) (x a)).1) (fun a => (g a).M * p a) := by
  have hf : ∀ᶠ (a : E) in E.l, dist ((g a).answer (e a) (x a)).1
      ((g a.alt).answer (e a.alt) (x a.alt)).1 ≤ K a *
        dist ((g a).ask (e a) (x a)) ((g a.alt).ask (e a.alt) (x a.alt)) := by
    filter_upwards [g.good, h.patch, E.alt.eventually h.patch] with a hg hp hp'
    exact (hg.works _).lip _ hp _ hp'
  growth [hf, h.ask, g.cap e]

theorem answer (s : Slot) :
    E.Carry (fun a => ((g a).answer (e a) (x a)).1) (fun a => (g a).tax (s.enc (e a))) b := by
  have hb : ∀ᶠ (a : E) in E.l, ‖((g a).test (e a)).toTest.ideal‖ ≤ (g a).M :=
    g.good.mono fun _ hg =>
      (hg.fits.test _).solution.bound.trans (hg.fits.test _).cap
  constructor
  · have hm : E.Small (fun a => ((g a).answer (e a) (x a)).1) (fun a => (g a).M) := by
      growth [hb, h.answerNear, h.error, g.high, g.sig]
    growth [hm, g.tax (fun a => s.enc (e a)), g.rates]
  · exact (h.answerFee.weaken h.post).weaken (by growth [g.tax (fun a => s.enc (e a))])

theorem yaw (s : Slot) :
    E.Carry (fun a => s.get ((g a).answer (e a) (x a)).2) (fun a => (g a).tax (s.enc (e a))) b := by
  constructor
  · have hb : ∀ᶠ (a : E) in E.l, |s.get ((g a).answer (e a) (x a)).2| ≤
        (g a).tax (s.enc (e a)) := by
      filter_upwards [g.good, h.patch] with a hg hp
      refine ((hg.works _).yaw s _ hp).trans ?_
      rw [← hg.n_slot]
      exact (g a).fee _
    growth [hb]
  · have hf : ∀ᶠ (a : E) in E.l, dist (s.get ((g a).answer (e a) (x a)).2)
        (s.get ((g a.alt).answer (e a.alt) (x a.alt)).2) ≤ (g a).tax (s.enc (e a)) *
          (K a * dist ((g a).ask (e a) (x a)) ((g a.alt).ask (e a.alt) (x a.alt))) := by
      filter_upwards [g.good, h.patch, E.alt.eventually h.patch, g.cap e] with a hg hp hp' hc
      refine ((hg.works _).yawLip s _ hp _ hp').trans ?_
      rw [← hg.n_slot]
      exact mul_le_mul_of_nonneg_right ((g a).fee _)
        (mul_nonneg (zero_le_one.trans hc.1) dist_nonneg)
    growth [hf, h.ask, g.cap e, h.post]

theorem twistNear :
    E.Near (fun a => ((g a).detail (e a) (x a)).2) (fun a => ((g a).test (e a)).twist) ω :=
  h.answerNear.fst.snd

theorem twistFee :
    E.Fee (fun a => ((g a).detail (e a) (x a)).2) (fun a => (g a).M * p a) :=
  h.answerFee.fst.snd

end Pace

section
variable (g e)

theorem testTwist : E.Small (fun a => ((g a).test (e a)).twist) (fun a => (g a).σ ^ 4) := by
  have ht : ∀ᶠ (a : E) in E.l, |((g a).test (e a)).twist| ≤ (g a).σ ^ 4 :=
    g.good.mono fun _ h => (h.fits.test _).twist
  growth [ht]

end

namespace Pace
open Two.Final.Match (aim)
include h

theorem shape {q : ℝ} (hq : E.Lim (fun a => B.I.q (e a)) q) (s : Slot) :
    E.Lim (fun a => (s.get ((g a).answer (e a) (x a)).1.2).2) (aim _ (0, q)) := by
  have ht : E.Lim (fun a => aim D.d (0, B.I.q (e a))) (aim _ (0, q)) :=
    (Center.pack D.d).continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds.prodMk_nhds hq).prodMk_nhds tendsto_const_nhds)
  have hs : E.Lim (fun a => (s.get ((g a).test (e a)).toTest.ideal.2).2) (aim _ (0, q)) := by
    apply ht.other
    have hb : ∀ᶠ (a : E) in E.l, dist (s.get ((g a).test (e a)).toTest.ideal.2).2
        (aim _ (0, B.I.q (e a))) ≤ (g a).σ ^ 4 :=
      g.good.mono fun _ h => (h.fits.test _).shape s
    growth [hb, g.sig]
  apply hs.other
  growth [(h.answerNear.snd.slot s).snd, h.error, g.sig]

theorem detail {q : ℝ} (hq : E.Lim (fun a => B.I.q (e a)) q) :
    E.Track (fun a => (g a).detail (e a) (x a)) (both (fun _ => aim _ (0, q)), 0) b :=
  ⟨(h.shape hq .near |>.prodMk_nhds (h.shape hq .far)).prodMk_nhds
      (show E.Lim (fun a => ((g a).detail (e a) (x a)).2) 0 from by
        growth [h.twistNear, h.error, g.testTwist e, g.sig]),
    (((h.answerFee.snd.fst.snd).pair h.answerFee.snd.snd.snd).pair h.twistFee).weaken h.post⟩

/-- Pass to a limit where we have analytic coordinates. -/
theorem seed :
    ∃ i c q, (∀ᶠ (a : E) in E.l, ((g a).test (e a)).flip = i) ∧
      E.Lim (fun a => B.I.q (e a)) q ∧ Gauge.WorksNear B.gauge i c q ∧
      E.Track (fun a => (g a).kit (e a) (x a)) (Gauge.seed _ c q) b := by
  obtain ⟨i, hi⟩ := E.finite fun a => ((g a).test (e a)).flip
  obtain ⟨c, hc, ht⟩ := h.bulk
  obtain ⟨q, hq, hq'⟩ := E.compact isCompact_Icc (fun a => B.I.q (e a))
    (.of_forall fun _ => B.valid.ideal.band _)
  exact ⟨i, c, q, hi, hq', B.valid.gauge.works i hc (B.valid.tiny.1.trans_le hq.1)
      (hq.2.trans_lt B.valid.tiny.2),
    (h.thinTrack.weaken (h.pre.trans h.finer)).pair (ht.pair (h.detail hq'))⟩

/-! ## Outputs -/

theorem decor : ∃ y, E.Track (fun a => (g a).decor (e a) (x a)) y b := by
  obtain ⟨_, _, _, hi, -, hw, ht⟩ := h.seed
  exact ⟨_, (ht.post hw.decor.analyticAt).cong
    (hi.mono fun _ ha => by rw [← ha]; rfl)⟩

theorem G (hd : D.d = 3) {q : ℝ} (hq : E.Lim (fun a => B.I.q (e a)) q) :
    E.Lim (fun a => ((g a).decor (e a) (x a)).G) (q • axis D.d 1) := by
  obtain ⟨_, _, _, hi, hq', hw, ht⟩ := h.seed
  rw [tendsto_nhds_unique hq hq', ← hw.momentum hd]
  exact (ht.post hw.decor.analyticAt).fst.snd.lim.congr'
    (hi.mono fun _ ha => by rw [← ha]; rfl)

theorem tip (s : Slot) :
    E.Carry (fun a => (g a).tip (e a) (x a) s) (fun a => (g a).tax (s.enc (e a))) b := by
  obtain ⟨_, ht⟩ := h.decor
  have ht' := (ht.snd.slot s).carry (v := fun a => (g a).tax (s.enc (e a)))
    (by growth [g.tax (fun a => s.enc (e a))])
  exact (((h.answer s).fst.fst.slot s).pair ((h.answer s).snd.slot s)).pair
    (ht'.fst.pair (ht'.snd.pair (ht'.snd.sub (h.yaw s))))

theorem J (s) : ∃ y, E.Track (fun a => (g a).J (e a) (x a) s) y b := by
  obtain ⟨_, ht⟩ := h.decor
  obtain ⟨_, -, ha⟩ := h.A s
  exact ⟨_, ha.smul ((ht.snd.slot s).fst.post (B.gauge.proj.analyticAt _))⟩

theorem H (s) : ∃ y, E.Track (fun a => (g a).H (e a) (x a) s) y b := by
  obtain ⟨_, ht⟩ := h.decor
  obtain ⟨_, -, hr⟩ := h.ratio s
  exact ⟨_, ht.fst.snd.sub (hr.smul ((ht.snd.slot s).fst.post (B.gauge.proj.analyticAt _)))⟩

theorem zerr : E.Carry (fun a => (g a).zerr (e a) (x a)) (fun a => ε a ^ 2) d := by
  have ht (s) : E.Carry
      (fun a => ⟪(g a).U (e a) (x a) ((g a).H (e a) (x a) s), (g a).tilt (e a) (x a) s⟫)
      (fun a => ε a ^ 4) d := by
    obtain ⟨_, hH⟩ := h.H s
    exact (h.tilt s).bilin (innerSL ℝ)
      (((h.U.pair hH).post ((ContinuousLinearMap.id ℝ _).analyticAt_bilinear _)).weaken h.rough)
  obtain ⟨_, -, hc⟩ := h.circ .near
  unfold Stage.zerr
  simp only [div_eq_inv_mul]
  exact ((((ht .near).sub (ht .far)).bilin (ContinuousLinearMap.mul ℝ ℝ)
    (hc.weaken h.rough)).scale (fun a => ((g a).eps (e a).i ^ 2)⁻¹)).weaken (by growth)

/-- The roll shift tracks the solved twist, to very high precision. -/
theorem offset :
    E.Carry (fun a => (g a).ψ (e a) (x a) - ((g a).detail (e a) (x a)).2)
      (fun a => ε a ^ 2) d := by
  obtain ⟨i, _, _, hi, -, hw, ht⟩ := h.seed
  refine h.thinTrack.rect (by simpa only [sub_zero] using h.thin.1)
    (ht.snd.weaken h.rough) (analyticAt_fst.comp (analyticAt_fst.comp hw.decor.analyticAt)) ?_
  filter_upwards [hi, ht.snd.lim.eventually hw.shift_vertical] with a ha hv
  exact congrArg₂ _ (by rw [← ha]; rfl) hv.symm

theorem ψNear :
    E.Near (fun a => (g a).ψ (e a) (x a)) (fun a => ((g a).test (e a)).twist) ω :=
  .trans (h.offset.1.trans (by growth [g.errEps e x, g.cap e])) h.twistNear

theorem ψ : E.Small (fun a => (g a).ψ (e a) (x a)) (fun a => (g a).σ ^ 4) := by
  growth [h.ψNear, h.error, g.testTwist e]

theorem ψFee : E.Fee (fun a => (g a).ψ (e a) (x a)) (fun a => (g a).M * p a) := by
  simpa only [sub_add_cancel] using
    (h.offset.2.weaken (by growth [g.high, h.pre])).add h.twistFee

theorem laws : ∀ᶠ (a : E) in E.l, (g a).Laws (e a) (x a) := by
  obtain ⟨i, _, _, hi, -, hw, ht⟩ := h.seed
  have hall : ∀ᶠ (a : E) in E.l, ∀ s : Slot,
      (g a).σ ≤ ((g a).wish (e a) (x a) s).circ ∧
      (g a).σ ≤ (g a).A (e a) (x a) s ∧
      (g a).ratio (e a) (x a) s ∈ Icc (g a).δ (g a).δ⁻¹ ∧
      Safe (g a).σ (B.param (B.site (e a) s)) (x a).m ∧
      ‖(g a).tip (e a) (x a) s‖ ≤ Model.readCost (g a).w B.k (s.enc (e a)) := by
    refine eventually_all.mpr fun s => ?_
    obtain ⟨_, hc, hc'⟩ := h.circ s
    obtain ⟨_, ha, ha'⟩ := h.A s
    obtain ⟨_, hr, hr'⟩ := h.ratio s
    have lower {f g : E → ℝ} {y : ℝ} (hy : 0 < y)
        (hf : E.Lim f 0) (hg : E.Lim g y) : ∀ᶠ a in E.l, f a ≤ g a :=
      (hf.eventually_lt hg hy).mono fun _ h => h.le
    refine (lower hc g.sig hc'.lim).and
      ((lower ha g.sig ha'.lim).and
        (((lower hr g.delta hr'.lim).and ?_).and
          ((h.param s).2.2.and ?_)))
    · growth [hr'.lim, g.delta, fun a : E => (g a).delta]
    · simp only [Stage.readCost]
      growth [(h.tip s).1, g.tax (fun a => s.enc (e a)), g.zeroRate]
  filter_upwards [hall, hi, h.need.2, h.patch, ht.lim.safe g.sig hw.decor, h.solved, g.good,
    h.box, (ht.lim.prodMk g.delta).eventually hw.reads] with a hall hi hn hp hd hs hg hb hr
  subst i
  exact ⟨fun s => (hall s).1, fun s => (hall s).2.1, fun s => (hall s).2.2.1,
    fun s => (hall s).2.2.2.1, hn, hp, hd, hs,
    hr hs.pair (hg.scene.isRot _ hb _) _ (fun s => hg.scene.unit _ hb _ _)
      (fun s => by rw [Stage.kit_tilt]; exact Stage.ray_image s),
    fun s => (hall s).2.2.2.2⟩

end Pace
end Sample

/-! ## Pace constructors -/

namespace Sample

variable {E : Echo} (g : Sample B E) {e : E.Base → Edge} {x : E → Bare D}
variable {d b : E → ℝ}

/-- All inputs may vary. Far roll fee gets special allowance
(to account for bounds on its primitive part). -/
theorem general
    (hf : ∀ᶠ (a : E) in E.l, (g a).Fits (e a) (x a))
    (hmu : E.Fee (fun a => (x a).1) d)
    (hW : E.Fee (fun a => (x a).W) d)
    (hφ : E.Fee (fun a => (x a).φ) (fun a => (g a).M * d a))
    (hz : E.Fee (fun a => (x a).z) d) :
    g.Pace e x (fun a => (g a).M * d a) (fun a => (g a).M * d a) d := by
  have hw (s) : E.Fee (fun a => (g a).wish (e a) (x a) s) d :=
    (hmu.cost (fun a y => (g a).scene.wish y (e a) (s.side (e a).side))
      (g.good.mono fun _ h => h.scene.wish _ _)
      ((hf.and g.good).mono fun _ h => h.1.box h.2)).2.weaken (by growth)
  have hwk : E.Small d (fun a => (g a).M * d a) := by growth [g.high]
  exact ⟨hf, by growth [g.rates, g.eps (fun a => (e a).i)],
    by growth, by growth, by growth [g.zeroRate],
    hmu.snd.weaken hwk, hz.weaken hwk, hφ, hmu.fst, hW,
    fun s => (hw s).weaken hwk, fun s => (hw s).fst⟩

/-- True mass, same placement. For slightly smaller-than-rough
momentum fee it suffices that the far roll also have this fee. -/
theorem genuine
    (hf : ∀ᶠ (a : E) in E.l, (g a).Fits (e a) (x a))
    (hm : ∀ᶠ a in E.l, (x a).m = B.m)
    (hW : ∀ᶠ a in E.l, (x a).W = (x a.alt).W)
    (hu : E.Fee (fun a => (x a).u) d)
    (hφ : E.Fee (fun a => (x a).φ) b)
    (hz : E.Fee (fun a => (x a).z) d)
    (hb : E.Small b d)
    (hl : E.Small (fun a => (g a).zeroRate * d a) b) :
    g.Pace e x d b (fun a => (g a).eps (e a).i ^ 2 * d a) := by
  refine ⟨hf, by growth, by growth [hl, g.rates, g.eps (fun a => (e a).i)], hb,
    by growth [hl, g.zeroRate], hu, hz, hφ,
    (Echo.Fee.const _).cong (hm.mono fun _ h => h.symm), .same hW, ?_, ?_⟩
  · intro s
    have hw := hu.cost (fun a y => (g a).scene.wish (B.m, y) (e a) (s.side (e a).side) -
        (g a).col (e a) s)
      (g.good.mono fun _ h => h.scene.close _ _) (hf.mono fun _ h => h.u)
    exact (hw.2.weaken (by growth [g.centralRate, g.zeroRate, hl])).offset
      (fun a => (g a).col (e a) s) (hm.mono fun _ h => by rw [← h]; rfl)
  · intro s
    have hw := hu.cost (fun a y => ((g a).scene.wish (B.m, y) (e a) (s.side (e a).side)).speed -
        ((g a).col (e a) s).speed)
      (g.good.mono fun _ h => h.scene.speed _ _) (hf.mono fun _ h => h.u)
    exact (hw.2.weaken (by growth [g.layoutRate (fun a => (e a).i), g.epsLim e])).offset
      (fun a => ((g a).col (e a) s).speed) (hm.mono fun _ h => by rw [← h]; rfl)

theorem somePace (hf : ∀ᶠ (a : E) in E.l, (g a).Fits (e a) (x a)) :
    ∃ d b p, g.Pace e x d b p := by
  have hx := Echo.Fee.refl x
  exact ⟨_, _, _, g.general hf hx.fst hx.snd.fst
    (hx.snd.snd.fst.weaken (by growth [g.high])) hx.snd.snd.snd⟩

end Sample

theorem Study.laws (B : Study D r) :
    ∀ᶠ g in B.late, ∀ e x, g.Fits e x → g.Laws e x := by
  by_contra h
  obtain ⟨E, g, he⟩ := Study.counterexample h
  push Not at he
  choose e x hf hn using he
  obtain ⟨_, _, _, hp⟩ := g.somePace (e := e) (x := fun a => x a)
    (.of_forall fun a => hf a)
  obtain ⟨a, ha⟩ := hp.laws.exists
  exact hn a ha

end OAI.MathematicalPhysics.NewtonianGravity.One.Match
