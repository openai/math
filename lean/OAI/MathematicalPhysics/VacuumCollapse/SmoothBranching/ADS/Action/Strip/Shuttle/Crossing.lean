module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle.Router
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Crossing a pair of gauge transformations

Part of strip initiation for reversal, ADS `xlocal`. Quantitative analysis
of two gauge changes (`Lap`s), local on the strip. We compare one problem
to a milder one whose sources and solution are small and have inexpensive
derivatives to all orders.

We give here all the **local** steps of a bootstrap:

* Assume the movement, gauge parameter and gauged phases already have
  the desired prices but with a loss. (We use rates with primes:
  `move'`, `low'`, `mid'`.)
* Price the leading spike and the errors.
* Once the non-local recovery operators give the potential and split
  curvature at the desired prices (no loss), so too for the exterior
  derivative of connection, and for vertical derivative of gauge parameter.
* Once connection and gauge parameter are recovered at the desired prices,
  so too for differentiated movements by soldering.

The other files handle the non-local steps, continuity argument,
existence/completion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed
open scoped Real ContDiff Topology
sb_fix_matrix

open SmoothBranching.Extensions
open scoped IsPolyMap Ultra.Auction
open Ruler Rate CEFE Adapter
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

/-! ## Local recovery formulas -/

def repack (z : Tcr × Reduced) := packSplit z.1 z.2

def recB (z : Tcr × Reduced) := conjugateB (repack z)

def rep (z : Snapshot) := repack (z.1,z.2.a,z.2.c,z.2.F)

def recA (z : Snapshot × Two TAlg) := recConn (rep z.1) (pocket z.2)

/-- Recovery polynomial missing the `G` residual row. -/
def recU (z : Snapshot) := recHigh (rep z) 0

lemma polyB : IsPolyMap recB := by poly_fam_map
lemma polyA : IsPolyMap recA := by poly_fam_map
lemma polyU : IsPolyMap recU := by poly_fam_map

lemma recA_eq (z : Snapshot) (r : Res) : recA (z,r.F) = recConn (rep z) r := by
  unfold recA recConn
  rfl

lemma recU_eq (z : Snapshot) (r : Res) :
    recHigh (rep z) r = r.G + recU z := by
  unfold recU recHigh
  have he : (0 : Res).G = 0 := rfl
  rw [he]
  abel

variable [Kinematics]

namespace Lap

abbrev a (l : Lap) : ESU → Frm TAlg := fun p => (l.dst p).a

/-- Driver of the potential and part of the recovery of split curvature. -/
abbrev U (l : Lap) := high l.dst

abbrev curlA (l : Lap) := connDiff l.a
abbrev curlU (l : Lap) := highDiff₂ l.U

end Lap

namespace Fly
variable {l : Lap} {x : V 4} [SplitAPI] [ChangeAPI] [RawAPI] (h : Fly l x)
include h

lemma cm : Cm ESU ∞ l.dst := cm_gauging h.sigma h.c h.src

omit [RawAPI] in
lemma b :
    (l.dstAt x).b =
      recB (heart x,(l.dstAt x).a,(l.dstAt x).c,(l.dstAt x).F) :=
  (good_gauging h.sigma h.fixes (h.src_eq ▸ h.good) l.c).dual

lemma a :
    read l.curlA x = recA (l.outlet x,(l.resOut x).F) := by
  rw [recA_eq]
  unfold Lap.resOut read
  rw [Function.comp_apply,Function.comp_apply]
  exact connDiff_eq (h.cm.one _)

lemma u :
    read l.curlU x = (l.resOut x).G + recU (l.outlet x) := by
  rw [← recU_eq]
  unfold Lap.resOut read
  rw [Function.comp_apply,Function.comp_apply]
  exact highDiff₂_eq ((h.cm _).of_le (by decide))

omit [RawAPI] [SplitAPI] in
lemma cd_signal : ContDiffAt ℝ ∞ l.signal x :=
  ((cd_read (h.src _)).comp x h.cd_y).snd.snd.fst

omit [RawAPI] [SplitAPI] in
lemma cd_J : ContDiffAt ℝ ∞ l.J x := by
  have hh := smooth_jacWarp.contDiffAt.comp x
    ((cd_read (h.sigma _)).prodMk (cd_read (connDiff₀_cm h.sigma _)))
  simp only [Lap.J,read,Function.comp_def] at hh ⊢
  exact hh

omit [RawAPI] [SplitAPI] in
lemma cd_leader (hd : (l.J x).det ≠ 0) : ContDiffAt ℝ ∞ l.leader x := by
  have hh : ContDiffAt ℝ ∞ l.yoke x := (cd_read (h.sigma _)).prodMk h.cd_J
  have hd' : (l.yoke x, fr x).1.2.det ≠ 0 := hd
  have hj := (smooth_picker _ hd').comp x (hh.prodMk (cd_fr h.chart))
  simp only [Function.comp_def] at hj
  exact hj

omit [RawAPI] [SplitAPI] in
lemma near_det (hd : (l.J x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (l.J y).det ≠ 0 :=
  h.cd_J.continuousAt.matrix_det.eventually_ne hd

end Fly

/-! ## Bootstrap prices -/

variable [Request] [Design] [Scene]

/-- Small smooth baseline, input-side. -/
def Light (f : Hy (ESU → Phase)) : Prop :=
  Across (plate fabric) fun x =>
    AllJetAt coin (r2 ^ 2) (read f) x ∧
    AllJetAt coin 1 (read (residual f)) x

/-- Small smooth baseline, output-side. -/
structure Silk (l : Hy Lap) (x : Hy (V 4)) : Prop where
  phase : AllJetAt coin (r2 ^ 2) l.dstAt x
  param : AllJetAt coin (r2 ^ 2) l.s x
  map : AllJetAt coin (r2 ^ 2) (l.y - id) x

/-- Whole list of prices to be attained. -/
structure Tab (l r : Hy Lap) (k : ℕ) (q : Hy (V 4 → ℝ)) (n ν : Hy ℝ)
    (b : Budget) (x : Hy (V 4)) : Prop where
  map : Low b (k+1) q r2 n x (r2*ν) (r.y - l.y)
  phase : Mid b k q r2 n x ν (r.dstAt - l.dstAt)
  conn : Low b k q r2 n x ν (read r.a - read l.a)
  param : Low b k q r2 n x ν (r.s - l.s)
  res : Mid b k q r2 n x (ν/r2) (r.resOut - l.resOut)
  row : Low b k q r2 n x (ν/r2) (fun y => (r.resOut y).F - (l.resOut y).F)
  der : Low b k q r2 n x ν (fderiv ℝ (r.y - l.y))

variable {l r : Hy Lap} {p : Post} {k : ℕ} {Q : Hy (V 4 → ℝ)}

/-- Local setting: at a post in the interior of the strip, two gauge
changes. The source prices through one higher order are known. We grant
ourselves a bootstrap hypothesis with losses (budget `purse`). -/
structure Crossing (l r : Hy Lap) (p : Post) (k : ℕ) (Q : Hy (V 4 → ℝ)) : Prop where
  left : Ev (∀ᶠ x in 𝓝 p.x, Fly l x)
  right : Ev (∀ᶠ x in 𝓝 p.x, Fly r x)
  reach : Ev (l.y p.x ∈ plate fabric)
  land : Ev (r.y p.x ∈ plate fabric)
  opt : Ev (Q ∘ l.y =ᶠ[𝓝 p.x] p.q)
  mild : YardJet Q
  light : Light l.src
  bill : Bill Q p.n p.ν l.src r.src (k+1) (r.y p.x)
  silk : Silk l p.x
  boot : Tab l r k p.q p.n p.ν purse p.x

variable [Sparse] {x : Hy (V 4)}

section
omit [Kinematics]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (V 4 → E)}

lemma smallMild (hf : AllJetAt coin (r2 ^ 2) f x) : AllJetAt coin 1 f x :=
  fun j => (hf j).mono (by aprice [r2Fine])

lemma smallHere (hf : AllJetAt coin (r2 ^ 2) f x) : Arrives 0 (f x) :=
  Arrives.nil (b:=coin) (by aprice [(hf 0).val,r2Fine])

lemma mapMild {f : Hy (V 4 → V 4)} (hx : Ev (x ∈ dish))
    (hf : AllJetAt coin (r2 ^ 2) (f - id) x) : AllJetAt coin 1 f x :=
  fun j => ((smallMild hf j).add (.id (dishBound hx))).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

end

omit [Kinematics] in
private lemma pack {u v : Hy (V 4 → V 4)} (hp : Passage p (k+1) Q u v)
    {a b : Hy (ESU → Res)} (ha : YardJet (read a))
    (hc : Mid coin (k+1) Q r2 p.n (v p.x) (p.ν/r2) (read (b - a)))
    (hd : Low coin (k+1) Q r2 p.n (v p.x) (p.ν/r2) (fun y => (read (b - a) y).F)) :
    Cord p k leak
      (fun y => wetErr p.w ((read a ∘ u) y))
      (fun y => wetErr p.w ((read b ∘ v) y)) :=
  ((hp.carryPeak (g:=read b) ha hc).prod
    (hp.carryLeak (f:=fun y => (read a y).F) (g:=fun y => (read b y).F)
      (fun _ hy j => (ha hy j).snd.fst) hd)).order k.le_succ

section
omit [Kinematics] [Request] [Design] [Scene] [Sparse]
private lemma here {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => g (f y)) x :=
  hg.comp x hf
end

namespace Crossing
variable (h : Crossing l r p k Q)
include h

/-! ### Pricing at the samples -/

/-- The movement estimate buys a smaller budget with room to spare.
We can thus sample in the small budget; we do not need to insert
bootstrapped fields in a losing budget in the target prices. -/
lemma travel : Cord p (k+1) low l.y r.y :=
  Cord.toRate (r:=move') low ⟨mapMild p.spot.here h.silk.map,h.boot.map⟩

lemma through : Passage p (k+1) Q l.y r.y :=
  ⟨h.travel,h.reach,h.land,h.opt,h.mild,
   fun j => (h.silk.map j).mono (by aprice [r2Fine])⟩

lemma inHigh : Cord p (k+1) mid l.srcAt r.srcAt :=
  h.through.carryMid (fun _ hy => smallMild (h.light hy).1) h.bill.phase

lemma inRes :
    Cord p k leak
      (fun y => wetErr p.w (l.resIn y))
      (fun y => wetErr p.w (r.resIn y)) := by
  exact pack h.through (fun _ hy => (h.light hy).2) h.bill.res h.bill.row

lemma inConn :
    Cord p k low (fun y => (l.srcAt y).a) (fun y => (r.srcAt y).a) :=
  (h.through.carryLow
    (f:=fun y => (read l.src y).a)
    (g:=fun y => (read r.src y).a)
    (fun _ hy j => (smallMild (h.light hy).1 j).fst) h.bill.conn).order k.le_succ

lemma inBase : Arrives 0 (l.srcAt p.x) :=
  smallHere (f:=read l.src) (x:=l.y p.x) (h.light h.reach).1

lemma outBase : Arrives 0 (l.dstAt p.x) :=
  smallHere h.silk.phase

lemma paramBase : Arrives 0 (l.s p.x) :=
  smallHere h.silk.param

lemma phase' : Cord p k mid' l.dstAt r.dstAt :=
  ⟨smallMild h.silk.phase,h.boot.phase⟩

lemma conn' : Cord p k low' (read l.a) (read r.a) :=
  ⟨h.phase'.fst.base,h.boot.conn⟩

lemma param' : Cord p k low' l.s r.s :=
  ⟨smallMild h.silk.param,h.boot.param⟩

omit [Kinematics] [Sparse] h in
lemma mildHeart (hx : Ev (x ∈ dish)) : AllJetAt coin 1 heart x := by
  obtain ⟨x₀,_,h⟩ := Arrives.find compactDish hx
  exact fun _ => JetAt.of_near ((cd_read (I₀_cm _)).of_le kInf) h

lemma inlet : Cord p k mid l.inlet r.inlet := by
  have hy := h.through.sample (fun _ hu =>
    mildHeart ((fabricDish.and hu).mono fun hj => hj.1 hj.2))
  exact ((hy.toRate mid).prod h.inHigh).order k.le_succ

lemma outlet' : Cord p k mid' l.outlet r.outlet :=
  (Cord.refl (mildHeart p.spot.here)).prod h.phase'

/-! ### The yoke -/

lemma axle :
    Arrives (0,0,0) (l.s p.x,(l.srcAt p.x).a,(l.dstAt p.x).a) :=
  h.paramBase.prod
    ((h.inBase.push continuous_fst.continuousAt).prod (h.outBase.push continuous_fst.continuousAt))

variable [SplitAPI] [ChangeAPI] [RawAPI]

lemma frameBase : Arrives 1 (l.J p.x) := by
  have d := h.axle.push smooth_turn.continuousAt
  rw [turn_zero] at d
  exact d.congr (h.left.mono fun g => g.self_of_nhds.turn)

lemma yokeBase : Arrives (0,1) (l.yoke p.x) :=
  h.paramBase.prod h.frameBase

lemma frame {u : Rate} (hu : low ≤ u) (hv : u ≤ leak)
    (hc : Cord p k u (read l.a) (read r.a)) (hp : Cord p k u l.s r.s) :
    Cord p k u l.J r.J :=
  ((hp.prod ((h.inConn.toRate u hu).prod hc)).bend h.axle smooth_turn hv).congr
    (h.left.mono fun g => g.mono fun _ j => j.turn)
    (h.right.mono fun g => g.mono fun _ j => j.turn)

lemma frame' : Cord p k low' l.J r.J :=
  h.frame (by decide) (by decide) h.conn' h.param'

lemma yoke' : Cord p k low' l.yoke r.yoke :=
  h.param'.prod h.frame'

omit h [Kinematics] [Request] [Design] [Scene] [Sparse] [SplitAPI] [ChangeAPI] [RawAPI] in
private lemma det_one {J : Hy (Mat 4 4)} (h : Arrives 1 J) : Ev (J.det ≠ 0) :=
  (h.push continuousAt_id.matrix_det).tendsto.eventually_ne (by simp)

lemma detL : Ev ((l.J p.x).det ≠ 0) := det_one h.frameBase

lemma detR : Ev ((r.J p.x).det ≠ 0) := det_one (h.frame'.arrives h.frameBase)

/-! ### Spike -/

lemma leader : Cord p k low' l.leader r.leader := by
  obtain ⟨x,hx,hd⟩ := p.center
  exact (h.yoke'.prod (.refl (fun _ => frJet p.spot.here))).bend
    (h.yokeBase.prod (hd.push (cd_fr (source hx)).continuousAt))
    (smooth_picker _ (by simp))

lemma relic : Cord p k mid' l.relic r.relic :=
  (((h.yoke'.bend h.yokeBase smooth_radial.contDiffAt).toRate mid').app
    ((h.inlet.poly poly_rake).toRate mid')).sub (h.outlet'.poly poly_shear)

/-- The combination `U = high` has a vigorous peak. Extract one full
derivative with mild coefficients; the remainder has at most error size. -/
lemma spike : Spike coin k p.q r2 p.n p.x p.ν (read (r.U - l.U)) (r.signal - l.signal) l.leader := by
  refine Shuttle.spike h.leader h.inHigh.snd.snd.fst h.relic ?_ ?_
  · exact (h.left.and h.detL).mono fun g => g.1.self_of_nhds.cd_leader g.2
  filter_upwards [h.left,h.right,h.detL,h.detR] with i l' r' dl dr
  filter_upwards [l',r',l'.self_of_nhds.near_det dl,r'.self_of_nhds.near_det dr] with y a b da db
  exact ⟨a.cd_signal.differentiableAt (by decide),b.cd_signal.differentiableAt (by decide),
    congrArg₂ (· - ·) (b.spike db) (a.spike da)⟩

/-! ### Error pricing -/

omit h [Kinematics] [SplitAPI] [ChangeAPI] [RawAPI] in
private lemma sleeve {a : Hy Phase} (p : Post) (ha : Arrives 0 a) :
    Arrives (0 : Frag) (p.w • a.c) := by
  have hw : Arrives 0 p.w := Arrives.nil (b:=coin) (by aprice [p.facts])
  have hc : Continuous (fun b : Phase => b.c) := continuous_snd.snd.fst
  have hb : Arrives 0 a.c := ha.push hc.continuousAt
  have d := hw.tendsto.smul hb.tendsto
  rwa [smul_zero] at d

section
variable [GeoExterior] [TransformAPI]

/-- Triangularity lets us price width times all residual components,
together with one *unweighted* row. The transformation coefficients use
both old and new potential, but multiplied by width. (No differentiation of
the width here; it is an adjustable parameter in an exact identity.) -/
lemma outRes :
    Cord p k leak
      (fun y => wetErr p.w (l.resOut y))
      (fun y => wetErr p.w (r.resOut y)) := by
  have i := (((h.inHigh.snd.snd.fst.order k.le_succ).toRate mid').weight_leak)
  have o := h.phase'.snd.snd.fst.weight_leak
  have b : Cord p k leak
      (fun y => belt ((l.s y,l.J y),p.w • (l.srcAt y).c,p.w • (l.dstAt y).c))
      (fun y => belt ((r.s y,r.J y),p.w • (r.srcAt y).c,p.w • (r.dstAt y).c)) :=
    ((h.yoke'.toRate leak).prod (i.prod o)).bend
      (h.yokeBase.prod ((sleeve p h.inBase).prod (sleeve p h.outBase)))
      smooth_belt.contDiffAt
  exact (b.app h.inRes).congr
    (h.left.mono fun g => g.mono fun _ j => j.err _)
    (h.right.mono fun g => g.mono fun _ j => j.err _)

lemma res : Peak p k (r.resOut - l.resOut) := peak_of_wet h.outRes.fst

lemma row : Cord p k leak (fun y => (l.resOut y).F) (fun y => (r.resOut y).F) :=
  h.outRes.snd

lemma curlU : Peak p k (read (r.curlU - l.curlU)) := by
  have g : Peak p k (fun y => (r.resOut y).G - (l.resOut y).G) := h.res.snd.snd.fst
  refine (g.add (peak_pay (h.outlet'.poly polyU).delta)).congr ?_
  filter_upwards [h.left,h.right] with i a b
  filter_upwards [a,b] with y c d
  change read r.curlU y - read l.curlU y =
    ((r.resOut y).G - (l.resOut y).G) + (recU (r.outlet y) - recU (l.outlet y))
  rw [c.u,d.u,add_sub_add_comm]

end

/-! ### Recovery steps -/

omit [RawAPI] in
lemma phase
    (high : Due p k mid (fun y =>
      ((r.dstAt y - l.dstAt y).c,(r.dstAt y - l.dstAt y).F))) :
    Cord p k mid l.dstAt r.dstAt := by
  have a := h.conn'.toRate mid
  have f : Cord p k mid
      (fun y => ((l.dstAt y).c,(l.dstAt y).F))
      (fun y => ((r.dstAt y).c,(r.dstAt y).F)) :=
    ⟨h.phase'.snd.snd.base,high⟩
  have b : Cord p k mid (fun y => (l.dstAt y).b) (fun y => (r.dstAt y).b) :=
    (((Cord.refl (mildHeart p.spot.here)).prod (a.prod f)).poly polyB).congr
      (h.left.mono fun g => g.mono fun _ j => j.b)
      (h.right.mono fun g => g.mono fun _ j => j.b)
  exact a.prod (b.prod f)

lemma curlA [GeoExterior] [TransformAPI]
    (hf : Cord p k mid l.dstAt r.dstAt) :
    Due p k mid (read (r.curlA - l.curlA)) := by
  have out : Cord p k mid l.outlet r.outlet :=
    (Cord.refl (mildHeart p.spot.here)).prod hf
  have a : Cord p k mid (read l.curlA) (read r.curlA) :=
    ((out.prod (h.row.toRate mid)).poly polyA).congr
      (h.left.mono fun g => g.mono fun _ j => j.a)
      (h.right.mono fun g => g.mono fun _ j => j.a)
  exact a.delta

lemma vertical (hf : Cord p k mid l.dstAt r.dstAt) :
    Due p k mid (along up (r.s - l.s)) := by
  have out : Cord p k mid l.outlet r.outlet :=
    (Cord.refl (mildHeart p.spot.here)).prod hf
  have u := (h.yoke'.bend h.yokeBase smooth_steer.contDiffAt).toRate mid
  have v : Cord p k mid (along up l.s) (along up r.s) :=
    (u.app ((h.inlet.poly poly_rawA).prod
      ((out.poly poly_rawA).prod (h.param'.toRate mid)))).congr
      (h.left.mono fun g => g.mono fun _ j => j.steers)
      (h.right.mono fun g => g.mono fun _ j => j.steers)
  refine v.delta.congr ?_
  filter_upwards [h.left,h.right] with i a b
  filter_upwards [a,b] with y c d
  have hd : DifferentiableAt ℝ r.s y := (cd_read (d.sigma _)).differentiableAt (by decide)
  have hc : DifferentiableAt ℝ l.s y := (cd_read (c.sigma _)).differentiableAt (by decide)
  rw [along,fderiv_sub hd hc]
  rfl

/-- Differentiated movement from soldering, avoiding another derivative
of gauge parameter. -/
lemma der (hc : Due p k low (read r.a - read l.a))
    (hs : Due p k low (r.s - l.s)) :
    Due p k low (fderiv ℝ (r.y - l.y)) := by
  have hj : Cord p k low l.J r.J :=
    h.frame (by decide) (by decide) ⟨h.conn'.base,hc⟩ ⟨h.param'.base,hs⟩
  have hx : Cord p k low id id := .refl (fun _ => .id (dishBound p.spot.here))
  obtain ⟨x,_,xd⟩ := p.center
  obtain ⟨y,hy,yd⟩ := Arrives.find compactDish
    ((fabricDish.and h.reach).mono fun e => e.1 e.2)
  have diff : ContDiffAt ℝ ∞
      (fun z => matCL 4 4 (fr z.2.1 * (z.2.2 * co z.1))) (x,y,1) :=
    here ((matCL 4 4).contDiff.contDiffAt)
      ((here (cd_fr (source hy)) contDiffAt_snd.fst).matrix_mul
        (contDiffAt_snd.snd.matrix_mul (here cd_co contDiffAt_fst)))
  have d : Cord p k low (fderiv ℝ l.y) (fderiv ℝ r.y) :=
    ((hx.prod ((h.travel.order k.le_succ).prod hj)).bend
      (xd.prod (yd.prod h.frameBase)) diff).congr
      (h.left.mono fun g => g.mono fun _ j => j.diff_y)
      (h.right.mono fun g => g.mono fun _ j => j.diff_y)
  refine d.delta.congr ?_
  filter_upwards [h.left,h.right] with i a b
  filter_upwards [a,b] with y c e
  exact fderiv_sub (e.cd_y.differentiableAt (by decide)) (c.cd_y.differentiableAt (by decide))

end Crossing

/-! ## Helpers for the bootstrap -/

variable {q : Hy (V 4 → ℝ)} {n ν : Hy ℝ} {b : Budget}

lemma metered [ChangeAPI] [RawAPI] [SplitAPI]
    {K : Hy (Set (V 4))} (hs : Scales n ν) (hb : Boxes coin K q r2 (waist q n))
    (hf : Across K (fun x => Ev (Fly l x ∧ Fly r x))) (k : ℕ) :
    Metered coin K (Tab l r k q n ν) := by
  have hy : Across K (fun x => Ev (ContDiffAt ℝ ∞ (r.y - l.y) x)) :=
    fun _ hx => (hf hx).mono fun f => f.2.cd_y.sub f.1.cd_y
  have vy : Across K (fun x => Ev (ContDiffAt ℝ ∞ (fderiv ℝ (r.y - l.y)) x)) :=
    fun _ hx => (hy hx).mono fun g => g.fderiv_right le_rfl
  have hz : Across K (fun x => Ev (ContDiffAt ℝ ∞ (r.dstAt - l.dstAt) x)) :=
    fun _ hx => (hf hx).mono fun f =>
      (cd_read (f.2.cm _)).sub (cd_read (f.1.cm _))
  have ha : Across K (fun x => Ev (ContDiffAt ℝ ∞ (read r.a - read l.a) x)) :=
    fun _ hx => (hf hx).mono fun f =>
      (cd_read (f.2.cm _)).fst.sub (cd_read (f.1.cm _)).fst
  have hp : Across K (fun x => Ev (ContDiffAt ℝ ∞ (r.s - l.s) x)) :=
    fun _ hx => (hf hx).mono fun f =>
      (cd_read (f.2.sigma _)).sub (cd_read (f.1.sigma _))
  have he : Across K (fun x => Ev (ContDiffAt ℝ ∞ (r.resOut - l.resOut) x)) :=
    fun _ hx => (hf hx).mono fun f =>
      (cd_read (residual_cm f.2.cm _)).sub (cd_read (residual_cm f.1.cm _))
  have hw : Across K (fun x => Ev (ContDiffAt ℝ ∞
      (fun y => (r.resOut y).F - (l.resOut y).F) x)) :=
    fun _ hx => (hf hx).mono fun f =>
      (cd_read (residual_cm f.2.cm _)).snd.fst.sub (cd_read (residual_cm f.1.cm _)).snd.fst
  have u := hs.positive
  have v : Ev (0 < r2*ν) := by aprice [r2Fine,u]
  have w : Ev (0 < ν/r2) := by aprice [r2Fine,u]
  have m₁ := (hb.low (k+1) v hy).and (hb.low k u vy)
  have m₂ := (hb.mid k u hz).and (hb.low k u ha)
  have m₃ := (hb.mid k w he).and (hb.low k w hw)
  refine ((m₁.and m₂).and (m₃.and (hb.low k u hp))).congr ?_
  intro b x
  exact ⟨fun g => ⟨⟨⟨g.map,g.der⟩,g.phase,g.conn⟩,⟨g.res,g.row⟩,g.param⟩,
    fun | ⟨⟨⟨a,b⟩,c,d⟩,⟨e,f⟩,z⟩ => ⟨a,c,d,z,e,f,b⟩⟩

namespace Tab

section
omit [Sparse]

omit [Kinematics] in
private lemma readRow {u v : Hy (ESU → Res)}
    (h : Mid coin k q r2 n x (ν/r2) (read v - read u))
    (g : Low coin k q r2 n x (ν/r2) (fun y => (read v y).F - (read u y).F)) :
    Mid coin k q r2 n x (ν/r2) (read (v - u)) ∧
    Low coin k q r2 n x (ν/r2) (fun y => (read (v - u) y).F) :=
  ⟨h,g⟩

lemma bill (h : Tab l r k q n ν coin x) : Bill q n ν l.dst r.dst k x := by
  obtain ⟨a,b⟩ := readRow h.res h.row
  exact ⟨h.phase,h.conn,a,b⟩

lemma trivial
    (hy : Ev (r.y =ᶠ[𝓝 x] l.y)) (hz : Ev (r.dstAt =ᶠ[𝓝 x] l.dstAt))
    (hp : Ev (r.s =ᶠ[𝓝 x] l.s)) (he : Ev (r.resOut =ᶠ[𝓝 x] l.resOut)) :
    Tab l r k q n ν b x := by
  have dy : Ev (r.y - l.y =ᶠ[𝓝 x] 0) :=
    hy.mono fun g => g.mono fun _ j => sub_eq_zero.mpr j
  constructor <;> refine Tight.zero.congr ?_
  · exact dy
  · exact hz.mono fun g => g.mono fun _ j => sub_eq_zero.mpr j
  · exact hz.mono fun g => g.mono fun _ j => sub_eq_zero.mpr (congrArg Phase.a j)
  · exact hp.mono fun g => g.mono fun _ j => sub_eq_zero.mpr j
  · exact he.mono fun g => g.mono fun _ j => sub_eq_zero.mpr j
  · exact he.mono fun g => g.mono fun _ j => sub_eq_zero.mpr (congrArg Res.F j)
  · exact dy.mono fun g => by simpa using! g.fderiv (𝕜:=ℝ)

end

lemma small (h : Tab l r k q n ν b x) (blo : coin ≤ b) (bhi : b ≤ purse)
    (hs : Scales n ν) (hx : Cell q x) (hl : Silk l x) :
    Ev (‖r.y x - x‖ ≤ r2 ∧ ‖r.s x‖ ≤ r2) := by
  have here := (hx.spot hs).wider blo
  have v : ‖r.y x - l.y x‖ ≲[b] r2 * ν := here.val h.map
  have w : ‖r.s x - l.s x‖ ≲[b] ν := here.val h.param
  have y : ‖l.y x - x‖ ≲[coin] r2 ^ 2 := (hl.map 0).val
  have d : ν ≺[purse] r2 := by aprice [mFine,purseStrap,strapRope,hs.charge]
  have y' : Ev (‖r.y x - x‖ ≤ ‖r.y x - l.y x‖ + ‖l.y x - x‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  have p : Ev (‖r.s x‖ ≤ ‖r.s x - l.s x‖ + ‖l.s x‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  aprice [v,w,y,d,(hl.param 0).val,r2Fine,bhi,y',p]

lemma crude (h : Tab l r k q n ν coin x)
    (hs : Scales n ν) (hx : Cell q x) (hl : Silk l x) (hf : Ev (Fly r x))
    (w : List (Fin 4)) (hw : w.length ≤ k) :
    Ev (‖Ederivs w r.σ (ESU.exp x)‖ ≤ (m ^ (k+1))⁻¹ ∧
      ‖Ederivs w r.c (ESU.exp x)‖ ≤ (m ^ (k+1))⁻¹) := by
  let p : Post := ⟨_,_,_,_,hs,hx.spot hs⟩
  have d : Cord p k low l.s r.s := ⟨smallMild hl.param,h.param⟩
  have e : Cord p k mid l.dstAt r.dstAt := ⟨smallMild hl.phase,h.phase⟩
  have j : Low coin k q r2 n x 1 (read r.c) := e.test.snd.snd.fst
  have mp : 1 / waist q n x ^ w.length ≺[coin] (m ^ (k+1))⁻¹ := by
    aprice [hw,mFine,hs.middle,hs.facts q x]
  have dd := (hx.spot hs).words (f:=r.σ) (hf.mono fun g => g.sigma _) d.test w hw
  have ee := (hx.spot hs).words (hf.mono fun g => g.c _) j w hw
  aprice [mp,dd,ee,mFine]

end Tab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle
