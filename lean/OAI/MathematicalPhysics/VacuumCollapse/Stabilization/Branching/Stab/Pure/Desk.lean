module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiDeskBoard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamUpper
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Pure.Desk

/-!
# The pure tape solver: conclusion

Assembly of `PureAPI`, following `Phi.Desk.Board`.

* Preparing columns, from the same square test used for nonlinear inversion.
  Here we need a dimension result, on the *seam* problem. (There is
  no nonlinear WP for the seam at issue.) This gives configuration
  data for detuning.
* Secants at solved stations.
* Conclusions.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Phi Phi.Cabin Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Filter SmoothBranching.Stab.Codec
open scoped Topology SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

variable {θ : Turf} {r : Rack} {n m : ℕ} [Cusp.Engine]

theorem init [Climate] [ClimateAPI] [MR.IsoAPI] (D : Stage θ r n m)
    (t : D.take.Tuned r) (cs : ∀ i, Ad (D.columns i)) :
    Base D := by
  have w := ClimateAPI.laws t.warm
  exact {
    on := t.on
    off := t.off
    tune := funext fun i => w.zero i i.property
    ad := cs
    wires := (t.studio.setup.of_le le_top).iso
    licensed := {
      works := fun i hi => ⟨_,_,by decide,w.setting i hi⟩
      pass := w.pass
      sliced := fun _ h => (w.zephyr.reg _ (interior_subset (w.keep h))).sliced
      clean := (MR.IsoAPI.clean (by turf_pay t.valid) t.sound).mono (subset_univ _) } }

/-! ## Detuning columns -/

variable [Tracks]

structure Pinned (D : Stage θ r n m) : Prop extends Base D where
  square : Square D.take r D.columns D.probe
  loom : D.take.Ready

variable [StateAPI] [LawAPI] [RegAPI] [MR.IsoAPI]

namespace Pinned

variable {D : Stage θ r n m} (p : Pinned D)
include p

theorem loop {x : Page} {s : Song θ} (ad : Ad x) (h : D.take.Loop x s) :
    Canon s.u ∧ Function.Periodic s.u D.take.P ∧ (rich θ).mem s.u ∧
    gaugeRead r D.take.u s.u = D.take.dtune r s.u := by
  have z := Take.Flows.tune h.2.2.1 p.on.toBasic
  have i : (Iso (θ.S * 97 / 100) univ).mem s.u :=
    (h.volume p.loom ad).imp fun _ g => g.1
  have r : (rich θ).mem s.u := iso_ws i z.per (by turf_pay p.on.valid)
  refine ⟨⟨z.per,z.fits⟩,?_,r,read_gap p.licensed (rich_gap p.on.valid r)⟩
  have t := Body.u_shift D.take.P 1 s.body
  change Body.u (Song.shift D.take.P 1 s).body = _ at t
  rw [h.2.1,Int.cast_one,one_mul] at t
  exact fun _ => congrFun t.symm _

def test (D : Stage θ r n m) : (V n × Song θ) →ₗ[ℝ] Dial r × V m :=
  LinearMap.prod
    (gaugeRead r D.take.u ∘ₗ Body.u ∘ₗ Song.body ∘ₗ LinearMap.snd ..)
    (pins D.probe ∘ₗ LinearMap.prodMap LinearMap.id Song.body)

omit [StateAPI] [LawAPI] [RegAPI] [MR.IsoAPI] in
theorem col (a : V n) : Ad (wind D.columns a) :=
  ad_spread (spread_wind (c := D.columns) (fun i => spread (p.ad i)) a)

omit [StateAPI] [LawAPI] [RegAPI] [MR.IsoAPI] in
theorem plus {u : Page} (hu : Ad u) (a : V n) : Ad (u + wind D.columns a) :=
  ad_spread ((spread hu).add (spread (p.col a)))

theorem injective (x : V n × Song θ) (h : D.take.Loop (wind D.columns x.1) x.2)
    (t : test D x = 0) : x = 0 :=
  let ⟨a,b⟩ := p.square.inj _ _ h
    ((p.loop (p.col _) h).2.2.2.symm.trans (congrArg Prod.fst t)) (congrArg Prod.snd t)
  Prod.ext a b

theorem unique {u : Page} {a b : V n} {x y : Song θ} (hu : Ad u)
    (h : D.take.Loop (u + wind D.columns a) x)
    (g : D.take.Loop (u + wind D.columns b) y)
    (d : D.take.dtune r x.u = D.take.dtune r y.u)
    (k : pins D.probe (a,x.body) = pins D.probe (b,y.body)) : (a,x) = (b,y) := by
  refine sub_eq_zero.mp (p.injective _ ?_ ?_)
  · have z := h.sub g
    rw [add_sub_add_left_eq_sub, ← map_sub] at z
    exact z
  · rw [map_sub]
    exact sub_eq_zero.mpr (Prod.ext
      ((p.loop (p.plus hu a) h).2.2.2.trans (d.trans (p.loop (p.plus hu b) g).2.2.2.symm))
      k)

theorem columns [PinAPI] (y : Dial r) :
    ∃ v : Film, Canon v ∧ Function.Periodic v D.take.P ∧ (rich θ).mem v ∧
      D.take.dtune r v = y := by
  have rank : Module.finrank ℝ (V n) = Module.finrank ℝ (Dial r × V m) := by
    simp [Module.finrank_prod,Dial,V,p.square.count]
  obtain ⟨_,hit⟩ := (PinAPI.loop p.loom _ p.col).pinned rank (test D)
    (fun x h => p.injective x (Take.mem_loopKernel.mp h))
  obtain ⟨x,h,e⟩ := hit (y,0)
  obtain ⟨c,t,w,d⟩ := p.loop (p.col _) (Take.mem_loopKernel.mp h)
  exact ⟨_,c,t,w,d.symm.trans (congrArg Prod.fst e)⟩

end Pinned

/-! ## Secants at solved stations -/

omit [Cusp.Engine] [Tracks] [StateAPI] [LawAPI] [RegAPI] [MR.IsoAPI] in
theorem slope_box {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    {B : Hy Box} {δ : Hy ℝ} {w : HC E}
    (ax : Ev (B.axes = {0})) (len : Ev (B.len 0 = δ))
    (h : w ≲g[p.box B] 1) :
    δ⁻¹ • (vertex {0} w - vertex ∅ w) ≲g[p] 1 :=
  (h.coeff (ax.mono fun e => e.ge)).congr (len.mono fun e => by
    rw [Box.coeff,Box.step_singleton,e,cdif_singleton])

variable [Radio] [MR.RackBox] [RetakeAPI] [StackAPI] [PhiAPI]

namespace Rolling
open scoped SmoothBranching.FilterAll

variable {D : Board θ r n m} {C : ℝ} (p : Rolling D C)
    {x y : Hy (Input r n m)} {δ : Hy ℝ} {u : Page} {a : V n} {s : Song θ}
    (q : Secant D.take D.columns D.probe x y δ u a s)
include p q

omit [StateAPI] [LawAPI] in
theorem glint :
    ∃ b : V n, Near (𝓝 b) (δ⁻¹ • ((D.deck y).1 - (D.deck x).1)) ∧
      Glint D.take (D.station x) (D.station y) δ (u + wind D.columns b) := by
  obtain ⟨B,ax,len,l⟩ := secant_line q p.toBase
  have bound : δ⁻¹ • ((D.deck y).1 - (D.deck x).1) ≲g[Gauge.ofNorm] 1 :=
    (slope_box ax len (p.moving l).coeff :)
  obtain ⟨b,n⟩ := bounded_near.mp bound
  have xl := p.solution q.left
  have yr := p.solution q.right
  have xo := xl.mono fun h => h.on
  have yo := yr.mono fun h => h.on
  obtain ⟨_,hp,t⟩ := secant_tape q p.toBase b (D.deck x).1 (D.deck y).1 n
  exact ⟨_,n,p.on.toBasic,xo,yo,
    approach_near p.on.toBasic xo (p.close q.left),
    approach_near p.on.toBasic yo (p.close q.right),
    ev_and.mpr ⟨q.setup,q.freq⟩,
    filter_all _i => (¡yr).rates.trans ((¡(q.rates)).trans (¡xl).rates.symm),
    q.step.mono (fun h => h.1),
    ad_correction q p.toBase b, (short_ink p.on.valid hp t :), (slope_box ax len (p.glow l) :)⟩

end Rolling

variable [FocusAPI] [QuotientAPI] [Cusp.SecantAPI]

theorem finish {D : Board θ r n m} {C : ℝ} (p : Rolling D C) (i : Pinned D.toStage) :
    Law D.take D.columns D.probe D.deck where
  center := Prod.ext (congrArg (·.2.2) p.center_move) p.center_station
  halo h := ⟨p.solution h,
    by
      have z := near_small.mp ((p.near_move h).snd.snd)
      simp only [Prod.snd_zero, sub_zero] at z
      exact z,
    p.close h⟩
  box h := ⟨(p.moving (line_box p.toBase h)).coeff, p.glow (line_box p.toBase h)⟩
  secant {x y δ u a s} q := by
    obtain ⟨b,n,g⟩ := p.glint q
    obtain ⟨w,c,l,k⟩ := g.song
    have h := (p.solution q.left).and (p.solution q.right)
    have t : D.take.dtune r w.u = 0 :=
      (c.calibration p.licensed).unique ((secant_goal (D := D.toStage) q).congr
        (h.mono fun g => by rw [g.2.tune,g.1.tune]))
    have e : pins D.probe (b,w.body) = pins D.probe (a,s.body) :=
      (slopes D.probe c n).unique ((near_small.mpr q.test).congr
        (h.mono fun g => by rw [← g.2.test, ← g.1.test]; rfl))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (i.unique q.adm l q.loop (t.trans q.tune.symm) e)
    exact ⟨near_small.mp n,k⟩

variable [Climate] [ClimateAPI] [LoaderAPI] [Take.Loom] [PinAPI] [MessageAPI]

theorem solve (D : Stage θ r n m) (t : D.take.Tuned r)
    (sq : Square D.take r D.columns D.probe)
    (cols : ∀ i, Ad (D.columns i)) :
    ∃ d : Deck θ r n m, Law D.take D.columns D.probe d := by
  obtain ⟨p,C,h⟩ := t.toMellow.exists_loaded (t.toLive.of_le le_top)
  have chk : Check p D.take := ⟨_,h.base⟩
  have i : Pinned D := ⟨init D t cols,sq, Take.Loom.ready t.on chk⟩
  obtain ⟨rod,g⟩ := geared t.valid t.pos i.licensed i.columns
  have ready : Ready (⟨D,rod,p⟩ : Board θ r n m) C :=
    ⟨i.toBase,g,h,(admissible chk t.on).trial⟩
  exact ⟨_,finish ⟨ready,ready.invert sq⟩ i⟩

public theorem providePureAPI : PureAPI where
  solve {θ τ r n m cs p} := solve ({ take := τ, columns := cs, probe := p } : Stage θ r n m)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Pure.Desk.providePureAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Pure.Desk
