module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRHarborAboard

/-!
# Locking the compatibility equation

Transplant of the optical normalizer (ADS `roptic`, see also `Current`):
the old mixed point is found by a small contraction. We draw the locked
solution and pursue estimates of analytic width through locking.
We also prove homogeneity and periodicity, and show how to prolong
the lock bounds to future stages.

* `Stores`: common calculus prerequisites.
* `Helm.Kit.draw_kick`, `draw_cast`: the formulas before locking have
  representatives with tame derivatives.
* `Ballast` and `Ships`: strict lock bounds and complete kit for the
  transit calculation.
* `Ships` gives periodicity, homogeneity and analytic width for the
  locked solution as well as a representative. `Voyage.ships` carries
  these to future stages.
* `Helm.Stock.ballast` for startup: just check a price gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZSignal KArith

section
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open G Filter Set
open scoped FastInstances

/-- Common background for the legacy calculation. -/
class Stores : Prop where
  gear : Gear
  integration : IntegrationTheory
  render : RenderIntegrationTheory
  generic : GenericTheory

theorem stores [Gear] [IntegrationTheory] [RenderIntegrationTheory] [GenericTheory] :
    Stores := by constructor <;> infer_instance
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Harbor.stores

namespace Stores
attribute [scoped instance] gear integration render generic
end Stores
open scoped Gear Stores

/-! ## Drawing the transit formulas -/
variable [Zoom]

private theorem atan (t) : DrawsAt K.arctan Real.arctan t := by
  have aux {y : Hy ℝ} (g : Ev (|y| ≤ 1)) : AllJetAt ZoomCalc.wide 1 Real.arctan y :=
    .of_compact isCompact_Icc (fun _ _ => Real.contDiff_arctan.contDiffAt)
      (g.mono fun h => abs_le.mp h)
  refine drawsAt_iff.mpr (.of_forall fun x y r => ⟨r.arctan, ?_⟩)
  by_cases h : Ev (|y| ≤ 1)
  · exact aux h
  have b := (ev_not.mpr h).mono not_le.mp
  have l := Reads.one.le r.abs (b.mono le_of_lt)
  have n : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le l)
  have j := ((DrawsAt.id.inv n).jet r).comp_left
    (aux (b.mono fun g => by rw [abs_inv]; exact inv_le_one_of_one_le₀ g.le))
  have c (k : ℝ) : AllJetAt ZoomCalc.wide 1 (fun _ => k) y :=
    .const (Moderate.const _)
  rcases lt_or_gt_of_ne n with e|e
  · exact (((c (-(Real.pi/2))).sub j)).congr ((r.ev_lt .zero e).mono fun g =>
      (gt_mem_nhds g).mono fun z p => by dsimp only; rw [Real.arctan_inv_of_neg p, sub_sub_cancel])
  exact ((c (Real.pi/2)).sub j).congr ((r.ev_pos e).mono fun g =>
    (lt_mem_nhds g).mono fun z p => by dsimp only; rw [Real.arctan_inv_of_pos p, sub_sub_cancel])

attribute [local irreducible] DrawsAt

-- Concrete instance shortcuts for frequent drawing domains in this calculation.

namespace Quick
@[reducible] scoped instance (priority := 1500) : Cart (TS K) := inferInstance
@[reducible] scoped instance (priority := 1500) :
    RepsCart (TS K) (TS ℝ) := inferInstance
@[reducible] scoped instance (priority := 1500) : Cart (TS K × KV 3) := inferInstance
@[reducible] scoped instance (priority := 1500) :
    RepsCart (TS K × KV 3) (TS ℝ × V 3) := inferInstance
@[reducible] scoped instance (priority := 1500) : Cart (TS K × K × K) := inferInstance
@[reducible] scoped instance (priority := 1500) :
    RepsCart (TS K × K × K) (TS ℝ × ℝ × ℝ) := inferInstance
end Quick
open scoped Quick

namespace Helm

theorem draw_I {z : TS K} (h : z.Crown) : DrawsAt TS.I TS.IR z := by
  have i := (DrawsAt.id (a:=z)).snd
  have d := (i.snd.apply 0).div (i.fst.apply 2).cos h.cos_pos.ne'
  apply ((d.pow 2).add ((i.snd.apply 2).pow 2)).sqrt
  rw [← z.I_sq]
  exact pow_pos h.I_pos 2

theorem draw_c {z : TS K} (h : z.Crown) : DrawsAt TS.c TS.cR z :=
  (DrawsAt.id.snd.snd.apply 0).neg.div (draw_I h) h.I_pos.ne'

theorem draw_west {z : TS K} (h : z.Crown) : DrawsAt TS.west TS.west z :=
  let i := DrawsAt.id (a:=z)
  i.fst.pair (i.snd.fst.pair (((i.snd.snd.apply 0).neg.inv (neg_ne_zero.mpr h.west.ne)).smul i.snd.snd))

theorem draw_rotor {q : TS K × K × K} (h : q.1.Crown) :
    DrawsAt (fun z => z.1.rotor z.2.1 z.2.2) (fun z => rotorR z.1 z.2.1 z.2.2) q := by
  let i := DrawsAt.id (a:=q)
  have y := i.fst.snd.fst.apply 2
  have p := i.fst.snd.snd
  have j := i.snd.fst
  have u := y.sin
  have v := (y.cos.mul (p.apply 2)).div ((draw_I h).comp i.fst) h.I_pos.ne'
  have c := (draw_c h).comp i.fst
  have w := DrawsAt.const (a:=q) (show Reads (1:K) 1 from .one)
  have e : 1+q.1.c - q.1.u^2 ≠ 0 := by rw [← h.cap_eq]; exact h.disk.twist_low.ne_zero
  have d := (u.mul v).div ((w.add c).sub (u.pow 2)) e
  have l := (((i.fst.snd.fst.apply 0).sub ((atan _).comp d)).sub j).add i.snd.snd
  have s := h.disk.turn q.2.1
  have a := (u.mul j.cos).add (v.mul j.sin)
  have b := (v.mul j.cos).sub (u.mul j.sin)
  have g := w.sub (a.pow 2)
  have r := g.sqrt s.rim_sq_pos
  have k := (g.sub (b.pow 2)).sqrt s.pos
  have t := (a.mul b).div ((w.add k).sub (a.pow 2)) s.twist_low.ne_zero
  have yy := (atan _).comp (a.div r s.rim_pos.ne')
  have pp := p.apply 0
  have py := (pp.neg.mul b).div (k.mul r) (mul_ne_zero s.cap_pos.ne' s.rim_pos.ne')
  exact i.fst.fst.pair (DrawsAt.pair
    (DrawsAt.pi (TS.three (l.add ((atan _).comp t)) (i.fst.snd.fst.apply 1) yy))
    (DrawsAt.pi (TS.three pp (p.apply 1) py)))

end Helm

theorem drawGrad [TransferTheory] {f : TS K → K} {g : Hy (TS ℝ → ℝ)} {z}
    (h : DrawsAt f g z) : DrawsAt (gradTS f) (gradTSR g) z := by
  have b (i : Fin 3) : Reads (Pi.single i 1 : KV 3) (fun [UIdx] => (Pi.single i 1 : V 3)) := by
    intro j
    dsimp only
    by_cases e : j=i
    · subst j; simpa using Reads.one
    · simpa [e] using (Reads.zero : Reads (0:K) 0)
  exact (h.difZ (.pair .one (.pair .zero .zero))).pair
    (DrawsAt.pair (DrawsAt.pi fun i => h.difZ (.pair .zero (.pair (b i) .zero)))
      (DrawsAt.pi fun i => h.difZ (.pair .zero (.pair .zero (b i)))))

set_option linter.unusedSectionVars false
variable [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Stores]

namespace Helm
variable {p : Port} {k : Helm K} {r : Hy (Helm ℝ)}

namespace Kit

variable (H : Kit p k r)
include H

theorem draw_A {z} (g : Chest z) : DrawsAt k.A r.AR z :=
  let d := H.drawA _ g
  let i := DrawsAt.id (a:=z)
  have v : DrawsAt quiet quiet z :=
    DrawsAt.zero.pair ((DrawsAt.zero.cast3 (i.snd.fst.apply 1) (i.snd.fst.apply 2)).pair i.snd.snd)
  d.add (((draw_mask _).comp (draw_c g.crown)).mul (((H.drawA _ g.hush).comp v).sub d))

theorem draw_pass {x} (g : ry x ∈ p.shallow) : DrawsAt k.pass r.pass x :=
  let i := DrawsAt.id (a:=x)
  let t := i.apply 0
  let y := i.apply 3
  let s := DrawsAt.comp (f:=ry) (a:=x) (H.drawShift _ g) ((i.apply 2).pair y)
  ((t.div (.const H.ra) H.feeA.ne_zero).add s.fst).cast4
    (((i.apply 1).sub ((DrawsAt.const H.rb).mul t)).add s.snd)
    ((i.apply 2).sub ((H.drawη _).comp y)) y

theorem at_pass {x} (g : ry x ∈ p.shallow) : HolAt k.pass x :=
  ⟨p.w, (H.hol_pass g).mono (fun _ h =>
    ((mem_disc.mp h).apply 2).pair ((mem_disc.mp h).apply 3))⟩

theorem draw_freq {x : K × K} (g : |x.2| ≤ 2) : DrawsAt k.freq r.freqR x :=
  let i := DrawsAt.id (a:=x)
  let a := DrawsAt.const (a:=x) H.ra
  let n := H.feeA.ne_zero
  let d := DrawsAt.comp (H.draw_f (q:=(x.1/k.a, x.2)) g)
    (a:=x) (f:=fun y => (y.1/k.a, y.2)) ((i.fst.div a n).pair i.snd)
  (d.div a n).sub ((DrawsAt.const H.rb).mul i.snd)

variable {q : Seat K} (b : p.Board q)
include b

theorem draw_x : DrawsAt k.x r.xR q :=
  let i := DrawsAt.id (a:=q)
  (i.fst.snd.fst.add (DrawsAt.zero.cast3
    ((DrawsAt.const H.rs).mul ((draw_c b.deck.crown).comp i.fst)) .zero)).add i.snd

theorem draw_entry : DrawsAt k.entry r.entryR q :=
  DrawsAt.id.fst.fst.castTx (H.draw_x b)
theorem draw_dest : DrawsAt k.dest r.destR q :=
  (H.draw_pass (b.shallow H)).comp (H.draw_entry b)
theorem draw_time : DrawsAt k.time r.timeR q :=
  (H.draw_dest b).apply 0
theorem draw_J : DrawsAt k.J r.JR q :=
  (Paint.drawJac (H.draw_pass (b.shallow H)) (H.at_pass (b.shallow H))).comp
    (H.draw_entry b)

omit H in
theorem band : ∀ᶠ c in nhdsZ q.1.c, |c| ≤ 2 :=
  mem_nhdsZ.mpr ⟨0, fun _ g => abs_le.mpr
    ⟨by karith [b.deck.band.1, (Future.nudge g).1],
    by karith [b.deck.band.2, (Future.nudge g).2]⟩⟩

theorem draw_out : DrawsAt k.out r.outR q := by
  have i := (DrawsAt.id (a:=q)).fst
  have c := (draw_c b.deck.crown).comp i
  have t := H.draw_time b
  have d := (i.fst.div (.const H.ra) H.feeA.ne_zero).pair (t.pair c)
  let v (z : Seat K) := k.clocks z.1 (k.time z)
  have g := DrawsAt.comp (f:=v) (a:=q) (d:=Wind.span k.yaw)
    (Wind.draw ((band b).mono fun _ m _ => H.draw_yaw m)) d
  have f := DrawsAt.comp (f:=v) (a:=q) (d:=Wind.span k.f)
    (Wind.draw ((band b).mono fun _ m _ => H.draw_f m)) d
  have w := ((draw_west b.deck.crown).comp i).pair
    ((f.add (c.mul g)).pair (g.sub ((DrawsAt.const H.rb).mul i.fst)))
  have e := DrawsAt.comp (a:=q)
    (f:=fun z => (z.1.west, k.beta z.1 (k.time z), k.gamma z.1 (k.time z)-k.b*z.1.1))
    (draw_rotor b.deck.belt.crown) w
  exact t.pair e.snd

theorem draw_mixed : DrawsAt k.mixed r.mixedR q :=
  (H.draw_time b).pair ((H.draw_dest b).castSp.pair (H.draw_out b).snd.snd)
theorem draw_g : DrawsAt k.g r.gR q :=
  (drawGrad (H.draw_A (b.mixed H).chest)).comp (H.draw_mixed b)
theorem draw_kick : DrawsAt k.kick r.kickR q :=
  (((H.draw_out b).snd.fst.sub (H.draw_mixed b).snd.fst).sub (H.draw_g b).snd.snd).add DrawsAt.id.snd

theorem draw_cov : DrawsAt k.cov r.covR q := by
  have g := H.draw_g b
  have o := H.draw_out b
  have i := DrawsAt.comp (f:=k.out) (a:=q) (draw_I b.out_crown) o
  have c := DrawsAt.comp (f:=k.out) (a:=q) (draw_c b.out_crown) o
  have n : |(k.out q).c| ≤ 2 := by rw [b.out_c]; exact (band b).choose_spec mem_disc_self
  have d := DrawsAt.comp (a:=q) (f:=fun y => (k.time y, (k.out y).c))
    (H.draw_f n) ((H.draw_time b).pair c)
  exact (g.fst.sub (i.mul d)).castTx ((H.draw_mixed b).snd.snd.add g.snd.fst)

theorem draw_pull : DrawsAt k.pull r.pullR q :=
  (H.draw_J b).transpose.mulVec (H.draw_cov b)

theorem draw_cast : DrawsAt k.cast r.castR q := by
  have v := H.draw_pull b
  have i := (DrawsAt.id (a:=q)).fst
  have c := (i.snd.snd.apply 0).neg
  have d := DrawsAt.comp (a:=q) (f:=fun y => (y.1.1, y.1.c))
    (H.draw_freq ((band b).choose_spec mem_disc_self))
    (i.fst.pair ((draw_c b.deck.crown).comp i))
  exact ((c.mul (v.apply 0)).neg.sub (((draw_I b.deck.crown).comp i).mul d)).pair
    ((H.draw_x b).pair (c.smul v.castSp))

end Kit
end Helm

/-! ## Locking under strict bounds -/

namespace Helm
open Port ZoomCalc.Cart

/-- Two estimates on the compatibility kernel suffice. -/
structure Ballast (p : Port) (k : Helm K) : Prop where
  kick (z) : p.Deck z → ∀ x, size x ≤ p.gap →
    size (k.kick (z, x)) < p.gap/2 ∧
      ∀ v, size v ≤ 1 → size (difZ k.kick (z, x) (0, v)) < 1/2

structure Ships (p : Port) (k : Helm K) (r : Hy (Helm ℝ)) : Prop
    extends Stock p k r, Ballast p k

namespace Ships
variable {p : Port} {k : Helm K} {r : Hy (Helm ℝ)} (H : Ships p k r)
variable {z : TS K}
include H

theorem board (g : p.Deck z) {x} (a : size x ≤ k.gap) : p.Board (z, x) :=
  ⟨g, a.trans (by rw [H.gap]; karith [H.gap_pos])⟩

theorem anchor (g : p.Deck z) : Anchored k.kick r.kickR k.gap z where
  pos := H.gap.symm ▸ H.gap_pos
  draws _ a := H.draw_kick (H.board g a)
  into x a := by
    rw [H.gap] at a ⊢
    exact (H.kick z g x a).1.trans (by karith [H.gap_pos])
  slope x a := (H.kick z g x (a.trans_eq H.gap)).2

theorem fix_size (g : p.Deck z) : size (k.fix z) < k.gap :=
  (H.anchor g).strict

theorem seat (g : p.Deck z) : p.Board (k.sit z) := H.board g (H.fix_size g).le

theorem launch (g : p.Deck z) : k.kick (k.sit z) = k.fix z := (H.anchor g).fixed

theorem fix_eq (g : p.Deck z) {x} (a : size x ≤ k.gap)
    (f : k.kick (z, x) = x) : k.fix z = x := ((H.anchor g).eq_lock a f).symm

theorem draw_fix (g : p.Deep z) : DrawsAt k.fix r.fixR z :=
  drawsLock ((g.eventually H.toScale).mono fun _ e => H.anchor e.deck) H.rg

theorem draw_sit (g : p.Deep z) : DrawsAt k.sit r.sitR z :=
  DrawsAt.id.pair (H.draw_fix g)

theorem draw (g : p.Deep z) : DrawsAt k.lens.base r.lensR.base z :=
  (H.draw_cast (H.seat g.deck)).comp (H.draw_sit g)

/-- Locked seat on full-width paths. -/
theorem run (g : p.Deep z) {y} (a : Arc y) (m : MapsTo y delta (p.swell z)) :
    p.Run (fun t => k.sit (y t)) := by
  have s := Spray.swell a m
  refine ⟨fun _ b => H.seat (g (m b)), s, ?_⟩
  have v : ExactPrice p.w k.gap := H.gap.symm ▸ H.gap_cost
  refine Anchored.arcLock v (fun _ b => H.anchor (g (m b))) ?_ ?_
  · rw [H.gap]
    exact fun x c => (H.kick _ (g (m zero_mem_delta)) x c).1.le
  · exact fun x b c => Run.kick (q:=fun t => (y t, x t))
      ⟨fun _ d => H.board (g (m d)) (c _ d), s, b⟩ H.toStock

theorem hol_base (g : p.Deep z) : Hol k.lens.base (p.swell z) :=
  fun _ a m => (H.run g a m).cast H.toStock

theorem hol_shift (g : p.Deep z) : Hol k.lens.shift (p.swell z) :=
  (H.hol_base g).sub ((Hol.const _).pair Hol.id.snd)

theorem hol_ham (g : p.Deep z) : Hol k.lens.ham (p.swell z) :=
  fun _ a m =>
    let t := H.run g a m
    (t.spray.I H.toScale t.head.deck.crown).mul (H.feed t.spray t.deck)

end Ships
end Helm

/-! ## Global periodicity

For a donor period (or a low inclination at both toric and mixed
points), changing the initial time or longitude just changes phases.
Before locking this applies in particular to `kick`. It will allow
us to test strict inequalities when both time and longitude are bounded.
-/

section
omit [Stores] [Morn] [Bell] [AlmanacTables]

namespace Port

variable {p : Port} {d z : TS K}
theorem Deck.slide (h : p.Deck z) (g : d.Drift) : p.Deck (z+d) :=
  ⟨by rw [g.I_add]; exact h.mass,
   by rw [g.c_add]; exact h.angle,
   by rw [g.add_y]; exact h.lat,
   by rw [g.add_r]; exact h.rad,
   by rw [g.add_p, g.I_add]; exact h.pr⟩

theorem tube_slide (h : z ∈ p.tube) (g : d.Drift) : z+d ∈ p.tube := by
  simp only [tube, mem_ofPred, g.I_add, g.c_add, g.add_p, g.add_r, g.add_y]
  exact h

theorem foot_slide (h : z ∈ p.arcFoot) (g : d.Drift) : z+d ∈ p.arcFoot :=
  ⟨tube_slide h.1 g, by rw [g.foot_add, h.2.1], by rw [g.c_add]; exact h.2.2⟩

theorem freq_slide {x} (h : x ∈ p.freqDom) (t) : (x.1+t, x.2) ∈ p.freqDom := h

end Port

omit [Request] [Design] [Block]

theorem d_translate {X Y : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    {f : X → Y} {x d : X} (e : ∀ᶠ y in nhdsZ x, f (y+d)=f y) (v : X) :
    difZ f (x+d) v = difZ f x v :=
  (difZ_congr_line (g:=fun y => f (y+d)) (.of_forall fun _ => congrArg f (add_right_comm ..))).trans
    (difZ_congr e v)

theorem send_eq (z : TS K) (t φ) : Lens.send z t φ = z + TS.slide t φ :=
  Prod.ext rfl (Prod.ext rfl (add_zero _).symm)

namespace Helm

/-- Shift of trial seat. -/
def shove (q : Seat K) (t φ : K) : Seat K := (q.1 + TS.slide t φ, q.2)

variable (k : Helm K) (t φ : K)

theorem wake_move : (k.move t φ).Drift := TS.slide_drift ..

theorem x_shove (q) : k.x (shove q t φ) = k.x q + vec3 φ 0 0 := by
  unfold x offset shove
  dsimp only
  rw [(TS.slide_drift t φ).c_add]
  change _+vec3 φ 0 0+_+_ = _
  rw [add_right_comm _ (vec3 φ 0 0), add_right_comm _ (vec3 φ 0 0)]

theorem entry_shove (q) : k.entry (shove q t φ) = k.entry q + vec4 t φ 0 0 := by
  rw [entry, x_shove]
  ext i; fin_cases i <;> rfl

theorem pass_slide (x) :
    k.pass (x+vec4 t φ 0 0) = k.pass x + vec4 (t/k.a) (φ-k.b*t) 0 0 := by
  unfold pass ry
  ext i
  simp only [Pi.add_apply, vec4_0, vec4_1, vec4_2, vec4_3, add_zero, add_div]
  fin_cases i
  · exact add_right_comm ..
  · change _ - _ + _ = _ - _ + _ + (φ-k.b*t)
    karith
  · exact (add_zero _).symm
  · exact (add_zero _).symm

theorem dest_shove (q) :
    k.dest (shove q t φ) = k.dest q + vec4 (t/k.a) (φ-k.b*t) 0 0 := by
  rw [dest, entry_shove, pass_slide]; rfl

theorem time_shove (q) :
    k.time (shove q t φ) = k.time q + t/k.a :=
  congrFun (k.dest_shove t φ q) 0

variable {q : Seat K}

def lull (c) := k.Fixed (k.move t φ) ∨ (c:K) ≤ 0.119

variable {k t φ}

theorem lull_f {x : K × K} (w : k.Fixed (k.move t φ) ∨ x.2 ≤ 0.12) (g : |x.2| ≤ 2) :
    k.f (x.1+t/k.a, x.2) = k.f x := by
  rcases w with w|w
  · have i : k.f₀ (x.1+t/k.a, x.2) = k.f₀ x := w.freq x g
    unfold f
    rw [i]
  exact (k.f_low (q:=(x.1+t/k.a, x.2)) w).trans (k.f_low (q:=x) w).symm

theorem lull_yaw {x : K × K} (w : k.lull t φ x.2) (g : |x.2| ≤ 1) :
    k.yaw (x.1+t/k.a, x.2) = k.yaw x := by
  rw [show (x.1+t/k.a, x.2)=x+(t/k.a, 0) from Prod.ext rfl (add_zero _).symm]
  refine congrArg Neg.neg (d_translate (mem_nhdsZ.mpr ⟨0, fun y e => ?_⟩) _)
  change k.f (y.1+t/k.a, y.2+0) = _
  rw [add_zero]
  have m := (mem_disc.mp e).snd
  exact lull_f (φ:=φ) (w.imp_right (fun h => by karith [h, (Future.nudge m).2]))
    ((Future.nudge_abs m g).trans (by karith))

theorem lull_freq {x : K × K} (w : k.lull t φ x.2) (g : |x.2| ≤ 2) :
    k.freq (x.1+t, x.2) = k.freq x := by
  have i := lull_f (φ:=φ) (x:=(x.1/k.a, x.2))
    (w.imp_right (le_trans · (by karith))) g
  simp only [freq, add_div]
  exact congrArg (fun v => v/k.a - k.b*x.2) i

theorem sail_slide {z : TS K} (w : k.lull t φ z.c) (g : |z.c| ≤ 1) (u : K) :
    k.sail (z+TS.slide t φ) (u+t/k.a) = k.sail z u + k.move t φ := by
  have d := TS.slide_drift t φ
  have y : k.gamma (z+TS.slide t φ) (u+t/k.a) = k.gamma z u := by
    unfold gamma clocks
    rw [d.c_add, Prod.fst_add, add_div]
    exact Wind.span_shift (fun v => lull_yaw (x:=(v, z.c)) w g) _ _
  have b : k.beta (z+TS.slide t φ) (u+t/k.a) = k.beta z u := by
    unfold beta clocks
    rw [y, d.c_add, Prod.fst_add, add_div]
    exact congrArg (· + _) (Wind.span_shift (fun v =>
      lull_f (x:=(v, z.c)) (φ:=φ) (w.imp_right (le_trans · (by karith)))
        (g.trans (by karith))) _ _)
  rw [sail, b, y, d.west_add, d.rotor_add,
    show k.gamma z u - k.b*(z+TS.slide t φ).1 = (k.gamma z u-k.b*z.1) + (-(k.b*t)) by
      change _-_*(z.1+t)=_; karith, TS.rotor_lon, add_assoc]
  have e : (TS.slide 0 (-(k.b*t)) + TS.slide t φ).2 = (k.move t φ).2 :=
    Prod.ext (funext (TS.three (neg_add_eq_sub ..) (add_zero _) (add_zero _))) (add_zero _)
  rw [Prod.snd_add, e]
  rfl

theorem lull_A {z : TS K} (w : k.Fixed (k.move t φ) ∨ z.c ≤ 0.12) (g : Chest z) :
    k.A (z+k.move t φ) = k.A z := by
  have d := k.wake_move t φ
  have e : quiet (z+k.move t φ) = quiet z := by
    unfold quiet
    rw [d.add_r, d.add_y, d.add_p]
  rcases w with w|w
  · unfold A
    rw [d.c_add, w.mixed z g, e]
  rw [k.A_low (by rw [d.c_add]; exact w), k.A_low w, e]

end Helm
end

namespace Helm
open Port
variable {p : Port} {k : Helm K} {r : Hy (Helm ℝ)}

/-- Either a period, or frozen at both points. -/
structure Calm (k : Helm K) (q : Seat K) (t φ) : Prop where
  toric : k.lull t φ q.1.c
  donor : k.lull t φ (k.mixed q).c

variable {t φ : K}

theorem calm {q} (f : k.Fixed (k.move t φ)) : Calm k q t φ :=
  ⟨Or.inl f, Or.inl f⟩

namespace Calm

variable {q} (w : Calm k q t φ) (b : p.Board q)

include w b

omit w in
theorem angle : |q.1.c| ≤ 1 := by
  rw [abs_of_pos b.deck.crown.c_pos]
  exact b.deck.crown.c_le

theorem out : k.out (shove q t φ) = k.out q + k.move t φ := by
  unfold Helm.out
  rw [time_shove]
  exact sail_slide w.toric (angle b) _

theorem mixed : k.mixed (shove q t φ) = k.mixed q + k.move t φ := by
  rw [Helm.mixed, time_shove, dest_shove, w.out b]
  exact Prod.ext rfl (Prod.ext (funext (TS.three rfl rfl rfl)) rfl)

variable (H : Kit p k r)
include H

theorem grad : k.g (shove q t φ) = k.g q := by
  rw [g, w.mixed b]
  refine gradTS_shift (mem_nhdsZ.mpr ⟨0, fun y e => lull_A (w.donor.imp_right ?_)
    ((b.mixed H).near e)⟩)
  intro g
  karith [g, (Harbor.Future.nudge ((b.mixed H).chest.crown.high_c le_rfl e)).2]

theorem kick : k.kick (shove q t φ) = k.kick q := by
  rw [Helm.kick, w.out b, w.mixed b, w.grad b H]
  simp only [Prod.snd_add, Prod.fst_add, add_sub_add_right_eq_sub]
  rfl

theorem cov : k.cov (shove q t φ) = k.cov q := by
  have d := k.wake_move t φ
  have i := lull_f (x:=(k.time q, q.1.c)) (φ:=φ) (w.toric.imp_right (le_trans · (by karith)))
    ((angle b).trans (by karith))
  dsimp only at i
  unfold Helm.cov
  rw [w.grad b H, w.mixed b, w.out b, d.I_add, d.c_add, b.out_c, d.add_p, time_shove, i]

omit w in
theorem J : k.J (shove q t φ) = k.J q := by
  rw [Helm.J, entry_shove]
  ext i j
  have h := (((H.at_pass (b.shallow H)).apply i).hasDifZ (Pi.single j 1)).add
    (HasDifZ.const (vec4 (t/k.a) (φ-k.b*t) 0 0 i))
  rw [add_zero] at h
  change difZ (fun y => k.pass y i) _ (Pi.single j 1) = _
  refine (h.congr_line (.of_forall fun u => ?_)).difZ
  rw [add_right_comm (k.entry q) (vec4 t φ 0 0), pass_slide]
  rfl

theorem pull : k.pull (shove q t φ) = k.pull q := by
  rw [Helm.pull, w.cov b H, J b H]
  rfl

theorem cast : k.cast (shove q t φ) = k.cast q + TS.slide 0 φ := by
  have d := TS.slide_drift t φ
  unfold Helm.cast sigma mom C
  rw [w.pull b H, x_shove]
  simp only [shove, d.add_p, d.I_add, d.c_add]
  have e := lull_freq (x:=(q.1.1, q.1.c)) w.toric ((angle b).trans (by karith))
  change k.freq ((q.1+TS.slide t φ).1, q.1.c) = _ at e
  rw [e]
  exact Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)

end Calm

end Helm

namespace Port
open ZoomCalc.Cart

theorem Scale.seat_disc {p : Port} (hp : p.Scale) {x y : KV 3}
    (b : size x ≤ p.gap) (m : y ∈ disc p.w x) : size y ≤ 2*p.gap := by
  have g : size (y-x) ≤ p.gap :=
    (le_abs_self _).trans (((high_size.mpr m).abs_lt hp.gap_cost.low).le.trans_eq
      (abs_of_pos hp.gap_pos))
  rw [← sub_add_cancel y x, two_mul]
  exact (size_add_le _ _).trans (add_le_add g b)

end Port

namespace Helm
open ZoomCalc.Cart Port
variable {p : Port} {k : Helm K} {r : Hy (Helm ℝ)}
variable {z : TS K} {t φ : K}

theorem Kit.slope_slide (H : Kit p k r) (d : k.Fixed (k.move t φ)) (g : p.Deck z)
    {x v} (b : size x ≤ p.gap) (a : size v ≤ 1) :
    difZ k.kick (z+TS.slide t φ, x) (0, v) = difZ k.kick (z, x) (0, v) := by
  refine difZ_congr_line (mem_nhdsZ.mpr ⟨p.w, fun u m => ?_⟩)
  have i : x+u • v ∈ disc p.w x := by
    have i : Price 0 v := price_size.mp (Price.one.of_le (size_nonneg _) a)
    have h : High p.w u := by simpa only [sub_zero] using mem_disc.mp m
    rw [mem_disc, add_sub_cancel_left]
    exact (h.smul_price i).mono (by karith)
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  exact (calm (q:=(z, x+u • v)) d).kick ⟨g, H.seat_disc b i⟩ H

namespace Ships
variable (H : Ships p k r)
include H

theorem sit_slide (g : p.Deck z) (w : Calm k (k.sit z) t φ) :
    k.sit (z+TS.slide t φ) = shove (k.sit z) t φ :=
  Prod.ext rfl (H.fix_eq (g.slide (TS.slide_drift ..)) (H.fix_size g).le
    ((w.kick (H.seat g) H.toKit).trans (H.launch g)))

theorem base_slide (g : p.Deck z) (w : Calm k (k.sit z) t φ) :
    k.lens.base (z+TS.slide t φ) = k.lens.base z + TS.slide 0 φ :=
  (congrArg _ (H.sit_slide g w)).trans (w.cast (H.seat g) H.toKit)

theorem shift_slide (g : p.Deck z) (w : Calm k (k.sit z) t φ) :
    k.lens.shift (z+TS.slide t φ) = k.lens.shift z := by
  unfold Lens.shift
  rw [H.base_slide g w, show ((0:K), (z+TS.slide t φ).2) = (0, z.2)+TS.slide 0 φ from
    Prod.ext (zero_add 0).symm rfl, add_sub_add_right_eq_sub]

theorem periodic {i} (g : p.Deck z) (s : p.Time t) (a : IntK i) :
    k.lens.shift (Lens.send z t (2*K.pi*i)) = k.lens.shift z := by
  rw [send_eq, H.shift_slide g (calm (H.fixed _ _ s a))]

end Ships

/-! ## Homogeneity -/
section
omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Stores]
variable {s : K} (k : Helm K)

theorem sail_rise (hs : 0 < s) (z : TS K) (u) : k.sail (z.rise s) u = k.sail z u := by
  unfold sail beta gamma clocks
  rw [TS.west_rise _ hs.ne', TS.c_rise _ hs, TS.rise_fst]

theorem raised (hs : 0 < s) (z : TS K) (v) :
    k.kick (z.rise s, v) = k.kick (z, v) ∧
    k.cast (z.rise s, v) = (s*k.sigma (z, v), k.x (z, v), s • k.mom (z, v)) := by
  have x : k.x (z.rise s, v) = k.x (z, v) := by
    simp only [Helm.x, offset, TS.rise_pos, TS.c_rise _ hs]
  have e : k.entry (z.rise s, v) = k.entry (z, v) := by rw [entry, x]; rfl
  have d := congrArg k.pass e
  change k.dest (z.rise s, v) = k.dest (z, v) at d
  have t : k.time (z.rise s, v) = k.time (z, v) := congrFun d 0
  have o : k.out (z.rise s, v) = k.out (z, v) := by rw [out, t]; exact sail_rise k hs _ _
  have m : k.mixed (z.rise s, v) = k.mixed (z, v) := by rw [mixed, t, d, o]; rfl
  have g : k.g (z.rise s, v) = k.g (z, v) := by rw [Helm.g, m]; rfl
  refine ⟨by rw [kick, o, m, g]; rfl, ?_⟩
  have b : k.pull (z.rise s, v) = k.pull (z, v) := by
    rw [pull, cov, t, o, m, g, J, e]; rfl
  simp only [cast, sigma, mom, x, b, C, TS.I_rise _ hs.le, TS.rise_fst, TS.rise_app,
    TS.c_rise _ hs]
  exact Prod.ext (by dsimp only; karith) (Prod.ext rfl (by dsimp only; rw [smul_smul, mul_neg]))

end

theorem Ships.base_rise (H : Ships p k r) (g : p.Deck z) {s} (hs : 0 < s)
    (g' : p.Deck (z.rise s)) :
    k.lens.base (z.rise s) = (s*k.lens.sigma z, k.lens.x z, s • k.lens.mom z) := by
  obtain ⟨a, b⟩ := k.raised hs z (k.fix z)
  have e := H.fix_eq g' (H.fix_size g).le (a.trans (H.launch g))
  change k.cast (_, k.fix (z.rise s)) = _
  rw [e]
  exact b

end Helm

/-! ## Extending strict lock bounds

Our signal transfer rewrites properties of all phase points using
the time and longitude periods, to keep the phase variables bounded.
-/

open ZoomCalc.Cart

namespace Port

def lattice (p : Port) (a b : K) : Prop :=
  (∃ i, IntK i ∧ a=i*p.period) ∧ (∃ j, IntK j ∧ b=2*K.pi*j)

variable {p : Port} {z : TS K}

theorem lattice.time {a b} (d : p.lattice a b) : p.Time a :=
  let ⟨_, i, r⟩ := d.1
  ⟨_, i, Or.inl r⟩

namespace Sound
variable (h : p.Sound)
include h

theorem limit_lo : 100000 < p.limit := by unfold Port.limit; karith [h.period_pos]

theorem fold (t φ) : ∃ a b, p.lattice a b ∧ |t+a| ≤ p.period ∧ |φ+b| ≤ 10 :=
  let ⟨_, i, r⟩ := wrap t h.period_pos
  let ⟨_, j, s⟩ := wrap φ (show 0 < 2*K.pi by karith [TS.pi_bounds.1])
  ⟨_, _, ⟨⟨_, i, rfl⟩, ⟨_, j, mul_comm ..⟩⟩, r, s.trans (by karith [TS.pi_bounds.2])⟩

theorem box (g : p.Deck z) (t : |z.1| ≤ p.limit) (φ : |z.2.1 0| ≤ p.limit) :
    size z ≤ p.limit := by
  have n := h.limit_lo
  refine size_le_iff.mpr ⟨by karith [n], ?_⟩
  rintro (_ | i | j)
  · exact t
  · change |z.2.1 i.1| ≤ _
    rcases i with ⟨i, _⟩
    dsimp only
    fin_cases i
    · exact φ
    · change |z.2.1 1| ≤ _
      rw [abs_of_pos (by karith [(g.r h).1])]
      karith [(g.r h).2, n]
    exact g.lat.trans (by karith [n])
  · rcases j with ⟨j, _⟩
    fin_cases j
    · change |z.2.2 0| ≤ _
      rw [abs_of_neg g.crown.west, ← g.crown.c_mul]
      exact (mul_le_of_le_one_left z.I_nonneg g.crown.c_le).trans
        (g.mass.2.trans (by karith [n]))
    · exact (g.pr_small h).trans (by karith [n])
    exact z.py_le.trans (g.mass.2.trans (by karith [n]))

theorem fold_TS (g : p.Deck z) : ∃ a b, p.lattice a b ∧ size (z+TS.slide a b) ≤ p.limit :=
  let ⟨_, _, d, t, φ⟩ := h.fold z.1 (z.2.1 0)
  ⟨_, _, d, h.box (g.slide (TS.slide_drift ..))
    (t.trans (by unfold Port.limit; karith [h.period_pos])) (φ.trans (by karith [h.limit_lo]))⟩

end Sound
end Port

namespace Signal
variable {D D' : Type}

def along (s : Signal D) (f : D' → D) : Signal D' := fun i x => s i (f x)
end Signal

namespace Flashes
theorem along {D D' : Type} {s : Signal D} {z : Hy D'} {p : Port} {P : Prop}
    (f : D' → D) (h : Flashes p P (f z) s) : Flashes p P z (s.along f) := h
end Flashes

omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Stores] in
theorem readsI {z : TS K} (h : |z.2.1 2| < K.pi/2) {v : Hy (TS ℝ)} (r : Reads z v) :
    Reads z.I v.IR :=
  ((((r.snd.snd 0).div (r.snd.fst 2).cos (TS.lat_cos_pos h).ne').pow 2).add
    ((r.snd.snd 2).pow 2)).sqrt

namespace Flash

omit [Zoom] [Bell] [AlmanacTables] [Morn] [Stores]
theorem deck : ∃ s : Signal (TS ℝ), ∀ [Zoom] {p : Port}, p.Scale →
    ∀ {z} {v : Hy (TS ℝ)}, Reads z v → Flashes p (¬ p.Deck z) v s := by
  apply Exists.intro
  intro _ p h z v r
  have e : p.Deck z ↔ |z.2.1 2| ≤ 1.531 ∧
      (0.0009 ≤ z.I ∧ z.I ≤ 1100) ∧ 0.079 ≤ z.c ∧
      |z.2.1 1 - 3| ≤ 0.0002*p.s ∧ |z.2.2 1| ≤ 0.0002*p.s*z.I :=
    ⟨fun g => ⟨g.lat, g.mass, g.angle, g.rad, g.pr⟩,
     fun ⟨a, b, c, d, e⟩ => ⟨b, c, a, d, e⟩⟩
  rw [e]
  apply Flashes.not_and
  · zsignal [r, readsScientific]
  intro lat
  have i := readsI (by karith [lat, TS.pi_bounds.1]) r
  apply Flashes.not_and
  · zsignal [i, readsScientific]
  intro m
  have c : Reads z.c v.cR := (r.snd.snd 0).neg.div i (by karith [m.1])
  zsignal [r, h.reads_s, i, c, readsScientific]

theorem tube : ∃ s : Signal (TS ℝ), ∀ [Zoom] {p : Port}, p.Scale →
    ∀ {z} {v}, Reads z v → Flashes p (¬ z ∈ p.tube) v s := by
  obtain ⟨_, d⟩ := deck
  apply Exists.intro
  intro _ p h z v r
  rw [show z ∈ p.tube ↔ p.Deck z ∧ z ∈ p.tube from (and_iff_right_of_imp (h.deck)).symm]
  apply Flashes.not_and
  · exact d h r
  intro g
  have i := (Helm.draw_I g.crown).reads r
  have c := (Helm.draw_c g.crown).reads r
  simp only [Port.tube, mem_ofPred, mem_Icc]
  zsignal [r, i, c, h.reads_s, readsScientific]

end Flash

open Port Helm

namespace Helm

variable {p : Port} {k : Helm K} {r : Hy (Helm ℝ)}
variable {z : TS K}

theorem Kit.lattice (H : Kit p k r) {a b} (d : p.lattice a b) : k.Fixed (k.move a b) :=
  let ⟨i, t, e⟩ := d.2
  e.symm ▸ H.fixed _ i d.time t

end Helm

namespace Flashes
variable {p : Port} {D : Type} {Q : TS K → Prop}
variable {s : Signal (D × TS ℝ)} {z : Hy D}

theorem deck (hp : p.Sound)
    (reduce : ∀ x, p.Deck x → ∀ a b, p.lattice a b → Q (x+TS.slide a b) → Q x)
    (h : ∀ x, p.Deck x → ∀ y : Hy (TS ℝ), Reads x y → Flashes p (Q x) (z, y) s) :
    Flashes p (∀ x, p.Deck x → Q x) z
      (Signal.window ((Flash.deck.choose.along Prod.snd).either s)) := by
  apply Flashes.window hp
  · intro l x g
    obtain ⟨_, _, d, e⟩ := hp.fold_TS g
    exact reduce x g _ _ d (l _ e (g.slide (TS.slide_drift ..)))
  intro x y r
  exact (Flashes.along Prod.snd (Flash.deck.choose_spec hp.toScale r)).imp (fun g => h x g y r)

theorem tube (hp : p.Sound)
    (reduce : ∀ x ∈ p.tube, ∀ a b, p.lattice a b → Q (x+TS.slide a b) → Q x)
    (h : ∀ x ∈ p.tube, ∀ y : Hy (TS ℝ), Reads x y → Flashes p (Q x) (z, y) s) :
    Flashes p (∀ x ∈ p.tube, Q x) z
      (Signal.window ((Flash.tube.choose.along Prod.snd).either s)) := by
  apply Flashes.window hp
  · intro l x g
    obtain ⟨_, _, d, e⟩ := hp.fold_TS (hp.deck g)
    exact reduce x g _ _ d (l _ e (tube_slide g (TS.slide_drift ..)))
  intro x y r
  exact (Flashes.along Prod.snd (Flash.tube.choose_spec hp.toScale r)).imp (fun g => h x g y r)

end Flashes

theorem ballast_iff (p : Port) (k : Helm K) :
    Ballast p k ↔ ∀ z, p.Deck z → ∀ x, size x ≤ p.gap →
    size (k.kick (z, x)) < p.gap/2 ∧
      ∀ v, size v ≤ 1 → size (difZ k.kick (z, x) (0, v)) < 1/2 :=
  ⟨Ballast.kick, Ballast.mk⟩

end

open Ultra ZoomCalc G Port Helm ZoomCalc.Cart
open scoped FastInstances Gear Stores
variable [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Stores]

namespace Voyage

variable [Tack] [Keel] [Tor.Actual] [Outer] [Donor]

theorem ballast (a : Ballast standard first)
    (stock : Across (fun p k => Stock p k (p.atWorld raw))) :
    Across Ballast := by
  apply sustain a
  apply stock.mono
  intro _ p k H
  have hp := H.toScale
  rw [ballast_iff]
  apply Flashes.deck H.toSound
  · intro z g t φ d f x hx
    have e := H.lattice d
    have b : p.Board (z, x) := ⟨g, hx.trans (by karith [H.gap_pos])⟩
    obtain ⟨y, h⟩ := f x hx
    rw [← (calm e).kick b H.toKit]
    exact ⟨y, fun v av => by rw [← H.slope_slide e g hx av]; exact h v av⟩
  intro z g _ rz
  apply Flashes.window H.toSound
  · exact fun f x b => f x (b.trans (by karith [H.gap_small, H.small, H.limit_lo])) b
  intro x _ rx
  apply Flashes.imp
  · zsignal [rx.size, H.reads_gap]
  intro hx
  have b : p.Board (z, x) := ⟨g, hx.trans (by karith [H.gap_pos])⟩
  have k := H.draw_kick b
  apply Flashes.both
  · zsignal [(k.reads (rz.pair rx)).size, H.reads_gap]; karith
  intro _
  apply Flashes.window H.toSound
  · exact fun f v b => f v (b.trans (by karith [H.limit_lo])) b
  intro v _ rv
  zsignal [rv.size, (k.reads_difZ (rz.pair rx) (.pair .zero rv)).size]; karith

omit [Keel] [Tor.Actual] in
theorem stock_next [Zoom] {p : Port} (h : Future.Stowed p) :
    Stock p (Voyage.next p) (p.atWorld raw) := by
  let k := Voyage.next p
  have p₀ (x : K × K) (g : |x.2| ≤ 2) : Price 0 (k.f₀ x) :=
    (h.rateF g).price_shadowZ mem_disc_self
  have f (x : K × K) (g : |x.2| ≤ 2) : Price 0 (k.f x) :=
    (p₀ x g).add (((price_mask _).mul ((p₀ (0, x.2) g).sub (p₀ x g))).mono (by karith))
  refine ⟨h.kit, fun t c g => f (t, c) (show |c| ≤ 2 by
    exact abs_le.mpr ⟨by karith [g.1], by karith [g.2]⟩), ?_⟩
  intro t c g
  have i := (h.kit.routes g).1.hol t
  have e : p.fee c = 0 := by rw [Port.fee, h.w, mul_zero, ite_self]
  rw [e] at i
  refine ((i.price_difZ_disc (fun y d => f y ?_) mem_disc_self (.pair .zero .one)).neg.mono
    (by karith))
  have u := Future.nudge (mem_disc.mp d).snd
  exact abs_le.mpr ⟨by karith [u.1, g.1], by karith [u.2, g.2]⟩

/-- An actual solution with validated kit and strict bounds in block zoom
has them also at future stages, on which the donor data are still light
and have the expected periods and germs. -/
theorem ships (s : Ships standard first raw) (f : Later (fun p => Future.Stowed p)) :
    Across (fun p k => Ships p k (p.atWorld raw)) :=
  have a : Across (fun p k => Stock p k (p.atWorld raw)) :=
    ⟨s.toStock, f.mono (fun _ => stock_next)⟩
  (a.and (ballast s.toBallast a)).mono (fun _ _ h => ⟨h.1, h.2⟩)

end Voyage

namespace Helm.Stock
open scoped ZoomCalc.KGrow

variable [Zoom] {p : Port} {k : Helm K} {r : Hy (Helm ℝ)} (H : Stock p k r)
include H

/-- A price gain on all trial seats suffices to launch locking
(in block zoom). -/
theorem ballast {u : ℝ} (v : p.w < u)
    (a : ∀ q, p.Board q → Price u (k.kick q)) : Ballast p k := by
  constructor
  intro z g x b
  let f y := k.kick (z, y)
  have d {y} (m : y ∈ disc p.w x) : p.Board (z, y) := ⟨g, H.seat_disc b m⟩
  have i : Hol f (disc p.w x) := by
    intro y j m
    exact Run.kick (q:=fun t => (z, y t))
      ⟨fun _ h => d (m h), ⟨Arc.const _, fun _ => .self⟩, j⟩ H
  constructor
  · have l := price_size.mpr (a (z, x) (d mem_disc_self))
    have t := ((l.add l).high v).abs_lt H.gap_cost.low
    rw [abs_of_pos H.gap_pos] at t
    karith [(abs_lt.mp t).2]
  intro w b
  have e := i.price_difZ_disc (fun y m => a (z, y) (d m)) mem_disc_self
    (price_size.mp (Price.one.of_le (size_nonneg _) b))
  have eq : difZ k.kick (z, x) (0, w) = difZ f x w :=
    difZ_congr_line (.of_forall fun _ => by simp [f])
  rw [eq]
  have t := (price_size.mpr e).high (q:=0) (by karith [v])
  kgrow [t]

end Helm.Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
