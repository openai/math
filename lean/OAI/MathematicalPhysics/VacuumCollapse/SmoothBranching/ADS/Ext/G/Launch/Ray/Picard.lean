module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Actual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Optical Picard in preparation

AdS launch. Solve for optical fields on phase space, with given data.

* Calculus of an abstract evaluator.
* The optical Picard iteration on a fixed window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped FastAdd

open scoped KArith RealArith
open TS Tor Filter
open scoped Orb.Rapid

-- Keep common block hypotheses across the auxiliary steps.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block]
  [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]
  [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory]
  [Orb.Chart] [Actual] [Actual.OK]

/-!
## Optical residual through second order

We work on the same window through the optical preparation,
using collars and cutoffs. This section develops the evaluator
for trial residuals and the first and second variations
that enter the single-wave and mean residual. We need:

* price, liftability and slow widths
* a Taylor estimate with gain on updating the trial
* periodicity and homogeneity.

We work at the level of directions (gradient of A and metric),
not necessarily changes coming from fields. For the single
and second variations we will have stripped the phases.
-/

section

/-- Work on the thick window at aperture zero. -/
abbrev key : Note :=
  ⟨0, echoRate, by rw [abs_zero]; karith, long_echo, le_rfl⟩

abbrev table := key.desk
abbrev plate := table.hole

abbrev ward := Ward.deck Actual.pact.toTicks

theorem dawn : Basis key ward Aria.sky (-3) 0.001 Actual.pact Actual.proj :=
  let v := Tor.now (a := key) (Tor.room (by change _ ≤ 0; karith))
  ⟨v, by rw [← v.setup.ticks]; exact fun _ _ h => h, v.guard⟩

abbrev A₀ := Actual.pact.A
abbrev H₀ := Actual.pact.H

abbrev J := Sq 4 K × TS K

def there (z : TS K) (j : J) : TS K :=
  z.castTo A₀ + dx j.2.2.2

def eval (z : TS K) (H : TS K → K) (j : J) : K :=
  OpticK.root (Aria.sky z.loc + j.1) (physical A₀ z + j.2.2.1) +
    ((gradTS A₀ z).1 + j.2.1) - (H₀+H) (there z j)

/-- First variation along v. -/
def solo (z : TS K) (H : TS K → K) (j : J) : J → K :=
  difZ (eval z H) j

/-- Second variation along v. -/
def duo (z : TS K) (H : TS K → K) (j v : J) : K :=
  difZ (fun y => solo z H y v) j v

/-- A harmless fee per derivative. -/
abbrev fee : ℝ := Aurora.width + 1

theorem fee_pos : 0 < fee := by unfold fee; rarith [width_pos]
theorem fee_width : Aurora.width < fee := by unfold fee; rarith

abbrev lens := Mesh.disc fee {j : J | Price fee j}

theorem cozy : lens.Cozy :=
  Mesh.cozy_disc fun x hx y hy => by
    have k := (mem_disc.mp hy).price.add hx
    rw [sub_add_cancel] at k
    exact k

theorem rear {z} (hz : table.Hole z) {j} (hj : Price fee j) : table.Deep (there z j) :=
  let d : Price fee (dx j.2.2.2) := Price.zero.pair (hj.snd.snd.snd.pair .zero)
  table.cozy.sub (dawn.script.cast.maps hz)
    (table.cozy.disc (dawn.script.cast.maps hz) (mem_disc.mpr (by
      unfold there; rw [add_sub_cancel_left]
      exact d.high fee_width)))

theorem gate {z} (hz : table.Hole z) {j : J} (hj : Price fee j) :
    Gate (Aria.sky z.loc + j.1) (physical A₀ z + j.2.2.1) :=
  (key.canvas.gate dawn.script hz).near
    (by rw [add_sub_cancel_left]; exact hj.fst.high fee_pos)
    (by rw [add_sub_cancel_left]; exact hj.snd.snd.fst.high fee_pos)

section
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {z : I → TS K} {H : I → TS K → K}

structure Field (P : Pad I) (z : I → TS K) (H : I → TS K → K) : Prop where
  move : P.Map plate z
  target : Fringe (P.prod table.deep) 0 (Function.uncurry H)

namespace Field
variable (f : Field P z H) {p : ℝ} {j v : I → J}
include f

theorem total (hj : Fringe P fee j) :
    Fringe P 0 (fun x => eval (z x) (H x) (j x)) := by
  have t := hj.mono fee_pos.le
  have u := fringe_root ((key.sky.comp f.move).add t.fst)
    ((dawn.script.momentum.comp f.move).add t.snd.snd.fst)
    (fun _ hx => gate (f.move.maps hx) (hj.price hx))
  have g : Fringe plate 0 (gradTS A₀) := (dawn.script.grad.restrict table.short_flat).mono spin_cost.le
  have y : P.Map table.deep (fun x => there (z x) (j x)) :=
    (dawn.script.cast.comp f.move).of_small table.cozy
      ((Fringe.zero.pair (hj.snd.snd.snd.pair .zero)).congr
        (fun _ _ => (add_sub_cancel_left ..).symm)) fee_width
  exact (u.add ((g.fst.comp f.move).add t.snd.fst)).sub
    ((dawn.target.comp y).add (f.target.comp (.pair .id y)))

theorem joint :
    Fringe (P.prod lens.pad) 0 (fun x => eval (z x.1) (H x.1) x.2) := by
  have a : Field (P.prod lens.pad) (fun x => z x.1) (fun x => H x.1) :=
    ⟨f.move.comp .left, f.target.comp (.pair (.fst .left) .right)⟩
  refine a.total (Fringe.right (f := id) ?_)
  exact ⟨.id, fun h => h, fun h => h.1.1⟩

theorem single (hj : Fringe P fee j) (hv : Fringe P p v) :
    Fringe P (p-fee) (fun x => solo (z x) (H x) (j x) (v x)) :=
  (f.joint.diff_right_comp cozy (.pair .id (hj.map_disc (fun _ hx => hj.price hx))) hv).mono
    (by change _ ≤ _ - fee; rarith)

theorem double (hj : Fringe P fee j) (hv : Fringe P p v) :
    Fringe P (2*(p-fee)) (fun x => duo (z x) (H x) (j x) (v x)) :=
  ((f.joint.diff_right_var cozy hv.left).diff_right_comp cozy
    (.pair .id (hj.map_disc (fun _ hx => hj.price hx))) hv).mono
    (by change _ ≤ 0+p-fee+p-fee; rarith)

end Field
end

theorem fringe_eval {z} (hz : table.Hole z) {H} (h : Fringe table.deep 0 H) :
    Fringe lens.pad 0 (eval z H) :=
  Field.total (H := fun _ => H) (z := fun _ => z) (P := lens.pad)
    ⟨.const hz,h.right⟩ (j := id) ⟨.id,fun t => t,fun g => g.1.1⟩

theorem hol_eval {z} (hz : table.Hole z) {H} (h : Fringe table.deep 0 H)
    {j} (hj : Price fee j) : HolAt (eval z H) j :=
  (fringe_eval hz h).holAt cozy hj

theorem dif2_congr {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module K X] [Module K Y] {f : X → K} {g : Y → K} {x v : X} {y w : Y} {a : K}
    (e : ∀ᶠ t : K in nhdsZ 0, f (x+t • v) = a*g (y+t • w)) :
    difZ (fun x' => difZ f x' v) x v = a*difZ (fun y' => difZ g y' w) y w := by
  rw [← difZ_times]
  refine difZ_congr_line ((eventually_eventually_nhdsZ e).mono (fun t h => ?_))
  rw [← difZ_times]
  exact difZ_congr_line (((limZ_line t 1).tendsto.eventually h).mono (fun s i => by
    rw [add_assoc,add_assoc,← add_smul,← add_smul]
    simpa only [smul_eq_mul,mul_one] using i))

section
variable {z : TS K} {H : TS K → K} {j : J}

theorem duo_scale (h : HolAt (eval z H) j) (v : J) (t : K) :
    duo z H j (t • v) = t^2 * duo z H j v := by
  unfold duo solo
  rw [(h.holAt_difZ_const _).difZ_dir_smul,h.difZ_comm v,
    (h.holAt_difZ_const _).difZ_dir_smul]
  rw [smul_eq_mul,smul_eq_mul,← mul_assoc,sq]

theorem duo_turn (h : HolAt (eval z H) j)
    (v w : J) {a b : K} (one : a^2+b^2=1) :
    duo z H j (a • v - b • w) + duo z H j (a • w + b • v) =
      duo z H j v + duo z H j w := by
  let u := a • v - b • w
  let t := a • w + b • v
  let D (x y) := difZ (fun j => solo z H j x) j y
  have f x : D x u = a*D x v - b*D x w :=
    let k := h.holAt_difZ_const x
    (k.difZ_dir_sub ..).trans (congrArg₂ (·-·) (k.difZ_dir_smul ..) (k.difZ_dir_smul ..))
  have g x : D x t = a*D x w + b*D x v :=
    let k := h.holAt_difZ_const x
    (k.difZ_dir_add ..).trans (congrArg₂ (·+·) (k.difZ_dir_smul ..) (k.difZ_dir_smul ..))
  have s x y : D x y = D y x := h.difZ_comm y x
  change D u u + D t t = D v v + D w w
  rw [f,g,s u v,s u w,s t w,s t v,f,f,g,g]
  karith [one*D v v, one*D w w]

theorem there_zero (z : TS K) : there z 0 = z.castTo A₀ :=
  add_zero _

theorem eval_zero (hz : table.Hole z) : eval z 0 0 = 0 := by
  simp only [eval,Prod.fst_zero,Prod.snd_zero,add_zero,there_zero]
  exact dawn.kl hz

end

theorem solo_price {z} (hz : table.Hole z) {H} (h : Fringe table.deep 0 H)
    {j} (hj : Price fee j) {v : J} {p} (hv : Price p v) :
    Price (p-fee) (solo z H j v) :=
  (((fringe_eval hz h).diff_var cozy (.const hv)).price hj).mono
    (by change _ ≤ 0+p-fee; rarith)

def slope (z : TS K) (H : TS K → K) (j : J) :=
  solo z 0 0 j - H (z.castTo A₀)

/-! ### Taylor estimate

We apply a rectangle estimate (two displacements) to the combined
map taking the target, jet and variation to the evaluation, single
and double variations. -/

abbrev Triple := (TS K → K) × J × J

def scan (z : TS K) (x : Triple) :=
  (eval z x.1 x.2.1, solo z x.1 x.2.1 x.2.2, duo z x.1 x.2.1 x.2.2)

def rise (z : TS K) (x : Triple) : K × K × K :=
  (slope z x.1 x.2.1, solo z 0 0 x.2.2, 0)

structure Small (p : ℝ) (x : Triple) : Prop where
  target : Fringe table.deep p x.1
  base : Price p x.2.1
  turn : Price p x.2.2

private abbrev dial (p : ℝ) := Mesh.disc (fee-p) {s : K | Price (fee-p) s}

private theorem cozy_dial {p} : (dial p).Cozy :=
  Mesh.cozy_disc fun x hx y hy => by
    have a := (mem_disc.mp hy).price.add hx
    rw [sub_add_cancel] at a
    exact a

private theorem dial_ok (p) : Fringe (dial p).pad (fee-p) id :=
  ⟨.id,fun h => h, fun h => h.1.1⟩

section
variable {p q : ℝ} {x y : Triple} {z : TS K}

private theorem dial_zero : 0 ∈ (dial p).s := (Price.zero (p := fee-p) (A := K))

private theorem rectangle (l : fee < p) (m : p ≤ q)
    {f : K × K → K × K × K}
    (h : Fringe ((dial p).pad.prod (dial q).pad) 0 f) :
    Price (p+q-2*fee) (f (1,1) - f (1,0) - difZ (fun t => f (0,t)) 0 1) := by
  have a : (dial p).cost < 0 := sub_neg.mpr l
  have b : (dial q).cost < 0 := sub_neg.mpr (l.trans_le m)
  have o : Price 0 ((1:K)-0) := Price.one.sub .zero
  have r := (h.comp (.pair (.const (b := 1) (show Price _ (1:K) from Price.one.mono a.le)) .id)).taylor
    cozy_dial (x := 0) dial_zero b o
  have t := ((h.diff_right cozy_dial Price.one).comp
    (.pair .id (.const (b := 0) dial_zero))).near cozy_dial (x := 0) dial_zero a o
  rw [sub_zero] at r
  exact (r.mono (by change _ ≤ 0+2*(0-(fee-q)); rarith [m])).sub_trans
    (t.mono (by change _ ≤ 0+(0-(fee-q)-(fee-p)); rarith))

theorem Small.mono (h : Small p x) (m : q ≤ p) : Small q x :=
  ⟨h.target.mono m,h.base.mono m,h.turn.mono m⟩

private theorem Small.dial_target (h : Small p x) :
    Fringe ((dial p).pad.prod table.deep) 0 (fun a => (a.1 • x).1 a.2) :=
  ((dial_ok p).left.smul h.target.right).mono (by rarith [fee_pos])

private theorem Small.dial_jet (h : Small p x) :
    Fringe (dial p).pad fee (fun t => (t • x).2) :=
  ((dial_ok p).smul (.const (h.base.pair h.turn))).mono (by rarith)

private theorem Small.fringe_scan (hz : table.Hole z) (h : Small p x) (k : Small q y) :
    Fringe ((dial p).pad.prod (dial q).pad) 0 (fun a => scan z (a.1 • x + a.2 • y)) :=
  let f : Field ((dial p).pad.prod (dial q).pad) (fun _ => z)
      (fun a => (a.1 • x + a.2 • y).1) :=
    ⟨.const hz, (h.dial_target.comp (.pair (.fst .left) .right)).add
      (k.dial_target.comp (.pair (.snd .left) .right))⟩
  let b := h.dial_jet.left.add k.dial_jet.right
  (f.total b.fst).pair (((f.single b.fst b.snd).mono (by rarith)).pair
    ((f.double b.fst b.snd).mono (by rarith)))

private theorem Small.slope (hz : table.Hole z) (h : Small fee x) :
    HasDifZ (fun t : K => eval z (t • x.1) (t • x.2.1)) 0 1 (slope z x.1 x.2.1) := by
  have i := HasDifZ.id (x := (0 : K)) (v := (1 : K))
  have j : HasDifZ (fun t : K => t • x.2.1) 0 1 x.2.1 := by
    simpa using i.smul (.const x.2.1)
  have e := j.comp (show HolAt (eval z 0) ((0 : K) • _) by
    rw [zero_smul]
    exact hol_eval hz .zero .zero)
  have c := (HasDifZ.const (z.castTo A₀)).add
    ((HasDifZ.const 0).pair (j.snd.snd.snd.pair (.const 0)))
  have d := e.sub (i.mul (c.comp (show HolAt x.1 (there z ((0:K) • x.2.1)) by
    rw [zero_smul,there_zero]
    exact h.target.holAt table.cozy (dawn.script.cast.maps hz))))
  rw [zero_mul, one_mul,add_zero, zero_smul] at d
  change HasDifZ _ _ _ (difZ _ _ _ - x.1 (there z 0)) at d
  rw [there_zero] at d
  refine d.congr (Eventually.of_forall fun t => ?_)
  change eval z 0 _ - t * x.1 (there z _) = eval z _ _
  rw [eval,eval,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sub_add_eq_sub_sub]

private theorem Small.rise (hz : table.Hole z) (h : Small fee x) :
    difZ (fun t : K => scan z (t • x)) 0 1 = rise z x := by
  let f : Field (dial fee).pad (fun _ => z) (fun t => (t • x).1) :=
    ⟨.const hz,h.dial_target⟩
  have i := HasDifZ.id (x := (0 : K)) (v := (1 : K))
  have u := i.mul (((f.single h.dial_jet.fst (.const h.turn)).holAt cozy_dial
    dial_zero).hasDifZ 1)
  have v := (i.mul i).mul (((f.double h.dial_jet.fst (.const h.turn)).holAt cozy_dial
    dial_zero).hasDifZ 1)
  simp only [zero_mul,one_mul,add_zero,zero_smul] at u v
  refine (((h.slope hz).pair (u.pair v)).congr
    ((cozy_dial.around (dial_zero (p := fee))).mono ?_)).difZ
  intro t ht
  have l : HolAt (eval z (t • x).1) (t • x).2.1 :=
    hol_eval hz (f.target.comp (.pair (.const ht) .id))
      (h.dial_jet.fst.price ht)
  exact Prod.ext rfl (Prod.ext (l.difZ_dir_smul t x.2.2).symm
    ((duo_scale l x.2.2 t).trans (by rw [sq])).symm)

theorem taylor (hz : table.Hole z) (l : fee < p) (m : p ≤ q)
    (h : Small p x) (k : Small q y) :
    Price (p+q-2*fee) (scan z (x+y) - scan z x - rise z y) := by
  simpa only [one_smul,zero_smul,add_zero,zero_add,(k.mono (l.le.trans m)).rise hz]
    using rectangle l m (h.fringe_scan hz k)

end

/-! ### Interface to nominal KL -/

theorem there_eq (z : TS K) (j : J) :
    there z j = (z.1, z.2.1 + (gradTS A₀ z + j.2).2.2, z.2.2) :=
  Prod.ext (add_zero _) (Prod.ext (add_assoc ..) (add_zero _))

theorem eval_eq (z : TS K) (H : TS K → K) (j : J) :
    eval z H j =
      OpticK.root (Aria.sky z.loc+j.1) (z.2.2 + (gradTS A₀ z + j.2).2.1) +
        (gradTS A₀ z + j.2).1 - (H₀+H) (there z j) := by
  rw [eval,physical,add_assoc,Prod.snd_add,Prod.fst_add,Prod.fst_add]

abbrev wind (z : TS K) :=
  Actual.pact.pArrow Aria.sky A₀ Actual.pact.Q z

theorem ride {z} (hz : table.Hole z) {f : TS K → K} (h : HolAt f z) :
    solo z 0 0 (0,gradTS f z) = difZ f z (wind z) := by
  rw [wind,Booth.pArrow,exchange_grad h (dawn.edge key.canvas hz).alg]
  refine difZ_congr_line (Eventually.of_forall fun t => ?_)
  rw [eval_eq,there_eq,zero_add,Prod.smul_fst,smul_zero,add_zero,add_zero]
  rfl

theorem solve [GenericTheory] [IntegrationTheory] {p R}
    (h : Ribbon plate ward.axes p R) :
    ∃ E H,
      Ribbon table.flat ward.axes (p-Basis.loss) E ∧
      Anthem table ward (p-Basis.loss) H ∧
      ∀ z, table.Hole z → slope z H (0,gradTS E z) = R z := by
  obtain ⟨f,r,i⟩ := dawn.linear h
  have e := dawn.E_ribbon r
  refine ⟨_,_,e,dawn.anthem r,?_⟩
  intro z hz
  have t := (((dawn.B_ok r).restrict table.deep_long).holAt table.cozy
    (dawn.script.cast.maps hz))
  rw [slope,ride hz (e.holAt table.cozy (hz.flat table.look)),
    show difZ (Second.E Actual.pact f) z (wind z) = _ from dawn.push key.canvas hz t]
  exact i z hz

/-! ### Symmetries -/

structure Scales (m : Motion) (x y : TS K) : Prop where
  time : y.1 = m.l * x.1
  space : y.2.1 = m.l • x.2.1
  same : y.2.2 = x.2.2

structure Matches (m : Motion) (j k : J) : Prop where
  metric : k.1 = j.1
  scales : Scales m j.2 k.2

variable {m : Motion} {x y u v : TS K} {j j' k k' : J}

theorem Scales.sub (a : Scales m x y) (b : Scales m u v) :
    Scales m (x-u) (y-v) :=
  ⟨by simp only [Prod.fst_sub,a.time,b.time,mul_sub],
   by simp only [Prod.fst_sub,Prod.snd_sub,a.space,b.space,smul_sub],
   by simp only [Prod.snd_sub,a.same,b.same]⟩

theorem Matches.line (a : Matches m j j') (b : Matches m k k') (t : K) :
    Matches m (j+t • k) (j'+t • k') := by
  refine ⟨?_,⟨?_,?_,?_⟩⟩
  all_goals
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  · rw [a.metric,b.metric]
  · rw [a.scales.time,b.scales.time,mul_add,smul_eq_mul,mul_left_comm t]; rfl
  · rw [a.scales.space,b.scales.space,smul_add,smul_comm t]
  · rw [a.scales.same,b.scales.same]

/-- Allowed pairs of points. -/
structure Pair (m : Motion) (x : TS K) : Prop where
  axis : ward.Uses m
  first : table.Hole x
  second : table.Hole (m.act x)

namespace Pair
variable (t : Pair m x)
include t

theorem sx (i) : m.sx i = 1 := by
  have h := m.sp_sx i
  rw [t.axis.sp,t.axis.e] at h
  exact mul_left_cancel₀ m.pos.ne' h

theorem sails : sails.Uses m := by
  have h := t.axis
  unfold ward at h
  rw [dawn.setup.ticks] at h
  cases h with
  | scale => exact .scale _
  | shift u => exact .shift (Ward.sail_cover Aria.Sound.ticks u)

variable {f g : TS K → K} {p : ℝ}

theorem linked (h : m.Link (m.l * m.e) f g x) :
    Scales m (gradTS f x) (gradTS g (m.act x)) :=
  ⟨h.grad_t, funext fun i => (h.grad_x i).trans (by rw [t.axis.sp]; rfl),
    funext fun i => (h.grad_p i).trans (by rw [t.sx,one_mul])⟩

theorem nominal : m.Link (m.l * m.e) A₀ A₀ x :=
  dawn.script.fringe.link table.cozy (dawn.a_law t.axis)
    (t.first.flat table.look) (t.second.flat table.look)

theorem grad (h : Ribbon plate ward.axes p f) :
    Scales m (gradTS f x) (gradTS f (m.act x)) := by
  apply t.linked
  rw [t.axis.e,mul_one]
  exact h.link table.cozy (h.law t.axis) t.first t.second

theorem rate {a b : K} (h : Fringe plate p f) (l : m.Law plate.s 1 f)
    (c : b = m.l*a) :
    Scales m (a • gradTS f x) (b • gradTS f (m.act x)) := by
  rw [← gradTS_smul,← gradTS_smul]
  have u := h.link table.cozy l t.first t.second
  refine t.linked ⟨(HolAt.const _).mul u.left,(HolAt.const _).mul u.right,
    u.law.mono fun y hy => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,hy,one_mul,t.axis.e,mul_one,c]
  exact mul_assoc ..

theorem target (s : Scales m j.2 j'.2) :
    there (m.act x) j' = m.act (there x j) := by
  unfold there
  rw [t.nominal.cast, m.act_add, s.same]
  refine congrArg (m.act (x.castTo A₀) + ·) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (mul_zero _).symm
  · exact funext fun i => (show _ = m.sx i * _ by rw [t.sx,one_mul])
  · exact funext fun _ => (mul_zero _).symm

theorem eval_go (l : m.Law table.deep.s m.l f)
    (a : Matches m j j') (r : Price fee j) (r' : Price fee j') :
    eval (m.act x) f j' = m.l * eval x f j := by
  have p : physical A₀ (m.act x)+j'.2.2.1 = m.l • (physical A₀ x+j.2.2.1) := by
    rw [a.scales.space,smul_add]
    refine congrArg (·+_) (funext fun i => ?_)
    change m.sp i * _ + _ = m.l * (_+_)
    rw [t.nominal.grad_x,t.axis.sp,mul_add]
  have d := t.target a.scales
  have q := l (rear t.first r) (d ▸ rear t.second r')
  unfold eval
  rw [p,a.metric,a.scales.time,sky_act t.sails t.first,root_rise _ _ m.pos.le,
    t.nominal.grad_t,d,Pi.add_apply,q,show H₀ _ = _ from dawn.guard.act_h t.axis _,
    Pi.add_apply]
  simp only [mul_add,mul_sub]

theorem along (l : m.Law table.deep.s m.l f)
    (a : Matches m j j') (b : Matches m k k')
    (r : Price fee j) (r' : Price fee j') :
    solo (m.act x) f j' k' = m.l * solo x f j k ∧
    duo (m.act x) f j' k' = m.l * duo x f j k := by
  have w : ∀ᶠ s : K in nhdsZ 0, eval (m.act x) f (j'+s • k') = m.l * eval x f (j+s • k) :=
    (((limZ_line j k).eventually_price r).and
      ((limZ_line j' k').eventually_price r')).mono fun _ h =>
        t.eval_go l (a.line b _) h.1 h.2
  refine ⟨?_,dif2_congr w⟩
  rw [solo,solo,← difZ_times]
  exact difZ_congr_line w

end Pair

end

/-!
## Prepaying the optical equation

AdS launch: correction step on the fixed window with fixed widths.
This implements the optical correction during launch; here we carry
out the iteration after setting up the input fields (metric change,
phases and wave directions) on phase space.

* The trials are changes of the generator and target, plus optical
  amplitudes for the hard waves.
* At each step we measure effective residuals: leg (first variation
  for an individual wave) and mean (includes second conjugate
  responses).
* One correction gains accuracy on both residuals. We invert the
  optical operator at the **original** data, for the mean; and on
  the waves we only need an approximate leading phase divisor.
-/

section

variable [GenericTheory] [IntegrationTheory]

/-- Real and imaginary components. In the real (`false`) component,
the phase gradient term is minus the imaginary field times that gradient. -/
def quarter (s : Bool) : K := bif s then -1 else 1

theorem price_quarter (s) : Price 0 (quarter s) := by
  cases s
  exact .one
  exact Price.one.neg

/-- Wave quantities indexed by leg, component, label, point. -/
abbrev Parts (I X : Type) := Bool → Bool → I → TS K → X

/-- Data on the fixed window. Phase in radians; `note` is an
approximate inverse of its rate. Unit of price B (kr/100). -/
structure Front (I : Type) where
  r : ℝ
  B : ℝ
  μ : MeasureZ I
  change : TS K → Sq 4 K
  geom : Parts I (Sq 4 K)
  phase : Bool → I → TS K → K
  note : I → K

abbrev Trial (I : Type) := (TS K → K) × (TS K → K) × Parts I K

variable {I I₀ : Type} [Reps I I₀]

namespace Trial
variable (x : Trial I)
abbrev gen := x.1
abbrev target := x.2.1
abbrev amp := x.2.2
end Trial

def Even {X : Type} (f : TS K → X) : Prop :=
  ∀ ⦃m z⦄, Pair m z → f (m.act z) = f z

namespace Front
variable (d : Front I)

abbrev tags := Pad.loose d.μ.set
abbrev bank := d.tags.prod plate

/-- Geometric amplitude germ is zero. -/
def Blank (b : Bool) (l : I) (z : TS K) :=
  ∀ᶠ y in nhdsZ z, ∀ s, d.geom b s l y = 0

/-- Validations for the data. -/
structure Ready : Prop where
  fee_le : 10*(fee+1) ≤ d.r
  loss : Basis.loss ≤ d.r
  room : 10*d.r ≤ d.B
  count : Price (-d.r) d.μ.mass
  metric : Fringe plate (90*d.B) d.change
  geometry (b s) : Fringe d.bank (98*d.B) (Function.uncurry (d.geom b s))
  wave (b) : Fringe d.bank (-2*d.r) (Function.uncurry (d.phase b))
  rate : Fringe d.tags ((9/10)*d.r) d.note
  even : Even d.change
  even_geom (b s) : ∀ l ∈ d.μ.set, Even (d.geom b s l)
  even_phase (b) : ∀ l ∈ d.μ.set, Even (d.phase b l)
  kick {l z} (hl : l ∈ d.μ.set) (hz : table.Hole z) (west : z.2.2 0 = -1)
    {b} (on : ¬d.Blank b l z) :
    Price 1 (d.note l * difZ (d.phase b l) z (wind z) - 1)

/-! ### Trials, residuals -/

structure Current (p : ℝ) (a : Parts I K) : Prop where
  fringe (b s) : Fringe d.bank p (Function.uncurry (a b s))
  action {m l z} (t : Pair m z) (hl : l ∈ d.μ.set) (b s) :
    a b s l (m.act z) = m.l * a b s l z
  off {l b z} (hz : table.Hole z) (hl : l ∈ d.μ.set)
    (g : d.Blank b l z) (s) : a b s l z = 0

structure Try (x : Trial I) : Prop where
  gen : Ribbon table.flat ward.axes (87*d.B) x.gen
  target : Anthem table ward (87*d.B) x.target
  amp : d.Current (97*d.B) x.amp

variable (x : Trial I)

def jet (z : TS K) : J :=
  (d.change z, gradTS x.gen z)

/-- Generator gradient in a wave direction, stripped of phase. -/
def chime (a : Parts I K) : Parts I (TS K) :=
  fun b s l z => gradTS (a b s l) z -
    (quarter s * a b (!s) l z) • gradTS (d.phase b l) z

def strike : Parts I J :=
  fun b s l z => (d.geom b s l z, d.chime x.amp b s l z)

def soft (z : TS K) :=
  eval z x.target (d.jet x z)

def leg : Parts I K :=
  fun b s l z => solo z x.target (d.jet x z) (d.strike x b s l z)

def cross : Parts I K :=
  fun b s l z => duo z x.target (d.jet x z) (d.strike x b s l z)

def sumUp (f : Parts I K) (z : TS K) :=
  ∫ᶻ l, ∑ b, (f b false l z + f b true l z) ∂(d.μ)

def mean :=
  d.soft x + d.sumUp (d.cross x)

/-- State of the calculation with accuracy gain n. -/
structure Score (n : ℝ) (x : Trial I) : Prop extends d.Try x where
  low {z} (hz : table.Hole z) : Price (88*d.B+n) (d.mean x z)
  hard {z l} (hz : table.Hole z) (hl : l ∈ d.μ.set) (b s) :
    Price (97*d.B+n) (d.leg x b s l z)

variable {d x} {p q : ℝ} {a a' : Parts I K} {z : TS K} {l : I}

theorem Current.mono (h : d.Current p a) (k : q ≤ p) : d.Current q a :=
  { h with fringe := fun b s => (h.fringe b s).mono k }

theorem Current.add (h : d.Current p a) (k : d.Current p a') : d.Current p (a+a') where
  fringe b s := (h.fringe b s).add (k.fringe b s)
  action t l b s :=
    (congrArg₂ (·+·) (h.action t l b s) (k.action t l b s)).trans (mul_add ..).symm
  off t l g s := (congrArg₂ (·+·) (h.off t l g s) (k.off t l g s)).trans (add_zero _)

theorem Current.ribbon (h : d.Current p a) (hl : l ∈ d.μ.set) (b s) :
    Ribbon plate ward.axes p (a b s l) :=
  ⟨(h.fringe b s).comp (.pair (.const hl) .id), fun t _ i j => h.action ⟨t,i,j⟩ hl b s⟩

theorem Try.add (h : d.Try x) {y} (k : d.Try y) : d.Try (x+y) where
  gen := h.gen.add k.gen
  target :=
    ⟨h.target.add k.target.toRibbon,
      fun hz => (h.target.flat hz).add (k.target.flat hz)
        (h.target.holAt table.cozy hz.foot) (k.target.holAt table.cozy hz.foot),
      fun hz u v => congrArg₂ (·+·) (h.target.rot hz u v) (k.target.rot hz u v)⟩
  amp := h.amp.add k.amp

theorem Try.zero : d.Try 0 where
  gen := .zero
  target := ⟨.zero, fun _ => ⟨difZ_const ..,difZ_const ..⟩, fun _ _ _ => rfl⟩
  amp := ⟨fun _ _ => .zero,fun _ _ _ _ => (mul_zero _).symm, fun _ _ _ _ => rfl⟩

theorem Try.ribbon (h : d.Try x) :
    Ribbon plate ward.axes (87*d.B) x.gen :=
  h.gen.restrict table.short_flat

theorem grad_zero (z : TS K) : gradTS 0 z = 0 :=
  Prod.ext (difZ_const ..) (Prod.ext (funext fun _ => difZ_const ..) (funext fun _ => difZ_const ..))

theorem Current.rest (h : d.Current p a) (hz : table.Hole z) (hl : l ∈ d.μ.set)
    {b} (g : d.Blank b l z) (s) :
    d.chime a b s l z = 0 := by
  have k : a b s l =ᶠ[nhdsZ z] 0 := by
    filter_upwards [eventually_eventually_nhdsZ g,table.cozy.around hz] with y hy i
    exact h.off i hl hy s
  rw [chime, grad_congr k, grad_zero, h.off hz hl g,mul_zero,zero_smul,sub_zero]

theorem Try.rest (h : d.Try x) (hz : table.Hole z) (hl : l ∈ d.μ.set)
    {b} (g : d.Blank b l z) (s) :
    d.strike x b s l z = 0 :=
  Prod.ext (of_eventually_nhdsZ g s) (h.amp.rest hz hl g s)

theorem chime_add (h : d.Current p a) (k : d.Current q a')
    (hz : table.Hole z) (hl : l ∈ d.μ.set) (b s) :
    d.chime (a+a') b s l z = d.chime a b s l z + d.chime a' b s l z := by
  simp only [chime,Pi.add_apply,gradTS_add ((h.ribbon hl b s).holAt table.cozy hz)
    ((k.ribbon hl b s).holAt table.cozy hz), mul_add,add_smul]
  exact add_sub_add_comm ..

theorem sum_sub :
    d.sumUp (a-a') z = d.sumUp a z - d.sumUp a' z := by
  unfold sumUp
  rw [← integralZ_sub]
  refine integralZ_congr fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => sub_add_sub_comm ..

theorem sum_moves {m : Motion}
    (i : ∀ l ∈ d.μ.set, ∀ b s, a b s l (m.act z) = m.l * a b s l z) :
    d.sumUp a (m.act z) = m.l * d.sumUp a z := by
  unfold sumUp
  rw [← integralZ_const_mul]
  refine integralZ_congr fun l h => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ =>
    (congrArg₂ (·+·) (i l h b _) (i l h b _)).trans (mul_add ..).symm

local macro "by_fees" v:term:max : tactic =>
  `(tactic| rarith [fee_pos, $v:term |>.fee_le, $v:term |>.room])

namespace Ready
variable (v : d.Ready)
include v

theorem r_one : 1 ≤ d.r := by rarith [fee_pos,v.fee_le]
theorem width : Aurora.width ≤ d.r := by rarith [fee_pos,v.fee_le,fee_width]
theorem cost : (table.grid true .short).cost ≤ d.r := v.width

theorem sums [d.μ.Finite] (h : ∀ b s, Fringe d.bank p (Function.uncurry (a b s))) :
    Fringe plate (p-d.r) (d.sumUp a) := by
  let f (z : TS K × I) (b : Bool) := a b false z.2 z.1 + a b true z.2 z.1
  have g : Fringe (plate.prod d.tags) p (fun z => ∑ b, f z b) :=
    Fringe.sum fun b _ => ((h b false).add (h b true)).comp (.pair .right .left)
  exact (g.integral v.count).mono (by rarith)

theorem wave_at (hl : l ∈ d.μ.set) (b) :
    Fringe plate (-2*d.r) (d.phase b l) :=
  (v.wave b).comp (.pair (.const hl) .id)

theorem tones (h : d.Current p a) (b s) :
    Fringe d.bank (p-3*d.r) (Function.uncurry (d.chime a b s)) :=
  (((h.fringe b s).grad_right table.cozy).mono (by rarith [v.cost,v.r_one])).sub
    ((((Fringe.const (price_quarter s)).mul (h.fringe b (!s))).smul
      ((v.wave b).grad_right table.cozy)).mono (by rarith [v.cost]))

section
variable (h : d.Try x)
include h

theorem jets : Fringe plate (85*d.B) (d.jet x) :=
  (v.metric.mono (by by_fees v)).pair
    ((h.ribbon.grad table.cozy).mono (by rarith [v.cost,v.room,v.r_one]))

theorem strikes (b s) :
    Fringe d.bank (96*d.B) (Function.uncurry (d.strike x b s)) :=
  ((v.geometry b s).mono (by by_fees v)).pair ((v.tones h.amp b s).mono (by by_fees v))

theorem target : Fringe table.deep 0 x.target :=
  h.target.toFringe.mono (by by_fees v)

theorem domain : Fringe plate fee (d.jet x) :=
  (v.jets h).mono (by by_fees v)

theorem field : Field d.bank Prod.snd (fun _ => x.target) :=
  ⟨.right,(v.target h).right⟩

theorem regular (hz : table.Hole z) :
    HolAt (eval z x.target) (d.jet x z) :=
  hol_eval hz (v.target h) ((v.domain h).price hz)

variable {m : Motion}

theorem slide (t : Pair m z) :
    Matches m (d.jet x z) (d.jet x (m.act z)) :=
  ⟨v.even t,t.grad h.ribbon⟩

theorem chord (t : Pair m z) (hl : l ∈ d.μ.set) (b s) :
    Matches m (d.strike x b s l z) (d.strike x b s l (m.act z)) :=
  ⟨v.even_geom b s _ hl t, (t.grad (h.amp.ribbon hl b s)).sub
    (t.rate (v.wave_at hl b)
      (fun _ i j => (v.even_phase b _ hl ⟨t.axis,i,j⟩).trans (one_mul _).symm)
      (by rw [h.amp.action t hl,mul_left_comm]))⟩

theorem moves (t : Pair m z) (hl : l ∈ d.μ.set) (b s) :
    d.leg x b s l (m.act z) = m.l * d.leg x b s l z ∧
    d.cross x b s l (m.act z) = m.l * d.cross x b s l z :=
  t.along (h.target.law t.axis) (v.slide h t) (v.chord h t hl b s)
    ((v.domain h).price t.first) ((v.domain h).price t.second)

theorem waves : d.Current (95*d.B) (d.leg x) where
  fringe b s := ((v.field h).single (v.domain h).right (v.strikes h b s)).mono (by by_fees v)
  action t k b s := (v.moves h t k b s).1
  off hz hl g s := by
    rw [leg,h.rest hz hl g,solo]
    exact difZ_dir_zero ..

theorem crosses (b s) :
    Fringe d.bank (190*d.B) (Function.uncurry (d.cross x b s)) :=
  ((v.field h).double (v.domain h).right (v.strikes h b s)).mono (by by_fees v)

variable [d.μ.Finite]

theorem extras : Ribbon plate ward.axes (180*d.B) (d.sumUp (d.cross x)) :=
  ⟨(v.sums (v.crosses h)).mono (by by_fees v),
    fun r _ i j => sum_moves fun _ hl b s => (v.moves h ⟨r,i,j⟩ hl b s).2⟩

theorem means : Ribbon plate ward.axes 0 (d.mean x) :=
  let f : Field plate id (fun _ => x.target) := ⟨.id,(v.target h).right⟩
  let a : Ribbon plate ward.axes 0 (d.soft x) :=
    ⟨f.total (v.domain h), fun r z i j =>
      let t : Pair _ z := ⟨r,i,j⟩
      t.eval_go (h.target.law r) (v.slide h t) ((v.domain h).price i) ((v.domain h).price j)⟩
  a.add ((v.extras h).mono (by by_fees v))

theorem coarse (hz : table.Hole z)
    (u : Price (180*d.B) (d.mean x z)) : Price (180*d.B) (d.soft x z) := by
  rw [mean,Pi.add_apply] at u
  simpa only [add_sub_cancel_right] using u.sub ((v.extras h).price hz)

end

/-- No edits. -/
theorem start [d.μ.Finite] : d.Score 0 0 := by
  refine ⟨.zero, ?_, ?_⟩
  · intro z hz
    rw [mean, Pi.add_apply]
    refine Price.add ?_ (((v.extras .zero).price hz).mono (by by_fees v))
    have j : Price (90*d.B) (d.jet 0 z - 0) := by
      change Price _ ((d.change z,gradTS 0 z)-0)
      rw [sub_zero,grad_zero]
      exact (v.metric.price hz).pair .zero
    have g := (fringe_eval (H := 0) hz .zero).near cozy
      (show Price fee (0 : J) from .zero) (by change fee < _; by_fees v) j
    rw [eval_zero hz,sub_zero] at g
    exact g.mono (by change _ ≤ _ + (0-fee); by_fees v)
  · intro z l hz hl b s
    have i : Price (98*d.B) (d.strike 0 b s l z) := by
      change Price _ (d.geom _ _ _ _, gradTS 0 z - (quarter s * 0) • _)
      rw [grad_zero,mul_zero,zero_smul,sub_zero]
      exact ((v.geometry b s).price (show (l,z) ∈ d.bank.s from ⟨hl,hz⟩)).pair .zero
    exact (solo_price hz (v.target .zero) ((v.domain .zero).price hz) i).mono
      (by by_fees v)

/-! ### Correction -/
end Ready

def retune (d : Front I) (x : Trial I) : Parts I K :=
  fun b s l z => quarter (!s) * (d.note l * d.leg x b (!s) l z)

theorem retune_cancel (d : Front I) (x : Trial I) (b s l z) :
    quarter s * d.retune x b (!s) l z = d.note l * d.leg x b s l z := by
  cases s <;> simp [retune,quarter]

def tweak (x : Trial I) (z : TS K) : J := (0,gradTS x.gen z)
def bump (d : Front I) (x : Trial I) : Parts I J :=
  fun b s l z => (0,d.chime x.amp b s l z)

/-- Increment to a trial. -/
structure Change (d : Front I) (n : ℝ) (x y : Trial I) : Prop where
  gen : Ribbon table.flat ward.axes (87*d.B+n) y.gen
  target : Anthem table ward (87*d.B+n) y.target
  answer {z : TS K} (hz : table.Hole z) : slope z y.target (tweak y z) = -d.mean x z
  retune : y.amp = d.retune x

namespace Ready
variable {n : ℝ} (v : d.Ready) (h : d.Score n x)
include v h

theorem change [d.μ.Finite] : ∃ y, d.Change n x y := by
  have a := (v.means h.toTry).reprice (fun _ => h.low)
  obtain ⟨G,F,b,c,r⟩ := solve (Ribbon.zero.sub a)
  have l : 87*d.B+n ≤ 88*d.B+n - Basis.loss := by rarith [v.loss,v.room,v.r_one]
  exact ⟨(G,F,_), b.mono l, c.mono l, fun hz => (r _ hz).trans (zero_sub _), rfl⟩

variable {y : Trial I} (k : d.Change n x y)
include k

theorem amps : d.Current ((9/10)*d.r+(97*d.B+n)) y.amp := by
  rw [k.retune]
  have g := v.waves h.toTry
  refine ⟨fun b s => ?_,?_,?_⟩
  · exact ((Fringe.const (price_quarter (!s))).mul (v.rate.left.mul
      ((g.fringe b (!s)).reprice (fun _ i => h.hard i.2 i.1 ..)))).mono (zero_add _).ge
  · intro m l z t hl b s
    rw [retune,retune,g.action t hl,mul_left_comm _ m.l,mul_left_comm _ m.l]
  · intro l b z hz hl bg s
    rw [retune,g.off hz hl bg,mul_zero,mul_zero]

variable (pos : 0 ≤ n)
include pos

theorem again : d.Try y :=
  ⟨k.gen.mono (by rarith [pos]),k.target.mono (by rarith [pos]),
    (v.amps h k).mono (by rarith [pos,v.r_one])⟩

theorem jet_add (hz : table.Hole z) :
    d.jet (x+y) z = d.jet x z + tweak y z :=
  Prod.ext (add_zero _).symm (gradTS_add (h.ribbon.holAt table.cozy hz)
    ((v.again h k pos).ribbon.holAt table.cozy hz))

theorem strike_add (hz : table.Hole z) (hl : l ∈ d.μ.set) (b s) :
    d.strike (x+y) b s l z = d.strike x b s l z + d.bump y b s l z :=
  Prod.ext (add_zero _).symm (chime_add h.amp (v.again h k pos).amp hz hl b s)

/-- Taylor estimate for this step. Works with or without wave directions. -/
theorem gain (hz : table.Hole z) {u w : J} (a : Price (85*d.B) u) (b : Price (85*d.B+n) w) :
    Price (160*d.B+n)
      (scan z ((x+y).target, d.jet (x+y) z, u+w) - scan z (x.target, d.jet x z,u) -
        (-d.mean x z,solo z 0 0 w,0)) := by
  rw [v.jet_add h k pos hz, ← k.answer hz]
  refine (taylor hz (by by_fees v) (by rarith [pos])
    (x := (x.target, d.jet x z,u)) (y := (y.target,tweak y z,w))
    ⟨h.target.toFringe.mono (by by_fees v), (v.jets h.toTry).price hz, a⟩
    ⟨k.target.toFringe.mono (by by_fees v),?_,b⟩).mono (by by_fees v)
  exact Price.zero.pair
    ((((k.gen.toFringe.restrict (table.short_flat (m := true))).grad table.cozy).price hz).mono
      (by rarith [v.cost,v.room,v.r_one]))

theorem high_gain (hz : table.Hole z) (hl : l ∈ d.μ.set) (b s) :
    Price (160*d.B+n)
      (d.leg (x+y) b s l z - d.leg x b s l z - solo z 0 0 (d.bump y b s l z)) ∧
    Price (160*d.B+n) (d.cross (x+y) b s l z - d.cross x b s l z) := by
  have i : (l,z) ∈ d.bank.s := ⟨hl,hz⟩
  have j := ((v.strikes h.toTry b s).price i).mono (q := 85*d.B) (by by_fees v)
  have m : Price (85*d.B+n) (d.bump y b s l z) :=
    Price.zero.pair (((v.tones (v.amps h k) b s).price i).mono (by by_fees v))
  have e := (v.gain h k pos hz (u := d.strike x b s l z) j m).snd
  rw [← v.strike_add h k pos hz hl] at e
  refine ⟨e.fst,?_⟩
  rw [← sub_zero (d.cross (x+y) .. - _)]
  exact e.snd

theorem low_gain [d.μ.Finite] (hz : table.Hole z) :
    Price (88*d.B+(n+1)) (d.mean (x+y) z) := by
  have w : Price (88*d.B+(n+1)) (d.soft (x+y) z - d.soft x z - -d.mean x z) :=
    (v.gain h k pos hz (u := 0) (w := 0) .zero .zero).fst.mono (by by_fees v)
  rw [mean,Pi.add_apply,sub_neg_eq_add,← add_assoc _ (d.soft x z),sub_add_cancel] at w
  have r : ∀ b s, Fringe d.bank (160*d.B+n)
      (Function.uncurry ((d.cross (x+y) - d.cross x) b s)) :=
    fun b s => ((v.crosses (h.add (v.again h k pos)) b s).sub
      (v.crosses h.toTry b s)).reprice (fun _ i => (v.high_gain h k pos i.2 i.1 b s).2)
  have i := ((v.sums r).price hz).mono (q := 88*d.B+(n+1)) (by by_fees v)
  rw [sum_sub] at i
  have j := w.add i
  rw [add_assoc,add_sub_cancel] at j
  exact j

/-- At normalized momentum, use the optical kick estimate on the
support. -/
theorem leg_west (hz : table.Hole z) (west : z.2.2 0 = -1)
    (hl : l ∈ d.μ.set) (b s) :
    Price (97*d.B+(n+1)) (d.leg (x+y) b s l z) := by
  by_cases g : d.Blank b l z
  · rw [(v.waves (h.add (v.again h k pos))).off hz hl g s]
    exact .zero
  have i : (l,z) ∈ d.bank.s := ⟨hl,hz⟩
  let u := d.leg x b s l z
  let a : J := (0,gradTS (y.amp b s l) z)
  let w : J := (0,gradTS (d.phase b l) z)
  have r : d.bump y b s l z = a - (d.note l * u) • w := by
    have t : quarter s * y.amp b (!s) l z = d.note l * u :=
      k.retune.symm ▸ retune_cancel d x b s l z
    rw [bump,chime,t]
    exact Prod.ext (by change 0 = 0-_ • (0 : Sq 4 K); rw [smul_zero,sub_zero]) rfl
  have hol := hol_eval hz (H := 0) .zero (j := 0) .zero
  have e : Price (97*d.B+(n+1))
      (d.leg (x+y) b s l z - u - (solo z 0 0 a -
        d.note l * u * difZ (d.phase b l) z (wind z))) := by
    have f := (v.high_gain h k pos hz hl b s).1
    rw [r,solo,hol.difZ_dir_sub,hol.difZ_dir_smul] at f
    rw [← ride hz ((v.wave_at hl b).holAt table.cozy hz)]
    exact f.mono (by by_fees v)
  have av : Price (97*d.B+(n+1)) (solo z 0 0 a) :=
    (solo_price hz (H := 0) .zero (j := 0) .zero (Price.zero.pair
      ((((v.amps h k).fringe b s).grad_right table.cozy).price i))).mono
        (by change _ ≤ _-Aurora.width-fee; rarith [fee_width,v.fee_le,fee_pos])
  have j := (h.hard hz hl b s).mul (v.kick hl hz west g)
  convert (e.add av).sub (j.mono (by rarith)) using 1
  unfold u
  karith

/-- Both residuals gain simultaneously. -/
theorem advance [d.μ.Finite] : d.Score (n+1) (x+y) := by
  have c := h.add (v.again h k pos)
  refine ⟨c, v.low_gain h k pos, ?_⟩
  intro z l hz hl b s
  have hw := hz.west key.aperture
  have a := v.leg_west h k pos hw (west_eq hz.crown.west.ne) hl b s
  have p := neg_pos.mpr hz.crown.west
  have t := hz.crown.unit.price.neg.mul a
  have e : d.leg (x+y) b s l z.west = _ :=
    ((v.waves c).ribbon hl b s).lofted hz (inv_pos.mpr p) hw
  rwa [e,smul_eq_mul,mul_inv_cancel_left₀ p.ne',zero_add] at t

omit h k pos in
theorem score [d.μ.Finite] (m : ℕ) :
    ∃ x, d.Score m x := by
  induction m with
  | zero =>
    rw [Nat.cast_zero]
    exact ⟨_,v.start⟩
  | succ m ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨_,k⟩ := v.change h
    rw [Nat.cast_succ]
    exact ⟨_,v.advance h k (Nat.cast_nonneg _)⟩

end Ready
end Front

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ray
