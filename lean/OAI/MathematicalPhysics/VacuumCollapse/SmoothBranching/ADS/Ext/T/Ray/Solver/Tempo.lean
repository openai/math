module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver.Well
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frequency map on the oscillator disk

Exact decomposition of the model differential, and frequency estimates.
We also get clearance: the exact radial action at a near resonance with
small gap would have rational shadow. Instead it has a prescribed
irrational shadow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KRing KArith
open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
variable [Label]
variable [TransferTheory] [FilterTheory]
open Set Function
variable [ActionTheory]

section
open scoped ZoomCalc.FPrice ZoomCalc.ZMove
abbrev Dot := K × D
abbrev diskExp := 10*α

structure Zone (a : Dot) : Prop where
  near : Price (60*α) (a.1-1)
  dot : Price (-(13*α)) a.2

theorem spin_sq (t v) : sqSize (spin t v) = sqSize v := by
  unfold spin sqSize; dsimp only
  kring [K.sin_sq_add_cos_sq t]

theorem price_spin {u v} (h : Price u v) (t) : Price u (spin t v) := by
  unfold spin
  fprice [h.fst,h.snd]

namespace Zone

variable {a : Dot} (h : Zone a)
include h

theorem rotate (t) : Zone (a.1,spin t a.2) := ⟨h.near,price_spin h.dot t⟩
theorem trim : Trim a.1 := h.near.high (by linarith [ap])
theorem pitch : a.1 ∈ pitch := h.trim.pitch
theorem row : Row a.2.1 := h.dot.fst.mono (by linarith [ap])

theorem price : Price (-fee) a := by
  unfold fee
  rw [← Prod.eta a]
  exact .pair (by zprice [h.near,ap]) (h.dot.mono (by linarith [ap]))
end Zone

def offset (i : K) := coeff (C i)*i
def energy (a : Dot) := τ^2 * (floorVal a.1 + sqSize a.2/2)
def tilt (a : Dot) := root (energy a)
def densityAvg := uncurry rotor.densityMean
def L := uncurry rotor.moment
def M := uncurry rotor.momentJ
def coeffJ (a : Dot) := offset a.1 - τ^2 * M a / densityAvg a
def clockRate (a : Dot) := m.c * m.S / (1+2*tilt a)
def axial (a : Dot) := clockRate a * coeffJ a
def radialRate (a : Dot) := clockRate a * τ^2 / (s.q*densityAvg a)
def tone (a : Dot) := triple
  (m.c * m.S * energy a / (1+tilt a) - axial a*a.1 - radialRate a*s.q*L a)
  (axial a) (radialRate a)

variable {i y : K}

theorem offset_w (p : i ∈ pitch) : Warm (offset i) :=
  (coeffW (Cr p)).mul (pitch_w p)

theorem floor_dif (p : i ∈ pitch) : HasDifZ floorVal i 1 (offset i / τ^2) :=
  (U_dif HasDifZ.id ((Cfair p).holAt.hasDifZ _) (Cr p)).congr_value
    (by rw [Cv p]; unfold offset; kring)

theorem trim_disc (p : Trim i) {v} (l : 40*α ≤ v) {x} (k : x ∈ disc v i) : Trim x :=
  ((mem_disc.mp k).mono l).sub_trans p

theorem Xj_eq (p : Trim i) (h : Row y) :
    τ^2 * (y * rotor.Xj i y) = density (i,y) * ((coeff (C i) - coeff (X (i,y)))*i) := by
  have k : HasDifZ (fun t => rotor.X t y) i 1 (rotor.Xj i y) := by
    obtain ⟨d,k⟩ : ∃ d, HasDifZ (fun t => rotor.X t y) i 1 d :=
      ⟨_, (HasDifZ.id.pair (.const y)).comp (g:=uncurry rotor.X) (action.X.holAt trivial)⟩
    rwa [Rotor.Xj,k.difZ]
  have l := k.congr (g:=fun t => X (t,y)) (Filter.mem_of_superset (disc_mem_nhdsZ _)
    (fun _ d => rotor_X (trim_disc p le_rfl d) h))
  have r := Xr p.pitch h.osc
  have u := U_dif HasDifZ.id l r
  have e := u.uniq (((floor_dif p.pitch).add (.const (y^2/2))).congr
    (Filter.mem_of_superset (disc_mem_nhdsZ _) (fun t d => by
      have g := (trim_disc p le_rfl d).pitch
      have a := Y_sq g (Xr g h.osc)
      rw [YX g h.osc] at a
      change floorVal t + _ = _
      kring [a])))
  have d := Y'_eq p.pitch r
  rw [YX p.pitch h.osc] at d
  unfold offset at e
  simp only [density]
  kring [e,d,(Y'_pos p.pitch r).ne',τp.ne']

theorem coeff_price_sub {x y} (h : x ∈ radial) (k : y ∈ radial) :
    Price (130*α) (coeff x - coeff y) := by
  have a := Rw h
  have b := Rw k
  rw [show coeff x - coeff y =
    m.a*τ^2*(y-x)*(m.R x+m.R y)/(m.R x*m.R y)^2 by
      have e : τ^2*(y-x) = m.R y - m.R x := by unfold Model.R τ s; kring
      unfold coeff; kring [a.nz,b.nz,e]]
  change Price (-(70*α)) (_ : K) at h k
  fprice [h,k,a.unit,b.unit,aw.unit,τval]

theorem orbitLift (v) : Lifts (fun t => spin (circle*t) v) :=
  spin_lifts.comp (.pair ((LiftsOn.const _).mul .id) (.const v)) (fun _ _ => trivial)

theorem unit_price {f : K → K} (l : Lifts f) {u} (h : ∀ t, Price u (f t)) :
    Price u (integralZ unitZ f) :=
  (price_integralZ_finite (p:=0) (by rw [unitZ_mass]; exact .one)
    (l.restrict _) (fun t _ => h t)).mono (by simp)

namespace Zone

variable {a : Dot} (h : Zone a)
include h

theorem Xj_price : Price (117*α) (τ^2 * (a.2.1*rotor.Xj a.1 a.2.1)) := by
  rw [Xj_eq h.trim h.row]
  obtain ⟨-,b,-⟩ := X_est h.pitch h.row.osc (by linarith [ap]) h.dot.fst
  fprice [b,h.trim.w.unit,coeff_price_sub (Cr h.pitch) (Xr h.pitch h.row.osc)]

theorem M_price : Price (117*α) (τ^2 * M a) := by
  unfold M uncurry Rotor.momentJ mean
  rw [← integralZ_const_mul]
  have j := (action.prices (v:=fee) le_rfl).Xj.lifts.comp
    (.pair (.const a.1) (orbitLift a.2).fst)
    (fun t _ => show Price _ _ from
      .pair h.price.fst (h.rotate (circle*t)).price.snd.fst)
  simp only [uncurry] at j
  exact unit_price ((LiftsOn.const _).mul ((orbitLift a.2).fst.mul j))
    (fun t => (h.rotate (circle*t)).Xj_price)

theorem mass_price : Price (-(39*α)) (a.2.1 * rotor.X a.1 a.2.1) := by
  rw [rotor_X h.trim h.row]
  obtain ⟨b,-⟩ := X_est h.pitch h.row.osc (by linarith [ap]) h.dot.fst
  fprice [h.dot.fst,b]

theorem L_price : Price (-(39*α)) (L a) := by
  have j := action.X.lifts.comp (.pair (.const a.1) (orbitLift a.2).fst)
    (fun _ _ => trivial)
  simp only [uncurry] at j
  exact unit_price ((orbitLift a.2).fst.mul j)
    (fun t => (h.rotate (circle*t)).mass_price)

theorem avg : 0 < densityAvg a ∧ Price (-(18*α)) (densityAvg a) ∧
    Low (18*α) (densityAvg a) := by
  have d : margin⁻¹ ≤ densityAvg a ∧ densityAvg a ≤ margin := action.densityMean_bounds ..
  zprice +sign [d,margin_val,margin_pos]

theorem coeffJ_w : Warm (coeffJ a) := by
  rw [coeffJ,sub_eq_add_neg]
  refine (offset_w h.pitch).add_small ?_
  zprice [h.M_price,h.avg.2.2,ap]

theorem energy_price : Price 0 (energy a) := by
  have l := Wprice (Cr h.pitch) (Clim h.pitch).price le_rfl
  unfold energy floorVal U sqSize
  zprice [l,τval,h.trim.w.unit,(coeffW (Cr h.pitch)).unit,h.dot.fst,h.dot.snd,ap]

theorem radical : Warm (rad (energy a)) := by
  refine Warm.one.add_small ?_
  zprice [gval,h.energy_price,regime]

theorem plus : Warm (1+tilt a) := root_warm h.radical

theorem ramp : Warm (1+2*tilt a) := by
  rw [show 1+2*tilt a = (rad (energy a)).sqrt by unfold tilt root; kring]
  exact h.radical.sqrt

theorem clock_w : Warm (clockRate a) := (cw.mul sw).div h.ramp
theorem tone_axial : Warm (tone a 1) := h.clock_w.mul h.coeffJ_w

theorem tone_radial : 0 < tone a 2 ∧ Price (182*α) (tone a 2) ∧ Low (218*α) (tone a 2) := by
  simp only [tone,triple_2,radialRate]
  zprice +sign [h.clock_w.unit,h.clock_w.pos,τval,qw.pos,qw.unit,h.avg]

theorem tone_rest : Price 0 (tone a 0) := by
  have k : Price (182*α) (radialRate a) := h.tone_radial.2.1
  have b : Warm (axial a) := h.tone_axial
  rw [tone,triple_0]
  fprice [k,b.unit,h.plus.unit,h.L_price,h.energy_price,h.trim.w.unit,
    cw.unit,sw.unit,qw.unit] with [ap]

theorem energy_spin (t) : energy (a.1, spin t a.2) = energy a := by simp [energy,spin_sq]

theorem tone_spin (t) : tone (a.1, spin t a.2) = tone a := by
  simp only [tone,axial,radialRate,clockRate,tilt,h.energy_spin,coeffJ,
    densityAvg,L,M,uncurry,action.densityMean_spin,action.moment_spin,action.momentJ_spin]

end Zone

/-! ## Fees and saturation -/

theorem prices : rotor.PricesAt s fee := action.prices le_rfl

def rangeZ := {a | Zone a}

theorem tone_lift : LiftsOn tone rangeZ := by
  have d : rangeZ ⊆ {x | Price (-fee) x} := fun _ => Zone.price
  have c : LiftsOn (fun a => C a.1) rangeZ :=
    centered.1.comp (.fst .id) (fun _ => Zone.pitch)
  have μ := well_lift.1.comp (.pair (.fst .id) c)
    (fun _ h => ⟨Zone.pitch h,Cr (Zone.pitch h)⟩)
  simp only [uncurry] at μ
  have u : LiftsOn energy rangeZ :=
    (LiftsOn.const (τ^2)).mul (μ.add (by unfold sqSize; zmove))
  have o : LiftsOn (fun a => offset a.1) rangeZ := by
    unfold offset coeff Model.R; zmove [c]
    exact fun _ h => pow_ne_zero _ (Rw (Cr (Zone.pitch h))).nz
  have t : LiftsOn tilt rangeZ := by unfold tilt root rad; zmove [u]
  have b : LiftsOn densityAvg rangeZ := prices.densityMean.lifts.mono d
  have k : LiftsOn M rangeZ := prices.momentJ.lifts.mono d
  have cj : LiftsOn coeffJ rangeZ := o.sub (((LiftsOn.const _).mul k).div b
    (fun _ h => (Zone.avg h).1.ne'))
  have g : LiftsOn clockRate rangeZ := (LiftsOn.const _).div
    ((LiftsOn.const _).add ((LiftsOn.const _).mul t)) (fun _ h => (Zone.ramp h).nz)
  have r : LiftsOn radialRate rangeZ := (g.mul (.const _)).div ((LiftsOn.const _).mul b)
    (fun _ h => mul_ne_zero qw.nz (Zone.avg h).1.ne')
  have j : LiftsOn axial rangeZ := g.mul cj
  have l : LiftsOn L rangeZ := prices.moment.lifts.mono d
  apply LiftsOn.pi; intro i
  fin_cases i <;> simp [tone]
  · exact ((((LiftsOn.const _).mul u).div ((LiftsOn.const _).add t)
      (fun _ h => (Zone.plus h).nz)).sub (j.mul (.fst .id))).sub
        ((r.mul (.const _)).mul l)
  · exact j
  · exact r

theorem fair_of_written {A B R S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [PriceGroup A]
    [Prices B] [Arcs B] [Reps A R] [Reps B S] {f : A → B} {U : Set A}
    (w : Written f U (loose fee)) {x} (d : disc (loose fee) x ⊆ U) :
    FairZ (loose fee) x f :=
  ⟨mul_nonneg (by norm_num) fee_pos.le,w.hol _ (d mem_disc_self),fun _ k => w.paid _ (d k)⟩

theorem tone_fair {a} (h : Zone a) : FairZ (10^60*α) a tone := by
  have d : disc (loose fee) a ⊆ {x | Price (-fee) x} := by
    intro y k; rw [mem_ofPred]
    exact (sub_add_cancel y a) ▸ (((mem_disc.mp k).price.mono (by
      unfold loose; linarith [fee_pos])).add h.price)
  have i := FairZ.id fee_pos.le h.price
  have c := i.fst.thenZ (Cfair h.pitch)
  have μ := (i.fst.zipZ c).thenZ (well_fair h.pitch (Cr h.pitch)).1
  simp only [uncurry] at μ
  have o := (c.thenZ (coeff_fair (Cr h.pitch))).mul i.fst
  have τv : FairZ 0 a (fun _ => τ^2) := .const₀ (by zprice [τval,ap])
  have two : FairZ 0 a (fun _ => (2:K)) := .const₀ Warm.two.unit.price
  have u : FairZ (10^30*α) a energy := by
    unfold energy floorVal sqSize
    exact (τv.mul (μ.plus (((i.snd.fst.pow 2).plus (i.snd.snd.pow 2)).div two
      Warm.two.unit.low))).mono (by unfold fee; push_cast; linarith [ap])
  have t : FairZ (10^32*α) a tilt := by
    unfold tilt root rad
    have g := (FairZ.const₀ (show Price 0 gain by zprice [gval,regime])).mul u
    exact ((((FairZ.one.plus ((FairZ.const₀ (.ofNat 4)).mul g)).sqrt
      h.radical.unit.low).minus .one).div two Warm.two.unit.low).mono (by linarith [ap])
  have b : FairZ (loose fee) a densityAvg := fair_of_written prices.densityMean d
  have k : FairZ (loose fee) a M := fair_of_written prices.momentJ d
  have l : FairZ (loose fee) a L := fair_of_written prices.moment d
  have cj : FairZ (10^52*α) a coeffJ := by
    unfold coeffJ offset
    exact (o.minus ((τv.mul k).div b h.avg.2.2)).mono (by unfold loose fee; linarith [ap])
  have cs : FairZ 0 a (fun _ => m.c*m.S) := .const₀ (cw.mul sw).unit.price
  have q : FairZ 0 a (fun _ => s.q) := .const₀ qw.unit.price
  have g : FairZ (10^34*α) a clockRate :=
    (cs.div (FairZ.one.plus (two.mul t)) h.ramp.unit.low).mono (by linarith [ap])
  have ll : Low (18*α) (s.q*densityAvg a) := by zprice [qw.unit,h.avg.2.2]
  have r : FairZ (10^54*α) a radialRate :=
    ((g.mul τv).div (q.mul b) ll).mono (by unfold loose fee; linarith [ap])
  have j : FairZ (10^54*α) a axial := (g.mul cj).mono (by linarith [ap])
  apply FairZ.pi'; intro n
  fin_cases n <;> simp [tone]
  · exact ((((cs.mul u).div (FairZ.one.plus t) h.plus.unit.low).minus (j.mul i.fst)).minus
      ((r.mul q).mul l)).mono (by unfold loose fee; linarith [ap])
  · exact j.mono (by linarith [ap])
  · exact r.mono (by linarith [ap])

def limitDot (a : Dot) : Dot :=
  (pin (60*α) a.1, sat (-(13*α)) a.2.1, sat (-(13*α)) a.2.2)

def tempo (a : Dot) := tone (limitDot a)

theorem limit_zone (a) : Zone (limitDot a) :=
  ⟨pin_price ..,.pair (sat_price ..) (sat_price ..)⟩

theorem tempo_range (a) : s.t ≤ tempo a 1 ∧ tempo a 1 ≤ s.t⁻¹ ∧
    s.t ^ 220 ≤ tempo a 2 := by
  unfold tempo
  have h := limit_zone a
  zprice +sign [h.tone_axial.pos,h.tone_axial.unit,h.tone_radial,tp,tval,ap]

theorem tempo_lift : Lifts tempo :=
  tone_lift.comp (f:=limitDot) (.pair ((pin_lift _).comp (.fst .id) (fun _ _ => trivial))
    (.pair ((sat_lift _).comp (.fst (.snd .id)) (fun _ _ => trivial))
      ((sat_lift _).comp (.snd (.snd .id)) (fun _ _ => trivial))))
    (fun a _ => limit_zone a)

theorem tempo_fair (a) : FairZ (10^62*α) a tempo := by
  have b (x) : FairZ (60*α) x (sat (-(13*α))) :=
    sat_fair _ (by linarith [ap]) (by linarith [ap])
  have k : FairZ (60*α) a limitDot :=
    ((pin_fair (by linarith [ap]) a.1).pull (z:=a) (.fst .id)
      (fun _ d => (mem_disc.mp d).fst)).pair
      (((b _).pull (z:=a) (.fst (.snd .id)) (fun _ d => (mem_disc.mp d).snd.fst)).pair
        ((b _).pull (.snd (.snd .id)) (fun _ d => (mem_disc.mp d).snd.snd)))
  exact (k.thenZ (tone_fair (limit_zone _))).mono (by linarith [ap])

/-! ## The working disk -/

def point := rotor.point s
def I := rotor.I s
def dot (z : E) : Dot := (j z,point z)
def freq (z : E) := tone (dot z)

def sheet (a b c : E → K) : Sheet := ⟨rotor,tempo,a,b,c⟩

structure Disk (z : E) : Prop where
  strip : z ∈ Ray.strip
  near : Price (80*α) (dlt z)
  pt : Price (-diskExp) (point z)

theorem I_eq (z) : I z = P z * s.q * L (dot z) := rfl
theorem Xpoint (z) : rotor.X (j z) (point z).1 = pos z := action.XY ..
theorem kpoint (z) : s.k z = (point z).2 := rfl

variable {z : E}
namespace Disk

variable (h : Disk z)
include h

theorem Ppos : 0 < P z := h.strip.1
theorem Pval : ExactPrice 0 (P z) := h.strip.2

theorem zone : Zone (dot z) :=
  ⟨h.near.mono (by linarith [ap]), h.pt.mono (by unfold diskExp; linarith [ap])⟩
theorem trim : Trim (j z) := h.zone.trim
theorem pitch : j z ∈ pitch := h.trim.pitch
theorem jw : Warm (j z) := h.trim.w
theorem row : Row (point z).1 := h.zone.row

theorem pos_eq : pos z = X (j z,(point z).1) := (Xpoint z).symm.trans (rotor_X h.trim h.row)

theorem pos_price : Price (-(20*α)) (pos z) := by
  have b := (X_est h.pitch h.row.osc (by unfold diskExp; linarith [ap]) h.pt.fst).1
  rw [h.pos_eq]
  exact b.mono (by unfold diskExp; linarith)

theorem kprice : Price (-(10*α)) (s.k z) := h.pt.snd

theorem here : Here z := by
  have l : High 0 (m.h*j z) := by zprice [hval,h.jw.unit,regime]
  have k : High 0 (m.h*(τ*s.k z)) := by zprice [hval,τval,h.kprice,regime]
  exact ⟨h.strip,h.pos_price.mono (by linarith [ap]),l.shadows.limited,k.shadows.limited⟩

theorem table : s.Table 1 z := by
  unfold Rig.Table
  zprice +sign [tval,h.pos_price,h.jw.unit,h.kprice,show ExactPrice (100*α) s.τ from τval,
    show s.t⁻¹ ≤ s.edge from ms.bounds.edge,tp,ap]

theorem Jprice : Price 0 (J z) := by
  have a := h.jw.unit
  unfold j at a
  zprice [a,h.Pval]

theorem tray : z ∈ Ray.tray fee := by
  have bp : Price (-fee) (b z) := by
    have c := h.kprice
    unfold Rig.k at c
    unfold fee; zprice [c,qw.unit,h.Pval,ap]
  refine ⟨h.strip,h.pos_price.mono (by unfold fee; linarith [ap]),price_pi_iff.mpr ?_⟩
  intro i; fin_cases i
  · exact h.Pval.price.mono (by linarith [fee_pos])
  · exact h.Jprice.mono (by linarith [fee_pos])
  · exact bp

theorem Ypos : Y (j z) (pos z) = (point z).1 := by rw [h.pos_eq,YX h.pitch h.row.osc]

theorem energy_eq : m.e z = energy (dot z) := by
  have k := Y_sq h.pitch h.here.xpos
  rw [h.Ypos,U] at k
  rw [e_eq]
  simp only [B,kpoint,vert,energy,dot,sqSize]
  kring [k,τp.ne']

theorem tilt_eq : m.y z = tilt (dot z) := by rw [y_eq,h.energy_eq,tilt]

theorem tempo_spin (t) : tempo (j z, spin t (point z)) = freq z := by
  have k := price_spin h.pt t
  have e : limitDot (j z, spin t (point z)) = (j z, spin t (point z)) := by
    simp only [limitDot]
    rw [pin_id (h.near.high (by linarith [ap] : 60*α < 80*α)),
      sat_id (k.fst.high (by unfold diskExp; linarith [ap] : -(13*α) < -diskExp)),
      sat_id (k.snd.high (by unfold diskExp; linarith [ap] : -(13*α) < -diskExp))]
  rw [tempo,e]
  exact h.zone.tone_spin t

theorem omega_eq (a b c) : (sheet a b c).omega s z = freq z := by
  funext i
  change (∫ᶻ t, tempo (j z, spin (circle*t) (point z)) i ∂unitZ) = freq z i
  simp_rw [h.tempo_spin]
  rw [integralZ_const,unitZ_mass,one_smul]

end Disk

theorem tray_stable (h : z ∈ tray fee) : disc 0 z ⊆ tray fee := by
  intro y d
  have k := mem_disc.mp d
  have p : High 0 (P y-P z) := k.snd.apply 0
  have x : High 0 (pos y-pos z) := k.fst.apply 3
  refine ⟨?_,?_,?_⟩
  · change 0 < P y ∧ ExactPrice 0 (P y)
    zprice +sign [p,h.1.1,h.1.2]
  · zprice [x,h.2.1,fee_pos]
  · have l : High 0 (y.2-z.2) := k.snd
    exact sub_add_cancel y.2 z.2 ▸
      (l.price.mono (by linarith [fee_pos])).add h.2.2

theorem loose_pos : 0 < loose fee := mul_pos (by norm_num) fee_pos

theorem Disk.point_fair (h : Disk z) : FairZ (loose fee) z point :=
  fair_of_written prices.point (fun _ d => tray_stable h.tray (disc_anti loose_pos.le d))

theorem Disk.jfair (h : Disk z) : FairZ 0 z j := by
  have p : FairZ 0 z P :=
    ⟨le_rfl, Hol.id.snd.apply _,fun _ d => (tray_stable h.tray d).1.2.price.mono (by simp)⟩
  have a : FairZ 0 z J := by
    refine ⟨le_rfl, Hol.id.snd.apply _,fun y d => ?_⟩
    have b : High 0 (J y-J z) := (mem_disc.mp d).snd.apply 1
    zprice [b,h.Jprice]
  exact (a.div p h.Pval.low).mono (by simp)

theorem Disk.dot_fair (h : Disk z) : FairZ (loose fee) z dot :=
  (h.jfair.mono loose_pos.le).pair h.point_fair

theorem Disk.freq_fair (h : Disk z) : FairZ (10^70*α) z freq :=
  (h.dot_fair.thenZ (tone_fair h.zone)).mono (by unfold loose fee; linarith [ap])

theorem Disk.stable (h : Disk z) {u} (l : 10^52*α ≤ u) {y} (d : y ∈ disc u z) :
    Disk y := by
  have b := h.dot_fair.high_sub
    (disc_anti (by unfold loose fee; linarith [ap]) d) (mem_disc.mp d)
  refine ⟨(tray_stable h.tray (disc_anti (by linarith [ap]) d)).1,?_,?_⟩
  · exact (b.fst.price.mono (by unfold loose fee; linarith [ap])).sub_trans h.near
  · exact sub_add_cancel (point y) (point z) ▸
      (b.snd.price.mono (by unfold loose fee diskExp; linarith [ap])).add h.pt

/-! ## The model differential -/

def kinDot (a b : Dot) := a.2.1*b.2.1 + a.2.2*b.2.2
def dL (a b : Dot) := b.1 * M a + kinDot a b * densityAvg a

variable {a : E → Dot} {v : E} {b : Dot}

theorem L_dif (l : HasDifZ a z v b) : HasDifZ (fun z => L (a z)) z v (dL (a z) b) := by
  have k := l.comp (g:=L) (action.moment.holAt trivial)
  have h : HasDifZ L (a z) b (dL (a z) b) := action.moment_deriv (a z).1 (a z).2 b.1 b.2
  rwa [h.difZ] at k

theorem energy_dif (l : HasDifZ a z v b) (h : Zone (a z)) :
    HasDifZ (fun z => energy (a z)) z v
      (coeffJ (a z)*b.1 + (τ^2 / densityAvg (a z)) * dL (a z) b) := by
  have c := dif_chain l.fst (floor_dif h.pitch)
  refine ((HasDifZ.const (τ^2)).mul (c.add
    (((l.snd.fst.pow 2).add (l.snd.snd.pow 2)).div (.const 2) two_ne_zero))).congr_value ?_
  unfold coeffJ dL kinDot
  norm_num
  kring [h.avg.1.ne',τp.ne']

theorem Disk.dH (h : Disk z) (v : E) :
    difZ m.H₀ z v = m.h^2 *
      (freq z 0 * P v + freq z 1 * J v + freq z 2 * difZ I z v) := by
  have l := (h.dot_fair.holAt).hasDifZ v
  have d := (energy_dif l h.zone).congr (g:=m.e)
    (Filter.mem_of_superset (disc_mem_nhdsZ _)
      (fun _ k => (h.stable le_rfl k).energy_eq.symm))
  have dj : (difZ dot z v).1 = (J v - (dot z).1 * P v) / P z :=
    l.fst.uniq (h.here.dj v)
  have di := (((dP z v).mul (.const s.q)).mul (L_dif l)).difZ
  rw [show (fun y => P y * s.q * L (dot y)) = I from rfl] at di
  rw [h.here.dH v d,di]
  simp only [freq,tone,triple_0,triple_1,triple_2]
  have k := h.here.ypoly
  unfold gain at k
  unfold head axial radialRate clockRate gain
  rw [← h.tilt_eq, ← h.energy_eq,dj]
  kring [k,h.here.yplus.nz,qw.nz,h.Ppos.ne']

end

/-! ## Integration and shadows -/

def area (f : K → K) (a b : K) := integralZ (boxZ a b) f

variable {f : K → K}

theorem area_lift (h : Lifts f) (a) : Lifts (area f a) :=
  liftsOn_boxZ (f:=fun _ => f) (.const a) .id (h.comp (.snd .id) (fun _ _ => trivial))

theorem area_dif (h : Lifts f) (a b) : HasDifZ (area f a) b 1 (f b) :=
  hasDifZ_primitive h (subset_univ _) .univ

theorem area_sub (h : Lifts f) (x a b) : area f x b - area f x a = area f a b :=
  (integralZ_eq_sub ((area_lift h x).restrict _) (h.restrict _) (fun _ _ => area_dif h x _)).symm

theorem area_zero (h : Lifts f) (a) : area f a a = 0 := by rw [← area_sub h a,sub_self]

open Filter Topology in
theorem area_shadows {F : ℝ → ℝ} (l : Lifts f) (c : Continuous F)
    (sh : ∀ {x t}, Shadows x t → Shadows (f x) (F t))
    {a b x y} (ha : Shadows a x) (hb : Shadows b y) :
    Shadows (area f a b) (∫ t in x..y, F t) := by
  have mv {u v x y} (p : Shadows u x) (q : Shadows v y) :
      ∃ t ∈ uIcc x y, Shadows (area f u v) (F t * (y-x)) := by
    by_cases e : u = v
    · subst v
      cases p.uniq q
      exact ⟨_,left_mem_uIcc,by rw [area_zero l,sub_self,mul_zero]; exact .zero⟩
    obtain ⟨z,m,j⟩ := umean e ((area_lift l u).restrict _) (fun _ _ => area_dif l u _)
    rw [area_sub l] at j
    have h := uIoo_subset_uIcc_self m
    obtain ⟨t,k⟩ := lim_between p.limited q.limited h
    refine ⟨t,?_,j.symm ▸ (sh k).mul (q.sub p)⟩
    rcases mem_uIcc.mp h with d|d
    · exact mem_uIcc.mpr (.inl ⟨p.le k d.1,k.le q d.2⟩)
    · exact mem_uIcc.mpr (.inr ⟨q.le k d.1,k.le p d.2⟩)
  have lim (t) : Limited (area f 0 (K.real t)) :=
    let ⟨_,_,k⟩ := mv .zero (.real t)
    k.limited
  choose P h using lim
  have p {u t} (k : Shadows u t) : Shadows (area f 0 u) (P t) := by
    obtain ⟨_,_,e⟩ := mv (.real t) k
    rw [← area_sub l 0,sub_self,mul_zero] at e
    simpa using e.add (h t)
  have d (t) : HasDerivAt P (F t) t := by
    choose g m k using fun s => mv (.real t) (.real s)
    have gg : Tendsto g (𝓝 t) (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x:=t)).min (show Tendsto id (𝓝 t) (𝓝 t) from tendsto_id))
        (by simpa using (tendsto_const_nhds (x:=t)).max (show Tendsto id (𝓝 t) (𝓝 t) from tendsto_id))
        (fun s => (m s).1) (fun s => (m s).2)
    apply hasDerivAt_iff_tendsto_slope.mpr
    refine ((c.continuousAt.tendsto.comp gg).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s e
    have a := (h s).sub (h t)
    rw [area_sub l] at a
    rw [slope_def_field,a.uniq (k s),mul_div_cancel_right₀ _ (sub_ne_zero.mpr e)]
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable x y), ← area_sub l 0]
  exact (p hb).sub (p ha)

open MeasureTheory in
theorem full_shadows {F : ℝ → ℝ} (l : Lifts f) (c : Continuous F)
    (sh : ∀ {x t}, Shadows x t → Shadows (f x) (F t))
    {a b} (ha : Limited a) (hb : Limited b) (h : a ≤ b)
    (sup : ∀ x ∉ Icc a b, f x = 0) :
    Shadows (area f a b) (∫ t, F t) := by
  obtain ⟨x,p⟩ := ha
  obtain ⟨y,q⟩ := hb
  have k := area_shadows l c sh p q
  rw [intervalIntegral.integral_of_le (p.le q h), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at k
  · exact k
  intro t e
  have j := sh (.real t)
  rw [sup] at j
  · exact j.uniq .zero
  exact fun m => e ⟨p.le (.real t) m.1,(Shadows.real t).le q m.2⟩

/-! ## Action as area -/

def radius (v : D) := (sqSize v).sqrt
def cord (i : K) (v : D) (x : K) := (sqSize v - rotor.Y i x ^ 2).sqrt

variable (i : K) (v : D)

theorem cord_lift : Lifts (cord i v) := by
  have k : Lifts (rotor.Y i) :=
    action.Y.lifts.comp (f:=fun t => (i,t)) (.pair (.const i) .id) (fun _ _ => trivial)
  exact ((LiftsOn.const _).sub (k.pow 2)).sqrt

theorem sq_nonnegative : 0 ≤ sqSize v := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem radius_nonneg : 0 ≤ radius v := K.sqrt_nonneg _
theorem radius_sq : radius v ^ 2 = sqSize v := K.sq_sqrt (sq_nonnegative v)

theorem rotor_Xlift : Lifts (rotor.X i) :=
  action.X.lifts.comp (f:=fun t => (i,t)) (.pair (.const i) .id) (fun _ _ => trivial)

theorem rotor_inc : StrictMono (rotor.X i) := by
  intro a b h
  obtain ⟨x,_,k⟩ := mean_valueZ (f':=fun x => rotor.density (i,x)) h
    ((rotor_Xlift i).restrict _) (fun x _ => action.X_y i x)
  rw [← sub_pos,k]
  exact mul_pos ((inv_pos.mpr margin_pos).trans_le (rotor_ok.density_le _).1)
    (sub_pos.mpr h)

theorem cord_X (y) : cord i v (rotor.X i y) = (sqSize v - y^2).sqrt := by
  rw [cord,action.YX]

theorem cord_support : ∀ x ∉ Icc (rotor.X i (-radius v)) (rotor.X i (radius v)),
    cord i v x = 0 := by
  intro x e
  apply K.sqrt_nonpos
  rw [sub_nonpos, ← radius_sq]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (radius_nonneg v)]
  by_contra! h
  obtain ⟨l,r⟩ := abs_lt.mp h
  apply e
  rw [← action.XY i x]
  exact ⟨(rotor_inc i l).le,(rotor_inc i r).le⟩

def leftPt (v : D) : D := (-radius v, 0)

theorem spin_left (t) : spin t (leftPt v) = (-(t.cos * radius v), t.sin * radius v) := by
  simp [spin,leftPt]

theorem spin_left_sq (t) : sqSize (spin t (leftPt v)) = sqSize v := by
  rw [spin_sq]
  simp [sqSize,leftPt,radius_sq]

theorem spin_exists : ∃ t, spin t (leftPt v) = v := by
  have l : |v.1| ≤ radius v := le_of_sq_le_sq (by
    rw [sq_abs,radius_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) (radius_nonneg v)
  obtain ⟨t,_,k⟩ := intermediate_valueZ (a:=0) (b:=K.pi) (y:=v.1)
    (f:=fun t => -(t.cos*radius v)) ((LiftsOn.id.cos.mul (.const _)).neg)
    (by simp; exact mem_uIcc.mpr (.inl (abs_le.mp l)))
  have s := spin_left_sq v t
  rw [spin_left,k] at s
  have e := add_left_cancel s
  dsimp only at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with j|j
  · exact ⟨t,by rw [spin_left,k,j]⟩
  · exact ⟨-t,by rw [spin_left,K.cos_neg,K.sin_neg,k,neg_mul,j,neg_neg]⟩

open Ultra in
theorem sin_half {t : K} (h : 0 < t) (k : t < K.pi) : 0 ≤ t.sin := by
  obtain ⟨x,r⟩ := exists_reads t
  apply r.sin.nonneg
  have a := Reads.zero.ev_lt r h
  have b := r.ev_lt Reads.pi_const k
  exact (a.and b).mono (fun ⟨p,q⟩ => (Real.sin_pos_of_pos_of_lt_pi p q).le)

theorem area_action :
    area (cord i v) (rotor.X i (-radius v)) (rotor.X i (radius v)) =
    K.pi * rotor.moment i v := by
  let S t := spin (circle*t) (leftPt v)
  let D t := rotor.density (i,(S t).1)
  let F t := circle * ((S t).2^2 * D t)
  let p := area (cord i v) 0
  let g t := p (rotor.X i (S t).1)
  have l : Lifts S := orbitLift _
  have dl : Lifts D := rotor_ok.density.lifts.comp (.pair (.const i) l.fst) (fun _ _ => trivial)
  have fl : Lifts F := (LiftsOn.const _).mul ((l.snd.pow 2).mul dl)
  have gl : Lifts g := (area_lift (cord_lift i v) 0).comp
    ((rotor_Xlift i).comp l.fst (fun _ _ => trivial)) (fun _ _ => trivial)
  have gd t : HasDifZ g t 1 (circle * ((S t).2*|(S t).2| * D t)) := by
    have d : HasDifZ (fun t => (S t).1) t 1 (circle*(S t).2) := by
      simp only [S,spin_left]
      exact ((((HasDifZ.const circle).mul .id).cos.mul (.const _)).neg).congr_value (by ring)
    refine (dif_chain (dif_chain d (action.X_y i _)) (area_dif (cord_lift i v) 0 _)).congr_value ?_
    have e : sqSize v - (S t).1^2 = (S t).2^2 := by
      have b : sqSize (S t) = sqSize v := spin_left_sq ..
      rw [← b,sqSize]; kring
    rw [cord_X,e,K.sqrt_sq_eq_abs]
    unfold D; kring
  have cp : 0 < circle := mul_pos two_pos K.pi_pos
  have half : circle * (1/2) = K.pi := by unfold circle; kring
  have a : area F 0 (1/2) = g (1/2) - g 0 := by
    apply integralZ_eq_sub (gl.restrict _) (fl.restrict _)
    rw [uIoo_of_lt (by norm_num)]
    intro t m
    refine (gd t).congr_value ?_
    have n : 0 ≤ (S t).2 := by
      simp only [S,spin_left]
      exact mul_nonneg (sin_half (mul_pos cp m.1) (by
        rw [← half]; exact mul_lt_mul_of_pos_left m.2 cp)) (radius_nonneg v)
    simp [F,abs_of_nonneg n,sq]
  have b : area F (1/2) 1 = -g 1 - -g (1/2) := by
    apply integralZ_eq_sub (gl.neg.restrict _) (fl.restrict _)
    rw [uIoo_of_lt (by norm_num)]
    intro t m
    refine (gd t).neg.congr_value ?_
    have n : (S t).2 ≤ 0 := by
      simp only [S,spin_left]
      have l' : K.pi < circle*t := half ▸ mul_lt_mul_of_pos_left m.1 cp
      have u : circle*t < 2*K.pi := mul_lt_of_lt_one_right cp m.2
      have k := sin_half (sub_pos.mpr l') (by karith [u])
      rw [← sub_add_cancel (circle*t) K.pi, K.sin_add,K.cos_pi,K.sin_pi]
      exact mul_nonpos_of_nonpos_of_nonneg (by karith [k]) (radius_nonneg v)
    rw [abs_of_nonpos n]
    unfold F; kring
  have m : area F 0 (1/2) + area F (1/2) 1 = circle * rotor.moment i v := by
    obtain ⟨t,e⟩ := spin_exists v
    have k := action.moment_spin i t (leftPt v)
    rw [e] at k
    unfold area
    rw [boxZ_add_k (fl.restrict _),k,action.moment_eq,mean,← integralZ_const_mul]
    rfl
  have y : circle.cos = 1 := by
    rw [circle,two_mul,K.cos_add,K.sin_pi,K.cos_pi]; norm_num
  rw [a,b] at m
  simp only [g,S,spin_left,half] at m
  simp [p,y] at m
  rw [← area_sub (cord_lift i v) 0]
  unfold circle at m
  kring [m]

/-! ## Reading the action -/

section

variable {q₀ : ℝ} {w : ℝ → ℝ} (k : m.Limits q₀ w) {a : Dot}
  (h : Zone a) (p : Price (299*α) (a.1 - 1)) (e : Price (998*α) (energy a))

include h p k in
theorem U_shadows {x t} (l : Shadows x t) : Shadows (U a.1 x) (w t) := by
  have b : High 0 ((a.1^2-1)*coeff x/(2*τ^2)) := by
    rw [show a.1^2-1 = (a.1-1)*(a.1+1) by kring]
    zprice [p,h.trim.w.unit,(coeffW (r_lim l.limited)).unit,τval,ap]
  simpa [U] using (k.reads l).1.add b.shadows

include e in
theorem size_zero : Shadows (sqSize a.2 + 2*floorVal a.1) 0 := by
  apply High.shadows
  rw [show sqSize a.2 + 2*floorVal a.1 = 2*energy a / τ^2 by
    unfold energy; kring [τp.ne']]
  zprice [e,τval,ap]

include k h p e

theorem radius_lim : Limited (radius a.2) := by
  obtain ⟨_,c⟩ := Clim h.pitch
  have l : Limited (floorVal a.1) := (U_shadows k h p c).limited
  apply lim_sq
  rw [radius_sq]
  simpa using (size_zero e).limited.sub (Warm.two.lim.mul l)

theorem cord_shadows {x t} (l : Shadows x t) :
    Shadows (cord a.1 a.2 x) (Real.sqrt (-2*w t)) := by
  have r := r_lim l.limited
  have b : Row (Y a.1 x) :=
    (Y_est h.pitch r (by linarith [ap] : 0 ≤ 14*α)
      (l.limited.price.mono (by linarith [ap]))).1
  rw [cord,rotor_Y h.trim r b,Y_sq h.pitch r,
    show sqSize a.2 - 2*(U a.1 x-floorVal a.1) =
      -2*U a.1 x + (sqSize a.2 + 2*floorVal a.1) by kring]
  apply Shadows.sqrt
  simpa using ((Shadows.ofNat 2).neg.mul (U_shadows k h p l)).add (size_zero e)

theorem action_shadows : Shadows (s.q * L a)
    (q₀ / Real.pi * ∫ x, Real.sqrt (-2*w x)) := by
  have r := radius_lim k h p e
  have u {y} (l : Limited y) : Limited (rotor.X a.1 y) := by
    have g : Row y := l.price.mono (by linarith [ap])
    rw [rotor_X h.trim g]
    exact Y_rev_lim h.pitch (Xr h.pitch g.osc) (by rw [YX h.pitch g.osc]; exact l)
  have j := full_shadows (cord_lift a.1 a.2)
    (continuous_const.mul k.smooth.continuous).sqrt
    (cord_shadows k h p e)
    (u r.neg) (u r) ((rotor_inc _).monotone (by karith [radius_nonneg a.2]))
      (cord_support a.1 a.2)
  rw [area_action] at j
  have d := (k.q.div Shadows.pi_const Real.pi_ne_zero).mul j
  rwa [division_def, mul_assoc, inv_mul_cancel_left₀ K.pi_ne_zero] at d

end

/-! ## Resonance implies clearance -/

def beat (z : E) (n : Ang) := s.freq n ⬝ᵥ freq z

variable {z : E} {n : Ang}

theorem beat_eq : beat z n =
    n 0 * freq z 0 + (n 0 + n 1 / s.L)*freq z 1 + n 2*freq z 2 := by
  simp [beat,dotProduct,Fin.sum_univ_succ,Rig.freq,add_assoc]

namespace Disk

variable (h : Disk z)
include h

theorem beat_sheet (a b c) (n) : (sheet a b c).beat s n z = beat z n := by
  rw [Sheet.beat,h.omega_eq,beat]

theorem f0 : Price 0 (freq z 0) := h.zone.tone_rest
theorem f1 : Warm (freq z 1) := h.zone.tone_axial
theorem f2 : 0 < freq z 2 ∧ Price (182*α) (freq z 2) ∧ Low (218*α) (freq z 2) :=
  h.zone.tone_radial

theorem action_eq : I z / P z = s.q * L (dot z) := by rw [I_eq]; kring [h.Ppos.ne']

theorem euler : freq z 0 + j z * freq z 1 + (I z/P z)*freq z 2 =
    m.c*m.S*energy (dot z)/(1+tilt (dot z)) := by
  rw [h.action_eq]
  simp only [freq,tone,triple_0,triple_1,triple_2,dot]
  kring

theorem resonance (a b c) (i : CartInt n) (nz : n ≠ 0) (l : Limited (n 0))
    (p : Price 0 (n 1)) (e : Price (1000*α) (beat z n)) :
    (sheet a b c).Resonance s n z := by
  have ch : n 0 ≠ 0 := by
    intro o
    rw [beat_eq,o,zero_mul,zero_add,zero_add] at e
    have t : n 2 = 0 := by
      by_contra u
      zprice [int_low (ang_int i 2) u,lval,p,h.f1.unit,h.f2.2.2,e,ap]
    have r : n 1 = 0 := by
      rw [t,zero_mul,add_zero] at e
      by_contra u
      zprice [int_low (ang_int i 1) u,lval,h.f1.unit,e,ap]
    exact nz (funext fun j => by fin_cases j; exact o; exact r; exact t)
  have v : ExactPrice 0 (n 0) := ⟨l.price,int_low (ang_int i 0) ch⟩
  have k : Price (-(218*α)) (n 2) := by
    rw [beat_eq] at e
    zprice [v,lval,p,h.f0,h.f1.unit,h.f2.2.2,e,ap]
  refine ⟨ch,by zprice +sign [v,tval,tp,ap],by zprice +sign [p,tval,tp,ap],
    by zprice +sign [k,tval,tp,ap],?_,?_⟩
  · rw [h.beat_sheet]
    zprice +sign [e,tval,tp,ap]
  let d := j z - (n 0 + n 1 / s.L)/n 0
  let r := I z / P z - n 2 / n 0
  change s.t^4000 ≤ d^2 + r^2
  by_contra! bad
  obtain ⟨dp,rp⟩ : Price (2000*α) d ∧ Price (2000*α) r := by zprice +sign [bad,tval]
  have jprice : Price (299*α) (j z - 1) := by
    rw [show j z - 1 = d + n 1 / s.L / n 0 by unfold d; kring [ch]]
    zprice [v,lval,p,dp,ap]
  have ee := h.euler
  rw [show freq z 0 + j z * freq z 1 + (I z/P z)*freq z 2 =
    beat z n/n 0 + d*freq z 1 + r*freq z 2 by rw [beat_eq]; unfold d r; kring [ch]] at ee
  have ep : Price (998*α) (energy (dot z)) := by
    zprice [v,e,dp,rp,h.f1.unit,h.f2.2.1,ee,cw.unit,sw.unit,h.zone.plus.unit,ap]
  obtain ⟨_,_,g⟩ := ms.limits
  have s₁ := action_shadows g h.zone jprice ep
  rw [← h.action_eq] at s₁
  have s₂ := s₁.sub (rp.high (by linarith [ap] : 0 < 2000*α)).shadows
  unfold r at s₂
  rw [sub_sub_cancel,sub_zero] at s₂
  have u : Limited (n 2) := by
    rw [← div_mul_cancel₀ (n 2) ch]
    exact s₂.limited.mul l
  obtain ⟨x,hx⟩ := u.exists_int (ang_int i 2)
  obtain ⟨y,hy⟩ := l.exists_int (ang_int i 0)
  rw [hx,hy] at s₂
  rw [hy] at ch
  have yn : y ≠ 0 := by exact_mod_cast ch
  exact g.gap.ne_rational x y (s₂.uniq ((Shadows.intCast x).div (.intCast y)
    (by exact_mod_cast yn)))

end Disk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver
