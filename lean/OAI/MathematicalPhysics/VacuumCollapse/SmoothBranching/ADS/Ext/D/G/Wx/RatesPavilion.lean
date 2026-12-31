module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesScaffold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The narrower poses

For ADS `dann`, cf. F.C. Here we pass to full concerts (having
all the hues together) and verify the geometric criteria for the
raw poses. We also record the stability of the patches more generally,
which applies during activation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Geo.Shore ZoomCalc.KRing RealLinear

open ZoomCalc DSL T.Glide D.Geo DSL.Geo Lyre Head
open scoped ZoomCalc.Fast

variable [Request] [Design] [Forecast] [Zoom]
variable {y : Slip} {b : Ann K} {s : Scope}
variable {A : K → KV 3} {x : K → K4} {t : K}

/-! ## Moving the hall and shutter height tests -/

section
variable {u v : K4}

theorem hall_iff :
    u ∈ hall y b ↔
      y.nextDial.Admit b 810 u ∧ Fuzzy |b.level u| (4 * y.nextDial.W) := by
  have e := Fuzzy.upper (u := |b.level u|)
    (show 0 ≤ y.nextDial.W from (mon_pos _).le) (show (4:ℝ) ≠ 0 by norm_num)
  simp only [map_ofNat,map_add] at e
  rw [e]
  rfl

theorem hall_field (m : u ∈ hall y b) :
    b.level u ∈ field y :=
  (hall_iff.mp m).2.trans_right (by kshore [H_large y,H_pos y])

theorem hall_change (a : y.nextDial.Admit b 810 u ↔ y.nextDial.Admit b 810 v)
    (d : High (baseRate y) (b.level v - b.level u)) :
    u ∈ hall y b ↔ v ∈ hall y b := by
  have l : Low (baseRate y) (4 * y.nextDial.W) := by
    exact (ExactPrice.mon _ : ExactPrice (baseRate y) y.nextDial.W).low.of_abs_le
      (by change |y.nextDial.W| ≤ _; kshore [])
  have d' := d.of_abs_le (abs_abs_sub_abs_le_abs_sub ..)
  rw [hall_iff,hall_iff]
  exact and_congr a ⟨fun h => h.perturb l d', fun h => h.perturb l d'.sub_symm⟩

theorem Climate.hall_wide (m : Climate y b) (h : u ∈ hall y b) :
    disc (tiny y) u ⊆ hall y b := by
  intro v d
  change High (2.10 * capRate y) (v-u) at d
  have e : High (baseRate y) (b.level v - b.level u) :=
    Door.high_level m.regular (d.mono (by rlinear [spacing y]))
  have a := h.1
  have k : y.nextDial.Admit b 810 v := a.perturb m.regular
    (show 0 ≤ y.nextDialPrices.Δ by rlinear [toll y])
    (mon_pos _).le (ExactPrice.mon _).low (d.mono (by rlinear [spacing y,toll y]))
    (m.tube (field_wide (hall_field h) e))
  exact (hall_change (iff_of_true a k) e).mp h

theorem Climate.hall_box (m : Climate y b)
    (n : u ∈ b.pocketBand) (n' : v ∈ b.pocketBand)
    (d : Price (2 * capRate y) (v 2-u 2)) (o : Price (capRate y) (v 3-u 3)) :
    b.pocketChart u ∈ hall y b ↔ b.pocketChart v ∈ hall y b := by
  refine hall_change
    (m.admit_pair (Sight.of_pocket m.regular n) (Sight.of_pocket m.regular n')
      (o.high (by rlinear [spacing y,toll y])) _) ?_
  rw [Door.level_chart m.regular n,Door.level_chart m.regular n']
  exact d.high (by rlinear [spacing y])

end

namespace Plan
variable (m : Climate y b) (g : Plan y b s) (w : Trip b s A x)
include g

theorem zone {p} (k : Probe b s A p) (ht : t ∈ delta) :
    p t ∈ s.zone :=
  g.stay k.zone (k.move ht)

include m w

theorem level_move (ht : t ∈ delta) :
    High (kappa y (b.level (x 0))) (b.level (x t) - b.level (x 0)) := by
  obtain ⟨p,k,e⟩ := w
  rw [e ht,e zero_mem_delta,Function.comp_apply,Function.comp_apply,
    Door.level_chart m.regular (g.band (g.zone k ht)),
    Door.level_chart m.regular (g.band k.zone)]
  have d := k.move ht 2
  rw [Scope.width,g.radial] at d
  refine High.mono d ?_
  change _ ≤ s.ang + kappa y (p 0 2) / 2
  rlinear [(g.legit k.zone).bounds,extra_pos y]

theorem hall_trip (ht : t ∈ delta) : x t ∈ hall y b ↔ x 0 ∈ hall y b :=
  (hall_change ((g.visits w).admit _ ht).symm
    ((g.level_move m w ht).mono (field_floor (g.level ((g.visits w).patch zero_mem_delta))))).symm

theorem threshold (ht : t ∈ delta) {e : K} (l : Low (2 * capRate y) e) :
    Fuzzy e (b.level (x t)) ↔ Fuzzy e (b.level (x 0)) := by
  have d := g.level_move m w ht
  rcases (kappa_le y (b.level (x 0))).eq_or_lt with h|h
  · rw [h] at d
    exact ⟨fun m => m.perturb_right l d.sub_symm, fun m => m.perturb_right l d⟩
  · have k := low_kappa y h
    exact ⟨fun m => m.trans ((Fuzzy.refl _).perturb k d),
      fun m => m.trans ((Fuzzy.refl _).perturb_right k d)⟩

end Plan

/-! ## Carrying illumination -/

section
omit [Request] [Design] [Forecast]

def Glow (r : ℝ) (u : K) : Prop :=
  ∀ t : ℝ, t < r → K.real t ≤ u

namespace Glow
variable {u v : K} {r : ℝ}

theorem pos (h : Glow r u) (hr : 0 < r) : 0 < u := by
  obtain ⟨_,m,n⟩ := exists_between hr
  exact ((map_zero K.real).symm.trans_lt (K.real_strictMono m)).trans_le (h _ n)

theorem move (h : Glow r u) (d : High 0 (v-u)) : Glow r v := by
  intro t l
  obtain ⟨s,m,n⟩ := exists_between l
  have k := d.abs_lt (ExactPrice.real (sub_pos.mpr m).ne').low
  rw [map_sub] at k
  kshore [k,K.real_strictMono m,h s n]

end Glow

theorem attached_move {w : Wing K} {u v} (h : Attached w u)
    (d : High 0 (w.shine v.1 - w.shine u.1))
    (e : High 0 (w.canvas v - w.canvas u)) :
    Attached w v :=
  ⟨Glow.move h.1 d,Glow.move h.2 e⟩

end

namespace Traction
variable {c : Coil} {i : Band y.page} (n : Traction y c i)
include n

theorem full {u} (h : Attached c.wing u) : c.wing.chart.light u = 1 :=
  n.tuned.canvas_implies_lit (Glow.pos h.2 (by norm_num))

theorem attached_wave {u} (h : Attached c.wing u) : c.Wavy u :=
  n.tuned.lit.wavy (zero_lt_one.trans_eq (n.full h).symm)

section
open Geo.Knot Geo.Signals
variable [ArcTheory] [ElemTheory]

theorem viaStroke {u v z} (s : Stroke c z u v 0) :
    High 0 (c.wing.shine v.1 - c.wing.shine u.1) ∧
    High 0 (c.wing.canvas v - c.wing.canvas u) := by
  have l := n.tuned.lit
  rw [l.beam s.src.pure,l.beam s.dst.pure,l.canvas s.src.wave,l.canvas s.dst.wave]
  constructor
  · simpa only [zero_add,sub_self] using
      (hol_beam c.roof).high_sub_disc (fun _ _ => price01 (beam_range ..))
        s.crest mem_disc_self s.crest
  · have sh : High 0 (shell c.roof (c.crest v.1) - shell c.roof (c.crest u.1)) := by
      simpa only [zero_add,sub_self] using
        (hol_shell c.roof).high_sub_disc (fun _ _ => price01 (shell_range ..))
          s.crest mem_disc_self s.crest
    have d := high_rise (x := c.depth u) (x' := c.depth v) (low_mid n.gap).2
      (by simpa only [add_zero] using s.depth)
    unfold canvas
    rw [show ∀ a b c d : K, a*b-c*d=(a-c)*b+c*(b-d) by intros; kring]
    rw [← zero_add (0:ℝ)]
    exact (sh.mul_price (price01 (rise_range ..))).add ((price01 (shell_range ..)).mul_high d)

theorem relay {u q q'} (r : q ∈ c.b.pocketBand)
    (h : Attached c.wing u) (e : c.wing.chart.pos u = c.b.pocketChart q)
    (d : Price (2 * capRate y) (q' 2-q 2)) (o : Price (capRate y) (q' 3-q 3)) :
    ∃ v, Attached c.wing v ∧ c.wing.chart.pos v = c.b.pocketChart q' ∧
      High 0 (c.wing.shine v.1 - c.wing.shine u.1) := by
  have s := Site.at_center n.tuned (n.attached_wave h)
  let Q := (q'-q) + c.pocket u
  have D : ∀ j, Q j - c.spindle.play u j = q' j - q j := by
    simp [Q,n.pocket]
  obtain ⟨k,l⟩ := s.proceed (u := Q) (le_refl 0)
    (by rw [Coil.depth,D]; exact d.high (by rlinear [n.fee_eq,fee_bounds y i]))
    (by rw [Coil.Y,D]; exact o.high (by rlinear [n.fee_eq,fee_bounds y i]))
  obtain ⟨f,g⟩ := n.viaStroke k
  refine ⟨_,attached_move h f g,?_,f⟩
  rw [s.place.pos] at e
  rw [k.dst.place.pos]
  apply (relay_chart n.valid.regular (n.tuned.band s.wave) r e (n.tuned.band k.dst.wave) _).2
  rw [n.pocket,l]
  simp only [Q,n.pocket]
  abel

end

theorem seat [Travel] (g : Plan y c.b s) (w : Trip c.b s A x)
    {τ u} (k : τ ∈ delta) (h : Attached c.wing u) (e : c.wing.chart.pos u = x τ) :
    ∃ a, a τ = u ∧ Sample y c s.toGauge A a ∧
      ∀ t ∈ delta, Attached c.wing (a t) ∧ c.wing.chart.pos (a t) = x t := by
  have wave := n.attached_wave h
  obtain ⟨p,m,f⟩ := w
  have m' : Probe c.b (scope y s.toGauge Set.univ) A p := by
    refine ⟨m.fair,m.arc,trivial,?_⟩
    have z := m.move
    rw [Scope.width,g.radial] at z
    exact z
  obtain ⟨a,r,d,z⟩ := n.route.enter m' k (g.band (g.zone m k)) wave
    ((n.route.collision wave).pos.symm.trans (e.trans (f k))) (g.legit (g.zone m k))
  refine ⟨a,d,r,fun t ht => ?_⟩
  obtain ⟨_,i₀,j₀⟩ := r.sector
  have v := n.route.view r
  exact ⟨attached_move (d.symm ▸ h) (v.shine.inc k ht) (v.canvas.inc k ht),
    (n.route.collision ⟨_,i₀,j₀ ht⟩).pos.trans ((z t ht).trans (f ht).symm)⟩

end Traction

/-! ## Festival kit -/

variable [Camera]
variable {p : Concert y.page} {a : ∀ i, (p.picture i).Album}

namespace Festival

variable (k : Festival y p a)
include k

theorem price : p.f = y.f := by rw [Concert.f,k.x]

theorem dial : p.d = y.nextDial := by rw [Concert.d,k.price,k.x]; rfl

theorem outfit : Outfit y p.A p.picture a where
  ready := k.ready.picture
  ann _ := rfl
  dial _ := k.dial
  fee _ := congrArg (· * _) k.price
  length _ := congrArg mon (congrArg (· * _) k.price)
  valid := k.valid

theorem climate : Climate y p.A := k.outfit.climate

variable (h : Hue y.page)

local notation "cu" => chord y p a h

theorem traction : Traction y cu h.band := k.outfit.traction ..

theorem lamp {z} (l : Lamp (cu).wing z) : z ∈ hall y p.A := by
  have m := (k.valid h.band).look h.seat
  refine hall_iff.mpr ⟨?_,Fuzzy.of_le ?_⟩
  · rw [← k.dial]
    exact (m.admit l).mono (mon_pos _).le (by norm_num)
  · obtain ⟨u,v⟩ := m.range l
    change _ ≤ p.A.level z at u
    change p.A.level z ≤ _ at v
    have short (i : Band y.page) : (p.picture i).diam ≤ y.nextDial.W := by
      rw [← k.outfit.zero_diam]
      rcases (Fin.zero_le i).eq_or_lt with rfl|lt
      · exact le_rfl
      · kshore [k.outfit.smaller lt,(k.outfit.ready i).diam_pos]
    kshore [u,v,short h.band]

end Festival

variable [Flute] [Pen.Press] [Heads]

namespace Festival
variable (k : Festival y p a) (h : Hue y.page)
include k

theorem spindle : p.roll.spindle h = (chord y p a h).spindle :=
  k.ready.receipt.spindle h

theorem wing : p.roll.wing h = (chord y p a h).wing :=
  congrArg _ (k.spindle h)

end Festival

variable {ρ : Type} {j : Yard y.page ρ} {h : Hue y.page}
variable {u v : Coord K} {z z' : K4}

local notation "cu" => chord y p a h
local notation "w₀" => Coil.wing (chord y p a h)

/-- A hue, ready for movement. -/
structure Seat (y : Slip) (p : Concert y.page) (a : ∀ i, (p.picture i).Album)
    (j : Yard y.page ρ) (_h : Hue y.page) : Prop extends Festival y p a where
  hood : Shelter y p j.skin

namespace Seat
variable (k : Seat y p a j h)
include k

theorem spindle : j.b.spindle h = (cu).spindle :=
  (congrArg (fun b => Roll.spindle b h) k.hood.roll).trans (k.toFestival.spindle h)

theorem wing : j.b.wing h = w₀ := congrArg _ k.spindle

theorem witness : j.Witness h z u ↔ Attached w₀ u ∧ (w₀).chart.pos u = z := by
  rw [← k.wing]

omit [Heads] [Pen.Press] in
theorem traction : Traction y cu h.band := k.toFestival.traction h

theorem cart (i : j.Witness h z u) : (cu).Wavy u ∧ (cu).cart u = z :=
  let ⟨l,e⟩ := k.witness.mp i
  have w := k.traction.attached_wave l
  ⟨w,(k.traction.tuned.place_at w).pos.symm.trans e⟩

theorem hall (i : j.Witness h z u) : z ∈ hall y p.A :=
  let ⟨l,e⟩ := k.witness.mp i
  k.toFestival.lamp h ⟨u,zero_lt_one.trans_eq (k.traction.full l).symm,e⟩

theorem hall_patch : j.patch h ⊆ Wx.hall y p.A :=
  fun _ n => let ⟨_,i⟩ := n.2.2; k.hall i

omit [Heads] [Pen.Press] in
theorem pos (m : z ∈ j.patch h) : 0 < p.A.level z :=
  let ⟨_,l,_,e⟩ := k.hood.floor
  ((e _ m.1 _ m.2.2).mp m.2.1).pos l

/-- How we can move from one point to another, in terms of the footprint. -/
structure Walk (j : Yard y.page ρ) (h : Hue y.page) (z z' : K4) : Prop where
  patch : z ∈ j.patch h → z' ∈ j.patch h
  shiny : j.Shiny h z' → j.Shiny h z

theorem walk
    (w : ∀ u, j.Witness h z u → ∃ v, j.Witness h z' v ∧
      High 0 ((w₀).shine v.1 - (w₀).shine u.1))
    (f : (∀ e : K, Low (2 * capRate y) e →
        Fuzzy e (p.A.level z) → Fuzzy e (p.A.level z')) ∨
      (z ∈ j.skin.shutter → z' ∈ j.skin.shutter)) :
    Walk j h z z' where
  shiny n u i := by
    obtain ⟨_,r,d⟩ := w u i
    rw [← k.wing] at d
    exact Glow.move (n _ r) d.sub_symm
  patch m := by
    obtain ⟨_,i⟩ := m.2.2
    obtain ⟨_,r,_⟩ := w _ i
    refine ⟨m.1,?_,_,r⟩
    rcases f with f|f
    · obtain ⟨_,_,l,e⟩ := k.hood.floor
      rw [e _ m.1 _ ⟨_,r⟩]
      exact f _ l ((e _ m.1 _ m.2.2).mp m.2.1)
    · exact f m.2.1

theorem stroll [ArcTheory] [ElemTheory]
    {q q'} (n : q ∈ p.A.pocketBand) (n' : q' ∈ p.A.pocketBand)
    (d : Price (2 * capRate y) (q' 2-q 2)) (o : Price (capRate y) (q' 3-q 3))
    (f : High (2 * capRate y) (q' 2-q 2) ∨
      (p.A.pocketChart q ∈ j.skin.shutter ↔ p.A.pocketChart q' ∈ j.skin.shutter)) :
    Walk j h (p.A.pocketChart q) (p.A.pocketChart q') := by
  apply k.walk
  · intro u i
    obtain ⟨l,e⟩ := k.witness.mp i
    obtain ⟨_,v,t,c⟩ := k.traction.relay n l e d o
    exact ⟨_,k.witness.mpr ⟨v,t⟩,c⟩
  · rw [Door.level_chart k.ready.regular n,Door.level_chart k.ready.regular n']
    exact f.imp (fun e _ l n => n.perturb_right l e) Iff.mp

variable [Travel] (g : Plan y p.A s) (w : Trip p.A s A x)
include g w

theorem hear (l : t ∈ delta) (i : j.Witness h (x t) u) :
    ∃ q, q t = u ∧ (∀ t ∈ delta, j.Witness h (x t) (q t)) ∧
      Sample y cu s.toGauge A q :=
  let ⟨n,e⟩ := k.witness.mp i
  let ⟨_,d,m,v⟩ := k.traction.seat g w l n e
  ⟨_,d,fun _ ht => k.witness.mpr (v _ ht),m⟩

theorem walks {t'} (l : t ∈ delta) (l' : t' ∈ delta) :
    Walk j h (x t) (x t') := by
  apply k.walk
  · intro u i
    obtain ⟨_,rfl,v,m⟩ := k.hear g w l i
    exact ⟨_,v _ l',(k.traction.route.view m).shine.inc l l'⟩
  · left
    intro e n
    rw [g.threshold k.toFestival.climate w l n,g.threshold k.toFestival.climate w l' n]
    exact id

theorem shows : Show y p a j h s.toGauge A x where
  patch l := ⟨(k.walks g w l zero_mem_delta).patch,(k.walks g w zero_mem_delta l).patch⟩
  shiny _ _ l := ⟨(k.walks g w zero_mem_delta l).shiny,(k.walks g w l zero_mem_delta).shiny⟩
  sample l _ := k.hear g w l

end Seat

/-! ## Jacobian through a lit flight

The arc Jacobian has high variation price. To justify inversion we
factor at the starting point and see that the inverse is cheap.
-/

section
omit [Heads] [Pen.Press] [Flute] [Camera] [Request] [Design] [Forecast]
variable [ArcTheory]

theorem ijac {F : K → Geo.Mat K} {M : Geo.Mat K} {r : ℝ}
    (f : Arc F) (d : ∀ t ∈ delta, High r (F t - F 0))
    (p : Price (-r) M) (e : M * F 0 = 1) :
    Arc (fun t => (F t)⁻¹) := by
  have k : Arc (fun t => (M * F t)⁻¹) := by
    apply ((Arc.const M).mul f).matrix_invZ (p := 0)
    · intro t ht
      have s := p.mul (d t ht).price
      rw [mul_sub,e,neg_add_cancel] at s
      have g := s.add Price.one
      rw [sub_add_cancel] at g
      simpa only [mul_zero] using g.detZ
    · rw [e,Matrix.det_one]
      exact ExactPrice.one.low
  exact (k.mul (.const M)).congr fun t _ => by
    dsimp only
    rw [Matrix.mul_inv_rev,Matrix.inv_eq_right_inv e,mul_assoc,mul_eq_one_comm.mp e,mul_one]

end

section
variable [ArcTheory] [MeridianTheory] [StaffTheory]

open scoped Matrix

omit [Heads] [Pen.Press] [Flute] [Camera] [ArcTheory] in
private theorem cheapBar (m : Climate y b)
    (n : z ∈ b.pocketBand) (r : b.pocketChart z ∈ b.tube) :
    ∃ L : Geo.Mat K, Price (-overhead y) L ∧ L * Mer.N b z = 1 := by
  have k := (StaffTheory.line m.regular).bars n
  have g := (Spring.price_metric_inv m.regular n).mul
    (k.price.transposeZ.mul (m.regular.cart_reg.price r))
  rw [zero_add,zero_add] at g
  refine ⟨_,g,?_⟩
  rw [mul_assoc,k.basis,Matrix.nonsing_inv_mul _
    (Spring.low_metric m.regular n).ne_zero.isUnit]

omit [Heads] [Pen.Press] [Flute] [Camera] in
theorem Traction.leftInv {c : Coil} {i : Band y.page}
    (k : Traction y c i) (w : c.Wavy u) (r : c.cart u ∈ c.b.tube) :
    ∃ L : Geo.Mat K, Price (-(extra y / 2)) L ∧ L * chartJac c u = 1 := by
  have b := k.tuned.band w
  obtain ⟨L,p,e⟩ := cheapBar k.climate b r
  obtain ⟨z,n,v⟩ := w
  have j : chartJac c u = c.b.pocketUnit •
      (Mer.N c.b (c.pocket u) * (c.chord z).jac u) := by
    ext
    rw [chartJac,Matrix.of_apply,Knot.difZ_pos k.tuned (Knot.held _) n v b
      (k.tuned.place n v).pos,Coil.place,k.rev,ite_eq_right (by decide)]
    rfl
  have g := k.tuned.safe n
  have a₀ := k.valid.window v
  obtain ⟨_,d,h⟩ := k.climate.unit
  have l := h.inv.price.smul ((g.readJac (g.region a₀)).mul p)
  refine ⟨_,l.mono (by rlinear [d,spacing y]),?_⟩
  rw [j,smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ h.ne_zero,mul_assoc,
    ← mul_assoc L,e,one_mul,g.inverse a₀]

theorem Seat.ijac {g q} (k : Seat y p a j h) (i : j.Witness h z (q 0))
    (v : Trace y cu g q) :
    Arc (fun t => (j.b.jac h (q t))⁻¹) := by
  obtain ⟨w,rfl⟩ := k.cart i
  obtain ⟨_,l,e⟩ := k.traction.leftInv w ((k.hall i).1.tube k.ready.regular)
  unfold Roll.jac Roll.chart
  rw [k.wing]
  exact Wx.ijac v.jac v.jac_high l e

end

/-! ## Intrinsic stamp and chirp rates -/

variable {T B : ℝ}

section
omit [Heads] [Pen.Press]

abbrev dawn (y : Slip) :=
  dayGauge y (0.8 * dayTime y) (0.8 * daySlack y)

section
omit [Flute] [Camera]

theorem dawn_day (y) : Day y (0.8 * dayTime y) (0.8 * daySlack y) :=
  ⟨⟨le_rfl,show _ ≤ 2 * dayTime y by rlinear [amounts y]⟩,
   ⟨le_rfl,show _ ≤ 2 * daySlack y by rlinear [amounts y]⟩⟩

theorem Day.dawn (d : Day y T B) : Wider (dawn y) (dayGauge y T B) :=
  ⟨d.bounds.1.1,d.bounds.1.1,add_le_add le_rfl d.bounds.2.1,id⟩

theorem sig (y : Slip) : y.f * Spice.sig y.page = y.x := by
  rw [Slip.f,Spice.sig,mul_assoc,mul_inv_cancel₀, mul_one]
  exact_mod_cast (one_pos.trans y.page.one_lt_ratio).ne'

end

variable (k : Seat y p a j h)
include k

theorem Seat.stamp : j.stamp h = labelWidths cu (dawn y) := by
  simp only [Yard.stamp,labelWidths,dawn,dayGauge]
  rw [k.hood.fee,k.traction.fee,mul_left_comm y.f 0.8,← mul_assoc y.f, sig,
    mul_add,mul_add,← capRate_eq,← mul_div_assoc,mul_comm y.f 0.8,mul_div_assoc]

theorem Seat.toll : j.toll h = 32 * feeGap y h.band := by
  rw [Yard.toll,k.hood.fee, Band.chirp,mul_left_comm]

theorem Seat.room (d : Day y T B) :
    extra y ≤ j.toll h ∧ j.toll h ≤ (dayGauge y T B).ang - (cu).fee := by
  rlinear [k.toll,d.room h.band,active_ang y h.band,fees y h.band,amounts y,k.traction.fee_eq]

end

namespace Seat
variable (k : Seat y p a j h)
include k

theorem P (l) : j.b.P h = (w₀).p l := by
  rw [k.traction.tuned.p,show (cu).scale = 1 from rfl,one_pow,one_smul,Yard.b,k.hood.roll,
    k.ready.receipt.well.P,k.ready.receipt.spindle_dur]
  rfl

theorem Q (l) : j.b.Q h = (w₀).q l := by
  rw [k.traction.tuned.q,show (cu).scale = 1 from rfl,one_pow,one_smul,Yard.b,k.hood.roll,
    k.ready.receipt.well.Q,k.ready.receipt.spindle_dur]
  rfl

theorem chirp : ExactPrice (-(j.toll h)) (j.b.chirp h) := by
  rw [Yard.b,k.hood.roll,Yard.toll,k.ready.receipt.well.register.chirp,k.hood.fee,
    k.toFestival.price]
  exact .mon _

theorem W_price (m : (cu).Wavy u) : Price 0 (j.W h u) := by
  obtain ⟨_,i,n⟩ := m
  rw [Yard.W,k.wing,(k.traction.tuned.place i n).w,show (cu).scale = 1 from rfl,
    one_pow,inv_one,one_smul]
  exact (k.traction.tuned.safe i).w (k.traction.valid.window n)

theorem P_eq (m : (cu).Wavy u) :
    let d := w₀
    contract (j.W h u) (j.b.P h) =
      d.warp.slope u * d.warp.g (d.warp.bend u) - d.leg (d.warp.bend u) := by
  rw [Yard.W,k.wing,k.P u.1]
  exact (k.traction.tuned.signature m).wp

theorem Q_eq (m : (cu).Wavy u) :
    contract (j.W h u) (j.b.Q h) = (w₀).warp.g ((w₀).warp.bend u) := by
  rw [Yard.W,k.wing,k.Q u.1]
  exact (k.traction.tuned.signature m).wq

theorem edge : j.skin.edge h = (cu).d.χ * (cu).ℓ := by
  rw [k.hood.edge,k.ready.receipt.spindle_dur,k.traction.dial]
  rfl

theorem edge_price : ExactPrice ((cu).buffer + (cu).fee) (j.skin.edge h) := by
  rw [k.edge]
  exact k.traction.valid.χ.mul k.traction.valid.length

theorem edge_high : High (cu).fee (j.skin.edge h) :=
  k.edge_price.price.high (by rlinear [k.traction.budget])

theorem tick [ArcTheory] [ElemTheory]
    {g q} (v : Trace y cu g q)
    (m : ∀ t ∈ delta, Attached w₀ (q t)) :
    Arc (fun t => (j.b.wing h).tick (q t).1 (q t).2) := by
  have e : Low g.ang (j.skin.edge h - -j.skin.edge h) :=
    (k.edge_price.low.of_abs_le (by kshore [])).mono
      (by rlinear [v.lens.upper,k.traction.budget])
  rw [k.wing]
  apply ((Knot.hol_rise e).hol_difZ_const (.disc _ _) 1
    v.aff.arc (fun _ ht => v.aff.delta ht)).congr
  intro t ht
  have look := (k.valid h.band).look h.seat
  have l : 0 < (w₀).shine (q t).1 := Glow.pos (m t ht).1 (by norm_num)
  have f : (w₀).latch (q t).1 = Signals.rise (-j.skin.edge h) (j.skin.edge h) := by
    rw [k.edge]
    exact funext (look.hinge l).1
  exact congrArg (fun z => difZ z (q t).2 1) f.symm

omit k [Request] [Design] [Forecast] [Camera] [Flute] [Pen.Press] [Heads] in
private theorem contract_sub (u v w : Head.Sym K) :
    contract (u-v) w = contract u w - contract v w := by
  simp only [contract,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

variable [Travel]

theorem dw (d : Day y T B) {q}
    (r : Trace y cu (dayGauge y T B) q) (ht : t ∈ delta) :
    let v := j.W h (q t) - j.W h (q 0)
    Price 0 v ∧ Price (j.toll h) (contract v (j.b.P h)) ∧
      Price (j.toll h) (contract v (j.b.Q h)) := by
  obtain ⟨_,n,l⟩ := r.lens.sector
  have m : (cu).Wavy (q t) := ⟨_,n,l _ ht⟩
  have m' : (cu).Wavy (q 0) := ⟨_,n,l _ zero_mem_delta⟩
  dsimp only
  rw [contract_sub,contract_sub,k.P_eq m,k.P_eq m',k.Q_eq m,k.Q_eq m']
  have s := (k.room d).2
  have g := (r.g_bend.delta ht).price
  refine ⟨(k.W_price m).sub (k.W_price m'),Price.mono ?_ s,g.mono s⟩
  rw [sub_sub_sub_comm]
  apply Price.sub _ (r.leg_bend.delta ht).price
  rw [show ∀ a b c d : K, a*b-c*d=(a-c)*b+c*(b-d) by intros; kring]
  have left := (r.slope.delta ht).price.mul (k.traction.route.collision m).g
  have right := (k.traction.route.collision m').slope.mul g
  rw [add_zero] at left
  rw [zero_add] at right
  exact left.add right

/-- At a wavy site, a shutter-level lower bound and the shine
criterion suffice to be on a patch. The taper is already fully
on at positive depth. -/
theorem awake
    (w : (cu).Wavy u) (shine : Glow 0.75 ((w₀).shine u.1))
    (m : z ∈ j.patch h) (d : Fuzzy (p.A.level z) ((cu).depth u)) :
    (cu).cart u ∈ j.patch h ∧ j.Witness h ((cu).cart u) u := by
  have l := k.traction.tuned.lit
  have n : 0 < (w₀).shine u.1 := shine.pos (by norm_num)
  rw [l.beam w.isPure] at n
  have c := (l.canvas w).trans (Signals.canvas_one k.traction.tuned.taper n
    (k.traction.hi.trans (d.pos (k.pos m)).le))
  have r := k.traction.route.collision w
  have i := k.witness.mpr ⟨⟨shine,fun g t => by
    rw [c]
    exact (K.real_strictMono (t.trans (show (0.9:ℝ) < 1 by norm_num))).le.trans
      (map_one K.real).le⟩,r.pos⟩
  obtain ⟨_,_,_,e⟩ := k.hood.floor
  refine ⟨⟨m.1,(e _ m.1 _ ⟨_,i⟩).mpr (((e _ m.1 _ m.2.2).mp m.2.1).trans ?_),_,i⟩,i⟩
  exact r.level.symm ▸ d

variable {q : K → Coord K}

/-- In a sample, the witnesses persist from zero. -/
theorem witnesses {g} (s : Sample y cu g A q)
    (i : j.Witness h ((cu).cart (q 0)) (q 0)) (ht : t ∈ delta) :
    j.Witness h ((cu).cart (q t)) (q t) := by
  have v := k.traction.route.view s
  obtain ⟨_,n,l⟩ := s.sector
  exact k.witness.mpr ⟨attached_move (k.witness.mp i).1 (v.shine.delta ht)
    (v.canvas.delta ht), (k.traction.route.collision ⟨_,n,l ht⟩).pos⟩

/-- Reaching from a sample. -/
theorem ride {g} (s : Sample y cu g A q)
    (m : z ∈ j.patch h) (i : j.Witness h z (q 0))
    {e u} (edge : e = -j.skin.edge h ∨ e = j.skin.edge h) (l : u ∈ Set.Icc (0 : K) 1) :
    let q' := Yard.reach e u ∘ q
    let z' := (cu).cart (q' 0)
    Sample y cu g A q' ∧ z' ∈ j.patch h ∧ j.Witness h z' (q' 0) := by
  obtain ⟨w,rfl⟩ := k.cart i
  have d : p.A.level _ = _ := (k.traction.route.collision w).level
  have e' : High (cu).fee e := by
    rcases edge with rfl|rfl
    · exact k.edge_high.neg
    · exact k.edge_high
  have shine : Glow 0.75 _ := (k.witness.mp i).1.1
  obtain ⟨s',f⟩ := (k.traction.route.view s).taxi
    (k.traction.route.shine (shine.pos (by norm_num))) (d ▸ k.pos m) e' l
  obtain ⟨_,n,b⟩ := s'.sector
  rw [show Yard.reach e u = taxi e u by funext; unfold Yard.reach taxi; congr 1; kring]
  exact ⟨s',k.awake ⟨_,n,b zero_mem_delta⟩ shine m (d.symm ▸ f)⟩

omit [Pen.Press] [Heads] [Travel] in
/-- Promoting a sample through any plan zone. -/
theorem rejoin {s} (g : Plan y p.A s)
    (l : Sample y cu s.toGauge A q)
    (n : (cu).cart (q 0) ∈ Wx.patch p.A s) (e : Set.EqOn x ((cu).cart ∘ q) delta) :
    Trip p.A s A x := by
  obtain ⟨_,m,v⟩ := l.sector
  refine ⟨_,⟨l.probe.fair,l.probe.arc,
    (g.patch (k.traction.tuned.band ⟨_,m,v zero_mem_delta⟩)).mp n,?_⟩,e⟩
  rw [Scope.width,g.radial]
  exact l.probe.move

omit [Travel] in
/-- Hall to day zone. -/
theorem pass (m : z ∈ j.patch h) : z ∈ Wx.patch p.A (dayScope y T B) := by
  have f := hall_field (k.hall_patch m)
  obtain ⟨_,l,e⟩ := Door.exists_pocket k.toFestival.climate.regular
    (k.toFestival.climate.tube f)
  exact ⟨_,show _ ∈ field y by rw [← Door.level_chart k.ready.regular l,e]; exact f,e⟩

variable [ArcTheory] [ElemTheory] [MeridianTheory] [StaffTheory]
variable {Z : K → (ρ → K) × K4}

theorem flight (d : Day y T B) (pose : Z ∈ j.poses)
    (m : ∀ t ∈ delta, (Z t).2 ∈ j.patch h)
    (i : ∀ t ∈ delta, j.Witness h (Z t).2 (q t))
    (s : Sample y cu (dayGauge y T B) A q) : j.Flight h Z q := by
  have r := k.traction.route.view s
  exact {
    pose := pose
    patch := m
    witness := i
    center := fun _ ht => by
      rw [k.spindle]
      obtain ⟨_,n,l⟩ := s.sector
      rw [(k.traction.tuned.labels n (l ht).1).center,
        (k.traction.tuned.labels n (l zero_mem_delta).1).center]
    stamp := fun _ ht => by rw [k.stamp]; exact (r.slip.widen d.dawn).move ht
    dw := fun _ => k.dw d r.toTrace
    arc := s.arc
    w := by unfold Yard.W; rw [k.wing]; exact r.w
    shine := by rw [k.wing]; exact r.shine.arc
    canvas := by rw [k.wing]; exact r.canvas.arc
    pol := by rw [k.wing]; exact r.pol
    ijac := k.ijac (i _ zero_mem_delta) r.toTrace
    hinge := by rw [k.wing]; exact r.hinge.arc
    tick := k.tick r.toTrace (fun _ ht => (k.witness.mp (i _ ht)).1) }

variable [Fares]

theorem mile (d : Day y T B) (pose : Z ∈ j.poses)
    (w : Trip p.A (dayScope y T B) A (Prod.snd ∘ Z))
    (back : ∀ x, Trip p.A (dayScope y T B) A x → x 0 ∈ j.patch h →
      (fun t => ((Z t).1,x t)) ∈ j.poses)
    (ht : t ∈ delta) (m : (Z t).2 ∈ j.patch h) :
    ∃ q, j.Mile h Z q := by
  obtain ⟨_,l⟩ := m.2.2
  have g := k.toFestival.climate.day_plan d
  have c := k.shows g w
  have m₀ := (c.patch ht).mp m
  obtain ⟨q,_,i,s⟩ := c.sample ht m l
  refine ⟨_,k.flight d pose (fun _ t => (c.patch t).mpr m₀) i s,
    fun e u edge r => ?_⟩
  let q' := Yard.reach e u ∘ q
  let x := (j.b.chart h).pos ∘ q'
  obtain ⟨s',m',l'⟩ := k.ride s m₀ (i _ zero_mem_delta) edge r
  have eq : Set.EqOn x ((cu).cart ∘ q') delta :=
    fun _ t => (k.witnesses s' l' t).2
  have i' : ∀ t ∈ delta, j.Witness h (x t) (q' t) :=
    fun _ t => (eq t).symm ▸ k.witnesses s' l' t
  have w' := k.rejoin g s' (k.pass m') eq
  have n : x 0 ∈ j.patch h := (eq zero_mem_delta).symm ▸ m'
  exact k.flight d (back x w' n) (fun _ t => ((k.shows g w').patch t).mpr n) i' s'

end Seat

section
open scoped XPay
omit [Heads] [Pen.Press] [Camera]

theorem Shelter.room (s : Shelter y p j.skin) :
    tiny y ≤ j.skin.cost ∧ tiny y ≤ j.skin.f ∧ tiny y ≤ j.route := by
  rw [Skin.cost,Yard.route,s.fee]
  change 2.10 * capRate y ≤ _ ∧ 2.10 * capRate y ≤ _ ∧ 2.10 * capRate y ≤ _
  rw [capRate_eq]
  refine ⟨?_,?_,?_⟩
  · xpay y.pos []
  · xpay y.pos []
  · exact le_of_eq (by ring)

omit [Flute] in
theorem Plan.shift (g : Plan y b s) (w : Trip b s A x)
    {d} (m : High (tiny y) d) :
    Trip b s A (fun t => x t + d) :=
  have v := g.visits w
  v.nudge v.fair.arc (v.arc.add (.const _)) (fun _ _ =>
    High.pair mem_disc_self (by rwa [add_sub_cancel_left]))

end

variable [Fares]

theorem Seat.short (k : Seat y p a j h) (d : Day y T B)
    (r : Arc x) (m : x 0 ∈ j.patch h) (e : Set.MapsTo x delta (disc j.route (x 0))) (σ) :
    Trip p.A (dayScope y T B) (fun _ => σ) x :=
  ((k.toFestival.climate.day_plan d).visits (.const σ (k.pass m))).nudge (.const _) r
    (fun _ ht => High.pair mem_disc_self (disc_anti k.hood.room.2.2 (e ht)))

namespace Festival
variable (k : Festival y p a)
include k
variable [Travel]

section
variable [ArcTheory] [ElemTheory] [MeridianTheory] [StaffTheory]
variable (d : Day y T B)
include d

theorem base [Finite ρ] (s : Shelter y p j.skin) {sky : Set (K → ρ → K)}
    (ar : ∀ q ∈ sky, Arc q) (con : ∀ σ, (fun _ => σ) ∈ sky)
    (e : j.poses = baseVenue y p.A T B sky) : j.Day := by
  have n (h) : Seat y p a j h := ⟨k,s⟩
  have g := k.climate.day_plan d
  constructor
  · rw [e]
    rintro _ ⟨r,w,_⟩
    exact (ar _ r).pair (g.visits w).arc
  · rw [e]
    exact fun h σ _ r m l => ⟨con σ,(n h).short d r m l _,(n h).hall_patch m⟩
  · rw [e]
    rintro _ _ ⟨r,w,m⟩ f
    have l := f.mono s.room.2.1
    exact ⟨r,g.shift w l,k.climate.hall_wide m (add_mem_disc l)⟩
  · intro h _ _ pose ht m
    obtain ⟨r,w,_⟩ := e ▸ pose
    exact (n h).mile d pose w (fun _ w' m' => e.symm ▸ ⟨r,w',(n h).hall_patch m'⟩) ht m

theorem day {j : Yard y.page (Fin 3)} (s : Shelter y p j.skin)
    (e : j.poses = venue y p.A T B) : j.Day := by
  have n (h) : Seat y p a j h := ⟨k,s⟩
  have g := k.climate.day_plan d
  constructor
  · rw [e]
    intro _ w
    exact (g.visits w).fair.arc.pair (g.visits w).arc
  · rw [e]
    exact fun h σ _ r m l => (n h).short d r m l σ
  · rw [e]
    exact fun w l => g.shift w (l.mono s.room.2.1)
  · intro h Z _ pose ht m
    exact (n h).mile d pose (show Z ∈ venue y p.A T B from e ▸ pose) (fun _ w' _ => e.symm ▸ w') ht m

end

end Festival

/-! ## Dyes

We only need native or stamp weather at their band. The flight
supplies label motions at least as narrow as dawn. This also
controls variation of the chirped leg payment.
-/

namespace Seat

variable {j : Yard y.page (Fin 3)}
variable (k : Seat y p a j h)
include k

omit [Fares] in
theorem deck (m : j.Witness h z u) (n : j.Witness h z v) :
    (w₀).Deck (p.picture h.band).gear u v := by
  obtain ⟨l,e⟩ := k.witness.mp m
  obtain ⟨l',e'⟩ := k.witness.mp n
  apply (k.traction.tuned.legal ((k.valid h.band).fits h.seat) (fun _ _ => rfl)).deck
  · rw [k.traction.full l]; exact ⟨1,one_pos,(map_one _).le⟩
  · exact ⟨zero_lt_one.trans_eq (k.traction.full l).symm,
      zero_lt_one.trans_eq (k.traction.full l').symm,e.trans e'.symm⟩

variable (d : Day y T B) (e : j.poses = venue y p.A T B)
include d e

omit [Heads] [Pen.Press] [Fares] in
theorem labels {Z q} (w : j.Flight h Z q) :
    Slipstream cu (dawn y) (Prod.fst ∘ Z) (Prod.fst ∘ q) := by
  obtain ⟨_,v,_⟩ := e ▸ w.pose
  exact ⟨v.fair.mono d.dawn,w.arc.fst,fun t ht => k.stamp ▸ w.stamp t ht⟩

variable [Travel]

omit [Fares]

omit [Heads] [Pen.Press] in
theorem dyeStamp {r f} (m : Stamp y cu h.band r f) (l : Duplicates j h (stampInk f)) :
    j.Dye h (stampInk f) where
  duplicate := l
  lifts := m.lifts.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.fst) (fun _ _ => trivial)
  arc w _ _ := k.traction.handoff.day_stamp (dawn_day y) m (k.labels d e w)
  hol σ _ _ _ _ u _ _ a n :=
    (k.traction.handoff.stamp m).hol (σ,u.1) (a.pair (.const _)) (fun _ t =>
      High.pair (disc_anti ((show (2.1:ℝ) = 2.10 by norm_num).symm ▸
        (show 2.10 * y.nextDialPrices.δ ≤ _ from k.hood.room.1)) (n t)) mem_disc_self)

variable [ElemTheory]

theorem dyeWrap {r f} (m : Native y cu h.band r f) (v : r ≤ 4) (l : Duplicates j h f) :
    j.Dye h (wrap j.b h f) where
  duplicate σ x g z₁ t u i u' i' := by
    unfold wrap
    rw [k.wing,(k.deck i i').leg,l σ x g z₁ t u i u' i']
  lifts := by
    unfold wrap; rw [k.wing]
    exact ((LiftsOn.const _).mul
      (k.traction.tuned.fine.joint.2.lifts.comp LiftsOn.id.snd (fun _ _ => trivial))).phase.mul m.lifts
  hol σ x _ _ _ u _ _ a n := (Arc.const _).mul
    ((k.traction.handoff.native m v).hol (σ,u.1,x) (a.pair (.const _)) (fun _ t =>
      High.pair (disc_anti ((show (2.1:ℝ) = 2.10 by norm_num).symm ▸
        (show 2.10 * y.nextDialPrices.δ ≤ _ from k.hood.room.1)) (n t)) mem_disc_self))
  arc {Z q} w x g := by
    have s := k.labels d e w
    unfold wrap; rw [k.wing]
    refine Arc.mul ?_
      (k.traction.handoff.day_native (dawn_day y) m v s _ (.const x))
    obtain ⟨r₁,r₂⟩ := k.room (dawn_day y)
    have b : 2 * (cu).fee + j.toll h ≤ (cu).fee + (dawn y).ang := by
      unfold dawn
      rlinear [r₂]
    have v₀ := (k.cart (w.witness _ zero_mem_delta)).1.isPure
    have dr := (k.traction.route.signature r₁ _ s.arc v₀ (fun _ ht =>
      High.mono (s.move ht 2) b) _ (Knot.two.price.of_abs_le (g.trans (le_abs_self _)))
        (.const x)).2.scale k.chirp.price
    rw [add_neg_cancel] at dr
    exact dr.arc.phase (fun _ ht => (dr.delta ht).price)

end Seat

/-! ## Calendar -/

variable [ArcTheory] [ElemTheory] [StaffTheory] [MeridianTheory] [Travel]

theorem Festival.staging (k : Festival y p a) : Staging y p a where
  outfit := k.outfit
  spindle := k.spindle
  hall g w _ := g.hall_trip k.climate w
  wide := k.climate.hall_wide
  lamp h _ := by rw [k.wing h]; exact k.lamp h
  patch s _ := Seat.hall_patch ⟨k,s⟩
  shows s _ _ _ g w _ := Seat.shows ⟨k,s⟩ g w
  hall_box _ n _ n' := k.climate.hall_box n n'
  box {_ j} s _ n _ n' d o := by
    intro _ _ f h
    have u : Seat y p a j h := ⟨k,s⟩
    have r := u.stroll n n' d o f
    have r' := u.stroll n' n d.sub_symm o.sub_symm (f.imp High.sub_symm Iff.symm)
    exact ⟨⟨r.patch,r'.patch⟩,fun _ => ⟨r'.shiny,r.shiny⟩⟩
  base d _ _ _ _ s := k.base d s
  day d _ s := k.day d s
  dyes d _ s e := ⟨Seat.dyeWrap ⟨k,s⟩ d e,Seat.dyeStamp ⟨k,s⟩ d e⟩

omit [Zoom] in
theorem calendar [CameraLaw] : Calendar where
  stage := Festival.staging
  launch _ _ r x := by
    choose a v using fun i => CameraLaw.album _ (r.picture i)
    exact ⟨a,r,x,v⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Wx.calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
