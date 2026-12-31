module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.QuietKeel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Wake
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.GlideGarterBuckle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCoda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Spark.Clearance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Reading the optical gate

Pointwise formulas on the glider pieces. In a quiet region
a light or flag reading can be made for *any* observer. We use
that strong correspondence both to fix the cutoffs exactly and to
test analyticity later, switching from the changing observers to
a well-controlled reading.

We pin optical velocities at their common gate. The wing velocity is
on the glider. For the tiled pencil we use the unwrapped
gradient: orthogonality to the ruling and small mismatch with
that ruling in full phase space. These are the inputs for the
angular gain (cf. ADS dann, rgeo, breact).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith RealArith
open ZoomCalc T.Glide DSL Silo Silo.Passport Stage Rotate

open Pen.Glass
open scoped Matrix

/-! ## A few facts in orthogonal geometry -/
section
variable [Zoom]

private theorem orthogonal (M : Wing.M4) {x y : K4} (h : x ⬝ᵥ y = 0) :
    ((M⁻¹)ᵀ *ᵥ x) ⬝ᵥ (M *ᵥ y) = 0 := by
  by_cases d : IsUnit M.det
  · rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ d, Matrix.one_mulVec, h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ d, Matrix.transpose_zero,
      Matrix.zero_mulVec, zero_dotProduct]

private theorem unit3 : (Wing.unit 3 : Coord K) = (0, 1) :=
  Prod.ext (by funext i; fin_cases i <;> rfl) rfl

private theorem grad_pos (f : Lens.Shot K) (z) :
    f.gradient z ⬝ᵥ difZ f.chart.pos z (0, 1) = 0 := by
  rw [← unit3]
  change _ ⬝ᵥ ((f.core z).col 3) = _
  rw [← Matrix.mulVec_single_one]
  apply orthogonal
  rw [dotProduct_single, unit3, mul_one]
  exact difZ_dir_zero ..

end

/-! ## The optical gate -/
variable [Request] [Design] [Forecast] [Block] [Zoom]
omit [Block] in
open D D.Clip in
private theorem narrow (y : Slip) : Price (100 * y.dialPrices.Δ) y.dial.Ldiam := by
  apply (ld_price y).price.mono
  simp only [span, Slip.dialPrices, Dial.fees, Dial.room, Dial.startupWidth, db, dgamma]
  split <;> eprice [y.pos]

variable [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]
variable (a : Take)

local notation "j" => a.b.hall
local notation "b" => a.b.hall.ann
local notation "w" => a.b.slip.dial
local notation "d" => due a

/-- Use the breezed half to read the gate. -/
abbrev deck (s : Sky) (e : Bool) := (a.costume (fee a)).sky.half e s

abbrev gate (s : Sky) := Gate (stave a.stave s)

abbrev vel (s : Sky) := Pen.Glass.V a.tau (base a.b.nom s) (stave a.stave s)

/-! ## Components

We may look at the tile gate or one of the wing gates.
Tile uses both components, wing just its own.
-/

def inkind : Ix → Tint
  | none => .flag
  | some _ => .light

def field : Ix → Half K → Coord K → K
  | none => fun f => f.flag
  | some _ => fun f => f.light

def Uses (i : Ix) (e : Bool) : Prop := i = none ∨ i = some e

def join : Ix → (Bool → K) → K
  | none, f => 1 - (1 - f false) * (1 - f true)
  | some e, f => f e

def send (s : Sky) (i : Ix) (x : K4) (e : Bool) : K :=
  let f := deck a s e
  Hammock.hammock.push f.win (field i f) x

/-- Read a velocity at the pose from heading, tile gradient and inverse metric. -/
def response : Ix → Bool → Wing.M4 → K4 → K4 → K4
  | none, e, g, _, f => g *ᵥ ((Wing.sign e : K) • f)
  | some _, _, _, k, _ => -k

abbrev head (e) := (a.half e 0).shot.head 0

abbrev grad (e) := (a.half e 0).shot.gradient

def sail (i : Ix) (e : Bool) (x : K4) (z : Coord K) : K4 :=
  response i e ((b).gCart x)⁻¹ (head a e z) (grad a e z)

/-- Local shot copying through quiet also transports optical data. -/
structure Helm (P : Paint) (dw : ℝ) : Prop extends Reef a P dw where
  copy (e s z) :
    Lens.Shot.Local (wind s).m (wind s).a
      (a.half e 0).shot (a.half e (s 2)).shot z (rig s e z) →
    let f := (deck a s e).shot
    let g := (a.half e 0).shot
    f.head 0 (rig s e z) = head a e z ∧ f.gradient (rig s e z) = grad a e z ∧
      f.g (f.chart.pos (rig s e z)) = g.g (g.chart.pos z)

namespace Helm
variable {a} {P : Paint} {dw : ℝ} (h : Helm a P dw)
variable {s : Sky} {i : Ix} {e : Bool} {z : Coord K} {x : K4}

include h

private theorem ready (s) :
    stave a.stave s = Half.stave (a.gear (fee a)).tiled (deck a s) :=
  congrFun h.dress.stave.symm s

private theorem legal (s) :
    (Half.stave (a.gear (fee a)).tiled (deck a s)).Legal
      (a.gear (fee a)) (base a.b.nom s) :=
  h.dress.entry.stave.legal s

private theorem cast (s) :
    Half.Cast (cleared (a.gear (fee a))) (a.gear (fee a)) (deck a s) :=
  h.dress.snap s

theorem push (s i e) : Hammock.PushLaw Hammock.hammock.toMechanism
    (deck a s e).win (field i (deck a s e)) := by
  apply ((h.cast s).window e).push
  cases i
  · exact (h.cast s).flag e
  · exact (h.cast s).light e

theorem formula (s i x) : gate a s i x = join i (send a s i x) := by
  rw [gate, h.ready]
  cases i
  · simp only [Gate, Half.stave, Half.makeStave, h.tiled, ite_true]
    rfl
  · rfl

theorem budget_gate (s i x) : Price 0 (gate a s i x) := by
  obtain ⟨lo, hi⟩ : gate a s i x ∈ Set.Icc 0 1 := by
    rw [gate, h.ready]
    cases i with
    | none => exact (h.legal s).sail.flag _
    | some e => exact ((h.legal s).wing e).chart.pad _
  exact Price.one.of_abs_le (by rw [abs_of_nonneg lo, abs_one]; exact hi)

theorem high (g : 1 / 8 < gate a s i x) :
    ∃ e z, Uses i e ∧ 1 / 16 < field i (deck a s e) z ∧ atSea a e s z = x := by
  cases i with
  | none =>
    rw [gate, h.ready, Gate] at g
    obtain ⟨e, z, p, _, l⟩ := (h.cast s).lift ((by norm_num : (0 : K) < 1 / 8).trans g)
    exact ⟨e, z, .inl rfl, by unfold field; karith [g, l], p⟩
  | some e =>
    rw [h.formula] at g
    have p := h.push s (some e) e
    unfold join send at g
    obtain ⟨z, r, _, l⟩ := p.witness ((by norm_num : (0 : K) < 1 / 8).trans g)
    exact ⟨e, z, .inr rfl, ((by norm_num : (1 : K) / 16 < _).trans g).trans_eq l, r⟩

theorem marked (g : 0 < field i (deck a s e) z) : Vis a P z := by
  cases i
  · exact h.flag (e := e) (i := s 2) g
  · exact h.lit (e := e) (i := s 2) g

theorem tone {x Y} (f : Foot a e x Y z) (s i) :
    field i (deck a s e) z = P (inkind i) (point a e x Y) := by
  cases i
  · exact h.flag_eq f (s 2)
  · exact h.light_eq f (s 2)

theorem bright (v : Vis a P z) (e k) : Stave.Bright ((a.half e k).ink z) :=
  ⟨9 / 10, by norm_num, by rw [map_div₀, map_ofNat, map_ofNat]; exact h.vivid v e k⟩

private theorem bearing (u : Uses i e) (g : 0 < field i (deck a s e) z) :
    let f := deck a s e
    vel a s i (atSea a e s z) =
      response i e (base a.b.nom s (atSea a e s z))⁻¹
        (f.shot.head 0 z) (f.shot.gradient z) := by
  have bright := h.bright (h.marked g) e (s 2)
  rw [vel, h.ready]
  dsimp only
  rcases u with rfl | rfl
  · let f := deck a s e
    unfold Pen.Glass.V velocity response
    apply congrArg (_ *ᵥ ·)
    have τ : f.tau = a.tau := h.clean.solo.tau e (s 2)
    change _ • (Sail.freq _ (f.win.pos z)) = _
    rw [(h.cast s).freq (e := e) g, τ, smul_smul, mul_div_cancel₀ _ h.tau_ne]
  · exact (V_pos ((h.legal s).wing e).chart (a := z) g).trans
      (congrArg Neg.neg ((h.cast s).dif (e := e) bright))

private theorem nominal (s e) : (deck a s e).shot.g = base a.b.nom s :=
  h.dress.entry.metric e s

theorem calm_nom (e) : (a.half e 0).shot.g = a.b.nom 0 := by
  have p := h.nominal (calm 0) e
  rw [base_calm, deck, Costume.sky_half_calm] at p
  exact p

/-! ## At the footprint -/

variable [Lens.Theory]

theorem reader (v : Vis a P z) (u : Uses i e)
    (g : 0 < field i (deck a s e) (rig s e z))
    (k : StillThrough a (1.1 * height a z)) :
    let x := (frame a e z).cart b
    vel a s i x = sail a i e x z := by
  have st := h.still v k
  obtain ⟨eh, eg, eq⟩ := h.copy e s z (h.copy_to s e v (st 0) (st _))
  change (deck a s e).shot.g (atSea a e s (rig s e z)) =
    (a.half e 0).shot.g ((a.half e 0).win.pos z) at eq
  rw [h.nominal, h.calm_nom, h.stationary v _ (st 0), k _ _ (by
    rw [h.frame_level v, abs_of_pos (h.high_pos v)]
    karith [h.high_pos v])] at eq
  have p := h.bearing u g
  dsimp only at p
  rw [eq, eh, eg, h.aboard s e v (st _)] at p
  exact p

section At
variable {v : View} (vs : v.Span a.b.hall) (vp : 0 < v.x)
variable (k : StillThrough a (1.1 * v.x))
include vs vp k

theorem send_wrong (vk : v.leg ≠ leg a e) (s i) : send a s i (v.cart b) e = 0 := by
  have p := h.push s i e
  apply ((p.bound _).1.eq_or_lt.resolve_right ?_).symm
  intro hp
  obtain ⟨z, q, _, l⟩ := p.witness hp
  exact vk (h.back vs vp k (h.marked (hp.trans_eq l)) q).2

variable (vk : v.leg = leg a e)
include vk

omit vp in
private theorem enter (m : 0 < P (inkind i) (point a e v.x v.Y)) (s) :
    let z := addr a e v
    Vis a P z ∧ 0 < field i (deck a s e) (rig s e z) ∧
      atSea a e s (rig s e z) = v.cart b := by
  have f := h.at_addr vs vk
  have l := h.marked (lt_of_lt_of_eq m (h.tone f s i).symm)
  have st := h.still l (f.x_eq.symm ▸ k)
  exact ⟨l, m.trans_eq (h.tone (f.rig s) s i).symm,
    (h.aboard s e l (st _)).trans (congrArg (View.cart b) (h.frame_addr vs vk))⟩

theorem send_right (s i) :
    send a s i (v.cart b) e = P (inkind i) (point a e v.x v.Y) := by
  have p := h.push s i e
  rcases (h.oiled.range (inkind i) (point a e v.x v.Y)).1.lt_or_eq with m | m
  · obtain ⟨_, l, q⟩ := h.enter vs k vk m s
    rw [← q]
    exact (p.lit l).trans (h.tone ((h.at_addr vs vk).rig s) s i)
  rcases (p.bound (v.cart b)).1.eq_or_lt with n | n
  · exact n.symm.trans m
  obtain ⟨z, q, _, l⟩ := p.witness n
  exact l.trans (h.tone (h.back vs vp k (h.marked (n.trans_eq l)) q).1 s i)

omit vp in
theorem velocity (u : Uses i e)
    (m : 0 < P (inkind i) (point a e v.x v.Y)) (s) :
    Vis a P (addr a e v) ∧
      vel a s i (v.cart b) = sail a i e (v.cart b) (addr a e v) := by
  obtain ⟨l, r, _⟩ := h.enter vs k vk m s
  have eq := h.reader l u r ((h.at_addr vs vk).x_eq.symm ▸ k)
  rw [h.frame_addr vs vk] at eq
  exact ⟨l, eq⟩
end At

/-- At the footprint, Gate does not depend on spectators. -/
theorem independent {v : View} (vs : v.Span j) (vp : 0 < v.x)
    (k : StillThrough a (1.1 * v.x)) (s t i) :
    gate a s i (v.cart b) = gate a t i (v.cart b) := by
  rw [h.formula, h.formula]
  apply congrArg
  funext e
  by_cases vk : v.leg = leg a e
  · rw [h.send_right vs vp k vk, h.send_right vs vp k vk]
  · rw [h.send_wrong vs vp k vk, h.send_wrong vs vp k vk]

/-! ## Exact plate -/

omit [Lens.Theory] in
theorem screen (s x) :
    Passport.band a.band s x = ((j).level x * (w).Δ ^ 3) ^ 2 := by
  rw [Passport.band, Function.comp_apply, h.band, h.wind_level]

private theorem both {s₀ : Sky} (g : 1 / 8 < gate a s₀ i x)
    (u : StillThrough a (1.1 * |(j).level x|)) (s t) :
    gate a s i x = gate a t i x ∧ vel a s i x = vel a t i x := by
  obtain ⟨e, z, p, m, q⟩ := h.high g
  obtain ⟨z, rfl⟩ := rig_onto s₀ e z
  have l := lt_trans (by norm_num : (0 : K) < 1 / 16) m
  obtain ⟨r, n, c⟩ := h.ashore (u (s₀ 2)) (h.marked l) q
  let v := frame a e z
  have vp : 0 < v.x := h.high_pos (z := z) r
  have vs := h.span r e
  have k : StillThrough a (1.1 * v.x) := by
    rw [← n, abs_of_pos (h.high_pos r)] at u
    exact u
  rw [← c]
  refine ⟨h.independent vs vp k s t i, ?_⟩
  have T := h.velocity vs k rfl p (l.trans_eq (h.tone ((h.foot e z).rig s₀) s₀ i))
  exact (T s).2.trans (T t).2.symm

theorem steady [Pen.Glass.Theory] (u : StillThrough a (2 * |(j).level x|)) (p s t i) :
    (glass a s).χ i (x, p) = (glass a t).χ i (x, p) ∧
      (glass a s).I i (x, p) = (glass a t).I i (x, p) := by
  have k : StillThrough a (1.1 * |(j).level x|) :=
    fun v y l => u v y (l.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  have map (i : Ix) : i.map (Equiv.refl _) = i := by cases i <;> rfl
  have c : Pen.Glass.Compat (Equiv.refl _) (fun _ => 1) a.tau
      (base a.b.nom t) (stave a.stave t) (Passport.band a.band t) x p
      (base a.b.nom s) (stave a.stave s) (Passport.band a.band s) x p := by
    refine ⟨rfl, fun _ => one_pow _, fun i => ?_⟩
    rw [map]
    by_cases g : ∃ z, 1 / 8 < gate a z i x
    · obtain ⟨_, g⟩ := g
      obtain ⟨e, r⟩ := h.both g k s t
      rw [one_mul]
      exact .inr ⟨e, (h.screen _ _).trans (h.screen _ _).symm, congrArg (p ⬝ᵥ ·) r⟩
    · push Not at g
      exact .inl ⟨g _, g _⟩
  have eq := Pen.Glass.Theory.rotate c i
  rw [map, one_mul] at eq
  exact eq

end Helm

/-! ## Tube with high root gate -/

structure Tube (X : ℝ) (u : K → K4) : Prop where
  anchor : ∃ x₀, ExactPrice X (max |x₀| (w).a) ∧
    ∀ t ∈ delta, High (X + 100 * d) (u t 2 - x₀)
  path : Spark.Soft (100 * d) u
  quiet {t} : t ∈ delta → StillThrough a (2 * |u t 2|)
  pocket {t} : t ∈ delta → u t ∈ (b).pocketBand

abbrev place (a : Take) (e : Bool) (n : K) (u : K → K4) := seat a e n ∘ u

structure Check (P : Paint) (X : ℝ) (u : K → K4) (i : Ix)
    (e : Bool) (n : K) : Prop extends
    Scan a e X (place a e n u) where
  probe : Tube a X u
  uses : Uses i e
  kn : Turn n
  pos {t} : t ∈ delta → 0 < u t 2
  marker {t} : t ∈ delta →
    0 < P (inkind i) (point a e (u t 2) (lifted a n (u t)))

namespace Helm

variable {a} {P : Paint} {dw X : ℝ} {u : K → K4}
variable (h : Helm a P dw) (m : Tube a X u)

include h m

private theorem depth_price {t} (ht : t ∈ delta) (l : 0.9 * (w).a ≤ u t 2) :
    ExactPrice X (u t 2) := by
  obtain ⟨x, p, dx⟩ := m.anchor
  have p0 := h.depthBase
  have N := p0.trans_le (le_max_right |x| _)
  have dx : High X (2 * (u t 2 - x)) :=
    ((Price.ofNat 2).mul_high (dx t ht)).mono (by rarith [h.nonneg])
  obtain ⟨L, R⟩ := abs_lt.mp ((dx.abs_lt p.low).trans_eq (abs_of_pos N))
  apply comparable p N
  · rcases le_total |x| (w).a with e | e
    · rw [max_eq_right e]; karith [l, p0]
    rw [max_eq_left e] at *
    rcases abs_choice x with k | k
    · karith [L, k]
    · karith [R, k, l, p0]
  · karith [R, (le_abs_self x).trans (le_max_left _ (w).a), N]

theorem check [Lens.Theory] [ArcTheory] {t} (ht : t ∈ delta)
    {i s} (g : 1 / 8 < gate a s i ((b).pocketChart (u t))) :
    ∃ e n, Check a P X u i e n := by
  obtain ⟨e, z, k, g, c⟩ := h.high g
  have l := h.marked ((by norm_num : (0 : K) < 1 / 16).trans g)
  obtain ⟨n, r, kn, p, f⟩ := h.anchor (m.pocket ht) (m.quiet ht) l c
  obtain rfl := (h.depth_price m ht ((h.bounds l).1.trans_eq f.x_eq)).uniq p.price
  have bright := g.trans_eq (h.tone f s i)
  let v := place a e n u
  obtain ⟨_, _, dX⟩ := m.anchor
  have dx (t') (ht' : t' ∈ delta) := (dX t' ht').sub_trans (dX t ht).sub_symm
  have dy (t') (ht' : t' ∈ delta) :
      High (100 * d) (lifted a n (u t') - lifted a n (u t)) := by
    rw [lifted, lifted, add_sub_add_right_eq_sub]
    exact ((m.path.2 t' ht').sub_trans (m.path.2 t ht).sub_symm).apply 3
  have scan : Scan a e X v := by
    refine p.scan h.toGauge (fun _ _ => rfl)
      (fun t' ht' => arc_move p.arc9 ((dy t' ht').mono (by rarith [h.nonneg])) (by norm_num))
      (fun t' ht' => seat_x.symm ▸ dx t' ht') ⟨m.path.1.add (.const _), fun t' ht' => ?_⟩
    change High _ ((u t' + _) - (u 0 + _))
    rw [add_sub_add_right_eq_sub]
    exact m.path.2 _ ht'
  refine ⟨e, n, scan, m, k, kn, fun ht' => (p.stays h.toGauge (dx _ ht')).pos, ?_⟩
  intro t' ht'
  have D := h.keeps_paint p (dx t' ht') (dy t' ht') (inkind i)
  have c : ExactPrice 0 ((1 : K) / 16) := by
    simpa only [map_div₀, map_one, map_ofNat] using
      ExactPrice.real (c := 1 / 16) (by norm_num)
  karith [bright, (abs_lt.mp ((D.abs_lt c.low).trans_eq (abs_of_pos (by norm_num)))).1]

end Helm

namespace Check
variable {a} {P : Paint} {dw X : ℝ} {u : K → K4} {i : Ix} {e : Bool} {n t : K}
local notation "view" => place a e n u
local notation "label" => addr a e ∘ view
variable (m : Check a P X u i e n) (h : Helm a P dw)
include m h

theorem depth_price (ht : t ∈ delta) : ExactPrice X (u t 2) := by
  have D := (m.depth t ht).mono (show X ≤ _ by rarith [h.nonneg])
  simpa only [add_sub_cancel, Function.comp_apply, place, seat_x] using m.price.add D

theorem cart (ht : t ∈ delta) : (view t).cart b = (b).pocketChart (u t) :=
  h.seat_cart _ (m.probe.pocket ht) m.kn

variable [Lens.Theory]

theorem reads (ht : t ∈ delta) (s) :
    Vis a P (label t) ∧
      vel a s i ((b).pocketChart (u t)) = sail a i e ((b).pocketChart (u t)) (label t) := by
  rw [← m.cart h ht]
  exact h.velocity (m.span ht) (m.quiet ht) rfl m.uses (seat_x.symm ▸ m.marker ht) s

theorem gate_arc [ArcTheory] [GenericTheory] (s : K → Sky) :
    Arc (fun t => gate a (s t) i ((b).pocketChart (u t))) := by
  have p {t} (ht : t ∈ delta) : 0 < (view t).x := seat_x.symm ▸ m.pos ht
  have comp (k) : Arc (fun t => send a (s t) i ((b).pocketChart (u t)) k) := by
    by_cases vk : leg a e = leg a k
    · let g : Scan a k X view := { m.toScan with leg := fun _ => vk }
      refine (g.paint h.toGauge (inkind i)).congr fun t ht => ?_
      rw [← m.cart h ht, h.send_right (m.span ht) (p ht) (m.quiet ht) vk]
      exact congrArg _ (h.at_addr (m.span ht) vk)
    · refine (Arc.const 0).congr fun t ht => ?_
      rw [← m.cart h ht, h.send_wrong (m.span ht) (p ht) (m.quiet ht) vk]
  simp_rw [h.formula]
  cases i with
  | some k => exact comp k
  | none =>
    exact (Arc.const 1).sub (((Arc.const 1).sub (comp false)).mul ((Arc.const 1).sub (comp true)))

omit [Lens.Theory]

private theorem screen (ht : t ∈ delta) (s) :
    Passport.band a.band s ((b).pocketChart (u t)) =
      (u t 2 * (w).Δ ^ 3) ^ 2 := by
  rw [h.screen, h.chart_level (m.probe.pocket ht)]

theorem band_arc (s : K → Sky) :
    Arc (fun t => Passport.band a.band (s t) ((b).pocketChart (u t))) :=
  (((m.probe.path.1.apply 2).mul (.const _)).pow 2).congr fun _ ht => (m.screen h ht _).symm

theorem band_price (ht : t ∈ delta) (s) :
    ExactPrice (2 * X + 6 * d) (Passport.band a.band s ((b).pocketChart (u t))) := by
  have p : ExactPrice d (w).Δ := ExactPrice.mon _
  rw [m.screen h ht, show 2 * X + 6 * d = 2 * (X + 3 * d) by ring]
  exact_mod_cast ((m.depth_price h ht).mul (p.pow 3)).pow 2

end Check

open D.Clip Passage

def ratio (a : Take) (e : Bool) (x : K) : K :=
  Wing.sign e * (drum a).gain x

/-! ## Differentiate along the glider -/

namespace Helm
variable {a} {P : Paint} {dw : ℝ} (h : Helm a P dw)
variable {e : Bool} {z : Coord K} {q : K4} {n : K}
include h

private theorem row (v : Vis a P z) (kn : Turn n)
    (f : frame a e z = seat a e n q) :
    q ∈ strip b ∧ ∀ t : K,
      frame a e (z.1, z.2 + t) =
        seat a e n (move b q ((b).a * (t * ratio a e (q 2)))) := by
  have x : height a z = q 2 := (congrArg View.x f).trans seat_x
  have u := h.span v e
  have sq : q ∈ strip b := h.spray.near (x ▸ u.1)
  refine ⟨sq, fun t => ?_⟩
  let Y := (frame a e (z.1, z.2 + t)).Y
  have g : frame a e (z.1, z.2 + t) = (frame a e z).bend b Y :=
    (h.circuit e).frame_bend u _
  have st : (frame a e z).q ∈ strip b := by rw [f]; exact shift_mem sq ..
  have dx : Y - (frame a e z).Y = (b).a * (t * ratio a e (q 2)) := by
    rw [← x]
    change angle a e (height a z) _ - angle a e (height a z) _ = _
    unfold angle Drum.angle ratio
    ring
  rw [g, bend h.reg st, dx, f]
  dsimp only [seat]
  rw [move_shift h.reg sq _ _ kn]

theorem heading_dif (v : Vis a P z) :
    difZ (a.half e 0).win.pos z (0, 1) = head a e z :=
  (h.dress.calm 0).dif (h.bright v e 0)

theorem heading [ArcTheory] (v : Vis a P z) (kn : Turn n)
    (f : frame a e z = seat a e n q)
    (u : StillThrough a (1.1 * (q 2))) :
    head a e z = ratio a e (q 2) • kc b q := by
  rw [← h.heading_dif v]
  obtain ⟨sq, g⟩ := h.row v kn f
  have p : 0 < q 2 :=
    (h.high_pos v).trans_eq ((congrArg View.x f).trans seat_x)
  apply HasDifZ.difZ
  refine HasDifZ.congr ?_ (h.seen.germ (h.shows v e 0))
  refine ((curve h.reg sq).dir_smul _).congr_line (Filter.Eventually.of_forall fun t => ?_)
  have st : z + t • (0, 1) = (z.1, z.2 + t) := by ext <;> simp
  rw [zero_add, smul_eq_mul, smul_eq_mul, mul_one, st, Function.comp_apply, g]
  have bd := Passage.band h.reg (move_mem h.reg sq ((b).a * (t * ratio a e (q 2))))
  rw [observed, Viewer.pos, h.seat_cart e bd kn]
  exact ((h.projects 0).near (by
    rw [h.chart_level bd, move_x h.reg sq, abs_of_pos p]; karith [p]) (u _)).symm

theorem ratio_exact (e x) : ExactPrice 0 (ratio a e x) := by
  simpa only [zero_add, ratio] using (sign_exact e).mul (h.vol x)

variable [ArcTheory]

theorem null (hq : q ∈ (b).pocketBand) :
    kc b q ⬝ᵥ ((b).gCart ((b).pocketChart q) *ᵥ kc b q) = 0 := by
  have m := h.reg.null (q := (b).pocket q) hq
  rw [Spine.pilot_cart_pair, jac_mulVec (h.reg.pilot_chart hq)] at m
  exact (mul_eq_zero.mp m).resolve_left (inv_ne_zero (pow_ne_zero _ h.reg.len.pos.ne'))

theorem orthog (hq : q ∈ (b).pocketBand) (v : Vis a P z)
    (hh : head a e z = ratio a e (q 2) • kc b q) (i) :
    sail a i e ((b).pocketChart q) z ⬝ᵥ ((b).gCart ((b).pocketChart q) *ᵥ kc b q) = 0 := by
  cases i
  · have e0 : grad a e z ⬝ᵥ head a e z = 0 := by
      rw [← h.heading_dif v]; exact grad_pos (a.half e 0).shot z
    rw [hh, dotProduct_smul, smul_eq_mul] at e0
    rw [sail, response,
      ← (h.reg.cart_symm (x := (b).pocketChart q) (h.reg.toCharted.into hq)).inv.eq]
    apply orthogonal
    rw [smul_dotProduct, (mul_eq_zero.mp e0).resolve_left (h.ratio_exact ..).low.ne_zero, smul_zero]
  · rw [sail, response, hh, neg_dotProduct, smul_dotProduct, h.null hq, smul_zero, neg_zero]

end Helm

structure Paper (P : Paint) (dw : ℝ) : Prop extends Helm a P dw, License a P dw where
  marks {e X v} : Scan a e X v →
    (∀ t ∈ delta, Vis a P (addr a e (v t))) →
    Arc (fun t => head a e (addr a e (v t))) ∧ Arc (fun t => grad a e (addr a e (v t)))

/-! ## Tiled comparison -/

def inverse (q : K4) := ((b).gCart ((b).pocketChart q))⁻¹

namespace Paper
variable {a} {P : Paint} {dw X : ℝ} (h : Paper a P dw)
variable {e : Bool} {z : Coord K} {c : K}
include h

private def tilt (a : Take) (e : Bool) (z : Coord K) :=
  (spindleBare a e 0).fringe.tilt z.1

private theorem tilt_exact (z) : ExactPrice 0 (tilt a e z) := by
  rw [tilt, h.cut.fringe]
  have l := Wheel.tilt_close h.cut.phase (height a z)
  apply comparable ExactPrice.one zero_lt_one
  · change 1 ≤ 2 * ((wheel _).tilt _ _ _ (height a z))
    karith [(abs_le.mp l).1]
  · change (wheel _).tilt _ _ _ (height a z) ≤ 2 * 1
    karith [(abs_le.mp l).2]

variable [GenericTheory]

private theorem mismatch (g : Engaged a z c) (p : ExactPrice X (height a z)) (e) :
    Price (X + 3.9 * d)
      (tilt a e z • grad a e z - frequency a z • (ray a e 0 z).2) := by
  have s : Price (X + ↑(4 : ℕ) * d) (slack a.b c) :=
    (h.center g.post p).price.mul ((ExactPrice.mon d).pow 4).price
  have err := h.dialed.gradient e 0 g
  rw [tilt, show grad a e z = (spindleBare a e 0).shot.gradient z by rw [← h.bare]; rfl]
  rw [← Cart.price_size]
  apply ((h.pay.mul s).mono (by norm_num; rarith)).of_abs_le
  rw [abs_of_nonneg (Cart.size_nonneg _)]
  exact err.trans (le_abs_self _)

private theorem error (g : Engaged a z c) (p : ExactPrice X (height a z)) (e) :
    let M := (a.b.nom 0 ((a.half e 0).win.pos z))⁻¹
    Price (X + 3.9 * d) ((tilt a e z) • (M *ᵥ grad a e z) + head a e z) := by
  have hd := h.dialed.head e 0 g
  rw [← h.bare] at hd
  have x := h.cut.ride g e 0
  rw [← h.bare] at x
  have xp : (a.half e 0).win.pos z = (ray a e 0 z).1 := x
  unfold Geod.vel at hd
  change head a e z = _ at hd
  rw [← xp] at hd
  have B := (h.paid.healthy 0 ((a.half e 0).win.pos z)).inv_price.mulVec (h.mismatch g p e)
  rw [zero_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul] at B
  rw [hd, smul_neg]
  rwa [sub_eq_add_neg] at B

theorem split {q}
    (g : Engaged a z c) (p : ExactPrice X (height a z))
    (M : a.b.nom 0 ((a.half e 0).win.pos z) = (b).gCart ((b).pocketChart q))
    (hh : head a e z = ratio a e (q 2) • kc b q) (i) :
    ∃ k : K, ExactPrice 0 k ∧
      Price (X + 3.9 * d) (sail a i e ((b).pocketChart q) z - k • kc b q) := by
  have r := h.ratio_exact e (q 2)
  cases i with
  | some _ =>
    refine ⟨_, r.neg, ?_⟩
    rw [sail, response, hh, neg_smul, sub_self]
    exact .zero
  | none =>
    have l := h.tilt_exact (e := e) z
    have p0 : ExactPrice 0 ((Wing.sign e : K) * (tilt a e z)⁻¹) := by
      simpa only [neg_zero, zero_add] using (sign_exact e).mul l.inv
    have fee := (p0.mul r).neg
    rw [zero_add] at fee
    refine ⟨_, fee, ?_⟩
    have n := h.error g p e
    rw [M, hh] at n
    dsimp only at n
    have F := p0.price.smul n
    rw [zero_add, smul_add, smul_smul, inv_mul_cancel_right₀ l.low.ne_zero, smul_smul] at F
    rw [sail, response, Matrix.mulVec_smul, neg_smul, sub_neg_eq_add]
    exact F

/-! ## Slow variation

For this cheaper variation test one doesn't even need
continuation in complex arcs: read the two addresses, and
use label and label-scale proximity in the sharp estimates
on headings and gradients.
-/

theorem grad_price (g : Engaged a z c) (e) : Price (-0.1 * d) (grad a e z) := by
  have n := (h.dialed.clock e 0 g).pointers
  rw [← h.bare] at n
  exact (Cart.price_size.mp (h.pay.of_abs_le
    ((abs_of_nonneg (Cart.size_nonneg _)).trans_le (n.trans (le_abs_self _))))).fst

theorem slowly (e) {y}
    (g : Engaged a z c) (f : Engaged a y c)
    (tz : Still j (a.b.nom 0) z.1) (ty : Still j (a.b.nom 0) y.1)
    {p : ℝ} (dZ : Price p (z - y)) (dF : Price p (frequency a z - frequency a y)) :
    Price (-0.1 * d + p) (grad a e z - grad a e y) ∧
      Price (-0.1 * d + p) (head a e z - head a e y) := by
  have n := (h.dialed.sharp e g f tz ty).pointers
  rw [← h.bare] at n
  have P := h.pay.mul ((Cart.price_size.mpr dZ).add dF.abs)
  have t := Cart.price_size.mp (P.of_abs_le
    ((abs_of_nonneg (Cart.size_nonneg _)).trans_le (n.trans (le_abs_self _))))
  exact ⟨t.fst, t.snd.snd⟩

omit [GenericTheory]

variable [ArcTheory]

theorem rate : Rate (4 * d) (b).pocketBand (inverse a) := by
  have n := h.nonneg
  have c := h.reg.chart_reg.comp (pocket_rate (U := (b).pocketBand) h.reg)
    (fun _ hq => hq) n
  have I := h.reg.cart_inv_reg.comp_shift c (fun _ hq => h.reg.toCharted.into hq)
    (by positivity) n
  rw [show 4 * d = 2 * d + d + d by ring]
  exact I

end Paper

namespace Check
variable [Lens.Theory]
variable {a} {P : Paint} {dw X : ℝ} {u : K → K4} {i : Pen.Glass.Ix} {e : Bool} {n t : K}
local notation "view" => place a e n u
local notation "label(" t ")" => addr a e (view t)
variable (m : Check a P X u i e n) (h : Paper a P dw)
include m h

private theorem lit (ht : t ∈ delta) : Vis a P label(t) :=
  (m.reads h.toHelm ht 0).1

omit [Lens.Theory] in
private theorem height_eq (ht : t ∈ delta) : height a label(t) = u t 2 :=
  (m.high h.toGauge ht).trans seat_x

private theorem still (ht : t ∈ delta) : Still j (a.b.nom 0) label(t).1 :=
  h.still (m.lit h ht) ((m.high h.toGauge ht).symm ▸ m.quiet ht) _

private theorem site : ∃ c, ∀ t ∈ delta, Engaged a label(t) c := by
  obtain ⟨c, _, g⟩ := (h.framed (m.lit h zero_mem_delta) e).2
  refine ⟨c, fun t ht => ⟨?_, (h.engaged (m.lit h ht)).choose_spec.lap⟩⟩
  change spindleGuard _ _ (height ..) _ at g ⊢
  rw [m.high h.toGauge zero_mem_delta] at g
  rw [m.high h.toGauge ht]
  exact h.stays g m.price ((m.depth t ht).mono (by rarith [h.nonneg]))

variable [ArcTheory] [GenericTheory]

private theorem motion (narrow : 100 * d ≤ X)
    (ht : t ∈ delta) (dQ : High (4 * X) (u t - u 0)) :
    Price (3 * X - 20 * d) (grad a e label(t) - grad a e label(0)) ∧
      Price (3 * X - 20 * d) (head a e label(t) - head a e label(0)) := by
  have n0 := h.nonneg
  obtain ⟨_, g⟩ := m.post
  have dV : High (4 * X) ((view t).q - (view 0).q) := by
    change High _ ((u t + _) - (u 0 + _))
    rwa [add_sub_add_right_eq_sub]
  have dx : High (X + 3 * X) ((view t).x - (view 0).x) :=
    (dV.apply 2).mono (by rarith)
  have r : 16 * d ≤ 3 * X := by rarith [narrow, n0]
  have dc := h.addr_moves (m.span zero_mem_delta) (m.leg zero_mem_delta)
    (m.span ht) (m.leg ht) g m.price r dx (dV.mono (by rarith [narrow, n0]))
  have df : Price (3 * X - 16 * d) (frequency a label(t) - frequency a label(0)) := by
    unfold frequency
    rw [← h.gain]
    change Price _ ((drum a).gain (height ..) - (drum a).gain (height ..))
    rw [m.high h.toGauge ht, m.high h.toGauge zero_mem_delta]
    exact (h.gain_moves g m.price r dx).price
  obtain ⟨_, engage⟩ := m.site h
  obtain ⟨pg, ph⟩ := h.slowly e (engage _ ht) (engage _ zero_mem_delta)
    (m.still h ht) (m.still h zero_mem_delta) dc.price df
  exact ⟨pg.mono (by linarith only [n0]), ph.mono (by linarith only [n0])⟩

private theorem slow (narrow : 100 * d ≤ X)
    (ht : t ∈ delta) (dQ : High (4 * X) (u t - u 0)) :
    Price (2 * X + 6 * d)
      (sail a i e ((b).pocketChart (u t)) label(t) -
       sail a i e ((b).pocketChart (u 0)) label(0)) := by
  obtain ⟨pg, ph⟩ := m.motion h narrow ht dQ
  have p := h.rate
  have n0 := h.nonneg
  cases i with
  | some _ =>
    rw [sail, response, sail, response, ← neg_sub']
    exact ph.neg.mono (by rarith [n0, narrow])
  | none =>
    have D := (p.high_diff (m.probe.pocket zero_mem_delta) dQ
      (by rarith [n0, narrow])).price
    have F := D.mulVec (h.grad_price (h.engaged (m.lit h zero_mem_delta)).choose_spec e)
    have B := (p.price (m.probe.pocket ht)).mulVec pg
    have l : Price (2 * X + 6 * d) (inverse a (u t) *ᵥ grad a e label(t) -
        inverse a (u 0) *ᵥ grad a e label(0)) := by
      rw [Matrix.sub_mulVec] at F
      rw [Matrix.mulVec_sub] at B
      exact (B.mono (by rarith [n0, narrow])).sub_trans (F.mono (by linarith only [n0, narrow]))
    have c := (sign_exact e).price.smul l
    rw [zero_add] at c
    rw [sail, response, sail, response, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub]
    exact c

section
omit [GenericTheory]

private theorem sail_arc : Arc (fun t => sail a i e ((b).pocketChart (u t)) label(t)) := by
  obtain ⟨ah, ag⟩ := h.marks m.toScan fun _ => m.lit h
  cases i
  · have q := (h.rate.hol (u 0) (m.probe.pocket zero_mem_delta))
      m.probe.path.1 (fun _ ht => High.mono (m.probe.path.2 _ ht) (by rarith [h.nonneg]))
    exact q.mulVecZ ((Arc.const _).smul ag)
  · exact ah.neg

private theorem course (ht : t ∈ delta) :
    head a e label(t) = ratio a e (u t 2) • kc b (u t) :=
  h.heading (m.lit h ht) m.kn (m.at_addr h.toGauge ht) ((seat_x : (view t).x = u t 2) ▸ m.quiet ht)

end

theorem grip (s : K → Sky) (narrow : 100 * d ≤ X) :
    Grip b X d u (fun t => vel a (s t) i ((b).pocketChart (u t))) where
  arc := (m.sail_arc h).congr fun _ ht => (m.reads h.toHelm ht _).2.symm
  orthog t ht := by
    rw [(m.reads h.toHelm ht _).2]
    exact h.orthog (m.probe.pocket ht) (m.lit h ht) (m.course h ht) i
  split := by
    refine ⟨0, ⟨by linarith only [h.nonneg], by linarith only [h.nonneg]⟩,
      fun t ht => ?_⟩
    rw [(m.reads h.toHelm ht _).2]
    refine h.split (h.engaged (m.lit h ht)).choose_spec
      ((m.height_eq h ht).symm ▸ m.depth_price h.toHelm ht) ?_ (m.course h ht) i
    rw [h.stationary (m.lit h ht) e (m.still h ht), m.at_addr h.toGauge ht, m.cart h.toHelm ht]
    apply m.probe.quiet ht
    rw [h.chart_level (m.probe.pocket ht)]
    karith [abs_nonneg (u t 2)]
  slow dQ t ht := by
    refine ⟨1, .one, ?_⟩
    rw [one_smul, (m.reads h.toHelm ht _).2, (m.reads h.toHelm zero_mem_delta _).2]
    exact m.slow h narrow ht (dQ _ ht)

end Check

variable {a} [ArcTheory] [GenericTheory] [Lens.Theory] [Pen.Glass.Theory]
  [TransferTheory] [FilterTheory] [D.Geo.Echo.SlideTheory]

theorem Paper.wake {P dw} (h : Paper a P dw) : Wake a where
  echoBare := h.bare_walk
  echo := h.echoes
  still u := h.steady u
  grip := by
    dsimp only
    intro _ q F X x u hF p arc path s
    refine ⟨fun i => ?_⟩
    dsimp only
    by_cases g : ∃ t ∈ delta, 1 / 8 < gate a (s t) i ((b).pocketChart (u t))
    · obtain ⟨t, ht, g⟩ := g
      change 1000 * d ≤ F at hF
      have tube : Tube a X u := {
        anchor := ⟨x, p, fun t ht => (path t ht).2.2.2.mono (by rarith [h.nonneg, hF])⟩
        path := ⟨arc, fun t ht => (path t ht).2.2.1.mono (by rarith [h.nonneg, hF])⟩
        pocket := fun ht => (path _ ht).2.1
        quiet := fun {t} ht v y hy => q v y (hy.trans (by
          karith [(path t ht).1, abs_nonneg (u t 2)])) }
      obtain ⟨e, n, m⟩ := h.check tube ht g
      right
      refine ⟨m.gate_arc h.toHelm s, fun _ _ => h.budget_gate ..,
        m.band_arc h.toHelm s, fun _ ht => m.band_price h.toHelm ht _, m.grip h s ?_⟩
      apply Price.le _ (m.depth_price h.toHelm ht).low
      have l := (Price.ofNat 3).mul (narrow a.b.slip)
      rw [zero_add] at l
      exact l.of_abs_le ((path t ht).1.trans (le_abs_self _))
    · left
      push Not at g
      exact g

end

/-! ## Contract -/

section
open ZoomCalc T.Glide DSL Silo Silo.Passport Stage Rotate

variable [Request] [Design] [Forecast] [Block] [Spindle] [T.Ridge] [Loop] [Cap]
variable [FlightTheory] [Cinema] [PiecerAll] [Show]

section
variable [Zoom] {a : Take} {P : Paint} {dw : ℝ}

variable [ArcTheory]

private theorem helm (h : Reef a P dw) : Helm a P dw := by
  refine ⟨h, ?_⟩
  intro e s z localize
  have id (u : Iso) : Iso.ident.trans u = u := by
    apply Iso.ext
    · simp
    · simp [Iso.pos]
  have say := localize.breeze Iso.ident (wind s)
  simp only [id, Iso.trans_symm, Half.breeze_ident, Iso.m_ident, Iso.a_ident] at say
  have eq := say.selfsame (h.solo e 0) ((h.dress.snap s).shot e)
  exact ⟨eq.head.symm, eq.gradient.symm, eq.g.symm⟩

variable [GenericTheory] [Lens.Theory]

/-- The same test through ink serves for signature and both pointers. -/
private theorem probe (h : Helm a P dw) (g : Bound a (fee a)) {e X v}
    (scan : Scan a e X v) (vis : ∀ t ∈ delta, Vis a P (addr a e (v t))) :
    let z := fun t => addr a e (v t)
    Arc (fun t => signature (wing a e 0) (z t)) ∧
      Arc (fun t => head a e (z t)) ∧ Arc (fun t => grad a e (z t)) := by
  intro z
  have along := g.along (e := e) (scan.slim h.toGauge) (fun _ ht => h.vivid (vis _ ht) e 0)
  have solo := Lens.Shot.lowCap (h.solo e 0)
  have test := (Lens.valid ..).probes (fun _ _ => solo) along
  refine ⟨test.slope.pair test.g, ?_, ?_⟩
  · let k : K4 := Pi.single 3 1
    refine (test.core.mulVecZ (.const k)).congr fun t ht => ?_
    dsimp only [k]
    rw [Matrix.mulVec_single_one, ← h.heading_dif (vis _ ht), ← unit3]
    rfl
  · exact Spark.gradient_arc (fun _ _ => solo) along

private theorem paper (h : Reef a P dw) (g : Bound a (fee a)) :
    Paper a P dw := {
  toHelm := helm h
  smooth := fun e => Sweep.Smooth.of_quality ((Lens.valid ..).quality (h.solo e 0)).warp 0
  trace := fun scan vis => (probe (helm h) g scan vis).1
  marks := fun scan vis => (probe (helm h) g scan vis).2
}

end

variable [Aperture] [Vista] [Bell] [Rider]
variable [Fit] [Shuttle] [Cash] [Lining] [Cellar] [Encore] [Ember] [Film] [Chock]
variable [ArcTheory] [GenericTheory] [Lens.Theory] [Pen.Glass.Theory]
  [TransferTheory] [FilterTheory] [D.Geo.Echo.SlideTheory]
variable [Garter]

theorem provideEcho : Echo where
  wake := by
    intro _ _ _ _ p a ok fly valid
    obtain ⟨P, h⟩ := reef ok valid fly
    refine (paper h ?_).wake
    obtain ⟨i, r, event⟩ := valid.event
    have hs : (Stagebill.mk i a.b r).OK p := event
    exact Garter.bound ok hs fly ⟨valid.plays, rfl, (Cash.audit ok hs).base ..⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Armor.provideEcho

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
