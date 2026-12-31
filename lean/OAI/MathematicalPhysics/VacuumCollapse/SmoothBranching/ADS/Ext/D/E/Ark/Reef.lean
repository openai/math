module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareShimmer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Height
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Kinnear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Splitting the total metric; paying for vacuum and jet

This is how we enforce exact charge at the end of the chamber calculation
(ADS `dann`).

* Inputs: `Afloat`. Final configuration Y with Porch discrepancy
  already small at the shallower order. Paint the total and split back (Z).
* Not a new oscillator fixpoint. But both configurations suit the
  finishing procedure (`Packed`).
* Stability: readouts remain close at the shallower order
  (`changed`). Deep identity of readouts, and symmetries (by Tour).
* `candle`: optical homotopy from Kinnear on Z, at every load.
  Budgeting for each homotopy and for comparison across a toggle,
  with the nominal and actual bed both available.
* `plump`: metric guarantees (including vacuum and incidence).
* Earnings on the averaged jet: `match_jet`, `axis_jet`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Engine Band Place
open scoped ComplexConjugate

variable [Zoom]

section
variable {i : Type} [Finite i]

def breakUp (f : Air → MP i) : Fuel i :=
  (fun a => Clock.mean (f a), fun a => Clock.osc (f a))

theorem total_breakUp (f : Air → MP i) : total (breakUp f) = f := by
  funext a
  exact add_sub_cancel ..

theorem breakUp_total (Y : Fuel i) (h : ∀ a, Clock.mean (Y.2 a) = 0) :
    breakUp (total Y) = Y := by
  have fst a : Clock.mean (total Y a) = Y.1 a := by
    rw [total, Clock.mean_add, Clock.mean_inert, h, add_zero]
  refine Prod.ext (funext fst) (funext fun a => ?_)
  change Clock.osc (total Y a) = _
  rw [Clock.osc, fst, total, add_sub_cancel_left]

theorem breakUp_sub (f g : Air → MP i) :
    breakUp (f - g) = breakUp f - breakUp g :=
  Prod.ext (funext fun a => Clock.mean_sub (f a) (g a))
    (funext fun a => Clock.osc_sub (f a) (g a))

variable {f : Air → MP i}

private theorem entry (a : Air) (x : K4) (j k) :
    (breakUp f).1 a x j k =
      Clock.mean (fun u => f a u j k) x :=
  map_integralZ _ (fun θ => f a (θ, x)) (Matrix.entryLinearMap K KC j k)

variable {r : Rig i} {P : Space (Site i)} {A : Ether} {l : Load}

theorem breakUp_matrix (room : r.Room l A P) (hf : P.Matrix (Function.uncurry f)) :
    (r.hearth A P).Met (breakUp f).1 ∧ (r.hearth A P).Has (breakUp f).2 := by
  have hu (j k) : P (fun z => (breakUp f).1 z.1 z.2.2 j k) := by
    simp only [entry]; exact room.mean (hf j k)
  exact ⟨hu, fun j k => Hull.Stable.sub
    (f := fun (_ : Unit) (z : Site i) => f z.1 z.2 j k)
    (g := fun (_ : Unit) (z : Site i) => (breakUp f).1 z.1 z.2.2 j k) room.full.stable (hf j k) (hu j k)⟩

theorem breakUp_symm (hf : ∀ a z, (f a z).IsSymm) :
    (∀ a x, ((breakUp f).1 a x).IsSymm) ∧
    (∀ a z, ((breakUp f).2 a z).IsSymm) := by
  have h a x : ((breakUp f).1 a x).IsSymm :=
    Matrix.IsSymm.ext fun j k => by
      rw [entry, entry]; exact Clock.mean_congr (fun _ => (hf ..).apply ..)
  exact ⟨h, fun _ _ => (hf ..).sub (h ..)⟩

theorem breakUp_price [GenericTheory] [IntegrationTheory] {p : ℝ} (room : r.Room l A P)
    (hf : P.Matrix (Function.uncurry f)) (hp : Price p f) :
    Price p (breakUp f) := by
  have hL : Lifts (Function.uncurry f) :=
    LiftsOn.matrix fun j k => (room.full.width (hf j k)).lifts
  have hu a x : Price p ((breakUp f).1 a x) := by
    rw [← zero_add p]
    exact price_integralZ_finite (f := fun θ => f a (θ, x))
      (by rw [unitZ_mass]; exact Price.one)
      (((LiftsOn.const a).pair (LiftsOn.id.pair (.const x))).post hL)
      (fun _ _ => hp a _)
  exact ⟨hu, fun a z => (hp a z).sub (hu a z.2)⟩

theorem breakUp_congr (g : Air → MP i) (a x) (h : ∀ θ, f a (θ, x) = g a (θ, x)) :
    (breakUp f).1 a x = (breakUp g).1 a x ∧
    (∀ θ, (breakUp f).2 a (θ, x) = (breakUp g).2 a (θ, x)) :=
  ⟨Clock.mean_congr h, fun θ => congrArg₂ (· - ·) (h θ) (Clock.mean_congr h)⟩

end

variable [Request] [Design] [Forecast] [E.Size] {b : Book} {f : Air → MP (Knobs b)}

theorem breakUp_whole (hf : ∀ a z j k, conj (f a z j k) = f a z j k) :
    Whole b (breakUp f) := by
  have hu a x j k : conj ((breakUp f).1 a x j k) = (breakUp f).1 a x j k := by
    rw [entry]
    refine (map_integralZ unitZ (fun θ => f a (θ, x) j k)
      (starLinearEquiv K (A := KC)).toLinearMap).trans ?_
    exact integralZ_congr' (fun _ _ => hf ..)
  exact ⟨hu, fun a z j k => show conj (f a z j k - (breakUp f).1 a z.2 j k) = _ from
    (map_sub conj _ _).trans (congrArg₂ (· - ·) (hf ..) (hu ..))⟩

theorem breakUp_moves (hf : b.Moving f) : OnBeat b (breakUp f) := by
  have hu : b.Flowing (breakUp f).1 := by
    intro a a' φ h x hx
    refine Eq.trans ?_ (map_integralZ unitZ (fun θ => f a (θ, x))
      (Rotate.Map.mat ⟨φ, false⟩).toLinearMap).symm
    exact integralZ_congr' (fun _ _ => hf h rfl hx)
  exact ⟨hu, fun _ _ _ h => Rotate.AdditiveMatch.sub (hf h) (hu h).inert⟩

open Rotate T.Glide

omit [Request] [Design] [Forecast] [E.Size] in
private theorem turn_int (ζ : K) (hz : Turn ζ) :
    Sky.turn (Pi.single 1 ζ) = Iso.ident := by
  have e := IntK.wave_eq_one hz
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at e
  have ec : ζ.cos = 1 := by simpa using congrArg KC.re e
  have es : ζ.sin = 0 := by simpa using congrArg KC.im e
  rw [Sky.turn, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    ← Iso.az_zero]
  exact Iso.ext (by simp only [Iso.m_az, Iso.azMat, ec, es, K.sin_zero, K.cos_zero]) rfl

theorem moving_turn (hf : b.Moving f) (a : Air) (ζ : K) (hz : Turn ζ) :
    f (a + Pi.single 1 ζ) = f a := by
  have hd : Dance b (a + Pi.single 1 ζ) a Iso.ident := .rest
    (by rw [add_sub_cancel_left, Pi.single_eq_of_ne (by decide)])
    (by rw [add_sub_cancel_left, turn_int ζ hz])
  funext ⟨θ, x⟩
  have h : f a (θ, Iso.ident.pos x) = Map.ident.mat (f _ (θ, x)) := hf hd rfl (Set.mem_univ x)
  simpa using h.symm

variable [Socket]

def color (p : Prism b.page) (f : Air → MP (Knobs b)) : Air → MP (Knobs b) :=
  Function.curry (p.split (Function.uncurry f))

theorem moving_turned (hf : b.Moving f) :
    Prism.Turned (Function.uncurry f) :=
  Prism.turned_matrix (fun a ζ _ _ hz => congrFun (moving_turn hf a ζ hz) _)

open Engine.Aurora

theorem moving_color {j : Jar b} {s : Show j} {p : Prism b.page}
    (hp : p.Ready s) (hc : s.canvas.HasMatrix (Function.uncurry f))
    (ht : ∀ (a : Sky) x, p.tint (a.turn.pos x) = p.tint x)
    (hi : ∀ d l, p.Hit s d l → ∀ a : Sky, p.coin (a.turn.pos d.2.2) l = p.coin d.2.2 l)
    (hf : b.Moving f) : b.Moving (color p f) := by
  intro a a' φ hd k k' he x hx
  subst k'
  let L : KM →ₗ[KC] KM :=
    { toFun := (Map.mk φ false).mat
      map_add' := map_add _
      map_smul' := by
        intro c z
        rw [Map.mat_smul, Map.scalar_apply]
        rfl }
  have step u : Dance b (a + u) (a' + u) φ := by
    cases hd with
    | beat h h' => exact .beat (by rwa [add_sub_add_right_eq_sub]) h'
    | rest h h' =>
      exact .rest (by rwa [add_sub_add_right_eq_sub])
        (by rwa [add_sub_add_right_eq_sub])
  obtain ⟨v, hv⟩ : ∃ v : Sky, φ = v.turn := by
    cases hd with
    | beat _ h => exact ⟨0, h.trans Sky.turn_zero.symm⟩
    | rest _ h => exact ⟨_, h⟩

  subst φ
  refine hp.commute hc L (fun u k => hf (step _) rfl hx) (ht _ _) (fun θ l hl => ?_) k
  have h := hi _ _ hl (-v)
  dsimp at h
  rw [← Iso.pos_trans, ← Sky.turn_add, add_neg_cancel, Sky.turn_zero, Iso.pos_ident] at h

  exact h.symm

open Campaign

abbrev weather {b : Book} (o : Office b) := o.hearth (sunset b)

/-- Ungated space at sunset. -/
theorem weather_iff (o : Office b) {f} :
    (weather o).space f ↔ (finalShow o).canvas.Holds f :=
  and_iff_left (fun e => nomatch e)

theorem weather_has (o : Office b) :
    (weather o).Has f ↔ (finalShow o).canvas.HasMatrix (Function.uncurry f) :=
  forall_congr' (fun _ => forall_congr' (fun _ => weather_iff o))

section
variable [ClockTheory] [FourierTheory] [IntegrationTheory]

/-- The cost of going back from seats to a function.
We only need the local entropy from the plan. -/
theorem seat_cost (o : Office b) (s : o.rig.Sound) {l t}
    (p : o.rig.Place l o.ether (weather o).space t) (hf : (weather o).Has f)
    {q} (h : ∀ d k, CartInt k → Price q (seat (Function.uncurry f) d k)) :
    Price (q - o.rig.cost) f := by
  intro a ⟨θ, x⟩ i j
  let r := fun z => f a z i j
  have m := p.fine (hf i j) a
  refine (((weather_has o).mp hf) i j).regular.price_of_seat
    (ClockTheory.weight_union (s.solid.entropy x trivial)
      ((Clock.weight_singleton 0).mono s.solid.cost))
    ?_ ?_ θ
  · intro k hk missed
    have ne : k ≠ 0 := fun e => missed (.inr e)
    have eq : Clock.mode (Clock.osc r) k x = Clock.mode r k x := by
      simpa only [fourierCoeffZ_const (Clock.mean r x) hk, ite_eq_right ne, sub_zero] using!
        fourierCoeffZ_sub (fun t => r (t, x)) (fun _ => Clock.mean r x) k
    change Clock.mode r k x = 0
    rw [← eq]
    by_cases a : k ∈ o.plan.range
    · exact (m.face k ⟨hk, a⟩ x (fun hx => missed (.inl ⟨⟨hk, a⟩, hx⟩))).mem
    · exact congrFun (m.band.spectrum k hk a) x
  · intro u k hk
    convert h (a, u, x) k hk i j using 1
    exact (seat_entry (Function.uncurry f) _ _ i j).symm
end

/-! ## Settings and input criteria -/

/-- Data available for axial projection. -/
structure Vessel where
  i : G.Issue
  o : Office (port i)
  z : Slip
  r : Purse
  bat : Bat i
  Y : Page (port i)
  g : Gate (port i).page
  C : F.Fan.Cast

namespace Vessel
open scoped XPay

def paint (v : Vessel) :=
  color (prism v.i v.o) (total v.Y)

def Z (v : Vessel) := breakUp v.paint

abbrev fire (v : Vessel) := v.o.rig.furnace .full
abbrev stove (v : Vessel) := weather v.o

def garment (v : Vessel) : K → Sky → MF :=
  fun t a x => v.paint a (enc 0 0 t, x)

theorem total_Z (v : Vessel) : total v.Z = v.paint := total_breakUp _

theorem garment_eq (v : Vessel) (t a) :
    v.garment t a = v.Z.1 a + freeze (v.Z.2 a) (enc 0 0 t) := by
  unfold garment
  rw [← v.total_Z]
  rfl

theorem garment_zero (v : Vessel) (a : Sky) :
    v.garment 0 a = v.Z.1 a + freeze (v.Z.2 a) 0 := by
  rw [garment_eq, enc_zero]

/-- Checks on the geometry, polarization palette, and office, accompanying the
sunset guarantees `Harbor`. -/
structure Afloat (v : Vessel) : Prop where
  board : Board (port v.i) v.o v.r v.g v.C
  sight : Sightline v.i v.o
  harbor : Harbor v.bat v.z v.o v.Y
  baton : ∃ d, v.bat.Charged v.z v.o.oracle.venue d
  tide : Tide v.i v.z v.o v.r
  legacy : Legacy v.i v.z v.o.oracle
  canvas : (finalShow v.o).canvas.w ≤ v.o.oracle.w
  sound : v.o.rig.Sound
  base (l) : ∃ t, v.o.rig.Place l v.o.ether v.stove.space t
  tour : v.o.Tour

abbrev cost (v : Vessel) (q : ℚ) := v.i.y.f * (v.i.y.page.v q : ℝ)

structure Packed (v : Vessel) (X : Page (port v.i)) : Prop where
  met : v.stove.Met X.1
  symm (a x) : (X.1 a x).IsSymm
  price : Price (v.cost 224.8) (X.1 - v.o.oracle.venue)
  has : v.stove.Has X.2
  wave (a z) : (X.2 a z).IsSymm
  cash : Price (v.cost 233.39) X.2

abbrev reserve (v : Vessel) := v.cost 233.37
abbrev precision (v : Vessel) := v.reserve * (v.o.rig.cap + 1)
abbrev readout (v : Vessel) (l) := out v.o l v.Z
abbrev Ω (v : Vessel) := v.o.oracle.Ω
abbrev w (v : Vessel) := v.o.oracle.w

def candle (v : Vessel) (l : Load) (a : Sky) (θ : Clock (Knobs (port v.i))) : Candle where
  H := Kinnear.ham ((v.readout l).pass a) ((v.readout l).H a) θ
  G := Kinnear.gen ((v.readout l).pass a) θ
  P z := ((v.readout l).J a z).re

theorem cap_eq (v : Vessel) (l a) : ((v.readout l).pass a).cap = v.o.rig.cap := rfl

abbrev lamp (v : Vessel) := v.candle .full 0 0

def atJet (v : Vessel) (X : Page (port v.i)) (u : KV 4) : Spot (length v.i.y) → KC :=
  axis v.o .full X 0 u

/-- Real nominal bed. -/
abbrev nominal (v : Vessel) (a) := Shimmer.bed (v.o.oracle.venue a)

abbrev actual (v : Vessel) := Shimmer.bed (v.garment 0 0)

/-! ## Auxiliary comparisons -/

private theorem wrap {M : Menu} {q w} (hw : q ≤ w)
    {f : Site (Fin (G.dim M)) → KM} (u : UniformZ q f) :
    UniformZ w (fun z : K × Sky × K4 => f (z.2.1, enc 0 0 z.1, z.2.2)) := by
  refine ⟨((LiftsOn.id.snd.fst.pair ((liftsOn_enc (.const _) (.const _) LiftsOn.id.fst).pair
    LiftsOn.id.snd.snd)).post u.lifts), fun x γ arc m => ?_⟩
  refine u.hol (x.2.1, enc 0 0 x.1, x.2.2)
    (arc.snd.fst.pair ((arc_enc (.const _) (.const _) arc.fst).pair arc.snd.snd)) (fun t ht => ?_)
  obtain ⟨r, hr, p⟩ := mem_disc.mp (m ht)
  refine ⟨r, hw.trans_lt hr, p.snd.fst, ?_, p.snd.snd⟩
  change Price _ (enc (m := M) 0 0 (γ t).1 - enc 0 0 x.1)
  rw [← enc_sub, price_enc, sub_self, sub_self]
  exact ⟨.zero, .zero, p.fst⟩

section
omit [Socket]
theorem P2_pos (v : Vessel) : 0 < v.z.year.P 2 := by
  rw [Year.P, Year.p, show (2 : Year.Rank).val = 2 from rfl]
  xpay v.z.year.pos []

theorem fee_shallow {v : Vessel} {x} (hx : x ∉ deep v.i) :
    Candle.fee v.i v.z x = 9.5 * v.z.year.P 1 := by
  rw [Candle.fee, ite_eq_left (not_not.mp (mt deep_of_not hx))]

private theorem later (v : Vessel) :
    0.89 * v.z.year.cheap 1 ≤ 0.89 * v.z.year.cheap (rank .full) := by
  change _ ≤ 0.89 * v.z.year.cheap 2
  unfold Year.cheap Year.p
  rw [show (1 : Year.Rank).val = 1 from rfl, show (2 : Year.Rank).val = 2 from rfl]
  xpay v.z.year.pos []

omit [Request] [Design] [Forecast] [E.Size] in
open Avg in
private theorem well_eval {W : ℝ} {U : Port} {r : Series Unit OH} (cap)
    (s : ∀ n, Well W U (r n)) : Well W U (r.eval cap) := by
  have e : r.eval cap = fun z => ∑ n ∈ MI.cap cap, r n z :=
    funext (fun z => Finset.sum_apply ..)
  rw [e]
  exact ⟨.sum (fun n _ => (s n).lifts), fun z hz => .sum (fun n _ => (s n).hol z hz)⟩

end

namespace Afloat
open scoped KArith RealArith

-- A common context for the finishing calculation. We don't optimize the
-- hypotheses of each step individually.

set_option linter.unusedSectionVars false
variable [ElemTheory] [FourierTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
  [ClockTheory] [Axis.Theory] [VentTheory] [AfterTheory]
variable {v : Vessel} (h : Afloat v)
include h

/-! ## Eligibility and prices -/

theorem floor_base (l : Load) : v.o.oracle.floor l ≤ v.o.oracle.base := by
  cases l
  · exact h.sound.valid.large
  all_goals exact le_rfl

theorem floor_budget (l : Load) :
    v.o.oracle.floor l ≤ budget (port v.i) := by
  apply (h.floor_base l).trans
  rw [h.legacy.base, h.tide.x]
  change _ ≤ v.cost 224.8
  xpay v.i.y.pos [h.tide.page]

theorem year_x : v.z.year.x = v.i.y.f := h.tide.x

theorem year_menu : v.i.y.page.Next v.z.year.menu := h.tide.page

theorem P1_large : v.cost 233.39 ≤ 1e-10 * v.z.year.P 1 := by
  rw [Year.P, Year.p, show (1 : Year.Rank).val = 1 from rfl]
  xpay v.i.y.pos [h.year_menu, h.year_x]

theorem cost_first : v.cost 233.39 ≤ v.o.oracle.cost .first := by
  rw [h.legacy.cost]
  unfold rank
  change _ ≤ 0.9 * v.z.year.cheap 0
  rw [Year.cheap, Year.p, show (0 : Year.Rank).val = 0 from rfl]
  xpay v.i.y.pos [h.year_menu, h.year_x]

theorem cost_large (l : Load) : v.cost 233.39 ≤ v.o.oracle.cost l := by
  cases l
  · rw [h.legacy.cost, show rank .bare = rank .first from rfl, ← h.legacy.cost]
    exact h.cost_first
  · exact h.cost_first
  · rw [h.legacy.cost]
    change _ ≤ 0.9 * v.z.year.cheap 1
    rw [Year.cheap, Year.p, show (1 : Year.Rank).val = 1 from rfl]
    xpay v.i.y.pos [h.year_menu, h.year_x]
  · rw [h.legacy.cost]
    change _ ≤ 0.9 * v.z.year.cheap 2
    rw [Year.cheap, Year.p, show (2 : Year.Rank).val = 2 from rfl]
    xpay v.i.y.pos [h.year_menu, h.year_x]

theorem w_pos : 0 < v.o.oracle.w := h.legacy.valid.pos

theorem w_cheap : v.o.oracle.w ≤ v.cost 233.39 := by
  rw [h.legacy.width]
  xpay v.i.y.pos []

theorem width_P1 : v.o.oracle.w ≤ 1e-10 * v.z.year.P 1 :=
  h.w_cheap.trans h.P1_large

theorem room (l) : v.o.rig.Room l v.o.ether v.stove.space :=
  (h.base l).choose_spec.toRoom

theorem warm (l) : v.stove.Warm v.fire l :=
  h.sound.warm (h.room l) _

theorem symm_Y (a z) : (v.Y.2 a z).IsSymm :=
  (h.sound.lit (h.base .full).choose_spec).wave_symm h.harbor.legal.wave a z

theorem Y : Packed v v.Y :=
  ⟨h.harbor.legal.met, h.harbor.legal.symm, h.harbor.legal.price,
    h.harbor.legal.wave.has, h.symm_Y, h.harbor.legal.cash⟩

theorem uniform {f} (g : v.stove.Met f) (a) : UniformZ v.o.oracle.w (f a) := by
  have w i j := (h.room .full).full.width (g i j)
  exact ⟨.matrix (fun i j =>
      ((LiftsOn.const a).pair ((LiftsOn.const 0).pair LiftsOn.id)).post (w i j).lifts),
    fun x _ arc maps => arc_matrix_iff.mpr fun i j =>
      (w i j).hol (a, 0, x) ((Arc.const a).pair ((Arc.const 0).pair arc)) (fun _ ht => by
        rw [disc_prod, disc_prod]
        exact ⟨by simp, by simp, maps ht⟩)⟩

theorem done {X} (g : Packed v X) (l) : v.stove.Done v.fire l X.1 X.2 := by
  have cheap : v.cost 224.8 ≤ v.cost 233.39 := by xpay v.i.y.pos []
  refine ⟨⟨g.met, fun a => ⟨g.symm a, ?_, (g.price a).mono (h.floor_budget l)⟩⟩, g.has, g.wave,
    g.cash.mono ((h.floor_budget l).trans cheap)⟩
  exact h.uniform g.met a

/-! ## The projection -/

theorem moving : (port v.i).Moving (total v.Y) :=
  fun _ _ _ d => Rotate.AdditiveMatch.add ((h.harbor.moving.1 d).inert) (h.harbor.moving.2 d)

theorem turned : Prism.Turned (Function.uncurry (total v.Y)) := moving_turned h.moving

theorem has : (weather v.o).Has (total v.Y) :=
  fun i j => (h.room .full).full.stable.add
    (f := fun (_ : Unit) (z : Site _) => v.Y.1 z.1 z.2.2 i j)
    (g := fun (_ : Unit) (z : Site _) => v.Y.2 z.1 z.2 i j)
    (h.harbor.legal.met i j) (h.harbor.legal.wave.has i j)

theorem holds :
    (finalShow v.o).canvas.HasMatrix (Function.uncurry (total v.Y)) :=
  (weather_has _).mp h.has

theorem symm_paint (a z) : (v.paint a z).IsSymm :=
  Prism.Ready.symm_matrix (fun _ => (h.harbor.legal.symm ..).add (h.symm_Y ..)) _

theorem ready : (prism v.i v.o).Ready (finalShow v.o) := h.sight.ready h.board

theorem moving_paint : (port v.i).Moving v.paint := by
  refine moving_color h.ready h.holds ?_
    (fun _ _ d => h.board.spin (mask_support d.2.1) d.1 d.2.2) h.moving
  intro a x
  change gap.mask v.i _ = gap.mask v.i _
  simp only [Gap.mask, Sky.turn]
  rw [Iso.pos_az_eq, h.sight.toLookout.level_turn]

theorem real_paint (a z i j) : conj (v.paint a z i j) = v.paint a z i j := by
  refine h.ready.real_matrix h.holds h.turned ?_
    (fun _ _ d => h.board.negate (mask_support d.2.1) d.1 d.2.2) _ _ _
  intro x s t
  exact (map_add conj _ _).trans (congrArg₂ (·+·) (h.harbor.real.1 ..) (h.harbor.real.2 ..))

theorem off {x} (hx : x ∉ inlet v.i) (a θ) :
    total v.Y a (θ, x) = v.bat.g a x := by
  have m : v.Y.1 a x = v.bat.g a x := sub_eq_zero.mp (h.harbor.support.1 a x hx)
  have w : v.Y.2 a (θ, x) = 0 := sub_eq_zero.mp (h.harbor.support.2 a (θ, x) hx)
  change v.Y.1 a x + v.Y.2 a (θ, x) = _
  rw [w, add_zero, m]

open Classical in
theorem off_seat (d : PixelSite) (hx : d.2.2 ∉ inlet v.i) {l} (hl : CartInt l) :
    seat (Function.uncurry (total v.Y)) d l =
      if l = 0 then v.bat.g d.1 d.2.2 else 0 := by
  simp only [seat, Function.uncurry, h.off hx]
  by_cases e : l = 0 <;> simpa only [e, ite_true, ite_false] using
    fourierCoeffZ_const (v.bat.g d.1 d.2.2) hl

theorem off_charge (d : PixelSite) (hx : d.2.2 ∉ inlet v.i) {l}
    (e : (prism v.i v.o).Hit (finalShow v.o) d l) (u) :
    seat (Function.uncurry (total v.Y)) (d.shift (2*K.pi*u)) l =
      waveZ ((prism v.i v.o).coin d.2.2 l) u • seat (Function.uncurry (total v.Y)) d l := by
  rw [h.off_seat (d.shift _) hx e.1, h.off_seat _ hx e.1]
  split
  · subst l
    have g := mask_support e.2.1
    have p : (prism v.i v.o).coin d.2.2 0 = 0 := h.board.coin_zero _ g
    rw [p, waveZ_zero_left, one_smul]
    exact corridor_still h.baton.choose_spec g _ _
  · rw [smul_zero]

theorem seat_price (d : PixelSite) {l} (hl : CartInt l) :
    Price (9.55 * v.z.year.P 1)
      (seat (Function.uncurry (v.paint - total v.Y)) d l) := by
  refine h.ready.billed_matrix h.holds h.turned d hl (fun e u => ?_)
  by_cases b : d.2.2 ∈ inlet v.i
  · have a := admit_mono b.2.2 (show (610:K) ≤ 620 by norm_num)
    have p := h.harbor.porch d (mask_support e.2.1) a l hl (2*K.pi*u)
    rw [show waveZ ((prism v.i v.o).coin d.2.2 l) u =
      KC.phase (v.o.vignette.coin d.2.2 l.1 * (2*K.pi*u)) by
        rw [waveZ, pairZ_k, KC.wave, ← mul_assoc, mul_comm (2*K.pi)
          ((prism v.i v.o).coin d.2.2 l), mul_assoc]
        rfl]
    exact p
  · rw [h.off_charge _ b e, sub_self]
    exact .zero

theorem has_paint : (weather v.o).Has v.paint :=
  (weather_has _).mpr (h.ready.holds_matrix h.holds h.turned)

theorem fixed {x} (hx : x ∉ inlet v.i ∨ x ∉ corridor (port v.i)) (a θ) :
    v.paint a (θ, x) = total v.Y a (θ, x) :=
  h.ready.fixed_matrix h.holds h.turned a x (fun _ _ e =>
    h.off_charge _ (hx.resolve_right (not_not.mpr (mask_support e.2.1))) e) θ

theorem gated (i j) :
    v.g.Holds (fun z => v.paint z.1 z.2 i j) where
  ok _ _ := h.board.ok ..
  quiet := by rw [h.board.quiet]; intro x hx; contradiction
  axis := by
    intro d l hl hd c
    obtain ⟨u, rfl⟩ : ∃ u, c = 2*K.pi*u :=
      ⟨c/(2*K.pi), (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)).symm⟩
    have f := h.ready.gated_matrix h.holds h.turned
      (d := d) (mask_one (h.board.axis.mp hd)) hl u _ (fun e => h.board.palette.weight hd hl e u)
    have e := congrFun (congrFun f i) j
    rw [Matrix.smul_apply, seat_entry, seat_entry] at e
    exact e

theorem break_eq : breakUp (total v.Y) = v.Y :=
  breakUp_total _ h.harbor.legal.wave.mean

theorem fixed_Z {x} (hx : x ∉ inlet v.i ∨ x ∉ corridor (port v.i)) (a) :
    v.Z.1 a x = v.Y.1 a x ∧ ∀ θ, v.Z.2 a (θ, x) = v.Y.2 a (θ, x) := by
  have e := breakUp_congr _ _ _ (h.fixed hx a)
  rw [h.break_eq] at e
  exact e

theorem transit :
    Price (9.55 * v.z.year.P 1 - v.o.oracle.w) (v.Z - v.Y) := by
  have m : (weather v.o).Has (v.paint - total v.Y) :=
    fun i j => (h.room .full).full.stable.sub
      (f := fun (_ : Unit) (z : Site _) => v.paint z.1 z.2 i j)
      (g := fun (_ : Unit) (z : Site _) => total v.Y z.1 z.2 i j)
      (h.has_paint i j) (h.has i j)
  have s := seat_cost v.o h.sound (h.base .full).choose_spec m (fun d _ => h.seat_price d)
  have b := breakUp_price (h.room .full) m s
  rw [breakUp_sub, h.break_eq] at b
  have lw : v.o.rig.cost ≤ v.o.rig.oracle.w := by
    rarith [h.sound.cost, h.sound.solid.cost]
  exact b.mono (sub_le_sub_left lw _)

theorem change_cheap : Price (v.cost 233.39) (v.Z - v.Y) :=
  h.transit.mono (by linarith only [h.w_pos, h.width_P1, h.P1_large])

theorem Z : Packed v v.Z := by
  have p := h.change_cheap
  obtain ⟨a, b⟩ := breakUp_matrix (h.room .full) h.has_paint
  obtain ⟨c, d⟩ := breakUp_symm h.symm_paint
  refine ⟨a, c, Price.sub_trans (p.fst.mono ?_) h.Y.price, b, d, ?_⟩
  · xpay v.i.y.pos []
  · rw [← sub_add_cancel v.Z.2 v.Y.2]
    exact p.snd.add h.Y.cash

theorem close_g : Price (v.cost 233.38) (v.Z.1 - v.bat.g) :=
  (h.change_cheap.fst.mono (by xpay v.i.y.pos []) :
    Price (v.cost 233.38) (v.Z.1 - v.Y.1)).sub_trans h.harbor.price

theorem close_paint (a z) :
    Price (v.cost 233.38) (v.paint a z - v.bat.g a z.2) := by
  rw [← v.total_Z]
  change Price _ (v.Z.1 a z.2 + v.Z.2 a z - _)
  rw [add_sub_right_comm]
  exact (h.close_g a z.2).add ((h.Z.cash a z).mono (by xpay v.i.y.pos []))

/-! ## Stability -/

theorem hot {X} (d : Packed v X) (l) :
    v.stove.Hot v.fire l X.1 (out v.o l X) :=
  (h.warm l).hot (h.done d l)

theorem changed (l) :
    (out v.o l v.Z).Close v.o.oracle.Ω (9.54 * v.z.year.P 1) (out v.o l v.Y) := by
  apply ((h.warm l).stability_finish (h.done h.Z l) (h.done h.Y l) h.transit.fst h.transit.snd).mono
  change _ ≤ _ - 10 ^ 5 * v.o.oracle.w
  linarith only [h.width_P1, h.w_pos]

theorem paid {X} (d : Packed v X) (l) :
    (out v.o l X).Close v.o.oracle.Ω (v.cost 233.38)
      (Output.base v.o.oracle.Λ X.1) := by
  apply ((h.hot d l).close d.cash (.inr
      (le_min (h.cost_large l) (le_min (h.cost_large _) (h.cost_large _))))).mono
  change _ ≤ _ - 20000 * v.o.oracle.w
  rw [h.legacy.width]
  xpay v.i.y.pos []

theorem toggle {X} (d : Packed v X) (l) :
    (out v.o l X).Close v.o.oracle.Ω (0.89 * v.z.year.cheap (rank l))
      (out v.o l.prev X) := by
  apply ((h.warm l).toggle_finish (h.done d l) (h.warm _)).mono
  have e : 10000000 * v.o.oracle.w ≤ v.o.oracle.cost l := by
    apply le_trans ?_ (h.cost_large l)
    rw [h.legacy.width]
    xpay v.i.y.pos []
  change _ ≤ v.o.oracle.cost l - 10^5 * v.o.oracle.w
  linarith only [h.w_pos, h.legacy.cost l, e]

/-! ## Deep identity and symmetries -/

theorem exchange {X} (d : Packed v X) (l) :
    v.o.Exchange l v.Z.1 v.Z.2 (v.readout l) X.1 X.2 (out v.o l X) :=
  h.tour.finish h.sound.toWarm
    (h.room l) (h.done h.Z l) (h.room l) (h.done d l)

theorem deep_id (l a) :
    (v.readout l).Parallel (out v.o l v.Y) a a v.Ω (deep v.i) 0 := by
  have cl : Closed (port v.i) l (deep v.i) := by
    apply Closed.fuzzy_low
    change Fuzzy (1e-25 * v.i.d.Ldiam) (128 * v.i.d.Ldiam)
    exact .of_le (by karith [Floor.L_pos v.i])
  refine (h.exchange h.Y l).parallel cl h.sight.wide_deep (.inl rfl)
    (fun _ m => (h.fixed_Z (.inr (deep_disjoint m)) _).1) ?_
  intro θ _ m
  rw [add_zero]
  exact (h.fixed_Z (.inr (deep_disjoint m)) _).2 θ

theorem real (l) : (v.readout l).Real v.Ω :=
  let g := breakUp_whole h.real_paint
  (h.exchange h.Z l).real g.1 g.2

theorem scale (l) {c} (hc : 0 < c) (p : ExactPrice 0 c) : (v.readout l).Scaled v.Ω c :=
  (h.exchange h.Z l).scale hc p

theorem moves (l) : (v.readout l).Moves (port v.i) v.Ω :=
  let g := breakUp_moves h.moving_paint
  (h.exchange h.Z l).moves g.1 g.2

/-! ## Prices and widths of a candle -/

section
open Avg

theorem passage_room : Passage.Room v.Ω v.w v.reserve :=
  ⟨h.w_pos, h.legacy.valid.wide, by rw [show v.w = _ from h.legacy.width]; xpay v.i.y.pos []⟩

theorem passes (l) : v.stove.Passes v.fire v.reserve v.reserve (v.readout l) := by
  refine (h.hot h.Z l).pass (by xpay v.i.y.pos []) h.passage_room.le
    (fun a => ((h.paid h.Z l).H a).mono ?_)
  change v.reserve + v.reserve + 1000 * v.o.oracle.w ≤ _
  rw [h.legacy.width]
  xpay v.i.y.pos []

theorem claim (l a) :
    ((v.readout l).pass a).Claim v.Ω v.w v.reserve v.precision
      (v.fire.dev a) (v.stove.guard a) ((v.readout l).H a) ((v.readout l).J a) :=
  (h.passes l).claim a

theorem well_J {X} (d : Packed v X) (l a) :
    Well v.w v.Ω ((out v.o l X).J a) :=
  well_eval v.o.rig.cap (fun n => ((h.hot d l).session a).well_turn n trivial)

theorem well_P (l a θ) :
    Well v.w v.Ω (v.candle l a θ).P :=
  Kinnear.well_re (h.well_J h.Z l a)

theorem well_G (l a θ) :
    Well v.w (Set.univ ×ˢ v.Ω) (Function.uncurry (v.candle l a θ).G) :=
  Kinnear.well_gen (h.claim l a)

theorem well_H (l a θ) :
    Well v.w (Set.univ ×ˢ v.Ω) (Function.uncurry (v.candle l a θ).H) :=
  Kinnear.well_ham (h.claim l a) h.passage_room.wide

variable {z : Plate.Full K} {s : K}

theorem price_G (l a θ) (hs : Price 0 s) (hz : z ∈ v.Ω) :
    Price v.reserve ((v.candle l a θ).G s z) :=
  Kinnear.price_gen hs (fun n => (h.claim l a).smallG n (θ, z) hz)

private theorem lifts (l a) (hz : z ∈ v.Ω) :
    LiftsOn (fun θ => (v.readout l).H a (θ, z)) unitZ.set :=
  (h.claim l a).well.lifts.comp (LiftsOn.id.pair (.const z)) (fun _ _ => hz)

theorem price_H (l a θ)
    (hs : Price 0 s) (hz : z ∈ v.Ω) :
    Price v.reserve ((v.candle l a θ).H s z - (Score.Q (v.Z.1 a) z).re) :=
  Kinnear.price_ham hs (h.lifts l a hz)
    (fun θ => ((h.paid h.Z l).H a (θ, z) hz).mono (by xpay v.i.y.pos []))
    (fun n => (h.claim l a).smallV n z hz)

theorem price_P (l a θ) (hz : z ∈ v.Ω) :
    Price (v.cost 233.38) ((v.candle l a θ).P z - (Score.Q (v.Z.1 a) z).re) := by
  change Price _ (((v.readout l).J a z).re - _)
  rw [← KC.sub_re]
  exact ((h.paid h.Z l).J a z hz).re

theorem ready_venue (l a) : v.o.oracle.Ready l a (v.o.oracle.venue a) := by
  refine ⟨h.legacy.venue_symm a, ?_, by rw [sub_self]; exact .zero⟩
  exact h.uniform (fun i j => (h.room .full).heard.signal (h.legacy.venue .full i j)) a

theorem price_Q {X} (d : Packed v X) (a) (hz : z ∈ v.Ω) :
    Price (v.cost 224.7) (Score.Q (X.1 a) z - Score.Q (v.o.oracle.venue a) z) := by
  apply (h.legacy.valid.lip_Q ((h.done d .bare).metric.2 a)
    (h.ready_venue .bare a) (d.price a) z hz).mono
  rw [h.legacy.width]
  xpay v.i.y.pos []

theorem price_J {X} (d : Packed v X) (l a) (hz : z ∈ v.Ω) :
    Price (v.cost 224.7) ((out v.o l X).J a z - Score.Q (v.o.oracle.venue a) z) :=
  Price.sub_trans (((h.paid d l).J a z hz).mono (by xpay v.i.y.pos [])) (h.price_Q d a hz)

theorem ready_garment (l t a) : v.o.oracle.Ready l a (v.garment t a) := by
  rw [garment_eq]
  exact (h.hot h.Z l).ready ..

theorem Q_garment (t a) (hz : z ∈ v.Ω) :
    Price v.reserve (Score.Q (v.Z.1 a) z - Score.Q (v.garment t a) z) := by
  have p : Price (v.cost 233.39) (v.Z.1 a - v.garment t a) := by
    rw [garment_eq, sub_add_cancel_left]
    exact Price.neg (fun _ => h.Z.cash a _)
  apply (h.legacy.valid.lip_Q ((h.done h.Z .bare).metric.2 a)
    (h.ready_garment .bare t a) p z hz).mono
  rw [h.legacy.width]
  xpay v.i.y.pos []

theorem toggle_G (l : Load) (a θ) (hs : Price 0 s) (hz : z ∈ v.Ω) :
    Price (0.89 * v.z.year.cheap (rank l))
      ((v.candle l a θ).G s z - (v.candle l.prev a θ).G s z) :=
  Kinnear.price_gen_sub hs ((cap_eq v l a).trans (cap_eq v l.prev a).symm)
    (fun n => (h.toggle h.Z l).G n a (θ, z) hz)

theorem toggle_H (l : Load) (a θ)
    (hs : Price 0 s) (hz : z ∈ v.Ω) :
    Price (0.89 * v.z.year.cheap (rank l))
      ((v.candle l a θ).H s z - (v.candle l.prev a θ).H s z) :=
  Kinnear.price_ham_sub hs ((cap_eq v l a).trans (cap_eq v l.prev a).symm)
    ((h.lifts l a hz).sub (h.lifts l.prev a hz))
    (fun θ => (h.toggle h.Z l).H a (θ, z) hz)
    (fun n => (h.toggle h.Z l).V n a z hz)

theorem switch (a θ)
    (hs : Price 0 s) (hz : z ∈ v.Ω) :
    Price (0.89 * v.z.year.cheap 1) ((v.candle .full a θ).H s z - (v.candle .first a θ).H s z) ∧
    Price (0.89 * v.z.year.cheap 1) ((v.candle .full a θ).G s z - (v.candle .first a θ).G s z) :=
  ⟨((h.toggle_H .full a θ hs hz).mono (later v)).sub_trans (h.toggle_H .second a θ hs hz),
   ((h.toggle_G .full a θ hs hz).mono (later v)).sub_trans (h.toggle_G .second a θ hs hz)⟩

end

/-! ## Actual and nominal bed -/

section
open Plate Avg Prize

theorem band : fullBand ⊆ v.Ω := by
  intro z hz
  change ExactPrice 0 z.2 at hz
  rw [show v.Ω = _ from h.legacy.aperture]
  have p : 0 < v.i.y.nextDialPrices.pi := (stop_pos _).trans
    ((stop_lt_step v.i.y).trans (step_lt_pitch _))
  exact ⟨hz.price.mono (by rarith [p]), hz.low.mono (by rarith [p])⟩

theorem candle_width : v.w ≤ Candle.width v.i := by
  rw [show v.w = _ from h.legacy.width]
  xpay v.i.y.pos []

theorem quad_nom (a) (z : Full K) :
    Score.Q (v.o.oracle.venue a) z = (quadForm (v.nominal a z.1) z.2 : KC) :=
  Shimmer.quad _ _ (h.tide.healthy ..) (h.legacy.venue_real _ _) _

theorem uniform_nom [RawTheory] (a) : UniformZ v.w (v.nominal a) :=
  Shimmer.uniform_bed (h.ready_venue .bare a).width

theorem real_garment (t a x i j) : conj (v.garment t a x i j) = v.garment t a x i j :=
  h.real_paint ..

theorem high_actual (x) :
    High 0 (v.garment 0 0 x - v.o.oracle.venue 0 x) :=
  ((h.ready_garment .bare 0 0).price x).high (mul_pos (by norm_num) h.w_pos)

theorem high_bed (x) : High 0 (v.actual x - v.nominal 0 x) :=
  high_matrix_iff.mpr fun i j => by
    change High 0 ((v.garment 0 0 x i j).re - (v.o.oracle.venue 0 x i j).re)
    rw [← KC.sub_re]
    exact (high_matrix_iff.mp (h.high_actual x) i j).re

theorem uniform_actual [RawTheory] : UniformZ v.w v.actual :=
  Shimmer.uniform_bed (h.ready_garment .bare 0 0).width

theorem price_H_nom (l a θ) {s} (hs : Price 0 s)
    (z : Full K) (hz : z ∈ v.Ω) :
    Price (v.cost 224.7) ((v.candle l a θ).H s z - quadForm (v.nominal a z.1) z.2) := by
  refine Price.sub_trans ((h.price_H l a θ hs hz).mono (by xpay v.i.y.pos [])) ?_
  have g := (h.price_Q h.Z a hz).re
  rw [h.quad_nom, KC.sub_re, KC.ofK_re] at g
  exact g

variable [Silo.Warden.LowTheory]

theorem healthy_actual (x) : Healthy (v.actual x) :=
  Shimmer.healthy (h.tide.healthy ..) ((h.ready_garment .bare 0 0).symm x) (h.high_actual x)

theorem quad_actual (z : Full K) :
    Score.Q (v.garment 0 0) z = (quadForm (v.actual z.1) z.2 : KC) :=
  Shimmer.quad _ _ (h.healthy_actual _) (h.real_garment 0 0 _) _

theorem actual_price (z : Full K) (hz : z ∈ v.Ω) :
    Price v.reserve ((Score.Q (v.Z.1 0) z).re - quadForm (v.actual z.1) z.2) := by
  have g := (h.Q_garment 0 0 hz).re
  rw [h.quad_actual, KC.sub_re, KC.ofK_re] at g
  exact g

theorem candle_price
    {z : Full K} (hz : z ∈ fullBand) :
    let t := v.candle .full 0 0
    Price (v.cost 216) (t.P z - quadForm (v.actual z.1) z.2) ∧
    ∀ s, Price 0 s → Price (v.cost 216) (t.H s z - quadForm (v.actual z.1) z.2) ∧
      Price (v.cost 231.5) (t.G s z) := by
  have e := h.band hz

  have p : v.cost 216 ≤ v.reserve := by xpay v.i.y.pos []
  have a := (h.actual_price z e).mono p
  exact ⟨Price.sub_trans ((h.price_P .full 0 0 e).mono (by xpay v.i.y.pos [])) a,
    fun _ hs => ⟨((h.price_H .full 0 0 hs e).mono p).sub_trans a,
      (h.price_G .full 0 0 hs e).mono (by xpay v.i.y.pos [])⟩⟩

end

/-! ## Earnings at shallow and deep prices -/

theorem pocket_halo {u} (m : u ∈ v.i.ann.pocketBand)
    (hu : Fuzzy |u 2| (10 * v.i.d.Hdiam)) :
    halo v.i (v.i.ann.pocketChart u) := by
  unfold halo
  rw [h.sight.level_chart m]
  exact hu

theorem pocket_deck {u} (m : u ∈ v.i.ann.pocketBand)
    (hu : v.i.ann.pocketChart u ∈ deck v.i) :
    Fuzzy |u 2| (10 * v.i.d.Hdiam) := by
  rw [← h.sight.level_chart m]
  exact (deck_hull hu).trans_right (by karith [Floor.H_pos v.i])

theorem nominal_eq {x} (g : halo v.i x) (a) :
    v.nominal a x = v.i.ann.gCart x :=
  Matrix.ext fun i j =>
    (congrArg KC.re (h.legacy.venue_exact a x g i j)).trans (KC.ofK_re _)

theorem healthy {x} (g : halo v.i x) : Healthy (v.i.ann.gCart x) := by
  rw [← h.nominal_eq g 0]
  exact h.tide.healthy ..

theorem setting [Geo.StaffTheory] {u} (m : u ∈ v.i.ann.pocketBand)
    (hu : Fuzzy |u 2| (10 * v.i.d.Hdiam)) : Setting v.i.ann u := by
  obtain ⟨_, -, g⟩ := h.sight.climate
  exact ⟨(Geo.StaffTheory.line g).staff m false, (h.healthy (h.pocket_halo m hu)).price⟩

theorem aperture {p} (hp : Plain v.i.y p) (x) : (x, p) ∈ v.Ω := by
  rw [show v.Ω = _ from h.legacy.aperture]
  exact hp

theorem cut_small : cut v.i.y ≤ 0.01 * v.z.year.P 1 := by
  rw [Year.P, Year.p, show (1 : Year.Rank).val = 1 from rfl]
  xpay v.i.y.pos [h.year_menu, h.year_x]

theorem P1_pos : 0 < v.z.year.P 1 := by
  linarith only [h.width_P1, h.w_pos]

theorem fee_le (x) : Candle.fee v.i v.z x ≤ deckFee v.i.y v.z (v.i.h.level x) := by
  unfold Candle.fee deckFee
  split_ifs
  · exact mul_le_mul_of_nonneg_right (by norm_num) h.P1_pos.le
  · exact mul_le_mul_of_nonneg_right (by norm_num) (P2_pos v).le

theorem fee_pocket {u} (m : u ∈ v.i.ann.pocketBand) :
    Candle.fee v.i v.z (v.i.ann.pocketChart u) ≤ deckFee v.i.y v.z (u 2) := by
  rw [← h.sight.level_chart m]
  exact h.fee_le _

theorem plump_fee (x) : Plump.price v.r x = Candle.fee v.i v.z x := by
  unfold Plump.price
  rw [h.tide.hall, h.tide.next, h.tide.dial]
  rfl

theorem plump_deck {x} (m : Plump.main v.r x) : x ∈ deck v.i := by
  unfold Plump.main Plump.dome at m
  rw [h.tide.hall, h.tide.next, h.tide.dial] at m
  change (Fuzzy (1e-14 * v.i.d.Ldiam) _ ∧ Fuzzy _ (60 * v.i.d.W)) ∧ _ at m
  exact ⟨⟨m.1.1.trans_left (by karith [Floor.L_pos v.i]),
    m.1.2.trans_right (by karith [Floor.W_lt_H v.i, Floor.W_pos v.i])⟩, m.2⟩

theorem earn {x} (m : x ∈ deck v.i) (a θ) :
    Price (Candle.fee v.i v.z x) ((v.readout .full).F a (θ, x)) := by
  have p := (h.harbor.earns a m θ).mono (h.fee_le x)
  by_cases g : x ∈ deep v.i
  · rw [(h.deep_id _ _).F _ x g, add_zero]; exact p
  · rw [← sub_add_cancel ((v.readout .full).F a (θ, x)) ((out v.o .full v.Y).F a (θ, x))]
    exact (((h.changed .full).F a (θ, x)).mono
      (by rw [fee_shallow g]; exact mul_le_mul_of_nonneg_right (by norm_num) h.P1_pos.le)).add p

theorem plump : Plump v.r v.o.oracle v.bat.g v.garment v.C where
  uniform := by
    rw [h.tide.y]
    exact wrap (h.canvas.trans h.legacy.width.le)
      (((weather_has _).mp h.has_paint).regular.width)
  symm _ _ _ := h.symm_paint ..
  real _ _ _ _ _ := h.real_paint ..
  beat t a b g := by
    rw [h.tide.y, h.tide.hall] at g
    have d : Dance (port v.i) (a+b) b Iso.ident := .beat (by rwa [add_sub_cancel_right]) rfl
    funext x
    have e : v.garment t b (Iso.ident.pos x) = Map.ident.mat (v.garment t (a+b) x) :=
      h.moving_paint d rfl (Set.mem_univ x)
    simpa using e.symm
  turn t a b g := by
    have d : Dance (port v.i) (a+b) b a.turn :=
      .rest (by rwa [add_sub_cancel_right]) (by rw [add_sub_cancel_right])
    funext x
    have e : v.garment t b (a.turn.pos x) = (Map.mk a.turn false).mat (v.garment t (a+b) x) :=
      h.moving_paint d rfl (Set.mem_univ x)
    rw [Iso.pull, e, Map.mat_apply]
    change _ = a.turn.unmat (a.turn.mat _)
    rw [Iso.unmat_mat]
    refine Matrix.ext (fun i j => ?_); rw [Matrix.map_apply, Map.scalar_apply]; rfl
  close t a := by
    rw [h.tide.next, h.tide.x, h.tide.y]
    exact fun x => h.close_paint a (enc 0 0 t, x)
  support t a x g := by
    have m : x ∈ inlet v.i := by
      by_contra n
      exact g ((h.fixed (.inl n) ..).trans (h.off n ..))
    rw [h.tide.next, h.tide.hall, h.tide.dial]
    exact ⟨admit_mono m.2.2 (by norm_num), inlet_halo m,
      m.2.1.trans_right (mul_le_mul_of_nonneg_right (by norm_num) (Floor.W_pos _).le)⟩
  vacuum t a x m := by
    rw [h.plump_fee, garment_eq]
    exact h.earn (h.plump_deck m) a (enc 0 0 t)
  clear := h.board.clear
  coat i j := by
    rw [h.tide.y, h.tide.hall]
    exact h.board.palette.cast_coat (((weather_has _).mp h.has_paint) i j) (h.gated i j)

theorem tone {X} (d : Packed v X) {u} (m : u ∈ v.i.ann.pocketBand)
    (hu : Fuzzy |u 2| (10 * v.i.d.Hdiam)) :
    Tone v.i.y v.i.ann u
      (fun p => (out v.o .full X).J 0 (v.i.ann.pocketChart u, p)) (pay v.i.y) := by
  intro p hp
  have g := h.price_J d .full 0 (h.aperture hp (v.i.ann.pocketChart u))
  rw [h.quad_nom, h.nominal_eq (h.pocket_halo m hu)] at g
  exact g.mono (by xpay v.i.y.pos [])

theorem pointwise {p} (hp : Plain v.i.y p) (x) :
    Join.atPoint v.lamp.P x p = (v.readout .full).J 0 (x, p) :=
  Shimmer.real_of_conj ((h.real .full).J 0 _ (h.aperture hp x))

section
variable [Geo.StaffTheory] [RootTheorem]

theorem jet_axis {u} (m : u ∈ v.i.ann.pocketBand)
    (hu : Fuzzy |u 2| (10 * v.i.d.Hdiam)) :
    v.lamp.jet v.i u = v.atJet v.Z u :=
  note_congr (h.setting m hu) (fun _ hp => h.pointwise hp _)

theorem price_jet {u} (m : u ∈ v.i.ann.pocketBand)
    (hu : Fuzzy |u 2| (10 * v.i.d.Hdiam)) :
    Price (Candle.fee v.i v.z (v.i.ann.pocketChart u))
      (v.lamp.jet v.i u - v.atJet v.Y u) := by
  rw [h.jet_axis m hu]
  have hp := h.setting m hu
  by_cases g : v.i.ann.pocketChart u ∈ deep v.i
  · have e : v.atJet v.Z u = v.atJet v.Y u :=
      note_congr hp (fun _ w => (h.deep_id .full 0).J _ (h.aperture w _) g)
    rw [e, sub_self]
    exact .zero
  · rw [fee_shallow g]
    apply ((h.tone h.Z m hu).pair (h.tone h.Y m hu) hp (step_lt_pay _).le
      (fun _ w => (h.changed .full).J 0 _ (h.aperture w _))).1.mono
    linarith only [h.P1_pos, h.cut_small]

theorem match_jet {u} (m : u ∈ v.i.ann.pocketBand)
    (g : v.i.ann.pocketChart u ∈ Candle.court v.i)
    (k : Fuzzy (2e-6 * v.i.d.W) (u 2) ∨ ¬ v.i.d.Admit v.i.ann 610 (v.i.ann.pocketChart u)) :
    Price (Candle.fee v.i v.z (v.i.ann.pocketChart u))
      (v.lamp.jet v.i u - v.bat.j 0 u) :=
  (h.price_jet m (h.pocket_deck m (court_deck g))).sub_trans
    (fun j => (h.harbor.aim m (court_deck g) k j).mono (h.fee_pocket m))

theorem axis_jet {u} (m : u ∈ v.i.ann.pocketBand)
    (g : v.i.ann.pocketChart u ∈ Candle.court v.i) (k : Fuzzy (u 2) (3e-6 * v.i.d.W)) (θ) :
    Price (Candle.fee v.i v.z (v.i.ann.pocketChart u))
      (v.lamp.jet v.i u - v.lamp.jet v.i (slide 0 θ u)) := by
  have hu := h.pocket_deck m (court_deck g)
  have e : slide 0 θ u 2 = u 2 := add_zero _
  have m' : slide 0 θ u ∈ v.i.ann.pocketBand := by
    change v.i.ann.Wide (v.i.ann.atDepth (slide 0 θ u 2))
    rw [e]; exact m
  have w := (h.price_jet m' (by rwa [e])).sub_symm
  rw [show Candle.fee v.i v.z (v.i.ann.pocketChart (slide 0 θ u)) =
      Candle.fee v.i v.z (v.i.ann.pocketChart u)
      by unfold Candle.fee; rw [h.sight.level_chart m, h.sight.level_chart m', e]] at w
  exact (h.price_jet m hu).sub_trans <|
    Price.sub_trans (fun j => (h.harbor.axial m (court_deck g) k θ j).mono (h.fee_pocket m)) w
end

end Afloat

end Vessel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark
