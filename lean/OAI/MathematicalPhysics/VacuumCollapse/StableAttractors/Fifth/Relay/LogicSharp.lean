module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicFlow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Shift

/-!
# Relay propagation: central mask

The two positive-polarization reference pumps give a calibrated
screen mask acting on a weaker TT signal. Here we prove the
sharp central split estimate for the linear transmission and
assemble the full active-line result.

Line pricing cancels exactly against diffraction normalization
on all but the last step, whose reserve is factored out.

* `MaskLaw` via `ActiveHop.weight_rapid` etc., using the oriented
  screen charts and the helicity selection rule. In particular
  a signal of pure positive helicity does not awaken the negative
  output at the mask level.
* `Tracks`: a small absolute-error calculus, to compare the
  screen formula with mask multiplication, replacing the pumps
  by their positive reference profiles.
* `ReadsAs`: a priced profile matches a TT prescription to
  the desired accuracy.
* `SplitsAs`: stronger comparison after at least one hop; the
  prescription also captures debris within our error tolerance.
* `ActiveHop.sharp`: pass the `ReadsAs` comparison through
  a step. Uses the precise calibration gain, the screen
  stationary scattering law, and the error calculus (in
  particular `screen_tracks`, exploiting helicity shift).
* Finally pass along a line and assemble the results in
  `Stocked.active`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

open scoped EvRW Price
open Scale
open Ep (K)

variable {δ d c : ℝ}

/-! ## Rapid profiles and linear pullbacks -/

theorem fits {A : ℋ (Mat 3)} (ha : K.Bd 0 A) (x : ℋ (X 3)) :
    K.g.Fits ⊤ A.mv x (fun _ => K.val ^ d) (fun _ => K.val ^ d) := by
  refine Gauge.Fits.of_linear A.clm fun i j => ?_
  have hb := (ha.mv₀ (K.const_bd (axis (X 3) i))).coord j
  simpa only [Real.rpow_zero, mul_one, Axes.coord_pi, Mat.clm_apply]
    using hb.dom.mul_left (K.val ^ d)

theorem Chart.rapid {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℋ (Mat 3)} (h : Chart A) (hd : 0 ≤ d)
    {v : ℋ (X 3 → F)} (hv : K.Rapid d c v) :
    K.Rapid d c (fun x => v (A.mv x)) := by
  refine .of_decay fun n => .of_sym fun x _ => ?_
  have hs := (hv.decay n).sym hd (A.mv x) trivial
  refine (hs.comp (fits h.bd x)).mono ?_
  have e := (h.inv.bd.dom_of_mv h.nonzero x).trans (Master.dom_wgt (A.mv x)).norm
  have r := Master.wgti (y := A.mv x) e n
  exact r.mul_right (K.val ^ (-c))

theorem rapid_times {v w : ℋ (X 3 → ℂ)}
    (hv : K.Rapid d 0 v) (hw : K.Rapid d c w) :
    K.Rapid d c (fun x => v x * w x) :=
  .of_decay fun n => ((hv.decay n).mul_right hw.band).mono le_rfl le_rfl (by simp)

/-! ## Mask laws -/

theorem tx_reg {m : ℋ Tx} (hm : TxValid m) : Tx.Reg K m := {hm with}

namespace Valid
variable {C : ℋ Config} (V : Valid C)
include V

theorem coeff_flip : Ev (C.P.coeff (fun _ => .pos) .neg = 0) := by
  obtain ⟨P, hp, he⟩ := V.fixed
  evt [he]
  rw [he]
  exact hp.toOk.coeff_flip .pos

theorem coeff (hv : Fin 3 → Hel) (o : Hel) : K.Bd 0 (C.P.coeff hv o) := by
  obtain ⟨P, _, he⟩ := V.fixed
  evrw [he]
  exact K.const_bd _

theorem coeff_pos : K.Lo 0 (C.P.coeff (fun _ => .pos) .pos) := by
  obtain ⟨P, hp, he⟩ := V.fixed
  evrw [he]
  exact (K.const_mag (hp.toOk.coeff_cubic .pos)).lo

theorem tx_coeff (o : Hel) : K.Mag 0 (C.tx.coeff o) := (tx_reg V.tx).coeff_mag o

theorem target_center (ha : Ev (C.amp ≠ 0)) (i : Bool) :
    ∃ z : ℂ, z ≠ 0 ∧ Ev (C.target i 0 = z) := by
  have g : gaussian 0 = 1 := by simp [gaussian]
  cases i
  · obtain ⟨z, he⟩ := V.amp
    refine ⟨z, ?_, ?_⟩
    · apply Ev.const_iff.mp
      evt [he, ha]
      rwa [← he]
    · evt [he]; simp [Config.target, he, g]
  · exact ⟨1, one_ne_zero, Ev.all g⟩

end Valid

theorem lo_cv {x : ℋ ℂ} {z : ℂ} (hx : Cv x z) (hz : z ≠ 0) : K.Lo 0 x := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine (K.const_mag (half_pos hz').ne').lo.mono_left ?_
  rw [Real.norm_of_nonneg (half_pos hz').le]
  exact hx.ev ((continuous_norm.continuousAt (x := z)).eventually
    (le_mem_nhds (half_lt_self hz')))

theorem rapid_from_ordinary {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℋ (X n → F)} (hv : ordinary.Rapid v 1) : K.Rapid 0 0 v := by
  refine .of_decay fun k => .of_sym fun x _ => ?_
  have h := Master.rapid_iff.mp hv x k
  simp only [one_mul] at h
  simp only [neg_zero, Real.rpow_zero, mul_one]
  exact h.of_ordinary

variable [Epoch] {h : ℋ Hop}

namespace ActiveHop
variable (H : ActiveHop h)
include H

theorem goal_rapid (i : Bool) : K.Rapid 0 0 (h.goal i) :=
  rapid_from_ordinary (H.pump i).rapid

theorem goal_center (ha : Ev (h.cfg.amp ≠ 0)) (i : Bool) :
    K.Lo 0 (h.goal i 0) := by
  obtain ⟨z, hz, he⟩ := H.pass.cfg.target_center ha i
  have he' : Cv (h.goal i 0 - z) 0 :=
    ((H.pump i).approx 0).congr_ev (he.mono fun e => by rw [e])
  apply lo_cv _ hz
  simpa only [sub_add_cancel, zero_add] using he'.post (f := (· + z)) (by fun_prop)

theorem triangular : Ev (∀ y, h.weight y .neg .pos = 0) := by
  evt [H.pass.cfg.coeff_flip] with hf
  intro y
  simp [Hop.weight, Config.weight, hf]

theorem coeff_pair (o : Hel) :
    K.Mag 0 (h.cfg.tx.coeff o * h.cfg.P.out.screenCoeff h.cfg.τ) := by
  have V := H.pass.cfg
  have m := Label.screenCoeff_mag (ray_mag H.output_reg V.τ (V.gap none))
  simpa only [zero_add] using (V.tx_coeff o).mul m

theorem coeffTriple (o : Hel) (hv : Fin 3 → Hel) :
    K.Bd 0 (h.cfg.tx.coeff o * h.cfg.P.out.screenCoeff h.cfg.τ * h.cfg.P.coeff hv o) :=
  ((H.coeff_pair o).bd.mul (H.pass.cfg.coeff hv o)).mono (zero_add _).le

theorem weight_rapid (o i : Hel) : K.Rapid 0 0 (fun y => h.weight y o i) := by
  have p := (H.chart 1).rapid le_rfl (H.goal_rapid false)
  have q := (H.chart 2).rapid le_rfl (H.goal_rapid true)
  exact rapid_times (p.smul_zero (H.coeffTriple o _)) q.star

theorem center (ha : Ev (h.cfg.amp ≠ 0)) : K.Lo 0 (h.weight 0 .pos .pos) := by
  simp only [Hop.weight, Config.weight, ite_self, Mat.mv_zero]
  have b := H.goal_center ha
  have bs : K.Lo 0 (star (h.goal true 0)) := (b true).mono_left (Ev.all (norm_star _).ge)
  simpa only [zero_add] using
    ((((H.coeff_pair .pos).lo.mul H.pass.cfg.coeff_pos).mul (b false)).mul bs)

end ActiveHop

omit [Epoch] in
theorem hel_sum {M : Type} [AddCommMonoid M] (f : Hel → M) :
    (∑ i, f i) = f .pos + f .neg := by
  have e : (Finset.univ : Finset Hel) = {.pos, .neg} := by decide
  simp [e]

namespace Stocked
variable [Kit] {L : ℋ Line} (P : Stocked L)
include P

theorem triangular {i : ℕ} (hi : Index L i) :
    Ev (∀ y, L.weights i y .neg .pos = 0) := by
  induction i with
  | zero => exact Ev.all fun _ => by rw [Line.weights]; rfl
  | succ i ih =>
    evt [(P.hop hi.lt).triangular, ih hi.pred] with t ti
    intro y
    rw [Line.weights, hel_sum, t, ti, mul_zero, zero_mul, zero_add]

theorem center (ha : Ev (∀ j < L.count, (L.cfg j).amp ≠ 0))
    {i : ℕ} (hi : Index L i) :
    K.Lo 0 (L.weights i 0 .pos .pos) := by
  induction i with
  | zero => simp only [Line.weights]; exact (K.const_mag one_ne_zero).lo
  | succ i ih =>
    have hm : Ev ((L.hop i).cfg.amp ≠ 0) := by
      evt [ha, hi.lt] with ha hi
      exact ha i hi
    have t := ((P.hop hi.lt).center hm).mul (ih hi.pred)
    rw [zero_add] at t
    apply t.congr
    evt [P.triangular hi.pred] with ti
    rw [Line.weights, hel_sum, Mat.mv_zero, ti, mul_zero, add_zero]

theorem weights_rapid {i : ℕ} (hi : Index L (i+1)) (o a : Hel) :
    K.Rapid 0 0 (fun y => L.weights (i+1) y o a) := by
  induction i generalizing o with
  | zero =>
    refine ((P.hop hi.lt).weight_rapid o a).congr (Ev.all ?_)
    intro
    funext y
    simp [Line.weights]
  | succ i ih =>
    have H := P.hop hi.lt
    have t (k : Hel) := rapid_times (H.weight_rapid o k)
      (H.pull.rapid le_rfl (ih hi.pred k))
    refine ((t .pos).add (t .neg)).congr (Ev.all ?_)
    intro
    funext y
    rw [Line.weights, hel_sum]; rfl

theorem mask : MaskLaw L := by
  obtain ⟨i, e, hi⟩ := P.last
  have C := P.chart hi
  constructor <;> simp only [Line.pull, Line.weight] <;> evrw [e]
  · exact C.bd
  · exact C.det
  · exact C.inv.bd
  · exact P.triangular hi
  · exact P.weights_rapid hi
  · intro ha
    apply P.center _ hi
    evrw [e]
    exact ha

end Stocked

/-! ## Pointwise error calculus -/

/-- Pointwise comparison bookkeeping. `p`, `q` are *exponents*;
names below package the particular cost/accuracy to propagate. -/
structure Tracks (p q : ℝ) (x y : ℋ ℂ) : Prop where
  bd : K.Bd p x
  err : K.Bd q (x-y)

derive_ev Tracks

namespace Tracks
omit [Epoch]
variable {p q p' q' r s : ℝ} {x x' y y' : ℋ ℂ}

theorem refl (hx : K.Bd p x) : Tracks p q x x :=
  ⟨hx, Bd.zero.congr (Ev.all (sub_self _).symm)⟩

theorem congr (h : Tracks p q x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Tracks p q x' y' := by
  evrw [← hx, ← hy]
  exact h

theorem bd' (h : Tracks p q x y) (le : q ≤ p) : K.Bd p y :=
  (h.bd.sub (h.err.mono le)).congr (Ev.all (sub_sub_cancel ..))

theorem product (h : Tracks p q x y) (h' : Tracks p' q' x' y') (le : q ≤ p)
    (hs : p+p' ≤ r) (hf : q+p' ≤ s) (hg : p+q' ≤ s) :
    Tracks r s (x*x') (y*y') := by
  refine ⟨(h.bd.mul h'.bd).mono hs,
    (((h.err.mul h'.bd).mono hf).add (((h.bd' le).mul h'.err).mono hg)).congr ?_⟩
  evt []
  ring

theorem bd_conj (hx : K.Bd p x) : K.Bd p (star x) :=
  hx.mono_left (Ev.all (norm_star _).le)

theorem conj (h : Tracks p q x y) : Tracks p q (star x) (star y) :=
  ⟨bd_conj h.bd, by simpa only [star_sub] using bd_conj h.err⟩

theorem sum {I : Type} {x y : ℋ (I → ℂ)} (s : Finset I) (h : ∀ i, Tracks p q (x i) (y i)) :
    Tracks p q (∑ i ∈ s, x i) (∑ i ∈ s, y i) :=
  ⟨Bd.sum s (fun i _ => (h i).bd), (Bd.sum s (fun i _ => (h i).err)).congr
    (Ev.all (Finset.sum_sub_distrib ..))⟩

end Tracks

/-! ## Comparisons along the line -/

@[expose, price_unfold] def accuracy : ℝ := 10^(-7 : ℤ) * Ep.a

/-- Scalars close with absolute error cost `c+accuracy`; base cost `c`. -/
abbrev TracksAt (c : ℝ) := Tracks (-c) (-(c+accuracy))

namespace TracksAt
variable {c' : ℝ} {x x' y y' : ℋ ℂ}

theorem const (hx : K.Bd 0 x) : TracksAt 0 x x := .refl (by rwa [neg_zero])

theorem zero : TracksAt c 0 0 := .refl .zero

theorem mono (h : TracksAt c x y) (le : c' ≤ c) : TracksAt c' x y :=
  ⟨h.bd.mono (neg_le_neg le), h.err.mono (by price)⟩

theorem mul [Ladder] (h : TracksAt c x y) (h' : TracksAt c' x' y') :
    TracksAt (c+c') (x*x') (y*y') := by
  apply h.product h' <;> price

end TracksAt

@[expose] def shift (δ : ℝ) : Hel → ℝ
  | .pos => 0
  | .neg => δ

/-- Fit and TT comparison (no debris comparison yet, because it
is not needed as input to a relay). -/
structure ReadsAs (s : ℋ Socket) (δ d c : ℝ) (v : ℋ Profile) (w : ℋ (X 3 → Amp)) : Prop where
  fit : Fit s δ d c v
  tt (x : ℋ (X 3)) (i : Hel) :
    TracksAt (c + shift δ i) (s.read v x i) (w x i)

/-- Full split comparison including debris. -/
structure SplitsAs (s : ℋ Socket) (δ d c : ℝ) (v : ℋ Profile) (w : ℋ (X 3 → Amp)) : Prop where
  fit : Fit s δ d c v
  error : Split s δ (c + accuracy) (v - s.mount w)

variable {s : ℋ Socket} {v : ℋ Profile} {w : ℋ (X 3 → Amp)}

theorem read_bd (h : Split s δ c v) (x : ℋ (X 3)) (i : Hel) :
    K.Bd (-(c + shift δ i)) (s.read v x i) := by
  cases i
  · rw [shift, add_zero]; exact h.pos x
  · exact h.neg x

theorem reads_self (h : Fit s δ d c v) : ReadsAs s δ d c v (s.read v) :=
  ⟨h, fun x i => .refl (read_bd h.toSplit x i)⟩

derive_ev ReadsAs
derive_ev SplitsAs

theorem SplitsAs.reads (h : SplitsAs s δ d c v w) :
    ReadsAs s δ d c v w := by
  refine ⟨h.fit, fun x i => ⟨read_bd h.fit.toSplit x i, ?_⟩⟩
  refine ((read_bd h.error x i).mono (by price)).congr ?_
  evt []
  rw [map_sub, Socket.read_mount]
  rfl

theorem tracked_split {u : ℋ (X 3 → Amp)}
    (h : ∀ (x : ℋ (X 3)) (i : Hel), TracksAt (c + shift δ i) (u x i) (w x i)) :
    Split s δ (c + accuracy) (s.mount u - s.mount w) := by
  simp only [← map_sub]
  refine .mount (fun x => ((h x .pos).err.mono ?_)) (fun x => ((h x .neg).err.mono ?_))
  · rw [shift]; price
  · rw [shift]; price

theorem split_triangle {v w x : ℋ Profile}
    (h : Split s δ c (v-w)) (h' : Split s δ c (w-x)) :
    Split s δ c (v-x) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

open Ep (χ)

/-- Regime for the sharp propagation statement. -/
structure Narrow (δ d : ℝ) : Prop where
  δ₀ : 0 ≤ δ
  δ₁ : δ ≤ 0.95
  nonneg : 0 ≤ d
  cap : d ≤ χ / 5

namespace Narrow
variable [Ladder] (N : Narrow δ d)
include N

theorem width : FineWidth d :=
  ⟨N.nonneg, N.cap.trans (by price)⟩

omit [Ladder] in
theorem screen : d ≤ χ / 4 := N.cap.trans (by price [N.nonneg, N.cap])

theorem sharp : SharpAt δ (d + Ep.a) d :=
  ⟨N.δ₀, N.δ₁, N.width.cap, N.width.2,
    .inr ⟨by price [N.cap], by price [N.cap]⟩⟩

theorem master : Master.Allowed 0.95 d :=
  ⟨N.nonneg, N.width.cap, .inr ⟨rfl, by price [N.cap]⟩⟩

end Narrow

variable {f : ℋ LF}

theorem Light.bare (hf : Light d f) : Ep.LFGood (d + Ep.a) 1.001 f :=
  hf.mono le_rfl le_rfl (by norm_num)

namespace ActiveHop
variable (H : ActiveHop h) (k : ℋ ℤ)
include H

theorem sharp_fuel [Ladder] (N : Narrow δ d) (hf : Light d f) (i : Bool) :
    FitTrace (h.pump i) δ d 0 (h.fuel i f k) :=
  ((H.pump i).fit N.master hf k).shift N.δ₁

theorem reads_fuel [Ladder] (N : Narrow δ d) (hf : Light d f) (i : Bool) :
    ReadsAs (h.pump i) δ d 0 (h.fuel i f k 1)
      (fun y o => if o = .pos then h.goal i y else 0) := by
  refine SplitsAs.reads ⟨(H.sharp_fuel k N hf i).one, ?_⟩
  have e := (((H.pump i).error N.master hf k).one.shift N.δ₁).toSplit
  simp only [Pi.sub_apply, fundamental_one] at e
  exact e.mono_cost (by price)

end ActiveHop

/-! ## Feed for bare comparison

Rewrite the priced linear response, normalized down by the extra
gain. Algebraically the gain is then just the diffraction-normalizing
factor `K^(χ/2)`. We can use the bare term at the fundamental --
even when the pumps themselves are cheap, the relay-law accuracy
suffices for the **sharp split** comparison (`split_bare`).
-/

namespace Hop
@[expose] section
variable [Cur] (h : Hop) (f : LF) (k : ℤ) (v : Profile)

/-- Inject a fundamental into the signal slot. -/
def wired : Ep.Feed :=
  Function.update (h.feed f k 0) (leaf 0) (fundamental v)

def primal (a : Addr) : Profile := h.wired f k v a 1

/-- Bare-term estimate of `normalized`. -/
def bare : Profile :=
  K.val ^ (χ/2) • h.gate.bare f k [] (h.primal f k v)

def normalized : Profile :=
  K.val ^ (-h.extra) • h.transfer f k v

theorem wired_zero :
    h.wired f k v (leaf 0) = fundamental v := Function.update_self ..

theorem wired_one : h.wired f k v (leaf 0) 1 = v := by
  rw [wired_zero, fundamental_one]

theorem wired_leg (i : Bool) :
    h.wired f k v (leaf (leg i)) = h.fuel i f k := by
  have ne : leaf (leg i) ≠ leaf 0 := by cases i <;> decide
  rw [wired, Function.update_of_ne ne, feed_leg]

theorem wired_read :
    row.read 1 (h.wired f k v) =
      Function.update (row.read 1 (h.feed f k 0)) (leaf 0) v := by
  funext a
  by_cases ha : a = leaf 0
  · rw [ha, Function.update_self, Far.Row.read, tone_zero, wired_one]
  · rw [Far.Row.read, wired, Function.update_of_ne ha, Function.update_of_ne ha]
    rfl

end
end Hop

omit [Epoch] in
theorem leaf_signal : Ev (leaf 0 ∈ row.inputs) := Ev.all (by intro; decide)

omit [Epoch] in
theorem ins_row : row.inputs = shape.ins := by decide

namespace ActiveHop
variable (H : ActiveHop h) (k : ℋ ℤ)
include H

theorem primal_cost [Ladder] (N : Narrow δ d) (hf : Light d f)
    (hv : Fit h.input δ d c v) :
    RowCost row c (fun a p => Fit (h.gate.consumes a) δ d p (h.primal f k v a)) := by
  refine .one leaf_signal (fun a ha => ?_) (fun a ha ne => ?_)
  · evrw [ha]
    simp only [Hop.primal, Hop.wired_one, Hop.consumes_zero]
    exact hv
  · simp only [ins_row] at ha
    obtain ⟨i, e⟩ := (leaf_cases (h := h) ha).resolve_left (Ev.not_iff.mp ne)
    evrw [e]
    simp only [Hop.primal, Hop.wired_leg, Hop.consumes_leg]
    exact (H.sharp_fuel k N hf i).one

theorem wired_ok [Ladder] (hf : Light topCap f) (hv : K.Rapid topCap c v)
    (a : ℋ Addr) (ha : Ev (a ∈ row.inputs)) :
    ∃ p, Ep.Safe topCap p (h.wired f k v a) ∧ K.TrReal (h.wired f k v a) := by
  simp only [ins_row] at ha
  rcases leaf_cases (h := h) ha with e | ⟨i, e⟩
  · refine ⟨c, ?_⟩
    evrw [e]
    simp only [Hop.wired_zero]
    exact ⟨safe_fundamental hv, K.trReal_fundamental v⟩
  · have j := H.fit_fuel k top_fin hf i
    refine ⟨0-1, ?_⟩
    evrw [e]
    simp only [Hop.wired_leg]
    exact ⟨j.safe, j.real⟩

theorem norm_factor : K.Bd rowSlack (K.val ^ (-h.extra)) := by
  apply Bd.of_le
  evt [H.pass.ends] with e
  have q := abs_le.mp e.extra
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le.mpr q.1)

theorem scatter [Kit] : BareLaw h.gate [] :=
  ScatterLaw.link H.gate (Ev.all (by intro; rw [Hop.keys]; exact Finset.mem_singleton_self _))
    (hlink h)

variable [Kit] [Ladder]

theorem priced_bare (hf : Light topCap f) (hv : K.Rapid topCap c v) :
    K.Pays (c + Ep.b - stepLoss - rowSlack) (h.normalized f k v - h.bare f k v) := by
  have hp := ((H.relayRule k .one).bare (H.data_ready k hf) hv).smul H.norm_factor
  have hb := H.scatter.raw_to_bare_real (topAdd ▸ hf.bare) k (H.wired_ok k hf hv)
  unfold Hop.bare
  refine Pays.of_similar ?_ (.sub .refl (hb.smul (K.pow_mag (χ/2)).bd.modt))
  apply hp.congr
  evt []
  rw [smul_sub, smul_smul, Gate.gain, h.gainExp,
    ← Real.rpow_add K.pos, show -h.extra + (χ/2 + h.extra) = χ/2 by ring]
  rw [h.row_eq, Hop.wired_read]
  rfl

theorem split_bare (N : Narrow δ d) (hf : Light d f)
    (hv : Fit h.input δ d c v) :
    Split h.output δ (c + accuracy) (h.normalized f k v - h.bare f k v) :=
  .of_pays (H.priced_bare k (hf.weaken N.width.2) (hv.rapid.mono N.width.2 le_rfl))
    (by price) (by price [N.δ₁])

end ActiveHop

/-! ## Evaluating the screen formula -/

@[expose] section

def Config.term (C : Config) (v p q : X 3 → Amp)
    (x : X 3) (o : Hel) (i : Fin 3 → Hel) : ℂ :=
  (C.tx.coeff o * C.P.out.screenCoeff C.τ * C.P.coeff i o) *
    ((v ((C.pullSlot 0).mv x) (i 0) * p ((C.pullSlot 1).mv x) (i 1)) *
      star (q ((C.pullSlot 2).mv x) (i 2)))

namespace Hop
variable [Cur] (h : Hop)

/-- Screen formula with actual input TT data. -/
def screenOut (f : LF) (k : ℤ) (v : Profile) : X 3 → Amp :=
  h.gate.onScreen [] h.cfg.τ (h.gate.reads (h.primal f k v))

/-- Mask action, using reference pumps and the supplied TT data. -/
def whole (w : X 3 → Amp) (x : X 3) (o : Hel) : ℂ :=
  ∑ i, h.weight x o i * w (h.cfg.pull.mv x) i

/-- TT from the pump profile. -/
def fireTT (f : LF) (k : ℤ) (b : Bool) : X 3 → Amp :=
  (h.pump b).read (h.fuel b f k 1)

/-- Pump TT reference. -/
def pale (b : Bool) (x : X 3) (i : Hel) : ℂ :=
  if i = .pos then h.goal b x else 0

variable (f : LF) (k : ℤ) (v : Profile)

theorem reads_zero :
    h.gate.reads (h.primal f k v) (leaf 0) = h.input.read v := by
  rw [Gate.reads, primal, wired_one, consumes_zero]

theorem reads_leg (b : Bool) :
    h.gate.reads (h.primal f k v) (leaf (leg b)) = h.fireTT f k b := by
  rw [Gate.reads, primal, wired_leg, consumes_leg]
  rfl

theorem screen_eq (ht : h.cfg.tx.d = 0)
    (hm : ∀ z, h.gate.mismatch [] z = Real.pi * K.val ^ χ * (h.cfg.τ ⬝ᵥ z)^2)
    (hr : h.cfg.τ ⬝ᵥ h.cfg.P.out.ray ≠ 0) (x : X 3) (o : Hel) :
    h.screenOut f k v x o =
      ∑ i, h.cfg.term (h.input.read v)
        (h.fireTT f k false) (h.fireTT f k true) x o i := by
  rw [screenOut, Gate.onScreen, h.tx, Tx.send, Tx.back, ht, sub_zero]
  change h.cfg.tx.coeff o * (show Collision 3 from row.collision h.gate.label).screen
    (h.gate.mismatch []) h.cfg.τ (h.gate.reads (h.primal f k v) ∘ leaf) (h.cfg.tx.A.inv.mv x) o = _
  rw [show (row.collision h.gate.label : Collision 3) = h.cfg.P from h.collision, Collision.screen]
  simp only [Collision.screenWith, hm, Label.dot_screen hr, sq, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, Collision.factor, Fin.prod_univ_three]
  simp only [Config.term, Config.pullSlot, Mat.mm_mv, Function.comp_apply]
  rw [reads_zero, ← h.reads_leg f k v false, ← h.reads_leg f k v true]
  rfl

theorem whole_eq (w : X 3 → Amp) (x : X 3) (o : Hel) :
    h.whole w x o =
      ∑ i, h.cfg.term w (h.pale false) (h.pale true) x o i := by
  let e (j : Hel) (a : Fin 3) := if a = 0 then j else .pos
  refine Fintype.sum_of_injective e (fun _ _ he => congrFun he 0) _ _ ?_ ?_
  · intro i hi
    by_cases h₁ : i 1 = .pos
    · by_cases h₂ : i 2 = .pos
      · exact (hi ⟨i 0, funext fun j => by fin_cases j <;> simp [e, h₁, h₂]⟩).elim
      simp [Config.term, pale, h₂]
    simp [Config.term, pale, h₁]
  · intro j
    suffices ∀ a g p q : ℂ, a*p*q*g = a*(g*p*q) from this _ _ _ _
    intros
    ring

end Hop
end

omit [Epoch] in
theorem shift_nonneg (hδ : 0 ≤ δ) (i : Hel) : 0 ≤ shift δ i := by
  cases i
  · exact le_rfl
  · exact hδ

omit [Epoch] in
theorem shift_three (hδ : 0 ≤ δ) (i : Fin 3 → Hel) (o : Hel) :
    shift δ o ≤ shift δ (i 0) + shift δ (i 1) + shift δ (i 2) ∨
      ((i = fun _ => .pos) ∧ o = .neg) := by
  have b (j : Fin 3) (_ : j ∈ Finset.univ) := shift_nonneg hδ (i j)
  rw [← Fin.sum_univ_three (fun j => shift δ (i j))]
  cases o
  · exact .inl (Finset.sum_nonneg b)
  by_cases h : ∃ j, i j = .neg
  · left
    obtain ⟨j, e⟩ := h
    rw [← e]
    exact Finset.single_le_sum b (Finset.mem_univ j)
  · right
    refine ⟨funext fun j => ?_, rfl⟩
    cases he : i j
    · rfl
    · exact (h ⟨j, he⟩).elim

namespace ActiveHop
variable (H : ActiveHop h) (k : ℋ ℤ) [Ladder]
include H

/-- Compare the two screen evaluations by TT terms. Even after
conjugations, the shifted costs of inputs cover the shifted output
cost ... except when the term vanishes altogether. -/
theorem screen_tracks (N : Narrow δ d) (hf : Light d f)
    (hv : ReadsAs h.input δ d c v w) (x : ℋ (X 3)) (o : Hel) :
    TracksAt (c + shift δ o)
      (h.screenOut f k v x o)
      (h.whole w x o) := by
  have he : Ev (h.screenOut f k v x o =
      ∑ i, h.cfg.term (h.input.read v) (h.fireTT f k false) (h.fireTT f k true) x o i) := by
    evt [H.pass.cfg.center, H.pass.mismatch, (H.pass.cfg.gap none).ne_zero] with hc hm ht
    exact h.screen_eq _ _ _ hc hm ht _ _
  evrw [he]
  simp only [Hop.whole_eq]
  refine Tracks.sum _ fun i => ?_
  rcases shift_three N.δ₀ i o with hs | ⟨rfl, rfl⟩
  · have t (b : Bool) := (H.reads_fuel k N hf b).tt
    exact ((TracksAt.const (H.coeffTriple o i)).mul <|
      ((hv.tt _ (i 0)).mul (t false _ (i 1))).mul (t true _ (i 2)).conj).mono (by price [hs])
  · apply TracksAt.zero.congr <;> evt [H.pass.cfg.coeff_flip] with he
      <;> simp [Config.term, he]

/-- Sharp comparison step. The path to the new TT reference is
`normalized` → `bare` → mount `screenOut` → mount `whole`. -/
theorem sharp [Kit] (N : Narrow δ d) (hf : Light d f)
    (hv : ReadsAs h.input δ d c v w) :
    SplitsAs h.output δ d c (h.normalized f k v) (h.whole w) := by
  have hs := H.scatter.screen N.sharp N.screen (H.screen _) hf.bare k
    (H.primal_cost k N hf hv.fit)
  have hb := H.split_bare k N hf hv.fit
  have hc : Split h.output δ (c+accuracy) (h.bare f k v - h.output.mount (h.screenOut f k v)) :=
    hs.central.mono_cost (by price)
  have ht := H.screen_tracks k N hf hv
  refine ⟨?_, split_triangle hb (split_triangle hc (tracked_split ht))⟩
  have hr := (H.rapid k N.width hf hv.fit.rapid).smul H.norm_factor
  have hs' : Split h.output δ c (h.bare f k v) := hs.split
  exact .of_split
    (((hb.mono_cost (by price)).add hs').congr (Ev.all (sub_add_cancel ..))) N.δ₀ hr

end ActiveHop

/-! ## Composition -/

namespace Line
variable [Cur] (L : Line) (w : X 3 → Amp)

/-- Predicted TT reference along the line. -/
@[expose] def reference (j : ℕ) (x : X 3) (o : Hel) : ℂ :=
  ∑ i, L.weights j x o i * w ((L.pulls j).mv x) i

theorem reference_zero : L.reference w 0 = w := by
  funext x o
  simp [reference, weights, pulls]

theorem reference_succ (j : ℕ) :
    L.reference w (j+1) = (L.hop j).whole (L.reference w j) := by
  funext x o
  unfold Hop.whole reference
  simp only [weights, pulls, Mat.mm_mv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  rfl

end Line

omit [Epoch] in
theorem rapid_amp {w : ℋ (X 3 → Amp)} (h : ∀ i : Hel, K.Rapid d c (fun x => w x i)) :
    K.Rapid d c w := by
  let ins (i : Hel) : ℂ →L[ℝ] Amp := ContinuousLinearMap.single ℝ (fun _ => ℂ) i
  have t (i : Hel) := (h i).clm (ins i)
  refine ((t .pos).add (t .neg)).congr ?_
  evt []
  funext x i
  cases i <;> simp [ins]

theorem MaskLaw.pointwise_rapid {L : ℋ Line} (M : MaskLaw L)
    (hd : 0 ≤ d) (hw : K.Rapid d c w) :
    K.Rapid d c (L.pointwise w) := by
  refine rapid_amp fun o => ?_
  have C : Chart L.pull := ⟨M.pull, M.det⟩
  have t (i : Hel) := rapid_times ((M.rapid o i).mono hd le_rfl)
    ((C.rapid hd hw).clm (ContinuousLinearMap.proj i))
  simp only [Line.pointwise, hel_sum]
  exact (t .pos).add (t .neg)

namespace Stocked

variable [Ladder] [Kit] {L : ℋ Line} (P : Stocked L) (k : ℋ ℤ)
include P

/-- TT comparison before the last hop (no extra gain yet). -/
theorem reads (N : Narrow δ d) (hf : Light d f) (hv : Fit L.input δ d c v)
    {j : ℕ} (hj : Index L (j+1)) :
    ReadsAs (L.station j) δ d c (L.via f k v j) (L.reference (L.input.read v) j) := by
  induction j with
  | zero =>
    simp only [Line.reference_zero]
    exact reads_self hv
  | succ j ih =>
    have hs := ((P.hop hj.pred.lt).sharp (k + L.elapsed j) N hf (ih hj.pred)).reads
    have e : Ev ((L.hop j).extra = 0) :=
      hj.lt.mono fun hj => ite_eq_right hj.ne
    unfold Hop.normalized at hs
    evrw [e] at hs
    simp only [neg_zero, Real.rpow_zero, one_smul] at hs
    simp only [Line.via, Line.reference_succ]
    exact hs

theorem splits (N : Narrow δ d) (hf : Light d f) (hv : Fit L.input δ d c v) :
    SplitsAs L.output δ d c
      (K.val ^ (-L.extra) • L.transfer f k v) (L.pointwise (L.input.read v)) := by
  obtain ⟨j, e, hj⟩ := P.last
  have hs := (P.hop hj.lt).sharp (k + L.elapsed j) N hf (P.reads k N hf hv hj)
  have hex : Ev ((L.hop j).extra = L.extra) := e.mono fun he => ite_eq_left he.symm
  change SplitsAs _ _ _ _ (K.val ^ (-L.extra) • L.via f k v L.count)
    (L.reference (L.input.read v) L.count)
  evrw [← P.output, e, ← hex]
  simp only [Line.via, Line.reference_succ]
  exact hs

/-- Sharp central split comparison along a line. Use here the full
comparison (including debris) from the final hop. -/
theorem sharp (N : Narrow δ d) (hf : Light d f) (hv : Fit L.input δ d c v) :
    Fit L.output δ d c (K.val ^ (-L.extra) • L.transfer f k v) ∧
    Fit L.output δ d (c + accuracy)
      (K.val ^ (-L.extra) • L.transfer f k v - L.output.mount (L.pointwise (L.input.read v))) := by
  have hs := P.splits k N hf hv
  have hr := (P.mask.pointwise_rapid N.nonneg (hv.rapid.read L.input)).mount L.output
  exact ⟨hs.fit, .of_split hs.error N.δ₀
    ((hs.fit.rapid.mono le_rfl (by price)).sub hr)⟩

end Stocked

theorem provenance_move {s' : ℋ Socket} {i i' : ℋ ℤ} {p : ℝ} {v' : ℋ Profile}
    (h : Provenance s f i p v) (hs : Ev (s = s')) (hi : Ev (i = i'))
    (hv : Ev (v = v')) : Provenance s' f i' p v' := by
  intro g hg a ha hs'
  dsimp only
  have he : Ep.Cell.duration ((Ep.Cell.gate g i).prev a) =
      Ep.Cell.duration ((Ep.Cell.gate g i').prev a) := by
    apply stdPart_congr
    evt [hi]; rw [hi]
  evrw [← hs] at hs'
  obtain ⟨hd, u, hu, hw⟩ := h hg ha hs'
  rw [← he]
  refine ⟨hd, u, hu, ?_⟩
  evrw [← hi, ← hv]
  exact hw

namespace Stocked
variable [Ladder] [Kit] {L : ℋ Line} (P : Stocked L) (k : ℋ ℤ)
include P

/-- We've also tracked the cost up to the last hop; now from that
hop we get full provenance along the final long leg as well. -/
theorem provenance (N : Narrow δ d) (hf : Light d f) (hv : Fit L.input δ d c v)
    {p : ℝ} (hp : Ev (p ≤ c - L.extra)) :
    Provenance L.output f (k + L.ticks) p (L.transfer f k v) := by
  obtain ⟨j, e, hj⟩ := P.last
  have H := P.hop hj.lt
  have hx := (P.reads k N hf hv hj).fit.rapid.mono N.width.2 le_rfl
  have hp' : Ev (p + (L.hop j).gate.gainExp [] ≤ c + 1) := by
    evt [e, hp]
    have ex : (L.hop j).extra = L.extra := ite_eq_left e.symm
    rw [Hop.gainExp, ex]
    price [hp]
  have hl := H.pass.delay.mono fun h => h.1
  intro g hg
  refine provenance_move (PriceCells.leg H.gate (k + L.elapsed j) H.link
    (H.data_ready (k + L.elapsed j) (hf.weaken N.width.2)) hx hp' hl) ?_ ?_ ?_ hg
  · change Ev (L.station (j+1) = _)
    evrw [← e]
    exact P.output
  · evt [P.elapsed, e] with he e
    rw [Hop.shift, L.plus, ← e, he]
  · evt [e]
    rw [Line.transfer, e, Line.via]
    rfl

theorem propagation : Propagation L k where
  rapid hd hd' _ hf _ _ hv := P.rapid k ⟨hd, hd'⟩ hf hv (Ev.all le_rfl)
  add hf _ _ _ _ hv hw := P.add k hf hv hw _ (Ev.all le_rfl)
  smul hf _ _ hv _ hz := P.smul k hf hv hz _ (Ev.all le_rfl)
  sync hf hf' _ h hk _ _ _ _ hv hw he := P.via_sync k hf hf' hv hw h he _ (Ev.all le_rfl)
    (by evrw [P.elapsed]; exact hk)
  plot hf hp _ _ hv h := P.via_plot k hf hp hv h _ (Ev.all le_rfl)
  translate hd hu _ hf hp _ _ hv _ hz h := by
    have t := P.twist k ⟨hd, hu⟩ hf hp hv _ (Ev.all le_rfl) _ hz
    simp only [Twists, Pi.zero_apply, mul_zero] at t
    exact fun y => mode_zero.mp (t (fun x => mode_zero.mpr (h x)) y)
  screen hf _ _ hv _ h := by
    by_contra hn
    obtain ⟨y, hy, n⟩ := P.footprint k hf hv _ (Ev.all le_rfl) _ hn
    exact n (h y hy)
  sharp hδ hd _ hf _ hv := P.sharp k ⟨hδ.1, hδ.2, hd.1, hd.2⟩ hf hv
  provenance hδ hd _ hf _ hv _ hp := P.provenance k ⟨hδ.1, hδ.2, hd.1, hd.2⟩ hf hv hp

/-- Assembly with `Logic.Flow`. -/
theorem active : ActiveLine L where
  pass := P.pass
  installed := P.installed
  mask := P.mask
  hop := P.hop
  propagate := P.propagation
  transport := P.transport
  cert := P.cert
  bank := P.bank
  sent hr k := P.sent k hr
  transit hr k := P.transit k hr

end Stocked

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
