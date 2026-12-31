module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.FramesAndStationMoments
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureInducedByStress
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Offset

/-!
# Context for building the spatial paths

A day and an indexed family of sampling times are fixed. We'll
work on a single belt `pad` (which includes the spare, for the mass
recipe). We'll use auxiliary transmissions to a larger closed belt
`field`, and paths using masks supported up to the whole of `v.Q`.
Prices are measured throughout by powers of a fixed unit of account.

Also the basic route calculus. The key predicates `Reach` and `Pays`
are recipes (readings as finite sums of routes). Here a route is a
single path with coefficients kept below a given price. Recipes
must hold across all probes (all scalar inputs, read locations and
sampling slots) for this console. We want to move from the basic
one-gate broadcasts (`Fan`) to powerful recipes at the hub. A key
freedom is scaling a recipe by a coefficient which can vary with
slot and read location, by multiplying it into each last gate.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick
set_option autoImplicit false

namespace Scatter

section
variable [Scale] [Params]

/-- Price unit. -/
abbrev coin := cost 555

/-- Like `Nib`, but at console prices. -/
structure Cushion (v : Venue) (D L : Set AsymptoticVector3) where
  val : AsymptoticVector3 → 𝓡
  tab : Tab (Box.jet v.b.Ω (ball coin)) val coin
  inside : Inside v.b.Ω L val
  one : ∀ x ∈ D, val x = 1

/-- Fixed for the path construction. -/
class Console where
  v : Venue
  geo : Vie
  day : Day v geo
  Slot : Type
  [ix : Index Slot]
  time : Slot → 𝓡
  varies : Varies time
  wide_time : ∀ i, time i ∈ wide
  pad : Set AsymptoticVector3
  field : Set AsymptoticVector3
  closed : IsClosed field
  fits : pad ⊆ field
  inside : field ⊆ v.Q
  soft : Cushion v pad field
  broad : Cushion v field v.Q

attribute [implicit_reducible, instance] Console.ix

omit [Scale] in
theorem coin_ge : 1 ≤ coin := one_le_cost _

omit [Scale] in
theorem coin_pow {m n : ℕ} (h : m ≤ n) : coin ^ m ≤ coin ^ n :=
  pow_le_pow_right₀ coin_ge h

namespace Console

variable [Console]

abbrev Ω := v.b.Ω
abbrev box := Box.jet Ω (ball coin)
abbrev frame (i : Slot) := geo.shot (time i)
abbrev L (i : Slot) (x : AsymptoticVector3) := (frame i x).L
abbrev Y (i : Slot) := (frame i).Y

theorem op : OpenRep Ω := day.venue.board.openΩ
theorem tk (i) : time i ∈ v.b.U := day.venue.wide (wide_time i)
theorem frame_ok (i) : (frame i).OK Ω := day.vie.shot (tk i)

theorem lamp_ok (i) {x} (hx : x ∈ Ω) : (L i x).OK :=
  ((frame_ok i).spot _ hx).lamp

theorem law : KSet v.Q := day.venue.law
theorem housed : v.Q ⊆ Ω := day.venue.cover.trans day.venue.workspace
theorem small : pad ⊆ v.Q := fits.trans inside

abbrev Panel (E : Type) := Slot → AsymptoticVector3 → E

variable {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {n m : ℕ} {r : Panel 𝓡} {f : Panel E}

theorem source {p : AsymptoticVector3 → E} (hp : RegularOn p Ω) (hi : Inside Ω v.Q p) :
    Source Ω p :=
  ⟨hp, v.Q, law, housed, hi⟩

/-- Affordable smooth family, priced by degree. -/
abbrev Buy (n : ℕ) (f : Panel E) := Bill box f (coin ^ n)

theorem Buy.up (h : Buy n f) (le : n ≤ m) : Buy m f :=
  h.mono (coin_pow le)

theorem Buy.reg (h : Buy n f) (i : Slot) : RegularOn (f i) Ω :=
  (h.tab i).reg

theorem Buy.unit {c : E} (hc : ‖c‖ ≤ 1) : Buy 0 (fun _ _ => c) :=
  (Bill.const (Tab.const c)).mono (hc.trans_eq (pow_zero coin).symm)

theorem Buy.scale [ModelVectorSpace E E₀] (hr : Buy n r) (hf : Buy m f) :
    Buy (n + m) (fun i x => r i x • f i x) :=
  (hr.smul hf).mono (pow_add coin n m).symm.le

/-! ## Geometry prices -/

theorem freeze {S : FieldOn E} {A} (h : Tab (sunny.box v.b) S A) :
    Bill (Box.jet Ω (ball (cost 545))) (fun i => slice S (time i)) A :=
  (Bill.const h).atTime varies tk wide_time

variable [HarmonicTransfer.FarApart]

theorem restrict {A} (h : Bill (Box.jet Ω (ball (cost 545))) f A) :
    Bill box f A :=
  h.restrict (.jet .rfl (ball_subset (by tfast)))

theorem afford {S : FieldOn E} (h : Tab (sunny.box v.b) S (cost 545)) :
    Buy 1 (fun i => slice S (time i)) :=
  (restrict (freeze h)).mono (by tfast)

theorem buy_Y : Buy 1 Y := afford day.rate.Y
theorem buy_L : Buy 1 L := afford day.rate.L
theorem buy_F : Buy 1 (fun i x => (frame i x).F) := afford day.rate.F
theorem buy_density : Buy 1 (fun i => (frame i).density) := afford day.rate.density
theorem buy_inverse : Buy 1 (fun i => (frame i).density⁻¹) := afford day.rate.inverse

/-! ## The two frames

For the length fields we shrink directions to obtain *relative*
jets. Duality keeps both length and reciprocal within budget.
-/

private theorem w_wide (j) :
    Bill (Box.jet Ω (ball (cost 545))) (fun i x => (L i x).w (asymptoticUnitVec j)) (cost 546) := by
  have l := freeze day.rate.L
  exact (l.snd.snd.snd.cross (l.fst.fst.mulVec
    ((Bill.const (Tab.const (asymptoticUnitVec j))).mono (norm_asymptoticUnitVec j).le))).mono
      (by tfast)

theorem cheap_w (j) : Bill box (fun i x => (L i x).w (asymptoticUnitVec j)) (cost 546) :=
  restrict (w_wide j)

theorem cheap_n : Bill box (fun i x => (L i x).n) (cost 545) :=
  (restrict (freeze day.rate.L)).snd.snd.snd

theorem cheap_dual (j) : Bill box (fun i x => (L i x).dualW j) (cost 546) :=
  let g := (restrict (freeze day.rate.L)).fst.fst.adjugate.transpose
  (cheap_n.cross (g.col j)).mono (by tfast)

private theorem length_min (i) {x} (hx : x ∈ Ω) :
    (cost 546)⁻¹ ≤ ‖(L i x).w (asymptoticUnitVec 0)‖ := by
  rw [← one_div, div_le_iff₀' (Real.exp_pos _)]
  have b := norm_dotProduct_le ((L i x).dualW 0) ((L i x).w (asymptoticUnitVec 0))
  rw [(lamp_ok i hx).dual_w 0 (by decide), ite_eq_left rfl, norm_one] at b
  exact b.trans (mul_le_mul_of_nonneg_right (((cheap_dual 0).tab i).jet_norm hx) (norm_nonneg _))

private theorem size_jet (i) {x} (hx : x ∈ Ω) :
    JetBound (ball coin) (fun y => (L i y).size) x ‖(L i x).w (asymptoticUnitVec 0)‖ := by
  have h := (((w_wide 0).tab i).jet_cjet hx).map.narrow
    (r := coin⁻¹) (by tfast) (by tfast) (le_trans (by tfast) (length_min i hx))
  exact ((h.toOffset (norm_nonneg _)).cjet le_rfl).clen (lamp_ok i hx).w_zero_ne le_rfl

theorem cheap_size : Bill box (fun i x => (L i x).size) (cost 546) := by
  have s : Store Ω (fun i x => (L i x).size) :=
    (cheap_w 0).store.joint.clen (fun _ hp => (lamp_ok _ hp.2).w_zero_ne)
  exact ⟨s, fun i => Tab.of_jet (s.slice i) (Real.exp_pos _).le fun _ hx =>
    (size_jet i hx).mono (((cheap_w 0).tab i).jet_norm hx)⟩

theorem cheap_recip : Bill box (fun i x => (L i x).size⁻¹) (cost 546) := by
  have s : Store Ω (fun i x => (L i x).size⁻¹) :=
    cheap_size.store.joint.inv (fun _ hp => (lamp_ok _ hp.2).size_ne)
  refine ⟨s, fun i => Tab.of_jet (s.slice i) (Real.exp_pos _).le fun _ hx => ?_⟩
  exact ((size_jet i hx).inv (lamp_ok i hx).size_ne (norm_clen _).symm.le).mono
    ((inv_anti₀ (inv_pos.mpr (Real.exp_pos _)) (length_min i hx)).trans_eq (inv_inv _))

theorem cheap_p : Bill box (fun i x => (L i x).p) (cost 547) :=
  (cheap_recip.smul (cheap_w 0)).mono (by tfast)

theorem cheap_q : Bill box (fun i x => (L i x).q) (cost 548) :=
  (cheap_n.cross cheap_p).mono (by tfast)

end Console

namespace Ink

private def amount : Ink → ℕ
  | .add u v => u.amount + v.amount
  | .mul u v => u.amount + v.amount
  | _ => 1

open Console

private theorem eval_bill [Console] [HarmonicTransfer.FarApart] (u : Ink) :
    Bill box (fun i x => u.eval (L i x)) (cost 548 ^ u.amount) := by
  induction u with
  | const c =>
    exact (Bill.const (Tab.const (AsymptoticField.fixed c))).mono
      ((norm_fixed_le c).trans (one_le_pow₀ (one_le_cost _)))
  | size => exact cheap_size.mono (by change _ ≤ cost 548 ^ 1; tfast)
  | recip => exact cheap_recip.mono (by change _ ≤ cost 548 ^ 1; tfast)
  | n j => exact (cheap_n.apply j).mono (by change _ ≤ cost 548 ^ 1; tfast)
  | p j => exact (cheap_p.apply j).mono (by change _ ≤ cost 548 ^ 1; tfast)
  | q j => exact (cheap_q.apply j).mono (pow_one _).symm.le
  | w j k => exact ((cheap_w j).apply k).mono (by change _ ≤ cost 548 ^ 1; tfast)
  | dual j k => exact ((cheap_dual j).apply k).mono (by change _ ≤ cost 548 ^ 1; tfast)
  | add u v hu hv =>
    rw [amount]
    exact (hu.add hv).mono (max_le
      (pow_le_pow_right₀ (one_le_cost _) (Nat.le_add_right ..))
      (pow_le_pow_right₀ (one_le_cost _) (Nat.le_add_left ..)))
  | mul u v hu hv =>
    rw [amount, pow_add]
    exact hu.mul hv

end Ink

end

open Console

/-- Each *fixed* polynomial palette coefficient will fit in one coin. -/
theorem Ink.buy (u : Ink) :
    ∀ᶠ _p : Params in separated, ∀ [Scale] [Console] [HarmonicTransfer.FarApart],
      Buy 1 (fun i x => u.eval (L i x)) := by
  have early : Earlier 555 (fun p => (u.amount : ℝ) * p.B 548) := by
    intro a b hab
    simp only [Params.B, Params.K, hab _ (by decide : (548 : ℚ) < 555)]
  filter_upwards [early.eventually_lt_B] with p hp
  intro _ _ _
  exact u.eval_bill.mono (by
    dsimp only [coin, cost]
    rw [pow_one, ← Real.exp_nat_mul, Real.exp_le_exp]
    exact hp.le)

/-! ## Broadcasts with priced coefficients -/

namespace Console

section
variable [Scale] [Params] [Console]

theorem buy_cushion {D X} (c : Cushion v D X) :
    Buy 1 (fun _ => c.val) :=
  (Bill.const c.tab).mono (pow_one _).symm.le

/-- A test of a recipe. Input and read location on the pad. -/
structure Probe where
  i : Slot
  f : AsymptoticVector3 → 𝓡
  reg : RegularOn f Ω
  valid : Inside Ω pad f
  x : AsymptoticVector3
  mem : x ∈ pad

namespace Probe
variable (p : Probe)

abbrev s := frame p.i
abbrev pt := Y p.i p.x
abbrev lamp := L p.i p.x

theorem ok : p.s.OK Ω := frame_ok _
theorem hx : p.x ∈ Ω := housed (small p.mem)
theorem light : p.lamp.OK := lamp_ok p.i p.hx
theorem src : Source Ω p.f := source p.reg (p.valid.mono small)

end Probe

abbrev rate (d : ℕ) : Family Slot → Prop := Cheap box v.Q (coin ^ d)

/-- A route at price exponent d, length at most n, from hub to q. -/
def Route (d n : ℕ) (q : Terminal) (w : Way (Family Slot)) : Prop :=
  w.OK (rate d) hub q ∧ w.length ∈ Icc 1 n

def run (w : Way (Family Slot)) (i : Slot) :=
  (w.pick i).run (frame i) Ω

/-- Outbound broadcast from the hub to the stations. Return
levels can go up to 5 or 6 depending on the order. The asserted
recipe works on the *larger* belt. -/
def Fan (b : Tone) (k : Fin 3) : Prop :=
  ∀ l, 5 ≤ l → l ≤ b.order + 2 →
    ∃ n : ℕ, ∃ w : Fin n → Way (Family Slot), ∃ d : Fin n → Station,
      (∀ j, Route 2 1 ⟨d j, l⟩ (w j)) ∧
      ∀ p : Probe, ∀ y ∈ field,
        b.value p.s Ω p.f y • asymptoticUnitVec k =
          ∑ j, run (w j) p.i p.f y • tag (d j)

/-- Setting after choosing separation to pay for all the broadcasts. -/
class Broadcasts : Prop where
  fan : ∀ b k, Fan b k

end
end Console
end Scatter

/-! ## Hub routes and operations -/

variable [Scale]

namespace Shot

theorem gate_pre (s : Shot) (U : Set AsymptoticVector3) (u v c d n j)
    (a f : AsymptoticVector3 → 𝓡) :
    s.gate U u v (fun y => a y • c y) d n j f = s.gate U u v c d n j (a * f) := by
  funext x
  rw [s.gate_scale u v c d n j (a := a) (fun _ => rfl) (one_smul 𝓡 _).symm, one_mul]

theorem gate_post (s : Shot) (U : Set AsymptoticVector3) (u v c d n j)
    (a f : AsymptoticVector3 → 𝓡) :
    s.gate U u v c (fun y => a y • d y) n j f = a * s.gate U u v c d n j f := by
  funext x
  rw [s.gate_scale u v c d n j (a := 1) (fun _ => (one_smul 𝓡 _).symm) rfl, one_mul]
  rfl

end Shot

namespace Scatter.Console
variable [Params] [Console]

abbrev Path := Way (Family Slot)
abbrev Leg := Edge (Family Slot)

variable {d k m n : ℕ} {q : Terminal} {w z : Path} {a : Panel 𝓡} {c : Family Slot}

theorem rate_up (hc : rate d c) (h : d ≤ k) : rate k c :=
  ⟨Buy.up hc.bill h, hc.inside⟩

theorem rate_source (hc : rate d c) (i) : Source Ω (c i) :=
  source ((hc.bill.tab i).reg) (hc.inside i)

theorem rate_scale (ha : Buy k a) (hc : rate d c) :
    rate (k + d) (fun i x => a i x • c i x) :=
  ⟨ha.scale hc.bill, fun i => (hc.inside i).smul _⟩

theorem run_append (w z : Path) (i f) :
    run (w ++ z) i f = run z i (run w i f) := by
  simp only [run, Way.pick, Way.mapCols, List.map_append, Way.run_append]

namespace Route

theorem up (h : Route d m q w) (le : d ≤ k) : Route k m q w :=
  ⟨h.1.mono (fun _ hc => rate_up hc le), h.2⟩

theorem act [Projection] (h : Route d m q w) (i) :
    Act Ω (fun f => RegularOn f Ω) (run w i) :=
  (h.1.pick law housed i).act (frame_ok i) op

theorem app (h : Route d m hub w) (g : Route d n q z) :
    Route d (m + n) q (w ++ z) := by
  refine ⟨h.1.append g.1, ?_⟩
  rw [List.length_append]
  exact ⟨le_add_right h.2.1, add_le_add h.2.2 g.2.2⟩

theorem pre (h : Route d m q w) (ha : Buy k a) :
    ∃ z, Route (k + d) m q z ∧ ∀ i f, run z i f = run w i (a i * f) := by
  obtain _ | ⟨e, w⟩ := w
  · exact ((by decide : ¬ 1 ≤ 0) h.2.1).elim
  refine ⟨{ e with pre := fun i x => a i x • e.pre i x } :: w, ?_, ?_⟩
  · obtain ⟨⟨b, o, r⟩, l⟩ := h.up (Nat.le_add_left d k)
    exact ⟨⟨b, ⟨o.lower, o.upper, o.degree, o.gain, o.axis,
      rate_scale ha h.1.2.1.pre, o.post⟩, r⟩, l⟩
  · intro i f
    exact congrArg (run w i)
      ((frame i).gate_pre Ω _ _ (e.pre i) (e.post i) e.axis e.degree (a i) f)

private theorem post_aux {p} (h : Way.OK (rate d) p q w) (hw : 1 ≤ w.length)
    (ha : Buy k a) :
    ∃ z, Way.OK (rate (k + d)) p q z ∧ z.length = w.length ∧
      ∀ i f, run z i f = a i * run w i f := by
  induction w generalizing p with
  | nil => exact ((by decide : ¬ 1 ≤ 0) hw).elim
  | cons e w ih =>
    obtain ⟨b, o, r⟩ := h.mono (fun _ hc => rate_up hc (Nat.le_add_left d k))
    cases w with
    | nil =>
      refine ⟨[{ e with post := fun i x => a i x • e.post i x }],
        ⟨b, ⟨o.lower, o.upper, o.degree, o.gain, o.axis, o.pre, rate_scale ha h.2.1.post⟩, r⟩,
        rfl, fun i f => ?_⟩
      exact (frame i).gate_post Ω _ _ (e.pre i) (e.post i) e.axis e.degree (a i) f
    | cons =>
      obtain ⟨z, t, l, eq⟩ := ih h.2.2 (Nat.succ_pos _)
      exact ⟨e :: z, ⟨b, o, t⟩, congrArg Nat.succ l, fun i f => eq i _⟩

theorem post (h : Route d m q w) (ha : Buy k a) :
    ∃ z, Route (k + d) m q z ∧ ∀ i f, run z i f = a i * run w i f := by
  obtain ⟨z, t, l, eq⟩ := post_aux h.1 h.2.1 ha
  exact ⟨z, ⟨t, l.symm ▸ h.2⟩, eq⟩

end Route

/-- Scalar recipe obtainable at the hub along paths of length at most two. -/
def Reach (d : ℕ) (h : Probe → 𝓡) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → Path, (∀ j, Route d 2 hub (w j)) ∧
    ∀ p, h p = ∑ j, run (w j) p.i p.f p.x

omit [Params] [Console] [Scale] in
theorem bySum {ι α E : Type} [AddCommMonoid E] [Fintype ι] {P : (α → E) → Prop}
    (zero : P 0) (add : ∀ {f g}, P f → P g → P (f + g))
    {f : ι → α → E} (h : ∀ j, P (f j)) :
    P (fun p => ∑ j, f j p) := by
  classical
  rw [show (fun p => ∑ j, f j p) = ∑ j, f j from funext fun _ => (Finset.sum_apply ..).symm]
  exact Finset.sum_induction f P (fun _ _ => add) zero (fun j _ => h j)

namespace Reach
variable {f g : Probe → 𝓡}

theorem up (h : Reach d f) (le : d ≤ k) : Reach k f := by
  obtain ⟨n, w, r, e⟩ := h
  exact ⟨n, w, fun j => (r j).up le, e⟩

theorem congr (h : Reach d f) (e : ∀ p, f p = g p) : Reach d g :=
  funext e ▸ h

theorem route (h : Route d 2 hub w) :
    Reach d (fun p => run w p.i p.f p.x) :=
  ⟨1, fun _ => w, fun _ => h, fun _ => by rw [Fin.sum_univ_one]⟩

theorem zero : Reach d (fun _ => 0) :=
  ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun _ => (Fin.sum_univ_zero _).symm⟩

theorem add (h : Reach d f) (t : Reach d g) :
    Reach d (fun p => f p + g p) := by
  obtain ⟨m, w, r, e⟩ := h
  obtain ⟨n, z, s, l⟩ := t
  refine ⟨m + n, Fin.append w z, ?_, fun p => ?_⟩
  · apply Fin.addCases <;> simp [r, s]
  · simp only [e, l, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem sum {ι : Type} [Fintype ι] {h : ι → Probe → 𝓡}
    (r : ∀ j, Reach d (h j)) :
    Reach d (fun p => ∑ j, h j p) :=
  bySum zero add r

theorem scale (h : Reach d f) (ha : Buy k a) :
    Reach (k + d) (fun p => a p.i p.x * f p) := by
  obtain ⟨n, w, r, e⟩ := h
  choose z t l using fun j => (r j).post ha
  refine ⟨n, z, t, fun p => ?_⟩
  simp only [e, Finset.mul_sum, l, Pi.mul_apply]

theorem times (h : Reach d f) {c : 𝓡} (hc : ‖c‖ ≤ 1) :
    Reach d (fun p => c * f p) :=
  (h.scale (Buy.unit hc)).up (Nat.zero_add _).le

theorem neg (h : Reach d f) : Reach d (fun p => -f p) :=
  (h.times (c := -1) (by simp)).congr fun _ => neg_one_mul _

theorem sub (h : Reach d f) (t : Reach d g) : Reach d (fun p => f p - g p) :=
  (h.add t.neg).congr fun _ => (sub_eq_add_neg ..).symm

end Reach

/-! ## Paid signals -/

abbrev origin : AsymptoticVector3 → AsymptoticVector3 := fun _ => fixed hub.station
abbrev reader (c : Family Slot) (i : Slot) := (frame i).lead origin (c i)

/-- Read the given label source (unreduced stress) with a hub reader. -/
def listen (c : Family Slot) (i : Slot)
    (A : AsymptoticVector3 → AsymptoticMatrix3) : AsymptoticVector3 → 𝓡 :=
  (frame i).signal Ω (reader c i) ((frame i).reduce A)

/-- A physical source for each probe. -/
abbrev Bundle := Probe → AsymptoticVector3 → AsymptoticMatrix3

/-- The family of physical sources yields reachable readings.
Test against all hub readers at a fixed rate. -/
def Pays (d : ℕ) (F : Bundle) : Prop :=
  ∃ A : Bundle, (∀ p, Source Ω (A p)) ∧ (∀ p, p.s.push Ω (A p) = F p) ∧
    ∀ c, rate 32 c → Reach d (fun p => listen c p.i (A p) p.x)

theorem listen_act [Projection] (hc : rate k c) (i) :
    Act Ω (Source Ω) (listen c i) := by
  have s := frame_ok i
  have r : RegularOn (reader c i) Ω :=
    (s.hose_lead op (RegularOn.const _)).reg (rate_source hc i).reg
  exact (s.signal_act op r).comp s.reduce_act s.reduce_source

namespace Pays
variable {F G : Bundle}

theorem up (h : Pays d F) (le : d ≤ k) : Pays k F := by
  obtain ⟨A, s, e, r⟩ := h
  exact ⟨A, s, e, fun c hc => (r c hc).up le⟩

theorem congr (h : Pays d F) (e : ∀ p z, F p z = G p z) : Pays d G :=
  (funext fun p => funext (e p)) ▸ h

variable [Projection]

theorem zero : Pays d (fun _ _ => 0) := by
  refine ⟨fun _ => 0, fun _ => .zero, fun _ => MovingDomain.put_zero .., fun c hc =>
    Reach.zero.congr fun p => ?_⟩
  exact ((listen_act hc p.i).zero p.hx).symm

theorem add (h : Pays d F) (g : Pays d G) :
    Pays d (fun p z => F p z + G p z) := by
  obtain ⟨A, s, e, r⟩ := h
  obtain ⟨B, t, l, j⟩ := g
  refine ⟨fun p => A p + B p, fun p => (s p).add (t p), fun p => ?_,
    fun c hc => ((r c hc).add (j c hc)).congr fun p => ?_⟩
  · dsimp only
    rw [← e, ← l]
    exact MovingDomain.put_add
  · exact ((listen_act hc p.i).add (s p) (t p) p.hx).symm

theorem sum {ι : Type} [Fintype ι] {f : ι → Bundle} (h : ∀ j, Pays d (f j)) :
    Pays d (fun p z => ∑ j, f j p z) :=
  (bySum (P := Pays d) zero add h).congr fun _ _ => Finset.sum_apply ..

theorem scale (h : Pays d F) (ha : Buy k a) :
    Pays (k + d) (fun p z => a p.i p.x • F p z) := by
  obtain ⟨A, s, e, r⟩ := h
  refine ⟨fun p => a p.i p.x • A p, fun p => (s p).smul_left (.const _),
    fun p => ?_, fun c hc => ((r c hc).scale ha).congr fun p =>
      ((listen_act hc p.i).smul (s p) _ p.hx).symm⟩
  dsimp only
  rw [← e]
  exact MovingDomain.put_smul (f := A p) (a p.i p.x)

theorem times (h : Pays d F) {u : 𝓡} (hu : ‖u‖ ≤ 1) :
    Pays d (fun p z => u • F p z) :=
  (h.scale (Buy.unit hu)).up (Nat.zero_add _).le

theorem neg (h : Pays d F) : Pays d (fun p z => -F p z) :=
  (h.times (u := -1) (by simp)).congr fun _ _ => neg_one_smul ..

theorem sub (h : Pays d F) (g : Pays d G) :
    Pays d (fun p z => F p z - G p z) :=
  (h.add g.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

end Pays
end Scatter.Console
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
