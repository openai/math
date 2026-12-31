module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Stove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Butterfly.Spin.Burn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Burning an array of cohorts

Before comparing the full and bare responses in the transition to axial symmetry
(F D10), we solve the bare problem primed with all the cutting and optical
charges together. This file proves the error estimate given a few background
properties of the apparatus and calibration on one-cohort experiments.

The large steps:
* `Keeper`. Exact retention of the axis on faces (one missing leaf per cohort).
* `Heat`. Analytic payment for the remainder beyond the full price of each cohort.
* `Flue`. Application: three sensors on the physical response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

section

open ZoomCalc Engine
open scoped Classical

open Place Engine.Aurora

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} {b : Book}

namespace Keeper
open G.Head

/-! ## Decoding

We delete one leg-part for each cohort. Along the other legs of those cohorts
(all at roots), both the hard copy and the cash are *recoverable from the code*,
linearly. This is an exact statement; no estimates on the decoder are needed.
Indeed the missing ray at the root is dark, so on its slots the rectified receipt
is minus the tapped value. Cash at other nodes is silent by the chronology of tap.
-/

def active (n : Node m) := n.kind = .cut ∨ n.kind = .star

def Live (i : Job m → Part) (r : Ray m) : Prop :=
  active r.node ∧ r.part ≠ i r.node.job

section
variable (i : Job m → Part)

/-- Reader for the tapped values, valid on needed digits only. -/
def reader : Code m K →ₗ[K] Tally m K where
  toFun e a := if active a.node then -e.1 (a.hit (i a.node.job)) else 0
  map_add' := by intros; funext a; by_cases h : active a.node <;> simp [h, add_comm]
  map_smul' := by intros; funext a; by_cases h : active a.node <;> simp [h]

def cash : Code m K →ₗ[K] K := Tally.cash.comp (reader i)

def job : Job m → Code m K →ₗ[K] G.Head.Score m K
  | .cut t => (LinearMap.single _ _ t.hue).comp
      (t.copy.comp ((Tally.cut t).comp (reader i)))
  | _ => 0

def hardMap : G.Head.Score m K →ₗ[K] G.Hue m → Hard m K :=
  { toFun := G.Head.Score.hard
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def hard := hardMap.comp (∑ j, job i j)

end
section
variable [Wire] {a : Atlas b} {k : Stem a} {i : Job b.page → Part} (hk : Live i k.r)
include hk

omit [Wire] hk in
private theorem off {r} (h : r ≠ k.r) : k.page r = 0 := by
  exact Pi.single_eq_of_ne h _

omit [Wire] in
private theorem later (n : Node b.page) (r : Ray b.page) (hj : r.node.job = n.job)
    (ht : n.date < r.node.date) : k.page r = 0 := by
  apply off
  rintro rfl
  have birth (m) (hm : active (m : Node b.page)) : m.date = m.job.date := by
    cases m using Node.cases with
    | root => rfl
    | kid => rcases hm with h|h <;> cases h
  rw [birth k.r.node hk.1, hj] at ht
  exact n.birth.not_gt ht

private theorem read (e : Ask b.page) (e' : Index b.page)
    (h : (e.hit (i e.node.job)).Sees e') :
    reader i k.code e e' = tap k.page e e' := by
  let j := i e.node.job
  change (if active e.node then -rect k.page (e.hit j) else 0) e' = _
  split
  · rename_i he
    have hj : k.page (e.hit j) = 0 := by
      refine off (fun eq => hk.2 ?_)
      rw [←eq]
      exact dims.part_hit _ _
    rw [Wire.law.rect_root e he (later hk _), hj, zero_sub, neg_neg, Ray.cap_at, ite_eq_left h]
  · rename_i he
    exact (Wire.law.tap_ok.band k.page e e' ⊥ (by
      intro r hj hr
      have hr' : k.page r = 0 := by
        rcases hr with hr|hr
        · refine off ?_; rintro rfl; exact he (hr ▸ hk.1)
        · exact later hk _ _ hj hr
      rw [hr']; exact rfl) : tap k.page e e' = 0).symm

theorem cash_eq : cash i k.code = k.bill :=
  Finset.sum_congr rfl (fun _ _ => read hk _ _ ⟨le_rfl, trivial⟩)

theorem hard_eq : hard i k.word.1 = k.word.2.hard := by
  change hardMap ((∑ j, job i j) k.code) = hardMap (Slate.copy k.page)
  rw [Slate.copy, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  rintro (t|_|_) -
  · let x := Tally.cut t (reader i k.code)
    let y := Tally.cut t (tap k.page)
    have hknot : x (0, .knot) = y (0, .knot) := by
      simp only [x, y, Tally.cut, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      exact Finset.sum_congr rfl (fun _ _ => read hk _ _ ⟨le_rfl, trivial⟩)
    have htick : x (0, .tick) = y (0, .tick) := by
      simp only [x, y, Tally.cut, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      exact Finset.sum_congr rfl (fun _ _ => read hk _ _ ⟨le_rfl, trivial⟩)
    funext h
    change ((Pi.single t.hue (t.copy x) : G.Head.Score _ _) h).1 =
      ((Pi.single t.hue (t.copy y) : G.Head.Score _ _) h).1
    rw [Pi.single_apply, Pi.single_apply]; split
    · simp [Target.copy, hknot, htick]
    · rfl
  · rfl
  · rfl

end

/-! ## The axis at the output

We only need the axial invariance test on the zero seat. In particular for
the averaged Hamiltonian it suffices that the mean is axially invariant on
the product generators of the coloring space. No row-by-row analysis of the
averaging series is needed.
-/

section Mean
omit [Request] [Design] [Forecast]

open Ext.Raw Engine.Aurora.Raw

variable {ι : Type} [Finite ι]

def test (f : Unit → View ι → KC) (u : Unit) (z : Air × K4 × K4) : KC :=
  Clock.mean (fun t => f u (z.1, t)) z.2

variable [HullTheory] [IntegrationTheory]

theorem normal_test : Hull.IsNormal (test (ι := ι)) := by
  have h := HullTheory.normal_pull (id : Unit → Unit)
    (u := fun _ (z : (Air × K4 × K4) × Clock ι) => (z.1.1, z.2, z.1.2))
    (fun _ => .pair (.fst (.fst .id)) (.pair (.snd .id) (.snd (.fst .id))))
  exact (HullTheory.normal_integral unitZ).seq h

def dc (g : Site ι → KC) (a : Air) (x : K4) : KC :=
  Clock.mean (fun t => g (a, t)) x

theorem J_eq [GenericTheory] {h : Hearth ι} {f : Furnace ι} {j : Air → OH}
    (hj : h.Nice f (fun a => inert (j a))) {z} (hz : z ∈ f.oracle.Ω)
    {a a' : Air} (hc : ∀ c, h.ether c → c a z = c a' z)
    (hg : ∀ g, h.space g → dc g a z.1 = dc g a' z.1) :
    j a z = j a' z := by
  refine eq_of_price fun p => ?_
  obtain ⟨k, hk, hp⟩ := hj.approx p
  have he : test k () (a, z) = test k () (a', z) := by
    refine (hk.mapElim (HullTheory.stable_eqAt () (a, z) () (a', z)) normal_test ?_).2
    intro g hcolor hgood
    refine ⟨normal_test.good hgood, ?_⟩
    obtain ⟨c, l, hc', hl, e⟩ := hcolor
    have eq b : test g () (b, z) = c b z * dc l b z.1 := by
      rw [test, e]
      exact (map_integralZ unitZ (fun θ => l (b, θ, z.1)) (LinearMap.mulLeft K (c b z))).symm
    rw [eq, eq, hc c hc', hg l hl]
  have near b : Price p (j b z - test k () (b, z)) := by
    have := price_integralZ_finite (μ := unitZ) (p := 0) (q := p)
      (f := fun θ => j b z - k () (b, θ, z))
      (by rw [unitZ_mass]; exact .one)
      (.sub (.const _) ((.pair (.const _) (.pair .id (.const _)) : LiftsOn _ _).post (hk.lifts ())))
      (fun θ _ => hp () (b, θ, z) hz)
    rw [zero_add, integralZ_sub, integralZ_const, unitZ_mass, one_smul] at this
    exact this
  refine (near a).sub_trans ?_
  rw [he]
  exact (near a').sub_symm

end Mean

open Ext.Raw Engine.Aurora.Raw
open scoped Engine.ArrayFast
variable [E.Size] [Place.Socket]

/-- Minimal gate conditions used to record conservation at the solution. -/
structure Lock (g : Gate m) (T : Set K4) : Prop where
  axis {d} : g.axis d ↔ d.2.2 ∈ T
  zero d : g.ok d 0
  weight {d} : g.axis d → ∀ t, g.weight t d 0 = 1
  kills {d l} : g.ok d (0, l) → l.hard = 0

-- Package the equality (avoids expensive conversions through `eff`).

structure Same {ι : Type} [Finite ι] (u : Output ι) (a a' : Air) (x : K4) : Prop where
  eq : u.eff a x = u.eff a' x

/-- Exact output conservation for incomplete activations. -/
structure Keeps (T : Set K4) (Ω : Set (K4 × K4)) (u : Output (Fin (G.dim m))) : Prop where
  hard (l : G.Head.Score m K) : CartInt l → l.hard ≠ 0 → ∀ a x,
    Clock.mode (u.F a) (enc 0 l 0) x = 0
  eff (a t x) : x ∈ T → Same u (a + Pi.single 1 t) a x
  J (a t z) : z ∈ Ω → z.1 ∈ T → u.J (a + Pi.single 1 t) z = u.J a z

namespace Lock
variable {g : Gate m} {T : Set K4} (h : Lock g T) [FourierTheory]
include h

theorem soft {c : Air → K4 → KC}
    (hc : ∀ a t x, x ∈ T → c (a + Pi.single 1 t) x = c a x) :
    g.Holds (fun z => c z.1 z.2.2) := by
  have read d l (hl : CartInt l) :
      seat (m := m) (fun z => c z.1 z.2.2) d l = if l = 0 then c d.1 d.2.2 else 0 :=
    (fourierCoeffZ_const (c d.1 d.2.2) hl).trans (by congr!)
  refine ⟨fun {d l} hl => ?_, fun {d l} hl hd t => ?_, fun _ _ _ => rfl⟩
  · rw [read _ _ hl]
    split
    · rintro -; subst l; exact h.zero _
    · exact fun h => (h rfl).elim
  · rw [read _ _ hl, read _ _ hl]
    split
    · subst l; rw [h.weight hd, one_mul]; exact hc d.1 t d.2.2 (h.axis.mp hd)
    · rw [mul_zero]

variable [IntegrationTheory]

theorem shift {f} (hf : g.Holds f) (hl : Lifts f) (a t) {x} (hx : x ∈ T) :
    dc f (a + Pi.single 1 t) x = dc f a x := by
  unfold dc
  rw [←Clock.mode_DC, ←Clock.mode_DC, mode_seat hl, mode_seat hl, eh_zero, gh_zero]
  have eq θ : seat f (a + Pi.single 1 t, θ, x) (0, 0) = seat f (a, θ, x) (0, 0) := by
    have hd : g.axis (a, θ, x) := h.axis.mpr hx
    have e := hf.axis CartInt.zero hd t
    rw [h.weight hd, one_mul] at e
    exact e
  simp_rw [eq]

theorem keeps [HullTheory] [GenericTheory]
    {w : Hearth (Fin (G.dim m))} {f : Furnace (Fin (G.dim m))} {u}
    (hu : w.Graded f u)
    (hs : ∀ v, w.space v → g.Holds v ∧ Lifts v)
    (he : ∀ c, w.ether c → ∀ a t z, z.1 ∈ T → c (a + Pi.single 1 t) z = c a z) :
    Keeps T f.oracle.Ω u where
  hard l hl hn a x := by
    ext i j : 1
    rw [Clock.mode_entry]
    by_contra hne
    obtain ⟨hold, lift⟩ := hs _ (hu.F i j)
    obtain ⟨θ, hθ⟩ := exists_seat_of_mode lift hne
    rw [eh_enc, gh_enc] at hθ
    exact hn (h.kills (hold.ok (cartInt_prod.mpr ⟨CartInt.zero, hl⟩) hθ))
  eff a t x hx := by
    constructor
    ext i j : 1
    obtain ⟨hold, lift⟩ := hs _ (hu.F i j)
    have eq b : u.eff b x i j = dc (fun z => u.F z.1 z.2 i j) b x :=
      (Clock.mean_map (fun _ => Matrix.entryLinearMap K KC i j) (u.F b) x).symm
    rw [eq, eq]; exact h.shift hold lift a t hx
  J a t z hz hx :=
    J_eq hu.J hz (fun c hc => he c hc a t z hx)
      (fun v hv => h.shift (hs v hv).1 (hs v hv).2 a t hx)

end Lock

/-! ## The gate

Choose a representative within each small spatial plate; no regularity in
space is required except on the plates. Set a weight for each label using the
canvas dye and the *decoded* cash. In this form, weight multiplicativity
comes for free from the corresponding law in the canvas, and on speaking
stems the curtain shift lets us calculate the actual weight precisely.
-/

open scoped ComplexConjugate

omit [E.Size] [Socket]
variable {j : Jar b}

section
variable (b)

def rep (x : K4) : K4 := Classical.epsilon fun y => Price (101 * b.d) (y - x)

def plate (d : PixelSite) : PixelSite := (d.1, d.2.1, rep b d.2.2)

theorem rep_spec (x : K4) : Price (101 * b.d) (rep b x - x) :=
  Classical.epsilon_spec (p := fun y => Price (101 * b.d) (y - x)) ⟨x, by simp⟩

theorem rep_eq {x y : K4} (h : Price (101 * b.d) (y - x)) : rep b x = rep b y := by
  unfold rep
  congr 1
  ext z
  exact ⟨fun hz => hz.sub_trans h.sub_symm, fun hz => hz.sub_trans h⟩

theorem high_plate (hb : 0 < b.d) (d : PixelSite) : High (100 * b.d) (plate b d - d) := by
  refine Price.high (p := 101 * b.d) ?_ (by linarith)
  change Price _ (d.1 - d.1, d.2.1 - d.2.1, rep b d.2.2 - d.2.2)
  exact .pair (by simp) (.pair (by simp) (rep_spec _ _))
end

section
variable (s : Show j) (i : Job b.page → Part)

def bead (t : K) (d : PixelSite) (l : Label b.page) : KC :=
  if b.Lit d.2.2 then
    conj (s.dye (d.shift t) l) * s.dye d l * KC.phase (cash i l.1 * b.mz * t)
  else 1

def weight (t : K) (d : PixelSite) (l : Label b.page) : KC :=
  bead s i t (plate b d) l

def gate (T : Set K4) : Gate b.page where
  ok _ l := hard i l.1 = l.2.hard
  axis d := d.2.2 ∈ T
  weight := weight s i
  quiet := ∅

theorem fixed (t) {x y} (h : Price (101 * b.d) (y - x)) (a θ l) :
    weight s i t (a, θ, x) l = weight s i t (a, θ, y) l := by
  simp only [weight, plate, rep_eq b h]

end

section
variable {s : Show j} (hs : s.Admission)
include hs

private theorem scan {d : PixelSite} (hd : b.Lit d.2.2) :
    s.motion (fun _ => d) ∈ s.canvas.scans :=
  .inl ⟨_, ⟨s.day, rfl, hs.sturdy.tiny (.const _) (fun _ _ => by simp) hd⟩, rfl⟩

private theorem dye_zero {d : PixelSite} (hd : b.Lit d.2.2) : s.dye d 0 = 1 :=
  hs.payable.canvas.dye_zero (scan hs hd) 0 zero_mem_delta

private theorem dye_add {d : PixelSite} (hd : b.Lit d.2.2) {l l'} (hl : CartInt l)
    (hl' : CartInt l') (u : s.Admits d l) (v : s.Admits d l') :
    s.dye d (l + l') = s.dye d l * s.dye d l' :=
  hs.payable.canvas.dye (scan hs hd) 0 zero_mem_delta hl hl' u v

private theorem dye_eq (a θ θ') {x} (hx : b.Lit x) (g) :
    s.dye (a, θ, x) (0, g) = s.dye (a, θ', x) (0, g) := by
  have h0 t : s.dyeE (a, t, x) 0 * j.dyeG (a, θ, x) 0 = 1 :=
    dye_zero hs (d := (a, t, x)) hx
  have hn : j.dyeG (a, θ, x) 0 ≠ 0 := right_ne_zero_of_mul (by rw [h0 θ]; simp)
  exact congrArg (· * j.dyeG (a, θ, x) g)
    (mul_right_cancel₀ hn ((h0 θ).trans (h0 θ').symm))

variable (i : Job b.page → Part)

set_option backward.isDefEq.respectTransparency.types false in
theorem band (t a θ θ' x g) :
    weight s i t (a, θ, x) (0, g) = weight s i t (a, θ', x) (0, g) := by
  simp only [weight, plate, bead, PixelSite.shift]
  split
  · rename_i hx
    rw [dye_eq hs _ θ θ' hx, dye_eq hs _ θ θ' hx]
  · rfl

theorem weight_zero (t d) : weight s i t d 0 = 1 := by
  unfold weight bead
  split
  · rename_i hx
    rw [dye_zero hs hx, dye_zero hs (d := PixelSite.shift (plate b d) t) hx]
    simp
  · rfl

theorem gate_lock (T) : Lock (gate s i T) T where
  axis := Iff.rfl
  zero _ := map_zero _
  weight _ _ := weight_zero hs i _ _
  kills h := h.symm.trans (map_zero _)

variable (hb : 0 < b.d)
include hb

theorem weight_add (t d) {l l'} (hl : CartInt l) (hl' : CartInt l')
    (u : s.Admits d l) (v : s.Admits d l') :
    weight s i t d (l + l') = weight s i t d l * weight s i t d l' := by
  let D := plate b d
  unfold weight bead
  split
  · rename_i hx
    have a : s.Also D d := hs.sturdy.small hx (high_plate b hb d).sub_symm
    have p := a.admits.mpr u
    have q := a.admits.mpr v
    have z := (hs.sturdy.shift D t).2
    rw [dye_add hs hx hl hl' p q, dye_add hs (d := D.shift t) hx hl hl'
      (z.admits.mp p) (z.admits.mp q), map_mul, Prod.fst_add, map_add,
      add_mul, add_mul, KC.phase_add]
    ac_rfl
  · simp

theorem valid (T) : (gate s i T).Valid s.canvas where
  zero := (gate_lock hs i T).zero
  add _ _ _ _ h h' := (map_add _ _ _).trans (congrArg₂ (·+·) h h')
  weight_zero := (gate_lock hs i T).weight
  weight_add hl hl' u v _ _ _ t := weight_add hs i hb t _ hl hl' u v

theorem speaks (t) {d k} (h : s.Speaks d k) :
    weight s i t d k.word =
    KC.phase ((j.a.toll k.c k.page + (cash i k.code - k.bill) * b.mz) * t) := by
  let D := plate b d
  have v := (hs.sturdy.small h.active.lit (high_plate b hb d)).speaks.mp h
  have c := hs.payable.curtain v.entry
  let z := (k.bill * b.mz - j.a.toll k.c k.page) * t
  have he : conj (s.dye (D.shift t) k.word) * s.dye D k.word = KC.phase (-z) := by
    have a : s.dye (D.shift t) k.word = s.dye D k.word * KC.phase z := c.shift t
    rw [a, map_mul, mul_comm _ (conj (KC.phase z)), mul_assoc, show
      conj (s.dye D k.word) * s.dye D k.word = 1 from c.unit, mul_one,
      KC.conj_phase]
  rw [weight, bead, ite_eq_left v.active.lit, he, ←KC.phase_add]
  congr 1
  change -z + cash i k.code * _ * _ = _
  dsimp only [z]
  ring

theorem live [Wire] (t) {d k} (h : s.Speaks d k) (hk : Live i k.r) :
    weight s i t d k.word = KC.phase (j.a.coin k.c k.r k.x * t) := by
  have hp : k.page k.r = k.x := by
    change (Pi.single k.r (k.r.cap k.x) : Slate b.page K) k.r = k.x
    rw [Pi.single_eq_same]
    funext e
    rw [Ray.cap_at]
    split
    · rfl
    · exact (h.visible e ‹_›).symm
  have he : j.a.toll k.c k.page = j.a.coin k.c k.r k.x := by
    rw [Atlas.toll, Finset.sum_eq_single_of_mem k.r (Finset.mem_univ _), hp]
    intro r _ hr
    rw [off hr, Atlas.coin, zero_dotProduct]
  rw [speaks hs i hb t h, he, cash_eq hk, sub_self, zero_mul, add_zero]

end

end Keeper
end

section

open ZoomCalc Engine
open scoped ZoomCalc.Tablet Classical

namespace Heat

open Engine.Butterfly Finset

variable [Zoom]

/-- Indices: one soft axis and a family of cohorts, each with the same index type of leaves. -/
abbrev Key (D I : Type) := Option (D × I)

variable {D I : Type}

/-- Prices in the cohort estimate. `p` is the sensor's bound on a normalized disc. -/
structure Quote (D I : Type) where
  mark : I
  r : Key D I → ℝ
  q : ℝ
  m : ℝ
  p : ℝ
  target : ℝ

structure Quote.Ok [Fintype I] (c : Quote D I) : Prop where
  q : 0 < c.q
  m : 0 < c.m
  floor k : c.q ≤ c.r k
  mark d : c.m ≤ c.r (some (d, c.mark))
  cohort d : c.target ≤ c.p + c.q + ∑ i, c.r (some (d, i))
  double : c.target ≤ c.p + 2 * c.m

variable (c : Quote D I)

private theorem quadratic [ArcTheory] [Fintype D] {σ : Type} [Finite σ]
    {p m : ℝ} (hm : 0 < m) {f : (σ → K) → KC}
    (hf : Hol f (disc 0 0)) (hp : ∀ z, High 0 z → Price p (f z))
    {b : σ → K} (hb : High 0 b) (he : f b = 0)
    (t : D → σ → K) (ht : ∀ d, Price m (t d)) :
    Price (p + 2 * m) (f (b + ∑ d, t d) - ∑ d, f (b + t d)) := by
  have hb' : b ∈ disc 0 0 := by simpa only [mem_disc, sub_zero]
  have lin (s : _) (hs : Price m s) : Price (p + 2 * m) (f (b + s) - difZ f b s) := by
    have := (hf.center hb').price_sub_difZ_disc
      (fun z hz => hp _ (by simpa only [mem_disc, sub_zero] using disc_subset hb' hz))
      (add_mem_disc (hs.high hm)) (by simpa only [add_sub_cancel_left] using hs : Price m _)
    simpa only [he, sub_zero, add_sub_cancel_left] using this
  have := (lin _ (Price.sum (s := univ) fun d _ => ht d)).sub
    (Price.sum (s := univ) fun d _ => lin _ (ht d))
  rwa [(hf.at_disc hb').difZ_dir_sum, sum_sub_distrib, sub_sub_sub_cancel_right] at this

def cut (ds : D → Prop) (k : Key D I) : Prop :=
  match k with
  | none => False
  | some (d, i) => ds d ∧ i = c.mark

def closeMask (ds : D → Prop) : (Key D I → K) →ₗ[K] (Key D I → K) where
  toFun z k := if cut c ds k then 0 else z k
  map_add' := by intros; funext; split <;> simp_all
  map_smul' := by intros; funext; split <;> simp_all

theorem closeMask_apply (ds : D → Prop) (z k) :
    closeMask c ds z k = if cut c ds k then 0 else z k := rfl

theorem close_high {z : Key D I → K} (hz : High 0 z) (ds) : High 0 (closeMask c ds z) := by
  obtain ⟨_, h, hz⟩ := hz
  refine ⟨_, h, fun k => ?_⟩
  rw [closeMask_apply]; split
  · exact .zero
  · exact hz k

/-- A raw sensor in normalized coordinates. If one leaf of each cohort is deactivated,
the sensor is zero. -/
structure Gauge (f : (Key D I → K) → KC) : Prop where
  hol : Hol f (disc 0 0)
  price : ∀ z, High 0 z → Price c.p (f z)
  vanish : ∀ z, High 0 z → (∀ d, ∃ i, z (some (d, i)) = 0) → f z = 0

def pack (d : D) : I ↪ Key D I where
  toFun i := some (d, i)
  inj' := by intro i j h; simpa only [Option.some.injEq, Prod.mk.injEq, true_and] using h

variable [ArcTheory] [Fintype D] [Fintype I]
variable {c} {f : (Key D I → K) → KC}

private theorem single (hc : c.Ok) (hf : Gauge c f) {z : Key D I → K}
    (hz : ∀ k, Price (c.r k) (z k)) (d : D) :
    Price c.target (f (closeMask c (· ≠ d) z) -
      (∏ k ∈ univ.map (pack d), z k) • mixed (univ.map (pack d)) f) := by
  rw [mixed_project f _ (closeMask c (· ≠ d))]
  · refine (faces ?_ (fun z h => hf.price _ (close_high c h (· ≠ d))) ?_ hc.q
      (fun k => (hz k).mono (hc.floor k)) (fun k _ => hz k)).mono ?_
    · refine hf.hol.comp (.linear .id _) ?_
      intro z h
      simp only [mem_disc, sub_zero] at *
      exact close_high c h _
    · intro z h k hk hk'
      obtain ⟨i, _, rfl⟩ := mem_map.mp hk
      refine hf.vanish _ (close_high c h _) fun d' => ?_
      by_cases hd : d' = d
      · subst d'; exact ⟨i, by simpa [closeMask_apply, cut, pack] using hk'⟩
      · exact ⟨c.mark, by simp [closeMask_apply, cut, hd]⟩
    · rw [sum_map]; exact hc.cohort d
  · intro k hk
    obtain ⟨i, _, rfl⟩ := mem_map.mp hk
    funext j; rw [closeMask_apply]; split
    · rename_i h
      exact (unit_of_ne (by rintro rfl; simp [pack, cut] at h)).symm
    · rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem Gauge.first (hf : Gauge c f) (hc : c.Ok) {z : Key D I → K}
    (hz : ∀ k, Price (c.r k) (z k)) :
    Price c.target (f z - ∑ d,
      (∏ k ∈ univ.map (pack d), z k) • mixed (univ.map (pack d)) f) := by
  have hs := Price.sum (s := univ) (fun d _ => single hc hf hz d)
  rw [sum_sub_distrib] at hs
  refine Price.sub_trans ?_ hs
  have hi : High 0 z := ⟨_, hc.q, fun k => (hz k).mono (hc.floor k)⟩
  let b := closeMask c (fun _ => True) z
  have hb : High 0 b := close_high c hi _
  let t (d : D) (k : Key D I) := if cut c (· = d) k then z k else 0
  have ht (d) : Price c.m (t d) := by
    rintro (_|⟨a, i⟩)
    · simp [t, cut]
    simp only [t, cut]; split
    · rename_i h; rw [h.2]
      exact (hz _).mono (hc.mark a)
    · exact .zero
  have hf0 : f b = 0 := hf.vanish _ hb fun d =>
    ⟨c.mark, by simp [b, closeMask_apply, cut]⟩
  have eq (d) : b + t d = closeMask c (· ≠ d) z := by
    funext k; rcases k with _|⟨a, i⟩
    · simp [b, t, closeMask_apply, cut]
    by_cases hi : i = c.mark <;> by_cases ha : a = d <;>
      simp [b, t, closeMask_apply, cut, hi, ha]
  have eq' : b + ∑ d, t d = z := by
    funext k; rcases k with _|⟨a, i⟩
    · simp [b, t, closeMask_apply, cut]
    by_cases hi : i = c.mark <;> simp [b, t, closeMask_apply, cut, hi]
  simpa only [eq', eq] using (quadratic hc.m hf.hol hf.price hb hf0 t ht).mono hc.double

variable {X : Type} [AddCommGroup X] [Module K X]

/-- Affine feed with each direction grown along its own price scale. -/
def heat (c : Quote D I) (x : X) (v : Key D I → X) :=
  affine x (fun k => mon (-c.r k) • v k)

/-- Payment estimate: activating all physical directions gives, at the target
price, the sum of the cohort responses about the *cold base*, despite unrestricted
cross-cohort interactions with incomplete cohorts and motion of the soft axis.
First the multi-marker terms are disposed of by quadratic Taylor. With just one
marker on, we have vanishing on each coordinate face of its cohort; division costs
nothing on the normalized disc. -/
theorem payment (hc : c.Ok) {r : X → KC} {x : X} {v : Key D I → X}
    (hf : Gauge c (fun z => r (heat c x v z))) :
    Price c.target (r (x + ∑ k, v k) -
      ∑ d, variation r x (fun i => v (some (d, i))) univ) := by
  have h0 := hf.hol.at_disc mem_disc_self
  have h := hf.first hc (fun k => Price.mon _)
  have hu : HolAt (fun z => r (affine x v z)) 0 := by
    let L : (Key D I → K) →ₗ[K] (Key D I → K) :=
      { toFun := fun z k => z k * mon (c.r k)
        map_add' := by intros; funext; simp [add_mul]
        map_smul' := by intros; funext; simp [mul_assoc] }
    have eq z : heat c x v (L z) = affine x v z := by
      simp [heat, affine_eq, L, smul_smul, mul_assoc, ← mon_add]
    simp_rw [←eq]
    refine HolAt.comp (g := fun z => r (heat c x v z)) ?_ (.linear .id L)
    rwa [map_zero]
  have key d : variation r x (fun i => v (some (d, i))) univ =
      (∏ k ∈ univ.map (pack d), mon (c.r k)) •
      mixed (univ.map (pack d)) (fun z => r (heat c x v z)) := by
    let e : ↥(univ : Finset I) ≃ ↥(univ.map (pack (I := I) d)) :=
      Equiv.ofBijective
        (fun i => ⟨pack d i.val, mem_map.mpr ⟨_, i.2, rfl⟩⟩) (by
          constructor
          · exact fun i j hij => Subtype.ext ((pack d).injective (congrArg Subtype.val hij))
          · rintro ⟨_, hk⟩; obtain ⟨i, h, rfl⟩ := mem_map.mp hk; exact ⟨⟨i, h⟩, rfl⟩)
    refine Eq.trans (variation_reindex hu e.symm ?_).symm (variation_scale h0 _)
    rintro k; obtain ⟨i, rfl⟩ := e.surjective k; rw [Equiv.symm_apply_apply]; rfl
  have final : heat c x v (fun k => mon (c.r k)) = x + ∑ k, v k := by
    simp [heat, affine_eq, smul_smul, ←mon_add]
  simp_rw [key]
  rwa [←final]

end Heat
/-! ## Application to the analytic solver -/

namespace Heat
open Engine.Butterfly

variable [Zoom]
variable {D I ι : Type} [Finite ι]
  {h : Hearth ι} {f : Furnace ι}

def final (x : Fuel ι) [Fintype D] [Fintype I] (v : Key D I → Fuel ι) : Fuel ι :=
  x + ∑ k, v k

def batch [Fintype I] (f : Furnace ι) (x : Fuel ι) (v : Key D I → Fuel ι) (d : D) : Output ι :=
  f.response .bare x (fun i => v (some (d, i))) Finset.univ

def Out (f : Furnace ι) (k : Fuel ι) := f.solve .bare k

structure Coal [Fintype I] (h : Hearth ι) (f : Furnace ι) (c : Quote D I)
    (x : Fuel ι) (v : Key D I → Fuel ι) : Prop where
  lit : h.Lit f .bare
  base : h.Paid f .bare x
  ok : c.Ok
  nonpos : c.p ≤ 0
  fits : ∀ k, h.Fits f .bare (mon (-c.r k) • v k)

section F

-- Scalar mode sensor. Its variation agrees exactly with the mode of the batch,
-- not just after mode truncation at a target price.

private theorem mode_mixed [ArcTheory] [IntegrationTheory]
    {σ : Type} [Finite σ]
    {g : (σ → K) → Clock ι × K4 → KC} (x : K4)
    (hg : ∀ θ, Hol (fun z => g z (θ, x)) (disc 0 0))
    (hl : ∀ z ∈ disc 0 0, Lifts (g z)) (k : Clock ι) :
    Hol (fun z => Clock.mode (g z) k x) (disc 0 0) ∧
    ∀ S, mixed S (fun z => Clock.mode (g z) k x) =
      Clock.mode (fun t => mixed S (fun z => g z t)) k x := by
  let j z θ := waveZ (-k) θ * g z (θ, x)
  have hh (θ) (_ : θ ∈ unitZ.set) : Hol (fun z => j z θ) (disc 0 0) := .mul (.const _) (hg θ)
  have hi (z) (hz : z ∈ disc 0 0) : IntegrableZ (j z) unitZ :=
    ((LiftsOn.wave (LiftsOn.pairZ (.const _) .id)).mul
      ((.pair .id (.const x) : LiftsOn _ _).post (hl z hz))).integrableZ
  simp_rw [Clock.mode_apply, fourierCoeffZ_apply, smul_eq_mul]
  refine ⟨hol_integralZ hh hi, fun S =>
    (Spin.mixed_integral hh hi S).trans (integralZ_congr fun θ _ => ?_)⟩
  exact mixed_linear ((hg θ).at_disc mem_disc_self) (LinearMap.mulLeft K _) _

variable [BoilerTheory]
  (hl : h.Lit f .bare)
include hl

private theorem Flift {u} (hu : h.Paid f .bare u) (a i j) :
    Lifts (fun t => (Out f u).F a t i j) :=
  (LiftsOn.pair (.const _) .id).post
    (stable_lifts hl.full.stable ((hl.ticket hu).graded.F i j))

private theorem mode_variation
    [Axis.Theory] [ArcTheory] [IntegrationTheory] [ButterflyTheory]
    {σ : Type} [Finite σ]
    {u} (hu : h.Paid f .bare u)
    {v : σ → Fuel ι} (hv : ∀ k, h.Fits f .bare (v k))
    (a : Air) (k : Clock ι) (x : K4) (i j) :
    Hol (fun z => Clock.mode ((Out f (affine u v z)).F a) k x i j) (disc 0 0) ∧
    ∀ S, variation (fun r => Clock.mode ((Out f r).F a) k x i j) u v S =
      Clock.mode ((f.response .bare u v S).F a) k x i j := by
  simp_rw [Clock.mode_entry, Furnace.response, Matrix.of_apply, variation_eq_mixed]
  refine mode_mixed (g := fun z t => (Out f (affine u v z)).F a t i j) _ (fun θ => ?_) ?_ _
  · exact ((hl.plume_F i j).spark (Set.mem_univ (a, θ, x))).hol hl hu hv
  · intro z hz
    rw [mem_disc, sub_zero] at hz
    exact Flift hl (hl.paid_affine hu hv hz.price) _ _ _

end F

namespace Coal

variable [Fintype I]
  {c : Quote D I} {x : Fuel ι} {v : Key D I → Fuel ι} (hc : Coal h f c x v)
  [Axis.Theory]
include hc

theorem fits_raw k : h.Fits f .bare (v k) := by
  simpa only [smul_smul, ←mon_add, add_neg_cancel, mon_zero, one_smul] using
    hc.lit.fits_real_smul (hc.fits k)
      ((Price.mon (c.r k)).mono (hc.ok.q.le.trans (hc.ok.floor k)))

theorem burn [ButterflyTheory] (d : D) :
    Burn h f .bare x (fun i => v (some (d, i))) Finset.univ :=
  hc.lit.burn hc.base (fun _ => (hc.fits_raw _).wild) _

variable [Fintype D]

theorem paid {z} (hz : High 0 z) : h.Paid f .bare (heat c x v z) :=
  hc.lit.paid_affine hc.base hc.fits hz.price

theorem paid_final : h.Paid f .bare (final x v) :=
  hc.lit.paid_add hc.base (hc.lit.fits_sum (fun _ _ => hc.fits_raw _))

theorem close [BoilerTheory] {z} (hz : High 0 z) :
    (Out f (heat c x v z)).Close f.oracle.Ω 0 (Out f x) := by
  have hw := hc.lit.valid.pos
  have hz := hc.paid hz
  have hv := hc.lit.fits_sub_paid hz hc.base
  exact (hc.lit.stability hz hc.base ⟨hv.fst, hv.snd.mono (le_add_of_nonneg_right hw.le)⟩).mono
    (by show 0 ≤ 10 ^ 6 * f.oracle.w - _; linarith only [hw])

end Coal

def Empty (z : Key D I → K) : Prop :=
  ∀ d, ∃ i, z (some (d, i)) = 0

namespace Coal
variable [Fintype D] [Fintype I]
  {c : Quote D I} {x : Fuel ι} {v : Key D I → Fuel ι} (hc : Coal h f c x v)
  [ArcTheory]
include hc

theorem sensor {r : Fuel ι → KC}
    (hh : Hol (fun z => r (heat c x v z)) (disc 0 0))
    (hp : ∀ z, High 0 z → Price c.p (r (heat c x v z) - r x))
    (hv : ∀ z, High 0 z → Empty z → r (heat c x v z) = 0) :
    Price c.target (r (final x v) -
      ∑ d, variation r x (fun i => v (some (d, i))) Finset.univ) := by
  refine payment hc.ok ⟨hh, fun z hz => ?_, hv⟩
  have hx := hv 0 .zero (fun _ => ⟨c.mark, rfl⟩)
  rw [heat, affine_zero] at hx
  simpa only [hx, sub_zero] using hp z hz

/-- Bounds sufficient for a difference sensor. -/
structure Smooth (h : Hearth ι) (f : Furnace ι) (p : ℝ) (x : Fuel ι) (g : Fuel ι → KC) : Prop where
  hol {σ : Type} [Finite σ] {w : σ → Fuel ι} :
    (∀ k, h.Fits f .bare (w k)) → Hol (fun z => g (affine x w z)) (disc 0 0)
  close {y} : h.Paid f .bare y → (Out f y).Close f.oracle.Ω 0 (Out f x) →
    Price p (g y - g x)

variable [Axis.Theory] [BoilerTheory]

theorem gap {r s : Fuel ι → KC} (hr : Smooth h f c.p x r) (hs : Smooth h f c.p x s)
    (he : ∀ z, High 0 z → Empty z → r (heat c x v z) = s (heat c x v z)) :
    Price c.target ((r (final x v) - s (final x v)) -
      ∑ d, (variation r x (fun i => v (some (d, i))) Finset.univ -
        variation s x (fun i => v (some (d, i))) Finset.univ)) := by
  have key d :
      variation r x (fun i => v (some (d, i))) Finset.univ -
        variation s x (fun i => v (some (d, i))) Finset.univ =
      variation (fun y => r y - s y) x (fun i => v (some (d, i))) Finset.univ := by
    simp_rw [variation_eq_mixed]
    exact (mixed_sub
      ((hr.hol (fun _ => hc.fits_raw _)).at_disc mem_disc_self)
      ((hs.hol (fun _ => hc.fits_raw _)).at_disc mem_disc_self) _).symm
  simp_rw [key]
  refine hc.sensor (r := fun y => r y - s y) ((hr.hol hc.fits).sub (hs.hol hc.fits)) ?_
    (fun z hz he' => sub_eq_zero.mpr (he z hz he'))
  intro z hz
  rw [sub_sub_sub_comm]
  exact (hr.close (hc.paid hz) (hc.close hz)).sub (hs.close (hc.paid hz) (hc.close hz))

variable [ButterflyTheory]

theorem gap_eff (a a' : Air) (y : K4)
    (he : ∀ z, High 0 z → Empty z → Keeper.Same (Out f (heat c x v z)) a a' y) :
    Price c.target ((Out f (final x v)).eff a y - (Out f (final x v)).eff a' y -
      ∑ d, ((batch f x v d).eff a y - (batch f x v d).eff a' y)) := by
  intro i j
  have hsm (a) : Smooth h f c.p x (fun k => (Out f k).eff a y i j) :=
    ⟨fun hw =>
      ((hc.lit.plume_eff i j).spark (Set.mem_univ (a, 0, y))).hol hc.lit hc.base hw,
     fun _ hh => (hh.eff.mono hc.nonpos) a y i j⟩
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  have eq (d a) : (batch f x v d).eff a y i j = variation (fun k => (Out f k).eff a y i j)
      x (fun i => v (some (d, i))) Finset.univ := (hc.burn d).eff ..
  simp_rw [eq]
  have hh := hc.gap (hsm a) (hsm a') fun z hi he' =>
    congrArg (fun t => t i j) (he z hi he').eq
  exact hh

theorem raw [IntegrationTheory] [ClockTheory] (a : Air) (k : Clock ι) (y : K4)
    (he : ∀ z, High 0 z → Empty z → Clock.mode ((Out f (heat c x v z)).F a) k y = 0) :
    Price c.target (Clock.mode ((Out f (final x v)).F a) k y -
      ∑ d, Clock.mode ((batch f x v d).F a) k y) := by
  intro i j
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  have eq (d) : Clock.mode ((batch f x v d).F a) k y i j =
      variation (fun u => Clock.mode ((Out f u).F a) k y i j)
        x (fun i => v (some (d, i))) Finset.univ :=
    ((mode_variation hc.lit hc.base (fun _ => hc.fits_raw _) ..).2 _).symm
  simp_rw [eq]
  refine hc.sensor (r := fun u => Clock.mode ((Out f u).F a) k y i j)
    (mode_variation hc.lit hc.base hc.fits ..).1 ?_ (fun z hz he' => by rw [he z hz he']; rfl)
  intro z hz
  simp_rw [Clock.mode_entry]
  have := Clock.price_modes ((Flift hc.lit (hc.paid hz) a i j).sub
    (Flift hc.lit hc.base a i j))
    (fun t => ((hc.close hz).F.mono hc.nonpos) a t i j)
  rw [←Pi.sub_apply, ←Pi.sub_apply, ←Clock.mode_sub]
  exact this k y

end Coal

end Heat

end

open ZoomCalc Engine
open scoped ZoomCalc.Tablet Classical

open Place Engine.Aurora Engine.Kiln

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Flue
open Heat Keeper

abbrev Dates (b : Book) := Option (Date b.page)

section
variable (b)

def cost (d) (i : Part) := if i = dims.mark then bud b d else twig b d

def scale : Quote (Dates b) Part where
  mark := dims.mark
  r | none => rate b 224
    | some (d, i) => cost b d i - rate b 221
  q := rate b 224
  m := 0.6 * fee b
  p := -rate b 220
  target := flash b

set_option backward.isDefEq.respectTransparency.types false in
theorem sum_cost (d) : ∑ i, cost b d i = fee b - rate b 220 := by
  have h (i) : cost b d i = twig b d + if i = dims.mark then bud b d - twig b d else 0 := by
    simp [cost]; split <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp [bud, dims]
  ring

structure Tin : Prop where
  pos : 0 < b.f
  twig d : rate b 233.5 ≤ twig b d
  bud d : 0.7 * fee b ≤ bud b d

variable {b} (hb : Tin b)
include hb

theorem Tin.min_cost (d i) : rate b 233.5 ≤ cost b d i := by
  unfold cost; split
  · exact le_trans (by eprice [hb.pos]) (hb.bud d)
  · exact hb.twig d

theorem Tin.ok : (scale b).Ok where
  q := by unfold scale; dsimp only; eprice [hb.pos]
  m := by change 0 < 0.6 * fee b; eprice [hb.pos]
  floor
    | none => le_refl _
    | some (d, i) => by
      change rate b 224 ≤ cost b d i - rate b 221
      exact le_sub_iff_add_le.mpr (le_trans (by eprice [hb.pos]) (hb.min_cost d i))
  mark d := by
    simp only [scale, cost, ite_true]
    exact le_sub_iff_add_le.mpr (le_trans (by eprice [hb.pos]) (hb.bud d))
  cohort d := by
    simp only [scale, Finset.sum_sub_distrib, sum_cost]
    simp [dims]
    eprice [hb.pos]
  double := by simp only [scale]; eprice [hb.pos]

theorem Tin.nonpos : (scale b).p ≤ 0 := by
  change -rate b 220 ≤ 0
  eprice [hb.pos]
end

variable [E.Size] [Socket] (o : Office b)

abbrev f := o.rig.furnace .wall
abbrev h := o.hearth age
abbrev s := age.showing o.toJar
abbrev W := Fuel (Fin (G.dim b.page))
abbrev KeyB (b : Book) := Key (Dates b) Part

def x : W (b := b) := (o.oracle.venue, 0)
def dirs (F : Stove o.a) (g : Air → MF) : KeyB b → W (b := b)
  | none => (g - o.oracle.venue, 0)
  | some (d, i) => (0, o.seed (F d i))

/-- Basic solver conditions. -/
structure Shelf : Prop extends Tin b where
  small : 10 ^ 6 * o.oracle.w + o.oracle.w ≤ rate b 220
  lit : (h o).Lit (f o) .bare
  accepts : (h o).Accepts (f o) .bare o.oracle.venue
  flow : b.Flowing o.oracle.venue
  wave {k} : (s o).Contract k → (h o).Wave (o.seed k)
  moving {k} : (s o).Contract k → b.Moving (o.seed k)
  price {k p} : (s o).Contract k → Price p k → Price (p - 6 * b.f) (o.seed k)

abbrev Cold (F : Stove o.a) (g : Air → MF) :=
  Coal (h o) (f o) (scale b) (x o) (dirs o F g)

variable {o} {F : Stove o.a} {g : Air → MF}

omit [Socket] in
theorem paid_bid (hF : Fire o F) (d i) : Price (cost b d i) (F d i) := by
  by_cases hi : i = dims.mark
  · subst i; simpa [cost] using hF.mark d
  · simpa [cost, hi] using hF.unmark d i hi

namespace Shelf
open Ext.Raw Engine.Aurora.Raw

variable (ho : Shelf o) (hF : Fire o F)
include ho hF

theorem seed_wild (d i) : (h o).Wild (0, o.seed (F d i)) where
  met := ho.lit.wild_zero.met
  symm := ho.lit.wild_zero.symm
  wave := ho.wave (hF.good d i)
  bound := ⟨_, .pair .zero (ho.price (hF.good d i) (paid_bid hF d i))⟩

theorem keeps :
    (h o).Wave (pile o F) ∧ Price (rate b 233.39) (pile o F) := by
  constructor
  · simpa only [Prod.snd_sum, pile] using
      (ho.lit.wild_sum (S := Finset.univ) fun d _ =>
        ho.lit.wild_sum (S := Finset.univ) fun i _ => ho.seed_wild hF d i).wave
  · exact Price.sum fun d _ => Price.sum fun i _ =>
      (ho.price (hF.good d i) (paid_bid hF d i)).mono
        (le_sub_iff_add_le.mpr (le_trans (by eprice [ho.pos]) (ho.min_cost d i)))

variable (hg : Flat o g)
include hg

theorem wild : ∀ k, (h o).Wild (dirs o F g k)
  | none => {
      met := fun i j => Butterfly.stable_sub ho.lit.full.stable (hg.met i j) (ho.accepts.1 i j)
      symm := fun a x => (hg.symm a x).sub ((ho.accepts.2 a).symm _)
      wave := ho.lit.wild_zero.wave
      bound := ⟨_, .pair hg.price .zero⟩
    }
  | some (_, _) => ho.seed_wild hF _ _

theorem price_dirs :
    ∀ k, Price ((scale b).r k + rate b 220) (dirs o F g k)
  | none => .pair (hg.price.mono (by
      change rate b 224 + rate b 220 ≤ _
      eprice [ho.pos])) .zero
  | some (d, i) => .pair .zero ((ho.price (hF.good d i) (paid_bid hF d i)).mono (by
      change cost b d i - rate b 221 + _ ≤ _
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      exact add_le_add le_rfl (by eprice [ho.pos])))

theorem cold [Axis.Theory] : Cold o F g where
  lit := ho.lit
  base := ⟨ho.accepts, ho.lit.wild_zero.wave, Price.zero⟩
  ok := ho.ok
  nonpos := ho.nonpos
  fits k := by
    have hp := (Price.mon (- (scale b).r k)).smul (ho.price_dirs hF hg k)
    rw [←add_assoc, neg_add_cancel, zero_add] at hp
    exact ⟨ho.lit.wild_real_smul (ho.wild hF hg k) _,
      hp.fst.mono ((le_add_of_nonneg_right ho.lit.valid.pos.le).trans ho.small),
      hp.snd.mono ho.small⟩

end Shelf

omit [Socket] in
theorem final_eq : final (x o) (dirs o F g) = (g, pile o F) := by
  rw [final, Fintype.sum_option, Fintype.sum_prod_type]
  ext : 1 <;> simp [x, dirs, Prod.fst_sum, Prod.snd_sum, pile]

abbrev melt (o : Office b) (F : Stove o.a) (g : Air → MF) :=
  heat (scale b) (x o) (dirs o F g)

omit [Socket] in
theorem spill : (0 : Packet b.page).spill o.oracle.venue = x o := by
  ext : 2 <;> simp [Packet.spill, Packet.split, x, Clock.mean_zero, Clock.osc_zero]

theorem split (ho : Shelf o) (hF : Fire o F) (d i) :
    Packet.split (o.seed (F d i)) = dirs o F g (some (d, i)) := by
  ext : 2 <;> simp [Packet.split, Clock.osc, (ho.wave (hF.good d i)).mean, dirs]

theorem batch_eq (ho : Shelf o) (hF : Fire o F) (d) :
    batch (f o) (x o) (dirs o F g) d = (F d).fac o := by
  unfold Batch.fac Sample.grit mold Batch.sunPack
  dsimp only
  simp_rw [spill, split (g := g) ho hF]
  rfl

def ratio (z : KeyB b → K) (k) := z k * mon (- (scale b).r k)

omit [Socket] in
theorem melt_eq (z) : melt o F g z =
    (o.oracle.venue + ratio z none • (g - o.oracle.venue),
      ∑ d, ∑ i, ratio z (some (d, i)) • o.seed (F d i)) := by
  rw [melt, heat, Butterfly.affine_eq, Fintype.sum_option, Fintype.sum_prod_type]
  ext : 1 <;> simp [x, dirs, Prod.fst_sum, Prod.snd_sum, ratio, smul_smul]

theorem melt_moves (ho : Shelf o) (hF : Fire o F) (hg : Flat o g) (z) :
    b.Flowing (melt o F g z).1 ∧ b.Moving (melt o F g z).2 := by
  rw [melt_eq]
  constructor
  · intro a a' φ h x hx
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ho.flow h hx, hg.flowing h hx,
      map_add, map_sub, map_smul]
  · intro a a' φ h k k' hk x hx
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
      congrArg (_ • ·) (ho.moving (hF.good d i) h hk hx)

/-! ## Incomplete cohorts and the gate -/

open scoped Engine.ArrayFast

section
variable (o)

abbrev screen (i) := gate (s o) i (tent b)

def box (i : Job b.page → Part) : Hearth (Fin (G.dim b.page)) :=
  { h o with space := fun film => (h o).space film ∧ (screen o i).Holds film }

def row (k) := seat (Function.uncurry (o.seed k))

structure Shield : Prop extends Shelf o where
  axis a t : Set.EqOn (o.oracle.venue (a + Pi.single 1 t)) (o.oracle.venue a) (tent b)
  ether (c) : o.ether c → ∀ a t z, z.1 ∈ tent b → c (a + Pi.single 1 t) z = c a z
  sound : (s o).Sound
  admission : (s o).Admission
  coinage : o.vignette.Coinage
  speaks {k d l} : (s o).Contract k → CartInt l → row o k d l ≠ 0 →
    ∃ w, k w ≠ 0 ∧ (s o).Speaks d w ∧ l = w.word
  shift {k d l} : (s o).Contract k → CartInt l → ∀ t,
    row o k (d.shift t) l = KC.phase (o.vignette.coin d.2.2 l.1 * t) • row o k d l
  booth (i) : (box o i).Lit (f o) .bare

end

def dead (j : Dates b → Part) : Job b.page → Part
  | .star d _ => j (some d)
  | _ => j none

omit [Socket] in
theorem live_job (hF : Fire o F) {j d i} (hi : i ≠ j d) {k} (hk : F d i k ≠ 0) :
    Live (dead j) k.r := by
  cases d with
  | none =>
    obtain ⟨t, h, eq⟩ := (hF.cut hk).1
    rw [eq]
    constructor
    · exact .inl rfl
    · intro h; exact hi ((dims.part_hit _ _).symm.trans h)
  | some d =>
    obtain ⟨p, eq⟩ := (hF.star d hk).1
    rw [eq]
    constructor
    · exact .inr rfl
    · exact hi

namespace Shield
variable (ho : Shield o)
include ho

theorem lock (i) : Lock (screen o i) (tent b) :=
  gate_lock ho.admission _ _

variable [Wire]

theorem has (i) {k} (hk : (s o).Contract k)
    (hi : ∀ w, k w ≠ 0 → Live i w.r) : (box o i).Has (o.seed k) := by
  intro p q
  refine ⟨(ho.wave hk).has p q, ?_⟩
  have eq d l : seat (fun z => o.seed k z.1 z.2 p q) d l = row o k d l p q :=
    (seat_entry _ _ _ _ _).symm
  refine ⟨fun {d l} hl => ?_, fun {d l} hl _ t => ?_, fun {_} h => h.elim⟩
  · rw [eq]
    intro hn
    obtain ⟨w, hk, h, rfl⟩ := ho.speaks hk hl (fun hz => hn (by rw [hz]; rfl))
    exact hard_eq (hi w hk)
  · rw [eq, eq, ho.shift hk hl]
    by_cases hz : row o k d l = 0
    · simp [hz]
    obtain ⟨w, hk', h, rfl⟩ := ho.speaks hk hl hz
    have e : (screen o i).weight t d w.word =
        KC.phase (o.vignette.coin d.2.2 w.word.1 * t) := by
      change weight _ _ _ _ _ = KC.phase (o.vignette.coin d.2.2 w.code * t)
      rw [(ho.coinage.speaks ho.sound h).1]
      exact live ho.admission i (mul_pos ho.pos (db_pos _)) t h (hi w hk')
    rw [e]
    rfl

variable [Axis.Theory] (hF : Fire o F)
include hF

theorem wavy {z : KeyB b → K} {j} (hz : ∀ d, z (some (d, j d)) = 0) :
    (box o (dead j)).Wave (melt o F g z).2 := by
  have lit := ho.booth (dead j)
  have hw (d i) : (box o (dead j)).Wild
      (ratio z (some (d, i)) • (0, o.seed (F d i))) := by
    by_cases hi : i = j d
    · subst i
      rw [ratio, hz, zero_mul, zero_smul]
      exact lit.wild_zero
    have hh := ho.seed_wild hF d i
    apply lit.wild_real_smul; refine ⟨lit.wild_zero.met, hh.symm, ?_, hh.bound⟩
    exact ⟨ho.has _ (hF.good d i) (fun _ => live_job hF hi), hh.wave.mean, hh.wave.sliced⟩
  rw [melt_eq]
  simpa only [Prod.snd_sum, Prod.smul_snd] using
    (lit.wild_sum (S := Finset.univ) fun d _ =>
      lit.wild_sum (S := Finset.univ) fun i _ => hw d i).wave

variable [FourierTheory] [GenericTheory] [HullTheory] [IntegrationTheory] [BoilerTheory]

theorem preserves (hg : Flat o g) {z} (hz : High 0 z) (he : Empty z) :
    Keeps (tent b) o.oracle.Ω (Out (f o) (melt o F g z)) := by
  choose j hj using he
  have lit := ho.booth (dead j)
  have k := ho.lock (dead j)
  have hm := (ho.cold hF hg).paid hz
  have hp : (box o (dead j)).Paid (f o) .bare (melt o F g z) := by
    refine ⟨⟨?_, hm.metric.2⟩, ho.wavy hF hj, hm.price⟩
    intro p q
    let c a y := (melt o F g z).1 a y p q
    refine ⟨hm.metric.1 p q, k.soft (c := c) ?_⟩
    intro a t x hx
    simp only [c, melt_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      ho.axis a t hx, hg.axis a t hx]
  exact k.keeps (lit.ticket hp).graded
    (fun _ h => ⟨h.2, Butterfly.stable_lifts lit.full.stable h⟩)
    ho.ether

end Shield

/-! ## Optical test and full bare estimate -/
open T.Glide (slide)
open Engine.Microwave (AXJet)

abbrev Aloft (b : Book) (r : AXJet b.page) :=
  LiftsOn (Function.uncurry r) {z | Walk b z.2}

section
variable (o)

def eye (v p i) (k : W (b := b)) := arrow b (Out (f o) k).J v p i

structure Window : Prop extends Shield o where
  smooth {p} : Walk b p → ∀ v i,
    Coal.Smooth (h o) (f o) (scale b).p (x o) (eye o v p i)
  lift {k} : (h o).Paid (f o) .bare k → Aloft b (arrow b (Out (f o) k).J)
  slide {p} : Walk b p → ∀ z, Walk b (slide 0 z p)
  cleared {p k} : Walk b p → (h o).Paid (f o) .bare k →
    b.Flowing k.1 → b.Moving k.2 →
    Keeps (tent b) o.oracle.Ω (Out (f o) k) →
    ∀ v i z, eye o v p i k = eye o v (T.Glide.slide 0 z p) i k

/-- Calibration inputs at nominal venue. -/
structure Sight (F : Stove o.a) : Prop where
  cut : ((F none).fac o).eff = 0
  night (d g a) : CartInt g →
    Clock.mode (((F (some d)).fac o).F a) (enc 0 g 0) = 0
  dark (v) {p} : Walk b p → (F none).arrowFac o v p = 0
  bid (d v) {p} : Walk b p →
    (F (some d)).arrowFac o v p = (F (some d)).bid o 0 0 v p
  lift (d) : Aloft b ((F (some d)).arrowFac o)

end

variable [ArcTheory] [Axis.Theory] [Wire] [BoilerTheory] [FourierTheory]
  [HullTheory] [GenericTheory] [IntegrationTheory]

namespace Window
variable (ho : Window o) (hF : Fire o F) (hg : Flat o g)
include ho hF hg

theorem fee_gap (v i z) {p} (hp : Walk b p) :
    Price (flash b) (eye o v p i (g, pile o F) - eye o v (T.Glide.slide 0 z p) i (g, pile o F) -
      ∑ d, ((F d).arrowFac o v p i - (F d).arrowFac o v (T.Glide.slide 0 z p) i)) := by
  have e d y : (F d).arrowFac o v y i =
      Butterfly.variation (eye o v y i) (x o) (fun i => dirs o F g (some (d, i))) Finset.univ := by
    unfold Batch.arrowFac ticketRet
    simp_rw [spill, split (g := g) ho.toShelf hF]
    rfl
  have hc := ho.cold hF hg
  simp_rw [e, ←final_eq]
  refine hc.gap (ho.smooth hp v i) (ho.smooth (ho.slide hp z) v i) (fun l hl he => ?_)
  obtain ⟨h₁, h₂⟩ := melt_moves ho.toShelf hF hg l
  exact ho.cleared hp (hc.paid hl) h₁ h₂ (ho.preserves hF hg hl he) v i z

variable (hs : Sight o F)
include hs

theorem bill (v p) (hp : Walk b p) :
    Price (flash b) (feeZ b (arrow b (Out (f o) (g, pile o F)).J) v p -
      ∑ d, feeZ b ((F (some d)).bid o 0 0) v p) := by
  intro i
  let mv z := T.Glide.slide 0 (Microwave.zstep b * z) p
  let shift (r : AXJet b.page) (z) := r v p i - r v (mv z) i
  have shift_fee (r) : (∫ᶻ z, shift r z ∂unitZ) = feeZ b r v p i := by
    dsimp only [shift]; rw [integralZ_sub, integralZ_const, unitZ_mass, one_smul]; rfl
  have mv_ok z : Walk b (mv z) := ho.slide hp _
  have lift (r) (hr : Aloft b r) : LiftsOn (shift r) unitZ.set := by
    have hm : LiftsOn mv unitZ.set := by
      unfold mv T.Glide.slide
      refine .add (.const _) (.pi fun i => ?_)
      fin_cases i <;> first | exact .const _ | exact .mul (.const _) .id
    exact .sub (.const _) ((hr.comp (.pair (.const v) hm) (fun z _ => mv_ok z)).apply i)
  have PA := (ho.cold hF hg).paid_final
  rw [final_eq] at PA
  let A := arrow b (Out (f o) (g, pile o F)).J
  let B d := (F (some d)).arrowFac o
  have pz z : Price (flash b) (shift A z - ∑ d, shift (B d) z) := by
    have h := ho.fee_gap hF hg v i (Microwave.zstep b * z) hp
    rw [Fintype.sum_option, hs.dark v hp, hs.dark v (mv_ok z)] at h
    simp only [Pi.zero_apply, sub_self, zero_add] at h
    exact h
  have h := price_integralZ_finite (μ := unitZ) (p := 0) (q := flash b)
    (f := fun z => shift A z - ∑ d, shift (B d) z)
    (by rw [unitZ_mass]; exact .one)
    (.sub (lift A (ho.lift PA)) (.sum (fun d _ => lift (B d) (hs.lift d))))
    (fun z _ => pz z)
  have shift_bid d :
      (∫ᶻ z, shift (B d) z ∂unitZ) = feeZ b ((F (some d)).bid o 0 0) v p i := by
    rw [←shift_fee]
    exact integralZ_congr fun z _ => by
      dsimp only [shift, B]; rw [hs.bid d v hp, hs.bid d v (mv_ok z)]
  rw [zero_add, integralZ_sub, integralZ_sum, shift_fee] at h
  simp_rw [shift_bid] at h
  rw [Pi.sub_apply, Finset.sum_apply]
  exact h

theorem light [ButterflyTheory] [ClockTheory] :
    Light o F (Out (f o) (g, pile o F)) where
  bill := ho.bill hF hg hs
  hard l hl hn a := by
    intro x
    have h := (ho.cold hF hg).raw a (enc 0 l 0) x (fun _ hz he =>
      (ho.preserves hF hg hz he).hard l hl hn a x)
    simp_rw [final_eq, batch_eq ho.toShelf hF] at h
    rwa [Fintype.sum_option,
      Finset.sum_eq_zero (fun d _ => by rw [hs.night d l a hl]; rfl), add_zero] at h
  eff a t x hx := by
    have ef d a : ((F d).fac o).eff a = 0 := by
      cases d with
      | none => rw [hs.cut]; rfl
      | some d =>
        have h := hs.night d 0 a CartInt.zero
        rw [enc_zero, Clock.mode_DC] at h
        exact h
    have h := (ho.cold hF hg).gap_eff (a + Pi.single 1 t) a x
      (fun _ hz he => (ho.preserves hF hg hz he).eff a t x hx)
    simp only [final_eq, batch_eq ho.toShelf hF, ef, sub_self, Finset.sum_const_zero, sub_zero] at h
    exact h

end Window

theorem Window.dawn [ButterflyTheory] [ClockTheory] (ho : Window o)
    (calibrate : ∀ F, Fire o F → Sight o F) : AtDawn o :=
  ⟨fun _ => ho.keeps, fun _ _ hF hg => ho.light hF hg (calibrate _ hF)⟩

end Flue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
