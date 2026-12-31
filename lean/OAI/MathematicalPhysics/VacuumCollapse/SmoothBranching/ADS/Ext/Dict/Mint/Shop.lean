module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintBoost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print

/-!
# Using a physical pen dictionary

In ADS bchirp/breact, effective pressure after the hard and mask
layers at a pen; pen doses and neutral soft shots to prescribe it.
Here for an ordinary pen. Before tile averaging, work in a patch of
one wing of the stave. A fee for using doses, and hypotheses (the ledger)
that let us preserve special function classes. Allow any cases; these
let us preserve compatibility and joint conditions.

This file defines data and the form of the result `Serves`.

* Fields in spacetime include the demand and the actual
  response to signed doses (we purchase just the positive ones).
  They can depend on tile shift.
* The sleeve is indexed by rays (case, offset, launch).
  The chamber boost scale is that of the pen. In pose coordinates,
  we don't have to pick representatives to specify tensor notes.
* A broker transfers notes between the two. For a paint (program
  note), we want a receipt witnessing that the density in spacetime
  really is an effective response. The predicate is a parameter here.
  For a metric note, we want an actual soft term realizing it through
  the pose, and use its Einstein linearization.
* We want to fulfill demands on an apron, to high priced accuracy.
  There we assume better accuracy for the background and for
  compatibility; the latter isn't required on a waste region.
  Even symmetric 2-tensor compatibility with these fees and oscillatory
  enhancements should be considered for **densities**; all divergence
  floors here use the exact spacetime divergence of such.

This deliberately isolates a single pen, with no dependence on how the
dose is tagged in the whole WKB expansion, or how many assemblies will
call one patch. We can use it both with and without tiling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

/-- Spacetime field (may depend on tile shift). -/
abbrev World (ι : Type) := ι → K → MF

namespace Sleeve
variable {s : Pen.Staff} {ι : Type} (u : Sleeve s ι)

/-- Width and symmetry of a spacetime tensor as germs on the working area. -/
def Nice (h : World ι) : Prop :=
  ∀ ⦃r t⦄, u.V r t → EE.Spot.IsSymmAt (h r.i (u.clock r)) (u.hit r t)

/-- Boost at the pose. -/
def frame (r : Ray ι) (t : K) : Boost.Frame :=
  (u.wing r.i).boostFrame (u.snap r.i).mill.α r.z (r.l,t)

/-- Metric pulled in the boost. -/
def metric (h : World ι) : View ι KM :=
  fun r t => (u.frame r t).metric (u.here h r t)

/-- Density pulled in the boost. -/
def charge (F : World ι) : View ι KM :=
  fun r t => (u.frame r t).charge (u.here F r t)

/-- Covered by the aperture, on the leaf for a given tile shift. -/
def Here (i : ι) (clk : K) (x : K4) : Prop :=
  ∃ z l t, u.V ⟨i,z,l⟩ t ∧ u.clock ⟨i,z,l⟩ = clk ∧ u.hit ⟨i,z,l⟩ t = x

/-- Linkage of an individual lane's positive program to its pose waveform,
at the central chart points on the chosen wing. Elsewhere blank. -/
structure Hired (i : ι) (f : View ι) (ink : Bool → K × K4 → KC) : Prop where
  here {z l t} : u.V ⟨i,z,l⟩ t →
    ink (u.e i) (z,u.pos ⟨i,z,l⟩ t) = f ⟨i,z,l⟩ t
  support {e z x} : ink e (z,x) ≠ 0 →
    e = u.e i ∧ ∃ l t, u.V ⟨i,z,l⟩ t ∧ x = u.pos ⟨i,z,l⟩ t
  lifts (e) : Lifts (ink e)
  shift (e x) {z z'} : (IntK (z'-z) ∨ (u.gear i).tiled = false) →
    ink e (z',x) = ink e (z,x)

/-- Posted positive program stamp (no condition on other stamps). -/
def Posted (batch : Bool × Fin s.size) (i : ι) (f : s.Lane → View ι)
    (ink : Pen.Ink K KC) : Prop :=
  ∀ l, s.batch l = batch → u.Hired i (f l) (fun e => ink l e false)

/-- Clean drive: ruling derivative vanishes on the clean part of sufficiently
high canvas, whether or not targeting accuracy there. -/
def Clean (f : View ι) : Prop :=
  ∀ ⦃r t⦄, u.V r t → 0.4 ≤ u.canvas r t → u.waste r t ≤ 0.3 → dot f r t = 0

/-- Silent at low canvas in the working area. -/
def Guarded {A : Type} [Zero A] (f : View ι A) : Prop :=
  ∀ ⦃r t⦄, u.V r t → u.canvas r t < 0.22 → f r t = 0

def Symm (H : View ι KM) : Prop :=
  ∀ ⦃r t⦄, u.V r t → (H r t).IsSymm

end Sleeve

section Year

variable [Request] [Design] [Forecast]

abbrev staff (y : Year) := Pen.Print.staff y.menu

abbrev Paint (y : Year) (ι : Type) := (staff y).Lane → View ι

/-- Toll on price, small compared with the gains we ask from a dictionary call. -/
def toll (y : Year) : ℝ := y.x * c 152

/-- Data for a dictionary call (including broker functions).

* `useIso`: whether to also use the isolated pairs.
* `batch kind`, `p kind`: batch and per-leaf nominal
  price, for `false` = physical transactions, `true` = isolated.
* `q`: price level for the demand.
* `gain`: desired accuracy above that level.
* `P k`: ledger at budget k. The relevant budgets go up to `c 180`. -/
structure Shop (y : Year) (ι : Type) extends Sleeve (staff y) ι where
  cell : Year.Cell
  Λ : KC
  venue : ι → MF
  drum : ι → Pen.Drum KC
  useIso : Bool
  batch : Bool → Fin (staff y).size
  p : Bool → ℝ
  q : ℝ
  gain : ℝ
  P : ℕ → View ι → Prop
  bond : View ι KM → World ι
  buy : Bool → Paint y ι → World ι

variable {y : Year} {ι : Type}

namespace Shop

variable (s : Shop y ι)

abbrev width : ℕ → ℝ := y.pen s.cell

def ticket (kind : Bool) : Bool × Fin (staff y).size := (kind, s.batch kind)

def Open (kind : Bool) : Prop := kind = true → s.useIso = true

def rate (kind : Bool) : ℝ := (if kind then 2 else 24) * s.p kind

/-- Lane for this kind, physical only. -/
def Lane (kind : Bool) (l : (staff y).Lane) : Prop :=
  (staff y).batch l = s.ticket kind ∧
    match Pen.Print.shape y.menu l with
    | .solo .. | .phys .. => True
    | .optic .. => False

/-- Drum charges for such a lane, for a nib used in the dose:
positive waves (and also the negative wave in the isolated pair). -/
def Wages : Prop :=
  ∀ kind, s.Open kind → ∀ l, s.Lane kind l → ∀ j neg,
    (kind = true → j = 0) → (kind = false → neg = false) →
    ∃ a, ExactPrice (s.p kind) a ∧ ∀ i, s.drum i l (s.e i) j neg = a

def floors (kind : Bool) : ℝ := s.q - toll y - s.rate kind

/-- All components on the books. -/
def Entries (k : ℕ) (H : View ι KM) : Prop :=
  ∀ i j, s.P k (fun r t => H r t i j)

/-- A valid metric note, at budget k. -/
structure Note (k : ℕ) (M : View ι KM) : Prop where
  entries : s.Entries k M
  price : s.Paid (s.q - toll y) M
  symm : s.Symm M
  guard : s.Guarded M

/-- Valid paint for a kind, at budget k. (May hold even if not open.) -/
structure CanPay (k : ℕ) (kind : Bool) (f : Paint y ι) : Prop where
  entries (l) : s.P k (f l)
  price (l) : s.Paid (s.floors kind) (f l)
  guard (l) : s.Guarded (f l)
  blank (l) : ¬ s.Lane kind l → f l = 0
  clean (l) : kind = true → s.Clean (f l)

def lin (h : World ι) : World ι :=
  fun i clk => Raw.L s.Λ (s.venue i) (h i clk)

/-- Background accuracy on the apron. -/
def Match : Prop :=
  ∀ ⦃r t⦄, s.Apron 0.4 r t →
    Price (s.gain + toll y) (Raw.E s.Λ (s.venue r.i) (s.hit r t))

/-- Settings for the call. Doesn't include the pen licenses themselves. -/
structure Setup : Prop where
  unmuted (kind) : s.Open kind → Pen.muted (s.ticket kind) = false
  wages : s.Wages
  floor : y.x * c 155 ≤ s.gain
  gain_le : s.gain ≤ y.x * c 178
  shade : s.ShadeSound (s.width 2)
  decor : s.Decor (s.width 2)
  ledger : s.Ledger (s.width 2) (c 180) s.P
  austere : s.useIso = false → s.Austere (c 180) s.P
  background : s.Match

/-- The broker handles metric notes and paints from the ledger.
(For a given receipt predicate on `(kind, case, tile shift, ink, response)`.) -/
structure Holds (receipt : Bool → ι → K → Pen.Ink K KC → MF → Prop) : Prop where
  regular {k M} : k < c 180 → s.Note k M → s.Nice (s.bond M)
  metric {k M} : k < c 180 → s.Note k M →
    ∀ ⦃r t⦄, s.V r t → s.metric (s.bond M) r t = M r t
  record {k M} : k < c 180 → s.Note k M →
    s.Entries (k+1) (s.charge (s.lin (s.bond M)))
  sales {k kind f} : k < c 180 → s.Open kind → s.CanPay k kind f →
    s.Entries (k+1) (s.charge (s.buy kind f))
  show_receipt {k kind f} : k < c 180 → s.Open kind → s.CanPay k kind f →
    ∀ i clk, ∃ ink, s.Posted (s.ticket kind) i f ink ∧
      receipt kind i clk ink (s.buy kind f i clk)
  add {k kind f g} : k < c 180 → s.Open kind →
    s.CanPay k kind f → s.CanPay k kind g →
    s.buy kind (f + g) = s.buy kind f + s.buy kind g

/-- Target and its compatibility. -/
structure Demand (D : World ι) : Prop where
  nice : s.Nice D
  price : s.Paid s.q (s.here D)
  entries : s.Entries 0 (s.charge D)
  compatible {r t} : s.Apron 0.4 r t → s.waste r t ≤ 0.8 →
    Price (s.q + s.gain + toll y)
      (Raw.div (s.venue r.i) (D r.i (s.clock r)) (s.hit r t))

/-- Response: metric, transactions, isolated (if any). -/
def response (M : View ι KM) (f g : Paint y ι) : World ι :=
  s.lin (s.bond M) + s.buy false f + if s.useIso then s.buy true g else 0

/-- Reply at some budget below the cap. -/
structure Reply (D : World ι) (k : ℕ) (M : View ι KM) (f g : Paint y ι) : Prop where
  budget : k < c 180
  note : s.Note k M
  tx : s.CanPay k false f
  iso : s.CanPay k true g
  empty : s.useIso = false → g = 0
  price : s.Paid (s.q - 2 * toll y) (s.here (s.bond M))
  fit {r t} : s.Apron 0.65 r t →
    Price (s.q + s.gain) (s.here (s.response M f g) r t - s.here D r t)

/-- The property we will need from a dictionary call. -/
def Serves : Prop :=
  ∀ D, s.Demand D → ∃ k M f g, s.Reply D k M f g

end Shop

end Year

namespace Sleeve
variable {s : Pen.Staff} {ι : Type} (u : Sleeve s ι)

/-! ### Room maps -/

theorem metric_zero : u.metric 0 = 0 :=
  funext fun r => funext fun t => map_zero (u.frame r t).metric

theorem metric_add (h k : World ι) : u.metric (h + k) = u.metric h + u.metric k :=
  funext fun r => funext fun t => map_add (u.frame r t).metric (u.here h r t) _

theorem charge_zero : u.charge 0 = 0 :=
  funext fun r => funext fun t => map_zero (u.frame r t).charge

theorem charge_add (F D : World ι) : u.charge (F + D) = u.charge F + u.charge D :=
  funext fun r => funext fun t => map_add (u.frame r t).charge (u.here F r t) _

theorem charge_neg (F : World ι) : u.charge (-F) = -u.charge F :=
  funext fun r => funext fun t => map_neg (u.frame r t).charge (u.here F r t)

theorem charge_sub (F D : World ι) : u.charge (F - D) = u.charge F - u.charge D := by
  rw [sub_eq_add_neg, charge_add, charge_neg, sub_eq_add_neg]

theorem charge_smul (z : KC) (F : World ι) : u.charge (z • F) = z • u.charge F :=
  funext fun r => funext fun t => map_smul (u.frame r t).charge z (u.here F r t)

variable {u}

/-! ### Program properties -/

namespace Hired

variable {i : ι} {f : View ι} {ink} (h : u.Hired i f ink)
include h

theorem zero (hf : f = 0) (e q) : ink e q = 0 := by
  obtain ⟨z,x⟩ := q
  by_contra hn
  obtain ⟨rfl,l,t,ht,rfl⟩ := h.support hn
  exact hn ((h.here ht).trans (by rw [hf]; rfl))

theorem price {p} (hf : u.Paid p f) (e q) : Price p (ink e q) := by
  obtain ⟨z,x⟩ := q
  by_cases he : ink e (z,x) = 0
  · rw [he]; exact Price.zero
  obtain ⟨rfl,l,t,ht,rfl⟩ := h.support he
  rw [h.here ht]
  exact hf ht

end Hired

/-! ### Note operations -/

theorem Guarded.add {A} [AddZeroClass A] {f g : View ι A}
    (hf : u.Guarded f) (hg : u.Guarded g) : u.Guarded (f + g) := by
  intro r t ht hc
  rw [Pi.add_apply, Pi.add_apply, hf ht hc, hg ht hc, add_zero]

theorem Symm.add {M N : View ι KM} (h : u.Symm M) (g : u.Symm N) : u.Symm (M + N) :=
  fun _ _ ht => (h ht).add (g ht)

variable [ArcTheory] {b : ℝ} {f g : View ι}

omit [ArcTheory] in
theorem clean_zero : u.Clean 0 := by
  intro r t _ _ _
  exact difZ_const 0 _ _

theorem Clean.add (hf : u.Clean f) (hg : u.Clean g)
    (rf : u.Wide b f) (rg : u.Wide b g) : u.Clean (f + g) := by
  intro r t ht hc hw
  change difZ (fun s => f r s + g r s) t 1 = _
  rw [(rf.lineAt ht).difZ_add (rg.lineAt ht)]
  exact (congrArg₂ (· + ·) (hf ht hc hw) (hg ht hc hw)).trans (add_zero _)

theorem Clean.neg (hf : u.Clean f) (rf : u.Wide b f) : u.Clean (-f) := by
  intro r t ht hc hw
  change difZ (fun s => -f r s) t 1 = _
  rw [(rf.lineAt ht).difZ_neg]
  exact (congrArg Neg.neg (hf ht hc hw)).trans (neg_zero)

end Sleeve

variable [Request] [Design] [Forecast] {y : Year} {ι : Type}

namespace Shop
variable {s : Shop y ι} {k : ℕ} {kind : Bool} {f g : Paint y ι} {M N : View ι KM}

theorem open_tx : s.Open false := by intro h; contradiction
theorem open_iso (h : s.useIso = true) : s.Open true := fun _ => h

namespace Setup
variable (hs : s.Setup)
include hs

theorem note_zero (hk : k ≤ c 180) : s.Note k 0 where
  entries _ _ := (hs.ledger.one hk).zero
  price _ _ _ := .zero
  symm _ _ _ := Matrix.isSymm_zero
  guard _ _ _ _ := rfl

theorem note_add (hk : k ≤ c 180) (hf : s.Note k M) (hg : s.Note k N) :
    s.Note k (M + N) where
  entries i j := (hs.ledger.one hk).add (hf.entries i j) (hg.entries i j)
  price _ _ ht := (hf.price ht).add (hg.price ht)
  symm := hf.symm.add hg.symm
  guard := hf.guard.add hg.guard

theorem note_mono {j} (h : k ≤ j) (hj : j ≤ c 180) (hf : s.Note k M) : s.Note j M :=
  { hf with entries := fun i l => hs.ledger.mono h hj (hf.entries i l) }

theorem can_zero (hk : k ≤ c 180) : s.CanPay k kind 0 where
  entries _ := (hs.ledger.one hk).zero
  price _ _ _ _ := .zero
  guard _ _ _ _ _ := rfl
  blank _ _ := rfl
  clean _ _ := Sleeve.clean_zero

theorem can_mono {j} (h : k ≤ j) (hj : j ≤ c 180)
    (hf : s.CanPay k kind f) : s.CanPay j kind f :=
  { hf with entries := fun l => hs.ledger.mono h hj (hf.entries l) }

variable [ArcTheory]

theorem can_add (hk : k ≤ c 180) (hf : s.CanPay k kind f) (hg : s.CanPay k kind g) :
    s.CanPay k kind (f + g) where
  entries l := (hs.ledger.one hk).add (hf.entries l) (hg.entries l)
  price l _ _ ht := (hf.price l ht).add (hg.price l ht)
  guard l := (hf.guard l).add (hg.guard l)
  blank l h := by rw [Pi.add_apply, hf.blank l h, hg.blank l h, add_zero]
  clean l h := (hf.clean l h).add (hg.clean l h)
    ((hs.ledger.one hk).wide (hf.entries l))
    ((hs.ledger.one hk).wide (hg.entries l))

theorem can_neg (hk : k ≤ c 180) (hf : s.CanPay k kind f) : s.CanPay k kind (-f) where
  entries l := (hs.ledger.one hk).neg (hf.entries l)
  price l _ _ ht := (hf.price l ht).neg
  guard l r t ht hc := by
    change -f l r t = 0
    rw [hf.guard l ht hc, neg_zero]
  blank l h := by rw [Pi.neg_apply, hf.blank l h, neg_zero]
  clean l h := (hf.clean l h).neg ((hs.ledger.one hk).wide (hf.entries l))

theorem can_sub (hk : k ≤ c 180) (hf : s.CanPay k kind f) (hg : s.CanPay k kind g) :
    s.CanPay k kind (f - g) :=
  sub_eq_add_neg f g ▸ hs.can_add hk hf (hs.can_neg hk hg)

end Setup

namespace Holds
variable {receipt} (hh : s.Holds receipt) (hs : s.Setup)
include hh hs

theorem buy_zero (ho : s.Open kind) : s.buy kind 0 = 0 := by
  have hz := hs.can_zero (kind:=kind) (Nat.zero_le _)
  apply add_left_cancel (a := s.buy kind 0)
  rw [← hh.add (c_pos (by decide)) ho hz hz, add_zero, add_zero]

theorem buy_neg [ArcTheory] (hk : k < c 180) (ho : s.Open kind)
    (hf : s.CanPay k kind f) : s.buy kind (-f) = -s.buy kind f :=
  eq_neg_of_add_eq_zero_left (by
    rw [← hh.add hk ho (hs.can_neg hk.le hf) hf, neg_add_cancel, hh.buy_zero hs ho])

theorem buy_sub [ArcTheory] (hk : k < c 180) (ho : s.Open kind)
    (hf : s.CanPay k kind f) (hg : s.CanPay k kind g) :
    s.buy kind (f - g) = s.buy kind f - s.buy kind g := by
  rw [sub_eq_add_neg, hh.add hk ho hf (hs.can_neg hk.le hg), hh.buy_neg hs hk ho hg,
      sub_eq_add_neg]

end Holds
end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
