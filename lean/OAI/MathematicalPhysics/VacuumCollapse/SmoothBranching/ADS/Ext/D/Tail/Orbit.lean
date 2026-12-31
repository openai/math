module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.FolioRoute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawClock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Ledger charter

Set up the WKB insertion board in a rotating atmosphere (`Orbit`).
We work above the station ledger, putting its extra tests at the
*last* grammar page, as well as applying a cup there to maintain
a rather generous width.

There is some flexibility (`Dispatch`):

* Pen palette moves may be widened by relaxing to omit guards.
  In the relaxed case we don't obtain extra ledger control.
* We allow the frugality option for scarce transaction stamps.
* The choice of port determines where optics is tested.

Thus one can run twice if needed, the broader argument to validate
the WKB expansions in full, and a sharper test in a lower set of
grades to obtain extra control.

Here we:

* set up the palette and optics certifications;
* specify the shelter (requirements of the terminal grammar);
* give an entry criterion for running our recipes;
* describe the visa (acceptance by the WKB board) we'll have to
  obtain, including booking of the special transition packet;
* exploit a visa to read effective outputs; given also the
  spun (observer rotation) property, we can already see the
  extra estimates of `Orbit.Calm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Orbit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open Ultra ZoomCalc Silo Crown Counter
open scoped Matrix

section
variable [Request] [Design] [Forecast] [Zoom] {o : Orbit} {σ : Type}

/-! ## Solvency -/

namespace Costs
variable (h : o.Costs)
include h

theorem ok : o.meter.OK := ⟨.inr h.mile, h.toll⟩

theorem charge : 0 ≤ o.t.charge := h.toll.charge_pos.le

theorem room : 1000 * o.t.charge ≤ o.R :=
  (mul_le_mul_of_nonneg_right (by norm_num) h.charge).trans h.inWidth

theorem charge_le : o.t.charge ≤ o.R :=
  (le_mul_of_one_le_left h.charge (by norm_num)).trans h.room

theorem R_nonneg : 0 ≤ o.R := h.charge.trans h.charge_le

theorem widen : o.R ≤ o.S :=
  (le_mul_of_one_le_left h.R_nonneg (by norm_num)).trans h.width

theorem cupLo : 16 * o.t.charge ≤ o.R :=
  (mul_le_mul_of_nonneg_right (by norm_num) h.charge).trans h.room

theorem cupHi : o.R + sip o.m.y ≤ o.S := by
  have ht : sip o.m.y ≤ o.m.y.x * c 69 := by xpay o.m.y.pos []
  calc
    _ ≤ o.R + o.R := add_le_add le_rfl (ht.trans (h.fee.trans h.charge_le))
    _ ≤ 10 ^ 9 * o.R := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) h.R_nonneg
    _ ≤ _ := h.width

theorem annual (s : Stand) : o.S ≤ (s.year o.m).B0 := by
  have hk : o.m.Here (s.year o.m) := by cases s <;> [exact o.m.ahead; exact o.m.now]
  exact h.outWidth.trans
    (mul_le_mul_of_nonneg_right (h.ok.mileage.x_bounds hk).1 (Nat.cast_nonneg _))

theorem budget : o.S ≤ o.meter.w := by
  have hk : o.m.z.B0 ≤ o.m.z.x * c 154 := by xpay o.m.z.pos []
  exact (h.annual .ahead).trans (hk.trans o.meter.w_min)

theorem entry [E.Size] (i : o.plan.Leaf) (j : ℕ) : o.S ≤ (i.key o.m).w j :=
  (h.annual i.stand).trans ((i.year o.m).width_bounds _ _).1

set_option exponentiation.threshold 4096 in
theorem good [E.Size] : o.plan.Good o.meter where
  ok := h.ok
  long _ _ := h.mile
  cameo := by
    change 65536 ≤ _
    exact le_trans (le_trans (by decide) (Slot.base_step _).le) (c_start (by decide))

theorem band [E.Size] {β} (e : Terrain o.plan β (Fin 3)) (c) :
    (e.palette o.t c).band ≤ o.t.wide := by
  cases c using o.plan.colorCases with
  | pen i _ =>
    rw [Terrain.palette_pen]
    change i.band _ ≤ _
    apply (le_add_of_nonneg_right h.toll.fee_nonneg).trans
    unfold Plan.Leaf.band
    cases i.stand
    · exact (h.toll.fast_range _).2
    · exact (h.toll.slow_range _).2
  | guest _ =>
    rw [Terrain.palette_guest]
    exact (le_add_of_nonneg_right h.toll.guest_nonneg).trans h.toll.guest_bound

end Costs

variable [E.Size]

/-- Solver variants. -/
structure Dispatch (o : Orbit) (σ : Type) where
  stamps : Stamps o.plan (o.plan.menus o.m) σ
  grades : Set (MI σ)
  relax : Bool
  frugal : o.plan.Leaf → Set (MI σ)
  /-- Region used for the aperture. -/
  U : Set K4

namespace Dispatch

structure Ready [Finite σ] (d : Dispatch o σ) : Prop where
  stamps : d.stamps.Good
  down : MI.Down d.grades
  depth : ∀ n ∈ d.grades, n.size ≤ o.m.y.depth
  solo : d.relax = true → o.fast = ∅
  frugal {i n n'} : n ∈ d.frugal i → n' ∈ d.frugal i → n + n' ∉ d.grades
  wide : Avg.Wide o.t.charge d.U
  zone : o.zone ⊆ d.U

def Ω (d : Dispatch o σ) : Avg.Port := {z | z.1 ∈ d.U ∧ ExactPrice 0 z.2}

theorem Ready.ports [Finite σ] {d : Dispatch o σ} (hd : d.Ready)
    (h : o.Costs) {β} : Ports (fun _ : β × Sky => d.Ω) o.t.charge o.S where
  price _ _ hz := hz.2.price.mono (neg_nonpos.mpr h.charge)
  low _ _ hz := hz.2.low.mono h.charge
  wide _ z hz w he := by
    refine ⟨hd.wide _ hz.1 ((High.fst he).mono (h.charge_le.trans h.widen)), ?_⟩
    rw [← add_sub_cancel z.2 w.2]
    exact hz.2.add ((High.snd he).mono (h.R_nonneg.trans h.widen))

end Dispatch

/-! ## Repetition index

Index skies also by a natural number. Though terrain and input
data will be constant in this extra index, this is useful to test
grade dependencies of the solver. -/

abbrev Cases := ℕ × Sky
abbrev Tiles := DSL.Ground ℕ (Fin 3)
abbrev Tile := DSL.Ground Unit (Fin 3)

abbrev drop : Cases → Unit × Sky :=
  casePull (fun _ => ()) (fun _ => id)

abbrev copies (f : Tile) : Tiles := fun _ => f ()
abbrev oneOf (f : Tiles) (b : ℕ) : Tile := fun _ => f b

/-- The extra test, in every copy. -/
def each [Finite σ] (P : Ledger) : Tape σ ℕ (Fin 3) :=
  fun n f => ∀ b, P (tick n.size) (oneOf f b)

omit [Request] [Design] [Forecast] [E.Size] in
private theorem stable_each {P : Tile → Prop} (h : Hull.Stable P) :
    Hull.Stable (fun f => ∀ b, P (oneOf f b)) where
  good hf b := h.good (hf b) ()
  zero _ := h.zero
  add hf hg b := h.add (hf b) (hg b)
  smul z hf b := h.smul z (hf b)
  limNet hl hF b := h.limNet (fun _ => hl b) (fun i => hF i b)
  integral hl hF b := h.integral (fun _ => hl b) (fun i hi => hF i hi b)

variable [G.Office] [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable {P : Ledger}

theorem Weather.sound [Finite σ] (h : o.Weather P)
    {d : Dispatch o σ} (hd : d.Ready) :
    o.path.Sound Prod.snd d.grades (each P) := by
  have s := h.bank.charge _ MI.size_zero MI.size_add hd.down hd.depth
  obtain ⟨w, t⟩ := s.translate
  exact {
    down := hd.down
    stable hn := stable_each (s.stable hn)
    one _ := s.one
    mul hn hf hg b := s.mul hn (hf b) (hg b)
    signal hf _ := s.signal hf
    echo he hn hf b := s.echo he hn (hf b)
    translate := ⟨w, fun hn hf z hz b => t hn (hf b) z hz⟩ }

/-- Air pulled unchanged to all copies. -/
def mist (o : Orbit) (P : Ledger) (f : Tiles) : Prop :=
  ∃ g, o.air P g ∧ f = copies g

theorem Weather.one (h : o.Weather P) : o.mist P 1 :=
  ⟨1, ⟨h.bank.sound.one, .const 1⟩, rfl⟩

def globe (o : Orbit) := o.terrain.reindex drop

section
variable [ArcTheory] (h : o.Weather P)
include h

theorem Weather.firm : o.globe.Firm o.m o.t (o.mist P) :=
  h.solid.pull _ _ (fun _ => .id) (fun f hf => ⟨f, hf, rfl⟩)

theorem Weather.globeAura : o.globe.Aura o.t :=
  h.aura.pull _ _ fun _ => .id

theorem Weather.globeDeserves : o.globe.Deserves o.m o.t :=
  h.earns.pull _ _ (fun _ => .id) h.charge

end

/-! ## Ether of angular factors

For exact axial invariance, it's essential not to enlarge the allowed
angular factors too much. We generate them from just the glasses
and the special transition-packet factors; the latter are constant
in *all* sky parameters. -/

def guests (o : Orbit) : Factors ℕ (Fin 3) :=
  (fun f => fun _ => f) '' G.Office.haze o.issue

def seeds (o : Orbit) : Factors ℕ (Fin 3) := o.globe.offers ∪ o.guests

def ether (o : Orbit) := Pool.ether o.seeds

theorem takes_guest {f} (hf : f ∈ G.Office.haze o.issue) :
    o.ether (joint fun _ => f) :=
  Pool.seed (.inr ⟨f, hf, rfl⟩)

/-- Guest haze criterion. -/
def Clear (o : Orbit) : Prop :=
  ∀ f ∈ G.Office.haze o.issue, UniformZ o.S f

omit [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] in
theorem Clear.qualified (hc : o.Clear) (d : Dispatch o σ) :
    Qualified (fun _ => d.Ω) o.S o.guests := by
  have hw : ∀ f ∈ o.guests, ∀ b, UniformZ o.S (joint f b) := by
    rintro _ ⟨f, hf, rfl⟩ b
    exact (hc _ hf).pre_snd
  exact ⟨⟨_, hw⟩, fun _ hf _ _ _ => (hw _ hf _).hol _⟩

theorem origin {f} (hf : f ∈ o.globe.offers) :
    ∃ g ∈ o.terrain.offers, f = g ∘ drop := by
  rcases hf with ⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩
  · exact ⟨_, o.terrain.offers_χ i j, rfl⟩
  · exact ⟨_, o.terrain.offers_recip i j, rfl⟩

open Filter in
theorem ether_agree {f} (hf : o.ether f) {a b : Cases} {z}
    (h : ∀ s ∈ o.seeds, s a =ᶠ[nhdsZ z] s b) :
    f.slice a z = f.slice b z :=
  of_eventually_nhdsZ (P := fun x => f.slice a x = f.slice b x) (Pool.agree hf h)

theorem ether_fixed {f} (hf : o.ether f) (b b') : f b = f b' := by
  funext ⟨z,x⟩
  refine ether_agree (z := x) (a := (b,z)) (b := (b',z)) hf ?_
  rintro _ (k|⟨_, _, rfl⟩)
  · obtain ⟨_, _, rfl⟩ := origin k
    exact .rfl
  · exact .rfl

theorem Weather.ether_spike (h : o.Weather P) {f} (hf : o.ether f)
    {a b : Cases} (hab : Across a.2 b.2) {x ξ} (hx : x ∈ o.zone) (hξ : ExactPrice 0 ξ) :
    f.slice a (x,ξ) = f.slice b (x,ξ) := by
  apply ether_agree hf
  rintro _ (k|⟨_, _, rfl⟩)
  · obtain ⟨_, hg, rfl⟩ := origin k
    filter_upwards [disc_mem_nhdsZ o.t.charge] with w hw
    refine h.spike hg hab w.1 (h.zone x hx (High.fst hw)) w.2 ?_
    rw [← add_sub_cancel ξ w.2]
    exact hξ.add ((High.snd hw).mono h.charge)
  · exact .rfl

/-! ## The board -/

def Dispatch.agency (d : Dispatch o σ) (P : Ledger) : Agency o.plan σ ℕ (Fin 3) where
  meter := o.meter
  stamps := d.stamps
  D := d.grades
  Λ := (o.Λ : KC)
  terrain := o.globe
  air := o.mist P
  wA := o.S
  Ω _ := d.Ω
  ether := o.ether
  relax := d.relax
  frugal := d.frugal
  noPay _ := False

namespace Weather

variable [Finite σ] {d : Dispatch o σ}
variable [ArcTheory] (h : o.Weather P) (hd : d.Ready)
include h hd

theorem basic : (d.agency P).Basic where
  meter := h.good
  stamps := hd.stamps
  down := hd.down
  depth := hd.depth
  lambda := h.lambda.ofK
  one := h.one
  firm := h.firm

theorem licensed [TransferTheory] [FilterTheory] (hc : o.Clear) :
    (d.agency P).Licensed where
  toBasic := h.basic hd
  aperture := {
    deserves := h.globeDeserves
    charge := h.room.trans h.widen
    budget := h.budget
    entry i := h.entry i 0
    ports := hd.ports h.toCosts
    bandwidth :=
      let k := h.globeDeserves.qualified (hd.ports h.toCosts) (h.room.trans h.widen)
      (k.union (hc.qualified d)).bandwidth
    takes _ hf := Pool.seed (.inl hf) }
  frugal := hd.frugal
  missing _ he := he.elim

end Weather

namespace Dispatch

variable (d : Dispatch o σ) (P : Ledger)

theorem palette (c) :
    (d.agency P).palette c =
      ((o.terrain.relax d.relax).palette o.t c).relabel drop :=
  Terrain.palette_reindex (o.terrain.relax d.relax) drop o.t c

theorem rule (c a b) :
    ((d.agency P).palette c).rule a = ((d.agency P).palette c).rule b := by
  rw [palette]
  rfl

theorem sleeve_moves (h : o.Costs) (hr : d.relax = false)
    (c) (m : DSL.Move) :
    m.Legal ((d.agency P).palette c).band →
    ∃ E ∈ o.path.move, ((d.agency P).palette c).act m = Track.echo Prod.snd E := by
  rw [palette, hr, Terrain.relax_false]
  intro hm
  have hw : m.Legal o.t.wide :=
    ⟨hm.scale, ⟨⟨hm.kernel.uniform.mono' (h.band o.terrain c), hm.kernel.support⟩,
      hm.kernel.separation⟩⟩
  exact ⟨_, ⟨c, m, hw, rfl⟩, rfl⟩

end Dispatch

/-! ## Terminal grammar

Combine cup (for width), repetition invariance, and in guarded
mode the sleeve (to run on tape). Thus the ground-level grammar
usable by the solver will also attest to:

1. joint width at the target bandwidth;
2. independence of repetition index;
3. in guarded mode, ledger admissibility.

We only have to enter material meeting the broad input width and
(in guarded mode) already on tape.
-/

namespace Dispatch

variable [Finite σ]

structure Shelter (d : Dispatch o σ) (P : Ledger) (G : (d.agency P).Root) : Prop where
  porch : (d.agency P).Porch G o.S
  fixed {t n f} : G t n f → ∀ b b', f b = f b'
  sleeve : d.relax = false → ∀ {t n f}, G t n f → each P n f
  mem (t n) {f : Tile} : UniformZ o.R (f ()) →
    (d.relax = false → P (tick n.size) f) → G t n (copies f)

namespace Shelter

variable {d : Dispatch o σ} {G : (d.agency P).Root} (r : d.Shelter P G)
include r

theorem terminal (hc : o.Costs) : (d.agency P).Terminal G :=
  r.porch.terminal hc.budget (fun i => hc.entry i 0)

theorem mem_zero (t) {f : Tile} (hw : UniformZ o.R (f ())) (hf : P 0 f) :
    G t 0 (copies f) :=
  r.mem _ _ hw (fun _ => by rw [MI.size_zero]; exact hf)

variable (h : o.Weather P) (hd : d.Ready)
include h hd

theorem one (t) {n} (hn : n ∈ d.grades) : G t n 1 :=
  r.mem _ _ (f := 1) (.const 1) (fun _ =>
    h.bank.raise (Nat.zero_le _) (hd.depth _ hn) h.bank.sound.one)

theorem book_one {n} (hn : n ∈ d.grades) :
    (d.agency P).last G 0 n 1 :=
  ⟨_, r.one h hd _ hn, rfl⟩

theorem booked : (d.agency P).Booked ((d.agency P).last G 0) where
  air := by
    rintro _ ⟨f, ⟨hf, hw⟩, rfl⟩
    exact ⟨_, r.mem_zero 0 (hw.mono' h.room) hf, rfl⟩
  wave _ _ _ := r.book_one h hd

end Shelter
end Dispatch

end

/-! ## The leading metric

Rotate a healthy family into sky form and enter it in the board. -/

section
open Rotate
variable [Zoom]

/-- Complexifying a cloth. -/
def silk (f : Cloth K) : MF := fun x => (f x).map KC.ofK

theorem pose_calm (g : K → Cloth K) (v) :
    pose g (Passport.calm v) = silk (g v) := by
  unfold pose silk
  rw [Passport.base_calm]

theorem healthy_background {m : RM} (h : Healthy m) :
    Logic.Background 0 (m.map KC.ofK) := by
  have e : (m.map KC.ofK).det.re = m.det :=
    (congrArg KC.re ((algebraMap K KC).map_det m).symm).trans (KC.ofK_re _)
  exact {
    symmetric := h.symm.map _
    price := by rw [neg_zero]; exact fun i j => (h.price.entry i j).ofK
    negative := e.trans_lt h.det_neg
    lower := e.symm ▸ h.det_low }

theorem pose_pull (g : K → Cloth K) (z : Sky) :
    pose g z = z.turn.pull (silk (g (z 2))) := by
  funext x
  let φ := (algebraMap K KC).mapMatrix (m := Fin 4)
  change φ (z.turn.mᵀ * _ * z.turn.m) = _
  rw [map_mul, map_mul]
  rfl

-- Same orthogonality estimate as in Passport facing.

theorem price_matrix (i : Iso) : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  calc
    i.m j k ^ 2 ≤ ∑ a, i.m a k ^ 2 :=
      Finset.single_le_sum (f := fun a => i.m a k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = (i.mᵀ * i.m) k k := by simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply]
    _ = 1^2 := by rw [i.orth, Matrix.one_apply_eq, one_pow]

theorem base_price {p : ℝ} {g h : K → Cloth K} (z : Sky) (x)
    (hx : Price p (g (z 2) (z.turn.pos x) - h (z 2) (z.turn.pos x))) :
    Price p (Passport.base g z x - Passport.base h z x) := by
  change Price p (z.turn.mᵀ * _ * _ - z.turn.mᵀ * _ * _)
  rw [← sub_mul, ← mul_sub]
  have hT : Price 0 z.turn.mᵀ := price_matrix z.turn.symm
  have u := (hT.mul hx).mul (price_matrix z.turn)
  rw [zero_add, add_zero] at u
  exact u

theorem pose_price {p : ℝ} {g h : K → Cloth K} (z : Sky) (x)
    (hx : Price p (g (z 2) (z.turn.pos x) - h (z 2) (z.turn.pos x))) :
    Price p (pose g z x - pose h z x) := by
  intro j k
  change Price p (KC.ofK _ - KC.ofK _)
  rw [← KC.ofK_sub]
  exact ((base_price z x hx).entry j k).ofK

end

section Bed
variable [Request] [Design] [Forecast] [Zoom] {o : Orbit} {σ : Type} [E.Size] {P : Ledger}

def lead (g : K → Cloth K) (b : Cases) : MF := pose g b.2

variable {g : K → Cloth K}

theorem Wears.clear (hg : o.Wears P g) : ClearBed (lead g) o.R where
  wide _ := .matrix fun i j => (hg.wide.entry i j).ofK
  good _ _ := healthy_background (Passport.healthy_base hg.healthy ..)

section
variable [G.Office] [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable {d : Dispatch o σ}

theorem Wears.pen [Pen.Press] (hg : o.Wears P g) (d : Dispatch o σ)
    (i : o.plan.Leaf) (b : Cases) :
    ((d.agency P).snap i b).Accepts (i.key o.m) (lead g b) := by
  have hb : (i.key o.m).w 800000 ≤ (i.year o.m).tol :=
    ((i.year o.m).width_bounds _ _).2.le.trans (by xpay (i.year o.m).pos [])
  exact fun x _ => (pose_price _ _ (hg.penFee _ i.occupied _ _)).mono hb

theorem Wears.header [Finite σ] [ArcTheory] [ElemTheory] (hg : o.Wears P g)
    {G : (d.agency P).Root} (r : d.Shelter P G) :
    (d.agency P).Header G (lead g) where
  ok i j := r.mem_zero _ ((hg.clear.wide 0).entry i j) (hg.met i j)
  det := r.mem_zero _ (hg.clear.det 0) hg.det
  vol := r.mem_zero _ (hg.clear.vol 0) hg.vol
  vac b x := background_mono (hg.clear.good b x) o.meter.w_pos.le
  opt b x _ := background_mono (hg.clear.good b x)
    (div_nonneg o.meter.ow_pos.le (by norm_num))

/-! ## Entering pen programs

It's enough to allow slots independent of the rapid offset and all
shifts and repetitions. In guarded mode the transaction slots must
either be blank or secured by frugality. -/

open Pen

abbrev Swatch := ℕ → Bool → Bool → Tile

def pigment (o : Orbit) (f : Swatch) : Pigment o.plan.tune ℕ (Fin 3) :=
  fun b _ l e n y => f l e n () (b.2,y.2)

namespace Dispatch

abbrev mark (d : Dispatch o σ) (i : o.plan.Leaf) (l : (i.staff o.m).Lane) (n : Bool) :=
  MI.basis (d.stamps.pen i (Coin.marker ((i.staff o.m).batch l) n))

structure Stamp (d : Dispatch o σ) (P : Ledger) (i : o.plan.Leaf) (f : Swatch) : Prop where
  wide (l : (i.staff o.m).Lane) (e n : Bool) : UniformZ o.R (f l e n ())
  price (l : (i.staff o.m).Lane) (e n : Bool) : Price 0 (f l e n ())
  tape (l : (i.staff o.m).Lane) (e n : Bool) : P (tick 1) (f l e n)
  guard : d.relax = false → ∀ (l : (i.staff o.m).Lane) e n,
    (i.staff o.m).solo l = false → d.mark i l n ∉ d.frugal i → f l e n = 0

namespace Stamp

theorem blank (h : o.Weather P) (d : Dispatch o σ) (i : o.plan.Leaf) :
    d.Stamp P i 0 where
  wide _ _ _ := .const 0
  price _ _ _ := .zero
  tape _ _ _ := (h.bank.stable (show 1 ≤ o.m.y.depth from o.m.y.menu.pos (by decide +kernel))).zero
  guard _ _ _ _ _ _ := rfl

variable [Pen.Press] {i : o.plan.Leaf} {f : Swatch} (hf : d.Stamp P i f)
include hf

theorem legible (hc : o.Costs) :
    ((d.agency P).rig 0 i).Legible (d.agency P).u (o.pigment f) where
  periodic _ _ := {
    periodic := by intros; intro _ _ _; rfl
    plain := by intros; rfl }
  skip := by intros; intro _ _ _; rfl
  lifts l e n _ := (hf.wide l e n).pre_snd.pre_snd.lifts
  hol l e n _ _ x := by
    intro _ ha hu
    refine ((hf.wide l e n).mono' (hc.widen.trans (hc.entry i 200))).hol x.2 ha.snd.snd ?_
    exact fun _ ht => High.snd (hu ht).2

theorem permissive (l e n) (hl : (i.staff o.m).solo l = false)
    (hn : d.mark i l n ∉ d.frugal i) :
    ((d.agency P).rig 0 i).Permissive (o.pigment f) l e n := by
  intro b _ _ _ w _ hint
  rcases d with ⟨_, _, _|_, _, _⟩
  · exfalso
    apply hint
    change f l e n () _ = 0
    rw [hf.guard rfl l e n hl hn]
    rfl
  · exact ⟨rfl, rfl⟩

theorem permits [Finite σ] (hc : o.Costs) {G : (d.agency P).Root}
    (r : d.Shelter P G) :
    (d.agency P).Permits ((d.agency P).last G 0) i (o.pigment f) where
  permit := {
    legible := hf.legible hc
    booked := by
      intro l e n _ _
      have hs : (d.mark i l n).size = 1 := MI.size_basis _
      exact ⟨_, r.mem 0 (d.mark i l n) (hf.wide l e n)
        (fun _ => by rw [hs]; exact hf.tape l e n), rfl⟩
    guards l e n _ := hf.permissive l e n
    dry _ _ _ _ _ h := h.elim }
  bound := ⟨0, fun _ _ l e n _ => hf.price l e n _⟩

end Stamp
end Dispatch

end

/-! ## A sky recipe and when it can be used -/

theorem noTone (o : Orbit) : ¬o.plan.rings := by intro h; cases h

structure Bedding (o : Orbit) (P : Ledger) (k : ℕ) (g : K → Cloth K) : Prop where
  wide : UniformZ o.R (Function.uncurry (pose g))
  tape (i j) : P (tick k) (fun _ z => pose g z.1 z.2 i j)
  bound (z) : Price 0 (pose g z)

theorem Wears.bedding (hg : o.Wears P g) : o.Bedding P 0 g where
  wide := hg.clear.wide 0
  tape := hg.met
  bound z x := (hg.clear.good (0,z) x).price.mono (neg_zero (G := ℝ)).ge

structure Recipe (o : Orbit) (σ : Type) where
  bed : Series σ (K → Cloth K)
  ink : o.plan.Leaf → ℕ → Bool → Bool → K → K4 → KC

variable {d : Dispatch o σ}

namespace Recipe

def swatch (r : Recipe o σ) (i : o.plan.Leaf) : Swatch :=
  fun l e n _ z => r.ink i l e n (z.1 2) ((Sky.turn z.1).pos z.2)

def plays (r : Recipe o σ) : Plays o.plan σ ℕ (Fin 3) :=
  fun b => {
    bed := ⟨fun n => lead (r.bed n) b⟩
    pen i := o.pigment (r.swatch i) b
    tone h := (o.noTone h).elim }

variable [Finite σ]

structure Valid (r : Recipe o σ) (d : Dispatch o σ) (P : Ledger) : Prop where
  wears : o.Wears P (r.bed 0)
  more {n} : n ∈ d.grades → n ≠ 0 → o.Bedding P n.size (r.bed n)
  stamp (i) : d.Stamp P i (r.swatch i)

namespace Valid

variable {r : Recipe o σ} (hr : r.Valid d P)
include hr

theorem bedding {n} (hn : n ∈ d.grades) : o.Bedding P n.size (r.bed n) := by
  by_cases h : n = 0
  · rw [h, MI.size_zero]
    exact hr.wears.bedding
  exact hr.more hn h

variable [G.Office] [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [ArcTheory] [ElemTheory]

theorem through {G : (d.agency P).Root} (hrm : d.Shelter P G) :
    (d.agency P).Through G r.plays.bed where
  header := hr.wears.header hrm
  ok hn i j := hrm.mem _ _ ((hr.bedding hn).wide.entry i j) (fun _ => (hr.bedding hn).tape i j)
  bound hn := ⟨0, fun b => (hr.bedding hn).bound b.2⟩

/-- General criteria given a guest rider accepting the background. -/
theorem use [Pen.Press] (hc : o.Costs)
    {u : User (d.agency P)} (hm : d.Shelter P u.root)
    (hb : u.book = (d.agency P).last u.root 0)
    (hg : ∀ h, (u.guest h).line.accepts (lead (r.bed 0))) :
    u.Use r.plays where
  bed := hr.through hm
  accepts := {
    pen := hr.wears.pen d
    guest := hg
    tone h := (o.noTone h).elim }
  pen i := by
    rw [hb]
    exact (hr.stamp i).permits hc hm
  tone h := (o.noTone h).elim
  bound h := (o.noTone h).elim

end Valid
end Recipe

/-! ## Ordinary guarded run for renewal -/

abbrev Letters (o : Orbit) := o.plan.Badge (o.plan.menus o.m)

def ordinary (o : Orbit) : Dispatch o o.Letters where
  stamps := Stamps.badge ..
  grades := {n | n.size ≤ o.m.y.depth}
  relax := false
  frugal _ := ∅
  U := Set.univ

theorem ready (o : Orbit) : o.ordinary.Ready where
  stamps := Stamps.good_badge ..
  down := MI.down_size _
  depth _ hn := hn
  solo h := by cases h
  frugal hn := hn.elim
  wide _ _ _ _ := trivial
  zone := Set.subset_univ _

def initial (o : Orbit) (g : K → Cloth K) : Recipe o o.Letters :=
  ⟨Series.single 0 g, 0⟩

omit [Request] [Design] [Forecast] [E.Size] in
theorem pose_zero : pose 0 = 0 := by
  funext z x
  simp [pose, Passport.base, Breeze.base]

variable [G.Office] [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

theorem Bedding.zero {k : ℕ} (h : o.Weather P) (hk : k ≤ o.m.y.depth) :
    o.Bedding P k 0 where
  wide := by rw [pose_zero]; exact .const _
  tape _ _ := by rw [pose_zero]; exact (h.bank.stable hk).zero
  bound _ := by rw [pose_zero]; exact .zero

theorem Wears.initial (hg : o.Wears P g) (h : o.Weather P) :
    (o.initial g).Valid o.ordinary P where
  wears := by simpa only [Orbit.initial, Series.single_same] using hg
  more hn he := by
    simp only [Orbit.initial, Series.single_ne he]
    exact .zero h hn
  stamp i := .blank h _ _

end Bed

/-! ## Canonical outputs

The actual solver fields don't depend on how we convinced the
terminal grammar, and not even on *which* lower set of grades we're
using it on. We make this explicit by using canonical outputs
everywhere; in particular this will let us use multiple certifications
together for different purposes.
-/

section
variable [Zoom] {w : ℝ}

theorem calmWide : UniformZ w Passport.calm := by
  apply UniformZ.pi
  intro i
  fin_cases i
  · exact .const 0
  · exact .const 0
  · exact .id

theorem calmHigh {x y} (h : High w (x - y)) :
    High w (Passport.calm x - Passport.calm y) := by
  obtain ⟨q,hq,h⟩ := h
  refine ⟨q,hq, fun i => ?_⟩
  fin_cases i
  · exact Price.zero.sub Price.zero
  · exact Price.zero.sub Price.zero
  · exact h

end

section
variable [Request] [Design] [Forecast] [Zoom] {o : Orbit} {σ : Type} [E.Size]
variable [G.Office] [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

abbrev InkLabels (o : Orbit) (σ : Type) := Stamps o.plan (o.plan.menus o.m) σ

def tape (o : Orbit) (z : Sky) : Crown.Tape o.plan where
  Λ := o.Λ
  stage := o.terrain.stage ((),z)
  guest _ := G.Office.single o.issue (z 0) (z 1)
  tone h := (o.noTone h).elim

variable [Pen.Press] [Pen.Chief]

abbrev score (o : Orbit) (z : Sky) := (o.tape z).score (o.plan.years o.m)

namespace Recipe

variable (r : Recipe o σ) (s : InkLabels o σ)

abbrev input (z : Sky) := (o.tape z).ink (o.plan.years o.m) s 0 (r.plays (0,z))

variable [Finite σ]

def skyE (n : MI σ) (z : Sky) : MF :=
  fun x => (o.score z).e (r.input s z) Set.univ n (0,x)

def skyH (n : MI σ) (z : Sky) : OH :=
  fun y => (o.score z).ham (r.input s z) Set.univ n (0,y)

/-- Rest-frame outputs. -/
abbrev E (n : MI σ) (v : K) : MF := r.skyE s n (Passport.calm v)
abbrev H (n : MI σ) (v : K) : OH := r.skyH s n (Passport.calm v)

end Recipe

variable {P : Ledger} {d : Dispatch o σ} [Finite σ]

/-- Records the choices of a solver user. -/
structure Visa (u : User (d.agency P)) : Prop where
  weather : o.Weather P
  ready : d.Ready
  license : (d.agency P).Licensed
  booking : u.Booking
  shelter : d.Shelter P u.root
  book : u.book = (d.agency P).last u.root 0
  accepts {g} : o.Wears P g → ∀ h, (u.guest h).line.accepts (lead g)
  single (h b) : (u.guest h).single b = G.Office.single o.issue (b.2 0) (b.2 1)
  area (h b) : (u.guest h).room.area b = o.issue.area
  protects (h b) : (u.guest h).Protects b
  pilot (h b θ) : (u.guest h).line.pilot b θ = G.Office.pilot o.issue

namespace Visa
variable {u : User (d.agency P)} (h : Visa u)
include h

omit [Pen.Chief] in
theorem use [ArcTheory] [ElemTheory] {r : Recipe o σ} (hr : r.Valid d P) :
    u.Use r.plays :=
  hr.use h.weather.toCosts h.shelter h.book (h.accepts hr.wears)

omit [Pen.Press] [Pen.Chief] in
theorem tape (b) : u.tape b = o.tape b.2 := by
  simp only [User.tape, Orbit.tape, h.single]
  congr 1
  funext hr
  exact (o.noTone hr).elim

theorem score (b) : u.score b = o.score b.2 := by
  rw [User.score, h.tape]
  rfl

theorem ink (r : Recipe o σ) (b) : u.ink 0 r.plays b = r.input d.stamps b.2 := by
  rw [User.ink, h.tape]
  rfl

theorem hallScore (b) : (d.agency P).hall.score (u.lines 0) b = o.score b.2 :=
  (h.booking.score 0 b).trans (h.score b)

/-! ## Reading effective outputs

Go all the way through the grammar pages: at the last page
the scalar grammar fields are *ground* fields, and the optical
output can use additionally the chartered angular factors.
-/

open Lucid

variable [ArcTheory] [ElemTheory] [Crown.Theory] [Score.Theory]
variable {r : Recipe o σ} (hr : r.Valid d P)
include hr

private theorem correct :
    ∃ G, (d.agency P).hall.Correct (u.lines 0) ((d.agency P).board.cuts G) (u.ink 0 r.plays) ∧
      G Set.univ = (d.agency P).last u.root := by
  obtain ⟨G,hG⟩ := h.booking.build h.license (d.agency P).allows_zero
  exact ⟨G,(hG.played (h.use hr)).correct,hG.last⟩

variable {n : MI σ} (hn : n ∈ d.grades)
include hn

theorem skyE_root (i j) : (d.agency P).read u.root n
    (fun _ z => r.skyE d.stamps n z.1 z.2 i j) := by
  obtain ⟨_,hc,last⟩ := h.correct hr
  have q := hc.e isLowerSet_univ isLowerSet_univ (Set.subset_univ _) hn
  simp only [Score.Board.cuts, last, Agency.read_last, h.hallScore, h.ink] at q
  obtain ⟨f,hf,e⟩ := q i j
  refine Eq.mp (congrArg _ ?_) hf
  funext b z
  exact congrFun (congrFun e b) (0,z)

theorem tint :
    Lucid.tint o.ether (((d.agency P).read u.root).raise n) (fun _ => d.Ω)
      (fun b => (o.score b.2).ham (r.input d.stamps b.2) Set.univ n) := by
  obtain ⟨_,hc,last⟩ := h.correct hr
  have q := (hc.ham isLowerSet_univ isLowerSet_univ (Set.subset_univ _)).ok n hn
  simp only [Score.Board.cuts, last, Agency.read_last, h.hallScore, h.ink] at q
  exact q

theorem skyE_wide : UniformZ o.S (Function.uncurry (r.skyE d.stamps n)) :=
  .matrix fun i j => h.shelter.porch.read hn (h.skyE_root hr hn i j) 0

theorem skyE_entry (g : d.relax = false) (i j) :
    P (tick n.size) (fun _ z => r.skyE d.stamps n z.1 z.2 i j) :=
  h.shelter.sleeve g (h.skyE_root hr hn i j) 0

theorem skyE_symm (z : Sky)
    (a : (r.input d.stamps z).Symmetric d.grades) (x) :
    (r.skyE d.stamps n z x).IsSymm := by
  obtain ⟨_,hc,_⟩ := h.correct hr
  let b : Cases := (0,z)
  have q := hc.dens_symm (b := b)
  rw [h.ink, h.hallScore] at q
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [Recipe.skyE, Score.e, Clocks.before_apply_apply]
  exact congrFun (congrArg _ (funext fun _ => (q a n hn _).apply i j)) _

variable [LucidTheory]

theorem skyH_across (g : d.relax = false) {z z'} (ez : Across z z')
    {x ξ} (hx : x ∈ o.zone) (hξ : ExactPrice 0 ξ) :
    r.skyH d.stamps n z (x,ξ) = r.skyH d.stamps n z' (x,ξ) := by
  have hu : (x,ξ) ∈ d.Ω := ⟨h.ready.zone hx,hξ⟩
  refine (h.tint hr hn).eqAt (b := (0,z)) (b' := (0,z')) hu hu
    (fun _ hf => h.weather.ether_spike hf ez hx hξ) ?_
  rintro _ ⟨f,hf,rfl⟩
  exact h.weather.sky (by simpa using h.ready.depth _ hn)
    (h.shelter.sleeve g hf 0) ez _ hx

theorem skyH_lift :
    LiftsOn (Function.uncurry (r.skyH d.stamps n)) {p | p.2 ∈ d.Ω} :=
  ((h.tint hr hn).lifts 0).comp (f := fun x => (0,x))
    ((LiftsOn.const 0).pair .id) (fun _ hx => hx)

theorem skyH_hol (z) {y} (hy : y ∈ d.Ω) :
    Hol (Function.uncurry (r.skyH d.stamps n)) (disc o.S (z,y)) := by
  intro v hv hu
  refine (h.tint hr hn).arc (u := fun t => (0,v t)) (b := 0)
    ((Arc.const 0).pair hv) ?_ ?_ ?_
  · intro t ht
    exact h.license.aperture.ports.wide (0,z) y hy (High.snd (hu ht))
  · intro c hc
    exact h.license.aperture.bandwidth.broad c hc (0,z) y hy hv hu
  · rintro _ ⟨f,hf,rfl⟩
    exact ((h.shelter.porch.read hn hf 0).hol (z,y.1))
      (hv.fst.pair hv.snd.fst)
      (fun _ ht => High.pair (High.fst (hu ht)) (High.fst (High.snd (hu ht))))

end Visa

/-- Invariance of solver outputs under the sky rotation, to be
verified by rotational uniqueness. -/
structure Spun (r : Recipe o σ) (d : Dispatch o σ) (n : MI σ) : Prop where
  rotateE (z) : r.skyE d.stamps n z = z.turn.pull (r.E d.stamps n (z 2))
  rotateH (z) {x ξ} : (x,ξ) ∈ d.Ω →
    r.skyH d.stamps n z (x,ξ) = r.H d.stamps n (z 2) (z.turn.pos x, z.turn.m *ᵥ ξ)

variable [ArcTheory] [ElemTheory] [Crown.Theory] [Score.Theory]

theorem Visa.calm [Lucid.LucidTheory] {u : User (d.agency P)} (h : Visa u)
    (g : d.relax = false) {r : Recipe o σ} (hr : r.Valid d P)
    {n : MI σ} (hn : n ∈ d.grades) (hs : Spun r d n) :
    o.Calm P d.U (r.E d.stamps n) (r.H d.stamps n) where
  density i j := by
    simp only [← hs.rotateE]
    exact h.weather.bank.raise (h.ready.depth n hn) le_rfl (h.skyE_entry hr hn g i j)
  wide := by
    have := (h.skyE_wide hr hn).comp (f := fun x : K × K4 => (Passport.calm x.1,x.2))
      (calmWide.pre_fst.pair (.snd .id))
      (fun _ _ hx => High.pair (calmHigh (High.fst hx)) (High.snd hx))
    exact this
  lift := by
    have := (h.skyH_lift hr hn).comp (f := fun x : K × K4 × K4 => (Passport.calm x.1,x.2))
      (U := {p : K × K4 × K4 | p.2 ∈ d.Ω})
      (((calmWide (w := o.S)).pre_fst.pair (.snd .id)).lifts.mono (Set.subset_univ _))
      (fun _ hx => hx)
    exact this
  hol v x ξ hx hξ := by
    have := (h.skyH_hol hr hn (Passport.calm v) (y := (x,ξ)) ⟨hx,hξ⟩).comp
      (f := fun x : K × K4 × K4 => (Passport.calm x.1,x.2))
      (((calmWide (w := o.S)).pre_fst.pair (.snd .id)).hol (v,x,ξ))
      (fun _ he => High.pair (calmHigh (High.fst he)) (High.snd he))
    exact this
  axial v x ξ hx hξ t := by
    let z : Sky := ![0,t,v]
    rw [← Rotate.Iso.pos_az_rot, ← Rotate.Iso.azMat_mulVec_eq_rot]
    exact (hs.rotateH z ⟨h.ready.zone hx,hξ⟩).symm.trans
      (h.skyH_across hr hn g (z := z) (z' := Passport.calm v) ⟨rfl,rfl⟩ hx hξ)

end

/-! ## Summing the deliveries -/

section
variable [Request] [Design] [Forecast] [Zoom] {o : Orbit} {P : Ledger} {U : Set K4}
variable (k : Hull.Stable (P (tick o.m.y.depth)))
include k

theorem Calm.zero : o.Calm P U 0 0 where
  density i j := by
    simp only [Pi.zero_apply, Rotate.Iso.pull, Rotate.Iso.unmat, mul_zero, zero_mul]
    exact k.zero
  wide := .const 0
  lift := .const 0
  hol _ _ _ _ _ := .const 0
  axial _ _ _ _ _ _ := rfl

theorem Calm.add {e e' h h'} (a : o.Calm P U e h) (b : o.Calm P U e' h') :
    o.Calm P U (e + e') (h + h') where
  density i j := by
    simp only [Pi.add_apply, Rotate.Iso.pull, Rotate.Iso.unmat, mul_add, add_mul]
    exact k.add (a.density i j) (b.density i j)
  wide := ⟨a.wide.lifts.add b.wide.lifts, fun z => (a.wide.hol z).add (b.wide.hol z)⟩
  lift := a.lift.add b.lift
  hol _ _ _ hx hξ := (a.hol _ _ _ hx hξ).add (b.hol _ _ _ hx hξ)
  axial _ _ _ hx hξ z := congrArg₂ (· + ·) (a.axial _ _ _ hx hξ z) (b.axial _ _ _ hx hξ z)

theorem Calm.sum {ι : Type} (s : Finset ι) {e : ι → K → MF} {h : ι → K → OH}
    (a : ∀ i ∈ s, o.Calm P U (e i) (h i)) :
    o.Calm P U (∑ i ∈ s, e i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact .zero k
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact .add k (a _ (Finset.mem_insert_self ..)) (ih fun _ hi => a _ (Finset.mem_insert_of_mem hi))

end

/-- The insertion board can be licensed. -/
class Ticketing [Request] [Design] [Forecast] [Block]
    [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
    [E.Size] [G.Office] : Prop where
  issue [Zoom] {o : Orbit} {P} {σ : Type} [Finite σ] {d : Dispatch o σ}
    (h : o.Weather P) (hd : d.Ready) : ∃ u : User (d.agency P), Visa u

/-! ## Matching to the annual call -/

section

variable [Request] [Design] [Forecast] [Zoom] (o : Orbit)
variable [E.Size] [G.Office] [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

theorem tapeStage (v) (i) :
    (o.tape (Passport.calm v)).stage i =
      ⟨(o.side i.stand).slip.leaflet, (o.side i.stand).lobby (survey i.stand) v⟩ := by
  change Stage.mk _ ((Passport.file _ _ _).lobby _) = _
  rw [Passport.lobby_calm]
  rfl

private abbrev blankCard (v : K) : Card o.plan K KC :=
  o.call.card o.Λ (o.y.ledger v) (o.z.ledger v) 0

variable [G.Maker]

private theorem tapeBlank (h : G.Office.single o.issue 0 0 = o.issue.make) (v) :
    (o.blankCard v).tape o.noTone o.call.visitor = o.tape (Passport.calm v) := by
  unfold Card.tape tape
  congr 1
  · funext i
    change _ = (o.tape _).stage i
    rw [tapeStage]
    change o.call.stage _ _ i.stand = _
    cases i.stand <;> rfl
  · funext _
    exact h.symm

variable (g : K → Cloth K)

omit [G.Office] [Relay.Head] [G.Maker] in
private theorem playBlank (v) :
    (o.blankCard v).play (silk (g v)) = (o.initial g).plays (0, Passport.calm v) := by
  unfold Card.play Recipe.plays
  congr 1
  · apply Series.ext
    intro n
    simp only [lead, initial]
    by_cases h : n = 0
    · simp only [h, Series.single_same, pose_calm]
    · simp only [Series.single_ne h, pose_zero]; rfl
  · funext i _
    change Call.ink 0 i.stand i.cell = 0
    cases i.stand <;> rfl
  · funext h
    exact (o.noTone h).elim

variable [Pen.Press] [Pen.Chief]

private theorem screenBlank (h : G.Office.single o.issue 0 0 = o.issue.make) (v) :
    o.call.screen o.Λ (o.y.ledger v) (o.z.ledger v) 0 (g v) =
      reply o.m.y.depth (o.score (Passport.calm v))
        ((o.initial g).input o.ordinary.stamps (Passport.calm v)) := by
  change showCard o.noTone (o.plan.years o.m) o.m.y.depth (o.blankCard v)
    o.call.visitor (silk (g v)) = _
  unfold showCard
  rw [tapeBlank _ h, playBlank]
  rfl

theorem Visa.blank [ArcTheory] [ElemTheory] [Crown.Theory] [Score.Theory] [Lucid.LucidTheory]
    {o : Orbit} {g : K → Cloth K} {P} {u : User (o.ordinary.agency P)}
    (h : Visa u) (make : G.Office.single o.issue 0 0 = o.issue.make)
    (wear : o.Wears P g)
    (spin : ∀ n ∈ o.ordinary.grades, Spun (o.initial g) o.ordinary n) :
    o.Calm P Set.univ
      (fun v => o.call.E o.Λ (o.y.ledger v) (o.z.ledger v) 0 (g v))
      (fun v => o.call.H o.Λ (o.y.ledger v) (o.z.ledger v) 0 (g v)) := by
  let r := o.initial g
  let s := o.ordinary.stamps
  have c : o.Calm P Set.univ
      (∑ n ∈ MI.cap o.m.y.depth, r.E s n)
      (∑ n ∈ MI.cap o.m.y.depth, r.H s n) := by
    refine .sum (h.weather.bank.stable le_rfl) _ fun n hn => ?_
    exact h.calm rfl (wear.initial h.weather)
      (MI.mem_cap.mp hn) (spin n (MI.mem_cap.mp hn))
  convert c using 1 <;> funext v x
  · simp only [Call.E, screenBlank o g make, reply, Series.eval, Finset.sum_apply]
    rfl
  · simp only [Call.H, screenBlank o g make, reply, Series.eval, Finset.sum_apply]
    rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Orbit
