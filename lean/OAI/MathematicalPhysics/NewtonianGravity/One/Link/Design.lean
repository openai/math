module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Price
public import OAI.MathematicalPhysics.NewtonianGravity.One.Border
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.MeasureTheory.Measure.Real

/-!
# Design and measure theory of links

First define links from ellipsoids and bookings. Set proof obligations
`Ready` to be verified geometrically in later files.

Then prove the per-query specification `At` assuming these tests,
by a flux change of variables and price estimates.

## Matched links: design

Definitions of the tracks. Use a mesh of attainable windings and the
compact-ellipsoid variant of Paper I §§L, ZD. The mesh pitch is large
enough that reading a straight split velocity, with error of order
inverse L (up to moderate factors), resolves the mesh point.

The key formula here is for the aperture in the two-dimensional middle label.
For the assembled links see `route`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

variable {P : Problem}

/-! ### Letters for spaces

Mnemonic here and in later files: G group, X shape, B spin, C seat, K key, H source.
-/

abbrev G (P : Problem) := Gr P.D.d
abbrev X (P : Problem) := Shape P.D.p P.D.d
abbrev B (P : Problem) := Spinor P.D.d
abbrev C (P : Problem) := Seat P.D.p P.D.d
abbrev K (P : Problem) := Key P.D.d
abbrev H (P : Problem) := FIR.Source (ShapeIx P.D.p P.D.d) (2 * P.period)

/-! ### Ellipsoids -/

variable (q : P.Query)

def departure : Ell (H P) (X P) :=
  FIR.source (2 * P.period)
    (fun k => Query.M ⟨q.x, k⟩)
    (fun k => Query.w ⟨q.x, k⟩) q.i

def ell : Side → Ell (H P) (X P)
  | .future => departure q
  | .past => ⟨q.M ∘L (departure q).map⟩

/-! ### Nodes -/

def stride : ℕ := 2 ^ ⌊P.W * q.n⌋₊

/-- Half-count for joins at the given mesh node. -/
def laps (j : ℤ) := j.toNat * stride q

/-- Mesh pitch in total winding units. -/
def pitch := (2 : ℝ) * stride q / q.L

/-- Pitch in quotient control units. -/
def spacing (g : G P) := pitch q / g.zeta

/-- Quotient control; when booking we guarantee the node positive
so the lap count does represent this control. -/
def control (j : ℤ) (c : C P) := mesh q.ω (spacing q c.gr) j

def gapPair (j : ℤ) (c : C P) := (c.xi, control q j c)

/-! ### Offering a booking -/

/-- Bridge assuming panel choices stable near this group. -/
def spanAt (c : C P) := q.booking c.gr.zeta

def terminal (s : Side) (c : C P) := (spanAt q c).terminal s c
def ticket (s : Side) (c : C P) := (spanAt q c).ticket s
def star (s : Side) (c : C P) := (spanAt q c).star s c

def chart (s : Side) (j : ℤ) (c : C P) : K P → P.D.Z :=
  (spanAt q c).z s (laps q j) c

def D (s : Side) (j : ℤ) (c : C P) :=
  (spanAt q c).D s (laps q j) c

def port (s : Side) (j : ℤ) (x : Booking P.D) :=
  (spanAt q x.1).port s (laps q j) x

/-- Flip to the arrival booking of a departure booking. -/
def flip (j : ℤ) (x : Booking P.D) :=
  (spanAt q x.1).flip .future (laps q j) x

/-- Arrival of a departure booking. -/
def dock (j : ℤ) (x : Booking P.D) :=
  (spanAt q x.1).port .past (laps q j) (flip q j x)

/-- Flight price (density) at pier in booking parameters. -/
def fee (s : Side) (j : ℤ) (x : Booking P.D) :=
  D q s j x.1 x.2 * (q.pier s).density x.1

/-! ### Widths -/

def spin (s : Side) := (q.pier s).t
def spinVol (s : Side) := power (B P) (spin q s)

def weight (P : Problem) : G P → ℝ := Gr.weight P.D.p

/-- Reset-price (density) in port coordinates. Invariance refers to computing
after moving to a representative, where we need no measurement of the actual
rotation or similarity scale. See Input on the role of `weight`. -/
def ask (c : C P) := q.density c / weight P c.gr

/-- Budget of virtual volume for aperture dilations; independent of node.
Computed in invariant quantities. Across the processor the ratio of these
budgets accounts for a change of scale in the node latitude. -/
def budgetZ (s : Side) (c : C P) :=
  spacing q c.gr / (ask (q.pier s) c * spinVol q s * (ell q s).factor)

/-- Aperture in the two-dimensional middle label. This width balances to high
accuracy at either end of an edge; the ellipsoid-factor ratio pays
for the Jacobian of flipping the booking. -/
def cap (s : Side) (j : ℤ) (c : C P) :=
  Real.sqrt (budgetZ q s c / (D q s j c 0 * spinVol q s.flip))

def plan : Plan (G P) (X P) (B P) (ℝ × ℝ) (H P) where
  s := ell q .future
  χ := spacing q
  ω := q.ω
  t := spin q .future
  t' := spin q .past
  b := cap q .future

/-! ### Programs of bookings -/

def Admits (p : Layer) (j : ℤ) (c : C P) : Prop :=
  (plan q).Admits (zone q p) (radius q p) j c

/-- Our actual restrictions in booking parameters, at this node. See `page_iff`. -/
def page (p : Layer) (j : ℤ) : Set (Booking P.D) :=
  (plan q).body (zone q p) (radius q p) j

/-- Link (or its core) on the processor section at departure. -/
def track (p : Layer) : Set (Tile P.D) :=
  ⋃ j, port q .future j '' page q p j

/-- (Node, key) of a booking giving this point, when one exists;
`Ready` will guarantee uniqueness. -/
def label (x : Tile P.D) : ℤ × K P :=
  select fun t =>
    (x.1, t.2) ∈ page q .track t.1 ∧ port q .future t.1 (x.1, t.2) = x

def node (x : Tile P.D) := (label q x).1

def paper (x : Tile P.D) : Booking P.D :=
  (x.1, (label q x).2)

def arrival (x : Tile P.D) :=
  dock q (node q x) (paper q x)

/-! ### Mass targets -/

def scaleMass (P : Problem) :=
  multiplier (X P) (B P) (ℝ × ℝ)

def target (P : Problem) (S : Set (G P)) :=
  scaleMass P 1 1 1 * (Gr.pool (weight P)).real S

/-- Candidate for the linkage. -/
def route (P : Problem) : Linkage P where
  track q := track q .track
  core q := track q .core
  arrive := arrival
  count q x := laps q (node q x)
  key q x := (label q x).2
  mass := target P univ
  pad δ := target P (Gr.window _ δ)

/-! ### Local proof obligations

We break these out, so that the geometric estimates and
the measure theory can be handled separately. -/

/-- Exact payment on the two projections of a booking, and
price accuracy for the mass calculation. -/
structure Waybill (j : ℤ) (x : Booking P.D) : Prop where
  src : Linkage.Secure q (port q .future j x)
  dst : Linkage.Secure q.next (dock q j x)
  travel : Travel q x.1.gr (flip q j x).1.gr
  port_smooth : ContDiffAt ℝ 1 (port q .future j) x
  dock_smooth : ContDiffAt ℝ 1 (dock q j) x
  fee_cont : ContinuousAt (fee q .future j) x
  fee_pos : 0 < fee q .future j x
  send : jac (fderiv ℝ (port q .future j) x) * q.density x.1 = fee q .future j x
  receive : jac (fderiv ℝ (dock q j) x) * q.next.density (flip q j x).1 =
    fee q .future j x
  cost :
    let base := weight P x.1.gr * spacing q x.1.gr
    |fee q .future j x * (plan q).unit j x.1 - base| ≤ coin q * base

structure CapOK (j : ℤ) (c : C P) : Prop where
  pos : 0 < cap q .future j c
  continuous : ContinuousAt (cap q .future j) c

/-- Per-query tests (to hold eventually). -/
structure Ready : Prop where
  border : Border q
  fits ⦃g⦄ : g ∈ harbor q →
    ∀ z : ℝ, |z| ≤ spacing q g → (ell q .future).gauge (0, z) ≤ coin q
  base ⦃j c⦄ : Admits q .track j c → CapOK q j c
  bill ⦃j x⦄ : x ∈ page q .track j → Waybill q j x
  unique ⦃j x k y⦄ : x ∈ page q .track j → y ∈ page q .track k →
    (port q .future j x = port q .future k y ∨ dock q j x = dock q k y) →
    j = k ∧ x = y

/-! ### Some elementary properties -/

theorem plant (x) :
    (ell q .future).map (FIR.plant (2 * P.period) q.i x) = q.w • x :=
  FIR.source_plant _ (fun k => Query.M ⟨q.x, k⟩)
    (fun k => Query.w ⟨q.x, k⟩) _ _

theorem surj : Function.Surjective (ell q .future).map :=
  fun x => ⟨FIR.plant _ q.i (q.w⁻¹ • x),
    (plant ..).trans (smul_inv_smul₀ q.w_pos.ne' _)⟩

theorem stride_pos : 0 < stride q := pow_pos (by decide) _

theorem pitch_pos : 0 < pitch q :=
  div_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (stride_pos q))) q.L_pos

theorem spin_pos (s : Side) : 0 < spin q s := (q.pier s).t_pos

variable {q} {p : Layer} {j k : ℤ} {g : G P} {c : C P} {x : Booking P.D}

theorem zeta_pos (hg : g ∈ harbor q) : 0 < g.zeta :=
  one_half_pos.trans_le (Gr.rim_box (harbor_rim hg)).2.2.1

theorem spacing_pos (hg : g ∈ harbor q) : 0 < spacing q g :=
  div_pos (pitch_pos q) (zeta_pos hg)

theorem control_cont (hc : c.gr ∈ harbor q) : ContinuousAt (control q j) c :=
  continuousAt_const.add (continuousAt_const.mul
    (continuousAt_const.div continuousAt_id.fst.fst.snd.snd (zeta_pos hc).ne'))

/-- Ellipsoid gauge at node. -/
def level (q : P.Query) (s : Side) (j : ℤ) (c : C P) :=
  (ell q s).gauge (gapPair q j c)

theorem level_cont (s : Side) (hc : c.gr ∈ harbor q) :
    ContinuousAt (level q s j) c :=
  (ell q s).continuous_gauge.continuousAt.comp
    (continuousAt_id.fst.snd.prodMk (control_cont hc))

theorem admits_iff : Admits q p j c ↔
    c.gr ∈ zone q p ∧ level q .future j c < radius q p ∧
    ‖c.beta‖ < radius q p * spin q .future := Iff.rfl

theorem page_iff : x ∈ page q p j ↔
    Admits q p j x.1 ∧
    ‖x.2.1‖ < radius q p * spin q .past ∧
    ‖x.2.2‖ < radius q p * cap q .future j x.1 := Iff.rfl

theorem Admits.track (h : Admits q p j c) (b : Border q) : Admits q .track j c :=
  ⟨b.track h.1, h.2.1.trans_le b.radius_order, h.2.2.trans_le
    (mul_le_mul_of_nonneg_right b.radius_order (spin_pos q .future).le)⟩

theorem Border.page (b : Border q) : page q p j ⊆ page q .track j := by
  intro x hx
  rw [page_iff] at hx ⊢
  exact ⟨hx.1.track b, hx.2.1.trans_le
    (mul_le_mul_of_nonneg_right b.radius_order (spin_pos q .past).le),
    hx.2.2.trans_le (mul_le_mul_of_nonneg_right b.radius_order (Real.sqrt_nonneg _))⟩

theorem enlarge (b : Border q) : track q p ⊆ track q .track :=
  iUnion_mono fun _ => image_mono b.page

theorem label_spec {y : Tile P.D} (h : y ∈ track q .track) :
    paper q y ∈ page q .track (node q y) ∧
    port q .future (node q y) (paper q y) = y := by
  let pred (t : ℤ × K P) :=
    (y.1, t.2) ∈ page q .track t.1 ∧ port q .future t.1 (y.1, t.2) = y
  change pred (select pred)
  apply select_spec
  obtain ⟨j, x, hx, hxy⟩ := mem_iUnion.mp h
  exact ⟨(j, x.2), by dsimp only [pred]; rw [← hxy]; exact ⟨hx, rfl⟩⟩

theorem Admits.eventually (h : Admits q p j c) (b : Border q) :
    ∀ᶠ c' in nhds c, Admits q p j c' := by
  simp_rw [admits_iff] at h ⊢
  have hg : ∀ᶠ c' in nhds c, c'.gr ∈ zone q p :=
    continuousAt_id.fst.fst ((zone_open _ _).mem_nhds h.1)
  exact hg.and (((level_cont _ (b.sub h.1)).eventually_lt continuousAt_const h.2.1).and
    (continuousAt_id.snd.norm.eventually_lt continuousAt_const h.2.2))

namespace Ready
variable (h : Ready q)
include h

theorem cap_ok (hc : Admits q p j c) : CapOK q j c :=
  h.base (hc.track h.border)

theorem page_open : IsOpen (page q p j) := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  change ∀ᶠ x' in nhds x, x' ∈ page q p j
  simp_rw [page_iff] at hx ⊢
  have hadm : ∀ᶠ x' in nhds x, Admits q p j x'.1 :=
    (continuousAt_fst.tendsto.eventually (hx.1.eventually h.border))
  exact hadm.and ((continuousAt_id.snd.fst.norm.eventually_lt continuousAt_const hx.2.1).and
    (continuousAt_id.snd.snd.norm.eventually_lt
      (continuousAt_const.mul ((h.cap_ok hx.1).continuous.comp continuousAt_fst)) hx.2.2))

theorem page_meas : MeasurableSet (page q p j) := h.page_open.measurableSet

theorem waybill (hx : x ∈ page q p j) : Waybill q j x :=
  h.bill (h.border.page hx)

theorem readback (hx : x ∈ page q p j) :
    node q (port q .future j x) = j ∧ paper q (port q .future j x) = x := by
  have ht := h.border.page hx
  obtain ⟨h', eq⟩ := label_spec (mem_iUnion.mpr ⟨j, x, ht, rfl⟩)
  exact h.unique h' ht (Or.inl eq)

theorem entered {y : Tile P.D} (hy : y ∈ track q p) :
    paper q y ∈ page q p (node q y) := by
  obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp hy
  obtain ⟨e, f⟩ := h.readback hx
  rwa [e, f]

theorem delivers (hx : x ∈ page q p j) :
    arrival q (port q .future j x) = dock q j x := by
  obtain ⟨e, f⟩ := h.readback hx
  rw [arrival, e, f]

end Ready
end OAI.MathematicalPhysics.NewtonianGravity.One.Link

/-!
## Assembling local link properties

From the per-booking tests (`Ready`), assemble both track and core.
Prove exact transport on track and group marginal estimates. All this
without having to include gates in the definition of the tracks.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link
open Problem Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

variable {P : Problem}

open ENNReal (ofReal)

/-! ### Exact passage -/

private theorem viaJac {E F : Type} [FastBox E] [FastBox F]
    [FastVolume E] [FastVolume F]
    {s : Set E} {g : E → F} {u : E → ℝ} {v : F → ℝ}
    (hs : MeasurableSet s) (hi : InjOn g s)
    (hu : ∀ x ∈ s, 0 < u x) (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x)
    (eq : ∀ x ∈ s, jac (fderiv ℝ g x) * v (g x) = u x) :
    Carries (volume.withDensity (fun x => ofReal (u x)))
      (volume.withDensity (fun y => ofReal (v y))) g s := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact Carries.empty
  have hp : 0 < jac (fderiv ℝ g x) :=
    lt_of_le_of_ne (jac_nonneg _) (fun hz => (hu x hx).ne (by rw [← eq x hx, ← hz, zero_mul]))
  refine ((piecewiseCarries_of_contDiffAt (jac_finrank hp).le hs hg).carries hi).withDensity_mul
    ((continuousOn_jac hg).domRestrict.measurable.ennreal_ofReal)
    (fun _ _ => ENNReal.ofReal_lt_top) (fun y hy => ?_)
  rw [← ENNReal.ofReal_mul (jac_nonneg _), eq y hy]

def postage (q : P.Query) (j : ℤ) : Measure (Booking P.D) :=
  volume.withDensity fun x => ofReal (fee q .future j x)

variable {q : P.Query} {p : Layer} {j : ℤ} {x : Tile P.D}

namespace Ready

variable (h : Ready q)
include h

theorem emit :
    Carries (postage q j) q.flux (port q .future j) (page q p j) := by
  refine viaJac (v := fun x : Tile P.D => q.density x.1) h.page_meas ?_
    (fun _ hx => (h.waybill hx).fee_pos)
    (fun _ hx => (h.waybill hx).port_smooth)
    (fun _ hx => (h.waybill hx).send)
  exact fun _ hx _ hy eq => (h.unique (h.border.page hx) (h.border.page hy) (Or.inl eq)).2

theorem receive :
    Carries (postage q j) q.next.flux (dock q j) (page q p j) := by
  refine viaJac (v := fun x : Tile P.D => q.next.density x.1) h.page_meas ?_
    (fun _ hx => (h.waybill hx).fee_pos)
    (fun _ hx => (h.waybill hx).dock_smooth)
    (fun _ hx => (h.waybill hx).receive)
  exact fun _ hx _ hy eq => (h.unique (h.border.page hx) (h.border.page hy) (Or.inr eq)).2

theorem track_meas : MeasurableSet (track q p) :=
  .iUnion fun _ => h.emit.measurableSet_image

theorem separated :
    Pairwise (Function.onFun Disjoint (fun j => port q .future j '' page q p j)) :=
  fun _ _ ne => Set.disjoint_left.mpr (by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, eq⟩
    exact ne (h.unique (h.border.page hx) (h.border.page hy) (Or.inl eq.symm)).1)

theorem carries :
    Carries q.flux q.next.flux (arrival q) (track q p) := by
  apply Carries.iUnion
  · intro j
    have hl : LeftInvOn (paper q) (port q .future j) (page q p j) :=
      fun _ hx => (h.readback hx).2
    refine (h.receive.comp (h.emit.symm hl) (hl.mapsTo Subset.rfl)).congr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, hl hx, h.delivers hx]
  · intro _ hx' _ hy' eq
    obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.mp hx'
    obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.mp hy'
    rw [h.delivers hx, h.delivers hy] at eq
    obtain ⟨rfl, rfl⟩ := h.unique (h.border.page hx) (h.border.page hy) (Or.inr eq)
    rfl

theorem passage (hx : x ∈ track q .track) : (route P).Passage q x := by
  have f := h.waybill (h.entered hx)
  have e := (label_spec hx).2
  have panel : (spanAt q x.1).p .past = (spanAt q (arrival q x).1).p .past :=
    congrArg (fun b => b.p .past) f.travel.booking.symm
  exact ⟨e ▸ f.src, f.dst, e, rfl, panel, f.travel.delay, f.travel.dye⟩

theorem guard (hx : x ∈ track q .core) :
    q.next.gap ≤ |x.score - q.x.q q.next.i.toNat| :=
  h.border.quota (h.entered hx).1.1

end Ready

/-! ### Charge of the group marginal -/

def gate (P : Problem) (S : Set (G P)) : Set (Tile P.D) :=
  {x | x.1.gr ∈ S}

def cash (q : P.Query) (p : Layer) (S : Set (G P)) :=
  q.flux (track q p ∩ gate P S)

def seats (q : P.Query) (p : Layer) (S : Set (G P)) (j : ℤ) : Set (Booking P.D) :=
  (plan q).body (S ∩ zone q p) (radius q p) j

variable {S : Set (G P)}

private theorem seats_eq :
    seats q p S j = page q p j ∩ port q .future j ⁻¹' gate P S :=
  Set.ext fun _ =>
    ⟨fun ⟨⟨⟨m, a⟩, b⟩, c⟩ => ⟨⟨⟨a, b⟩, c⟩, m⟩,
     fun ⟨⟨⟨a, b⟩, c⟩, m⟩ => ⟨⟨⟨m, a⟩, b⟩, c⟩⟩

private theorem seats_sub : seats q p S j ⊆ page q p j := by
  rw [seats_eq]; exact inter_subset_left

private theorem gate_meas (hs : MeasurableSet S) : MeasurableSet (gate P S) :=
  hs.preimage measurable_fst.fst.fst

namespace Ready

variable (h : Ready q)
include h

theorem seats_meas (hs : MeasurableSet S) : MeasurableSet (seats q p S j) := by
  rw [seats_eq]
  exact h.emit.measurableSet_preimage (gate_meas hs)

theorem fee_meas (hs : MeasurableSet S) :
    Measurable ((seats q p S j).indicator (fun x => ofReal (fee q .future j x))) := by
  classical
  have hc : ContinuousOn (fun x => ofReal (fee q .future j x)) (seats q p S j) :=
    fun _ hx => (ENNReal.continuous_ofReal.continuousAt.comp
      (h.waybill (seats_sub hx)).fee_cont).continuousWithinAt
  exact hc.measurable_piecewise continuousOn_const (h.seats_meas hs)

theorem cash_formula (hs : MeasurableSet S) :
    cash q p S = ∑' j, ∫⁻ x in seats q p S j, ofReal (fee q .future j x) := by
  rw [cash, track, iUnion_inter, measure_iUnion _
    (fun _ => h.emit.measurableSet_image.inter (gate_meas hs))]
  · refine tsum_congr fun j => ?_
    rw [← h.emit.measure_preimage, ← seats_eq, postage, withDensity_apply _ (h.seats_meas hs)]
  · intro i j ne
    exact (h.separated ne).mono inter_subset_left inter_subset_left

end Ready

namespace Bound

/-- Radius adjustment (mesh); `r` amount trimmed. -/
def adj : Bound → ℝ → ℝ
  | .upper, _ => 1
  | .lower, r => 1 - 2*r

/-- Price adjustment. -/
def boost : Bound → ℝ → ℝ
  | .upper, r => 1 + r
  | .lower, r => 1 - r

theorem adj_pos (d : Bound) {r : ℝ} (h : r ∈ Ioo 0 Gr.width) :
    0 < d.adj r := by
  have : r < 1/1000 := h.2
  cases d
  · exact zero_lt_one
  · simp only [adj]
    est [this]

theorem boost_pos (d : Bound) {r : ℝ} (h : r ∈ Ioo 0 Gr.width) :
    0 < d.boost r := by
  have : r < 1/1000 := h.2
  cases d
  · exact add_pos zero_lt_one h.1
  · simp only [boost]
    est [this]

theorem pay (d : Bound) {r x y : ℝ} (h : |x - y| ≤ r*y) :
    d.rel x (d.boost r * y) := by
  cases d <;> simp only [rel, boost] <;> est [h]

theorem margin_adj (d : Bound) (r : ℝ) :
    d.margin (1-r) (d.adj r) = r := by
  cases d <;> simp only [margin, adj] <;> est

end Bound

variable (f : Gr.Fair (weight P))
include f

theorem Ready.pricing (h : Ready q) (d : Bound) :
    (plan q).Pricing d (S ∩ zone q p) (radius q p) (d.adj (trim q p))
      (d.boost (trim q p)) (weight P) (fee q .future) where
  surj := surj q
  radius := (h.border.radius_range p).1
  adjusted := d.adj_pos (h.border.trim_range p)
  t := spin_pos q .future
  t' := spin_pos q .past
  spacing _ hg := spacing_pos (h.border.sub hg.2)
  weight _ hg := (f.pos (harbor_rim (h.border.sub hg.2))).le
  fit g hg z hz := by
    rw [radius, Bound.margin_adj]
    exact (h.fits (h.border.sub hg.2) z hz).trans (h.border.fund p)
  b j c hc := by
    have ha : Admits q p j c := ⟨hc.1.2, hc.2⟩
    exact (h.cap_ok ha).pos
  balance j x hx := by
    have ha : x ∈ page q p j := seats_sub hx
    have hg := h.border.sub ha.1.1
    rw [mul_assoc]
    exact d.pay ((h.waybill ha).cost.trans (mul_le_mul_of_nonneg_right
      (h.border.fund p) (mul_nonneg (f.pos (harbor_rim hg)).le (spacing_pos hg).le)))

omit f

def amount (P : Problem) (d : Bound) (r : ℝ) :=
  scaleMass P (1-r) (d.adj r) (d.boost r)

private theorem scaleMass_pos (P : Problem) {r r' e : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (he : 0 < e) : 0 < scaleMass P r r' e := by
  exact mul_pos (mul_pos (mul_pos he (mul_pos (ballMass_pos _ hr)
    (ballMass_pos _ hr))) (ballMass_pos _ hr))
      (mul_pos (power_pos _ hr') Ell.modelMass_pos)

private theorem scaleMass_one (P : Problem) : 0 < scaleMass P 1 1 1 :=
  scaleMass_pos P zero_lt_one zero_lt_one zero_lt_one

private theorem amount_nonneg (h : Border q) (d : Bound) :
    0 ≤ amount P d (trim q p) :=
  (scaleMass_pos P (h.radius_range p).1 (d.adj_pos (h.trim_range p))
    (d.boost_pos (h.trim_range p))).le

include f

theorem Ready.sandwich (h : Ready q) (d : Bound) (hs : MeasurableSet S) :
    d.rel (cash q p S) (ofReal (amount P d (trim q p)) *
      Gr.pool (weight P) (S ∩ zone q p)) := by
  have hU := hs.inter (zone_open q p).measurableSet
  have sub : S ∩ zone q p ⊆ Gr.patch _ := fun _ hg => harbor_patch (h.border.sub hg.2)
  rw [h.cash_formula hs, Gr.pool_apply _ hU, inter_eq_self_of_subset_left sub]
  exact Plan.pricing (h.pricing f d) hU (fun _ => h.seats_meas hs) (fun _ => h.fee_meas hs)

theorem Ready.cash_fin (h : Ready q) (hs : MeasurableSet S) : cash q p S ≠ ∞ := by
  have := f.finite
  exact (lt_of_le_of_lt (h.sandwich f .upper hs)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne

theorem Ready.sandwich_real (h : Ready q) (d : Bound) (hs : MeasurableSet S) :
    d.rel (cash q p S).toReal (amount P d (trim q p) *
      (Gr.pool (weight P)).real (S ∩ zone q p)) := by
  have := f.finite
  rw [measureReal_def, ← ENNReal.toReal_ofReal (amount_nonneg h.border d),
    ← ENNReal.toReal_mul]
  cases d
  · exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (h.sandwich f .upper hs)
  · exact ENNReal.toReal_mono (h.cash_fin f hs) (h.sandwich f .lower hs)

omit f

/-! ### Shrinking costs -/

private theorem amount_close (P : Problem) (d : Bound) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioo 0 Gr.width,
      |amount P d r - scaleMass P 1 1 1| ≤ C*r := by
  have hadj : ContDiff ℝ 1 d.adj := by
    cases d
    · exact contDiff_const
    · exact contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hboost : ContDiff ℝ 1 d.boost := by
    cases d
    · exact contDiff_const.add contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hball (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] :
      ContDiff ℝ 1 (fun r : ℝ => ballMass E (1-r)) :=
    ((contDiff_const.sub contDiff_id).pow _).mul contDiff_const
  rw [← show amount P d 0 = scaleMass P 1 1 1 by cases d <;>
    simp [amount, Bound.adj, Bound.boost]]
  exact Gr.bound_trim (((hboost.mul ((hball _).mul (hball _))).mul (hball _)).mul
    ((hadj.pow _).mul contDiff_const))

private theorem combine {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {S Z : Set α} {a M C₁ C₂ r x : ℝ}
    (hs : MeasurableSet (S ∩ Z))
    (hm : 0 ≤ M)
    (hd : |a-M| ≤ C₁*r)
    (hloss : μ.real Zᶜ ≤ C₂*r*x) (hx : 1 ≤ x) :
    |a * μ.real (S ∩ Z) - M * μ.real S| ≤ (C₁ * μ.real univ + M * C₂)*r*x := by
  have sub : S \ (S ∩ Z) ⊆ Zᶜ := fun _ h hz => h.2 ⟨h.1, hz⟩
  have hs' : |μ.real (S ∩ Z) - μ.real S| ≤ C₂*r*x := by
    rw [abs_sub_comm, ← measureReal_sdiff inter_subset_left hs (measure_ne_top _ _),
      abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono sub (measure_ne_top _ _)).trans hloss
  rw [add_mul, add_mul]
  refine (abs_sub_le _ (M * μ.real (S ∩ Z)) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul, mul_right_comm C₁, mul_assoc]
    refine norm_mul_le_of_le (a₁ := a-M) hd ?_
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans
      (le_mul_of_one_le_right measureReal_nonneg hx)
  · rw [← mul_sub, abs_mul, abs_of_nonneg hm, mul_assoc M, mul_assoc M]
    exact mul_le_mul_of_nonneg_left hs' hm

variable (hs : P.ScreenOK)
include f hs

private theorem limit (p : Layer) (d : Bound) :
    ∀ᶠ q in P.queries, ∀ S : Set (G P), MeasurableSet S →
      |amount P d (trim q p) * (Gr.pool (weight P)).real (S ∩ zone q p) -
        target P S| ≤ q.priceError / 2 := by
  have := f.finite
  obtain ⟨c, _, hc⟩ := amount_close P d
  obtain ⟨c', _, hc'⟩ := f.loss
  filter_upwards [borders, cuts_cost hs p
    (c * (Gr.pool (weight P)).real univ + scaleMass P 1 1 1 * c')] with q b e S h
  exact (combine (h.inter (zone_open q p).measurableSet) (scaleMass_one _).le
    (hc _ (b.trim_range p)) (hc' _ _ (b.trim_range p))
    (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans e

/-- Group marginal approximation for the indicated layer. -/
def Law (q : P.Query) (p : Layer) : Prop :=
  ∀ S : Set (G P), MeasurableSet S →
    |(cash q p S).toReal - target P S| ≤ q.priceError / 2

theorem laws (p : Layer) :
    ∀ᶠ q in P.queries, Ready q → Law q p := by
  filter_upwards [limit f hs p .lower, limit f hs p .upper] with q l u h S hS
  exact abs_le.mpr
    ⟨(abs_le.mp (l S hS)).1.trans (sub_le_sub_right (h.sandwich_real f .lower hS) _),
      (sub_le_sub_right (h.sandwich_real f .upper hS) _).trans (abs_le.mp (u S hS)).2⟩

omit f hs

private theorem cash_univ (q : P.Query) (p : Layer) :
    cash q p univ = q.flux (track q p) := by
  rw [cash, show gate P univ = univ from rfl, inter_univ]

private theorem Law.total (h : Law q p) :
    |q.flux.real (track q p) - (route P).mass| ≤ q.priceError / 2 := by
  rw [measureReal_def, ← cash_univ]
  exact h univ MeasurableSet.univ

private theorem halve (q : P.Query) : q.priceError / 2 ≤ q.priceError :=
  half_le_self (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))

include f

theorem mass_pos : 0 < (route P).mass :=
  mul_pos (scaleMass_one _) f.pos_univ

theorem pad_pos {δ : ℝ} (hδ : 0 < δ) : 0 < (route P).pad δ :=
  mul_pos (scaleMass_one _) (f.pos_window hδ)

theorem Ready.track_fin (h : Ready q) : q.flux (track q p) ≠ ∞ := by
  rw [← cash_univ]
  exact h.cash_fin f MeasurableSet.univ

private theorem Ready.loss (h : Ready q) (ht : Law q .track) (hc : Law q .core) :
    q.flux.real (track q .track \ track q .core) ≤ q.priceError := by
  rw [measureReal_sdiff (enlarge h.border) h.track_meas (h.track_fin f)]
  est [ht.total, hc.total]

theorem Ready.per_query (h : Ready q) (ht : Law q .track) (hc : Law q .core) :
    (route P).At q where
  track := h.track_meas
  core := h.track_meas
  sub := enlarge h.border
  carries := h.carries
  finite := h.track_fin f
  loss := h.loss f ht hc
  law {S} hm hs := by
    change |(cash q _ (Gr.dye ⁻¹' S)).toReal - target P univ * volume.real S| ≤ _
    have hl := ht (Gr.dye ⁻¹' S) (hm.preimage Gr.continuous_dye.measurable)
    unfold target at hl ⊢
    rw [f.dye_marginal hm hs, ← mul_assoc] at hl
    exact hl.trans (halve _)
  window {δ} _ := by
    change target P _ - _ ≤ (cash q .track (Gr.window _ δ)).toReal
    est [ht _ (Gr.measurableSet_window δ), halve q]
  passage {_} := h.passage
  guard {_} := h.guard

include hs

/-- Local part of the linkage theorem. -/
theorem per_query : ∀ᶠ q in P.queries, Ready q → (route P).At q :=
  ((laws f hs .track).and (laws f hs .core)).mono fun _ h hq =>
    hq.per_query f (h.1 hq) (h.2 hq)

end OAI.MathematicalPhysics.NewtonianGravity.One.Link
