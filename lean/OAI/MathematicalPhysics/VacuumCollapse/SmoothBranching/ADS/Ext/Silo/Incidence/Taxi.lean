module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Incidence.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorRSiloIncidenceFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Dispatch and incidence repair

Proof of `Incidence.Theory` (cf. ADS).

Given a launch at a hazy direction, we can actually follow
the interpolated graph's ray until the release window in the
waste. Indeed:

* in the moving frame the RHS differs little from the nominal
  one; its Jacobian is limited;
* hence the ode has a soft tube containing the launch point;
* not only can we go forward, we can perturb parameters and endpoint
  and come back, with good holomorphic width.

This implements stability directly for the spatial shell flow.

We continue with an inhomogeneous transport
construction and its application to incidence repair;
cf. ADS. We integrate the transported values
over possible travel times. Through a collar of any point off
the waste there is no release, so the integral has **exactly**
the required derivative along the characteristic. The optical
plate homotopy then does the rest.

One technical point addressed en route: why do the values have
raw lifts, given that even existence of a travel path may be a
subtle condition? We glue. The issue is to separate the nonzero
values from points with no path here. We do a compact search over
launch candidates and use the stability of the return flight if
we detect any near miss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Incidence

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section
section
open scoped KArith

open ZoomCalc Plate Set Filter
open ZoomCalc.Cart (size)
variable [Zoom]

abbrev Point := Pt K
/-- Parameters: plate parameter, homotopy parameter, travel time. -/
abbrev Par := K × K × K
/-- With a phase space point. -/
abbrev Ticket := Par × Point

/-- Input to repair. -/
structure Request where
  b : ℝ
  w : ℝ
  p : ℝ
  N : Family K
  π : Plan
  P : Suite K
  D : Family K
  perm : Permit b N π
  le : b ≤ w
  gap : 10^9 * w ≤ p
  nom : Joint w N
  works : Works w P
  fit : ∀ v z, z ∈ band → z ∈ π.route v →
    Price (10^8 * w) ((P v).target z - N v z)
  joint : Joint w D
  paid : ∀ v, Paid p (D v)
  hazy : ∀ v z, z ∈ band → D v z ≠ 0 → 1/1000 ≤ π.haze v z

/-- Local prerequisites for the repair proof. -/
class Tools : Prop where
  plate : Plate.Theory
  solve : SolveTheory
  generic : GenericTheory
  integration : IntegrationTheory
  transfer : TransferTheory
  filter : FilterTheory
  arc : ArcTheory
  elem : ElemTheory

namespace Request
variable (r : Request)

theorem pos : 0 < r.w := r.perm.pos.trans_le r.le

/-- Spatial graph homotopy. -/
def H (v s : K) (z : Point) := (r.P v).target z + s * r.D v z

attribute [local instance] Tools.plate Tools.solve Tools.generic Tools.integration
  Tools.transfer Tools.filter Tools.arc Tools.elem

/-- Time and homotopy parameters in their economic ranges. -/
def box : Set Par := {a | Price 0 a.2.1 ∧ Price (-r.w) a.2.2}

def tube : Set Ticket := r.box ×ˢ band

variable {a a' : Par} {z y : Point}

theorem box_disc (ha : a ∈ r.box) : disc r.w a ⊆ r.box := by
  intro a' h
  replace h := (mem_disc.mp h).snd
  constructor
  · simpa using (h.fst.price.mono r.pos.le).add ha.1
  · simpa using (h.snd.price.mono (by karith [r.pos] : -r.w ≤ r.w)).add ha.2

theorem tube_disc {x : Ticket} (hx : x ∈ r.tube) : disc r.w x ⊆ r.tube := by
  rw [disc_prod]
  exact prod_mono (r.box_disc hx.1) (disc_subset_band hx.2 r.pos.le)

abbrev FnPar := Par → Fn K

structure Surface (g : FnPar) : Prop where
  hol : ∀ x ∈ r.tube, Hol (Function.uncurry g) (disc r.w x)
  lifts : LiftsOn (Function.uncurry g) r.tube
  paid : ∀ x ∈ r.tube, Price (-r.w) (g x.1 x.2)

def actual : FnPar := fun a => r.H a.1 a.2.1
def reference : FnPar := fun a => r.N a.1

theorem surface_joint {F : Family K} (h : Joint r.w F) :
    r.Surface (fun a => F a.1) where
  hol x hx :=
    (h.hol (x.1.1,x.2) hx.2).comp (Hol.id.fst.fst.pair Hol.id.snd)
      (fun _ hy => (mem_disc.mp hy).fst.fst.pair (mem_disc.mp hy).snd)
  lifts := h.lifts.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hx => hx.2)
  paid _ hx := h.paid _ _ hx.2

theorem surface_ref : r.Surface r.reference := r.surface_joint r.nom

theorem surface [Tools] : r.Surface r.actual :=
  let g := r.surface_joint r.works.target
  let d := r.surface_joint r.joint
  { hol := fun x hx => (g.hol x hx).add (Hol.id.fst.snd.fst.mul (d.hol x hx))
    lifts := g.lifts.add (LiftsOn.id.fst.snd.fst.mul d.lifts)
    paid := fun x hx => (g.paid x hx).add (zero_add (-r.w) ▸ hx.1.1.mul (d.paid x hx)) }

def field (g : FnPar) (a : Par) (z : Point) := a.2.2 • charVec (g a) z
abbrev F := field r.actual
abbrev referenceField := field r.reference

private theorem unitPrice {n : ℕ} (i : Fin n) :
    Price 0 (Pi.single i (1:K) : Fin n → K) := by
  refine price_pi_iff.mpr fun j => ?_
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

namespace Surface
variable {r} {g : FnPar} (s : r.Surface g)

theorem vertical (g : FnPar) (u : Point) :
    (fun x : Ticket => difZ (g x.1) x.2 u) =
      (fun x : Ticket => difZ (Function.uncurry g) x (0,u)) := by
  funext x
  apply difZ_congr_line
  exact .of_forall fun t => by simp [Function.uncurry]

include s
theorem hol_at (ha : a ∈ r.box) (hz : z ∈ band) : Hol (g a) (disc r.w z) :=
  (s.hol (a,z) ⟨ha,hz⟩).comp ((Hol.const a).pair .id) (by
    rw [disc_prod _ (a,z)]; exact fun _ h => ⟨mem_disc_self,h⟩)

variable [Tools]

theorem hol_char (x : Ticket) (hx : x ∈ r.tube) :
    Hol (fun y : Ticket => charVec (g y.1) y.2) (disc r.w x) := by
  have d (u : Point) : Hol (fun y : Ticket => difZ (g y.1) y.2 u) (disc r.w x) := by
    rw [vertical]
    exact (s.hol x hx).hol_difZ_const (.disc ..) _
  unfold charVec
  refine .pair (hol_pi_iff.mpr fun i => ?_) (.neg (hol_pi_iff.mpr fun i => d _))
  cases i using Fin.cases with
  | zero => simpa using Hol.const (1:K)
  | succ i => simp only [Fin.cons_succ]; exact d _

theorem hol_field (x : Ticket) (hx : x ∈ r.tube) :
    Hol (Function.uncurry (field g)) (disc r.w x) :=
  Hol.id.fst.snd.snd.smul (s.hol_char x hx)

theorem hol_field_at (ha : a ∈ r.box) (hz : z ∈ band) :
    Hol (field g a) (disc r.w z) :=
  (s.hol_field (a,z) ⟨ha,hz⟩).comp (f:=fun y => (a,y)) ((Hol.const a).pair .id) (by
    rw [disc_prod _ (a,z)]; exact fun _ h => ⟨mem_disc_self,h⟩)

theorem lifts_field : LiftsOn (Function.uncurry (field g)) r.tube := by
  have d (u : Point) : LiftsOn (fun y : Ticket => difZ (g y.1) y.2 u) r.tube := by
    rw [vertical]
    have d' := s.lifts.difZ_local (fun x hx => ⟨r.tube_disc hx, s.hol x hx⟩)
    exact d'.comp (f:=fun x => (x,(0,u))) (.pair .id (.const _)) (fun _ hx => ⟨hx,trivial⟩)
  change LiftsOn (fun x => x.1.2.2 • charVec (g x.1) x.2) r.tube
  refine LiftsOn.id.fst.snd.snd.smul ?_
  unfold charVec
  refine .pair (.pi fun i => ?_) (.neg (.pi fun i => d _))
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact .const _
  | succ i => simp only [Fin.cons_succ]; exact d _

theorem price_field (x : Ticket) (hx : x ∈ r.tube) :
    Price (-3*r.w) (field g x.1 x.2) := by
  have d (u : Point) (hu : Price 0 u) :
      Price (-2*r.w) (difZ (g x.1) x.2 u) :=
    ((s.hol_at hx.1 hx.2).price_difZ_disc
      (fun y hy => s.paid (x.1,y) ⟨hx.1,disc_subset_band hx.2 r.pos.le hy⟩) mem_disc_self hu).mono
      (by karith)
  have h : Price (-2*r.w) (charVec (g x.1) x.2) := by
    refine Price.pair (price_pi_iff.mpr fun i => ?_)
      (.neg (price_pi_iff.mpr fun i => d _ ((unitPrice _).pair .zero)))
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact Price.one.mono (by karith [r.pos])
    | succ i => rw [Fin.cons_succ]; exact d _ (.pair .zero (unitPrice _))
  exact (hx.1.2.smul h).mono (by karith)

theorem vary_field (ha : a ∈ r.box) (hz : z ∈ band) (h : a' ∈ disc (1000*r.w) a) :
    Price (900*r.w) (field g a' z - field g a z) := by
  have hx : (a,z) ∈ r.tube := ⟨ha,hz⟩
  have h₁ : (a',z) ∈ disc (1000*r.w) (a,z) := by rw [disc_prod]; exact ⟨h,mem_disc_self⟩
  exact ((s.hol_field _ hx).high_sub_disc (fun u hu => s.price_field u (r.tube_disc hx hu))
    (disc_anti (by karith [r.pos]) h₁) mem_disc_self (mem_disc.mp h₁)).price.mono
    (by karith [r.pos])

end Surface

theorem fit_field [Tools] (ha : a ∈ r.box) (hz : z ∈ band)
    (hr : disc r.w z ⊆ r.π.route a.1) (h : a' ∈ disc (1000*r.w) a) :
    Price (900*r.w) (r.F a' z - r.referenceField a z) := by
  apply Price.sub_trans (r.surface.vary_field ha hz h)
  have fit (y : Point) (hy : y ∈ disc r.w z) :
      Price (10^8*r.w) (r.actual a y - r.reference a y) := by
    have by' := disc_subset_band hz r.pos.le hy
    unfold actual H reference
    rw [add_sub_right_comm]
    exact (r.fit _ _ by' (hr hy)).add ((ha.1.mul (r.paid _ _ by')).mono (by karith [r.pos,r.gap]))
  have d (u : Point) (hu : Price 0 u) :
      Price (10000*r.w) (difZ (r.actual a) z u - difZ (r.reference a) z u) := by
    have A := r.surface.hol_at ha hz
    have B := r.surface_ref.hol_at ha hz
    rw [← (A.at_disc mem_disc_self).difZ_sub (B.at_disc mem_disc_self)]
    exact ((A.sub B).price_difZ_disc fit mem_disc_self hu).mono (by karith [r.pos])
  have h : Price (10000*r.w) (charVec (r.actual a) z - charVec (r.reference a) z) := by
    unfold charVec
    rw [Prod.mk_sub_mk, ← neg_sub']
    refine Price.pair (price_pi_iff.mpr fun i => ?_)
      (.neg (price_pi_iff.mpr fun i => d _ ((unitPrice _).pair .zero)))
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp only [Pi.sub_apply, Fin.cons_succ]; exact d _ (.pair .zero (unitPrice _))
  unfold referenceField field
  rw [← smul_sub]
  exact (ha.2.smul h).mono (by karith [r.pos])

/-! ## The supported flow -/

abbrev unit : Set K := Icc 0 1
lemma left : (0:K) ∈ unit := left_mem_Icc.mpr zero_le_one
lemma right : (1:K) ∈ unit := right_mem_Icc.mpr zero_le_one

structure OK (a : Par) : Prop where
  price : Price 0 a.2.1
  time : a.2.2 ∈ Icc 0 r.π.T

structure Launch (a : Par) (z : Point) : Prop extends OK r a where
  band : z ∈ Plate.band
  haze : 0 < r.π.haze a.1 z
  early : a.2.2 ≤ r.π.τ a.1 z + r.π.l

lemma OK.box {r : Request} (ha : r.OK a) : a ∈ r.box := by
  refine ⟨ha.price,?_⟩
  have := r.perm.T_price.mono (neg_le_neg r.le)
  exact this.of_abs_le (by rw [abs_of_nonneg ha.time.1, abs_of_pos r.perm.T_pos]; exact ha.time.2)

lemma inner {t a b : K} (h : NearZ t (Icc a b)) : t ∈ Ioo a b := by
  obtain ⟨p,hp⟩ := h
  have m := mon_pos (p+1)
  have hm := (Price.mon (p+1)).high (lt_add_one p)
  exact ⟨(hp (add_mem_disc hm.neg)).1.trans_lt (by karith [m]),
    (show t < t + mon (p+1) by karith [m]).trans_le (hp (add_mem_disc hm)).2⟩

lemma compact_unit [Tools] : CompactZ unit := by
  rw [unit, ← unitZ_set_k]
  exact unitZ.compact_set

namespace Launch
variable {r} (h : r.Launch a z)

def seat (h : r.Launch a z) :=
  (r.perm.flight _ _ h.band h.haze a.2.2 ⟨h.time.1,h.early⟩).some

abbrev m (h : r.Launch a z) : MovingBasis Point where
  center := h.seat.ξ
  center' s := r.referenceField a (h.seat.ξ s)
  J := h.seat.J
  J' := h.seat.J'
  inv := h.seat.Ji

abbrev d (h : r.Launch a z) := h.seat.d
abbrev c (h : r.Launch a z) := h.seat.c

variable {t : K} {u : Point}

theorem good [Tools] : h.m.Good unit where
  compact := compact_unit
  center := h.seat.lifts
  center' := r.surface_ref.lifts_field.comp ((LiftsOn.const a).pair h.seat.lifts)
    (fun t ht => ⟨h.box,h.seat.band t ht⟩)
  J := h.seat.lifts_J
  J' := h.seat.lifts_J'
  inv := h.seat.lifts_Ji
  left ht := h.seat.left _ ht
  right ht := h.seat.right _ ht
  dif_center ht := h.seat.flies _ (inner ht)
  dif_J ht := h.seat.dif_J _ (inner ht)

lemma pc : 0 < h.c := h.seat.c_pos
lemma cd : 10*h.c ≤ h.d := h.seat.radius_pos
lemma dw : h.d ≤ r.w := h.seat.radius_le.trans r.le
lemma nd : 0 ≤ h.d := by karith [h.pc,h.cd]
lemma cw : h.c ≤ r.w := by karith [h.dw,h.cd,h.pc]

variable {p : ℝ}
private theorem scale {L : Point →ₗ[K] Point} {c : ℝ} (h : ∀ v, Price 0 v → Price (-c) (L v))
    (hu : Price p u) : Price (p-c) (L u) := by
  have := (Price.mon p).smul (h _ (neg_add_cancel p ▸ (Price.mon (-p)).smul hu))
  rwa [map_smul, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul] at this

lemma price_J (ht : t ∈ unit) (hu : Price p u) : Price (p-h.c) (h.m.J t u) :=
  scale (h.seat.price_J _ ht) hu

lemma price_inv (ht : t ∈ unit) (hu : Price p u) : Price (p-h.c) (h.m.inv t u) :=
  scale (h.seat.price_Ji _ ht) hu

abbrev innerDisc (h : r.Launch a z) := disc (h.d + 2*h.c) (0:Point)

lemma reaches (ht : t ∈ unit) (hu : u ∈ h.innerDisc) :
    h.m.space t u ∈ disc h.d (h.m.center t) := by
  rw [innerDisc,mem_disc,sub_zero] at hu
  exact add_mem_disc ((h.price_J ht hu.price).high (by karith [h.pc]))

lemma mem_band (ht : t ∈ unit) (hu : u ∈ h.innerDisc) : h.m.space t u ∈ Plate.band :=
  disc_subset_band (h.seat.band _ ht) h.nd (h.reaches ht hu)

lemma fit [Tools] (ha : a' ∈ disc (1000*r.w) a) (ht : t ∈ unit)
    (hy : y ∈ disc h.d (h.m.center t)) :
    Price (900*r.w) (r.F a' y - r.referenceField a y) :=
  r.fit_field h.box (disc_subset_band (h.seat.band _ ht) h.nd hy)
    ((disc_anti h.dw).trans ((disc_subset hy).trans (h.seat.routes _ ht))) ha

abbrev pull (h : r.Launch a z) (a' : Par) := h.m.pull (fun _ => r.F a')

variable [Tools]
include h

omit [Tools] in
lemma box' (ha : a' ∈ disc (1000*r.w) a) : a' ∈ r.box :=
  r.box_disc h.box (disc_anti (by karith [r.pos]) ha)

theorem soft (ha : a' ∈ disc (1000*r.w) a) :
    ∃ L, FlowSoftZ (h.pull a') unit (fun _ => h.innerDisc) L := by
  have ba := h.box' ha
  obtain ⟨C,hC⟩ := h.seat.soft
  refine ⟨_,FlowSoftZ.of_unit_jacobian (C:=|C|+1) ?_ ?_ ?_⟩
  · let U := tubeZ unit (fun _ => h.innerDisc)
    have i : LiftsOn (fun x => x) U := .id
    have j : MapsTo Prod.fst U unit := fun _ hx => hx.1
    refine h.good.lifts (F:=fun _ => r.F a') i.fst i.snd j ?_
    have k := (LiftsOn.const a').pair (h.good.space i.fst i.snd j)
    exact r.surface.lifts_field.comp k (fun _ hx => ⟨ba,h.mem_band hx.1 hx.2⟩)
  · rw [← map_zero K.real]; exact K.real_strictMono.monotone (by positivity)
  intro t ht u hu v hv
  let y := h.m.space t u
  let n := h.m.J t v
  have by' := h.mem_band ht hu
  have A := r.surface.hol_field_at ba by'
  have B := r.surface_ref.hol_field_at h.box by'
  let f := difZ (r.F a') y n
  let g := difZ (r.referenceField a) y n
  refine ⟨h.m.inv t (f - h.m.J' t v), ?_, ?_⟩
  · have d : HasDifZ (h.m.space t) u v n := by
      simpa only [zero_add] using!
        (HasDifZ.const (h.m.center t)).add ((HasDifZ.id (x:=u) (v:=v)).linear (h.m.J t))
    have e := ((d.comp (A.at_disc mem_disc_self)).sub (.const (h.m.center' t))).sub
      (HasDifZ.id.linear (h.m.J' t))
    rw [sub_zero] at e
    exact e.linear _
  have reach := h.reaches ht hu
  have hg : size (h.m.inv t (g - h.m.J' t v)) ≤ K.real C := by
    have char : HolAt (charVec (r.reference a)) y :=
      ((r.surface_ref.hol_char (a,y) ⟨h.box,by'⟩).at_disc mem_disc_self).comp
        ((HolAt.const a).pair .id)
    unfold g referenceField field
    rw [char.difZ_const_smul]
    exact hC t ht y reach v hv
  have pv : Price 0 v := Cart.price_size.mp
    (Price.one.of_abs_le (by rwa [abs_of_nonneg (Cart.size_nonneg v),abs_one]))
  have delta : Price (800*r.w) (f-g) := by
    have E := (A.sub B).price_difZ_disc
      (fun _ hx => h.fit ha ht (disc_subset reach (disc_anti h.dw hx)))
      mem_disc_self (h.price_J ht pv)
    rw [(A.at_disc mem_disc_self).difZ_sub (B.at_disc mem_disc_self)] at E
    exact E.mono (by karith [h.cw,r.pos])
  rw [show f - _ = (g - h.m.J' t v) + (f-g) by abel, map_add, map_add, map_one]
  refine (Cart.size_add_le ..).trans
    (add_le_add (hg.trans (K.real_strictMono.monotone (le_abs_self C))) ?_)
  have hi := Cart.price_size.mpr (h.price_inv ht delta)
  exact (le_abs_self _).trans (by
    simpa only [mon_zero] using
      (hi.high (show 0 < 800*r.w-h.c by karith [r.pos,h.cw])).abs_lt_mon.le)

/-- Actual forward trajectory in the frame. -/
abbrev out (h : r.Launch a z) :=
  flowZ (h.pull a) 0 (h.m.coord 0 z)

omit [Tools] in
lemma out_zero : h.out 0 = h.m.coord 0 z := flowZ_self ..

theorem out_ok :
    FlowZ (h.pull a) h.out unit ∧ ∀ t ∈ unit, h.out t ∈ h.innerDisc := by
  have st : h.m.coord 0 z ∈ h.innerDisc := by
    rw [innerDisc,mem_disc,sub_zero]
    have hz : Price (h.d+5*h.c) (z-h.m.center 0) := h.seat.starts
    exact (h.price_inv left hz).high (by karith [h.pc])
  have triv : SolvesZ (fun _ _ => (0:Point)) (fun _ => (0:Point)) unit :=
    SolvesZ.of_hasDifZ (.const _) (.const _) (fun _ _ => .const _)
  refine (h.soft mem_disc_self).choose_spec.perturb triv ?_ left st
  intro t ht
  have E := h.price_inv ht (h.fit mem_disc_self ht mem_disc_self)
  unfold pull MovingBasis.pull MovingBasis.space
  rw [map_zero, map_zero, add_zero, sub_zero, sub_zero]
  exact E.high (by karith [r.pos,h.cw,h.dw])

end Launch

/-- Follows the field on the entire interval. -/
structure Goes (a : Par) (x : K → Point) : Prop where
  flow : FlowZ (fun _ => r.F a) x unit
  safe : MapsTo x unit Plate.band

/-- Can depart at z to arrive at y. -/
def Travel (a : Par) (z y : Point) : Prop :=
  ∃ x, r.Goes a x ∧ x 0 = z ∧ x 1 = y

def arrive (a : Par) (z : Point) := flowZ (fun _ => r.F a) 0 z 1
def depart (a : Par) (y : Point) := flowZ (fun _ => r.F a) 1 y 0

lemma Goes.travel {r : Request} {x} (h : r.Goes a x) : r.Travel a (x 0) (x 1) :=
  ⟨x,h,rfl,rfl⟩

lemma fwd : uIcc (0:K) 1 = unit := uIcc_of_le zero_le_one
lemma rev : uIcc (1:K) 0 = unit := uIcc_of_ge zero_le_one

namespace Travel
variable {r} (h : r.Travel a z y)
include h

lemma arrive : r.arrive a z = y := by
  obtain ⟨x,g,rfl,rfl⟩ := h; exact g.flow.flow_eq fwd.subset

lemma depart : r.depart a y = z := by
  obtain ⟨x,g,rfl,rfl⟩ := h; exact g.flow.flow_eq rev.subset

lemma start : z ∈ band := by
  obtain ⟨x,g,rfl,rfl⟩ := h; exact g.safe left

lemma finish : y ∈ band := by
  obtain ⟨x,g,rfl,rfl⟩ := h; exact g.safe right

end Travel

namespace Launch
variable {r} (h : r.Launch a z) [Tools]
include h

lemma out_travel : r.Travel a z (h.m.space 1 (h.out 1)) :=
  ⟨_,⟨h.good.push_flow .rfl h.out_ok.1, fun _ ht => h.mem_band ht (h.out_ok.2 _ ht)⟩,
    by rw [h.out_zero, h.good.space_coord left],rfl⟩

theorem travel : r.Travel a z (r.arrive a z) := h.out_travel.arrive.symm ▸ h.out_travel

lemma bubble : disc r.w (r.arrive a z) ⊆ disc h.d (h.m.center 1) := by
  rw [h.out_travel.arrive]
  exact (disc_anti h.dw).trans (disc_subset (h.reaches right (h.out_ok.2 _ right)))

theorem route : disc r.w (r.arrive a z) ⊆ r.π.route a.1 :=
  h.bubble.trans (h.seat.routes _ right)

theorem waste (ht : r.π.τ a.1 z ≤ a.2.2) : disc r.w (r.arrive a z) ⊆ r.π.waste a.1 :=
  h.bubble.trans (h.seat.wastes ⟨ht,h.early⟩)

/-! ## The return trip, with width

Perturb the field parameters and terminal point by high price.
We can then travel backwards analytically, staying in a narrower
tube around `out`.
-/

variable {t : K} {x : Ticket}

abbrev narrow (h : r.Launch a z) (t : K) := disc (500*r.w) (h.out t)

lemma narrow_sub (ht : t ∈ unit) : h.narrow t ⊆ h.innerDisc :=
  (disc_anti (show h.d+2*h.c ≤ 500*r.w by karith [r.pos,h.cw,h.dw])).trans
    (disc_subset (h.out_ok.2 _ ht))

lemma soft_narrow (ha : a' ∈ disc (1000*r.w) a) :
    ∃ L, FlowSoftZ (h.pull a') unit h.narrow L :=
  ⟨_, (h.soft ha).choose_spec.mono Subset.rfl (fun _ ht => h.narrow_sub ht)⟩

abbrev back (h : r.Launch a z) (x : Ticket) :=
  flowZ (h.pull x.1) 1 (h.m.coord 1 x.2)

omit [Tools] in
lemma terminal (x : Ticket) : h.back x 1 = h.m.coord 1 x.2 := flowZ_self ..

theorem back_ok (hx : x ∈ disc (1000*r.w) (a,r.arrive a z)) :
    FlowZ (h.pull x.1) (h.back x) unit ∧ ∀ t ∈ unit, h.back x t ∈ h.narrow t := by
  rw [disc_prod] at hx
  refine (h.soft_narrow hx.1).choose_spec.perturb h.out_ok.1.toSolvesZ ?_ right ?_
  · intro t ht
    unfold pull MovingBasis.pull
    rw [← map_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact (h.price_inv ht (r.surface.vary_field h.box (h.mem_band ht (h.out_ok.2 _ ht)) hx.1)).high
      (by karith [r.pos,h.cw])
  · have eq : h.m.coord 1 (r.arrive a z) = h.out 1 := by
      rw [h.out_travel.arrive,h.good.coord_space right]
    rw [mem_disc, ← eq]
    unfold MovingBasis.coord
    rw [← map_sub, sub_sub_sub_cancel_right]
    exact (h.price_inv right (mem_disc.mp hx.2).price).high (by karith [r.pos,h.cw])

lemma back_travel (hx : x ∈ disc (1000*r.w) (a,r.arrive a z)) :
    r.Travel x.1 (h.m.space 0 (h.back x 0)) x.2 :=
  ⟨_,⟨h.good.push_flow .rfl (h.back_ok hx).1,
    fun _ ht => h.mem_band ht (h.narrow_sub ht ((h.back_ok hx).2 _ ht))⟩,
    rfl,by rw [h.terminal,h.good.space_coord right]⟩

theorem reverse (hx : x ∈ disc (1000*r.w) (a,r.arrive a z)) :
    r.Travel x.1 (r.depart x.1 x.2) x.2 := by
  rw [(h.back_travel hx).depart]
  exact h.back_travel hx

omit [Tools] in
lemma near {u : Point} (ht : t ∈ unit) (hu : u ∈ h.narrow t) :
    h.m.space t u ∈ disc (400*r.w) (h.m.space t (h.out t)) := by
  unfold MovingBasis.space
  rw [mem_disc, add_sub_add_left_eq_sub, ← map_sub]
  exact (h.price_J ht (mem_disc.mp hu).price).high (by karith [r.pos,h.cw])

theorem depart_near (hx : x ∈ disc (1000*r.w) (a,r.arrive a z)) :
    r.depart x.1 x.2 ∈ disc (400*r.w) z := by
  have := h.near left ((h.back_ok hx).2 _ left)
  rwa [h.out_zero,h.good.space_coord left,← (h.back_travel hx).depart] at this

lemma arc_pull {b : K → Par} {u : K → Point} (ht : t ∈ unit) (hb : Arc b) (hu : Arc u)
    (h₁ : MapsTo b delta (disc (1000*r.w) a)) (h₂ : MapsTo u delta (h.narrow t)) :
    Arc (fun p => h.pull (b p) t (u p)) := by
  have field := r.surface.hol_field (a,h.m.space t (h.out t))
    ⟨h.box,h.mem_band ht (h.out_ok.2 _ ht)⟩
  have hx : Arc (fun p => r.F (b p) (h.m.space t (u p))) :=
    field.arc (c:=fun p => (b p,h.m.space t (u p)))
      (hb.pair ((Arc.const (h.m.center t)).add (hu.linear (h.m.J t)))) (by
      rw [disc_prod]
      exact fun _ hp => ⟨disc_anti (by karith [r.pos]) (h₁ hp),
        disc_anti (by karith [r.pos]) (h.near ht (h₂ hp))⟩)
  exact ((hx.sub (.const (h.m.center' t))).sub (hu.linear (h.m.J' t))).linear (h.m.inv t)

theorem hol_depart :
    Hol (Function.uncurry r.depart) (disc (1000*r.w) (a,r.arrive a z)) := by
  have start : Hol (fun x => h.back x 0) (disc (1000*r.w) (a,r.arrive a z)) := by
    intro x hx h₁
    have xa : MapsTo (fun p => (x p).1) delta (disc (1000*r.w) a) :=
      fun _ hp => (mem_disc.mp (h₁ hp)).fst
    apply arc_solution (y:=fun p => h.back (x p)) (a:=1)
      (F:=fun p => h.pull (x p).1) (c:=fun _ => h.out) (d:=500*r.w)
    · rw [rev]; exact fun _ hp => (h.back_ok (h₁ hp)).1.toSolvesZ
    · rw [rev]; exact fun _ hp => h.soft_narrow (xa hp)
    · rw [rev]; exact fun _ _ => h.out_ok.1.lifts
    · rw [rev]; exact fun _ hp => (h.back_ok (h₁ hp)).2
    · exact fun _ _ => .const _
    · rw [rev]; exact fun _ ht _ hu => h.arc_pull ht hx.fst hu xa
    · simp_rw [h.terminal]
      exact (hx.snd.sub (.const _)).linear _
  have h₂ : Hol (fun x => h.m.space 0 (h.back x 0)) (disc (1000*r.w) (a,r.arrive a z)) :=
    (Hol.const _).add (start.linear _)
  exact h₂.congr (fun _ hx => (h.back_travel hx).depart.symm)

end Launch

/-! ## Liftability where travel is guaranteed -/

section
variable [Tools]

theorem lifts_flow {S : Set Ticket} {s t : K} (hs : s ∈ unit) (ht : t ∈ unit)
    (h : ∀ x ∈ S, x.1 ∈ r.box ∧ ∃ y, r.Goes x.1 y ∧ y s = x.2) :
    LiftsOn (fun x => flowZ (fun _ => r.F x.1) s x.2 t) S := by
  let y (x : Ticket) := flowZ (fun _ => r.F x.1) s x.2
  have hy (x) (hx : x ∈ S) : r.Goes x.1 (y x) := by
    obtain ⟨path,g,e⟩ := (h x hx).2
    have eq : EqOn (y x) path unit := by
      unfold y; rw [← e]; exact g.flow.eqOn ordConnected_Icc hs
    exact ⟨g.flow.congr eq.symm, fun _ hu => eq hu ▸ g.safe hu⟩
  have i : uIcc s t ⊆ unit := ordConnected_Icc.uIcc_subset hs ht
  refine liftsOn_flowZ (y:=y) (a:=fun _ => s) (b:=fun _ => t)
    (F:=fun x _ => r.F x.1) (D:=fun _ _ => band)
    (fun x hx => (hy x hx).flow.mono i) ?_ ?_ (.const _) ?_ (.const _)
  · refine r.surface.lifts_field.comp (f:=fun z : Ticket × K × Point => (z.1.1,z.2.2))
      (LiftsOn.id.fst.fst.pair LiftsOn.id.snd.snd)
      ?_
    exact fun z hz => ⟨(h _ hz.1).1,hz.2.2⟩
  · intro x hx
    obtain ⟨d,dpos,room⟩ := TubeRoomZ.room_disc (y:=y x)
      (I:=uIcc s t) (d:=0) (c:=y x) (fun _ _ => mem_disc_self)
    exact ⟨d,dpos,fun _ hu _ he => disc_subset_band ((hy x hx).safe (i hu)) le_rfl
      (room _ hu _ he)⟩
  · simp only [y,flowZ_self]; exact LiftsOn.id.snd

theorem lifts_arrive :
    LiftsOn (Function.uncurry r.arrive) {x | r.Launch x.1 x.2} :=
  r.lifts_flow left right fun _ hx => by
    obtain ⟨y,g,e,-⟩ := Launch.travel hx
    exact ⟨(show r.Launch .. from hx).box,y,g,e⟩

theorem lifts_depart :
    LiftsOn (Function.uncurry r.depart) {x | x.1 ∈ r.box ∧ ∃ z, r.Travel x.1 z x.2} :=
  r.lifts_flow right left fun _ hx => by
    obtain ⟨z,y,g,-,e⟩ := hx.2
    exact ⟨hx.1,y,g,e⟩

variable {r} {v s t : K}

lemma Travel.move (h : r.Travel a z y) (ha : a ∈ r.box) :
    Price (-3*r.w) (y-z) := by
  obtain ⟨x,g,rfl,rfl⟩ := h
  rw [g.flow.sub fwd.subset, ← zero_add (-3*r.w)]
  apply price_integralZ_finite
  · rw [boxZ_mass_k,sub_zero]; exact Price.one
  · rw [boxZ_set_k,fwd]; exact g.flow.lifts_rhs
  · rw [boxZ_set_k,fwd]
    exact fun t ht => r.surface.price_field (a,x t) ⟨ha,g.safe ht⟩

lemma Goes.part {x} {c} (g : r.Goes (v,s,t) x) (hc : c ∈ unit) :
    r.Travel (v,s,c*t) (x 0) (x c) := by
  have hm : MapsTo (fun u => 0 + u*c) unit unit := by
    intro u hu
    simp only [zero_add]
    exact ⟨mul_nonneg hu.1 hc.1,(mul_le_of_le_one_left hc.1 hu.2).trans hc.2⟩
  refine ⟨fun u => x (0 + u*c), ⟨?_,g.safe.comp hm⟩,by simp,by simp⟩
  have e : r.F (v,s,c*t) = fun z => c • r.F (v,s,t) z := by
    funext z
    simp [F,field,actual,mul_smul]
  rw [e]; exact SolveAPI.Basic.flow_affine g.flow hm

lemma Travel.zero_time (h : r.Travel (v,s,0) z y) : y = z := by
  obtain ⟨x,g,rfl,rfl⟩ := h
  have := g.part left
  rw [zero_mul] at this
  exact g.travel.arrive.symm.trans this.arrive

end

/-! ## Symmetries of travel

In particular, screw periods need **not** be symmetries of all
the incidence data; to use uniqueness we will check that launch
is authorized at the transformed point, using only the source
and schedule.
-/

def move (c k : K) (z : Point) := shift c (zoom k z)

lemma move_zero (k : K) (z : Point) : move 0 k z = zoom k z := by simp [move,shift]

lemma move_one (c : K) (z : Point) : move c 1 z = shift c z := by rw [move,zoom_one]

lemma move_inv (c : K) {k : K} (hk : k ≠ 0) (z : Point) :
    move (-c) k⁻¹ (move c k z) = z := by
  simp [move,shift,zoom,Pi.single_neg,inv_smul_smul₀ hk]

structure Symmetry (c k v v' : K) : Prop where
  pos : 0 < k
  rate : ExactPrice 0 k
  target : ∀ z ∈ band, (r.P v').target (move c k z) = k * (r.P v).target z
  source : ∀ z ∈ band, r.D v' (move c k z) = k * r.D v z
  schedule : ∀ z ∈ band, r.π.τ v' (move c k z) = r.π.τ v z

namespace Symmetry
variable {r} {c k v v' s t : K}
variable (h : r.Symmetry c k v v')
include h

lemma mapsTo : MapsTo (move c k) band band :=
  fun _ hz => shift_mem_band (zoom_mem_band hz h.rate) _

lemma inv : r.Symmetry (-c) k⁻¹ v' v := by
  have e (z) : move c k (move (-c) k⁻¹ z) = z := by
    simpa using move_inv (-c) (inv_ne_zero h.pos.ne') z
  have hi : ExactPrice 0 k⁻¹ := by simpa using h.rate.inv
  have m : MapsTo (move (-c) k⁻¹) band band :=
    fun _ hz => shift_mem_band (zoom_mem_band hz hi) _
  refine ⟨inv_pos.mpr h.pos,hi,fun z hz => ?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [eq_comm,inv_mul_eq_iff_eq_mul₀ h.pos.ne',← h.target _ (m hz),e]
  · rw [eq_comm,inv_mul_eq_iff_eq_mul₀ h.pos.ne',← h.source _ (m hz),e]
  · rw [← h.schedule _ (m hz),e]

lemma graph (s) (hz : z ∈ band) :
    r.H v' s (move c k z) = k * r.H v s z := by
  rw [H,H,h.target _ hz,h.source _ hz]; ring

variable [Tools]

lemma vec (hs : Price 0 s) (hz : z ∈ band) :
    charVec (r.H v' s) (move c k z) = zoom k (charVec (r.H v s) z) := by
  have hol (v : K) (z : Point) (hz : z ∈ band) : HolAt (r.H v s) z :=
    ⟨_, r.surface.hol_at (a:=(v,s,0)) ⟨hs,Price.zero⟩ hz⟩
  have d (u : Point) :
      difZ (r.H v' s) (move c k z) (zoom k u) = k * difZ (r.H v s) z u := by
    rw [← smul_eq_mul, ← (hol v z hz).difZ_const_smul]
    apply difZ_congr_line
    filter_upwards [(limZ_line z u).tendsto.eventually
      (show ∀ᶠ x in nhdsZ z, x ∈ disc 0 z from disc_mem_nhdsZ 0)] with t ht
    rw [smul_eq_mul,← h.graph s (disc_subset_band hz le_rfl ht)]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [move,zoom,shift]; abel
    · simp [move,zoom,shift,smul_add,smul_comm k t]
  have p : dp (r.H v' s) (move c k z) = dp (r.H v s) z := by
    funext i
    apply mul_left_cancel₀ h.pos.ne'
    unfold dp
    rw [← d, ← smul_eq_mul, ← (hol v' _ (h.mapsTo hz)).difZ_dir_smul]
    simp [zoom]
  have q : dx (r.H v' s) (move c k z) = k • dx (r.H v s) z := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,dx,dx,← d]
    simp [zoom]
  simp [zoom,charVec,p,q]

lemma vector (hs : Price 0 s) (hz : z ∈ band) (t) :
    r.F (v',s,t) (move c k z) = zoom k (r.F (v,s,t) z) := by
  change t • charVec (r.H v' s) _ = zoom k (t • charVec (r.H v s) z)
  rw [h.vec hs hz]
  simp [zoom,smul_comm k t]

lemma travel (h₁ : r.Travel (v,s,t) z y) (h₂ : r.Launch (v',s,t) (move c k z)) :
    r.Travel (v',s,t) (move c k z) (move c k y) := by
  obtain ⟨x,g,rfl,rfl⟩ := h₁
  let x' := move c k ∘ x
  have hx : LiftsOn x' unit :=
    (g.flow.lifts.fst.add (.const _)).pair ((LiftsOn.const k).smul g.flow.lifts.snd)
  have sol : SolvesZ (fun _ => r.F (v',s,t)) x' unit := by
    refine SolvesZ.of_hasDifZ hx ?_ ?_
    · exact r.surface.lifts_field.comp ((LiftsOn.const (v',s,t)).pair hx)
        (fun _ ht => ⟨h₂.box,h.mapsTo (g.safe ht)⟩)
    · intro u hu
      have d := SolvesZ.hasDifZ g.flow.toSolvesZ hu
      change HasDifZ _ _ _ (r.F (v',s,t) (move c k (x u)))
      rw [h.vector h₂.price (g.safe (mem_of_mem_nhdsZ (mem_nhdsZ.mpr hu)))]
      unfold x' Function.comp move shift zoom
      dsimp
      refine .pair ?_ (d.snd.const_smul k)
      simpa using! d.fst.add (.const (Pi.single 0 c : Fin 4 → K))
  obtain ⟨p,gp,zero,-⟩ := h₂.travel
  exact ⟨p,gp,zero,
    (gp.flow.unique fwd.subset (sol.mono fwd.subset) zero.symm).symm⟩

end Symmetry

variable {k : K}

lemma scale [Tools] (v) (hk : 0 < k) (hk' : ExactPrice 0 k) :
    r.Symmetry 0 k v v where
  pos := hk
  rate := hk'
  target _ hz := by rw [move_zero, r.works.target.conic v (ne_zero_of_mem_band hz) hk]
  source _ hz := by rw [move_zero, r.joint.conic v (ne_zero_of_mem_band hz) hk]
  schedule _ hz := by rw [move_zero, r.perm.schedule.conic v (ne_zero_of_mem_band hz) hk]

variable {r}

lemma Launch.scaled (h : r.Launch a z) (hk : 0 < k) (hk' : ExactPrice 0 k) :
    r.Launch a (zoom k z) where
  toOK := h.toOK
  band := zoom_mem_band h.band hk'
  haze := by
    rw [r.perm.haze.conic _ (ne_zero_of_mem_band h.band) hk]
    exact h.haze
  early := by
    rw [r.perm.schedule.conic _ (ne_zero_of_mem_band h.band) hk]
    exact h.early

lemma Launch.scale_arrive [Tools] (h : r.Launch a z) (hk : 0 < k) (hk' : ExactPrice 0 k) :
    r.arrive a (zoom k z) = zoom k (r.arrive a z) := by
  have := (Request.scale r a.1 hk hk').travel h.travel
  rw [move_zero,move_zero] at this
  exact (this (h.scaled hk hk')).arrive

/-! ## What the itinerary carries

Dispatch exactly the requested correction, and begin erasing it
on arrival at the release window. We work with this transported
value as a function of the endpoint.
-/

variable (r)

/-- Release weight argument. -/
def level (x : Ticket) :=
  1 - (x.1.2.2 - r.π.τ x.1.1 x.2) * (2*r.π.l⁻¹)

/-- Amount at launch to be transported. -/
def fare (a : Par) (z : Point) :=
  K.smoothTransition (r.level (a,z)) * r.D a.1 z

theorem fare_start (ht : a.2.2 ≤ r.π.τ a.1 z) : r.fare a z = r.D a.1 z := by
  rw [fare, K.smoothTransition.one_of_one_le, one_mul]
  rw [level,le_sub_iff_add_le,add_le_iff_nonpos_right]
  exact (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (mul_nonneg (by positivity) (inv_nonneg.mpr r.perm.l_pos.le)))

theorem fare_time (hne : r.fare a z ≠ 0) : a.2.2 < r.π.τ a.1 z + r.π.l/2 := by
  by_contra! h
  apply hne
  rw [fare,K.smoothTransition.zero_of_nonpos,zero_mul]
  unfold level
  dsimp
  rw [sub_nonpos, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ r.perm.l_pos]
  karith [h]

theorem fare_hazy (hz : z ∈ band) (hne : r.fare a z ≠ 0) :
    1/1000 ≤ r.π.haze a.1 z :=
  r.hazy _ _ hz (right_ne_zero_of_mul hne)

theorem fare_launch (ha : r.OK a) (hz : z ∈ band) (hne : r.fare a z ≠ 0) :
    r.Launch a z where
  toOK := ha
  band := hz
  haze := lt_of_lt_of_le (by positivity) (r.fare_hazy hz hne)
  early := by karith [r.fare_time hne, r.perm.l_pos]

theorem fare_price (hz : z ∈ band) : Price r.p (r.fare a z) :=
  zero_add r.p ▸ (Price.smoothTransition _).mul (r.paid _ _ hz)

theorem fare_lifts : LiftsOn (Function.uncurry r.fare) r.tube := by
  have i : LiftsOn (fun x => (x.1.1,x.2)) r.tube := LiftsOn.id.fst.fst.pair LiftsOn.id.snd
  have m : MapsTo (fun x => (x.1.1,x.2)) r.tube familyBand := fun _ h => h.2
  have τ := r.perm.schedule.lifts.comp i m
  exact ((LiftsOn.const _).sub ((LiftsOn.id.fst.snd.snd.sub τ).mul (.const _))).smoothTransition.mul
    (r.joint.lifts.comp i m)

lemma level_price {x : Ticket} (hx : x ∈ r.tube) : Price (-2*r.w) (r.level x) :=
  let τ := (r.perm.schedule.mono r.le).paid x.1.1 x.2 hx.2
  (Price.one.mono (by karith [r.pos])).sub
    (((hx.1.2.sub τ).mul ((Price.ofNat 2).mul r.perm.l_low.inv)).mono (by karith [r.le]))

theorem fare_hol [ArcTheory] [ElemTheory] {x : Ticket} (hx : x ∈ r.tube) :
    Hol (Function.uncurry r.fare) (disc (400*r.w) x) := by
  have i : Hol (fun y => (y.1.1,y.2)) (disc r.w x) := Hol.id.fst.fst.pair Hol.id.snd
  have m : MapsTo (fun y => (y.1.1,y.2)) (disc r.w x) (disc r.w (x.1.1,x.2)) :=
    fun _ hy => (mem_disc.mp hy).fst.fst.pair (mem_disc.mp hy).snd
  have hx' : (x.1.1,x.2) ∈ familyBand := hx.2
  have τ := ((r.perm.schedule.mono r.le).hol _ hx').comp i m
  have h : Hol r.level (disc r.w x) :=
    (Hol.const 1).sub ((Hol.id.fst.snd.snd.sub τ).mul (.const _))
  have e : disc (400*r.w) x ⊆ disc r.w x := disc_anti (by karith [r.pos])
  have g : MapsTo r.level (disc (400*r.w) x) (disc 0 (r.level x)) :=
    fun _ hy => (h.high_sub_disc (fun _ hz => r.level_price (r.tube_disc hx hz))
      (e hy) mem_disc_self (mem_disc.mp hy)).mono (by karith [r.pos])
  exact ((hol_smoothTransition _).comp (h.mono e) g).mul (((r.joint.hol _ hx').comp i m).mono e)

open Classical in
/-- Transported value. -/
def value (a : Par) (y : Point) :=
  if ∃ z, r.Travel a z y then r.fare a (r.depart a y) else 0

theorem Travel.value {r : Request} (h : r.Travel a z y) : r.value a y = r.fare a z := by
  rw [Request.value,ite_eq_left ⟨z,h⟩,h.depart]

lemma of_value_ne (hne : r.value a y ≠ 0) :
    ∃ z, r.Travel a z y ∧ r.fare a z ≠ 0 := by
  rw [value] at hne
  split at hne
  · rename_i e
    obtain ⟨z,h⟩ := e
    rw [h.depart] at hne
    exact ⟨z,h,hne⟩
  · contradiction

theorem value_price (a : Par) (y : Point) : Price r.p (r.value a y) := by
  by_cases h : r.value a y = 0
  · rw [h]; exact Price.zero
  obtain ⟨z,hz,-⟩ := r.of_value_ne h
  rw [hz.value]
  exact r.fare_price hz.start

lemma of_value (ha : r.OK a) (hne : r.value a y ≠ 0) :
    ∃ z, r.Launch a z ∧ r.arrive a z = y ∧ r.fare a z ≠ 0 := by
  obtain ⟨z,h,n⟩ := r.of_value_ne hne
  exact ⟨z,r.fare_launch ha h.start n,h.arrive,n⟩

/-- Parameter domain of interest, including endpoints in the travel time. -/
def region : Set Ticket := {x | r.OK x.1 ∧ x.2 ∈ band}

abbrev width := 1000*r.w

variable [Tools]

lemma value_route (ha : r.OK a) (hne : r.value a y ≠ 0) :
    disc r.w y ⊆ r.π.route a.1 := by
  obtain ⟨z,h,rfl,-⟩ := r.of_value ha hne
  exact h.route

theorem hol_value (x : Ticket) :
    Hol (Function.uncurry r.value) (disc r.width x ∩ r.region) := by
  by_cases h : ∃ u ∈ disc r.width x ∩ r.region, r.value u.1 u.2 ≠ 0
  · obtain ⟨⟨a,y⟩,⟨hx,ha,-⟩,ne⟩ := h
    change r.value a y ≠ 0 at ne
    obtain ⟨z,H,rfl,-⟩ := r.of_value (a:=a) ha ne
    rw [← disc_eq hx]
    apply Hol.mono _ inter_subset_left
    refine ((r.fare_hol (x:=(a,z)) ⟨H.box,H.band⟩).comp (Hol.id.fst.pair H.hol_depart)
      (fun _ hu => ((mem_disc.mp hu).fst.mono (by karith [r.pos])).pair
        (mem_disc.mp (H.depart_near hu)))).congr ?_
    exact fun _ hu => (H.reverse hu).value.symm
  · push Not at h
    exact (Hol.const 0).congr (fun _ hy => (h _ hy).symm)

namespace Symmetry
variable {r} {c v v' s t : K} (h : r.Symmetry c k v v')
include h

omit [Tools] in
lemma fare (s t) (hz : z ∈ band) :
    r.fare (v',s,t) (move c k z) = k * r.fare (v,s,t) z := by
  simp only [Request.fare,level,h.schedule _ hz,h.source _ hz]
  ring

lemma of_ne (ha : r.OK (v,s,t)) (hne : r.value (v,s,t) y ≠ 0) :
    r.value (v',s,t) (move c k y) = k * r.value (v,s,t) y := by
  obtain ⟨z,tr,n⟩ := r.of_value_ne hne
  have launch : r.Launch (v',s,t) (move c k z) := by
    apply r.fare_launch (a:=(v',s,t)) ⟨ha.price,ha.time⟩ (h.mapsTo tr.start)
    rw [h.fare _ _ tr.start]
    exact mul_ne_zero h.pos.ne' n
  rw [(h.travel tr launch).value,h.fare _ _ tr.start,tr.value]

theorem value (ha : r.OK (v,s,t)) (y) :
    r.value (v',s,t) (move c k y) = k * r.value (v,s,t) y := by
  by_cases hz : r.value (v,s,t) y = 0
  · rw [hz,mul_zero]
    by_contra hn
    have e := h.inv.of_ne ⟨ha.price,ha.time⟩ hn
    rw [move_inv _ h.pos.ne',hz] at e
    exact mul_ne_zero (inv_ne_zero h.pos.ne') hn e.symm
  exact h.of_ne ha hz

end Symmetry

end Request

namespace Request

attribute [local instance] Tools.plate Tools.solve Tools.generic Tools.integration
  Tools.transfer Tools.filter Tools.arc Tools.elem
variable (r : Request)

/-! ## Detecting a return flight

Candidates consist of a normalized launch point (with position
as an offset from our target) and nonnegative momentum scaling
factor. Roughly, forward flight of the launch point, then scaling,
should reach our target.
-/

namespace Search

variable {a : Par} {z y : Point}
abbrev Candidate := Point × K
def aim (q : Candidate) (y : Point) : Point := (y.1 + q.1.1, q.1.2)

structure Pool (S : Set Candidate) : Prop where
  compact : CompactZ S
  band (q) : q ∈ S → ∀ y, aim q y ∈ Plate.band
  scale (q) : q ∈ S → 0 ≤ q.2
  covers (q) : 0 ≤ q.2 → size q.1.2 = 1 → Price (-3*r.w) q → q ∈ S

variable [Tools]

lemma band_size (z : Point) : z ∈ band ↔ ExactPrice 0 (size z.2) := by
  rw [mem_band]
  exact ⟨fun h => ⟨Cart.price_size.mpr h.price, fun g => h.low (Cart.high_size.mp g)⟩,
    fun h => ⟨Cart.price_size.mp h.price, fun g => h.low (Cart.high_size.mpr g)⟩⟩

lemma compact_segment {a b : K} (h : a ≤ b) : CompactZ (Icc a b) := by
  rw [← uIcc_of_le h,← boxZ_set_k]
  exact MeasureZ.compact_set _

theorem pool : ∃ S, Pool r S := by
  let m := mon (-4*r.w)
  have h := compact_segment (mon_pos (-4*r.w)).le
  have p (n : ℕ) : CompactZ {x : Fin n → K | ∀ i, x i ∈ Icc (-m) m} :=
    CompactZ.pi (fun _ => compact_segment ((neg_nonpos.mpr (mon_pos _).le).trans (mon_pos _).le))
  have c := ((p 4).prod (p 3)).prod h
  have ℓ : Lifts (fun q : Candidate => |size q.1.2 - 1|) :=
    ((LiftsOn.id.fst.snd.post Cart.lifts_size).sub (.const 1)).abs
  obtain ⟨S,hS,i,j⟩ := c.sandwich (ℓ.mono (subset_univ _)) (mon r.w)
  refine ⟨S,hS,fun q hq y => ?_,fun q hq => (j hq).1.2.1,?_⟩
  · have qh := (Price.of_mon (j hq).2).high r.pos
    rw [band_size]
    change ExactPrice 0 (size q.1.2)
    simpa using ExactPrice.one.add qh
  · intro q sign sz pq
    have high := pq.high (show -4*r.w < -3*r.w by karith [r.pos])
    apply i
    exact ⟨⟨⟨fun i => abs_le.mp (high.fst.fst.apply i).abs_lt_mon.le,
      fun i => abs_le.mp (high.fst.snd.apply i).abs_lt_mon.le⟩,
      sign,(le_abs_self _).trans high.snd.abs_lt_mon.le⟩,
      by rw [sz,sub_self,abs_zero]; exact mon_pos _⟩

abbrev Trial := Ticket × Candidate
def launchPt (u : Trial) := aim u.2 u.1.2
def haze (u : Trial) := r.π.haze u.1.1.1 (launchPt u)
def lag (u : Trial) := u.1.1.2.2 - r.π.τ u.1.1.1 (launchPt u)
def err (u : Trial) := zoom u.2.2 (r.arrive u.1.1 (launchPt u)) - u.1.2

def Active (u : Trial) := 0 < haze r u ∧ lag r u < r.π.l
def Pass (u : Trial) := Active r u ∧ High r.width (err r u)
def Fail (u : Trial) :=
  haze r u < 1/1000 ∨ r.π.l/2 < lag r u ∨
  Active r u ∧ ¬ Price (r.width+r.w) (err r u)

omit [Tools] in
lemma dichotomy (u : Trial) : Pass r u ∨ Fail r u := by
  by_cases h : haze r u < 1/1000
  · exact .inr (.inl h)
  by_cases k : r.π.l/2 < lag r u
  · exact .inr (.inr (.inl k))
  have a : Active r u :=
    ⟨by karith [not_lt.mp h], by karith [not_lt.mp k,r.perm.l_pos]⟩
  by_cases e : Price (r.width+r.w) (err r u)
  · exact .inl ⟨a,e.high (by karith [r.pos])⟩
  · exact .inr (.inr (.inr ⟨a,e⟩))

variable {r} {S : Set Candidate} (p : Pool r S)
include p

omit [Tools] in
lemma active_launch {u} (hu : u ∈ r.region ×ˢ S) (ha : Active r u) :
    r.Launch u.1.1 (launchPt u) where
  toOK := hu.1.1
  band := p.band _ hu.2 _
  haze := ha.1
  early := by
    have := ha.2
    unfold lag at this
    karith [this]

theorem tests :
    DetectOn (r.region ×ˢ S) (Pass r) ∧ DetectOn (r.region ×ˢ S) (Fail r) := by
  let U := r.region ×ˢ S
  have i : LiftsOn (fun x => x) U := .id
  have ℓ : LiftsOn launchPt U :=
    (i.fst.snd.fst.add i.snd.fst.fst).pair i.snd.fst.snd
  have k : MapsTo (fun u => (u.1.1.1,launchPt u)) U familyBand :=
    fun u hu => p.band _ hu.2 _
  have h : LiftsOn (haze r) U := r.perm.haze.lifts.comp (i.fst.fst.fst.pair ℓ) k
  have t : LiftsOn (lag r) U :=
    i.fst.fst.snd.snd.sub (r.perm.schedule.lifts.comp (i.fst.fst.fst.pair ℓ) k)
  have a : DetectOn U (Active r) := (.and (.lt (.const 0) h) (.lt t (.const _)))
  let V := {u ∈ U | Active r u}
  have sub : V ⊆ U := fun _ h => h.1
  have y : LiftsOn (fun u => r.arrive u.1.1 (launchPt u)) V :=
    r.lifts_arrive.comp ((i.fst.fst.pair ℓ).mono sub)
      (fun _ h => active_launch p h.1 h.2)
  have j := i.mono sub
  have e : LiftsOn (err r) V := (y.fst.pair (j.snd.snd.smul y.snd)).sub j.fst.snd
  exact ⟨a.and_then (.high e _),
    .or (.lt h (.const _)) (.or (.lt (.const _) t) (a.and_then (.not_price e _)))⟩

omit p in
lemma scale_of_band {k : K} (hk : 0 ≤ k) (hz : z ∈ band) (hg : zoom k z ∈ band) :
    ExactPrice 0 k := by
  rw [band_size] at hz hg
  change ExactPrice 0 (size (k • z.2)) at hg
  rw [Cart.size_smul,abs_of_nonneg hk] at hg
  simpa [hz.low.ne_zero] using hg.mul hz.inv

theorem pass {x q} (hx : x ∈ r.region) (hq : q ∈ S) (h : Pass r (x,q)) :
    r.Travel x.1 (r.depart x.1 x.2) x.2 := by
  have g := active_launch p ⟨hx,hq⟩ h.1
  have e : zoom q.2 (r.arrive x.1 (launchPt (x,q))) ∈ disc r.width x.2 := h.2
  have k := scale_of_band (p.scale q hq) g.travel.finish
    (disc_subset_band hx.2 (by unfold width; karith [r.pos]) e)
  have pos := lt_of_le_of_ne (p.scale q hq) k.low.ne_zero.symm
  apply (g.scaled pos k).reverse (x:=x)
  rw [disc_prod,g.scale_arrive pos k]
  exact ⟨mem_disc_self,by rw [disc_eq e]; exact mem_disc_self⟩

theorem fail (ha : r.OK a) (h : ∀ q ∈ S, Fail r ((a,y),q)) :
    r.value a y = 0 := by
  by_contra hn
  obtain ⟨z,g,e,ne⟩ := r.of_value ha hn
  let k := size z.2
  have ek : ExactPrice 0 k := (band_size z).mp g.band
  have hk : 0 < k := lt_of_le_of_ne (Cart.size_nonneg _) ek.low.ne_zero.symm
  have ei : ExactPrice 0 k⁻¹ := by simpa using ek.inv
  let q : Candidate := ((z.1-y.1,k⁻¹ • z.2),k)
  have hq : q ∈ S := by
    have m := g.travel.move ha.box
    rw [e] at m
    have b : Price 0 (k⁻¹ • z.2) :=
      (ei.price.smul (mem_band.mp g.band).price).mono (by karith)
    have loss : -3*r.w ≤ 0 := by karith [r.pos]
    apply p.covers _ hk.le
    · change size (k⁻¹ • z.2) = _
      rw [Cart.size_smul,abs_of_pos (inv_pos.mpr hk)]
      exact inv_mul_cancel₀ hk.ne'
    · replace m := m.neg
      rw [neg_sub] at m
      exact (m.fst.pair (b.mono loss)).pair (ek.price.mono loss)
  have pt : launchPt ((a,y),q) = zoom k⁻¹ z := Prod.ext (add_sub_cancel _ _) rfl
  have hi := inv_pos.mpr hk
  have hb := ne_zero_of_mem_band g.band
  rcases h q hq with h₁ | h₂ | ⟨-,h₃⟩
  · rw [haze,pt,r.perm.haze.conic _ hb hi] at h₁
    exact h₁.not_ge (r.fare_hazy g.band ne)
  · rw [lag,pt,r.perm.schedule.conic _ hb hi] at h₂
    dsimp at h₂
    karith [h₂,r.fare_time ne]
  · apply h₃
    rw [err,pt]
    change Price _ (zoom k (r.arrive a _) - y)
    rw [g.scale_arrive hi ei,e,← zoom_mul,mul_inv_cancel₀ hk.ne',zoom_one,sub_self]
    exact Price.zero

end Search

variable [Tools]

open Search in
theorem value_lifts : LiftsOn (Function.uncurry r.value) r.region := by
  obtain ⟨S,p⟩ := pool r
  obtain ⟨_,c⟩ := p.compact
  obtain ⟨pos,neg⟩ := tests p
  have d₁ := pos.exists_compact _ (fun _ => c.sound)
    (fun _ h => by obtain ⟨_,a,b⟩ := c.complete h; exact ⟨_,b,a⟩)
  have d₂ := neg.forall_compact _ (fun _ => c.sound)
    (fun _ h => by obtain ⟨_,a,b⟩ := c.complete h; exact ⟨_,b,a⟩)
  refine LiftsOn.glue₂ d₁ d₂ ?_ ?_ ?_
  · intro x _
    refine or_iff_not_imp_left.mpr (fun hn => ?_)
    exact fun q hq => (dichotomy r (x,q)).resolve_left (fun h => hn ⟨q,hq,h⟩)
  · let S' := {x ∈ r.region | ∃ q ∈ S, Pass r (x,q)}
    have back (x) (hx : x ∈ S') : r.Travel x.1 (r.depart x.1 x.2) x.2 := by
      obtain ⟨q,hq,h⟩ := hx.2
      exact pass p hx.1 hq h
    have d : LiftsOn (Function.uncurry r.depart) S' :=
      r.lifts_depart.mono (fun x hx => ⟨hx.1.1.box,_,back x hx⟩)
    exact (r.fare_lifts.comp (LiftsOn.id.fst.pair d)
      (fun x hx => ⟨hx.1.1.box,(back x hx).start⟩)).congr (fun x hx => (back x hx).value.symm)
  · exact (LiftsOn.const 0).congr (fun _ h => (fail p h.1.1 h.2).symm)

/-! ## Transport off the waste -/

abbrev daylight := Ioo 0 r.π.T

def pulse (v s : K) (x : K × Point) := r.value (v,s,x.1) x.2

abbrev Y (v s : K) := charVec (r.H v s)

/-- The derivative in the travel direction. -/
def rate (v s : K) (x : K × Point) := difZ (r.pulse v s) x (1,r.Y v s x.2)

variable {y b : Point} {v s t : K}

omit [Tools] in
lemma near {a b : K} (ht : t ∈ Ioo a b) : NearZ t (Ioo a b) := by
  obtain ⟨p,hp⟩ := exists_low (sub_pos.mpr ht.1).ne'
  obtain ⟨q,hq⟩ := exists_low (sub_pos.mpr ht.2).ne'
  refine ⟨max p q,fun u hu => ?_⟩
  have h₁ := (mem_disc.mp hu).abs_lt (hp.mono (le_max_left _ q))
  have h₂ := (mem_disc.mp hu).abs_lt (hq.mono (le_max_right p _))
  rw [abs_of_pos (sub_pos.mpr ht.1),abs_lt] at h₁
  rw [abs_of_pos (sub_pos.mpr ht.2),abs_lt] at h₂
  exact ⟨by karith [h₁.1],by karith [h₂.2]⟩

lemma hol_pulse (v) (hs : Price 0 s) (ht : t ∈ r.daylight) (hy : y ∈ band) :
    HolAt (r.pulse v s) (t,y) := by
  refine Hol.atZ ?_ ((NearZ.disc r.width _).inter
    ((near ht).prod ((NearZ.disc 0 y).mono (disc_subset_band hy le_rfl))))
  refine (r.hol_value ((v,s,t),y)).comp
    (((Hol.const v).pair ((Hol.const s).pair Hol.id.fst)).pair Hol.id.snd) ?_
  rintro ⟨t',y'⟩ ⟨h,it,iy⟩
  refine ⟨?_,⟨hs,Ioo_subset_Icc_self it⟩,iy⟩
  rw [disc_prod] at h
  rw [disc_prod,disc_prod _ (v,s,t),disc_prod _ (s,t)]
  exact ⟨⟨mem_disc_self,mem_disc_self,h.1⟩,h.2⟩

lemma hol_Y (v) (hs : Price 0 s) (hy : y ∈ band) : HolAt (r.Y v s) y :=
  ((r.surface.hol_char ((v,s,0),y) ⟨⟨hs,Price.zero⟩,hy⟩).at_disc mem_disc_self).comp
    ((HolAt.const (v,s,0)).pair .id)

lemma hol_rate (v) (hs : Price 0 s) (ht : t ∈ r.daylight) (hy : y ∈ band) :
    HolAt (r.rate v s) (t,y) :=
  ((r.hol_pulse v hs ht hy).holAt_difZ (1,r.Y v s y)).comp
    (f:=fun x : K × Point => (x,(1,r.Y v s x.2))) (x:=(t,y))
    (HolAt.id.pair ((HolAt.const 1).pair ((r.hol_Y v hs hy).comp (f:=Prod.snd) (x:=(t,y)) HolAt.id.snd)))

/-- Along a ray followed until its first release time the value stays
constant. Differentiate at any interior point. -/
lemma early_rate {d c : K} {x} (hs : Price 0 s) (hd : d ∈ Ioc 0 r.π.T)
    (g : r.Goes (v,s,d) x) (he : d ≤ r.π.τ v (x 0)) (hc : c ∈ Ioo 0 1) :
    r.rate v s (c*d,x c) = 0 := by
  have before (u : K) (hu : u ∈ Ioo 0 1) : u*d < d :=
    mul_lt_of_lt_one_left hd.1 hu.2
  have e : (fun u => r.pulse v s (u*d,x u)) =ᶠ[nhdsZ c] (fun _ => r.D v (x 0)) :=
    (show ∀ᶠ u in nhdsZ c, u ∈ Ioo 0 1 from mem_nhdsZ.mpr (near hc)).mono fun u hu =>
      ((g.part (Ioo_subset_Icc_self hu)).value).trans (r.fare_start ((before u hu).le.trans he))
  have time : c*d ∈ r.daylight := ⟨mul_pos hc.1 hd.1,(before c hc).trans_le hd.2⟩
  have hol := r.hol_pulse v hs time (g.safe (Ioo_subset_Icc_self hc))
  have path : HasDifZ (fun u => (u*d,x u)) c 1 (d • ((1:K),r.Y v s (x c))) := by
    have fst := (HasDifZ.id (x:=c) (v:=1)).mul (HasDifZ.const d)
    simp only [mul_zero, one_mul, add_zero] at fst
    have snd := SolvesZ.hasDifZ g.flow.toSolvesZ ((near hc).mono Ioo_subset_Icc_self)
    simpa only [Prod.smul_mk,smul_eq_mul,mul_one] using! fst.pair snd
  have eq := ((path.comp hol).congr e).uniq (.const _)
  rw [hol.difZ_dir_smul,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left hd.1.ne'

lemma rate_off_nonzero (hs : Price 0 s) (ht : t ∈ r.daylight)
    (hb : b ∉ r.π.waste v) (hy : y ∈ disc r.w b)
    (hne : r.pulse v s (t,y) ≠ 0) : r.rate v s (t,y) = 0 := by
  obtain ⟨z,h,rfl,-⟩ := r.of_value (a:=(v,s,t)) ⟨hs,Ioo_subset_Icc_self ht⟩ hne
  let d := r.π.τ v z
  have hd : t < d := by
    by_contra! ge
    apply hb (h.waste ge _)
    rw [disc_eq hy]
    exact mem_disc_self
  have pos := ht.1.trans hd
  have early : d ≤ r.π.τ v z + r.π.l := le_add_of_nonneg_right r.perm.l_pos.le
  have ceil := early.trans (r.perm.schedule_ok v z h.band h.haze).2
  have h' : r.Launch (v,s,d) z := ⟨⟨hs,pos.le,ceil⟩,h.band,h.haze,early⟩
  obtain ⟨x,g,e,-⟩ := h'.travel
  have c : t/d ∈ Ioo 0 1 := ⟨div_pos ht.1 pos, (div_lt_one pos).mpr hd⟩
  have reach := (g.part (Ioo_subset_Icc_self c)).arrive
  have rate := r.early_rate hs ⟨pos,ceil⟩ g (by rw [e]) c
  rw [div_mul_cancel₀ _ pos.ne'] at reach rate
  rw [e] at reach
  rwa [reach]

theorem rate_off (hs : Price 0 s) (ht : t ∈ r.daylight)
    (hb : b ∉ r.π.waste v) (hy : y ∈ disc r.w b) (band_y : y ∈ band) :
    r.rate v s (t,y) = 0 := by
  have e : (fun x => r.pulse v s x * r.rate v s x) =ᶠ[nhdsZ (t,y)] fun _ => 0 := by
    filter_upwards [mem_nhdsZ.mpr ((near ht).prod (.disc r.w y))] with x hx
    exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (r.rate_off_nonzero hs hx.1 hb
      (disc_subset hy hx.2)))
  by_cases h : r.pulse v s (t,y) ≠ 0
  · exact r.rate_off_nonzero hs ht hb hy h
  -- At a zero of `pulse`, differentiate pulse ⋅ rate = 0.
  have d := (r.hol_pulse v hs ht band_y).hasDifZ (1,r.Y v s y)
  have q := (r.hol_rate v hs ht band_y).hasDifZ (1,r.Y v s y)
  have eq := ((d.mul q).congr e).uniq (.const _)
  push Not at h
  rw [h,zero_mul,add_zero] at eq
  exact (mul_self_eq_zero.mp eq)

/-! ## Integrating -/

def total (v s : K) (y : Point) := ∫ᶻ t in 0..r.π.T, r.value (v,s,t) y

abbrev measure := boxZ 0 r.π.T

omit [Tools] in
lemma set : r.measure.set = Icc 0 r.π.T := by
  rw [measure,boxZ_set_k,uIcc_of_le r.perm.T_pos.le]

omit [Tools] in
lemma horizon (ht : t ∈ r.measure.set) : t ∈ Icc 0 r.π.T := r.set ▸ ht

lemma slice_lifts (v) (hs : Price 0 s) (hy : y ∈ band) :
    LiftsOn (fun t => r.value (v,s,t) y) r.measure.set :=
  r.value_lifts.comp (((LiftsOn.const v).pair ((LiftsOn.const s).pair .id)).pair (.const y))
    (fun _ ht => ⟨⟨hs,r.horizon ht⟩,hy⟩)

omit [Tools] in
lemma last (v) (hs : Price 0 s) (y) : r.value (v,s,r.π.T) y = 0 := by
  by_contra hn
  obtain ⟨z,h,-,ne⟩ := r.of_value (a:=(v,s,r.π.T)) ⟨hs,r.perm.T_pos.le,le_rfl⟩ hn
  have lt := r.fare_time ne
  dsimp at lt
  karith [lt,(r.perm.schedule_ok v z h.band h.haze).2,r.perm.l_pos]

lemma first (v) (hs : Price 0 s) (hy : y ∈ band) :
    r.value (v,s,0) y = r.D v y := by
  have ha : r.OK (v,s,0) := ⟨hs,le_rfl,r.perm.T_pos.le⟩
  by_cases h : 0 < r.π.haze v y
  · have ok := (r.perm.schedule_ok v y hy h).1
    have launch : r.Launch (v,s,0) y := ⟨ha,hy,h,add_nonneg ok r.perm.l_pos.le⟩
    have tr := launch.travel
    rw [tr.zero_time] at tr
    exact tr.value.trans (r.fare_start ok)
  have d : r.D v y = 0 := by
    by_contra hn
    exact h (lt_of_lt_of_le (by positivity) (r.hazy v y hy hn))
  rw [d]
  by_contra hn
  obtain ⟨z,tr,ne⟩ := r.of_value_ne hn
  have := r.fare_launch ha tr.start ne
  have yz := tr.zero_time
  subst z
  exact h this.haze

omit [Tools] in
lemma nn : 0 ≤ r.width := by unfold width; karith [r.pos]

theorem total_drift (hs : Price 0 s)
    (hb : b ∉ r.π.waste v) (hy : y ∈ disc r.w b) (band_y : y ∈ band) :
    drift (r.H v s) (r.total v s) y = r.D v y := by
  -- Arc in the direction Y.
  let Y := r.Y v s y
  obtain ⟨q,hq⟩ := exists_price Y
  let c := mon (r.width-q)
  have hc : c ≠ 0 := (mon_pos _).ne'
  let w (p : K) := y + p • (c • Y)
  have maps : MapsTo w delta (disc r.width y) :=
    mapsTo_line_disc y (((Price.mon _).smul hq).mono (by karith))
  let f (p t : K) := r.value (v,s,t) (w p)
  have mem : MapsTo w delta band := fun _ hp => disc_subset_band band_y r.nn (maps hp)
  have ai (t : K) (ht : t ∈ r.measure.set) : Arc (fun p => f p t) := by
    have aw : Arc w := (Arc.const y).add (Arc.id.smul (.const _))
    exact r.hol_value ((v,s,t),y) ((Arc.const (v,s,t)).pair aw) (fun p hp =>
      ⟨by rw [disc_prod]; exact ⟨mem_disc_self,maps hp⟩,
       ⟨hs,r.horizon ht⟩, mem hp⟩)
  have hi (p : K) (hp : p ∈ delta) : IntegrableZ (f p) r.measure :=
    (r.slice_lifts v hs (mem hp)).integrableZ
  let g (t : K) := difZ (fun p => f p t) 0 c⁻¹
  have z : (0:K) ∈ delta := by rw [delta_eq_disc]; exact mem_disc_self
  have gi : IntegrableZ g r.measure := integrableZ_difZ_arc _ ai hi z
  have deriv : drift (r.H v s) (r.total v s) y = integralZ r.measure g := by
    have d : HasDifZ (fun p => r.total v s (w p)) 0 c⁻¹ (integralZ r.measure g) :=
      hasDifZ_integralZ_arc _ ai hi z
    calc
      _ = difZ (fun p => r.total v s (w p)) 0 c⁻¹ := by
        change difZ _ _ Y = _
        apply difZ_congr_line
        exact .of_forall fun u => by simp [w,mul_smul,inv_smul_smul₀ hc]
      _ = _ := d.difZ
  -- Now FTC along the full time interval, using only interior transport.
  let u (t : K) := r.value (v,s,t) y
  rw [deriv]
  calc
    _ = -u r.π.T - -u 0 := by
      refine integralZ_eq_sub (f:=fun t => -u t) ?_ ?_ ?_
      · rw [← boxZ_set_k]; exact (r.slice_lifts v hs band_y).neg
      · rw [← boxZ_set_k]; exact gi.lifts
      rw [uIoo_of_le r.perm.T_pos.le]
      intro t ht
      have hol := r.hol_pulse v hs ht band_y
      have eq : difZ (r.pulse v s) (t,y) (1,(0:Point)) + g t = 0 := by
        have e : g t = difZ (r.pulse v s) (t,y) (0,Y) := by
          apply difZ_congr_line
          exact .of_forall fun u => by simp [pulse,f,w,mul_smul,inv_smul_smul₀ hc]
        rw [e,← hol.difZ_dir_add,Prod.mk_add_mk,add_zero,zero_add]
        exact r.rate_off hs ht hb hy band_y
      rw [← neg_eq_of_add_eq_zero_right eq]
      exact (((HasDifZ.id (x:=t) (v:=1)).pair (.const y)).comp (g:=r.pulse v s) hol).neg
    _ = _ := by unfold u; rw [r.last v hs,r.first v hs band_y]; ring

lemma Symmetry.total {r : Request} {c k v' : K} (h : r.Symmetry c k v v') (hs : Price 0 s)
    (y : Point) : r.total v' s (move c k y) = k * r.total v s y := by
  rw [Request.total, Request.total, ← integralZ_const_mul]
  exact integralZ_congr (fun _ ht => h.value ⟨hs,r.horizon ht⟩ y)

/-- Homogeneous extension of the integrated transport. -/
def gen (v s : K) (y : Point) :=
  size y.2 * r.total v s (zoom (size y.2)⁻¹ y)

lemma gen_conic (v s) : Conic (r.gen v s) := by
  intro y _ k hk
  unfold gen
  have e : size (zoom k y).2 = k * size y.2 := by
    rw [zoom,Cart.size_smul,abs_of_pos hk]
  rw [e,← zoom_mul,mul_inv_rev,mul_assoc,mul_assoc,inv_mul_cancel₀ hk.ne',mul_one]

lemma agree (v) (hs : Price 0 s) (hy : y ∈ band) :
    r.gen v s y = r.total v s y := by
  have k := (Search.band_size y).mp hy
  have pos := lt_of_le_of_ne (Cart.size_nonneg _) k.low.ne_zero.symm
  have e := r.scale v (inv_pos.mpr pos) (by simpa using k.inv)
  rw [gen,← move_zero,e.total hs,mul_inv_cancel_left₀ pos.ne']

lemma gen_shift {c v'} (h : r.Symmetry c 1 v v') (hs : Price 0 s) (y) :
    r.gen v' s (shift c y) = r.gen v s y := by
  rw [gen,show (shift c y).2 = y.2 from rfl,zoom_shift,← move_one,h.total hs,one_mul,gen]

abbrev BasePt := K × K × Point

omit [Tools] in
lemma strips_disc {x : BasePt} (hx : x ∈ strips) : disc r.width x ⊆ strips := by
  intro y hy
  have h := (mem_disc.mp hy).snd
  have hp := (h.fst.price.mono r.nn).add hx.1
  exact ⟨by simpa using hp, disc_subset_band hx.2 r.nn h.snd⟩

def atTime (x : BasePt) (t : K) : Ticket := ((x.1,x.2.1,t),x.2.2)

omit [Tools] in
lemma region_atTime {x} (hx : x ∈ strips) (ht : t ∈ r.measure.set) :
    atTime x t ∈ r.region := ⟨⟨hx.1,r.horizon ht⟩,hx.2⟩

abbrev margin := r.p - r.w

theorem streams : Streams r.width r.margin r.gen where
  conic _ _ _ := r.gen_conic _ _
  paid v s hs y hy := by
    rw [r.agree v hs hy, margin,sub_eq_add_neg,add_comm]
    exact price_integralZ_finite (μ:=r.measure)
      (by rw [measure,boxZ_mass_k,sub_zero]; exact r.perm.T_price.mono (neg_le_neg r.le))
      (r.slice_lifts v hs hy) (fun _ _ => r.value_price _ _)
  lifts := by
    have i : LiftsOn (Function.uncurry atTime) (strips ×ˢ r.measure.set) :=
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd)).pair
        LiftsOn.id.fst.snd.snd
    have tot : LiftsOn (unpack r.total) strips :=
      LiftsOn.integralZ (μ:=r.measure) (f:=fun x t => Function.uncurry r.value (atTime x t))
        (r.value_lifts.comp i (fun _ hx => r.region_atTime hx.1 hx.2))
        (.of_compact r.measure.compact_set _ _)
    exact tot.congr (fun x hx => (r.agree _ hx.1 hx.2).symm)
  hol x hx := by
    have tot : Hol (unpack r.total) (disc r.width x) := by
      refine hol_integralZ (μ:=r.measure) (f:=fun x t => Function.uncurry r.value (atTime x t)) ?_ ?_
      · intro t ht
        have i : Hol (fun y => atTime y t) (disc r.width x) :=
          (Hol.id.fst.pair (Hol.id.snd.fst.pair (.const t))).pair Hol.id.snd.snd
        refine (r.hol_value (atTime x t)).comp i (fun y hy => ⟨?_,r.region_atTime
          (r.strips_disc hx hy) ht⟩)
        have h := mem_disc.mp hy
        unfold atTime
        rw [disc_prod,disc_prod _ (x.1,x.2.1,t),disc_prod _ (x.2.1,t)]
        exact ⟨⟨h.fst,h.snd.fst,mem_disc_self⟩,h.snd.snd⟩
      · intro y hy
        have h := r.strips_disc hx hy
        exact (r.slice_lifts y.1 h.1 h.2).integrableZ
    exact tot.congr (fun y hy => by
      have h := r.strips_disc hx hy
      exact (r.agree _ h.1 h.2).symm)

lemma off_route (hs : Price 0 s) (hb : b ∈ band) (hr : b ∉ r.π.route v) (hy : y ∈ disc r.w b) :
    r.gen v s y = 0 := by
  rw [r.agree _ hs (disc_subset_band hb r.pos.le hy)]
  refine (integralZ_congr ?_).trans (integralZ_zero r.measure)
  intro t ht
  by_contra hn
  apply hr (r.value_route (a:=(v,s,t)) ⟨hs,r.horizon ht⟩ hn _)
  rw [disc_eq hy]; exact mem_disc_self

lemma transported (hs : Price 0 s) (hb : b ∈ band) (hw : b ∉ r.π.waste v) (hy : y ∈ disc r.w b) :
    Plate.error (r.H v) (r.gen v) s y = 0 := by
  have hz := disc_subset_band hb r.pos.le hy
  have e : r.gen v s =ᶠ[nhdsZ y] r.total v s := by
    filter_upwards [disc_mem_nhdsZ 0] with x hx
    exact r.agree _ hs (disc_subset_band hz le_rfl hx)
  have d : ds (r.H v) s y = r.D v y := by
    have := ((HasDifZ.const ((r.P v).target y)).add
      ((HasDifZ.id (x:=s) (v:=1)).mul (.const (r.D v y)))).difZ
    simpa using! this
  rw [Plate.error,d,← r.total_drift hs hw hy hz]
  unfold drift
  rw [difZ_congr e,sub_self]

/-! ## Carrying the plate -/

lemma lifts_H (v) : LiftsOn (Function.uncurry (r.H v)) strip :=
  r.surface.lifts.comp
    (((LiftsOn.const v).pair (LiftsOn.id.fst.pair (.const 0))).pair LiftsOn.id.snd)
    (fun _ hx => ⟨⟨hx.1,Price.zero⟩,hx.2⟩)

lemma hol_H (v) : ∀ x ∈ strip, HolAt (Function.uncurry (r.H v)) x :=
  fun x hx =>
    ((r.surface.hol ((v,x.1,0),x.2) ⟨⟨hx.1,Price.zero⟩,hx.2⟩).at_disc mem_disc_self).comp
      (f:=fun x : K × Point => ((v,x.1,0),x.2)) (x:=x)
      (((HolAt.const v).pair (HolAt.id.fst.pair (.const 0))).pair HolAt.id.snd)

omit [Tools] in
lemma rigid_zero (c : K) (z : Point) : rigid c 0 z = shift c z := by
  have h (x : KV 4) : AxK.rot 0 x = x := by
    simp [AxK.rot]
  simp [rigid,rot,h]

def new : Suite K := fun v => carry (r.P v) (r.gen v) 0 1

omit [Tools] in
lemma wide : r.w ≤ r.width := by unfold width; karith [r.pos]

omit [Tools] in
lemma room : 100 * r.width ≤ r.margin := by unfold width margin; karith [r.gap,r.pos]

variable [CarryTheory]

lemma result (v) : Carried r.width r.margin (r.P v) (r.gen v) 0 :=
  carried (r.pos.trans_le r.wide) r.room ((r.works.valid v).mono r.wide) (r.streams.at_v v)
    Price.zero

theorem exact_target (hb : b ∈ band) (hw : b ∉ r.π.waste v) :
    (r.new v).target b = (r.P v).target b + r.D v b := by
  suffices h : (r.new v).target b = r.H v 1 b by simpa [H] using h
  refine eq_of_price (fun e => ?_)
  have out : Fits (r.new v) (r.H v 1) e (disc r.w b) := by
    refine (r.result v).fits Price.one hb r.pos.le
      (by karith [r.room,r.wide,r.pos]) (r.lifts_H v) (r.hol_H v) ?_ ?_
    · intro s hs y hy
      rw [r.transported hs hb hw hy]; exact Price.zero
    · intro y _
      rw [H,zero_mul,add_zero,sub_self]; exact Price.zero
  exact out b mem_disc_self

theorem stays_zero (hb : b ∈ band) (hr : b ∉ r.π.route v)
    (h : ∀ᶠ y in nhdsZ b, (r.P v).S y = 0) :
    (r.new v).S b = 0 := by
  have d : dp (r.P v).S b = 0 := by
    funext i
    rw [dp,difZ_congr (g:=fun _ => 0) h,difZ_const]
    rfl
  have e : dst (r.P v).S b = b := by
    refine Prod.ext ?_ rfl
    funext i
    cases i using Fin.cases <;> simp [dst,d]
  have val := of_eventually_nhdsZ h
  refine ((r.result v).kept Price.one (band_subset_slit hb) ?_).trans val
  rw [e]
  intro s hs
  filter_upwards [disc_mem_nhdsZ r.w] using fun _ hy => r.off_route hs hb hr hy

theorem period (a c : K) (hp : Stays r.P a c) (hd : Holds r.D a c)
    (ht : Holds r.π.τ a c) : Stays r.new a c where
  graph := hp.graph
  mix := by
    intro v z hz
    have l : Alike c 0 (r.P v) (r.P (v+a)) :=
      ⟨fun _ h => by rw [rigid_zero]; exact hp.mix v h,
       fun _ h => by rw [rigid_zero]; exact hp.graph v h⟩
    have e := (r.works.valid v).read.equiv (r.works.valid _) l
    have symm : r.Symmetry c 1 v (v+a) :=
      ⟨one_pos,ExactPrice.one,fun _ h => by
        rw [move_one,← rigid_zero,e _ (band_subset_slit h),one_mul],
       fun _ h => by rw [move_one,hd v (band_subset_slit h),one_mul],
       fun _ h => by rw [move_one,ht v (band_subset_slit h)]⟩
    rw [← rigid_zero]
    exact carry_equiv (r.pos.trans_le r.wide) r.room Price.zero Price.one
      ((r.works.valid v).mono r.wide) ((r.works.valid (v+a)).mono r.wide)
      (r.streams.at_v _) (r.streams.at_v _) l.mix
      (fun _ hs _ _ => by rw [rigid_zero]; exact r.gen_shift symm hs _) z hz

theorem new_works : Works (10^8*r.w) r.new :=
  (carry_works (r.pos.trans_le r.wide) r.room Price.zero Price.one (r.works.mono r.wide)
    r.streams).mono (by unfold width; karith [r.pos])

omit [Tools] [CarryTheory] in
lemma budget : r.p - 10^8*r.w ≤ r.margin - 10*r.width := by
  unfold width margin; karith [r.pos]

end Request

omit [Zoom] in
theorem provide [Plate.Theory] [CarryTheory] [SolveTheory] [GenericTheory]
    [IntegrationTheory] [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory] :
    Incidence.Theory where
  repair := by
    intro _ b w p N π P D perm le gap nom works fit joint paid hazy
    let r : Request := ⟨b,w,p,N,π,P,D,perm,le,gap,nom,works,fit,joint,paid,hazy⟩
    have : Tools := by constructor <;> infer_instance
    exact ⟨r.new,r.new_works,fun _ => rfl,
      fun v => ((r.result v).change_S Price.one).mono r.budget,
      fun v => ((r.result v).change_target Price.one).mono r.budget,
      fun _ _ => r.exact_target,
      fun _ _ => r.stays_zero,
      r.period⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Incidence.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Incidence
