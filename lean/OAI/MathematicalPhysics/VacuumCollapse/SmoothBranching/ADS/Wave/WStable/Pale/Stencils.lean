module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale.Kinetic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# The ordered quartet and the two-slot stencil

We expand between two slot probes. The normal form is in terms of
a booked direct part and a residual exchange coefficient. We use
the AF sideband estimates.

For context and comparison with ADS (stability of the primary).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

/-!
## The direct/exchange split of the bare Hessian

Expand into ordered four-slot interactions. A helicity slot is now
just a polarized packet. All four slots are on two (possibly equal)
carriers, with a ket and a bra on each.

The fine asymptotics are naturally for *booked* interactions, not
the raw ones: we want the transfers in the two ket-bra dyads to act
with **independent helicity signs**, even for dyads on the same
carrier. To do this one slightly formal but exact piece of algebra
is useful. Up to mismatches (which will cost us six powers of the
packet thickness, before taking differences), replacing raw by
booked introduces an error **antisymmetric** in the two kets (also
in the two bras), on a single carrier. Thus:

* In the block acting between positive slots, when both kets are on
  one carrier, the errors introduced in direct and exchange
  cancel.
* Between positive and negative slots the error vanishes outright:
  two of the slots are stationary and identical in this case.

This is important not only for vanishing at zero shift but for estimates
through two differences.

The main conclusion is a formula for the basic matrix elements
(`opening`). As well we have the properties of the **booked direct**
pairing: Hermitian, independent of parity, very small on one seed
at shift zero.
-/

section
open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate

/-! ### Notation for errors -/

section

variable [Zoom]

def Blur (p : ℝ) (x y : KC) : Prop := Price p (x - y)

scoped notation:50 x:51 " =[∼" p "] " y:51 => Blur p x y

variable {p q : ℝ} {x x' y y' z : KC}

namespace Blur

lemma price (h : x =[∼p] y) : Price p (x - y) := h

lemma mono (h : x =[∼p] y) (e : q ≤ p) : x =[∼q] y := h.price.mono e

lemma zero_iff : x =[∼p] 0 ↔ Price p x := by simp [Blur]

@[refl] lemma rfl : x =[∼p] x := by simp [Blur]

lemma exact (e : x = y) : x =[∼p] y := e ▸ rfl

@[symm] lemma symm (h : x =[∼p] y) : y =[∼p] x := by
  simpa only [Blur, neg_sub] using h.price.neg

lemma trans (h : x =[∼p] y) (j : y =[∼p] z) : x =[∼p] z := by
  simpa only [Blur, sub_add_sub_cancel] using h.price.add j.price

instance : _root_.Trans (Blur p) (Blur p) (Blur p) := ⟨trans⟩

lemma add (h : x =[∼p] y) (j : x' =[∼p] y') : x + x' =[∼p] y + y' := by
  rw [Blur, add_sub_add_comm]; exact h.price.add j.price

lemma sub (h : x =[∼p] y) (j : x' =[∼p] y') : x - x' =[∼p] y - y' := by
  rw [Blur, sub_sub_sub_comm]; exact h.price.sub j.price

lemma sum {ι : Type} {f g : ι → KC} {s : Finset ι} (h : ∀ i ∈ s, f i =[∼p] g i) :
    ∑ i ∈ s, f i =[∼p] ∑ i ∈ s, g i := by
  rw [Blur, ← Finset.sum_sub_distrib]; exact Price.sum h

lemma flip (h : x =[∼p] y) : conj x =[∼p] conj y := by
  rw [Blur, ← map_sub]
  zprice [h.price]

lemma scale {a : K} (h : x =[∼p] y) (ha : Price q a) : a • x =[∼q + p] a • y := by
  rw [Blur, ← smul_sub]; exact ha.smul h.price

lemma scale0 {a : K} (h : x =[∼p] y) (ha : Price 0 a) : a • x =[∼p] a • y :=
  (h.scale ha).mono (by simp)

lemma eqn (h : x =[∼p] y) (e : y = z) : x =[∼p] z := e ▸ h

end Blur

end

/-! ### Ordered interactions -/

section
open scoped ZoomCalc.KRing
variable [Zoom]

lemma Rscale (a : K) (x : Rad) : (a : KC) • x = a • x := IsScalarTower.algebraMap_smul KC _ _

lemma af_scale_fst (a : K) (x y z : Rad) :
    afOrder 0 (a • x) y z = a • afOrder 0 x y z := by
  rw [← Rscale, afOrder_smul_fst, Rscale]

lemma af_zero_fst (y z : Rad) : afOrder 0 0 y z = 0 := by
  simpa using af_scale_fst 0 0 y z

lemma af_scale_snd (a : K) (x y z : Rad) :
    afOrder 0 x (a • y) z = a • afOrder 0 x y z := by
  rw [← Rscale, afOrder_smul_snd, Rscale]

lemma af_zero_snd (x z : Rad) : afOrder 0 x 0 z = 0 := by
  simpa using af_scale_snd 0 x 0 z

lemma af_scale_thd (a : K) (x y z : Rad) :
    afOrder 0 x y (a • z) = a • afOrder 0 x y z := by
  rw [← Rscale, afOrder_smul_thd, KC.conj_ofK, Rscale]

lemma af_zero_thd (x y : Rad) : afOrder 0 x y 0 = 0 := by
  simpa using af_scale_thd 0 x y 0

lemma quartet_sum (x y z w : Fin 2 → Rad) :
    afO 0 (∑ j, x j) (∑ j, y j) (∑ j, z j) (∑ j, w j) =
      ∑ a, ∑ b, ∑ c, ∑ d, afO 0 (x a) (y b) (z c) (w d) := by
  simp only [afO, Fin.sum_univ_two, afOrder_add_fst, afOrder_add_snd, afOrder_add_thd,
    kip2_add_right, kip2_add_left]
  abel

lemma booked_scale (i j) (a b c d : K) (x y z w : Rad) :
    Sideband.booked i j (a • x) (b • y) (c • z) (d • w) =
      (a * c * (b * d)) • Sideband.booked i j x y z w := by
  simp only [Sideband.booked, afO, af_scale_fst, af_scale_snd, af_scale_thd, kip2_real_left,
    kip2_real_right]
  split <;> kring

lemma booked_flip [AFTheory] (i j) {x y z w : Rad} (hx : SoftZ x) (hy : SoftZ y)
    (hz : SoftZ z) (hw : SoftZ w) :
    conj (Sideband.booked i j x y z w) = Sideband.booked i j z w x y := by
  rw [Sideband.booked, Sideband.booked, map_add, afO_conj hx hy hz hw]
  split
  · rw [afO_conj hy hx hz hw, afO_swap hz hw hy hx]
  rw [map_zero]

end

/-! ### Helicity rerouting -/

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- A slot on a given carrier. -/
structure Packet (i : Side) where
  k : K
  b : Bool
  u : Profile

variable {i j : Side}

def Packet.full (x : Packet i) := wavelet i x.k x.b x.u

/-- One helicity piece of the packet. -/
def Packet.hel (x : Packet i) (a : Fin 2) := pack i x.k a (pol x.b a x.u)

structure Packet.Ok (x : Packet i) : Prop where
  good : GoodK x.k
  fit : Sideband.Fit x.u

/-- The full ordered interaction at zero detuning. -/
def raw (x : Packet i) (y : Packet j) (z : Packet i) (w : Packet j) : KC :=
  afO 0 x.full y.full z.full w.full

/-- Matching part. -/
def ticket (x : Packet i) (y : Packet j) (z : Packet i) (w : Packet j) : KC :=
  ∑ a, ∑ b, Sideband.booked (key i a) (key j b) (x.hel a) (y.hel b) (z.hel a) (w.hel b)

/-- Discrepancy of raw versus matching, other than negligible terms. -/
def reroute (x : Packet i) (y : Packet j) (z : Packet i) (w : Packet j) : KC :=
  ∑ a, ∑ b, if i = j ∧ a ≠ b then
    afO 0 (x.hel a) (y.hel b) (z.hel b) (w.hel a) -
      afO 0 (y.hel b) (x.hel a) (z.hel a) (w.hel b)
  else 0

lemma reroute_far (e : i ≠ j) (x : Packet i) (y : Packet j) (z : Packet i) (w : Packet j) :
    reroute x y z w = 0 := by simp [reroute, e]

lemma reroute_zero (x z w : Packet i) : reroute x x z w = 0 := by
  simp [reroute, Fin.sum_univ_two]

variable [Rotor] [Through] [FanTheory] [Blue] [QuadTheory]
variable {x z : Packet i} {y w : Packet j}

lemma Packet.Ok.sum (hx : x.Ok) : x.full = ∑ a, x.hel a := split_ray i hx.good _ hx.fit.band

variable [Kinematics] [TubeTheory]

lemma Packet.Ok.nice (hx : x.Ok) : RadNice x.full := wavelet_nice i hx.good _ hx.fit.band

lemma Packet.Ok.soft (hx : x.Ok) (a : Fin 2) : SoftZ (x.hel a) :=
  (pack_nice i hx.good a (pol_band hx.fit.band _ _)).ess.1

variable [AFTheory]

lemma raw_swap (hx : x.Ok) (hy : y.Ok) (hz : z.Ok) (hw : w.Ok) :
    raw x y z w = raw y x w z :=
  afO_swap hx.nice.ess.1 hy.nice.ess.1 hz.nice.ess.1 hw.nice.ess.1 0

lemma ticket_flip (hx : x.Ok) (hy : y.Ok) (hz : z.Ok) (hw : w.Ok) :
    conj (ticket x y z w) = ticket z w x y := by
  simp only [ticket, map_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    booked_flip _ _ (hx.soft a) (hy.soft b) (hz.soft a) (hw.soft b)

lemma reroute_cancel {y w : Packet i} (hx : x.Ok) (hy : y.Ok) (hz : z.Ok) (hw : w.Ok) :
    reroute x y z w + reroute x y w z = 0 := by
  simp only [reroute, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  split
  · rw [afO_swap (hx.soft a) (hy.soft b) (hz.soft b) (hw.soft a),
      afO_swap (hy.soft b) (hx.soft a) (hz.soft a) (hw.soft b)]
    abel
  rw [add_zero]

end

lemma two_routes [Zoom] {p} (a b : Fin 2) (Q : Prop) [Decidable Q]
    (F : Fin 2 → Fin 2 → KC) (hne : Q → a ≠ b)
    (h : ∀ c d, ¬ (c = a ∧ d = b) → ¬ (Q ∧ c = b ∧ d = a) → Price p (F c d)) :
    ∑ c, ∑ d, F c d =[∼p] F a b + (if Q then F b a else 0) := by
  let R := if Q then F b a else (0 : KC)
  have e : ∑ c, ∑ d, F c d =[∼p] ∑ c, ∑ d,
      ((if c = a ∧ d = b then F a b else 0) +
        (if c = b ∧ d = a then R else 0)) := by
    refine Blur.sum fun c _ => Blur.sum fun d _ => ?_
    split
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      by_cases t : Q
      · rw [ite_eq_right (fun he => hne t he.1), add_zero]
      simp [R, t, Blur]
    next h₁ =>
      rw [zero_add]
      by_cases t : Q ∧ c = b ∧ d = a
      · obtain ⟨q, rfl, rfl⟩ := t
        simp [R, q, Blur]
      apply (Blur.zero_iff.mpr (h c d h₁ t)).eqn
      split
      next s => exact (ite_eq_right (fun q => t ⟨q, s⟩)).symm
      rfl
  refine e.eqn ?_
  have pick (a b : Fin 2) (x : KC) : ∑ c, ∑ d, (if c = a ∧ d = b then x else 0) = x := by
    fin_cases a <;> fin_cases b <;> simp
  simp only [Finset.sum_add_distrib, pick, R]

section

variable [Request] [Design] [Block]

lemma law [SidebandTheory] : Sideband.Law (1 - a₀) plume :=
  SidebandTheory.law expense_high (by kgrow []) plume_pos plume_price

variable [Book] [Loom] [Prime] [Blue]
variable {i j : Side} {x z : Packet i} {y w : Packet j}

lemma mismatch {a b c d}
    (h : ¬ (c = a ∧ d = b)) (g : ¬ ((i = j ∧ a ≠ b) ∧ c = b ∧ d = a)) :
    Sideband.Mismatch (key i a) (key j b) (key i c) (key j d) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · by_contra! e
    exact h ⟨congrArg Sideband.Key.hel e.1.symm, congrArg Sideband.Key.hel e.2.symm⟩
  by_contra! e
  have cb : c = b := congrArg Sideband.Key.hel e.2.symm
  have da : d = a := congrArg Sideband.Key.hel e.1.symm
  exact g ⟨⟨line_inj (congrArg Sideband.Key.L e.1),
    fun ab => h ⟨cb.trans ab.symm, da.trans ab⟩⟩, cb, da⟩

variable [Rotor] [Through] [FanTheory] [QuadTheory] [PoseTheory] [SidebandTheory]

theorem split (hx : x.Ok) (hy : y.Ok) (hz : z.Ok) (hw : w.Ok) :
    raw x y z w =[∼6 * (1 - a₀)] ticket x y z w + reroute x y z w := by
  rw [raw, hx.sum, hy.sum, hz.sum, hw.sum, quartet_sum]
  simp only [ticket, reroute, ← Finset.sum_add_distrib]
  refine Blur.sum fun a _ => Blur.sum fun b _ => ?_
  refine (two_routes a b (i = j ∧ a≠b) _ And.right ?_).eqn ?_
  · intro c d n m
    dsimp only [Packet.hel]
    rw [pack_eq, pack_eq, pack_eq, pack_eq]
    exact law.mismatch (ok i a hx.good) (ok j b hy.good) (ok i c hz.good) (ok j d hw.good)
      (spaced ..) (mismatch n m)
      (pol_fit hx.fit _ _) (pol_fit hy.fit _ _) (pol_fit hz.fit _ _) (pol_fit hw.fit _ _)
  · have e : ((key i a).L = (key j b).L ∧ (key i a).hel ≠ (key j b).hel) ↔ (i = j ∧ a ≠ b) :=
      and_congr line_inj.eq_iff Iff.rfl
    simp only [Sideband.booked, e]
    split <;> abel

end

/-! ### Direct part -/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

def slot (i : Side) (k : K) (b : Bool) (u : Profile) : Packet i := ⟨k, b, u⟩

/-- At frequency center in the even stationary profile. -/
def seedPacket (i) : Packet i := slot i 0 true (seed i)

omit [Loom] [Prime] in
lemma slot_ok {k u} (hk : GoodK k) (hu : Sideband.Fit u) (i b) : (slot i k b u).Ok := ⟨hk, hu⟩

variable {i j : Side}

def Packet.flat (x : Packet i) (a) := pack i x.k a (pol true a x.u)

lemma Packet.sign (x : Packet i) (a) : x.hel a = Pale.sign x.b a • x.flat a := by
  rw [hel, pol_sign, LinearMap.map_smul_of_tower]; rfl

lemma ticket_exp (x : Packet i) (y : Packet j) (z : Packet i) (w : Packet j) :
    ticket x y z w = ∑ a, ∑ b, (sign (x.b == z.b) a * sign (y.b == w.b) b) •
      Sideband.booked (key i a) (key j b) (x.flat a) (y.flat b) (z.flat a) (w.flat b) := by
  simp_rw [ticket, Packet.sign, booked_scale, sign_mul]

lemma ticket_pol (k b u v) (y w : Packet j) :
    ticket (slot i k b u) y (slot i k b v) w =
      ticket (slot i k true u) y (slot i k true v) w := by
  simp only [ticket_exp, Packet.flat, slot, BEq.rfl]

variable [Through]

/-- Direct term of the carrier equations. -/
def directOp (i : Side) (x : Rad) := kin 0 i x + ∑ j, afOrder 0 x (X j) (X j)

/-- Kinetic plus stationary-frequency shift. -/
def kinSlot (i : Side) (k : K) (b : Bool) (u v : Profile) :=
  kip2 (wavelet i k b v) (kin 0 i (wavelet i k b u))

/-- Booked direct matrix element; `u` ket and `v` bra. -/
def direct (i : Side) (k : K) (u v : Profile) :=
  kinSlot i k true u v +
    ∑ j, vol j ^ 2 • ticket (slot i k true u) (seedPacket j) (slot i k true v) (seedPacket j)

lemma directOp_scale [MomentTheory] [PrimeLaws] (i) {x} (hx : RadNice x) (a : K) :
    directOp i (a • x) = a • directOp i x := by
  simp only [directOp, kin, dens_scale pot_reg hx, af_scale_fst, ← Finset.smul_sum, smul_add,
    smul_sub, smul_comm (speed i) a]

variable [Rotor] [FanTheory] [Blue] [QuadTheory]

lemma X_seedPacket (i) : X i = vol i • (seedPacket i).full := by
  rw [packet_X, LinearMap.map_smul_of_tower]
  rfl

lemma raw_X_pair (x z : Packet i) (j) :
    kip2 z.full (afOrder 0 x.full (X j) (X j)) =
      vol j ^ 2 • raw x (seedPacket j) z (seedPacket j) := by
  rw [X_seedPacket, af_scale_snd, af_scale_thd, kip2_real_right, kip2_real_right, smul_smul, sq]
  rfl

lemma kinSlot_id {k} (hk : GoodK k) (i b) {u v} (hu : Band 0 u) (hv : Band 0 v) :
    kinSlot i k b u v =
      kip2 (wavelet i k b v) (mADens (fun n => pot 0 n) (wavelet i k b u)) -
      (plank * speed i) • kip2 v u := by
  rw [kinSlot, kin, kip2_sub_right, kip2_real_right]
  congr 1
  rw [wavelet_eq, wavelet_eq, kip2_real_left, kip2_real_right, kip2_ray i hk b hv hu,
    smul_smul plume, plank, sq, smul_smul, mul_comm]

variable [KIPTheory] [IntegrationTheory]

lemma seedPacket_ok (i) : (seedPacket i).Ok := slot_ok .zero (seed_fit i) i true

variable [TubeTheory] [Kinematics] [MomentTheory] [PrimeLaws]

lemma directOp_seedPacket (i) : directOp i (seedPacket i).full = 0 := by
  have e : directOp i (X i) = 0 := FanTheory.equilibrium 0 i
  rw [X_seedPacket, directOp_scale i (seedPacket_ok i).nice] at e
  exact (smul_eq_zero.mp e).resolve_left (vol_price i).ne_zero

lemma direct_flip [AFTheory] {k} (hk : GoodK k) (i) {u v} (hu : Sideband.Fit u)
    (hv : Sideband.Fit v) :
    conj (direct i k u v) = direct i k v u := by
  rw [direct, direct, map_add, map_sum]
  congr 1
  · rw [kinSlot_id hk _ _ hu.band hv.band, kinSlot_id hk _ _ hv.band hu.band,
      adj pot_reg (wavelet_nice i hk true hv.band) (wavelet_nice i hk true hu.band),
      map_sub, flip_ksmul, kip2_conj_symm, kip2_conj_symm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [flip_ksmul, ticket_flip (slot_ok hk hu i true) (seedPacket_ok j)
    (slot_ok hk hv i true) (seedPacket_ok j)]

variable [ArcTheory] [PoseTheory] [SidebandTheory]

omit [TubeTheory] in
theorem directOp_direct {k} (hk : GoodK k) (i b) {u v} (hu : Sideband.Fit u)
    (hv : Sideband.Fit v) :
    kip2 (wavelet i k b v) (directOp i (wavelet i k b u)) =[∼6 * (1 - a₀)]
      direct i k u v +
        vol i ^ 2 • reroute (slot i k b u) (seedPacket i) (slot i k b v) (seedPacket i) := by
  have s : kinSlot i k b u v = kinSlot i k true u v := by
    simp_rw [kinSlot_id hk i _ hu.band hv.band, kinetic_diag i hk _ hv.band hu.band pot_reg]
  let x := slot i k b u
  let z := slot i k b v
  have B j := (split (slot_ok hk hu i b) (seedPacket_ok j)
      (slot_ok hk hv i b) (seedPacket_ok j)).scale0
    (show Price 0 (vol j ^ 2) by zprice [vol_price j])
  rw [directOp, kip2_add_right, kip2_sum_right, ← kinSlot, s, direct, add_assoc]
  refine Blur.rfl.add ?_
  change ∑ j, kip2 z.full (afOrder 0 x.full (X j) (X j)) =[∼_] _
  simp_rw [raw_X_pair]
  refine (Blur.sum (fun j _ => B j)).eqn ?_
  simp only [smul_add, ticket_pol (b := b), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · exact fun j _ e => by rw [reroute_far (Ne.symm e), smul_zero]
  simp

lemma direct_center (i) {v} (hv : Sideband.Fit v) :
    Price (6 * (1 - a₀)) (direct i 0 (seed i) v) := by
  have h := (directOp_direct .zero i true (seed_fit i) hv).symm
  rw [show wavelet i 0 true (seed i) = (seedPacket i).full from rfl,
    directOp_seedPacket, kip2_zero_right,
    ← seedPacket, reroute_zero, smul_zero, add_zero] at h
  exact Blur.zero_iff.mp h

end

/-! ### Testing one slot -/

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]

def lone (i : Side) (t : Bool) (u : Profile) : Side → Profile :=
  if t then Pi.single i u else 0

/-- An elementary excitation on either the positive or the
negative slot of one carrier. -/
def hit (k : K) (b : Bool) (i : Side) (t : Bool) (u : Profile) : pins.V :=
  liftPair k b (lone i t u) (lone i (!t) u)

variable [Through]

/-- Matrix element at zero detuning; first ket, then bra. -/
def entry (k : K) (b : Bool) (v w : pins.V) : KC := w.ip (H 0 k b v)

variable [FanTheory] [Blue] [QuadTheory] {k : K} {u : Profile}

lemma cast_hit (hk : GoodK k) (b i t) (hu : Band 0 u) :
    Cast k b (hit k b i t u) (lone i t u) (lone i (!t) u) := by
  have g (t j) : Band 0 (lone i t u j) := by
    cases t
    · exact .zero
    by_cases e : j = i
    · simpa [lone, e] using hu
    rw [lone, ite_eq_left rfl, Pi.single_eq_of_ne e]; exact .zero
  exact cast_lift hk b (g _) (g _)

lemma sharp_hit (hk : GoodK k) (b i t) (hu : Band 0 u) :
    sharp (hit k b i t u) = hit (-k) b i (!t) u :=
  (cast_hit hk b i t hu).flip.uniq hk.neg
    (by simpa only [Bool.not_not] using cast_hit hk.neg b i (!t) hu)

omit [Rotor] [Through] [FanTheory] [Blue] [QuadTheory] in
lemma ray_zero (i k b) : ray i k b 0 = 0 := (rayLin ..).map_zero

lemma entry_plus (hk : GoodK k) (b i) (hu : Band 0 u) (v) :
    entry k b v (hit k b i true u) =
      kip2 (wavelet i k b u) (plume⁻¹ • send 0 k b v i) := by
  have c := cast_hit hk b i true hu
  simp only [entry, ip_H hk, c.emit, c.echo, lone, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
    Pi.zero_apply, ray_zero, kip2_zero_left, map_zero, add_zero]
  rw [Finset.sum_eq_single i, Pi.single_eq_same, wavelet_eq, kip2_real_left, kip2_real_right,
    smul_inv_smul₀ plume_pos.ne']
  · exact fun j _ e => by rw [Pi.single_eq_of_ne e, ray_zero, kip2_zero_left]
  simp

variable [PrimeLaws] [MomentTheory]

omit [Blue] [QuadTheory] in
lemma send_cast {v x y} (hk : GoodK k) (b) (c : Cast k b v x y) (j) :
    plume⁻¹ • send 0 k b v j =
      directOp j (wavelet j k b (x j)) +
        ∑ i, (afOrder 0 (X j) (wavelet i k b (x i)) (X i) +
          afOrder 0 (X j) (X i) (wavelet i (-k) b (y i))) := by
  have n : RadNice (emit k b v j) := ⟨_, FanTheory.emit_band hk b v j⟩
  simp only [wavelet_eq, ← c.emit, ← c.echo, directOp_scale j n, af_scale_snd, af_scale_thd]
  rw [send, act, anti, ← smul_add, smul_smul, plank, sq, ← mul_assoc, inv_mul_cancel₀ plume_pos.ne',
    one_mul]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← smul_add, directOp, add_assoc]

omit [Blue] [QuadTheory] in
lemma directOp_zero (i) : directOp i 0 = 0 := by
  have n : RadNice (emit 0 true 0 i) := ⟨_, FanTheory.emit_band .zero _ _ _⟩
  simpa using directOp_scale i n 0

lemma send_top (hk : GoodK k) (b i j) (hu : Band 0 u) :
    plume⁻¹ • send 0 k b (hit k b i true u) j =
      (if i = j then directOp i (wavelet i k b u) else 0) +
      afOrder 0 (X j) (wavelet i k b u) (X i) := by
  simp only [send_cast hk b (cast_hit hk b i true hu), lone, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true, Pi.zero_apply, map_zero, af_zero_thd, add_zero]
  rw [Finset.sum_eq_single i, Pi.single_eq_same]
  · by_cases e : i = j
    · rw [ite_eq_left e, e, Pi.single_eq_same]
    rw [ite_eq_right e, Pi.single_eq_of_ne (Ne.symm e), map_zero, directOp_zero]
  · exact fun l _ e => by rw [Pi.single_eq_of_ne e, map_zero, af_zero_snd]
  simp

lemma send_bottom (hk : GoodK k) (b i j) (hu : Band 0 u) :
    plume⁻¹ • send 0 k b (hit k b i false u) j = afOrder 0 (X j) (X i) (wavelet i (-k) b u) := by
  simp only [send_cast hk b (cast_hit hk b i false hu), lone, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true, Pi.zero_apply, map_zero, af_zero_snd, directOp_zero, zero_add]
  rw [Finset.sum_eq_single i, Pi.single_eq_same]
  · exact fun l _ e => by rw [Pi.single_eq_of_ne e, map_zero, af_zero_thd]
  simp

end

/-! ### Booked exchange and opening -/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- Ordered to the left (testing ket). -/
def ket (k : K) (b : Bool) (i) (t : Bool) (u : Profile) : Packet i :=
  if t then slot i k b u else seedPacket i

/-- Ordered to the right (testing bra). -/
def bra (k : K) (b : Bool) (i) (t : Bool) (u : Profile) : Packet i :=
  ket (-k) b i (!t) u

/-- Through the dyads, with the two stationary amplitudes included. -/
def exchange (k : K) (b : Bool) (i j : Side) (t s : Bool) (u v : Profile) :=
  (vol i * vol j) •
    ticket (ket k b i t u) (bra k b j s v)
      (bra k b i t u) (ket k b j s v)

variable [Through]

/-- The booked direct run on both diagonal blocks. -/
def slotDirect (k : K) (i j : Side) (t s : Bool) (u v : Profile) :=
  if i = j ∧ t = s then (if t then direct i k u v else conj (direct i (-k) u v)) else 0

lemma slotDirect_flip (k i j t s u v) :
    conj (slotDirect (-k) i j (!t) (!s) u v) = slotDirect k i j t s u v := by
  simp only [slotDirect, show ((!t) = (!s)) = (t = s) by cases t <;> cases s <;> simp, neg_neg]
  split
  · cases t <;> simp
  rw [map_zero]

variable [Rotor] [FanTheory] [Blue] [QuadTheory] [IntegrationTheory] [KIPTheory]
variable {k : K} {u v : Profile}

lemma ket_ok (hk : GoodK k) (b i t) (hu : Sideband.Fit u) :
    (ket k b i t u).Ok := by
  cases t
  · exact seedPacket_ok i
  exact slot_ok hk hu i b

variable [AFTheory] [TubeTheory] [Kinematics]

lemma exchange_flip (hk : GoodK k) (b i j t s) (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    conj (exchange (-k) b i j (!t) (!s) u v) = exchange k b i j t s u v := by
  simp only [exchange, flip_ksmul, bra, neg_neg, Bool.not_not]
  rw [ticket_flip (ket_ok hk.neg b i (!t) hu) (ket_ok hk b j s hv)
    (ket_ok hk b i t hu) (ket_ok hk.neg b j (!s) hv)]

variable [PrimeLaws] [MomentTheory] [ArcTheory] [PoseTheory] [SidebandTheory]

lemma opening_plus (hk : GoodK k) (b i j t) (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    entry k b (hit k b i t u) (hit k b j true v) =[∼6 * (1 - a₀)]
      slotDirect k i j t true u v + exchange k b i j t true u v := by
  have pk : Price 0 (vol i * vol j) := by zprice [vol_price i, vol_price j]
  let z := slot j k b v
  have hz : z.Ok := slot_ok hk hv _ _
  rw [entry_plus hk _ _ hv.band]
  cases t
  · rw [send_bottom hk _ _ _ hu.band, X_seedPacket j, X_seedPacket i, af_scale_fst, af_scale_snd,
      kip2_real_right, kip2_real_right, smul_smul, mul_comm (vol j)]
    let x := slot i (-k) b u
    have hx : x.Ok := slot_ok hk.neg hu _ _
    change (vol i * vol j) • raw (seedPacket j) (seedPacket i) z x =[∼_] _
    rw [raw_swap (seedPacket_ok j) (seedPacket_ok i) hz hx]
    have e : reroute (seedPacket i) (seedPacket j) x z = 0 := by
      by_cases n : i = j
      · subst j; exact reroute_zero ..
      exact reroute_far n ..
    refine ((split (seedPacket_ok i) (seedPacket_ok j) hx hz).scale0 pk).eqn ?_
    rw [e, add_zero, slotDirect, ite_eq_right (by simp), zero_add]
    rfl
  rw [send_top hk _ _ _ hu.band, kip2_add_right, X_seedPacket j,
    X_seedPacket i, af_scale_fst, af_scale_thd,
    kip2_real_right, kip2_real_right, smul_smul, mul_comm (vol j)]
  let x := slot i k b u
  have hx : x.Ok := slot_ok hk hu _ _
  change _ + (vol i * vol j) • raw (seedPacket j) x z (seedPacket i) =[∼_] _
  rw [raw_swap (seedPacket_ok j) hx hz (seedPacket_ok i), slotDirect]
  have B := (split hx (seedPacket_ok j) (seedPacket_ok i) hz).scale0 pk
  by_cases n : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
    refine ((directOp_direct hk i b hu hv).add B).eqn ?_
    rw [smul_add, sq, add_add_add_comm, ← smul_add,
      reroute_cancel hx (seedPacket_ok i) hz (seedPacket_ok i),
      smul_zero, add_zero]
    rfl
  rw [ite_eq_right n, ite_eq_right (fun e => n e.1), kip2_zero_right, zero_add, zero_add]
  refine B.eqn ?_
  rw [reroute_far n, add_zero]
  rfl

/-- Open the bare Hessian between two elementary slots. -/
theorem opening (hk : GoodK k) (b i j t s) (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    entry k b (hit k b i t u) (hit k b j s v) =[∼6 * (1 - a₀)]
      slotDirect k i j t s u v + exchange k b i j t s u v := by
  cases s
  · have h := (opening_plus hk.neg b i j (!t) hu hv).flip
    rw [entry, ← FanTheory.ip_sharp, FanTheory.sharp_H _ hk.neg,
      sharp_hit hk.neg _ _ _ hv.band, sharp_hit hk.neg _ _ _ hu.band, neg_neg, Bool.not_not,
      map_add] at h
    rw [← slotDirect_flip, ← exchange_flip hk _ _ _ _ _ hu hv]
    exact h
  exact opening_plus hk b i j t hu hv

end

end

/-!
## Through a phase difference

Here we turn the exact booking algebra into the estimates through
differences supplied by the AF sideband law. We treat a phase slot
as a two-point stencil. The two exchange dyads are independent
variables, so in particular a phase-phase coupling involves a
**mixed** frequency difference (not a second difference).

* `direct_rule` gives the stationary-pair interaction through
  a second difference (and `sample_booked` relates it to the raw
  sample).
* `kick_eq` is our normal form for all entries, and
  `kick_low` and `kick_high` describe its exchange coefficient.
-/

open ZoomCalc Pack WGeo Mem Fan
open WGeo.Pose (major minor logPlume beta f omega)
open WGeo.Prime (pose stem)
open scoped ComplexConjugate
open Mem.Sideband (Mark mark)

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]

lemma test_add (k b u v w) :
    entry k b u (v + w) = entry k b u v + entry k b u w := v.add_ip ..

lemma test_scale (k b u v) (a : K) : entry k b u (a • v) = a • entry k b u v := by
  rw [KC.smul_def]
  exact v.ksmul_ip ..

lemma test_sum {ι : Type} (k b u) (s : Finset ι) (f : ι → pins.V) :
    entry k b u (∑ i ∈ s, f i) = ∑ i ∈ s, entry k b u (f i) :=
  Pins.V.sum_ip ..

variable [FanTheory] {k : K}

lemma entry_flip (hk : GoodK k) (b u v) : conj (entry k b u v) = entry k b v u := by
  rw [entry, Pins.V.conj_ip]
  exact (FanTheory.good .zero .zero hk b).herm.ip _ _

lemma entry_add (hk : GoodK k) (b u v w) :
    entry k b (u + v) w = entry k b u w + entry k b v w := by
  rw [← entry_flip hk, test_add, map_add, entry_flip hk, entry_flip hk]

lemma entry_scale (hk : GoodK k) (b u v) (a : K) : entry k b (a • u) v = a • entry k b u v := by
  rw [← entry_flip hk, test_scale, flip_ksmul, entry_flip hk]

lemma entry_sum {ι : Type} (hk : GoodK k) (b u) (s : Finset ι) (f : ι → pins.V) :
    entry k b (∑ i ∈ s, f i) u = ∑ i ∈ s, entry k b (f i) u := by
  rw [← entry_flip hk, test_sum, map_sum]
  simp only [entry_flip hk]

end

/-! ### Two dyads -/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- Profiles in a single dyad (unpolarized, ket then bra). -/
structure Dyad (i : Side) where
  u : Profile
  v : Profile

variable {i j : Side}

def Dyad.pair (p : Dyad i) (a : Fin 2) : Sideband.Pair :=
  ⟨key i a, pol true a p.u, pol true a p.v⟩

def Dyad.OK (p : Dyad i) := Sideband.Fit p.u ∧ Sideband.Fit p.v

def seedDyad (i) : Dyad i := ⟨seed i, seed i⟩

/-- Two-dyad interaction summed over helicities. -/
def helSum (b : Bool) (p : Dyad i) (q : Dyad j)
    (F : Sideband.Pair → Sideband.Pair → K → K → KC) (x y : K) : KC :=
  ∑ a, ∑ c, (sign b a * sign b c) • F (p.pair a) (q.pair c) (g i 0 + x) (g j 0 + y)

/-- AF leading rule at increments of the two base frequencies. -/
def beam (k : K) (b : Bool) (p : Dyad i) (q : Dyad j) :=
  helSum b p q (Sideband.lead plume k)

lemma ticket_carrier (k) (p : Dyad i) (q : Dyad j) :
    ticket (slot i k true p.u) (slot j 0 true q.u)
        (slot i k true p.v) (slot j 0 true q.v) =
      helSum true p q (Sideband.score plume 0) (step k) 0 := by
  simp only [ticket_exp, Packet.flat, slot, pack_eq, helSum, Sideband.score, Dyad.pair,
    Sideband.bump, mul_zero, add_zero, step, ← from_center]
  rfl

variable [Blue] {p : Dyad i} {q : Dyad j}

lemma Dyad.shared (p : Dyad i) (q : Dyad j) (a c) :
    Sideband.Shared (p.pair a) (q.pair c) (g i 0) (g j 0) :=
  fun e => by rw [show i = j from line_inj e]

lemma Dyad.OK.good [PoseTheory] (hp : p.OK) (hq : q.OK) (a c) :
    Sideband.Good plume (p.pair a) (q.pair c) (g i 0) (g j 0) where
  left := ok i a .zero
  right := ok j c .zero
  spaced := spaced i j a c
  pu := pol_fit hp.1 _ _
  pv := pol_fit hp.2 _ _
  qu := pol_fit hq.1 _ _
  qv := pol_fit hq.2 _ _

/-- Direct run, for general fixed profiles; we will specialize the second dyad. -/
lemma direct_rule [PoseTheory] [SidebandTheory] (hp : p.OK) (hq : q.OK) {k} (hk : GoodK k) :
    Mild (1 - a₀) k (fun l => ticket (slot i l true p.u) (slot j 0 true q.u)
        (slot i l true p.v) (slot j 0 true q.v) - beam 0 true p q (step l) 0) := by
  simp only [ticket_carrier, beam, helSum, sign_true, mul_one, one_smul, add_zero,
    ← Finset.sum_sub_distrib]
  refine Mild.sum (fun a _ => Mild.sum (fun c _ => ?_))
  have e := law.direct (hp.good hq a c) (p.shared q a c) (good_range hk.neg)
  rw [show Sideband.bump plume (-k) = -step k from step_neg k] at e
  exact mild_of_second e

end

section
variable [Request] [Design] [Block]
variable {k : K}

/-- Step, except use a fictitious one-harmonic step at zero to normalize the phase vector.
-/
def stride (k : K) := if k = 0 then plank else step k

lemma stride_ne (k) : stride k ≠ 0 := by
  unfold stride
  split
  · exact plank_pos.ne'
  exact step_nd ‹_›

lemma step_cost (hk : GoodK k) : Price (-2 * (1 - a₀)) (step k)⁻¹ := by
  by_cases n : k = 0
  · simp [n]
  unfold step
  kgrow [plank_price, freq_one hk.1 n]

lemma stride_cost (hk : GoodK k) : Price (-2 * (1 - a₀)) (stride k)⁻¹ := by
  unfold stride
  split
  · kgrow [plank_price]
  exact step_cost hk

lemma mild_tiny (hk : GoodK k) {F : K → KC} (h : ∀ l, GoodK l → Price (6 * (1 - a₀)) (F l)) :
    Mild (1 - a₀) k F where
  center := (h _ .zero).mono (by kgrow [])
  first := ((step_cost hk).smul ((h _ hk).sub (h _ .zero))).mono (by kgrow [])
  second := by
    rw [bends, sq, mul_inv]
    exact (((step_cost hk).mul (step_cost hk)).smul
      (((h _ hk).sub (h _ .zero)).sub ((h _ .zero).sub (h _ hk.neg)))).mono (by kgrow [])

end

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

/-- One chamber-current in the direct term. -/
def block (i j : Side) (u v : Profile) (k : K) :=
  vol j ^ 2 • ticket (slot i k true u) (seedPacket j) (slot i k true v) (seedPacket j)

lemma direct_blocks [Through] (i k u v) :
    direct i k u v = kinSlot i k true u v + ∑ j, block i j u v k := rfl

variable [Rotor] [Through] [Blue] [FanTheory] [IntegrationTheory] [KIPTheory] [QuadTheory]

lemma seedDyad_ok (i) : (seedDyad i).OK := ⟨seed_fit i, seed_fit i⟩

variable [PoseTheory] [SidebandTheory]
variable {u v : Profile} {k : K}

lemma block_rule (hk : GoodK k) (i j) (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    Mild (1 - a₀) k (fun l => block i j u v l -
      vol j ^ 2 • beam (i := i) 0 true ⟨u, v⟩ (seedDyad j) (step l) 0) := by
  simp only [block, ← smul_sub]
  rw [← zero_add (1 - a₀)]
  exact (direct_rule (p := (⟨u, v⟩ : Dyad i)) ⟨hu, hv⟩ (seedDyad_ok j) hk).scale
    (by zprice [vol_price j])

lemma sample_booked (hk : GoodK k) {i j} (h : i ≠ j) (hu : Sideband.Fit u) (hv : Sideband.Fit v) :
    Mild (1 - a₀) k (fun l =>
      kip2 (sampleRay i v l) (afOrder 0 (sampleRay i u l) (X j) (X j)) - block i j u v l) := by
  refine mild_tiny hk (fun l hl => ?_)
  let x := slot i l true u
  let y := slot i l true v
  change Price _ (kip2 y.full (afOrder 0 x.full (X j) (X j)) - _)
  rw [raw_X_pair]
  have d := split (slot_ok hl hu i true) (seedPacket_ok j) (slot_ok hl hv i true) (seedPacket_ok j)
  rw [reroute_far h, add_zero] at d
  exact (d.scale0 (a := vol j ^ 2) (by zprice [vol_price j])).price

end

/-! ### Phase stencil -/

section

/-- Plain mark selecting one of the two slots. True is the positive slot (front). -/
def plain (t : Bool) : Mark := if t then .front else .back

lemma plain_ne (t) : plain t ≠ .rise := by cases t <;> decide

variable [Request] [Design] [Block]

/-- Mark coefficients. A rise denotes a front-minus-back difference divided by stride. -/
def note (k : K) (m : Mark) (t : Bool) : K :=
  match m with
  | .front => if t then 1 else 0
  | .back => if t then 0 else 1
  | .rise => if t then (stride k)⁻¹ else -(stride k)⁻¹

lemma note_plain (k s t) : note k (plain s) t = if t = s then 1 else 0 := by
  cases s <;> cases t <;> rfl

/-- Price cost allowed for mark coefficients. -/
def fee (m : Mark) : ℝ := if m = .rise then -2 * (1 - a₀) else 0

lemma note_cost {k} (hk : GoodK k) (m t) : Price (fee m) (note k m t) := by
  cases m <;> cases t
  · exact .zero
  · exact Price.one
  · exact Price.one
  · exact .zero
  · exact (stride_cost hk).neg
  · exact stride_cost hk

def spot (k : K) (t : Bool) := if t then 0 else -step k

/-- Applying the mark to a function of one frequency increment. -/
def tap (k : K) (m : Mark) : (K → KC) →ₗ[K] KC :=
  ∑ t, note k m t • LinearMap.proj (spot k t)

lemma tap_def (k m F) : tap k m F = ∑ t, note k m t • F (spot k t) := by
  rw [tap, LinearMap.sum_apply]; rfl

lemma tap_plain (k t F) : tap k (plain t) F = F (spot k t) := by
  simp [tap_def, note_plain, ite_smul]

lemma tap_rise (k F) : tap k .rise F = (step k)⁻¹ • (F 0 - F (-step k)) := by
  by_cases n : k = 0
  · simp [tap_def, note, spot, n]
  simp [tap_def, note, spot, stride, n, sub_eq_add_neg]

lemma tap_at (k) (m : Mark) (F) (x) :
    tap k m (fun t => F (x + t)) = m.act (step k) F x := by
  cases m
  · simpa [plain, spot, Mark.act] using tap_plain k true (fun t => F (x + t))
  · simpa [plain, spot, Mark.act, sub_eq_add_neg] using tap_plain k false (fun t => F (x + t))
  · simp [tap_rise, Mark.act, Sideband.slope, sub_eq_add_neg]

/-- Two frequency stencils, centered at zero in both dyad variables. -/
def beat (k : K) (m n : Mark) : (K → K → KC) →ₗ[K] KC :=
  (tap k m).comp (LinearMap.pi fun x => (tap k n).comp (LinearMap.proj x))

lemma beat_tap (k m n F) : beat k m n F = tap k m (fun x => tap k n (F x)) := rfl

lemma beat_def (k m n F) : beat k m n F =
    ∑ t, ∑ s, (note k m t * note k n s) • F (spot k t) (spot k s) := by
  simp_rw [beat_tap, tap_def, Finset.smul_sum, smul_smul]

lemma beat_at (k m n F x y) :
    beat k m n (fun t s => F (x + t) (y + s)) = mark m n (step k) F x y := by
  simp_rw [beat_tap, tap_at]
  exact tap_at k m (fun z => n.act _ (F z) y) x

variable [Book] [Loom] [Prime]

lemma beat_helSum (k m n b) {i j} (p : Dyad i) (q : Dyad j) (F) :
    beat k m n (helSum b p q F) =
      ∑ a, ∑ c, (sign b a * sign b c) •
        mark m n (step k) (F (p.pair a) (q.pair c)) (g i 0) (g j 0) := by
  let G a c x y := F (p.pair a) (q.pair c) (g i 0 + x) (g j 0 + y)
  have e : helSum b p q F = ∑ a, ∑ c, (sign b a * sign b c) • G a c := by
    funext x y
    simp only [Finset.sum_apply]
    rfl
  simp_rw [e, map_sum, map_smul, G, beat_at]

end

/-! ### Exchange dyads -/

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime]

def Dyad.turn {i} (p : Dyad i) : Dyad i := ⟨p.v, p.u⟩

omit [Loom] [Prime] in
lemma Dyad.OK.turn {i} {p : Dyad i} (hp : p.OK) : p.turn.OK := ⟨hp.2, hp.1⟩

/-- One stationary and one probed profile. On the negative slot the order reverses. -/
def slotDyad (i : Side) (m : Mark) (u : Profile) : Dyad i :=
  if m = .back then ⟨seed i, u⟩ else ⟨u, seed i⟩

lemma slotDyad_seed (i m) : slotDyad i m (seed i) = seedDyad i := by unfold slotDyad; split <;> rfl

/-- Frequency shift and slot order are both snapped to `t`.
When taking differences, we keep the profile fixed at the seed
in **both** levels, so the order doesn't actually change. -/
structure Ready (i : Side) (m : Mark) (u : Profile) : Prop where
  fit : Sideband.Fit u
  rise : m = .rise → u = seed i

lemma Ready.plain {u} (h : Sideband.Fit u) (i t) : Ready i (Pale.plain t) u :=
  ⟨h, fun e => False.elim (plain_ne t e)⟩

lemma Ready.slotDyad_eq {i m u} (h : Ready i m u) {k t} (e : note k m t ≠ 0) :
    slotDyad i (Pale.plain t) u = slotDyad i m u := by
  cases m
  · cases t
    · exact (e rfl).elim
    rfl
  · cases t
    · rfl
    exact (e rfl).elim
  rw [h.rise rfl, slotDyad_seed, slotDyad_seed]

lemma ket_flat (k b i t u a) :
    (ket k b i t u).flat a =
      (key i a).put plume (pol true a (slotDyad i (plain t) u).u)
        (g i 0 + spot k t + Sideband.bump plume k) := by
  rw [show Sideband.bump plume k = step k from rfl]
  cases t <;>
    simp [spot, Packet.flat, pack_eq, ket, seedPacket, slot, slotDyad, plain]
  rw [step, ← from_center]

lemma change_flat (k b i t u a) :
    (bra k b i t u).flat a =
      (key i a).put plume (pol true a (slotDyad i (plain t) u).v)
        (g i 0 + spot k t) := by
  cases t <;>
    simp [spot, Packet.flat, pack_eq, bra, ket, seedPacket, slot, slotDyad, plain]
  rw [← step_neg, step, ← from_center]

lemma exchange_score (k b i j t s u v) :
    exchange k b i j t s u v = (vol i * vol j) •
      helSum b (slotDyad i (plain t) u) (slotDyad j (plain s) v).turn
        (Sideband.score plume k) (spot k t) (spot k s) := by
  have d i t u : ((ket k b i t u).b == (bra k b i t u).b) = b := by
    cases t <;> cases b <;> rfl
  rw [exchange, ticket_exp, show ((bra k b j s v).b == (ket k b j s v).b) = b by
    rw [BEq.comm, d], d]
  simp_rw [ket_flat, change_flat]
  rfl

variable [Rotor] [Through] [FanTheory] [Blue] [QuadTheory] [KIPTheory] [IntegrationTheory]

lemma Ready.ok {i m u} (h : Ready i m u) : (slotDyad i m u).OK := by
  unfold slotDyad
  split
  · exact ⟨seed_fit i, h.fit⟩
  exact ⟨h.fit, seed_fit i⟩

lemma seed_ready (i m) : Ready i m (seed i) := ⟨seed_fit i, fun _ => rfl⟩

end

/-! ### Normal form -/

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]

/-- Direct entry between kicks. -/
def kickDir (k : K) (i j : Side) (m n : Mark) (u v : Profile) : KC :=
  ∑ t, ∑ s, (note k m t * note k n s) • slotDirect k i j t s u v

lemma kickDir_same (k i m n u v) :
    kickDir k i i m n u v =
      (note k m true * note k n true) • direct i k u v +
        (note k m false * note k n false) • conj (direct i (-k) u v) := by
  simp [kickDir, slotDirect]

lemma kickDir_other {i j} (e : i ≠ j) (k m n u v) : kickDir k i j m n u v = 0 := by
  simp [kickDir, slotDirect, e]

variable [Rotor]

/-- The probe vector at a mark. -/
def kick (k : K) (b : Bool) (i : Side) (m : Mark) (u : Profile) : pins.V :=
  ∑ t, note k m t • hit k b i t u

omit [Through] in
lemma plain_kick (k b i t u) : kick k b i (plain t) u = hit k b i t u := by
  simp [kick, note_plain, ite_smul]

/-- Normalized residual after removing the booked direct. -/
def kickResidual (k : K) (b : Bool) (i j : Side) (m n : Mark) (u v : Profile) : KC :=
  (vol i * vol j)⁻¹ • (entry k b (kick k b i m u) (kick k b j n v) - kickDir k i j m n u v)

variable [FanTheory]

theorem kick_eq (k b i j m n u v) :
    entry k b (kick k b i m u) (kick k b j n v) =
      kickDir k i j m n u v + (vol i * vol j) • kickResidual k b i j m n u v := by
  rw [kickResidual, smul_inv_smul₀ (mul_ne_zero (vol_price i).ne_zero (vol_price j).ne_zero),
    add_sub_cancel]

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory] [Kinematics] [MomentTheory]
variable [IntegrationTheory] [ArcTheory]
variable [TubeTheory] [KIPTheory]
variable [AFTheory] [PrimeLaws] [PoseTheory] [SidebandTheory]
variable {k : K} {i j : Side} {m n : Mark} {u v : Profile}

lemma kickResidual_est (hk : GoodK k) (b) (hu : Ready i m u) (hv : Ready j n v) :
    kickResidual k b i j m n u v =[∼fee m + fee n + 6 * (1 - a₀)]
      beat k m n (helSum b (slotDyad i m u) (slotDyad j n v).turn (Sideband.score plume k)) := by
  rw [kickResidual, kick, kick, entry_sum hk]
  simp only [test_sum, entry_scale hk, test_scale, smul_smul, kickDir, ← Finset.sum_sub_distrib,
    ← smul_sub, beat_def, Finset.smul_sum]
  refine Blur.sum fun t _ => Blur.sum fun s _ => ?_
  by_cases e : note k m t * note k n s = 0
  · rw [e, mul_zero, zero_smul, zero_smul]
  have d := (opening hk b i j t s hu.fit hv.fit).sub
    (Blur.rfl (x := slotDirect k i j t s u v))
  rw [add_sub_cancel_left, exchange_score, hu.slotDyad_eq (left_ne_zero_of_mul e),
    hv.slotDyad_eq (right_ne_zero_of_mul e)] at d
  have p : Price 0 (vol i * vol j)⁻¹ := by zprice [vol_price i, vol_price j]
  rw [mul_comm _ (note k m t * note k n s), mul_smul]
  refine ((d.scale0 p).scale ((note_cost hk m t).mul (note_cost hk n s))).eqn ?_
  rw [inv_smul_smul₀ (mul_ne_zero (vol_price i).ne_zero (vol_price j).ne_zero)]

theorem kick_low (hk : GoodK k) (pk : Price 0 k) (b) (hu : Ready i m u) (hv : Ready j n v) :
    kickResidual k b i j m n u v =[∼1 - a₀]
      beat k m n (beam k b (slotDyad i m u) (slotDyad j n v).turn) := by
  have le : 1 - a₀ ≤ fee m + fee n + 6 * (1 - a₀) := by
    unfold fee; split <;> split <;> kgrow []
  refine ((kickResidual_est hk b hu hv).mono le).trans ?_
  let p := slotDyad i m u
  let q := (slotDyad j n v).turn
  have e : helSum b p q (Sideband.score plume k) - beam k b p q =
      helSum b p q (fun a c => Sideband.score plume k a c - Sideband.lead plume k a c) := by
    funext x y
    simp only [beam, helSum, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [Blur, ← map_sub, e, beat_helSum]
  refine Price.sum (fun a _ => Price.sum (fun c _ => ?_))
  have ps : Price 0 (sign b a * sign b c) := by zprice [sign_cost b a, sign_cost b c]
  rw [← zero_add (1 - a₀)]
  exact ps.smul (law.low (hu.ok.good hv.ok.turn a c) (p.shared q a c) hk.1 pk m n)

end

lemma csum [Zoom] {a : Ultra.Budget} {x : K} {ι : Type} {s : Finset ι} {f : ι → KC}
    (h : ∀ i ∈ s, (f i).abs ≲ₖ[a] x) : (∑ i ∈ s, f i).abs ≲ₖ[a] x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .zero
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact (KBound.of_le (KC.abs_nonneg _) (KC.abs_add_le ..)).trans (h.1.add (ih h.2))

section
variable [Request] [Design] [Block]

/-- Higher-frequency gain on the residual after two stencils. -/
structure Delta (ζ : ℝ) (m n : Mark) (same : Prop) (z : KC) : Prop where
  tiny : High 0 z
  plain : same → m ≠ .rise → n ≠ .rise → High (min (2 * ζ) (4 * (1 - a₀) - 2 * ζ)) z
  mixed : same → (m = .rise ↔ n ≠ .rise) → High ζ z

lemma sign_size (b a) : sign b a ≐ₖ[haze] 1 := by
  unfold sign; split
  · exact ⟨.refl _, .refl _⟩
  exact shade_size b

omit [Block] in
lemma fee_floor (m) : -2 * (1 - a₀) ≤ fee m := by
  unfold fee; split <;> kgrow []

lemma zeta_max {k} (hk : GoodK k) {ζ} (pk : ExactPrice (-ζ) k) :
    ζ ≤ 1.95 * (1 - a₀) := by
  kgrow [pk, (good_range hk).2]

end

section
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through]
variable [Blue] [FanTheory] [QuadTheory] [Kinematics] [MomentTheory]
variable [IntegrationTheory] [ArcTheory]
variable [TubeTheory] [KIPTheory]
variable [AFTheory] [PrimeLaws] [PoseTheory] [SidebandTheory]

theorem kick_high {k} (hk : GoodK k) {ζ} (hz : 0 < ζ) (pk : ExactPrice (-ζ) k)
    (b) {i j m n u v} (hu : Ready i m u) (hv : Ready j n v) :
    Delta ζ m n (i = j) (kickResidual k b i j m n u v) := by
  have d := (kickResidual_est hk b hu hv).price
  rw [beat_helSum] at d
  let p := slotDyad i m u
  let q := (slotDyad j n v).turn
  let F a c := mark m n (step k) (Sideband.score plume k (p.pair a) (q.pair c)) (g i 0) (g j 0)
  have G a c : Sideband.Gain (1 - a₀) ζ k m n (p.pair a) (q.pair c) (F a c) :=
    law.high (hu.ok.good hv.ok.turn a c) (p.shared q a c) (good_range hk) hz pk m n
  have take {t} (lt : t < fee m + fee n + 6 * (1 - a₀)) (h : ∀ a c, High t (F a c)) :
      High t (kickResidual k b i j m n u v) := by
    have s : High t (∑ a, ∑ c, (sign b a * sign b c) • F a c) := by
      refine .sum fun a _ => .sum fun c _ => ?_
      simpa using ((sign_cost b a).mul (sign_cost b c)).smul_high (h a c)
    simpa only [F, p, q, sub_add_cancel] using (d.high lt).add s
  have same (e : i = j) a c : (p.pair a).a.L = (q.pair c).a.L := congrArg Fan.line e
  constructor
  · exact take (by kgrow [fee_floor m, fee_floor n]) fun a c => (G a c).tiny
  · intro e hm hn
    refine take ?_ (fun a c => (G a c).plain (same e a c) hm hn)
    rw [fee, fee, ite_eq_right hm, ite_eq_right hn]
    exact (min_le_right ..).trans_lt (by kgrow [hz])
  · intro e h
    exact take (by kgrow [zeta_max hk pk, fee_floor m, fee_floor n]) fun a c =>
      (G a c).mixed (same e a c) h

variable [SobTheory] [UniformPair] [Image]

theorem kick_sharp {k} (hk : GoodK k) {ζ} (hz : 0 < ζ) (pk : ExactPrice (-ζ) k)
    (b) {i j} (e : i ≠ j) {m n} (h : m ≠ .rise ∨ n ≠ .rise) :
    (kickResidual k b i j m n (seed i) (seed j)).abs ≲ₖ[haze] k⁻¹ := by
  have d := (kickResidual_est hk b (seed_ready i m) (seed_ready j n)).price
  rw [beat_helSum, slotDyad_seed, slotDyad_seed, show (seedDyad j).turn = seedDyad j from rfl] at d
  let p := seedDyad i
  let q := seedDyad j
  let F a c := mark m n (step k) (Sideband.score plume k (p.pair a) (q.pair c)) (g i 0) (g j 0)
  let S := ∑ a, ∑ c, (sign b a * sign b c) • F a c
  change Price _ (_ - S) at d
  have s : S.abs ≲ₖ[haze] k⁻¹ := by
    refine csum fun a _ => csum fun c _ => ?_
    have G := law.high ((seedDyad_ok i).good (seedDyad_ok j) a c) (p.shared q a c)
      (good_range hk) hz pk m n
    have t i a : ((seedDyad i).pair a).Tame := ⟨tame_pol .., tame_pol ..⟩
    have f : (F a c).abs ≲ₖ[haze] k⁻¹ :=
      G.sharp (fun z => e (line_inj z)) (t i a) (t j c) h
    kgrow [f, sign_size b a, sign_size b c]
  kgrow [s, d, fee_floor m, fee_floor n, zeta_max hk pk, pk]

end

/-! ### Phase and radial columns -/

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor]

/-- Normalized phase vector. -/
def Q (k : K) (b : Bool) (i : Side) : pins.V := (stride k)⁻¹ • P k b i

lemma phase_def (k b i) : P k b i = stride k • Q k b i := by
  rw [Q, smul_inv_smul₀ (stride_ne k)]

variable [Through] [FanTheory] [Blue] [QuadTheory]
variable {k : K} (hk : GoodK k) (b : Bool) (i : Side)
include hk

lemma R_kick :
    R k b i = root • (kick k b i .front (seed i) + kick k b i .back (seed i)) := by
  rw [show Mark.front = plain true from rfl, show Mark.back = plain false from rfl, plain_kick,
    plain_kick]
  refine (cast_R hk b i).uniq hk ?_
  simpa only [lone, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero,
    zero_add, seedSlot, Pi.single_smul] using
    ((cast_hit hk b i true (seed_band i)).add hk
      (cast_hit hk b i false (seed_band i))).ksmul hk root

lemma Q_kick : Q k b i = root • kick k b i .rise (seed i) := by
  have e : P k b i = root • (hit k b i true (seed i) + -hit k b i false (seed i)) := by
    refine (cast_P hk b i).uniq hk ?_
    simpa only [lone, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, neg_zero,
      add_zero, zero_add, smul_neg, seedSlot, Pi.single_smul] using
      ((cast_hit hk b i true (seed_band i)).add hk
        ((cast_hit hk b i false (seed_band i)).neg hk)).ksmul hk root
  rw [Q, e, smul_comm]
  simp [kick, note, smul_add]

end

section

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Rotor] [Through] [FanTheory]
variable {k : K} {b : Bool}

lemma Cast.sum {ι : Type} {s : Finset ι} {v : ι → pins.V} {x y : ι → Side → Profile}
    (hk : GoodK k) (h : ∀ a ∈ s, Cast k b (v a) (x a) (y a)) :
    Cast k b (∑ a ∈ s, v a) (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => .zero, fun _ => .zero, fun i => ?_, fun i => ?_⟩
    · rw [Pi.zero_apply, ray_zero]
      exact congrFun (emitLinear hk b).map_zero i
    · rw [Pi.zero_apply, ray_zero]
      exact congrFun (echoLinear hk b).map_zero i
  | insert a s e ih =>
    simp only [Finset.sum_insert e]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add hk (ih h.2)

variable [Blue] [QuadTheory]

lemma Cast.parts {v x y} (h : Cast k b v x y) (hk : GoodK k) :
    v = ∑ i, (kick k b i .front (x i) + kick k b i .back (y i)) := by
  apply h.uniq hk
  simp_rw [show Mark.front = plain true from rfl, show Mark.back = plain false from rfl,
    plain_kick]
  have e := Cast.sum hk (s := Finset.univ) fun i _ =>
    (cast_hit hk b i true (h.plus i)).add hk (cast_hit hk b i false (h.minus i))
  have sum (x : Side → Profile) : ∑ i, Pi.single i (x i) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [lone, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, add_zero,
    zero_add, sum] using e

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
