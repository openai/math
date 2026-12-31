module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.FabDiagonal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Single-face gauge and transport

We solve at single slots the shifted linear gauge wave with prescribed
trace of a row reading of the metric. Besides global solution we need
local estimates; solution and bounds are conveniently treated as a
contracting step. We also give the outlook bridges that instantiate
our off-resonant and ray estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open scoped Price Reckon

open ER Finset DualNumber
open Ring (inverse)
open scoped Reckon.DualCache

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : Diff (Fin 4) R}
variable {W : Worth R} {ι : Type}

namespace Fab

open ER.Raw

section
open scoped ER.Tensor

omit [Algebra ℚ R] in
theorem helix_bil (x : Ten R) (n e : Four R) : Helix.bil x n e = bil x n e := by
  unfold Helix.bil mv bil dotProduct
  simp [mul_sum, mul_assoc, mul_left_comm]

variable (u : Ten R) (ξ n : Four R)

theorem row_add (v w : Ten R) :
    Helix.W u ξ n (v+w) = Helix.W u ξ n v + Helix.W u ξ n w := by
  ein_tensor [Helix.W, helix_bil, mv, bil]

theorem row_sub (v w : Ten R) :
    Helix.W u ξ n (v-w) = Helix.W u ξ n v - Helix.W u ξ n w := by
  rw [eq_sub_iff_add_eq, ← row_add, sub_add_cancel]

theorem row_smul (v : Ten R) (c : R) :
    Helix.W u ξ n (c • v) = c • Helix.W u ξ n v := by
  ein_tensor [Helix.W, helix_bil, mv, bil]

variable {u ξ n}

theorem row_symJ {g} (hu : Raw.IsInv g u) (h : ξ ⬝ᵥ n = 1) (v : Four R) :
    Helix.W u ξ n (symJ g ξ v) = v := by
  ein_tensor [Helix.W, helix_bil, mv, bil, symJ, symMul, dotProduct] with [hu, h]

variable (D) (b : Sheet R) (p : Four R)

theorem slotJ_sub (v w) :
    b.slotJ D p (v-w) = b.slotJ D p v - b.slotJ D p w := by
  ein_tensor [Sheet.slotJ, J, mv, Diff.sh, Diff.shift, D.sub]

theorem slotJ_smul (v) {c} (hc : ∀ i, D i c = 0) :
    b.slotJ D p (c • v) = c • b.slotJ D p v := by
  ein_tensor [Sheet.slotJ, J, mv, Diff.sh, Diff.shift, smul_eq_mul, D.mul, hc]

theorem slotJ_shift (ξ : Four R) (c : R) (v) :
    b.slotJ D (p+c • ξ) v = b.slotJ D p v + c • symJ b.g ξ v := by
  ein_tensor [Sheet.slotJ, J, mv, Diff.sh, Diff.shift, symJ, symMul]

theorem slotJ_base (v) :
    b.slotJ D p v = b.J D v + symJ b.g p v := by
  have e : b.slotJ D 0 v = b.J D v := by
    have u : D.sh 0 v = d4 D v := funext fun _ => funext fun _ => Diff.shift_flat ..
    rw [Sheet.slotJ, u]; rfl
  simpa only [one_smul, zero_add, e] using slotJ_shift D b 0 p 1 v

theorem slotJ_cost {d a} (s : W.Slope d D) (h : b.Funded W d)
    (c : W.vec d p) {v} (cv : W.vec a v) :
    W.vec (a+d) (b.slotJ D p v) := by
  rw [slotJ_base]
  reckon

end

attribute [local reckon_unfold] Helix.W Helix.bil

variable {r : Rig D} {b : Sheet R} {j : Slot}
variable [Epoch] {e d : ℝ} {V n : Four R} {T : R →+* R}

/-- Ray and wave operator bounds in a common frame. -/
structure Track (r : Rig D) (W : Worth R) (e d : ℝ) (b : Sheet R)
    (j : Slot) (V : Four R) (T : R →+* R) : Prop
    extends Glide r W e d Ep.z b j V where
  trace {a x} : W.pay a x → W.pay a (T x)
  integrate {a x} :
    W.pay (a-e+0.8*Ep.l) (∑ i, V i * D i x) → W.pay a (x - T x)

/-- Availability of primitives with arbitrary initial trace. -/
def Lifts (D : Diff (Fin 4) R) (V : Four R) (T : R →+* R) : Prop :=
  ∀ v w : Four R, ∃ x, steer D V x = v ∧ vecMap T x = vecMap T w

namespace Track

variable (h : Track r W e d b j V T)
include h

theorem vec {a} {x : ι → R} (c : W.vec a x) : W.vec a (vecMap T x) :=
  fun i => h.trace (c i)

theorem bound {a} {x : ι → R}
    (src : W.vec (a-e+0.8*Ep.l) (steer D V x))
    (foot : W.vec a (vecMap T x)) :
    W.vec a x := by
  rw [← sub_add_cancel x (vecMap T x)]
  exact Worth.vec.add (fun i => h.integrate (src i)) foot

end Track

/-- The gauge iteration including row constraint. -/
structure Pass (r : Rig D) (b : Sheet R) (j : Slot) (V n : Four R)
    (T : R →+* R) (f : Four R) (t : Ten R) (x y : Four R) : Prop where
  drive : steer D V y = inverse (speed r b j) • f -
    (inverse (speed r b j) • op D b .x (r.high.freq j) x - steer D V x)
  init : vecMap T y = vecMap T
    (-inverse (sharp r j) • Helix.W b.u (r.P j.1) n (t + b.slotJ D (r.low.freq j) x))

namespace Track

variable (h : Track r W e d b j V T)
variable {f f' x y x' y' : Four R} {t t' : Ten R}
include h

private theorem sub (p : Pass r b j V n T f t x y)
    (q : Pass r b j V n T f' t' x' y') :
    Pass r b j V n T (f-f') (t-t') (x-x') (y-y') where
  drive := by
    rw [(steer_linear D V).sub, p.drive, q.drive,
      (op_linear D h.funded.toGood ..).sub, (steer_linear D V).sub,
      smul_sub, smul_sub, sub_sub_sub_comm]
    rw [sub_sub_sub_comm _ (steer D V x)]
  init := by
    rw [slotJ_sub, sub_add_sub_comm, row_sub, smul_sub]
    funext i
    change T (y i - y' i) = T (_ - _)
    rw [T.map_sub, T.map_sub]
    exact congrArg₂ _ (congrFun p.init i) (congrFun q.init i)

variable [Ladder]

private theorem improve (money : W.vec 0 n) (p : Pass r b j V n T f t x y)
    {a} (cf : W.vec a f) (ct : W.vec a t) (cx : W.vec (a+0.5*Ep.l) x) :
    W.vec a y := by
  apply h.bound
  · rw [p.drive]
    reckon [h.error .x cx, h.stamp.inv, h.hi]
  · rw [p.init]
    apply h.vec
    have le : d-e ≤ 0 := by price [h.lt]
    have k := slotJ_cost D b _ (h.slope.mono le) (h.funded.mono le) (h.low j) cx
    reckon [(h.sharp_stamp j).inv, h.funded, h.sized.P, h.hi]

theorem limit (money : W.vec 0 n) (p : Pass r b j V n T f t x x)
    {a} (cf : W.vec a f) (ct : W.vec a t) (cx : Priced W x) :
    W.vec a x := by
  apply cx.boost (q := -(0.5*Ep.l)) (by price)
  intro z _ cz
  exact h.improve money p (cf.mono (by price)) (ct.mono (by price)) (cz.mono (by price))

theorem find (money : W.vec 0 n) (all : All W) (c : W.Complete) (l : Lifts D V T)
    (f : Four R) (t : Ten R) : ∃ x, Pass r b j V n T f t x x := by
  have step (x : Four R) : ∃ y, Pass r b j V n T f t x y := by
    apply Exists.imp (fun _ w => Pass.mk w.1 w.2) (l _ _)
  choose v hv using step
  obtain ⟨x, hx⟩ := fixed c all v (q := -(0.5*Ep.l)) (by price) (by
    intro y z a k
    exact h.improve money (h.sub (hv y) (hv z))
      (by rw [sub_self]; exact .zero) (by rw [sub_self]; exact .zero)
      (k.mono (by price)))
  exact ⟨x, by simpa only [hx] using hv x⟩

end Track

namespace Track

variable (h : Track r W e d b j V T)
variable {f x : Four R} {t : Ten R}
include h

theorem solution (p : Pass r b j V n T f t x x) :
    op D b .x (r.high.freq j) x = f := by
  have g := p.drive
  rw [sub_sub_eq_add_sub, eq_sub_iff_add_eq, add_comm _ (steer D V x)] at g
  have m := congrArg (speed r b j • ·) (add_left_cancel g)
  rwa [h.stamp.do_undo, h.stamp.do_undo] at m

theorem boundary (p : Pass r b j V n T f t x x) (norm : r.P j.1 ⬝ᵥ n = 1) :
    vecMap T (Helix.W b.u (r.P j.1) n (t + b.slotJ D (r.high.freq j) x)) = 0 := by
  rw [freq, slotJ_shift, ← add_assoc, row_add, row_smul, row_symJ h.funded.inv norm]
  let y := Helix.W b.u (r.P j.1) n (t + b.slotJ D (r.low.freq j) x)
  let z := sharp r j
  funext i
  have c : T (x i) = T (-inverse z * y i) := congrFun p.init i
  change T (y i + z * x i) = 0
  have m : z * inverse z = 1 := (h.sharp_stamp j).right
  rw [T.map_add, T.map_mul, c, ← T.map_mul, ← mul_assoc, mul_neg, m, neg_one_mul,
    T.map_neg, add_neg_cancel]

end Track

end Fab

namespace Fab

/-- Carry prices between ledgers with a surcharge. -/
structure Carry (U V : Worth R) (q : ℝ) : Prop where
  pay {a x} : U.pay a x → V.pay (a+q) x

namespace Carry

variable {U V : Worth R} {q : ℝ}

theorem free (h : ∀ {a x}, U.pay a x → V.pay a x) : Carry U V 0 :=
  ⟨fun h0 => by rw [add_zero]; exact h h0⟩

theorem refl (U : Worth R) : Carry U U 0 := free (fun h => h)

section
variable (c : Carry U V q)
include c

theorem vec {a} {x : ι → R} (h : U.vec a x) : V.vec (a+q) x :=
  fun i => c.pay (h i)

theorem dual {a b q'} (hq : q ≤ q') (hs : a+q ≤ b+q') :
    Carry (U.dual a) (V.dual b) q' :=
  ⟨fun h => ⟨(c.pay h.1).mono (by price), (c.pay h.2).mono (by price)⟩⟩

end

variable (c : Carry U V 0)
include c

theorem same {a x} (h : U.pay a x) : V.pay a x := (c.pay h).mono (by price)

theorem same_vec {a} {x : ι → R} (h : U.vec a x) : V.vec a x :=
  fun i => c.same (h i)

theorem raise {a b} (h : a ≤ b) : Carry (U.dual a) (V.dual b) 0 :=
  c.dual le_rfl (by price)

theorem chords (p : Slot → ℝ) : Carry (U.nil p) (V.nil p) 0 :=
  free (fun h s => c.same (h s))

theorem funded {b : Sheet R} {d} (h : b.Funded U d) : b.Funded V d :=
  ⟨h.toGood, c.same_vec h.metric, c.same_vec h.aux, c.same h.lam, c.same_vec h.f,
    c.same_vec h.u, c.same h.r⟩

theorem sized {r : Rig D} {e d} (h : r.Sized e d U) : r.Sized e d V :=
  ⟨c.funded h.base, fun i => c.same_vec (h.P i), fun i => c.same_vec (h.a i),
    c.same h.i, fun i => c.same (h.I i), c.same h.h, c.same h.inv_h,
    fun i => c.same (h.cross i), fun i => c.same (h.self i), fun i => c.same (h.across i),
    fun i => c.same (h.null i), fun i => c.same (h.ortho i)⟩

end Carry

/-! ## Ray bridges for an engine -/

variable {u : Engine D}

/-- Coarse cap parameter. -/
@[price_unfold] def lid (r : ℝ) : ℝ := max r 0.2

/-- Dual nominal direction. -/
def go (u : Engine D) (j : Bool) : Four R[ε] :=
  vecMap still (u.everywhere.V j)

/-- Dual trace. -/
def foot (u : Engine D) (j : Bool) : R[ε] →+* R[ε] := Beat.dMap (u.trace j)

/-- Normalize the n vector so that it remains dual to P in variation. -/
def partner (u : Engine D) (j : Bool) : Four R[ε] :=
  inverse (u.everywhere.k j) • vecMap still (u.n j)

set_option backward.isDefEq.respectTransparency.types false in
theorem move (j : Bool) (x : R[ε]) :
    ∑ i, go u j i * D.onDual i x =
      (⟨u.everywhere.along j x.fst, u.everywhere.along j x.snd⟩ : R[ε]) := by
  ext <;> simp [go, vecMap, still, Outlook.along,
    TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]

variable [Epoch] {e d r : ℝ} {v : Option Bool → Worth R}

/-- Global and focused engine assumptions. -/
structure Desk (u : Engine D) (e d : ℝ) (v : Option Bool → Worth R) (r : ℝ) : Prop
    extends u.Scene e d where
  here : u.Local e d v r

theorem globalDesk (h : u.Scene e d) : Desk u e d (fun _ => u.cost) 4 :=
  ⟨h, h.ok, fun _ _ _ hx => hx⟩

theorem lifts (h : u.Scene e d) (j) : Lifts D.onDual (go u j) (foot u j) := by
  intro v w
  let y : Four R[ε] := fun i => ⟨u.primitive j (v i).fst, u.primitive j (v i).snd⟩
  let z := vecMap (foot u j) w
  refine ⟨y+z, ?_, ?_⟩
  · have sy : steer D.onDual (go u j) y = v := by
      funext i
      rw [steer, move]
      exact TrivSqZeroExt.ext (h.primitive ..) (h.primitive ..)
    have sz : steer D.onDual (go u j) z = 0 := by
      funext i
      rw [steer, move]
      exact TrivSqZeroExt.ext (h.along_trace ..) (h.along_trace ..)
    rw [(steer_linear ..).add, sy, sz, add_zero]
  · funext i
    have a : foot u j (y i) = 0 :=
      TrivSqZeroExt.ext (h.trace_primitive ..) (h.trace_primitive ..)
    rw [vecMap, Pi.add_apply, RingHom.map_add, a, zero_add]
    exact TrivSqZeroExt.ext (h.trace_trace ..) (h.trace_trace ..)

namespace Desk

variable (f : Desk u e d v r)
include f

theorem floor : -0.65 ≤ r := f.here.ok.floor
theorem ceil : r ≤ 4 := f.here.ok.ceiling
theorem top : lid r ≤ 4 := by price [f.ceil]

theorem inherit_cost (i) : Carry u.cost (v i) 0 := .free (fun h => f.here.inherit_cost i h)

theorem localize (j) : Carry (v (some j)) (v none) 0 :=
  .free (fun h => f.here.ok.localize j h)

theorem budget (i) : (v i).Deluxe (d-e) D := f.here.ok.budget i

theorem coarse (i) : u.rig.Sized e d ((v i).dual (lid r)) := f.here.ok.coarse i

theorem all (i) (a) : All ((v i).dual a) :=
  ((f.budget i).dual a).priced

theorem n (j i) : (v i).vec 0 (u.n j) := f.here.ok.n i j

theorem kfst (j) : (u.everywhere.k j).fst = 1 := f.ok.k_fst j

set_option backward.isDefEq.respectTransparency.types false in
theorem k_stamp (i j) : Stamp ((v i).dual (lid r)) 0 (u.everywhere.k j) := by
  let k := u.everywhere.k j
  have c : ((v i).dual (lid r)).pay 0 k := by
    change ((v i).dual (lid r)).pay 0 (u.rig.P j ⬝ᵥ vecMap still (u.n j))
    unfold vecMap still
    reckon [(f.coarse i).P j, f.n j i]
  have m : k.fst = 1 := f.kfst j
  apply Stamp.of_product (y := 1+1-k) c (by reckon)
  ext <;> simp [m]

theorem normal (j) : u.rig.P j ⬝ᵥ partner u j = 1 := by
  rw [partner, dotProduct_smul]
  exact (f.k_stamp none j).left

set_option backward.isDefEq.respectTransparency.types false in
theorem partner_cost (i j) {a} (ha : lid r ≤ a) :
    ((v i).dual a).vec 0 (partner u j) := by
  apply ((Carry.refl _).raise ha).same_vec
  unfold partner vecMap still
  reckon [f.n j i, (f.k_stamp i j).inv]

set_option backward.isDefEq.respectTransparency.types false in
theorem partner_fst (j) : fstV (partner u j) = u.n j := by
  funext k
  have m := congrArg TrivSqZeroExt.fst (f.k_stamp none j).left
  simp only [TrivSqZeroExt.fst_mul, f.kfst, mul_one] at m
  simp [partner, vecMap, still, fstV, m]

theorem along (j a) {x p}
    (h : ((v (some j)).dual a).pay (p-e+0.8*Ep.l)
      (∑ i, go u j i * D.onDual i x)) :
    ((v (some j)).dual a).pay p (x - foot u j x) := by
  rw [move] at h
  exact ⟨f.here.ok.along j (x := x.fst) h.1,
    f.here.ok.along j (x := x.snd) (h.2.mono (by price))⟩

theorem trace (j a) {p x} (hx : ((v (some j)).dual a).pay p x) :
    ((v (some j)).dual a).pay p (foot u j x) :=
  ⟨f.here.ok.trace j hx.1, f.here.ok.trace j hx.2⟩

variable [Ladder]

theorem canon (i) {a} (ha : lid r ≤ a) :
    u.rig.Stage ((v i).dual a) e d u.rig.base := by
  have k := ((Carry.refl _).raise ha).sized (f.coarse i)
  obtain ⟨slow, gap, hi⟩ := f.speeds
  exact ⟨by price, by price, by price, ((f.budget i).dual a).slope, k, k.base,
    by rw [sub_self]; exact .zero⟩

theorem dirty (i) {a} (ha : 5 ≤ a) :
    u.rig.Stage ((v i).dual a) e d u.actual := by
  have la : 4 ≤ a := by price
  have t := f.canon i (f.top.trans la)
  have g := ((f.inherit_cost i).raise le_rfl).funded f.actual
  have b := (f.canon i f.top).funded
  refine ⟨t.nonneg, t.lt, t.hi, t.slope, t.sized, ((Carry.refl _).raise la).funded g, ?_⟩
  intro k
  have zero : (u.actual.u k - u.rig.base.u k).fst = 0 := by
    have x : (u.actual.u k).fst = _ := (g.toGood.fst_link D).u k
    have y : (u.rig.base.u k).fst = _ := (b.toGood.fst_link D).u k
    rw [TrivSqZeroExt.fst_sub, x, y, f.repositions.same, sub_self]
  have c := (g.u k).sub (b.u k)
  exact ⟨by rw [Pi.sub_apply, zero]; exact .zero, c.2.mono (by price)⟩

open RateLink

omit [Ladder] in
/-- Sharp glide needs a little slack in variation prices of
coefficients so it can keep the *nominal* steering direction. -/
private theorem track_of {j : Slot} {a} {b : Sheet R[ε]}
    (t : u.rig.Stage ((v (some j.1)).dual a) e d b)
    (same : b.fst = u.rig.base.fst)
    (g : b.Funded ((v (some j.1)).dual (a-d)) (d-e))
    (cp : ((v (some j.1)).dual (a-d)).vec 0 (u.rig.P j.1)) :
    Track u.rig ((v (some j.1)).dual a) e d b j (go u j.1) (foot u j.1) := by
  have z : 0 ≤ Ep.z := (Epoch.tiny_pos _).le
  have s := (f.budget (some j.1)).slope

  refine ⟨⟨t, z, ?_, ?_, ?_, ?_⟩, f.trace j.1 a, f.along j.1 a⟩
  · exact fun i k => ⟨f.here.ok.DP _ i _ k, (s (cp k).2 i).mono (by price)⟩
  · intro i k
    refine ⟨?_, (s (g.metric k).2 i).mono (by price)⟩
    change (v _).pay _ (D i (b.fst.g k))
    rw [same]
    exact f.here.ok.Dg _ i k
  · intro k
    refine ⟨?_, (g.aux k).2.mono (by price)⟩
    change (v _).pay _ (b.fst.a k)
    rw [same]
    exact (f.here.ok.base _).aux k
  · have c : ((v (some j.1)).dual (a-d)).vec 0 (Raw.mv b.u (u.rig.P j.1)) := by reckon
    have m : (atFst D).vec 0 (Raw.mv b.u (u.rig.P j.1))
        (Raw.mv b.fst.u (fstV (u.rig.P j.1))) := by
      reckon only [g.toGood.fst_link D, vec_fst D (u.rig.P j.1)]
    rw [same] at m
    intro k
    rw [Pi.sub_apply]
    constructor
    · have e : (Raw.mv b.u (u.rig.P j.1) k).fst = (go u j.1 k).fst := m k
      rw [TrivSqZeroExt.fst_sub, e, sub_self]; exact .zero
    · rw [TrivSqZeroExt.snd_sub, show (go u j.1 k).snd = 0 from rfl, sub_zero]
      exact (c k).2.mono (by price)

theorem track_dirty (j : Slot) :
    Track u.rig ((v (some j.1)).dual 256) e d u.actual j (go u j.1) (foot u j.1) := by
  have t := f.dirty (some j.1) (a := 256) (by price)
  have t' := f.dirty (some j.1) (a := 256-d) (by price [t.lt, t.hi])
  exact f.track_of t f.repositions.same.symm t'.funded (t'.sized.P _)

theorem track_canon {q : Engine.Reading R} (c : u.Clear e v r q) (j : Slot) :
    Track u.rig ((v (some j.1)).dual (lid r)) e d u.rig.base j (go u j.1) (foot u j.1) := by
  have t := f.canon (some j.1) le_rfl
  apply f.track_of t rfl
  · exact Sheet.funded_dual.mpr ⟨(Sheet.funded_dual.mp t.funded).1,
      (f.here.ok.dBase _).mono (by
        change r-e ≤ _
        price [t.lt])⟩
  · exact fun k => ⟨(t.sized.P _ k).1, (c.dP _ k).mono (by price [t.lt, t.hi])⟩

end Desk

end Fab

/-! ## Gauge correction

We compute an infinitesimal correction of the whole actual lineup.
This correction takes values in the *whole dual* coefficient algebra.
In the end only its nominal part is added, as a variation; using
the duals throughout means we can use the actual phase differential
and actual base fields directly.

The canonical lineup itself will be this corrected lineup with
the top metric contribution trimmed back off.
-/

namespace Engine

open Fab Nil

variable (u : Engine D)

/-- Phase derivative in the full lineup. -/
abbrev full := u.rig.high.diff

/-- Embed a nominal field as the empty mode. -/
def embed (x : R) : Band R[ε] := Nil.C (still x)

def gauge : Four (Band R[ε]) := vecMap embed u.chart

/-- Provisional correction (before enforcing the constraints). -/
def first : Sheet (Band R[ε]) :=
  let a := u.actual.snd
  let b := u.rig.base.snd
  Sheet.mk (u.sol.act u.full u.gauge (embed u.boost) u.sol.g)
    (vecMap embed (b.a - a.a)) (embed (b.lam - a.lam))
    (vecMap embed (b.f - a.f))

/-- Final correction. -/
def curr (U : Four (Band R[ε])) : Sheet (Band R[ε]) :=
  u.first + Sheet.wave (u.sol.J u.full U)

/-- Constraint displacement to be erased in positive proper degrees. -/
def want : Four (Band R[ε]) :=
  let w := u.sol.linC u.full u.first
  vecMap Nil.C (coeffV w ∅) - w

/-- Right hand side in acceleration form. -/
def request : Four (Band R[ε]) :=
  u.sol.r • Raw.mv u.sol.u u.want

/-- Provisional metric-variation single slots (modulo pure variation
terms in this correction). -/
def debt (j : Slot) : Ten R[ε] :=
  vecMap still (sndV (coeffV u.sol.g {j})) + coeffV u.first.g {j}

/-- Single slot Picard relation of a gauge vector. -/
def sets (j : Slot) (x : Four R[ε]) : Prop :=
  Pass u.rig u.actual j (go u j.1) (partner u j.1) (foot u j.1)
    (coeffV u.request {j}) (u.debt j) x x

/-- Gauge correction, specifying the single slots through their
Picard relation. -/
structure Settled (U : Four (Band R[ε])) : Prop where
  empty : coeffV U ∅ = 0
  top : coeffV U univ = 0
  single (j) : u.sets j (coeffV U {j})
  higher (s) : Off s → coeffV (u.sol.xAux u.full U) s = coeffV u.request s

variable {u}

theorem actual_good [Epoch] {e d : ℝ} (s : u.Scene e d) (i : u.Input) :
    u.sol.Good := i.lineup.good s.actual.toGood

theorem settle [Epoch] [Ladder] {e d : ℝ} (s : u.Scene e d) (i : u.Input) :
    ∃ U, u.Settled U := by
  have f := globalDesk s
  have c := complete_dual s.complete 256
  have single (j) : ∃ x, u.sets j x :=
    (f.track_dirty j).find (f.partner_cost none _ (by price))
      (f.all none _) c (lifts s _) _ _
  choose v hv using single

  obtain ⟨U, hv0, hvs, hvt, hvf⟩ :=
    (steps_wave u.rig.high.tri (actual_good s i) i.lineup.base .x 0).extend
      (f.dirty none (by price)) c (f.all none _) v (coeffV u.request)
  exact ⟨U, hv0, hvt, fun j => by rw [hvs]; exact hv j, hvf⟩

end Engine

namespace Fab

open Nil

variable {s : Chord} {x : ι → Band R} {a : ι → R}

omit [Algebra ℚ R] in
theorem face_smul (f : FaceV s x a) (y : Band R) :
    FaceV s (y • x) (base y • a) :=
  fun k => (f k).mul_left _

theorem face_mv {x : Four (Band R)} {a}
    (f : FaceV s x a) (g : Ten (Band R)) :
    FaceV s (Raw.mv g x) (Raw.mv (coeffV g ∅) a) := by
  let P := RateLink.face (Diff.silent (Fin 4) R) s
  have t : P.vec 0 g (coeffV g ∅) := fun _ => RateLink.face_zero.mpr rfl
  have u : P.vec 1 x a := RateLink.face_vec.mpr f
  have k : P.vec 1 (Raw.mv g x) (Raw.mv (coeffV g ∅) a) := by reckon
  exact RateLink.face_vec.mp k

omit [Algebra ℚ R] in
theorem mv_zero (g : Ten R) : Raw.mv g 0 = 0 := by funext; simp [Raw.mv]

end Fab

namespace Engine

open Fab Nil

variable {u : Engine D}

theorem request_empty (u : Engine D) : coeffV u.request ∅ = 0 := by
  have w : FaceV ∅ u.want 0 := by
    intro k
    have zero : base (u.want k) = (0 : Four R[ε]) k := by
      simp only [want, Pi.sub_apply, vecMap, RingHom.map_sub, base_C]
      exact sub_self _
    exact zero ▸ Face.empty _
  unfold request
  rw [(face_smul (face_mv w _) _).coeff, mv_zero, smul_zero]

namespace Settled

variable {U : Four (Band R[ε])} (k : u.Settled U)
include k

theorem face_empty : FaceV ∅ U 0 :=
  k.empty ▸ (show FaceV ∅ U (coeffV U ∅) from fun _ => Face.empty _)

theorem face (j) : FaceV {j} U (coeffV U {j}) := by
  apply FaceV.mk rfl
  intro s hs
  have n := card_lt_card hs
  rw [card_singleton] at n
  rw [show s = ∅ from card_eq_zero.mp (by omega), k.empty]

variable [Epoch] [Ladder] {e d : ℝ}
variable (sec : u.Scene e d) (i : u.Input)
include sec i

theorem met (s) (hs : s ≠ univ) :
    coeffV (u.sol.xAux u.full U) s = coeffV u.request s := by
  have g := actual_good sec i
  rcases small_cases hs with rfl | ⟨j, rfl⟩ | o
  · rw [(u.rig.high.tri.xAux g i.lineup.base k.face_empty).coeff, u.request_empty]
    exact (op_linear D.onDual sec.actual.toGood .x _).zero
  · rw [(u.rig.high.tri.xAux g i.lineup.base (k.face j)).coeff,
      u.rig.high.freqAt_singleton]
    exact ((globalDesk sec).track_dirty j).solution (k.single j)
  · exact k.higher _ o

end Settled

omit [Algebra ℚ R] in
theorem mv_sub (g : Ten R) (v w : Four R) :
    Raw.mv g (v-w) = Raw.mv g v - Raw.mv g w := by
  funext; simp [Raw.mv, mul_sub, sum_sub_distrib]

omit [Algebra ℚ R] in
theorem mv_smul (g : Ten R) (c : R) (v : Four R) :
    Raw.mv g (c • v) = c • Raw.mv g v := by
  funext; simp [Raw.mv, mul_sum, mul_left_comm]

private theorem contract {b : Sheet R} (g : b.Good)
    (v w : Four R) : unpack b.u 0 0 • Raw.mv b.g (v - b.r • Raw.mv b.u w)
      = unpack b.u 0 0 • Raw.mv b.g v - w := by
  rw [mv_sub, mv_smul, g.inv.mv_mv, smul_sub, smul_smul, g.mul, one_smul]

private theorem corr {b : Sheet R} (g : b.Good) {a c} (scale : b.Scaled D a c)
    (u : Four R) (t : Sheet R) (low : Four R) :
    unpack b.u 0 0 • Raw.mv b.g
        (b.xAux D u - b.r • Raw.mv b.u (low - b.linC D t)) =
      b.linC D (t + Sheet.wave (b.J D u)) - low := by
  rw [contract g, (g.linC_linear _).add, g.linC_J scale, sub_sub_eq_add_sub, add_comm]

omit [Algebra ℚ R] in
private theorem drop {x y : Four (Band R)} {s} (ne : s ≠ ∅) {z : Four R}
    (hit : coeffV x s = 0) (e : x = y - vecMap Nil.C z) :
    coeffV y s = 0 := by
  subst x
  funext l
  have a := congrFun hit l
  simp only [coeffV, Pi.sub_apply, vecMap, coeff_sub, coeff_C, ite_eq_right ne, sub_zero] at a
  exact a

variable [Epoch] {e d : ℝ}

theorem sol_scale (sec : u.Scene e d) (i : u.Input) : ∃ p q, u.sol.Scaled u.full p q := by
  obtain ⟨_, _, h⟩ := sec.actualScaled
  exact ⟨_, _, i.lineup.scaled h u.rig.high.diff_C⟩

/-- The final correction leaves positive constraint coefficients
untouched below the top degree. -/
theorem Settled.linC [Ladder] {U} (k : u.Settled U)
    (sec : u.Scene e d) (i : u.Input) (s : Chord) (ne : s ≠ ∅) (hs : s ≠ univ) :
    coeffV (u.sol.linC u.full (u.curr U)) s = 0 := by
  obtain ⟨_, _, scale⟩ := sol_scale sec i
  have g := actual_good sec i
  have p := FaceV.agree (s := univ)
    (fun a ha => k.met sec i a (ne_of_lt ha))
  have hit := (face_smul (face_mv p u.sol.g) (unpack u.sol.u 0 0)).lower s
    (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hs⟩)
  refine drop (z := coeffV (u.sol.linC u.full u.first) ∅) ne hit ?_
  rewrite [request, want, curr]
  with_reducible_and_instances exact corr g scale U u.first _

end Engine

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
