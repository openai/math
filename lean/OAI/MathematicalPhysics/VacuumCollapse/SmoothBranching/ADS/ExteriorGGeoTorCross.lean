module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorCeleste
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Casting and its inverse, at launch

We can pass back and forth between mixed and target coordinates on
the two thick windows. In the setting considered here, the casting
map is (after factoring a radial translation) so close to identity
that we have the luxury of contraction in the **valuation** metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace Ext.G
open scoped RealArith

open ZoomCalc Set
open scoped FastAdd

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Price.bring {A : Type} [AddCommGroup A] [Prices A]
    [PriceGroup A] {x y : A} {p : ℝ} (h : Price p (x-y)) (k : Price p y) :
    Price p x := by simpa only [sub_add_cancel] using h.add k

theorem Pad.Map.of_small [Zoom] {A A₀ B B₀ : Type} [Reps A A₀] [Reps B B₀]
    [Prices B] [Arcs B] [AddCommGroup B] [Module K B] [Cart B]
    [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
    {P : Pad A} {M : Mesh B} {f g : A → B} {p : ℝ}
    (h : P.Map M.pad g) (c : M.Cozy) (k : Fringe P p (fun x => f x - g x)) (l : M.cost < p) :
    P.Map M.pad f := by
  simpa only [add_sub_cancel] using h.move_disc c k (fun _ hx => (k.price hx).high l)

namespace Tor
section
variable [Zoom]

variable {A : Type} [AddCommGroup A] [Prices A]

/-- Invert a small change of variables, working on small discs. -/
def recoil (w : ℝ) (f : A → A) (x : A) : A :=
  fixedZ (fun y => x - f y) (disc w x)

variable [Arcs A] {A₀ : Type} [Reps A A₀]

structure Small (M : Mesh A) (p : ℝ) (f : A → A) : Prop where
  fringe : Fringe M.pad p f
  cozy : M.Cozy
  lt : M.cost < p

namespace Small

variable [ArcTheory] [Module K A] [Cart A]
  {M : Mesh A} {p : ℝ} {f : A → A} {x : A} (h : Small M p f)
include h

omit [ArcTheory] in
theorem residual (hx : x ∈ M.s) :
    Price p (x - f x - x) := by
  rw [sub_right_comm, sub_self, zero_sub]; exact (h.fringe.price hx).neg

theorem lip (hx : x ∈ M.s) :
    PriceLip (p-M.cost) (fun y => x - f y) (disc M.cost x) :=
  ((Hol.const _).sub (h.fringe.hol_disc h.cozy hx)).priceLip_disc_sub (c := x) fun _ hy => by
    rw [sub_right_comm, sub_self, zero_sub]
    exact (h.fringe.price (h.cozy.sub hx (h.cozy.disc hx hy))).neg

theorem basin (hx : x ∈ M.s) :
    BasinZ (fun y => x - f y) (disc M.cost x) :=
  .of_disc (h.lip hx) (sub_pos.mpr h.lt) ((h.residual hx).high h.lt)

omit [ArcTheory] [Module K A] [Cart A] in
theorem moves (hx : x ∈ M.s) : x + f x ∈ M.s :=
  h.cozy.sub hx (h.cozy.disc hx (mem_disc.mpr (by
    rw [add_sub_cancel_left]; exact (h.fringe.price hx).high h.lt)))

theorem right (hx : x ∈ M.s) :
    recoil M.cost f x + f (recoil M.cost f x) = x :=
  (sub_eq_iff_eq_add.mp (h.basin hx).fixed).symm

theorem left (hx : x ∈ M.s) :
    recoil M.cost f (x + f x) = x :=
  (h.basin (h.moves hx)).eq
    (mem_disc.mpr (High.sub_symm (by
      rw [add_sub_cancel_left]; exact (h.fringe.price hx).high h.lt)))
    (add_sub_cancel_right ..)

variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem diff : Fringe M.pad p (fun x => recoil M.cost f x - x) := by
  have seq (n : ℕ) : Fringe M.pad p (fun x => (fun y => x - f y)^[n] x - x) := by
    induction n with
    | zero => simpa only [Function.iterate_zero_apply,sub_self] using
                (Fringe.const (P := M.pad) (Price.zero (A := A) (p := p)))
    | succ n ih =>
      refine (h.fringe.comp (Pad.Map.id.of_small h.cozy ih h.lt)).neg.congr fun x _ => ?_
      rw [Function.iterate_succ_apply', sub_right_comm, sub_self, zero_sub]
  refine Fringe.limit fun q => ?_
  obtain ⟨n,l⟩ := exists_nat_gt ((q-p)/(p-M.cost))
  have l' := (div_lt_iff₀ (sub_pos.mpr h.lt)).mp l
  refine ⟨_,seq n,fun x hx => ?_⟩
  rw [sub_sub_sub_cancel_right]
  exact Price.sub_symm (((h.basin hx).price_iterate (h.lip hx) mem_disc_self
    (h.residual hx) n).mono (by rarith [l']))

theorem map : M.pad.Map M.pad (recoil M.cost f) :=
  Pad.Map.id.of_small h.cozy h.diff h.lt

end Small
end

theorem scale_diff {A B : Type} [Zoom] [ArcTheory]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {x v : A} {p q : ℝ} (h : HolAt f x) (k : Price p v)
    (l : ∀ w, Price 0 w → Price q (difZ f x w)) :
    Price (p+q) (difZ f x v) := by
  have b := (Price.mon p).smul (l _ (((Price.mon (-p)).smul k).mono (by rarith)))
  rwa [h.difZ_dir_smul, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul] at b

open TS
private theorem cast_error_eq [Zoom] (b : Booth K) (A : TS K → K) (z : TS K) :
    z.castTo A - b.east z = (0,(gradTS A z - b.offset z • vertical).2.2,0) := by
  symm
  rw [castTo, Booth.east, slideR_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change 0 = z.1 - (z.1+_ • (0 : K))
    rw [smul_zero,add_zero,sub_self]
  · exact (add_sub_add_left_eq_sub ..).symm
  · change 0 = z.2.2 - (z.2.2+_ • (0 : KV 3))
    rw [smul_zero,add_zero,sub_self]

variable [Request] [Design] [Block]

theorem polish_width : Aurora.width < polish := by price []

theorem polish_spin : T.sVal ≤ polish := spin_width.trans polish_width.le

variable [Aurora] [Aria]

/-- Error in casting, viewed as a function on the target band. -/
def miss (A : TS K → K) (z : TS K) : TS K :=
  (Aria.booth.back z).castTo A - z

/-- Canonical choice of projection. -/
def project (A : TS K → K) (z : TS K) : TS K :=
  Aria.booth.back (recoil Aurora.width (miss A) z)

variable [Aurora.Sound] [Aria.Sound] [ArcTheory]

/-- An admissible generator in the launch setting. -/
structure Script (a : Note) (A : TS K → K) : Prop where
  fringe : Fringe a.desk.flat 0 A
  gradient : ∀ z, a.desk.Flat z →
    Price polish (gradTS A z - gradTS Aria.booth.initialA z)

namespace Script
variable [ElemTheory] {a : Note} {A : TS K → K} (h : Script a A)
include h

theorem near (z) (hz : a.desk.Flat z) :
    Price polish (gradTS A z - Aria.booth.offset z • vertical) :=
  (h.gradient z hz).sub_trans ((Aria.initialA_error a.aperture hz).mono (by price []))

omit h in
private theorem root (a : Note) :
    Fringe a.desk.flat T.sVal (fun z => Aria.booth.offset z • vertical) :=
  (a.desk.offset.smul (.const (price_ep 1))).mono (add_zero _).ge

theorem grad :
    Fringe a.desk.flat T.sVal (gradTS A) :=
  (h.fringe.grad a.desk.cozy).reprice fun z hz =>
    by simpa only [sub_add_cancel] using ((h.near z hz).mono polish_spin).add ((root a).price hz)

theorem trim :
    Fringe a.desk.flat polish (fun z => gradTS A z - Aria.booth.offset z • vertical) :=
  (h.grad.sub (root a)).reprice h.near

theorem cast_error :
    Fringe a.desk.flat polish (fun z => z.castTo A - Aria.booth.east z) :=
  ((Fringe.const (.zero (A := K))).pair
    (h.trim.snd.snd.pair (.const (.zero (A := KV 3))))).congr fun _ _ => (cast_error_eq ..).symm

theorem small :
    Small (a.desk.grid false .short) polish (miss A) :=
  ⟨((h.cast_error.restrict a.desk.short_flat).comp a.desk.back).congr
    (fun z _ => by
      change _ - Aria.booth.east (Aria.booth.back z) = _
      rw [Booth.east_back]; rfl),
    a.desk.cozy,polish_width⟩

theorem cast : a.desk.hole.Map a.desk.deep (castTo A) :=
  a.desk.east.of_small a.desk.cozy (h.cast_error.restrict a.desk.short_flat) polish_width

theorem cast_long : a.desk.flat.Map a.desk.long (castTo A) :=
  a.desk.east_long.of_small a.desk.cozy h.cast_error polish_width

theorem proj : a.desk.deep.Map a.desk.hole (project A) :=
  a.desk.back.comp h.small.map

variable {z : TS K}

theorem land (hz : a.desk.Deep z) : a.desk.Hole (project A z) :=
  h.proj.maps hz

theorem right (hz : a.desk.Deep z) : (project A z).castTo A = z := by
  have e := h.small.right hz
  rw [miss, add_sub_cancel] at e
  exact e

theorem left (hz : a.desk.Hole z) : project A (z.castTo A) = z := by
  have e := h.small.left hz.east
  rw [miss, add_sub_cancel, Booth.back_east] at e
  exact (congrArg Aria.booth.back e).trans (Aria.booth.back_east z)

theorem proj_diff :
    Fringe a.desk.deep T.sVal (fun z => project A z - z) := by
  let k := (h.grad.restrict a.desk.short_flat).comp h.proj
  refine ((Fringe.const (.zero (A := K))).pair
    (k.snd.snd.neg.pair (.const (.zero (A := KV 3))))).congr fun z hz => ?_
  change ((0 : K),-(gradTS A (project A z)).2.2,(0 : KV 3)) = _
  generalize hy : project A z = y
  have e : y.castTo A = z := hy ▸ h.right hz
  rw [← e, castTo]
  refine Prod.ext (sub_self _).symm (Prod.ext ?_ (sub_self _).symm)
  change -_ = _ - (_ + _)
  rw [← sub_sub, sub_self, zero_sub]

theorem hol (hz : a.desk.Flat z) : HolAt A z :=
  h.fringe.holAt a.desk.cozy hz

theorem hol_proj (hz : a.desk.Deep z) : HolAt (project A) z := by
  simpa only [sub_add_cancel] using (h.proj_diff.holAt a.desk.cozy hz).add .id

variable {p : ℝ} {v : TS K}

theorem hessian (hz : a.desk.Flat z) (k : Price p v) :
    Price (p+s 294) (difZ (gradTS A) z v) := by
  have g := h.grad.holAt a.desk.cozy hz
  refine scale_diff g k (fun v kv => ?_)
  have j := (h.trim.diff a.desk.cozy kv).price hz
  have m := Aria.holAt_offset hz.crown
  rw [g.difZ_sub (m.smul (.const _)), m.difZ_smul (.const _), difZ_const, smul_zero,
    add_zero] at j
  change Price (polish-Aurora.width) _ at j
  exact (j.mono (by price [])).bring
    (((Aria.offset_slope hz.crown kv).smul (price_ep 1)).mono (by price []))

theorem d_cast (hz : a.desk.Flat z) (k : Price p v) :
    Price (p+s 294) (difZ (castTo A) z v - v) := by
  rw [(hasDifZ_cast (h.hol hz) v).difZ]
  apply Price.pair
  · change Price _ (v.1 - v.1)
    rw [sub_self]; exact .zero
  · apply Price.pair
    · change Price _ (v.2.1 + _ - v.2.1)
      rw [add_sub_cancel_left]
      exact (h.hessian hz k).snd.snd
    · change Price _ (v.2.2 - v.2.2)
      rw [sub_self]; exact .zero

theorem d_right (hz : a.desk.Deep z) (v : TS K) :
    difZ (castTo A) (project A z) (difZ (project A) z v) = v := by
  have i := holAt_cast (h.hol ((h.land hz).flat a.desk.look))
  rw [← i.difZ_comp (h.hol_proj hz), difZ_congr ((a.desk.cozy.around hz).mono
    (fun _ hx => h.right hx)), difZ_id]

theorem dp (hz : a.desk.Deep z) (k : Price p v) : Price p (difZ (project A) z v) := by
  by_cases e : difZ (project A) z v = 0
  · rw [e]; exact .zero
  obtain ⟨q,b⟩ := exists_exact e
  have d := h.d_cast ((h.land hz).flat a.desk.look) b.price
  rw [h.d_right hz] at d
  have r := b.add (d.high (by price []))
  rw [add_sub_cancel] at r
  exact b.price.mono (r.price_iff.mp k)

theorem d_proj (hz : a.desk.Deep z) (k : Price p v) :
    Price (p+s 294) (difZ (project A) z v - v) := by
  have d := h.d_cast ((h.land hz).flat a.desk.look) (h.dp hz k)
  rw [h.d_right hz] at d
  exact d.sub_symm

theorem proj_lip (hz : a.desk.Deep z) {y : TS K} (k : Price p (y-z))
    (l : Aurora.width < p) : Price p (project A y - project A z) := by
  have b := (h.proj_diff.hol_disc a.desk.cozy hz).add .id
  simp only [sub_add_cancel] at b
  exact (b.price_sub_of_difZ (fun _ hx _ => h.dp
    (a.desk.cozy.sub hz (a.desk.cozy.disc hz hx))) (k.high l) mem_disc_self k).mono (zero_add _).ge

theorem error (hz : a.desk.Hole z) {y : TS K} (k : Price p (y - z.castTo A))
    (l : Aurora.width < p) : Price p (project A y - z) :=
  h.left hz ▸ h.proj_lip (h.cast.maps hz) k l

theorem compare {B} (j : Script a B) (l : Aurora.width < p)
    (k : ∀ x, a.desk.Hole x → Price p (gradTS A x - gradTS B x))
    (hz : a.desk.Deep z) : Price p (project A z - project B z) := by
  refine h.error (j.land hz) ?_ l
  have b : ∀ x, a.desk.Hole x → Price p (x.castTo B - x.castTo A) := by
    intro x hx
    suffices x.castTo B - x.castTo A = (0,(gradTS B x).2.2 - (gradTS A x).2.2,0) from
      this.symm ▸ Price.zero.pair ((k _ hx).snd.snd.sub_symm.pair .zero)
    exact Prod.ext (sub_self _) (Prod.ext (add_sub_add_left_eq_sub ..) (sub_self _))
  simpa only [j.right hz] using b _ (j.land hz)

end Script

omit [ArcTheory] in
theorem act_thick (m : Motion) {e i j i' j' z z'}
    (h : Aria.booth.Thick e i j z) (k : Aria.booth.Thick e i' j' z')
    (w : (m.act z).2.2 0 = z'.2.2 0) :
    Aria.booth.Thick e i j (m.act z) := by
  have yd : |(m.act z).2.1 2| = |z.2.1 2| := by
    rcases sq_eq_one_iff.mp m.d_sq with p|p <;> simp [m.y_act,p]
  have b : Aria.booth.boost ((m.act z).2.1 2) = Aria.booth.boost (z.2.1 2) := by
    rw [Aria.Sound.boost_eq _ (yd.trans_le (strip_two h.strip)),
      Aria.Sound.boost_eq _ (strip_two h.strip), m.y_act]
    rcases sq_eq_one_iff.mp m.d_sq with p|p <;> simp [p,Aurora.Sound.boost_even]
  have p : Aria.booth.pSlot (m.act z) = m.e * Aria.booth.pSlot z := by
    unfold Booth.pSlot
    rw [m.pr_act, m.I_act, mul_left_comm _ m.l, mul_assoc,
      mul_div_mul_left _ _ m.pos.ne', mul_div_assoc]
  exact ⟨⟨yd.trans_lt h.crown.lat,w.trans_lt k.crown.west,w.symm ▸ k.crown.unit,
    by rw [m.c_act]; exact h.crown.c_low⟩,
    w.symm ▸ k.lo, w.symm ▸ k.hi, by rw [m.c_act]; exact h.c,
    by rw [Booth.rSlot,m.r_act,b,m.c_act]; exact h.r,
    by rw [p]; rcases sq_eq_one_iff.mp m.e_sq with q|q <;> simpa [q] using h.p⟩

namespace Script
variable [ElemTheory] {a : Note} {A : TS K → K} (h : Script a A) {z : TS K}
include h

theorem proj_p (hz : a.desk.Deep z) : (project A z).2.2 = z.2.2 :=
  congrArg (fun z => z.2.2) (h.right hz)

theorem proj_t (hz : a.desk.Deep z) : (project A z).1 = z.1 :=
  show ((project A z).castTo A).1 = _ from congrArg Prod.fst (h.right hz)

theorem proj_act {m : Motion} (l : m.Law a.desk.hole.s (m.l*m.e) A)
    (hx : a.desk.Deep z) (hy : a.desk.Deep (m.act z)) :
    project A (m.act z) = m.act (project A z) := by
  have i := h.land hx
  have j := act_thick m i hy (by rw [m.pφ_act, m.pφ_act, h.proj_p hx])
  have e := h.left j
  have k := (h.fringe.restrict a.desk.short_flat).link a.desk.cozy l i j
  rwa [k.cast,h.right hx] at e

end Script

end Tor

theorem gradTS_sub [Zoom] [ArcTheory] {A B : TS K → K} {z : TS K}
    (h : HolAt A z) (k : HolAt B z) :
    gradTS (A-B) z = gradTS A z - gradTS B z :=
  Prod.ext (h.difZ_sub k _) (Prod.ext
    (funext fun _ => h.difZ_sub k _)
    (funext fun _ => h.difZ_sub k _))

namespace Tor
open scoped KArith

namespace Desk

variable [Zoom] [ArcTheory] (D : Desk) {m : Bool} {j : Booth.Span}
  {p : ℝ} {f : TS K → K}

theorem west : (D.pool m j).Map (D.pool m j) TS.west :=
  (D.fee.west D.rates D.well).map fun _ hz => Booth.Thick.west hz D.look.aperture

theorem rehom (h : Fringe (D.pool m j) p f) :
    Fringe (D.pool m j) p (G.rehom f) :=
  ((D.fee.mom D.well).fringe.apply 0).neg.mul0K
    (h.comp D.west)

theorem clean [ElemTheory] (h : Fringe D.deep p f) :
    Fringe D.deep (p+D.s-D.w) (G.clean f) :=
  let k := D.rehom h
  ((k.mono (by rarith [D.look.le])).sub (D.jet k)).congr fun _ _ => (sub_sub ..).symm

end Desk

/-! ## API for working with stored forms -/

/-- Separate apertures at low cost. -/
structure Room [Zoom] (x y : K) : Prop where
  lt : x < y
  low : Low 0 (y-x)

theorem room [Zoom] {x y : K} (h : x+0.0000001 ≤ y) : Room x y :=
  ⟨by karith [h],low_coin (by karith [h])⟩

theorem Room.step [Zoom] {x y z : K} (h : Room x y) (k : y ≤ z) : Room x z :=
  ⟨h.lt.trans_le k, fun ⟨_,l,g⟩ => h.low ⟨_,l,g.of_le (sub_nonneg.mpr h.lt.le) (by karith [k])⟩⟩

variable [Request] [Design] [Block]

/-- Work within a form on a thicker region at a slightly narrower aperture. -/
structure View [Aria] (a : Note) (sky : KV 4 → KMat 4 4) (e l : K)
    (b : Testament K) (π : TS K → TS K) : Prop extends Form sky e l b π where
  size : |e| ≤ 6
  pos : 0 < l
  room : Room e a.e

/-- The required form of booth data, i.e. as in the blueprint except
with new frequency. -/
def SetUp [Aria] (b : Booth K) : Prop :=
  b = { Aria.booth with freq := b.freq }

namespace SetUp
variable [Aria] {b : Booth K} (h : SetUp b)
include h

theorem eq : b = { Aria.booth with freq := b.freq } := h

theorem ticks : b.toTicks = Aria.booth.toTicks := by rw [h.eq]

theorem far : b.Far = Aria.booth.Far := by rw [h.eq]; rfl

theorem shore : b.Shore = Aria.booth.Shore := by rw [h.eq]; rfl

theorem wide : b.Wide = Aria.booth.Wide := by rw [h.eq]; rfl

theorem initialA : b.initialA = Aria.booth.initialA := by rw [h.eq]; rfl

theorem boost : b.boost = Aria.booth.boost := by rw [h.eq]

end SetUp

variable {e l : K} {a : Note}
  {b : Testament K} {π : TS K → TS K} {sky : KV 4 → KMat 4 4}

theorem Form.setup [Aria] (h : Form sky e l b π) : SetUp b.toBooth := h.booth

theorem slow_mono {τ τ' : ℝ} {S T : Set (TS K)} (k : τ' ≤ τ) (i : S ⊆ T) :
    (slow τ S).pad ≤ (slow τ' T).pad := Mesh.pad_mono ⟨i, fun _ _ _ h =>
      ⟨h.t.mono k,h.lon,h.r,h.lat,h.p⟩⟩

namespace View
variable [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory]
  (v : View a sky e l b π) {z : TS K}
include v

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] in
theorem bound : |e| ≤ 8 := v.size.trans (by karith)

theorem wide (hz : a.desk.Flat z) : z ∈ b.Wide e :=
  v.setup.wide.symm ▸ hz.wide Aria.scale_pos v.bound v.room.lt v.room.low

theorem far (hz : a.desk.Deep z) : z ∈ b.Far e :=
  v.setup.far.symm ▸ hz.far Aria.scale_pos v.bound v.room.lt v.room.low

theorem shore (hz : a.desk.Hole z) : z ∈ b.Shore e :=
  v.setup.shore.symm ▸ hz.shore Aria.scale_pos v.bound v.room.lt v.room.low

theorem deep : a.desk.deep ≤ (slow longRate (b.Far e)).pad :=
  slow_mono a.slow fun _ hz => v.far hz

theorem a_fringe (a' : Note) : Fringe a'.desk.flat 0 b.A :=
  a'.desk.rehom (v.cargo.face_slow.restrict (slow_mono a'.slow (subset_univ _)))

variable [ElemTheory]

theorem gradient' (hz : z ∈ b.Wide e) :
    Price polish (gradTS b.A z - gradTS Aria.booth.initialA z) := by
  have g := v.gradient z hz
  rw [v.setup.wide] at hz
  let n : Note := { a with e := e, aperture := v.bound }
  have m : n.desk.Flat z := Booth.of_wide Aria.scale_pos v.bound hz
  rwa [v.setup.initialA, gradTS_sub ((v.a_fringe n).holAt n.desk.cozy m)
    (n.desk.initialA.holAt n.desk.cozy m)] at g

theorem script : Script a b.A :=
  ⟨v.a_fringe _,fun _ hz => v.gradient' (v.wide hz)⟩

theorem error (hz : z ∈ b.Shore e) :
    Price polish (z.castTo b.A - Aria.booth.east z) := by
  rw [v.setup.shore] at hz
  have h := Booth.shore_wide Aria.scale_pos Aria.modest v.bound hz
  rw [cast_error_eq]
  exact Price.zero.pair (((v.gradient' (v.setup.wide.symm ▸ h)).sub_trans
    ((Aria.initialA_error v.bound (Booth.of_wide Aria.scale_pos v.bound h)).mono
      (by price []))).snd.snd.pair .zero)

omit [ElemTheory] in
theorem kl (hz : a.desk.Hole z) : b.pkl sky b.A b.Q z = 0 :=
  v.equation z (v.shore hz)

theorem proj (hz : a.desk.Deep z) (k : z ∈ b.Far (e+1)) :
    π z = project b.A z := by
  obtain ⟨m,c⟩ := v.right_inv z k
  have d := v.error m
  rw [c] at d
  have h : a.desk.Deep (Aria.booth.east (π z)) :=
    hz.near a.desk.look (d.sub_symm.high polish_width)
  have i : a.desk.Hole (Aria.booth.back (Aria.booth.east (π z))) := h.back
  rw [Booth.back_east] at i
  have j := v.script.left i
  rw [c] at j
  exact j.symm

theorem proj_eq (hz : a.desk.Deep z) (k : Room (e+1) a.e) :
    π z = project b.A z :=
  v.proj hz (v.setup.far.symm ▸ hz.far Aria.scale_pos (by
    obtain ⟨l,h⟩ := abs_le.mp v.size
    exact abs_le.mpr ⟨by karith [l],by karith [h]⟩) k.lt k.low)

theorem q_error :
    Fringe a.desk.deep dust (fun z => b.Q z - initialQ z) :=
  let h := a.desk.clean (v.cargo.loft_slow.restrict (slow_mono a.slow (subset_univ _)))
  (h.sub (a.desk.initialQ.mono (show 0+T.sVal-Aurora.width ≤ T.sVal+T.sVal by price []))).reprice
    (fun _ hz => v.quadratic _ (v.far hz))

theorem q : Fringe a.desk.deep (T.sVal+T.sVal) b.Q := by
  simpa only [sub_add_cancel] using
    ((v.q_error.mono (show T.sVal+T.sVal ≤ dust by price [])).add a.desk.initialQ)

omit [ElemTheory] in
theorem f : Fringe a.desk.deep T.sVal (fun z => b.freq (z.1,z.c) - nu) :=
  ((v.cargo.phase.restrict v.deep).sub (.const price_nu)).reprice
    (fun _ _ => v.freq _)

omit [ElemTheory] in
theorem spin : Fringe a.desk.deep (s 295) (fun z => b.yawRate (z.1,z.c)) :=
  v.yaw_slow.restrict v.deep

omit [ElemTheory] in
theorem inv_spin : Fringe a.desk.deep (-T.sVal) (fun z => (b.yawRate (z.1,z.c))⁻¹) :=
  v.inverse.restrict v.deep

theorem target : Fringe a.desk.deep 0 (b.target b.Q) :=
  (a.desk.I.fringe.mul0K (v.cargo.phase.restrict v.deep)).add
    (v.q.mono (by price []))

omit [ElemTheory] in
theorem spin_pos (hz : a.desk.Deep z) : 0 < b.yawRate (z.1,z.c) :=
  (mul_pos v.pos (show 0 < b.scale from v.setup.ticks.symm ▸ Aria.scale_pos)).trans_le
    (v.positive _ ⟨(v.far hz).2.2.1,hz.crown.c_le⟩)

end View

variable [Aurora] [Aria] [Orb.Chart]

theorem old [Orb.Chart.OK] (r : Room (-4) a.e) :
    View a Aurora.round (-4) 0.002 Orb.Chart.pact Orb.Chart.proj :=
  ⟨Orb.Chart.OK.form,by rw [abs_le]; constructor <;> karith, by karith,r⟩

omit [Aurora] in
theorem now [Actual] [Actual.OK] (r : Room (-3) a.e) :
    View a Aria.sky (-3) 0.001 Actual.pact Actual.proj :=
  ⟨Actual.OK.form,by rw [abs_le]; constructor <;> karith, by karith,r⟩

end Tor
end Ext.G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
