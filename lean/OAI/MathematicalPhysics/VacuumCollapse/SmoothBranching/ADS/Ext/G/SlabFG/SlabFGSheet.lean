module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
Basic tools: mesh and its calculus; the algebraic normal symbol;
control of the background geometry.

# Mesh for radial analysis

Two radial rates: an absolute cost bound c, and a relative (Euler factor)
rate u. The ambient rate r is also the tangential cost. This gives, at once,

* the conormal mesh of `Spool`: u=0;
* the ordinary two-rate mesh: u=c;
* the rough mesh used after the first solve: still caps radial losses, but not cheaply;
* isotropic mesh (r=c).

For primitives in general, we must take care sweeping an interval across
zero. But contraction _toward zero_ works cleanly. We use this on star-shaped
radial zones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealLinear

section

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

structure Lace where
  r : ℝ
  u : ℝ
  c : ℝ

namespace Lace

structure Fit (l : Lace) : Prop where
  r0 : 0 ≤ l.r
  u0 : 0 ≤ l.u
  rc : l.r ≤ l.c
  uc : l.u ≤ l.c

structure Near (l : Lace) (x y : KV 4) : Prop where
  high : High l.r (y - x)
  zed {a : ℝ} : a ≤ l.c → Price (a - l.u) (z x) → High a (z y - z x)

def mesh (l : Lace) (s : Set (KV 4)) : Mesh (KV 4) where
  s := s
  hood x := {y | l.Near x y}
  cost := l.c
  self x := ⟨by rw [sub_self]; exact .zero, fun _ _ => by rw [sub_self]; exact .zero⟩

abbrev pad (l : Lace) (s : Set (KV 4)) := (l.mesh s).pad

/-- Cost multiplier for Euler derivative. -/
def fee (l : Lace) : ℝ := max l.r l.u

variable {l t : Lace} {x y w : KV 4} {s s' : Set (KV 4)} {a : ℝ}

theorem Near.refl (l : Lace) (x : KV 4) : l.Near x x := (l.mesh ∅).self x

theorem Near.same (h : l.Near x y) (u : 0 ≤ l.u) (b : a ≤ l.c) :
    Price (a - l.u) (z y) ↔ Price (a - l.u) (z x) := by
  constructor
  · intro hy
    by_contra hn
    have n : z x ≠ 0 := by intro hz; exact hn (hz ▸ .zero)
    obtain ⟨v, hv⟩ := exists_exact n
    have e : v < a - l.u := lt_of_not_ge fun g => hn (hv.price.mono g)
    have d := h.zed (show v ≤ l.c by rlinear [u, b, e]) (hv.price.mono (by rlinear [u]))
    have ep := hv.add d
    rw [add_sub_cancel] at ep
    exact ep.low (hy.high e)
  · intro hx
    have d := hx.add ((h.zed b hx).price.mono (sub_le_self _ u))
    rwa [add_sub_cancel] at d

theorem Near.symm (h : l.Near x y) (u : 0 ≤ l.u) : l.Near y x :=
  ⟨h.high.sub_symm, fun b hy => (h.zed b ((h.same u b).mp hy)).sub_symm⟩

theorem Near.trans (h : l.Near x y) (k : l.Near y w) (u : 0 ≤ l.u) : l.Near x w := by
  refine ⟨?_, fun b hx => ?_⟩
  · rw [← sub_add_sub_cancel _ y]; exact k.high.add h.high
  · rw [← sub_add_sub_cancel _ (z y)]
    exact (k.zed b ((h.same u b).mpr hx)).add (h.zed b hx)

/-- If z is fixed we only need the first condition. -/
theorem Near.same_z (d : High l.r (y - x)) (e : z y = z x) : l.Near x y :=
  ⟨d, fun _ _ => by rw [e, sub_self]; exact .zero⟩

theorem Near.mono (h : l.Near x y)
    (r : t.r ≤ l.r) (u : t.u ≤ l.u) (c : t.c ≤ l.c) : t.Near x y :=
  ⟨h.high.mono r, fun b hx => h.zed (b.trans c) (hx.mono (by rlinear [u]))⟩

theorem pad_set (sub : s' ⊆ s) : l.pad s' ≤ l.pad s :=
  Mesh.pad_mono ⟨sub, fun _ _ => Subset.rfl⟩

theorem pad_le_disc (r : a ≤ l.r) (sub : s ⊆ s') :
    l.pad s ≤ (Mesh.disc a s').pad :=
  Mesh.pad_mono ⟨sub, fun _ _ _ h => (Near.high h).mono r⟩

def cord (r c : ℝ) : Lace := ⟨r, 0, c⟩

theorem mesh_cord (r c : ℝ) (s : Set (KV 4)) :
    (cord r c).mesh s = Mesh.cord r c s := by
  refine Mesh.eq rfl (funext fun x => Set.ext fun y => ?_) rfl
  change Near _ x y ↔ _
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_exact_cordDepth c x
    obtain ⟨px, b⟩ := price_cordDepth.mp ha.price
    exact cord_mem ha.low h.high (h.zed b (by rw [cord, sub_zero]; exact px))
  · intro h
    refine ⟨h.1, fun b px => cord_high h (price_cordDepth.mpr ⟨?_, b⟩)⟩
    simpa only [cord, sub_zero] using px

theorem pad_cord (r c : ℝ) (s : Set (KV 4)) :
    (cord r c).pad s = (Mesh.cord r c s).pad :=
  congrArg Mesh.pad (mesh_cord ..)

variable [SpoolTheory]

theorem disc_near (h : y ∈ disc a x) (r : l.r ≤ a) (c : l.c ≤ a) : l.Near x y :=
  ⟨(mem_disc.mp h).mono r, fun b _ => (z_high_sub h).mono (b.trans c)⟩

theorem disc_near_of_low {b : ℝ} (h : y ∈ disc a x)
    (hx : Low b (z x)) (r : l.r ≤ a) (u : l.u + b ≤ a) : l.Near x y := by
  refine ⟨(mem_disc.mp h).mono r, fun _ px => (z_high_sub h).mono ?_⟩
  rlinear [u, px.le hx]

theorem cozy (f : l.Fit) (cl : ∀ ⦃x y⦄, x ∈ s → l.Near x y → y ∈ s) : (l.mesh s).Cozy where
  sub hx _ := cl hx
  eq _ h := Set.ext fun _ => ⟨fun k => Near.trans h k f.u0,
    fun k => Near.trans (Near.symm h f.u0) k f.u0⟩
  disc _ _ h := disc_near h f.rc le_rfl

end Lace

/-- Inward Euclidean unit. -/
def inward (x : KV 4) : KV 4 := -dr x

def contract (b : K) (x : KV 4) : KV 4 := setZ (b * z x) x

/-- Ambient for radial analysis, not necessarily star-shaped. -/
structure Brim (l : Lace) (s : Set (KV 4)) : Prop where
  fit : l.Fit
  cl ⦃x y⦄ : x ∈ s → l.Near x y → y ∈ s
  exact ⦃x⦄ : x ∈ s → ExactPrice 0 (srad x)

/-- Star-shaped ambient. -/
structure Zone (l : Lace) (s : Set (KV 4)) : Prop extends Brim l s where
  contract ⦃x b⦄ : x ∈ s → b ∈ Icc 0 1 → contract b x ∈ s

structure Anchor (s : Set (KV 4)) (v : K) : Prop where
  price : Price 0 v
  lt : v < K.pi / 2
  set ⦃x⦄ : x ∈ s → setZ v x ∈ s

variable [SpoolTheory] {l : Lace} {s : Set (KV 4)} {x : KV 4} {v : K}

theorem Brim.cozy (h : Brim l s) : (l.mesh s).Cozy :=
  Lace.cozy h.fit h.cl

theorem Brim.pos (h : Brim l s) (hx : x ∈ s) : 0 < srad x :=
  srad_pos_of_exact (h.exact hx)

/-- Ambient mesh of points of exact-price-zero spatial radius. -/
abbrev ringMesh := Mesh.disc 0 {x | ExactPrice 0 (srad x)}

omit [SpoolTheory] in
theorem Brim.ring (h : Brim l s) : l.pad s ≤ ringMesh.pad :=
  Lace.pad_le_disc h.fit.r0 h.exact

theorem ring_cozy : ringMesh.Cozy := by
  apply Mesh.cozy_disc
  intro x hx y hy
  have e := ExactPrice.sub hx (z_high_sub hy)
  rwa [z, z, sub_sub_sub_cancel_left, sub_sub_cancel] at e

theorem ring_z : Fringe ringMesh.pad 0 z :=
  (Fringe.const (show Price 0 (K.pi / 2) by zprice [])).sub SpoolTheory.fringe_srad

theorem ring_inward : Fringe ringMesh.pad 0 inward :=
  SpoolTheory.fringe_dr.neg

theorem Brim.fr_z (h : Brim l s) : Fringe (l.pad s) 0 z :=
  ring_z.restrict h.ring

theorem Brim.fr_inward (h : Brim l s) : Fringe (l.pad s) 0 inward :=
  ring_inward.restrict h.ring

variable {y : KV 4} {a : ℝ} {w b : K}

theorem high_setZ [ArcTheory] (ha : 0 ≤ a) (hx : ExactPrice 0 (srad x))
    (d : High a (y - x)) (hv : Price 0 v) (hw : High a (w - v)) :
    High a (setZ w y - setZ v x) := by
  have hz : y ∈ disc 0 x := d.mono ha
  have hd := (SpoolTheory.fringe_dr.hol ring_cozy hx).high_sub_disc
    (fun _ hu => SpoolTheory.fringe_dr.price (ring_cozy.sub hx hu)) hz mem_disc_self d
  rw [zero_add, sub_zero] at hd
  rw [setZ, setZ, add_sub_add_comm]
  apply d.add
  rw [← sub_add_sub_cancel _ ((z x - v) • dr y), ← sub_smul, ← smul_sub,
    sub_sub_sub_comm]
  refine High.add ?_ ?_
  · exact (((z_high_sub d).sub hw).smul_price (SpoolTheory.fringe_dr.price
      (ring_cozy.sub hx hz))).mono (add_zero a).ge
  · exact (((ring_z.price hx).sub hv).smul_high hd).mono (zero_add a).ge

omit [SpoolTheory] in
theorem price_t (hb : b ∈ Icc 0 1) : Price 0 b :=
  (Price.one (A := K)).of_abs_le (by rw [abs_of_nonneg hb.1, abs_one]; exact hb.2)

omit [SpoolTheory] in
theorem Zone.zero (h : Zone l s) : Anchor s 0 where
  price := .zero
  lt := half_pos K.pi_pos
  set _ hx := by
    simpa only [SlabFG.contract, zero_mul] using h.contract hx (left_mem_Icc.mpr zero_le_one)

namespace Brim

theorem bz_lt (h : Brim l s) (hx : x ∈ s) (hb : b ∈ Icc 0 1) : b * z x < K.pi / 2 :=
  match le_total 0 (z x) with
  | .inl e => (mul_le_of_le_one_left e hb.2).trans_lt (sub_lt_self _ (h.pos hx))
  | .inr e => (mul_nonpos_of_nonneg_of_nonpos hb.1 e).trans_lt (half_pos K.pi_pos)

theorem z_contract (h : Brim l s) (hx : x ∈ s) (hb : b ∈ Icc 0 1) :
    z (contract b x) = b * z x :=
  z_setZ (h.pos hx) (h.bz_lt hx hb)

theorem inward_contract (h : Brim l s) (hx : x ∈ s) (hb : b ∈ Icc 0 1) :
    inward (contract b x) = inward x :=
  congrArg Neg.neg (dr_setZ (h.pos hx) (h.bz_lt hx hb))

theorem z_set (h : Brim l s) (hx : x ∈ s) (g : Anchor s v) :
    z (setZ v x) = v :=
  z_setZ (h.pos hx) g.lt

theorem inward_set (h : Brim l s) (hx : x ∈ s) (g : Anchor s v) :
    inward (setZ v x) = inward x :=
  congrArg Neg.neg (dr_setZ (h.pos hx) g.lt)

variable [ArcTheory]

theorem near_contract (h : Brim l s) (hx : x ∈ s) (d : l.Near x y) (hb : b ∈ Icc 0 1) :
    l.Near (contract b x) (contract b y) := by
  have pb := price_t hb
  constructor
  · refine high_setZ h.fit.r0 (h.exact hx) d.high
      ((pb.mul (h.fr_z.price hx)).mono (zero_add _).ge) ?_
    rw [← mul_sub]
    exact (pb.mul_high (z_high_sub d.high)).mono (zero_add _).ge
  · intro a ac px
    rw [h.z_contract hx hb] at px ⊢
    rw [h.z_contract (h.cl hx d) hb, ← mul_sub]
    rcases eq_or_ne b 0 with rfl | n
    · rw [zero_mul]; exact .zero
    obtain ⟨p, ep⟩ := exists_exact n
    have sx := ep.inv.price.mul px
    rw [inv_mul_cancel_left₀ n] at sx
    have d' := d.zed (show a - p ≤ _ by rlinear [ac, pb.le ep.low])
      (sx.mono (by rlinear []))
    exact (ep.price.mul_high d').mono (by rlinear [])

theorem map_set (h : Brim l s) (g : Anchor s v) :
    (l.pad s).Map (l.pad s) (setZ v) := by
  have off := (h.fr_z.sub (.const g.price)).smul (SpoolTheory.fringe_dr.restrict h.ring)
  refine ⟨LiftsOn.id.add off.lift, fun hp => ⟨⟨hp.plot.1.add (off.arc hp), ?_⟩,
    fun _ ht => g.set (hp.maps ht)⟩⟩
  intro t ht
  refine Lace.Near.same_z (high_setZ h.fit.r0 (h.exact hp.zero) (hp.plot.2 ht).high
    g.price (by rw [sub_self]; exact .zero)) ?_
  rw [h.z_set hp.zero g, h.z_set (hp.maps ht) g]

end Brim

omit [SpoolTheory] in
theorem fringe_t : Fringe (Pad.loose (Icc 0 1)) 0 (fun b : K => b) where
  lift := .id
  price := price_t
  arc hp := (Arc.const _).congr fun t ht => (hp.plot t ht).symm

theorem Zone.map_contract [ArcTheory] (h : Zone l s) :
    ((l.pad s).prod (.loose (Icc 0 1))).Map (l.pad s)
      (fun p => SlabFG.contract p.2 p.1) := by
  have zz := h.fr_z.left (Q := Pad.loose (Icc (0 : K) 1))
  have off := (zz.sub ((fringe_t.right.mul zz).mono (zero_add _).ge)).smul
    (SpoolTheory.fringe_dr.restrict h.ring).left
  refine ⟨LiftsOn.id.fst.add off.lift, fun {p} hp =>
    ⟨⟨hp.fst.plot.1.add (off.arc hp), ?_⟩,
      fun _ ht => h.contract (hp.fst.maps ht) (hp.snd.maps ht)⟩⟩
  intro t ht
  beta_reduce
  rw [show (p t).2 = (p 0).2 from hp.snd.plot t ht]
  exact h.near_contract hp.fst.zero (hp.fst.plot.2 ht) hp.snd.zero

/-! ## Basic radial differentiation -/

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

def rad (f : KV 4 → B) (x : KV 4) : B := difZ f x (inward x)

def eul (f : KV 4 → B) (x : KV 4) : B := z x • rad f x

variable {R : Type} [Reps B R] {f : KV 4 → B} {p q : ℝ}

theorem Brim.diff_price [ArcTheory] (h : Brim l s)
    (hf : Fringe (l.pad s) p f) (hx : x ∈ s) {v : KV 4} (hv : Price 0 v) :
    Price (p - l.fee) (z x • difZ f x v) := by
  rcases eq_or_ne (z x) 0 with e | e
  · rw [e, zero_smul]; exact .zero
  obtain ⟨a, ha⟩ := exists_exact e
  have a0 := (h.fr_z.price hx).le ha.low
  have i : disc (a + l.fee) x ⊆ (l.mesh s).hood x :=
    fun _ hy => Lace.disc_near_of_low hy ha.low (by unfold Lace.fee; rlinear [a0])
      (by unfold Lace.fee; rlinear [])
  exact (ha.price.smul (((hf.hol h.cozy hx).mono i).price_difZ_disc
    (fun _ hy => hf.price (h.cl hx (i hy))) mem_disc_self hv)).mono (by rlinear [])

section
variable [ArcTheory] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem Brim.diff_price₂ (h : Brim l s)
    (hf : Fringe (l.pad s) p f) (hx : x ∈ s) {v w : KV 4} (hv : Price 0 v) (hw : Price 0 w) :
    Price (p - 2 * l.fee) (z x ^ 2 • difZ (fun y => difZ f y w) x v) := by
  rcases eq_or_ne (z x) 0 with e | e
  · rw [e, sq, zero_mul, zero_smul]; exact .zero
  obtain ⟨a, ha⟩ := exists_exact e
  have a0 := (h.fr_z.price hx).le ha.low
  have i : disc (a + l.fee) x ⊆ (l.mesh s).hood x :=
    fun _ hy => Lace.disc_near_of_low hy ha.low (by unfold Lace.fee; rlinear [a0])
      (by unfold Lace.fee; rlinear [])
  have d := ((hf.diff h.cozy hw).hol h.cozy hx).mono i
  rw [sq]
  exact ((ha.price.mul ha.price).smul (d.price_difZ_disc
    (fun _ hy => ((hf.hol h.cozy hx).mono i).price_difZ_disc
      (fun _ hz => hf.price (h.cl hx (i hz))) hy hw)
    mem_disc_self hv)).mono (by rlinear [])

theorem fr_rad (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.c) (rad f) := by
  have d := hf.diff_var h.cozy h.fr_inward
  rw [add_zero] at d
  exact d

theorem fr_eul (h : Brim l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) (p - l.fee) (eul f) :=
  (h.fr_z.smul (fr_rad h hf)).reprice fun _ hx => h.diff_price hf hx (h.fr_inward.price hx)

end

/-! ## Tangential estimate

Like the tangential estimate of SpoolTheory, precompose with the projection
onto the level set. We state the estimate using a level hypothesis; no control
is needed in the transverse direction.
-/

/-- Price through a level set in a hood. -/
def Level (l : Lace) (x : KV 4) (q : ℝ) (f : KV 4 → B) :=
  ∀ y, l.Near x y → z y = z x → Price q (f y)

omit [SpoolTheory] [AddCommGroup B] [Module K B] [Arcs B] [Cart B] [Reps B R] in
theorem Level.price (h : Level l x q f) : Price q (f x) := h x (.refl l x) rfl

omit [SpoolTheory] [AddCommGroup B] [Module K B] [Arcs B] [Cart B] [Reps B R] in
theorem Level.move (h : Level l x q f) (u : 0 ≤ l.u) (d : l.Near x y)
    (e : z y = z x) : Level l y q f :=
  fun _ k t => h _ (d.trans k u) (t.trans e)

open Filter

theorem line_high (hx : ExactPrice 0 (srad x)) (hb : High 0 b) :
    z (x + b • inward x) = z x + b ∧ inward (x + b • inward x) = inward x := by
  have p := srad_pos_of_exact hx
  have d := hb.abs_lt hx.low
  rw [abs_of_pos p] at d
  have g : z x + b < K.pi / 2 := calc
    _ < z x + srad x := by gcongr; exact (abs_lt.mp d).2
    _ = _ := sub_add_cancel ..
  unfold inward
  rw [← setZ_line, z_setZ p g, dr_setZ p g]
  exact ⟨rfl, rfl⟩

theorem line_z (hx : ExactPrice 0 (srad x)) :
    ∀ᶠ b in nhdsZ (0 : K), z (x + b • inward x) = z x + b ∧
      inward (x + b • inward x) = inward x :=
  eventually_of_mem (disc_mem_nhdsZ 0) fun _ hb =>
    line_high hx (by simpa only [sub_zero] using mem_disc.mp hb)

omit [Reps B R] in
theorem rad_rad (hx : ExactPrice 0 (srad x)) :
    rad (rad f) x = difZ (fun y => difZ f y (inward x)) x (inward x) :=
  difZ_congr_line ((line_z hx).mono fun _ e => by rw [rad, e.2])

theorem Brim.dot (h : Brim l s) (hx : x ∈ s) {v : KV 4} (hv : Price 0 v) :
    Price 0 (inward x ⬝ᵥ v) := by zprice [h.fr_inward.price hx, hv]

section
variable [AxK.Theory]

theorem inward_dot (hx : ExactPrice 0 (srad x)) : inward x ⬝ᵥ inward x = 1 := by
  rw [inward, neg_dotProduct, dotProduct_neg, neg_neg, dr_dot_self (srad_pos_of_exact hx)]

variable [ArcTheory]

theorem hasDifZ_z (hx : ExactPrice 0 (srad x)) (v : KV 4) :
    HasDifZ z x v (inward x ⬝ᵥ v) := by
  have d := (SpoolTheory.fringe_srad.holAt ring_cozy hx).hasDifZ v
  rw [difZ_srad (srad_pos_of_exact hx)] at d
  rw [inward, neg_dotProduct, ← zero_sub]
  exact (HasDifZ.const _).sub d

theorem set_derivative (hx : ExactPrice 0 (srad x)) (v : KV 4) :
    HasDifZ (setZ (z x)) x v (v - (inward x ⬝ᵥ v) • inward x) := by
  have d := HasDifZ.id.add (((hasDifZ_z hx v).sub (.const (z x))).smul
    ((SpoolTheory.fringe_dr.holAt ring_cozy hx).hasDifZ v))
  rw [sub_zero, sub_self, zero_smul, add_zero] at d
  rw [show (inward x ⬝ᵥ v) • inward x = -((inward x ⬝ᵥ v) • dr x) from smul_neg ..,
    sub_neg_eq_add]
  exact d

theorem tang_price (h : Brim l s) (hf : Fringe (l.pad s) p f)
    (hx : x ∈ s) (lev : Level l x q f)
    {v : KV 4} (hv : Price 0 v) :
    Price (q - l.r) (difZ f x v - (inward x ⬝ᵥ v) • rad f x) := by
  have ex := h.exact hx
  have i : disc l.r x ⊆ disc 0 x := fun _ hy => (mem_disc.mp hy).mono h.fit.r0
  have e y (hy : y ∈ disc l.r x) : z (setZ (z x) y) = z x :=
    z_setZ (srad_pos_of_exact (ring_cozy.sub ex (i hy))) (sub_lt_self _ (h.pos hx))
  have m : MapsTo (setZ (z x)) (disc l.r x) ((l.mesh s).hood x) := by
    intro y hy
    have k := high_setZ h.fit.r0 ex (mem_disc.mp hy) (ring_z.price ex)
      (show High l.r (z x - z x) by rw [sub_self]; exact .zero)
    rw [setZ_self] at k
    exact Lace.Near.same_z k (e y hy)
  have h0 : Hol (setZ (z x)) (disc 0 x) :=
    Hol.id.add (((ring_z.hol ring_cozy ex).sub (.const _)).smul
      (SpoolTheory.fringe_dr.hol ring_cozy ex))
  have d := ((hf.hol h.cozy hx).comp (h0.mono i) m).price_difZ_disc
    (fun y hy => lev _ (m hy) (e y hy)) mem_disc_self hv
  have hol := hf.holAt h.cozy hx
  have D := ((set_derivative ex v).comp (show HolAt f (setZ (z x) x) by
    rw [setZ_self]; exact hol)).difZ
  rw [add_zero, D, setZ_self, hol.difZ_dir_sub, hol.difZ_dir_smul] at d
  exact d

theorem tang_price₂ [AddCommGroup R] [Module ℝ R] [RepsCart B R]
    (h : Brim l s) (hf : Fringe (l.pad s) p f)
    (hx : x ∈ s) {q' : ℝ} (lev : Level l x q f)
    (lev' : Level l x q' (rad f)) (le : q' ≤ q - l.r)
    {v w : KV 4} (hv : Price 0 v) (hw : Price 0 w) :
    Price (q' - l.r) (difZ (fun y => difZ f y w) x v -
      ((inward x ⬝ᵥ v) * (inward x ⬝ᵥ w)) • rad (rad f) x) := by
  have der {a : KV 4} (ha : Price 0 a) : Level l x q' (fun y => difZ f y a) := by
    intro y d e
    have hy := h.cl hx d
    have k := tang_price h hf hy (lev.move h.fit.u0 d e) ha
    simpa only [sub_add_cancel] using (k.mono le).add
      (((h.dot hy ha).smul (lev' _ d e)).mono (zero_add _).ge)
  have k := tang_price h (hf.diff h.cozy hw) hx (der hw) hv
  have pe := h.fr_inward.price hx
  have k' := tang_price h (hf.diff h.cozy pe) hx (der pe) hw
  rw [mul_smul, rad_rad (h.exact hx), ← sub_add_sub_cancel _
    ((inward x ⬝ᵥ v) • rad (fun y => difZ f y w) x)]
  apply k.add
  rw [← smul_sub, rad, (hf.holAt h.cozy hx).difZ_comm]
  exact ((h.dot hx hv).smul k').mono (zero_add _).ge

end

/-! ## Continuation through the nonnegative face -/

def plus (a : ℝ) : Set (KV 4) := {x | 0 < z x ∨ High a (z x)}

omit [SpoolTheory] in
theorem plus_of_nonneg (hx : 0 ≤ z x) : x ∈ plus a := by
  rcases hx.eq_or_lt with he | hp
  · exact .inr (by rw [← he]; exact .zero)
  exact .inl hp

omit [SpoolTheory] in
theorem Lace.Near.plus (d : l.Near x y) (u : 0 ≤ l.u) (ac : a ≤ l.c)
    (hx : x ∈ plus a) : y ∈ plus a := by
  by_cases hx' : High a (z x)
  · refine .inr ?_
    have k := (d.zed ac (hx'.price.mono (sub_le_self _ u))).add hx'
    rwa [sub_add_cancel] at k
  · have hx0 := Or.resolve_right hx hx'
    obtain ⟨p, hp⟩ := exists_exact hx0.ne'
    have b : p ≤ a := le_of_not_gt fun e => hx' (hp.price.high e)
    have k := (d.zed (b.trans ac) (hp.price.mono (sub_le_self _ u))).abs_lt hp.low
    rw [abs_of_pos hx0] at k
    exact .inl (by simpa using lt_sub_iff_add_lt.mp (abs_lt.mp k).1)

theorem Zone.plus (h : Zone l s) (ac : a ≤ l.c) : Zone l (s ∩ plus a) where
  fit := h.fit
  exact _ hx := h.exact hx.1
  cl _ _ hx d := ⟨h.cl hx.1 d, d.plus h.fit.u0 ac hx.2⟩
  contract _ b hx hb := by
    refine ⟨h.contract hx.1 hb, ?_⟩
    rcases hx.2 with hp | hz
    · apply plus_of_nonneg
      rw [h.z_contract hx.1 hb]
      exact mul_nonneg hb.1 hp.le
    · refine .inr ?_
      rw [h.z_contract hx.1 hb]
      exact ((price_t hb).mul_high hz).mono (zero_add _).ge

variable [ArcTheory]

/- A sign-selectable test shift, on a disc. -/

omit [Reps B R] in
theorem positive_test (a0 : 0 ≤ a) (hx : ExactPrice 0 (srad x))
    (hol : Hol f (disc a x)) (hz : High a (z x)) :
    ∃ y ∈ disc a x, 0 < z y ∧ ∀ q, Price q (f y) → Price q (f x) := by
  obtain ⟨p, ap, px⟩ := hz
  obtain ⟨r, ar, rp⟩ := exists_between ap
  let s (b : Bool) := if b then mon a else -(mon a)
  have ep b : ExactPrice a (s b) := by
    cases b
    · exact (ExactPrice.mon _).neg
    · exact ExactPrice.mon _
  have ev b : Price a (s b • inward x) :=
    ((ep b).price.smul (ring_inward.price hx)).mono (add_zero a).ge
  obtain ⟨t, et, test⟩ := ArcTheory.arc_exists_test (fun b => hol.line (ev b)) (sub_pos.mpr ar)
  obtain ⟨b, bt⟩ : ∃ b, 0 < t * s b := by
    rcases lt_or_gt_of_ne et.ne_zero with n | n
    · exact ⟨false, mul_pos_of_neg_of_neg n (neg_neg_of_pos (mon_pos _))⟩
    · exact ⟨true, mul_pos n (mon_pos _)⟩
  refine ⟨_, mapsTo_line_disc x (ev b) (et.price.high (sub_pos.mpr ar)), ?_, ?_⟩
  · have e := et.mul (ep b)
    rw [sub_add_cancel] at e
    have d := (px.high rp).abs_lt e.low
    rw [abs_of_pos bt] at d
    beta_reduce
    rw [← mul_smul, (line_high hx (e.price.high (a0.trans_lt ar))).1]
    exact neg_lt_iff_pos_add.mp (abs_lt.mp d).1
  · intro q hq
    simpa only [zero_smul, add_zero] using test b q hq 0 .zero

theorem Brim.extend_plus (h : Brim l s)
    (hf : Fringe (l.pad s) p f)
    (e : ∀ x ∈ s, 0 < z x → Price q (f x)) :
    Fringe (l.pad (s ∩ plus l.c)) q f := by
  apply (hf.restrict (Lace.pad_set inter_subset_left)).reprice
  intro x hx
  rcases hx.2 with k|k
  · exact e x hx.1 k
  · obtain ⟨y, hy, yp, t⟩ := positive_test (h.fit.u0.trans h.fit.uc)
      (h.exact hx.1) (hf.hol_disc h.cozy hx.1) k
    exact t q (e y (h.cozy.sub hx.1 (h.cozy.disc hx.1 hy)) yp)

omit [ArcTheory] in
theorem Brim.evs (h : Brim l s) (hx : x ∈ s) : ∀ᶠ y in nhdsZ x, y ∈ s :=
  eventually_of_mem (disc_mem_nhdsZ l.c) fun _ hy => h.cozy.sub hx (h.cozy.disc hx hy)

section
omit [Reps B R]

theorem off_price (hx : ExactPrice 0 (srad x)) (hol : HolAt f x)
    (e : ∀ᶠ y in nhdsZ x, z y ≠ 0 → Price q (f y)) :
    Price q (f x) := by
  obtain ⟨p, hp⟩ := eventually_nhdsZ_iff.mp e
  rcases eq_or_ne (z x) 0 with hz|hz
  · obtain ⟨r, hr⟩ := hol
    let a := max 0 (max p r)
    obtain ⟨y, hy, yp, t⟩ := positive_test (show 0 ≤ a from le_max_left ..)
      hx (hr.mono fun _ hy => (mem_disc.mp hy).mono ((le_max_right ..).trans
        (le_max_right ..))) (by rw [hz]; exact .zero)
    exact t q (hp y ((mem_disc.mp hy).price.mono ((le_max_left ..).trans (le_max_right ..)))
      yp.ne')
  · exact hp x (by rw [sub_self]; exact .zero) hz

theorem Brim.off_price (h : Brim l s) (hx : x ∈ s) (hol : HolAt f x)
    (e : ∀ y ∈ s, z y ≠ 0 → Price q (f y)) : Price q (f x) :=
  SlabFG.off_price (h.exact hx) hol ((h.evs hx).mono e)

theorem Brim.off_eq {g : KV 4 → B} (h : Brim l s) (hx : x ∈ s)
    (hf : HolAt f x) (hg : HolAt g x)
    (e : ∀ y ∈ s, z y ≠ 0 → f y = g y) : f x = g x :=
  eq_of_price fun _ => h.off_price hx (hf.sub hg)
    fun y hy n => by rw [e y hy n, sub_self]; exact .zero

end

theorem Brim.reprice_off (h : Brim l s) (hf : Fringe (l.pad s) p f)
    (e : ∀ y ∈ s, z y ≠ 0 → Price q (f y)) : Fringe (l.pad s) q f :=
  hf.reprice fun _ hx => h.off_price hx (hf.holAt h.cozy hx) e

theorem Brim.eq_off {g : KV 4 → B} (h : Brim l s)
    (hf : Fringe (l.pad s) p f) (hg : Fringe (l.pad s) q g)
    (e : ∀ y ∈ s, z y ≠ 0 → f y = g y) : EqOn f g s :=
  fun _ hx => h.off_eq hx (hf.holAt h.cozy hx) (hg.holAt h.cozy hx) e

end

/-!
# Radial integration on zones

We solve (D+n) f = g, n positive, with D the inward Euler derivative,
and so also the ordinary derivative equation. Primitives come with two-sided
identities (FTC) and preserve prices and fringes.
-/

section

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open Filter

variable {l : Lace} {s : Set (KV 4)} {x : KV 4}

theorem contract_zero (x : KV 4) : contract 0 x = atWall x := by
  rw [contract, zero_mul]

theorem contract_one (x : KV 4) : contract 1 x = x := by
  rw [contract, one_mul, setZ_self]

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f g : KV 4 → B} {p q : ℝ}

/-- Euler derivative plus scalar. -/
def step (c : K) (f : KV 4 → B) (x : KV 4) := eul f x + c • f x

/-- Radial power factor. -/
def coat (n : ℕ) (f : KV 4 → B) (x : KV 4) := z x ^ n • f x

/-- Normal primitive for positive Euler roots. Uses index n (root -n). -/
def soak (n : ℕ) (f : KV 4 → B) (x : KV 4) :=
  ∫ᶻ t, t ^ (n - 1) • f (contract t x) ∂unitZ

/-- Zero-anchored radial primitive. -/
def prim (f : KV 4 → B) (x : KV 4) := z x • soak 1 f x

theorem soak_congr (h : Zone l s) (e : EqOn f g s) (n : ℕ) :
    EqOn (soak n f) (soak n g) s := by
  intro x hx
  apply integralZ_congr
  intro t ht
  rw [unitZ_set_k] at ht
  beta_reduce
  rw [e (h.contract hx ht)]

variable [SpoolTheory] [ArcTheory]

omit [ArcTheory] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] in
theorem t_contract (h : Brim l s) (hx : x ∈ s) {t : K} (ht : t ∈ Icc 0 1) :
    HasDifZ (fun b => contract b x) t 1 (z x • inward (contract t x)) := by
  rw [h.inward_contract hx ht]
  refine (HasDifZ.const x |>.add (((HasDifZ.const (z x)).sub
    ((HasDifZ.id (x := t) (v := 1)).mul (.const (z x)))).smul (.const (dr x)))).congr_value ?_
  rw [one_mul, mul_zero, add_zero, zero_sub, smul_zero, add_zero, zero_add,
    inward, neg_smul, smul_neg]

theorem t_contract_comp (h : Brim l s) (hx : x ∈ s) {t : K}
    (ht : t ∈ Icc 0 1) (hf : HolAt f (contract t x)) :
    HasDifZ (fun b => f (contract b x)) t 1 (z x • rad f (contract t x)) :=
  ((t_contract h hx ht).comp hf).congr_value (hf.difZ_dir_smul _ _)

omit [ArcTheory] in
theorem set_line (hx : ExactPrice 0 (srad x)) :
    ∀ᶠ b in nhdsZ (0 : K), ∀ v, setZ v (x + b • inward x) = setZ v x := by
  filter_upwards [line_z hx] with b hb v
  rw [setZ, hb.1, show dr (x + b • inward x) = dr x from neg_inj.mp hb.2, add_assoc,
    inward, smul_neg, add_sub_right_comm (z x), add_smul, add_comm (_ • dr x),
    neg_add_cancel_left]
  rfl

theorem rad_contract (h : Brim l s) (hx : x ∈ s) {t : K}
    (ht : t ∈ Icc 0 1) (hf : HolAt f (contract t x)) :
    HasDifZ (fun y => f (contract t y)) x (inward x)
      (t • rad f (contract t x)) := by
  have d := hf.hasDifZ (t • inward (contract t x))
  rw [hf.difZ_dir_smul, h.inward_contract hx ht] at d
  unfold rad
  rw [h.inward_contract hx ht]
  apply d.congr_line
  filter_upwards [line_z (h.exact hx), set_line (h.exact hx)] with b hb e
  rw [smul_comm b t, smul_smul, contract, contract, hb.1, mul_add, e, setZ_add]; rfl

variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

theorem fr_step (h : Brim l s) (hf : Fringe (l.pad s) p f) {c : K} (hc : Price 0 c) :
    Fringe (l.pad s) (p - l.fee) (step c f) :=
  (fr_eul h hf).add (((Fringe.const hc).smul hf).mono (by
    unfold Lace.fee; rlinear [h.fit.r0]))

omit [SpoolTheory] [ArcTheory] in
theorem fr_coat' (hz : Fringe (l.pad s) q z) (hf : Fringe (l.pad s) p f) (n : ℕ) :
    Fringe (l.pad s) (n * q + p) (coat n f) :=
  (hz.pow n).smul hf

omit [ArcTheory] in
theorem fr_coat (h : Brim l s) (hf : Fringe (l.pad s) p f) (n : ℕ) :
    Fringe (l.pad s) p (coat n f) :=
  (fr_coat' h.fr_z hf n).mono (by rw [mul_zero, zero_add])

theorem fr_kernel (h : Zone l s) (hf : Fringe (l.pad s) p f) (n : ℕ) :
    Fringe ((l.pad s).prod (.loose unitZ.set)) p
      (fun b => b.2 ^ n • f (contract b.2 b.1)) := by
  rw [unitZ_set_k]
  exact ((fringe_t.pow n).right.smul (hf.comp h.map_contract)).mono
    (by rw [mul_zero, zero_add])

section
variable [IntegrationTheory]

theorem fr_soak [GenericTheory] (h : Zone l s) (hf : Fringe (l.pad s) p f) (n : ℕ) :
    Fringe (l.pad s) p (soak n f) :=
  (fr_kernel h hf (n-1)).integral_unit

theorem fr_prim [GenericTheory] (h : Zone l s) (hf : Fringe (l.pad s) p f) :
    Fringe (l.pad s) p (prim f) :=
  (h.fr_z.smul (fr_soak h hf 1)).mono (zero_add _).ge

omit [SpoolTheory] [ArcTheory] in
theorem unit_ftc {a b : K → B} (ha : LiftsOn a unitZ.set) (hb : LiftsOn b unitZ.set)
    (h : ∀ t ∈ Icc 0 1, HasDifZ a t 1 (b t)) :
    integralZ unitZ b = a 1 - a 0 := by
  rw [unitZ_set_k, ← uIcc_of_le zero_le_one] at ha hb
  exact integralZ_eq_sub ha hb fun t ht => h t (uIcc_of_le (zero_le_one (α := K)) ▸
    uIoo_subset_uIcc_self ht)

theorem soak_step (h : Zone l s) (hf : Fringe (l.pad s) p f) {n : ℕ} (hn : 0 < n) :
    EqOn (soak n (step n f)) f s := by
  intro x hx
  have a := ((fr_kernel h hf n).fixLeft hx).lift
  have b := ((fr_kernel h (fr_step h.toBrim hf (.natCast n)) (n - 1)).fixLeft hx).lift
  unfold soak
  refine (unit_ftc a b (fun t ht => ?_)).trans ?_
  swap
  · simp only [one_pow, one_smul, zero_pow hn.ne', zero_smul, contract_one, sub_zero]
  refine (((HasDifZ.id (x := t) (v := 1)).pow n).smul
    (t_contract_comp h.toBrim hx ht (hf.holAt h.cozy (h.contract hx ht)))).congr_value ?_
  rw [step, smul_add, eul, h.z_contract hx ht,
    show t ^ n = t ^ (n - 1) * t from by rw [← pow_succ, Nat.sub_add_cancel hn],
    mul_one, add_comm, mul_comm (n : K), mul_smul, mul_smul, mul_smul]

theorem step_soak (h : Zone l s) (hf : Fringe (l.pad s) p f) {n : ℕ} (hn : 0 < n) :
    EqOn (step n (soak n f)) f s := by
  intro x hx
  refine Eq.trans ?_ (soak_step h hf hn hx)
  unfold step eul rad soak
  have dr := (fr_kernel h hf (n-1)).difZ_integral h.cozy hx (inward x)
  dsimp only at dr
  rw [dr, ← integralZ_smul, ← integralZ_smul, ← integralZ_add]
  apply integralZ_congr
  intro t ht
  beta_reduce
  rw [unitZ_set_k] at ht
  have d := rad_contract h.toBrim hx ht (hf.holAt h.cozy (h.contract hx ht))
  rw [(d.const_smul _).difZ, smul_add, h.z_contract hx ht, mul_smul,
    smul_comm (z x), smul_comm (z x), smul_comm (n : K)]
  rfl

omit [IntegrationTheory] [AddCommGroup B] [Module K B] [Cart B] [AddCommGroup R]
  [Module ℝ R] [RepsCart B R] in
theorem lift_contract (h : Zone l s) (hf : Fringe (l.pad s) p f) (hx : x ∈ s) :
    LiftsOn (fun t => f (contract t x)) unitZ.set := by
  rw [unitZ_set_k]
  exact ((hf.comp h.map_contract).fixLeft hx).lift

theorem prim_rad (h : Zone l s) (hf : Fringe (l.pad s) p f) (hx : x ∈ s) :
    prim (rad f) x = f x - f (atWall x) := by
  have d := unit_ftc (lift_contract h hf hx)
    ((LiftsOn.const (z x)).smul (lift_contract h (fr_rad h.toBrim hf) hx))
    fun _ ht => t_contract_comp h.toBrim hx ht (hf.holAt h.cozy (h.contract hx ht))
  rw [contract_one, contract_zero, integralZ_smul] at d
  simpa only [prim, soak, Nat.reduceSub, pow_zero, one_smul] using d

end

section
omit [AddCommGroup R] [Module ℝ R] [RepsCart B R] [Reps B R]

omit [ArcTheory] in
theorem rad_z (hx : ExactPrice 0 (srad x)) :
    HasDifZ z x (inward x) 1 :=
  (HasDifZ.id (x := z x) (v := 1)).congr_line ((line_z hx).mono
    fun _ hb => by rw [smul_eq_mul, mul_one]; exact hb.1.symm)

omit [SpoolTheory] [ArcTheory] [Prices B] [Arcs B] [Cart B] in
theorem coat_add (m n : ℕ) (f : KV 4 → B) : coat (m+n) f = coat m (coat n f) := by
  funext y; rw [coat, coat, coat, pow_add, mul_smul]

omit [SpoolTheory] [ArcTheory] [Prices B] [Arcs B] [Cart B] in
theorem coat_zero (f : KV 4 → B) : coat 0 f = f :=
  funext fun _ => by rw [coat, pow_zero, one_smul]

omit [ArcTheory] in
theorem hol_coat (hx : ExactPrice 0 (srad x)) (hf : HolAt f x) (n : ℕ) :
    HolAt (coat n f) x :=
  ((ring_z.holAt ring_cozy hx).pow n).smul hf

theorem rad_coat (hx : ExactPrice 0 (srad x)) (hf : HolAt f x) (n : ℕ) :
    rad (coat (n+1) f) x = coat n (step (n+1) f) x := by
  unfold rad coat
  rw [(((rad_z hx).pow (n+1)).smul (hf.hasDifZ _)).difZ,
    pow_succ, Nat.add_sub_cancel, mul_one, Nat.cast_add, Nat.cast_one, step, smul_add,
    mul_comm (_ + 1), mul_smul, mul_smul, add_comm]
  rfl

theorem eul_coat (hx : ExactPrice 0 (srad x)) (hf : HolAt f x) (n : ℕ) :
    eul (coat n f) x = coat n (step n f) x := by
  cases n with
  | zero => rw [coat_zero, coat_zero, step, Nat.cast_zero, zero_smul, add_zero]
  | succ n =>
    rw [eul, rad_coat hx hf, coat, coat, Nat.cast_add, Nat.cast_one, pow_succ',
      mul_smul]

theorem rad_one (hx : ExactPrice 0 (srad x)) (hf : HolAt f x) :
    rad (fun y => z y • f y) x = step 1 f x := by
  rw [rad, ((rad_z hx).smul (hf.hasDifZ _)).difZ, add_comm]; rfl

end

variable [IntegrationTheory] [GenericTheory]

theorem rad_prim (h : Zone l s) (hf : Fringe (l.pad s) p f) : EqOn (rad (prim f)) f s := by
  intro x hx
  unfold prim
  rw [rad_one (h.exact hx) ((fr_soak h hf 1).holAt h.cozy hx)]
  simpa only [Nat.cast_one] using (step_soak h hf (Nat.zero_lt_one) hx)

/-! ## Hadamard division -/

/-- Divide by depth to power n, on data vanishing to the right order. -/
def peel : ℕ → (KV 4 → B) → KV 4 → B
  | 0, f => f
  | n+1, f => peel n (soak 1 (rad f))

theorem fr_peel (h : Zone l s) (hf : Fringe (l.pad s) p f) (n : ℕ) :
    Fringe (l.pad s) (p - n * l.c) (peel n f) := by
  induction n generalizing p f with
  | zero =>
    rw [peel, Nat.cast_zero, zero_mul, sub_zero]
    exact hf
  | succ n ih =>
    rw [peel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _), ← sub_sub]
    exact ih (fr_soak h (fr_rad h.toBrim hf) 1)

/-- Enough decay to allow division. -/
def Rain (s : Set (KV 4)) (n : ℕ) (q : ℝ) (f : KV 4 → B) :=
  ∀ x ∈ s, ∀ a, ExactPrice a (z x) → Price (q + n * a) (f x)

omit [IntegrationTheory] [GenericTheory] [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
theorem Rain.zero {n : ℕ} (r : Rain s (n+1) q f) (h : Brim l s)
    (hf : Fringe (l.pad s) p f) (hx : x ∈ s) (hz : z x = 0) :
    f x = 0 := by
  apply zero_of_price
  intro t
  apply off_price (h.exact hx) (hf.holAt h.cozy hx)
  filter_upwards [h.evs hx, disc_mem_nhdsZ (t-q)] with y hy d e
  obtain ⟨a, ha⟩ := exists_exact e
  have dz := z_high_sub d
  rw [hz, sub_zero] at dz
  apply (r y hy a ha).mono
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rlinear [dz.price.le ha.low, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    ((h.fr_z.price hy).le ha.low)]

omit [GenericTheory] in
theorem rain_peel {n : ℕ} (h : Zone l s)
    (hf : Fringe (l.pad s) p f) (r : Rain s (n+1) q f) :
    EqOn (coat 1 (soak 1 (rad f))) f s ∧ Rain s n q (soak 1 (rad f)) := by
  -- needs FTC
  have a : EqOn (coat 1 (soak 1 (rad f))) f s := by
    intro x hx
    rw [coat, pow_one]
    have d := prim_rad h hf hx
    rw [r.zero h.toBrim hf (h.zero.set hx) (h.z_set hx h.zero), sub_zero] at d
    exact d
  refine ⟨a, fun x hx t ht => ?_⟩
  have p' := ht.inv.price.smul (r x hx t ht)
  rw [← a hx, coat, pow_one, inv_smul_smul₀ ht.ne_zero, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul] at p'
  exact p'.mono (by rlinear [])

theorem coat_peel {n : ℕ} (h : Zone l s)
    (hf : Fringe (l.pad s) p f) (r : Rain s n q f) :
    EqOn (coat n (peel n f)) f s ∧ Fringe (l.pad s) q (peel n f) := by
  induction n generalizing p f with
  | zero =>
    rw [peel, coat_zero]
    refine ⟨fun _ _ => rfl, h.reprice_off hf fun x hx e => ?_⟩
    obtain ⟨a, ha⟩ := exists_exact e
    simpa only [Nat.cast_zero, zero_mul, add_zero] using r x hx a ha
  | succ n ih =>
    have fg := fr_soak h (fr_rad h.toBrim hf) 1
    obtain ⟨e, r'⟩ := rain_peel h hf r
    obtain ⟨d, fg'⟩ := ih fg r'
    rw [peel, add_comm n 1, coat_add]
    refine ⟨fun x hx => ?_, fg'⟩
    rw [coat, d hx]
    exact e hx

/-! ## Normal jets and divisibility -/

section
omit [IntegrationTheory] [GenericTheory]

omit [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] [ArcTheory] in
theorem Brim.rad_congr (h : Brim l s) (e : EqOn f g s) :
    EqOn (rad f) (rad g) s :=
  fun _ hx => difZ_congr ((h.evs hx).mono e) _

omit [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] [ArcTheory] in
theorem iter_rad (n : ℕ) (hx : ExactPrice 0 (srad x)) :
    iterZ n f x (fun _ => inward x) = rad^[n] f x := by
  induction n generalizing x with
  | zero => rw [iterZ_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [iterZ_succ, Function.iterate_succ_apply', rad]
    apply difZ_congr_line
    filter_upwards [line_z hx, disc_mem_nhdsZ 0] with b hb h0
    have d : x + b • inward x ∈ disc 0 x := by
      have a := mem_disc.mp h0
      rw [sub_zero] at a
      rw [mem_disc, add_sub_cancel_left]
      simpa only [zero_add] using a.smul_price (ring_inward.price hx)
    rw [← ih (ring_cozy.sub hx d), hb.2]

theorem jet_lead (n : ℕ) (h : Brim l s) (hg : Fringe (l.pad s) p g)
    (e : EqOn f (coat n g) s) (hx : x ∈ s) (hz : z x = 0) :
    iterZ n f x (fun _ => inward x) = (n.factorial : K) • g x := by
  rw [iter_rad n (h.exact hx)]
  induction n generalizing f g p with
  | zero =>
    rw [Function.iterate_zero_apply, e hx, coat_zero, Nat.factorial_zero, Nat.cast_one, one_smul]
  | succ n ih =>
    have m := fr_step h hg ((Price.natCast n).add (.one (A := K)))
    have d : EqOn (rad f) (coat n (step (n+1) g)) s := fun _ hy =>
      (h.rad_congr e hy).trans (rad_coat (h.exact hy) (hg.holAt h.cozy hy) n)
    rw [Function.iterate_succ_apply, ih m d, step, eul, hz, zero_smul, zero_add,
      Nat.factorial_succ, mul_comm, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_smul]

theorem jet_low {m n : ℕ} (lt : m < n) (h : Brim l s) (hg : Fringe (l.pad s) p g)
    (e : EqOn f (coat n g) s) (hx : x ∈ s) (hz : z x = 0) :
    iterZ m f x (fun _ => inward x) = 0 := by
  have d : EqOn f (coat m (coat (n-m) g)) s := by
    rw [← coat_add, Nat.add_sub_cancel' lt.le]; exact e
  rw [jet_lead m h (fr_coat h hg (n-m)) d hx hz, coat, hz,
    zero_pow (Nat.sub_pos_of_lt lt).ne', zero_smul, smul_zero]

omit [SpoolTheory] [ArcTheory] [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
theorem peel_succ (n : ℕ) (f : KV 4 → B) :
    peel (n+1) f = soak 1 (rad (peel n f)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih _

end

theorem peel_jet (n : ℕ) (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (e : ∀ x ∈ s, z x = 0 → ∀ i < n, iterZ i f x (fun _ => inward x) = 0) :
    EqOn f (coat n (peel n f)) s := by
  induction n with
  | zero =>
    rw [peel, coat_zero]
    exact fun _ _ => rfl
  | succ n ih =>
    have d := ih fun x hx hz i lt => e x hx hz i (lt.trans (Nat.lt_succ_self n))
    have g := fr_peel h hf n
    intro x hx
    have mx := h.zero.set hx
    have mz := h.z_set hx h.zero
    have van : peel n f (atWall x) = 0 := by
      have j := jet_lead n h.toBrim g d mx mz
      rw [e _ mx mz n (Nat.lt_succ_self n)] at j
      exact (smul_eq_zero.mp j.symm).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [d hx, coat_add, coat, coat, coat, pow_one, peel_succ]
    have t := prim_rad h g hx
    rw [van, sub_zero] at t
    exact congrArg (_ • ·) t.symm

theorem div_coat (n : ℕ) (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (hg : Fringe (l.pad s) q g) (e : EqOn f (coat n g) s) :
    EqOn (peel n f) g s := by
  have d := peel_jet n h hf fun _ hx hz _ lt =>
    jet_low lt h.toBrim hg e hx hz
  apply h.eq_off (fr_peel h hf n) hg
  intro x hx nz
  exact smul_right_injective _ (pow_ne_zero n nz) ((d hx).symm.trans (e hx))

theorem fr_div_coat (n : ℕ) (h : Zone l s) (hf : Fringe (l.pad s) p f)
    (hg : Fringe (l.pad s) q g) (e : EqOn f (coat n g) s) :
    Fringe (l.pad s) (p - n * l.c) g :=
  (fr_peel h hf n).congr (div_coat n h hf hg e)

end

/-!
# Indicial and normal symbol algebra

Pure algebra for the radial operators of soft gauge repair. We calculate the indicial
of the Einstein equation on its radial root data, by compactification identities
over dual numbers. We also invert the principal normal coefficient on the tangential
block, allowing general shift.
-/

section
open scoped TensorLinear
open EE WAction.Raw
open scoped Matrix DualNumber

variable {R : Type}

local notation "I" => Fin 4
local notation "M" R:max => Matrix (Fin 4) (Fin 4) R
local notation "V" R:max => Fin 4 → R

section Root

variable [CommRing R]

/-- The weighted jet in the normal model when the normal first derivative is b
and normal second derivative 2b (scaled). -/
def rootJet (e : V R) (a b : M R) : MJ I R :=
  (a, fun i => e i • (b - (2 : R) • a),
    fun i j => (e i * e j) • ((6 : R) • a - (2 : R) • b))

variable [Algebra ℚ R] [EE.Theory] {e : Fin 4 → R} {g a b : M R}

/-- Nonlinear indicial calculation, with the derivative slot infinitesimal. -/
private theorem indicial (he : e ⬝ᵥ e = 1) (hg : IsMetric g) (ge : g *ᵥ e = e)
    (hb : b.IsSymm) (be : b *ᵥ e = 0)
    (nil : ∃ (τ : R) (B : M R), τ ^ 2 = 0 ∧ b = τ • B) :
    einstein (-3) g g⁻¹ (rootJet e g b).2.1 (rootJet e g b).2.2 =
      -pair g⁻¹ b • Matrix.vecMulVec e e := by
  let dg := fun i => e i • b
  let ddg := plane e ((-2 : R) • b)
  have metric : IsMetricJet g dg ddg :=
    ⟨⟨hg.isSymm, fun _ => hb.smul _, fun _ _ => (hb.smul _).smul _,
        fun i j => by dsimp only [ddg, plane]; rw [mul_comm (e i)]⟩, hg.isUnit_det⟩
  have ue : g⁻¹ *ᵥ e = e := by
    calc
      _ = g⁻¹ *ᵥ (g *ᵥ e) := by rw [ge]
      _ = _ := by rw [Matrix.mulVec_mulVec, hg.inv_mul, Matrix.one_mulVec]
  -- Quadratic terms in compact curvature vanish.
  have van : einstein 0 g g⁻¹ dg 0 = 0 := by
    obtain ⟨τ, B, t, eb⟩ := nil
    rw [show dg = τ • (fun i => e i • B) from funext fun i => by
          change e i • b = τ • e i • B
          rw [eb, smul_comm]]
    simpa only [t, one_mul, mul_zero, one_smul, zero_smul] using
      einstein_rescale (one_mul (1 : R)) τ 0 g g⁻¹ (fun i => e i • B) 0
  -- Pass to compact curvature.
  have j₁ : (rootJet e g b).2.1 = weightOne 1 e g dg := by
    dsimp only [rootJet, dg]
    tensor_linear over ℚ unfolding [weightOne]
  have j₂ : (rootJet e g b).2.2 = weightTwo 1 e 0 g dg ddg := by
    dsimp only [rootJet, dg, ddg]
    tensor_linear over ℚ unfolding [weightTwo, plane]
  rw [j₁, j₂, (metric.weightFacts _ e Matrix.isSymm_zero).einstein_weight
    (Fintype.card_fin _), one_pow, one_smul]
  have ct : conformalTerm 1 e 0 g g⁻¹ dg = (half : R) • (b - g) := by
    dsimp only [dg]
    tensor_linear over ℚ unfolding [conformalTerm, hess, nablaCov, christ, half]
      [he, ue, hg.inv_isSymm.eq, be]
  rw [ct, ← zero_add ddg, einstein_dd_add, van, zero_add]
  dsimp only [ddg]
  rw [linEinstein_plane _ _ hg.inv_isSymm _ _ _ (hb.smul _)]
  have tr : pair g⁻¹ g = 4 := by simpa using hg.pair_inv_self
  tensor_linear over ℚ unfolding [rev, pair, half, ricciSymbol, sym, gaugeSymbol]
    [he, ue, be, tr]

theorem dB_root (he : e ⬝ᵥ e = 1) (hg : IsMetric g) (ge : g *ᵥ e = e)
    (ha : a.IsSymm) (ae : a *ᵥ e = 0) (hb : b.IsSymm) (be : b *ᵥ e = 0) :
    dB (rootJet e g 0, g⁻¹, 0) (rootJet e a b) =
      -pair g⁻¹ b • Matrix.vecMulVec e e := by
  have j : rootJet (duoV e 0) (duoM g a) (duoM 0 b) =
      duoJ (rootJet e g 0) (rootJet e a b) := by
    simp only [rootJet, duoV_apply, Pi.zero_apply, duoJ]
    simp only [show (2 : R[ε]) = duo 2 0 from rfl, show (6 : R[ε]) = duo 6 0 from rfl,
      duoM_smul, duoM_sub, duo_mul, zero_smul, add_zero, mul_zero, zero_mul]
  have He : duoV e 0 ⬝ᵥ duoV e 0 = 1 := by
    simp only [dotProduct, duoV_apply, Pi.zero_apply, duo_mul, zero_mul, mul_zero, add_zero,
      sum_duo, Finset.sum_const_zero]
    exact congrArg (fun x => duo x 0) he
  have mv (A B : M R) : duoM A B *ᵥ duoV e 0 = duoV (A *ᵥ e) (B *ᵥ e) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, duoV_apply, duoM_apply, Pi.zero_apply, duo_mul,
      mul_zero, zero_add, sum_duo]
  have t := indicial He (hg.duo ha) (by rw [mv, ge, ae]) (duoM_isSymm Matrix.isSymm_zero hb)
    (by rw [mv, Matrix.zero_mulVec, be]; rfl)
    ⟨duo 0 1, duoM b 0, by rw [sq, duo_mul, zero_mul, zero_mul, mul_zero, add_zero]; rfl,
      by rw [duoM_smul, zero_smul, zero_smul, one_smul, zero_add]⟩
  have vv : Matrix.vecMulVec (duoV e 0) (duoV e 0) = duoM (Matrix.vecMulVec e e) 0 := by
    apply Matrix.ext
    intro i j
    exact (duo_mul _ _ _ _).trans (by simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]; rfl)
  rw [j, inv_duoM hg.isUnit_det, pair_duo, pair_zero, pair_zero, add_zero, duo_neg, neg_zero,
    vv, duoM_smul, zero_smul, zero_smul, zero_add] at t
  exact congrArg (·.map TrivSqZeroExt.snd) t

end Root

section Symbol

variable [Field R]

/-- Euclidean projection along unit e. -/
def bar (e : V R) : M R := 1 - Matrix.vecMulVec e e

/-- Projection of both slots to the level set. -/
def face (e : V R) (h : M R) : M R := bar e * h * bar e

/-- A radial-gauge matrix. -/
structure Flat (e : Fin 4 → R) (h : M R) : Prop where
  symm : h.IsSymm
  ker : h *ᵥ e = 0

def speed (e : V R) (g : M R) : R := e ⬝ᵥ (g⁻¹ *ᵥ e)

/-- Tangential inverse. -/
def screen (e : V R) (g : M R) : M R :=
  g⁻¹ - (speed e g)⁻¹ • Matrix.vecMulVec (g⁻¹ *ᵥ e) (g⁻¹ *ᵥ e)

/-- Decode the tangential operator (inverse of its normal symbol). d is Ω/z. -/
def decode (e : V R) (g : M R) (d : R) (s : M R) : M R :=
  (-2 * d⁻¹ ^ 2 * (speed e g)⁻¹) •
    face e (s - ((2 : R)⁻¹ * pair (screen e g) s) • g)

/-- Decode the normal slots, to help imposing radial gauge. -/
def chin (e : V R) (h : M R) : V R :=
  h *ᵥ e - ((2 : R)⁻¹ * (e ⬝ᵥ (h *ᵥ e))) • e

variable {e : Fin 4 → R} {g h k : M R} {d : R}

theorem Flat.zero : Flat e 0 :=
  ⟨Matrix.isSymm_zero, Matrix.zero_mulVec _⟩

theorem Flat.add (hh : Flat e h) (hk : Flat e k) : Flat e (h + k) :=
  ⟨hh.symm.add hk.symm, by rw [Matrix.add_mulVec, hh.ker, hk.ker, zero_add]⟩

theorem Flat.sub (hh : Flat e h) (hk : Flat e k) : Flat e (h - k) :=
  ⟨hh.symm.sub hk.symm, by rw [Matrix.sub_mulVec, hh.ker, hk.ker, sub_zero]⟩

theorem Flat.smul (hh : Flat e h) (a : R) : Flat e (a • h) :=
  ⟨hh.symm.smul _, by rw [Matrix.smul_mulVec, hh.ker, smul_zero]⟩

theorem Flat.chin (hh : Flat e h) : chin e h = 0 := by
  rw [SlabFG.chin, hh.ker, dotProduct_zero, mul_zero, zero_smul, sub_zero]

section Linear

variable (e g d h k)

theorem face_zero : face e 0 = 0 := by rw [face, mul_zero, zero_mul]

theorem face_add : face e (h + k) = face e h + face e k := by
  unfold face; rw [mul_add, add_mul]

theorem face_sub : face e (h - k) = face e h - face e k := by
  unfold face; rw [mul_sub, sub_mul]

theorem face_smul (a : R) : face e (a • h) = a • face e h := by
  unfold face; rw [mul_smul_comm, smul_mul_assoc]

theorem decode_zero : decode e g d 0 = 0 := by
  rw [decode, pair_zero, mul_zero, zero_smul, sub_zero, face_zero, smul_zero]

theorem decode_add : decode e g d (h + k) = decode e g d h + decode e g d k := by
  unfold decode; rw [pair_add, mul_add, add_smul, add_sub_add_comm, face_add, smul_add]

theorem decode_sub : decode e g d (h - k) = decode e g d h - decode e g d k := by
  rw [eq_sub_iff_add_eq, ← decode_add, sub_add_cancel]

theorem decode_smul (a : R) : decode e g d (a • h) = a • decode e g d h := by
  unfold decode
  rw [pair_smul, mul_left_comm _ a, mul_smul a, ← smul_sub, face_smul, smul_comm _ a]

theorem chin_zero : chin e 0 = 0 := Flat.zero.chin

theorem chin_add : chin e (h + k) = chin e h + chin e k := by
  unfold chin
  rw [Matrix.add_mulVec, dotProduct_add, mul_add, add_smul, add_sub_add_comm]

theorem chin_sub : chin e (h - k) = chin e h - chin e k := by
  rw [eq_sub_iff_add_eq, ← chin_add, sub_add_cancel]

theorem chin_smul (a : R) : chin e (a • h) = a • chin e h := by
  unfold chin
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm _ a, mul_smul a,
    smul_sub]

end Linear

variable [CharZero R]

theorem bar_symm (e : V R) : (bar e).IsSymm := by
  change (bar e)ᵀ = _
  tensor_linear unfolding [bar]

theorem chin_sym (he : e ⬝ᵥ e = 1) (v : V R) : chin e (sym e v) = v := by
  tensor_linear unfolding [chin, sym] [he]

theorem face_chin (hh : h.IsSymm) (e : V R) :
    face e h + sym e (chin e h) = h := by
  tensor_linear unfolding [face, bar, sym, chin] [hh.eq]

theorem bar_kills (he : e ⬝ᵥ e = 1) : bar e *ᵥ e = 0 := by
  tensor_linear unfolding [bar] [he]

theorem flat_face (he : e ⬝ᵥ e = 1) (hh : h.IsSymm) : Flat e (face e h) := by
  constructor
  · rw [face, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      (bar_symm _).eq, hh.eq, mul_assoc]
  · rw [face, ← Matrix.mulVec_mulVec, bar_kills he, Matrix.mulVec_zero]

theorem flat_of_chin (he : e ⬝ᵥ e = 1) (hh : h.IsSymm) (hz : chin e h = 0) :
    Flat e h := by
  have aux : sym e 0 = 0 := by tensor_linear unfolding [sym]
  rw [← face_chin hh e, hz, aux, add_zero]
  exact flat_face he hh

theorem Flat.face (hh : Flat e h) : face e h = h := by
  have aux : sym e 0 = 0 := by tensor_linear unfolding [sym]
  simpa only [hh.chin, aux, add_zero] using face_chin hh.symm e

theorem flat_decode (he : e ⬝ᵥ e = 1) (hg : g.IsSymm) (d : R) (hh : h.IsSymm) :
    Flat e (decode e g d h) :=
  (flat_face he (hh.sub (hg.smul _))).smul _

theorem screen_flat (hg : IsMetric g) (hc : speed e g ≠ 0) : Flat e (screen e g) := by
  constructor
  · change (screen e g)ᵀ = _
    tensor_linear unfolding [screen] [hg.inv_isSymm.eq]
  · tensor_linear unfolding [screen, speed] [mul_inv_cancel₀ hc]

theorem trace_screen (hg : IsMetric g) (hc : speed e g ≠ 0) : pair (screen e g) g = 3 := by
  tensor_linear unfolding [screen, pair, speed] [hg.mul_inv, hg.isSymm.eq, mul_inv_cancel₀ hc]

theorem pair_face (hk : Flat e k) (h : M R) : pair k (face e h) = pair k h := by
  tensor_linear unfolding [pair, face, bar] [hk.ker, hk.symm.eq]

theorem decode_zero_iff (hg : IsMetric g) (hc : speed e g ≠ 0) (hd : d ≠ 0) (h : M R) :
    decode e g d h = 0 ↔ face e h = 0 := by
  rw [decode, smul_eq_zero_iff_right]
  · constructor
    · intro hz
      have tr := pair_face (screen_flat hg hc) (h - ((2 : R)⁻¹ * pair (screen e g) h) • g)
      rw [hz, pair_zero, pair_sub, pair_smul, trace_screen hg hc] at tr
      rw [show pair (screen e g) h = 0 from by tensor_linear [tr], mul_zero, zero_smul,
        sub_zero] at hz
      exact hz
    · intro hz
      rw [← pair_face (screen_flat hg hc), hz, pair_zero, mul_zero, zero_smul, sub_zero, hz]
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      (pow_ne_zero _ (inv_ne_zero hd))) (inv_ne_zero hc)

variable [Algebra ℚ R]

/-- For the Ricci symbol, tangential trace is half the full trace. Thus to undo
trace reversal we can just trace-reverse on the tangential block. -/
private theorem screen_rev_symbol (hg : IsMetric g) (hc : speed e g ≠ 0) (h : M R) :
    rev g (screen e g) (rev g g⁻¹ (ricciSymbol g⁻¹ e h)) = ricciSymbol g⁻¹ e h := by
  have tt : 2 * pair (screen e g) (ricciSymbol g⁻¹ e h) =
      pair g⁻¹ (ricciSymbol g⁻¹ e h) := by
    have H : (half : R) = 2⁻¹ := by simp [half]
    tensor_linear unfolding [ricciSymbol, sym, gaugeSymbol, pair, screen, speed]
      [hg.inv_isSymm.eq, mul_inv_cancel₀ hc, H]
  simp only [rev, pair_sub, pair_smul, trace_screen hg hc]
  tensor_linear over ℚ unfolding [half] [tt]

theorem decode_plane (he : e ⬝ᵥ e = 1) (hg : IsMetric g)
    (hc : speed e g ≠ 0) (hd : d ≠ 0) (hh : Flat e h)
    (dg : I → M R) (ddg : I → I → M R) :
    decode e g d (dB ((g, dg, ddg), g⁻¹, 0)
      (0, 0, plane e ((-(d^2)) • h))) = h := by
  have normal (k : M R) :
      face e (ricciSymbol g⁻¹ e k) = speed e g • face e k := by
    tensor_linear unfolding [ricciSymbol, speed, face, sym] [bar_kills he, (bar_symm e).eq]
  rw [dB_eq, linEinstein_plane _ _ hg.inv_isSymm _ _ _ (hh.symm.smul _), decode_smul]
  have dec (s : M R) :
      decode e g d s = (-2 * d⁻¹ ^ 2 * (speed e g)⁻¹) • face e (rev g (screen e g) s) :=
    by simp only [decode, rev, half, map_inv₀, map_ofNat]
  rw [dec, screen_rev_symbol hg hc, normal, face_smul, hh.face, half, map_inv₀, map_ofNat]
  tensor_linear [mul_inv_cancel₀ hc, mul_inv_cancel₀ hd]

end Symbol

end

/-!
# Ambient geometry

We fix an ambient geometry for the soft analysis over each working background.
Our ceiling extends to disc-width over the working aperture,
so in particular extends well beyond the wall. Through this domain the geometry
is controlled at the base rate. We record the prices we need for explicit radial
calculations; note the low order metric derivatives are controlled at _no_ cost.
-/

section

open ZoomCalc AxK
open Set
open scoped Matrix FastOrder FastAdd

variable [Zoom]

open Cal

/-- Collect the common hypotheses for the radial analysis. -/
class Tools where
  arc : ArcTheory
  integration : IntegrationTheory
  generic : GenericTheory
  elem : ElemTheory
  spool : SpoolTheory
  axial : AxK.Theory
  spot : Cal.ZoomTheory
  ee : EE.Theory
  action : WAction.Theory
  frame : Drums.FrameTheory
  drums : Drums.Theory
  porch : PorchTheory

omit [Zoom] in
@[instance_reducible] def makeTools
    [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [SpoolTheory]
    [AxK.Theory] [Cal.ZoomTheory] [EE.Theory] [WAction.Theory] [Drums.FrameTheory]
    [Drums.Theory] [PorchTheory] : Tools :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

namespace Tools
attribute [instance_reducible] porch
attribute [scoped instance] arc integration generic elem spool axial spot ee action frame
  drums porch
end Tools

open scoped Tools

/-- Working context. Our height cutoff allows generous constant losses. -/
structure Sheet (d : Day) : Prop extends d.Sound where
  high : HG * HG ≤ d.k

variable {d : Day} {x y : KV 4} {l : Lace} {e : K} {a : ℝ}

/-- Extended working aperture: adding a layer at the wall. -/
def glacier (d : Day) (e : K) (a : ℝ) : Set (KV 4) :=
  d.booth.Ice e ∪ {x | High a (z x)}

abbrev ceiling (d : Day) := glacier d d.ret σG

/-- Base lace for coefficient estimates. -/
abbrev base := Lace.cord σG σG

theorem Lace.Near.share (n : l.Near x y) (u : 0 ≤ l.u) (ac : a ≤ l.c)
    (hx : High a (z x)) : High a (z y) := by
  simpa only [add_sub_cancel] using hx.add (n.zed ac (hx.price.mono (sub_le_self _ u)))

theorem Lace.Near.low (n : l.Near x y) (u : 0 ≤ l.u) (ac : a ≤ l.c)
    (hx : Low a (z x)) : Low a (z y) :=
  fun h => hx ((n.symm u).share u ac h)

/-- Away from the wall, the cap c can be forgotten on the conormal mesh. -/
theorem Lace.Near.cord (n : l.Near x y) (u : 0 ≤ l.u)
    (hx : Low l.c (z x)) {r : ℝ} (hr : r ≤ l.r) (c : ℝ) :
    (cord r c).Near x y := by
  refine ⟨n.high.mono hr, fun _ h => ?_⟩
  rw [Lace.cord, sub_zero] at h
  exact n.zed (h.le hx) (h.mono (sub_le_self _ u))

omit [Zoom] in
theorem cord_fit {r c : ℝ} (h : r ∈ Icc 0 c) : (Lace.cord r c).Fit :=
  ⟨h.1, le_rfl, h.2, h.1.trans h.2⟩

omit [Zoom] in
theorem base_fit : base.Fit := cord_fit ⟨sigma_pos.le, le_rfl⟩

theorem brim_belt {r c : ℝ} {s : Set (KV 4)} (h : Belt r c s) : Brim (Lace.cord r c) s := by
  have cozy : ((Lace.cord r c).mesh s).Cozy := Lace.mesh_cord .. ▸ h.cozy
  exact ⟨cord_fit h.rate, fun _ _ hx n => cozy.sub hx n, fun _ hx => h.exact_srad hx⟩

theorem zone_belt {r c : ℝ} {s : Set (KV 4)} (h : Belt r c s) (ha : 0 ∈ z '' s) :
    Zone (Lace.cord r c) s where
  toBrim := brim_belt h
  contract x b hx hb := by
    obtain ⟨y, hy, e⟩ := ha
    apply h.fill hx hy
    rw [e]
    rcases le_total (z x) 0 with n|n
    · rw [uIcc_of_le n]
      exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonpos_right hb.2 n,
        mul_nonpos_of_nonneg_of_nonpos hb.1 n⟩
    · rw [uIcc_of_ge n]
      exact ⟨mul_nonneg hb.1 n, mul_le_of_le_one_left n hb.2⟩

theorem exact_wall (h : High 0 (z x)) : ExactPrice 0 (srad x) := by
  have a : ExactPrice 0 (K.pi / 2) := by zprice []
  simpa only [z, sub_sub_cancel] using a.sub h

theorem ice_wall (hx : z x = 0) : x ∈ d.booth.Ice e :=
  yard_subset_ice (mem_yard (by rw [hx, abs_zero]; exact mul_nonneg (by norm_num) (mon_pos _).le))

namespace Sheet

variable (h : Sheet d)
include h

theorem e_safe (he : e ∈ Icc d.ret 1) : e ∈ Icc (-1) 1 :=
  ⟨(neg_nonpos.mpr zero_le_one).trans (h.ground.mem.1.trans he.1), he.2⟩

theorem ret : d.ret ∈ Icc d.ret 1 := ⟨le_rfl, h.ground.mem.2⟩

theorem glacier_le (he : e ∈ Icc d.ret 1) (ha : σG ≤ a) :
    glacier d e a ⊆ ceiling d :=
  union_subset_union (ice_mono h.good.ticks he.1) (fun _ hx => High.mono hx ha)

theorem ice_le (he : e ∈ Icc d.ret 1) : d.booth.Ice e ⊆ ceiling d :=
  fun _ hx => .inl (ice_mono h.good.ticks he.1 hx)

variable [Tools] {r : ℝ}

theorem ice_belt (he : e ∈ Icc d.ret 1) (hr : r ∈ Icc 0 wallFee) :
    Belt r wallFee (d.booth.Ice e) :=
  belt_ice h.good.ticks h.good.frugal hr (h.e_safe he)

theorem zone_ice (he : e ∈ Icc d.ret 1) (hr : r ∈ Icc 0 wallFee) :
    Zone (Lace.cord r wallFee) (d.booth.Ice e) := by
  apply zone_belt (h.ice_belt he hr)
  apply image_mono yard_subset_ice
  simpa only [zero_mul] using anchor_yard wallFee_pos (show |(0 : K)| ≤ 8 by norm_num)

theorem zone_glacier (he : e ∈ Icc d.ret 1) (f : l.Fit) (ha : a ∈ Icc 0 l.c) :
    Zone l (glacier d e a) := by
  have ice := h.zone_ice he ⟨le_rfl, wallFee_pos.le⟩
  have b : Brim l (glacier d e a) := by
    refine ⟨f, fun x y hx n => ?_, fun x hx => ?_⟩
    · by_cases bz : High a (z x)
      · exact .inr (n.share f.u0 ha.2 bz)
      · exact .inl (ice.cl (Or.resolve_right hx bz)
          (n.cord f.u0 (Low.mono bz ha.2) f.r0 _))
    · exact Or.elim hx (fun hi => ice.exact hi) (fun bz => exact_wall (High.mono bz ha.1))
  refine ⟨b, fun x t hx ht => ?_⟩
  have zc := b.z_contract hx ht
  rcases hx with hi|bz
  · exact .inl (ice.contract hi ht)
  · exact .inr (show High a _ from zc ▸ ((price_t ht).mul_high bz).mono (zero_add a).ge)

theorem roof : Zone base (ceiling d) :=
  h.zone_glacier h.ret base_fit ⟨sigma_pos.le, le_rfl⟩

theorem dom : ceiling d ⊆ d.booth.Dom d.ret := by
  have i := @ice_disc_dom _ _ _ h.good.ticks h.good.frugal _ (h.e_safe h.ret)
  intro x hx
  rcases hx with hi|bz
  · exact i hi h.ret.2 mem_disc_self
  · have e := h.roof.z_set (x := x) (.inr bz) h.roof.zero
    apply i (ice_wall (d := d) e) h.ret.2
    apply High.sub_symm
    rw [setZ, sub_zero, add_sub_cancel_left]
    exact (((High.mono bz sigma_pos.le).smul_price
      (fringe_dr.price (h.roof.exact (.inr bz)))).mono (zero_add 0).ge)

theorem firm (hx : x ∈ ceiling d) : Porch.Firm x (d.g x) :=
  h.ground.report.metric (h.dom hx)

theorem metric (hx : x ∈ ceiling d) : EE.IsMetric (d.g x) :=
  ⟨(h.firm hx).symm, isUnit_iff_ne_zero.mpr (h.firm hx).det.ne_zero⟩

theorem speed_exact (hx : x ∈ ceiling d) :
    ExactPrice 0 (speed (inward x) (d.g x)) := by
  rw [speed, inward, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  exact (h.firm hx).rr

theorem ice_plus (he : e ∈ Icc d.ret 1) (hi : x ∈ d.booth.Ice e)
    (ha : a < wallFee) : x ∈ plus a := by
  by_cases hn : 0 < z x
  · exact .inl hn
  · right
    have k := (h.ice_belt he ⟨le_rfl, wallFee_pos.le⟩).lower hi
    have p : Price wallFee (10 * mon wallFee) := by zprice []
    exact (p.of_abs_le (show |z x| ≤ _ by
      rw [abs_of_nonpos (le_of_not_gt hn)]
      exact (neg_le.mp k).trans (le_abs_self _))).high ha

theorem ceiling_plus (hx : x ∈ ceiling d) : x ∈ plus σG :=
  Or.elim hx (fun hi => h.ice_plus h.ret hi (by unfold wallFee; rlinear [])) Or.inr

end Sheet

theorem hall (hx : Price σG (z x)) : x ∈ Day.hall :=
  (by simpa only [Day.hall, mem_ofPred, abs_of_pos (mon_pos _)] using
    ((hx.high (show σG / 200 < σG by rlinear [])).abs_lt (ExactPrice.mon _).low).le)

theorem Sheet.ein_price (h : Sheet d) (hx : x ∈ ceiling d) :
    Price d.k (WAction.B omega d.g x) := by
  rcases hx with hi|bz
  · exact h.ein x hi
  · rw [h.vac x (hall (High.price bz))]
    exact .zero

/-! ## Wall coefficients -/

def chord : KV 4 → K := soak 1 (rad omega)

theorem omega_wall (hz : z x = 0) : omega x = 0 := by rw [omega_eq, hz, K.sin_zero]

variable [Tools]

theorem ring_omega : Fringe ringMesh.pad 0 omega := (funext omega_eq) ▸ ring_z.sin

theorem dif_omega (hx : ExactPrice 0 (srad x)) (v : KV 4) :
    difZ omega x v = K.cos (z x) * (inward x ⬝ᵥ v) := by
  rw [funext omega_eq]
  exact (hasDifZ_z hx v).sin.difZ

namespace Sheet

variable (h : Sheet d)
include h

theorem fr_omega : Fringe (base.pad (ceiling d)) 0 omega :=
  ring_omega.restrict h.roof.ring

theorem omega_chord (hx : x ∈ ceiling d) : omega x = z x * chord x := by
  have p := prim_rad h.roof h.fr_omega hx
  rw [omega_wall (h.roof.z_set hx h.roof.zero), sub_zero] at p
  exact p.symm

theorem fr_chord : Fringe (base.pad (ceiling d)) 0 chord := by
  apply fr_soak h.roof _ 1
  refine h.roof.fr_z.cos.congr fun x hx => ?_
  rw [rad, dif_omega (h.roof.exact hx), inward_dot (h.roof.exact hx), mul_one]

theorem chord_wall (hx : x ∈ ceiling d) (hz : z x = 0) : chord x = 1 := by
  have e : EqOn omega (coat 1 chord) (ceiling d) :=
    fun _ hy => by rw [coat, pow_one, smul_eq_mul]; exact h.omega_chord hy
  have k := jet_lead 1 h.roof.toBrim h.fr_chord e hx hz
  rw [iterZ_one, dif_omega (h.roof.exact hx), inward_dot (h.roof.exact hx), hz, K.cos_zero,
    mul_one, Nat.factorial_one, Nat.cast_one, one_smul] at k
  exact k.symm

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {R : Type} [Reps B R] {f : KV 4 → B} {p : ℝ}

/-- Coefficient freezing error. -/
theorem freeze (hx : x ∈ ceiling d)
    (fr : Fringe (base.pad (ceiling d)) p f) (zprice' : Price a (z x)) :
    Price (p + a - σG) (f x - f (atWall x)) := by
  by_cases ha : a ≤ σG
  · exact ((fr.price hx).sub (fr.price (h.roof.zero.set hx))).mono (by rlinear [ha])
  have d' : Price a (atWall x - x) := by
    rw [atWall, setZ, add_sub_cancel_left, sub_zero]
    exact (zprice'.smul (fringe_dr.price (h.roof.exact hx))).mono (add_zero a).ge
  exact (fr.hol_disc h.roof.cozy hx).price_sub_disc
    (fun _ hy => fr.price (h.roof.cozy.sub hx (h.roof.cozy.disc hx hy)))
    mem_disc_self (d'.high (not_le.mp ha)) d'.sub_symm

theorem chord_exact (hx : x ∈ ceiling d) : ExactPrice 0 (chord x) := by
  rcases h.ceiling_plus hx with hz | hz
  · have p := omega_lower hz.le
    rw [h.omega_chord hx, div_eq_mul_inv, mul_le_mul_iff_of_pos_left hz] at p
    refine ⟨h.fr_chord.price hx, fun hb => ?_⟩
    have abslt := hb.abs_lt (show Low 0 ((2:K)⁻¹) by zprice [])
    rw [abs_of_pos (inv_pos.mpr (show (0:K) < 2 from zero_lt_two))] at abslt
    exact p.not_gt ((le_abs_self _).trans_lt abslt)
  · obtain ⟨a, ha, hp⟩ := hz
    have v := h.freeze hx h.fr_chord hp
    rw [h.chord_wall (h.roof.zero.set hx) (h.roof.z_set hx h.roof.zero)] at v
    simpa only [add_sub_cancel] using ExactPrice.one.add (v.high (by rlinear [ha]))

theorem drum_wall (hz : z x = 0) : d.seed.drum.RegularAt x :=
  Drums.FrameTheory.wall hz
    (((by norm_num : (0 : K) < 0.999).trans_le h.good.ticks.rate_mem.1).ne')

theorem blank (hz : z x = 0) : d.g x = d.seed.drum.blank x := by
  rw [h.fabric x (hall (by rw [hz]; exact .zero)), Drum.fabric, (h.cauchy x hz).1,
    Drums.Theory.fabric_zero (h.drum_wall hz)]

theorem normal_wall (hz : z x = 0) : d.g x *ᵥ inward x = inward x := by
  rw [h.blank hz, inward, Matrix.mulVec_neg, (h.drum_wall hz).frame.blank_dr]

end Sheet

/-! ## Metric control -/

theorem iter_entry {f : Field4} (hf : HolAt f x) (n : ℕ) (v : Fin n → KV 4) (i j : Fin 4) :
    iterZ n (fun y => f y i j) x v = iterZ n f x v i j := by
  have h : HolAt (fun y i j => f y i j) x := hf
  exact ((h.apply i).iterZ_apply j n v).trans (congrFun (h.iterZ_apply i n v) j)

theorem iter_transpose {f : Field4} (hf : HolAt f x) (ht : HolAt (fun y => (f y)ᵀ) x)
    (n : ℕ) (v : Fin n → KV 4) :
    iterZ n (fun y => (f y)ᵀ) x v = (iterZ n f x v)ᵀ := by
  ext i j
  exact (iter_entry ht n v i j).symm.trans (iter_entry hf n v j i)

omit [Tools] in
theorem half_price : Price 0 ((2 : K)⁻¹) := by zprice []

namespace Sheet

variable (h : Sheet d)
include h

omit [Tools] in
theorem fr_g : Fringe (base.pad (ceiling d)) 0 d.g :=
  h.cloth.stored.fringe_disc.restrict
    (Lace.pad_le_disc (by change _ ≤ σG; rlinear []) (subset_univ _))

theorem fr_inv : Fringe (base.pad (ceiling d)) 0 (fun x => (d.g x)⁻¹) :=
  h.fr_g.invMatrix fun _ hx => (h.firm hx).det.low

theorem price_iter_g (hx : x ∈ ceiling d)
    {n : ℕ} (hn : n ≤ 1000) {v : Fin n → KV 4} (hv : Price 0 v) :
    Price 0 (iterZ n d.g x v) := by
  have i := h.roof.cozy
  have c : Fringe (base.pad (ceiling d)) 0 d.seed.cloth :=
    h.good.ready.cloth.fringe_disc.restrict
      (Lace.pad_le_disc (by change _ ≤ σG; rlinear []) (subset_univ _))
  have f : Fringe (base.pad (ceiling d)) 0 d.seed.g :=
    ((Fringe.const half_price).smul (c.add c.transpose)).mono (zero_add _).ge
  have p : Price 0 (iterZ n d.seed.g x v) := by
    have hol := c.holAt i hx
    have ht := c.transpose.holAt i hx
    unfold Seed.g evenM
    rw [(hol.add ht).iterZ_const_smul, hol.iterZ_add ht, iter_transpose hol ht]
    have q := h.good.low.cloth hn x hv
    exact (half_price.smul (q.add (fun i j => q j i))).mono (zero_add 0).ge
  have e := ((h.fr_g.sub f).hol_disc i hx).price_iterZ_disc'
    (fun y _ => h.g_near y) mem_disc_self n hv
  rw [(h.fr_g.holAt i hx).iterZ_sub (f.holAt i hx)] at e
  refine (sub_add_cancel (iterZ n d.g x v) (iterZ n d.seed.g x v)) ▸ (e.mono ?_).add p
  have hn' : (n:ℝ) ≤ 1000 := by exact_mod_cast hn
  change 0 ≤ _ + _ * (0 - σG)
  rlinear [h.high, hn']

theorem fr_dg {v : KV 4} (hv : Price 0 v) :
    Fringe (base.pad (ceiling d)) 0 (fun x => difZ d.g x v) :=
  (h.fr_g.diff h.roof.cozy hv).reprice fun _ hx => by
    simpa only [iterZ_one] using h.price_iter_g hx (n := 1) (v := fun _ => v) (by decide) (fun _ => hv)

theorem fr_ddg {v w : KV 4} (hv : Price 0 v) (hw : Price 0 w) :
    Fringe (base.pad (ceiling d)) 0 (fun x => difZ (fun y => difZ d.g y w) x v) :=
  ((h.fr_dg hw).diff h.roof.cozy hv).reprice fun _ hx => by
    have q := h.price_iter_g hx (n := 2) (v := ![v, w]) (by decide)
      (fun i => by fin_cases i; exact hv; exact hw)
    rw [iterZ_succ] at q
    simp only [iterZ_one] at q
    exact q

theorem isMetricAt (hx : x ∈ ceiling d) : EE.Spot.IsMetricAt d.g x := by
  exact ⟨niceM_zoom.mpr (h.fr_g.holAt h.roof.cozy hx),
    Filter.Eventually.of_forall h.cloth.symm, (h.firm hx).det.ne_zero⟩

end Sheet

/-- Working on an ambient region in the day's geometry. -/
structure Reach (d : Day) (l : Lace) (s : Set (KV 4)) : Prop extends Sheet d, Brim l s where
  sub : s ⊆ ceiling d
  rate : σG ≤ l.r

theorem Sheet.top (h : Sheet d) : Reach d base (ceiling d) :=
  ⟨h, h.roof.toBrim, Subset.refl _, le_rfl⟩

theorem Reach.pad {s : Set (KV 4)} (h : Reach d l s) :
    l.pad s ≤ base.pad (ceiling d) :=
  Mesh.pad_mono ⟨h.sub, fun _ _ _ n => Lace.disc_near (Lace.Near.high n) h.rate h.rate⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.SlabFG.makeTools

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFG
