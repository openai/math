module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Patch.Refuel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.More
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Effective vacuum recovery in the private disk

This completes both corrections of ADS `tprivate` in the private
WKB solver. It remains after `Refuel` to certify phase compatibility
in the blank iteration.

* Get an action and current, including collar gain through the
currents with few enough transaction leaves.
* To pay a phase moment, integrate a Ward identity over a box:
both weather cycles, fixed meridian box in ring units, and **very
large** fiber rectangle (atlas frame).
* Periodicity pays the phase faces; collar pays meridian faces;
rectangular dilution pays fiber faces.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Patch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc Ward EE.Spot
open D D.Studio
open scoped Matrix

/-! ## Ward currents -/

namespace Cabin

variable [Request] [Design] [Forecast] [Block]
variable (b : Cabin)

abbrev Line := Sky × K4
def dir (i : Hand) : Sky := Lamp.addSeat 0 (Pi.single i 1)

/-- Boundary representation for a test function.
Here and throughout, price statements hold on K itself. -/
structure Bill (q : ℝ) (T : Sky → K4 → K) (i : Hand)
    (A : Line → K) (V : Sky → K4 → K4) : Prop where
  action : b.Sharp (Function.curry A)
  current : UniformZ b.margin (Function.uncurry V)
  price : Price (-b.p) V
  collar {a Z t z} : Z ∈ box.set → (∃ j, |Z j| = 2) →
    Price (44*b.p) (V a (b.lamp.X Z t z))
  pays {a x} : x ∈ b.sleeve →
    Price q (difZ A (a,x) (dir i,0) - T a x - EE.Spot.div (V a) x)

/-! ### Collar footprint -/

abbrev reel (g : Mass) := Site.scene b.blank g 0
abbrev tape := b.toSite.tape (b.blank.Tag Unit)

def row (i : Hand) : Fin 3 := i.castSucc

variable {b} (hc : b.Fit)
include hc

section
variable [Soft.CupTheory]

theorem cold (i j d) {Z t z} (hz : Z ∈ box.set) (edge : ∃ a, |Z a| = 2) :
    J.Ward.Cold i j b.tape d (b.lamp.X Z t z) := by
  have k := hc.inside (hc.box_sub hz)
  have off : ¬ Luma.Ring Z := by
    obtain ⟨a,h⟩ := edge
    intro r
    have p : Z a * Z a ≤ Z ⬝ᵥ Z := Finset.single_le_sum
      (f := fun i => Z i * Z i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
    rw [← sq, ← sq_abs, h] at p
    linarith only [p, r.shadows_dot.lt (Shadows.ofNat 4) (by norm_num)]
  intro _ _ _ f hf
  let g := fun x => f () (Lamp.raise 0 x)
  have s := (hf ()).shines 0
  have e (a) : b.lamp.profile g Z 0 z 0 = f () (a,b.lamp.X Z t z) := by
    rw [← (s.reg z).soft k off (Lamp.hue a + b.lamp.phase t z), ← s.still k t,
      Lamp.profile, Lamp.state, add_sub_cancel_right]
    exact (hf ()).tie (Lamp.hue_addSeat ..) _
  exact (e _).symm.trans (e _)

theorem lock (deck : b.blank.Deck Prod.snd b.tape) (i j) {d Z t z} (hd : d.size ≤ b.blank.cap)
    (hz : Z ∈ box.set) (edge : ∃ a, |Z a| = 2) :
    J.Ward.Lock i j Prod.snd b.tape d (b.lamp.X Z t z) := by
  obtain ⟨_,p,q⟩ := hc.blank.icy
  intro _ le n v
  obtain ⟨_,h,k⟩ := p.box deck (b.blank.down_domain.mem hd le) n
  exact ⟨_,h,fun _ f => k (q _ _ _ ⟨_,_,_,box_iff.mp hz,edge,rfl⟩)
    (cold hc i j _ hz edge le v) f⟩

end

/-! ### Prices -/

open J.Ward

abbrev wager (b : Cabin) : MI (b.blank.Tag Unit) → ℝ :=
  b.blank.quote b.year 3 3 ∅ b.blank.txn (cool b.year) (cool b.year)

theorem cheap (d) : -b.p ≤ J.Ward.quote b.blank b.wager d := by
  rw [J.Ward.quote]
  have r := hc.blank.mint
  have h : 0 ≤ b.wager d :=
    le_trans (mul_nonneg (slope_pos _).le (Nat.cast_nonneg _)) (r.quote_base le_rfl le_rfl)
  split <;> linarith only [r.w,r.fee_pos,b.rates,h]

theorem dear {d} (hd : 46 ≤ b.blank.count b.blank.txn d) :
    44*b.p ≤ J.Ward.quote b.blank b.wager d := by
  have nz : d ≠ 0 := by rintro rfl; simp at hd
  rw [quote_of_ne _ nz]
  have r := hc.blank.mint
  have e := r.quote_lower 3 _ _ 0 46 0 0 0 (Nat.zero_le _) hd (Nat.zero_le _)
    (.inr ⟨le_rfl,Nat.zero_le _⟩) (.inr ⟨le_rfl,Nat.zero_le _⟩)
  push_cast at e
  linarith only [e,r.w,r.slope_big,b.rates,slope_twice b.year]

theorem margin_wide : width ≤ b.margin := by eprice [hc.year]
theorem cap : 42*b.p ≤ tail b.blank (slope b.year) := by
  have d : 43*b.p ≤ b.year.cap := by eprice [b.year.pos,(3 : Year.Rank).isLt]
  have r := hc.blank.mint
  unfold tail
  linarith only [r.depth,d,r.slope_big,slope_p b.year 3,r.w_pos,b.p_pos]

/-! ### Ward's estimate -/

def lag (b : Cabin) (g : Mass) (a : Sky) (x : K4) : KC :=
  (act (b.still g a)).eval b.blank.cap x

def flow (b : Cabin) (g : Mass) (i : Hand) (a : Sky) : VF :=
  (B (b.reel g) (row i) ((),a)).eval b.blank.cap

variable [J.WardTool] [RawTheory] [HullTheory] [ArcTheory] [ElemTheory]
    [IntegrationTheory] [FourierTheory] [AxK.Theory]
variable {g : Mass} (h : b.Cool g)
include h

namespace Cool

theorem law : Law (b.reel g) :=
  J.WardTool.law (Valid.of_script hc.blank.mint.toWorks (h.blank hc).deck (h.blank hc).script)

theorem lag_sharp : b.Sharp (b.lag g) := by
  have k := h.blank hc
  unfold Site.Sharp lag Function.uncurry
  simp only [Series.eval, Finset.sum_apply]
  refine Lamp.Spectrum.sum fun d hd => ?_
  exact (h.law hc).tape_act k.mint.toRecordable k.deck k.script
    (by rw [hc.blank.silent.thin]; exact MI.mem_cap.mp hd) ()

theorem flow_wide (i) : UniformZ b.margin (Function.uncurry (b.flow g i)) := by
  rw [margin, ← hc.blank.mint.w]
  unfold flow Function.uncurry
  simp only [Series.eval, Finset.sum_apply]
  exact {
    lifts := .sum (fun _ hd => (((h.law hc).wide (MI.mem_cap.mp hd)).B (row i) ()).lifts)
    hol := fun x => .sum (fun _ hd => (((h.law hc).wide (MI.mem_cap.mp hd)).B (row i) ()).hol x)
  }

theorem receipt (i a) {d} (hd : d.size ≤ b.blank.cap) :
    Receipt (b.reel g) (row i) ((),a) d b.wager :=
  (h.law hc).price (fun _ => hc.blank.mint.quote_warm hc.blank.mint.fancy
    ((h.blank hc).warm _)) hd

theorem price (i) : Price (-b.p) (b.flow g i) :=
  fun a => Price.sum (fun d hd => (h.receipt hc i a (MI.mem_cap.mp hd)).B.mono (cheap hc d))

theorem collar [Soft.CupTheory] (i a) {Z t z} (hz : Z ∈ box.set) (edge : ∃ j, |Z j| = 2) :
    Price (44*b.p) (b.flow g i a (b.lamp.X Z t z)) := by
  rw [flow,Series.eval,Finset.sum_apply]
  refine Price.sum fun d hd => ?_
  have p := MI.mem_cap.mp hd
  by_cases cost : 46 ≤ b.blank.count b.blank.txn d
  · exact ((h.receipt hc i a p).B.mono (dear hc cost)).apply _
  have k := h.blank hc
  rw [((h.law hc).collar k.mint.toRecordable k.deck k.script
    (by rw [hc.blank.silent.thin]; exact p) (by omega)
    (cold hc _ _ _ hz edge) (lock hc k.deck _ _ p hz edge)).B]
  exact Price.zero

theorem estimate {q} (le : q ≤ 41*b.p) (k : b.Paid g q) (i a) {x} (hx : x ∈ b.sleeve) :
    Price (q + s 510)
      (actDot (b.reel g) (row i) ((),a) x -
        EE.pair ((b.still g a).F x) (gDot (b.reel g) (row i) ((),a) x) -
        EE.Spot.div (b.flow g i a) x) := by
  have c := h.blank hc
  have m := c.mint
  have w := hc.blank.window a hc.wide
  have e := (w.recover _ rfl rfl (c.fine a) (c.symm a) (c.warm a) q (k a)).2
  rw [min_eq_left (by linarith only [le,b.p_pos])] at e
  have act := (h.law hc).actual (slope_pos b.year).le (fun j => c.symm j.2)
    (fun j => m.paid (c.warm j.2))
  refine (act.ward m.premium (row i) ((),a) (x:=x) (p:=q) ?_).mono (le_min ?_ ?_)
  · exact fun θ => e (θ,x) hx
  · linarith only [cap hc,le,hc.sizes,b.rates]
  · linarith only [slope_pos b.year,hc.sizes,b.rates]

end Cool
end Cabin

section Line
variable [Zoom]
variable {X Y A : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [Sub A] [SMul K A] [Prices A]
variable {f : X → A} {g : Y → A} {x v : X} {y w : Y} {a : A}

theorem line (h : HasDifZ f x v a)
    (e : ∀ t : K, f (x + t • v) = g (y + t • w)) :
    HasDifZ g y w a := by
  have eq : f x = g y := by simpa using e 0
  unfold HasDifZ at *
  simpa only [e,eq] using h

end Line

section
variable [Zoom] [ArcTheory]

theorem div_re {V : J.Ward.VF} {x} (h : HolAt V x) :
    EE.Spot.div (fun y i => (V y i).re) x = (EE.Spot.div V x).re := by
  change _ = KC.reₗ (∑ i, dv V x i i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (((h.apply i).hasDifZ (Pi.single i 1)).linear KC.reₗ).difZ

omit [ArcTheory] in
theorem pair_price {A B : KM} {q r} (a : Price q A) (b : Price r B) :
    Price (q+r) (EE.pair A B) :=
  Price.sum fun _ _ => Price.sum fun _ _ => (a _ _).mul (b _ _)

omit [ArcTheory] in
theorem re_pair (A B : KMat 4 4) :
    (EE.pair (A.map KC.ofK) (B.map KC.ofK)).re = EE.pair A B := by
  conv_rhs => rw [← KC.ofK_re (EE.pair A B)]
  congr 1
  change _ = algebraMap K KC _
  simp only [EE.pair, map_sum, map_mul]
  rfl

end

namespace Cabin
open J.Ward

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
theorem dir_eq (i) : dir i = Pi.single (row i) 1 := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

omit [Forecast] in
theorem along (i a t) :
    (J.Ward.shift (row i) ((),a) t).2 = a + t • dir i := by
  rw [dir_eq]; funext j
  by_cases k : j = row i <;> simp [J.Ward.shift,k]

variable [RawTheory] [ArcTheory]
variable {b : Cabin} (hc : b.Fit) {g : Mass} (hg : b.Cool g)
include hc hg

omit [RawTheory] in
theorem gdot (i a x) :
    gDot (b.reel g) (row i) ((),a) x = complex (sweep i g) a x := by
  have d : HolAt (Function.uncurry g) (a,x) := ⟨_,hg.sharp.wide.hol _⟩
  let L : KMat 4 4 →ₗ[K] KM := {
    toFun := fun M => M.map KC.ofK
    map_add' := by intros; ext i j : 1; exact map_add (algebraMap K KC) _ _
    map_smul' := by intros; ext i j : 1; exact (Algebra.linearMap K KC).map_smul _ _
  }
  refine HasDifZ.difZ (line ((d.hasDifZ (dir i,0)).linear L) (fun t => ?_))
  rw [smul_eq_mul, mul_one, zero_add]
  change _ = (Site.take b.blank g _ _).g0 _
  rw [(hg.blank hc).g0, along]
  simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero]
  rfl

theorem price_sweep (i a x) : Price (-b.p) (complex (sweep i g) a x) := by
  have patch := (hg.blank hc).patch
  refine price_complex_at.mpr (((hg.sharp.wide.hol (a,x)).price_difZ_disc
    (p := -b.blank.w) (fun y _ => price_complex_at.mp ((patch y.1 y.2).price _ mem_disc_self))
    mem_disc_self (v := (dir i,0)) (q:=0) ?_).mono ?_)
  · rw [dir_eq]; refine Price.pair (fun j => ?_) Price.zero
    rw [Pi.single_apply]; split
    · exact Price.one
    · exact Price.zero
  · linarith only [margin_wide hc,hc.blank.mint.w,b.rates]

variable [J.WardTool] [HullTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]

theorem actdot (i a x) :
    (actDot (b.reel g) (row i) ((),a) x).re =
      difZ (fun p => (b.lag g p.1 p.2).re) (a,x) (dir i,0) := by
  have d : HolAt (Function.uncurry (b.lag g)) (a,x) := ⟨_,(hg.lag_sharp hc).wide.hol _⟩
  have e := d.hasDifZ (dir i,0)
  refine (congrArg KC.re (HasDifZ.difZ (line e (fun t => ?_)))).trans (e.linear KC.reₗ).difZ.symm
  rw [smul_eq_mul, mul_one, zero_add]
  change _ = b.lag g _ _
  simp [Function.uncurry,along]

omit hg
variable [Soft.CupTheory] [Logic.Theory] [Cal.ZoomTheory]

theorem ticket_bill {G F f} (h : b.Ticket G F g f) {q} (le : q ≤ 41*b.p) (k : b.Paid g q) (i) :
    ∃ A V, b.Bill (q + s 510) (spinTest g f i) i A V := by
  have c := h.cool
  have w := c.flow_wide hc i
  refine ⟨fun z => (b.lag g z.1 z.2).re, fun a x j => (b.flow g i a x j).re, {
    action := (c.lag_sharp hc).re
    current := w.linear (LinearMap.pi fun j => KC.reₗ.comp (LinearMap.proj j))
    price := fun a x j => (c.price hc i a x j).re
    collar := fun hz edge j => ((c.collar hc i _ hz edge).apply j).re
    pays := ?_
  }⟩
  intro a x hx
  rw [← actdot hc c, div_re (V:=b.flow g i a) ⟨_,(w.freeze a).hol x⟩, spinTest, ← re_pair,
    ← KC.sub_re, ← KC.sub_re]
  have l := c.estimate hc le k i a hx
  rw [gdot hc c] at l
  have o := pair_price ((h.compare hc a).apply x) (price_sweep hc c i a x)
  rw [Pi.sub_apply, EE.sub_pair] at o
  have t := (l.add (o.mono (by linarith only [le,hc.sizes,b.rates])))
  rw [← add_sub_right_comm, sub_add_sub_cancel] at t
  exact t.re

end Cabin

/-! ## Unit cube FTC -/

section
variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R]

/-- Functions integrating high on the unit cube. -/
structure HighMean (q : ℝ) (f : A → K) : Prop where
  lifts : LiftsOn f unitZ.set
  price : Price q (integralZ unitZ f)

namespace HighMean
open ZoomCalc.Cart

variable {q : ℝ} {f g : A → K}

theorem sub (h : HighMean q f) (k : HighMean q g) : HighMean q (fun z => f z - g z) where
  lifts := h.lifts.sub k.lifts
  price := by rw [integralZ_sub]; exact h.price.sub k.price

theorem sum {ι : Type} [Fintype ι] {F : ι → A → K} (h : ∀ i, HighMean q (F i)) :
    HighMean q (fun z => ∑ i, F i z) where
  lifts := .sum (fun i _ => (h i).lifts)
  price := by rw [integralZ_sum]; exact Price.sum (fun i _ => (h i).price)

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R] (i : Index A)

theorem update_mem {z : A} {t : K} (hz : z ∈ unitZ.set) (ht : t ∈ unitZ.set) :
    update z i t ∈ unitZ.set := by
  rw [mem_unitZ_set]
  intro j
  by_cases h : j = i
  · rwa [h,coord_update_same,← unitZ_set_k]
  · rw [coord_update_of_ne _ h]; exact mem_unitZ_set.mp hz _

theorem update_eq (z : A) (t : K) :
    update z i t = z + (t - coord z i) • unit i := by
  classical
  apply coord.injective
  funext j
  by_cases h : j = i
  · simp [h,coord_unit]
  · rw [coord_update_of_ne _ h]
    simp [coord_unit,h]

theorem face_lifts {f : A → K} (h : LiftsOn f unitZ.set) :
    LiftsOn (fun y => f (update y.2 i y.1)) (unitZ.set ×ˢ unitZ.set) := by
  apply h.comp _ (fun _ hy => update_mem i hy.2 hy.1)
  simp only [update_eq]
  exact .add (.snd .id) (.smul (.sub (.fst .id) ((LiftsOn.id.snd.linear coord.toLinearMap).apply i)) (.const _))

theorem zero_mem : (0 : K) ∈ unitZ.set := by simp [unitZ_set_k]
theorem one_mem : (1 : K) ∈ unitZ.set := by simp [unitZ_set_k]

variable [IntegrationTheory] [GenericAPI.BoundTheory]

theorem of_price (h : LiftsOn f unitZ.set) (k : ∀ z ∈ unitZ.set, Price q (f z)) :
    HighMean q f :=
  ⟨h, zero_add q ▸ price_integralZ_finite (by rw [unitZ_mass]; exact Price.one) h k⟩

theorem pass (h : HighMean q f) (l : LiftsOn g unitZ.set)
    (e : ∀ z ∈ unitZ.set, Price q (g z - f z)) :
    HighMean q g := by
  have k := (of_price (l.sub h.lifts) e).price
  rw [integralZ_sub] at k
  exact ⟨l,advance h.price k.sub_symm⟩

theorem axis [GenericAPI.FubiniTheory] (lf : LiftsOn f unitZ.set) (lg : LiftsOn g unitZ.set)
    (d : ∀ z ∈ unitZ.set, HasDifZ f z (unit i) (g z))
    (edge : ∀ z ∈ unitZ.set, Price q (f (update z i 1) - f (update z i 0))) :
    HighMean q g := by
  refine ⟨lg,?_⟩
  have a := face_lifts i lf
  have b := face_lifts i lg
  have L {t : K} (ht : t ∈ unitZ.set) : LiftsOn (fun z => f (update z i t)) unitZ.set :=
    a.comp (.pair (.const t) .id) (fun _ hz => ⟨ht,hz⟩)
  rw [unitZ_update i lg, integralZ_swap_finite (f := fun t z => g (update z i t)) b]
  have face (z) (hz : z ∈ unitZ.set) : (∫ᶻ t, g (update z i t) ∂unitZ) =
      f (update z i 1) - f (update z i 0) := by
    have ht : Set.uIcc (0 : K) 1 = unitZ.set := by rw [Set.uIcc_of_le zero_le_one,unitZ_set_k]
    have j : Set.MapsTo (fun t => (t,z)) (Set.uIcc (0 : K) 1) (unitZ.set ×ˢ unitZ.set) :=
      fun _ hk => ⟨ht ▸ hk,hz⟩
    refine integralZ_eq_sub (a.comp (.pair .id (.const z)) j)
      (b.comp (.pair .id (.const z)) j) (fun t hk => ?_)
    refine line (d _ (update_mem i hz (ht ▸ Set.uIoo_subset_uIcc_self hk))) fun s => ?_
    rw [update_eq, update_eq, smul_eq_mul, mul_one, add_sub_right_comm, add_smul, ← add_assoc]
  rw [integralZ_congr' face]
  exact (of_price ((L one_mem).sub (L zero_mem)) edge).price

end HighMean
end

/-! ## The rectangle -/

namespace Cabin
variable [Request] [Design] [Forecast] [Block]
open ZoomCalc.Cart

abbrev Packet := KV 2 × KV 2 × KV 2

def long (b : Cabin) : K := mon (-100*b.p)

abbrev patch : KV 2 → KV 2 := boxMap (fun _ => -2) (fun _ => 2)

def point (b : Cabin) (z : Packet) : K4 :=
  b.space.atlas (patch z.2.1) (b.long • z.1)

def sky (z : Packet) : Sky := Lamp.addSeat 0 z.2.2

def fiber (i : Hand) : Index Packet := .inl ⟨i,()⟩
def merid (i : Hand) : Index Packet := .inr (.inl ⟨i,()⟩)
def spectator (i : Hand) : Index Packet := .inr (.inr ⟨i,()⟩)
def place := vec4 (fiber 0) (fiber 1) (merid 0) (merid 1)

variable (b : Cabin)

def length : K4 := vec4 b.long b.long (rZ*4) (rZ*4)

section
omit [Forecast]

theorem patch_eq (y i) : patch y i = -2 + 4 * y i := by
  have e : (2 : K) - -2 = 4 := by norm_num
  let j : Index (KV 2) := ⟨i,()⟩
  have h := coord_boxMap (fun _ => -2) (fun _ => 2) y j
  change patch y i = -2 + (2 - -2) * y i at h
  rwa [← e]

theorem place_inj : Function.Injective place := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

theorem apart (i j) : place i ≠ spectator j := by
  intro h
  fin_cases i <;> cases h

end

theorem affine (z) (j) :
    b.point z j = b.point 0 j + b.length j * coord z (place j) := by
  have f (i) : b.long * z.1 i = b.long * 0 + b.long * z.1 i := by ring
  have m (i) : b.space.center i + rZ * patch z.2.1 i =
      b.space.center i + rZ * patch 0 i + (rZ*4) * z.2.1 i := by
    rw [patch_eq,patch_eq,Pi.zero_apply]; ring
  fin_cases j
  · exact f 0
  · exact f 1
  · exact m 0
  · exact m 1

open scoped Classical in
theorem point_move (z t i j) :
    b.point (z + t • unit i) j =
      b.point z j + if place j = i then t * b.length j else 0 := by
  rw [b.affine (z + _), b.affine z, map_add, map_smul, coord_unit, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  split <;> ring

theorem point_axis (z t j) :
    b.point (z + t • unit (place j)) =
      b.point z + (t * b.length j) • Pi.single j 1 := by
  funext i
  rw [point_move, place_inj.eq_iff, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
  split
  · subst i; rw [smul_eq_mul, mul_one]
  · rw [smul_zero]

theorem point_still (z) (t : K) (i) :
    b.point (z + t • unit (spectator i)) = b.point z := by
  funext j
  rw [point_move,ite_eq_right (apart j i),add_zero]

section
omit [Forecast]

open scoped Classical in
theorem angle_step (z : Packet) (t : K) (i j) :
    (z + t • unit i).2.2 j = z.2.2 j + t * if spectator j = i then 1 else 0 := by
  change coord (_ + _) (spectator j) = _
  rw [map_add,map_smul,coord_unit,Pi.add_apply,Pi.smul_apply,Pi.single_apply]
  rfl

theorem angle_axis (z : Packet) (t : K) (i) :
    (z + t • unit (spectator i)).2.2 = z.2.2 + t • Pi.single i 1 := by
  have inj : Function.Injective spectator := by intro j k e; cases e; rfl
  funext j
  by_cases h : j = i <;>
    simp only [angle_step, inj.eq_iff, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      ite_eq_left, h]

theorem sky_axis (z) (t : K) (i) :
    sky (z + t • unit (spectator i)) = sky z + t • dir i := by
  rw [sky,angle_axis]
  funext j
  fin_cases j
  · rfl
  · rfl
  · change 0 = 0 + t * 0; ring

theorem sky_still (z) (t : K) (j) :
    sky (z + t • unit (place j)) = sky z := by
  unfold sky
  congr 1; funext i
  rw [angle_step, ite_eq_right (apart j i).symm, mul_zero, add_zero]

theorem sky_lifts : Lifts sky := by
  refine LiftsOn.pi fun j => ?_
  fin_cases j
  · exact LiftsOn.id.snd.snd.apply 0
  · exact LiftsOn.id.snd.snd.apply 1
  · exact .const 0

theorem patch_mem {z : Packet} (hz : z ∈ unitZ.set) : patch z.2.1 ∈ box.set := by
  rw [unitZ_set_prod, unitZ_set_prod] at hz
  exact mapsTo_boxMap _ _ hz.2.1

end

theorem point_lifts : Lifts b.point := by
  refine LiftsOn.pi fun j => ?_
  simp only [show (fun z => b.point z j) =
    (fun z => b.point 0 j + b.length j * coord z (place j)) from funext fun z => b.affine z j]
  exact .add (.const _) (.mul (.const _) (LiftsOn.id.coord.apply _))

theorem ring_point (z) : b.space.ring (b.point z) = patch z.2.1 :=
  Space.ring_atlas ..

/-! ### Geometry on the cube -/

variable {b} [Soft.CupTheory] (hc : b.Fit)
include hc

namespace Fit

theorem member {z} (hz : z ∈ unitZ.set) :
    b.space.ring (b.point z) ∈ b.space.region := by
  rw [ring_point]
  exact hc.box_sub (patch_mem hz)

theorem domain {z} (hz : z ∈ unitZ.set) :
    b.point z ∈ Atlas.domain :=
  hc.dom (hc.member hz)

theorem sleeve {z} (hz : z ∈ unitZ.set) :
    cart b.frame (b.point z) ∈ b.sleeve :=
  hc.fits.cart_wall (hc.member hz)

end Fit
end Cabin

/-! ## Averages for a bill -/

namespace Cabin
variable [Request] [Design] [Forecast] [Block] (b : Cabin)
open ZoomCalc.Cart

def pos (z : Packet) : Line := (sky z, cart b.frame (b.point z))
def weight (p : K4) : K := (Ward.jac b.frame p).det

def test (T : Sky → K4 → K) (z : Packet) : K :=
  (-b.weight (b.point z)) * Function.uncurry T (b.pos z)

def spin (A : Line → K) (i : Hand) (z : Packet) : K :=
  b.weight (b.point z) * difZ A (b.pos z) (dir i,0)

def flux (V : Sky → K4 → K4) (a p) :=
  b.weight p • ((Ward.jac b.frame p)⁻¹ *ᵥ V a (cart b.frame p))

variable [Atlas.Geometry]

theorem weight_lifts : LiftsOn b.weight Atlas.domain :=
  ⟨fun p => ((jac_lifts b.frame).model p).det, fun _ hp _ hx => ((jac_lifts b.frame).models hp hx).det⟩

variable [Soft.CupTheory]
variable {b} (hc : b.Fit)
include hc

theorem pos_lifts : LiftsOn b.pos unitZ.set :=
  .pair (sky_lifts.mono (Set.subset_univ _))
    ((cart_lifts _).comp (b.point_lifts.mono (Set.subset_univ _)) (fun _ => hc.domain))

theorem wt : LiftsOn (fun z => b.weight (b.point z)) unitZ.set :=
  b.weight_lifts.comp (b.point_lifts.mono (Set.subset_univ _)) (fun _ => hc.domain)

variable {q T i A V} (h : b.Bill q T i A V)
include h

namespace Bill

/-! ### Phase derivative -/

section
variable [TransferTheory] [FilterTheory] [ArcTheory]
variable [IntegrationTheory] [GenericAPI.BoundTheory] [GenericAPI.FubiniTheory]

theorem phase : HighMean q (b.spin A i) := by
  have w : UniformZ width A := h.action.wide
  refine HighMean.axis (spectator i)
    ((wt hc).mul (w.lifts.comp (pos_lifts hc) (fun _ _ => trivial))) ?_ ?_ ?_
  · refine (wt hc).mul (LiftsOn.difZ_family (f := fun _ => A)
      (w.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)) (fun _ _ => w.hol _)
      (pos_lifts hc) (.const _))
  · intro z _
    have k : HolAt A (b.pos z) := ⟨_,w.hol _⟩
    refine line ((k.hasDifZ _).const_smul _) (fun t => ?_)
    simp [pos, point_still, sky_axis]
  · intro z hz
    let j := spectator i
    let z' := update z j 0
    have k : update z j 1 = z' + (1 : K) • unit j := by
      rw [HighMean.update_eq, show 1 - coord z j = (0 - coord z j) + 1 by ring,
        add_smul, ← add_assoc, ← HighMean.update_eq]
    rw [k, pos,pos,sky,sky,point_still,angle_axis,one_smul]
    have p : CartInt (Pi.single i (1:K)) := cartInt_pi.mpr (fun j => cartInt_k.mpr (by
      rw [Pi.single_apply]; split
      · exact .one
      · exact .zero))
    have eq := hc.periodic h.action (hc.sleeve (HighMean.update_mem j hz HighMean.zero_mem))
      z'.2.2 _ p
    unfold slice Function.curry at eq
    rw [eq,sub_self]
    exact Price.zero

end

/-! ### Flux price on physical faces -/

variable {z : Packet}

omit h [Atlas.Geometry] [Soft.CupTheory] in
theorem r_small : rVal ≤ b.p := by
  have k : rVal ≤ b.margin := by eprice [hc.year]
  linarith only [k,b.rates]

omit h hc [Soft.CupTheory] [Atlas.Geometry] in
theorem side (b : Cabin) (j) :
    ExactPrice (-100*b.p) (b.length j) ∨
    (ExactPrice rVal (b.length j) ∧ ∃ i, place j = merid i) := by
  have k : ExactPrice rVal (rZ*4) := by
    simpa only [add_zero] using (ExactPrice.mon rVal).mul ((Shadows.ofNat 4).exactPrice (by norm_num))
  fin_cases j
  · exact Or.inl (.mon _)
  · exact Or.inl (.mon _)
  · exact Or.inr ⟨k,0,rfl⟩
  · exact Or.inr ⟨k,1,rfl⟩

omit h in
theorem flux_price (a) (hz : z ∈ unitZ.set) {t : ℝ}
    (p : Price t (V a (cart b.frame (b.point z)))) :
    Price t (b.flux V a (b.point z)) := by
  have k := hc.jac_frame (hc.member hz)
  unfold flux weight
  simpa only [zero_add] using k.det.price.smul (k.inv.mv p)

theorem edge_price (hq : q ≤ 42*b.p) (j) (hz : z ∈ unitZ.set)
    (edge : coord z (place j) = 0 ∨ coord z (place j) = 1) :
    Price q ((b.length j)⁻¹ * b.flux V (sky z) (b.point z) j) := by
  rcases side b j with k|⟨k,n,r⟩
  · exact (k.inv.price.mul ((flux_price hc _ hz (h.price _ _)).apply j)).mono
      (by linarith only [hq,b.p_pos])
  have e : |patch z.2.1 n| = 2 := by
    rw [r] at edge
    change z.2.1 n = 0 ∨ z.2.1 n = 1 at edge
    rw [patch_eq]
    rcases edge with l|l <;> rw [l] <;> norm_num
  have p : Price (44*b.p) (V (sky z) (cart b.frame (b.point z))) := by
    rw [hc.fits.cart_X, ring_point]
    exact h.collar (patch_mem hz) ⟨_,e⟩
  exact (k.inv.price.mul ((flux_price hc _ hz p).apply j)).mono
    (by linarith only [hq,r_small hc,b.p_pos])

omit h [Atlas.Geometry] [Soft.CupTheory] in
theorem radius : 0 ≤ b.margin := le_trans hc.sizes.1 (hc.sizes.2.1.trans hc.sizes.2.2)

variable [RawTheory] [ArcTheory]
omit [Soft.CupTheory] in
theorem flux_wide {p} (hp : p ∈ Atlas.domain) (a) :
    Hol (b.flux V a) (disc b.margin p) := by
  have k := hc.fits.frame
  have s := disc_anti (x:=p) (radius hc)
  exact ((k.jac_hol hp).detZ.mono s).smul
    (((k.jac_inv_hol hp).mono s).mulVecZ (((h.current.freeze a).hol _).comp
      ((k.cart_hol hp).mono s) (k.cart_disc (radius hc) hp).mapsTo))

omit [RawTheory] [ArcTheory] [Soft.CupTheory] in
theorem flux_lifts :
    LiftsOn (Function.uncurry (b.flux V)) (Set.univ ×ˢ Atlas.domain) :=
  (b.weight_lifts.comp LiftsOn.id.snd (fun _ h => h.2)).smul
   ((hc.fits.frame.jac_inv_lifts.comp LiftsOn.id.snd (fun _ h => h.2)).mulVec
     (h.current.lifts.comp
       (LiftsOn.id.fst.pair ((cart_lifts _).comp LiftsOn.id.snd (fun _ h => h.2))) (fun _ _ => trivial)))

section
variable [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericAPI.BoundTheory] [GenericAPI.FubiniTheory]

theorem divergence (hq : q ≤ 42*b.p) :
    HighMean q (fun z => EE.Spot.div (b.flux V (sky z)) (b.point z)) := by
  refine HighMean.sum (fun j => HighMean.axis (place j)
    (f := fun z => (b.length j)⁻¹ * b.flux V (sky z) (b.point z) j) ?_ ?_ ?_ ?_)
  · exact (LiftsOn.const _).mul (((h.flux_lifts hc).comp
      ((sky_lifts.pair b.point_lifts).mono (Set.subset_univ _))
      (fun _ hz => ⟨trivial,hc.domain hz⟩)).apply j)
  · refine LiftsOn.difZ_family (f := fun z p => b.flux V (sky z) p j)
      (v := fun _ => Pi.single j 1) ?_
      (fun z hz => (h.flux_wide hc (hc.domain hz) (sky z)).apply j)
      (b.point_lifts.mono (Set.subset_univ _)) (.const _)
    exact ((h.flux_lifts hc).comp
      ((sky_lifts.comp LiftsOn.id.fst (fun _ _ => trivial)).pair LiftsOn.id.snd)
      (fun _ hz => ⟨trivial,Atlas.Geometry.domain_open (hc.domain hz.1)
        (disc_anti (radius hc) hz.2)⟩)).apply j
  · intro z hz
    have m : HolAt (b.flux V (sky z)) (b.point z) :=
      ⟨_,h.flux_wide hc (hc.domain hz) _⟩
    have k := (((m.apply j).hasDifZ (Pi.single j 1)).dir_smul (b.length j)).const_smul (b.length j)⁻¹
    have ne : b.length j ≠ 0 := (side b j).elim (·.ne_zero) (·.1.ne_zero)
    rw [inv_smul_smul₀ ne] at k
    refine line k (fun t => ?_)
    rw [smul_smul, point_axis, sky_still, smul_eq_mul]
  · intro z hz
    exact (h.edge_price hc hq j (HighMean.update_mem _ hz HighMean.one_mem)
      (.inr (coord_update_same ..))).sub
        (h.edge_price hc hq j (HighMean.update_mem _ hz HighMean.zero_mem)
          (.inl (coord_update_same ..)))

end

variable [Cal.ZoomTheory]

theorem flux_identity (hz : z ∈ unitZ.set) (a) :
    EE.Spot.div (b.flux V a) (b.point z) =
      b.weight (b.point z) * EE.Spot.div (V a) (cart b.frame (b.point z)) := by
  have hp := hc.member hz
  have n : Cal.niceV (b.flux V a) (b.point z) :=
    Cal.niceV_zoom.mpr ⟨_,h.flux_wide hc (hc.domain hz) a⟩
  rw [weight, ← hc.jac_eq hp, ← jac_self,
    ← (hc.chart hp).div_pull (X:=V a) (Cal.niceV_zoom.mpr ⟨_,(h.current.freeze a).hol _⟩)]
  unfold EE.Spot.div
  rw [dv_congr n (g := fun y => (EE.Spot.jac K (cart b.frame) y).det •
    ((EE.Spot.jac K (cart b.frame) y)⁻¹ *ᵥ V a (cart b.frame y)))]
  refine (hc.toReady.domain hp).mono fun y hy => ?_
  beta_reduce
  rw [jac_self,hc.jac_eq hy]; rfl

variable [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [GenericAPI.BoundTheory] [GenericAPI.FubiniTheory]

theorem mean (l : Lifts (Function.uncurry T)) (hq : q ≤ 42*b.p) : HighMean q (b.test T) := by
  refine ((h.divergence hc hq).sub (h.phase hc)).pass
    ((wt hc).neg.mul (l.comp (pos_lifts hc) (fun _ _ => trivial))) (fun z hz => ?_)
  rw [test, spin, h.flux_identity hc hz, pos, Function.uncurry, neg_mul,
    show ∀ j t d a : K, -(j*t) - (j*d - j*a) = j * (a-t-d) by intros; ring]
  simpa [weight] using (hc.jac_frame (hc.member hz)).det.price.mul (h.pays (a:=sky z) (hc.sleeve hz))

end Bill

omit h

/-! ## Completing recovery -/

variable [IntegrationTheory] [GenericAPI.FubiniTheory]

theorem via_mean {m : K} (l : Lifts (Function.uncurry T)) (k : HighMean q (b.test T))
    (eq : ∀ u, m = ∫ᶻ Z, ∫ᶻ φ,
      let p := b.space.atlas Z u
      (-b.weight p) * slice T (cart b.frame p) φ
    ∂unitZ ∂box) :
    Price q m := by
  let c := content (A:=KV 2) (fun _ => -2) (fun _ => 2)
  have mu (σ : KV 2) (hs : σ ∈ unitZ.set) :
      m = c * ∫ᶻ y, b.test T (σ,y) ∂unitZ := by
    let u := b.long • σ
    rw [eq u, unitZ_prod (k.lifts.comp (.pair (.const σ) .id) (fun _ hy => by
      rw [unitZ_set_prod]; exact ⟨hs,hy⟩))]
    refine boxZ_eq_unitZ (LiftsOn.integralZ_finite ?_)
    have p : LiftsOn (fun y => b.space.atlas y.1 u) (box.set ×ˢ (unitZ (A:=KV 2)).set) :=
      lifts_stack2 (.const _) (.add (.const _) (.smul (.const _) (.fst .id)))
    have d : Set.MapsTo (fun y => b.space.atlas y.1 u) (box.set ×ˢ (unitZ (A:=KV 2)).set)
        Atlas.domain :=
      fun _ hy => hc.dom (by rw [Space.ring_atlas]; exact hc.box_sub hy.1)
    exact (b.weight_lifts.comp p d).neg.mul (l.comp
      ((sky_lifts.comp (.pair (.const σ) .id) (fun _ _ => trivial)).pair
        ((cart_lifts _).comp p d)) (fun _ _ => trivial))
  have ident : m = c * integralZ unitZ (b.test T) := by
    rw [unitZ_prod k.lifts, ← integralZ_const_mul]
    exact (unitZ_const m).symm.trans (integralZ_congr' mu)
  have bound : Price 0 c := by
    let := Fintype.ofFinite (Index (KV 2))
    rw [show c = _ from content_def .., ← Finset.sum_const_zero (s:=Finset.univ (α:=Index (KV 2)))]
    refine Price.prod (fun i _ => ?_)
    change Price 0 ((2:K) - -2)
    exact (Price.ofNat 2).sub (Price.ofNat 2).neg
  rw [ident]
  simpa only [zero_add] using bound.mul k.price

end Cabin

public theorem makeCrisis [Request] [Design] [Forecast] [Block]
    [RawTheory] [ArcTheory] [TransferTheory] [FilterTheory] [HullTheory]
    [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [GenericAPI.FubiniTheory]
    [FourierTheory] [AxK.Theory] [Atlas.Geometry] [EE.Theory] [Cal.ZoomTheory]
    [Soft.CupTheory] [Logic.Theory] [BonusTheory] [J.WardTool] :
    Crisis where
  solve b hc := by
    obtain ⟨_,_,_,_,h⟩ := hc.ticket
    refine hc.refuel h.cool (h.paid_of_phase hc fun q le k i => ?_)
    obtain ⟨_,_,bill⟩ := Cabin.ticket_bill hc h le k i
    have l := h.lifts hc i
    exact Cabin.via_mean hc l
      (bill.mean hc l (by linarith only [le,hc.sizes,b.rates])) (h.moment_eq hc i)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Patch.makeCrisis

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Patch
