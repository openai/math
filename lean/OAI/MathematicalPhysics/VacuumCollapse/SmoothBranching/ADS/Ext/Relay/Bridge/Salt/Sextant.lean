module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt.Oar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Wind

/-!
# Bridge vane

Proof of Wind.Sextant. Read off launch from the inverse chart in
the collar — no branches in time or longitude are needed here
(unwrapped coordinates). The sharp precision for the aperture is
an input to Wind's criterion, as are the periods of the charts.
Here we turn the *forward* chart estimates (Lantern Glows and
Focused) into launch estimates and check the launch tangency.
Includes control by third jet estimates in the slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
## Third jet bound for inverse charts

For the equatorial vane: we have third derivative bounds in the
forward direction of the chart; recover one in the inverse
direction from these and first derivative control. `rent_inverse`.

First differentiate the identity on the inverse chart three times
(`Chart.d1`–`d3`). Applying the forward first derivative lower bound
then lets us solve recursively for the inverse jets. Use very
generous powers throughout.
-/

section
open ZoomCalc
open ZoomCalc.Cart Filter

variable [Zoom] [ArcTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

private abbrev second (f : A → A) (x u v : A) : A :=
  difZ (fun y => difZ f y v) x u

private abbrev third (f : A → A) (x u v w : A) : A :=
  difZ (fun y => second f y v w) x u

section
variable {B C : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

/-- Split a derivative into derivatives with each argument frozen. -/
private theorem splitD {F : B × C → A} {b : A → B} {c : A → C} {b' : B} {c' : C}
    {x k r s : A} (hb : HasDifZ b x k b') (hc : HasDifZ c x k c')
    (h : HolAt F (b x, c x))
    (db : HasDifZ (fun y => F (b y, c x)) x k r)
    (dc : HasDifZ (fun y => F (b x, c y)) x k s) :
    HasDifZ (fun y => F (b y, c y)) x k (r + s) := by
  rw [db.difZ.symm.trans (((hb.pair (.const (c x))).comp h).difZ)]
  rw [dc.difZ.symm.trans ((((HasDifZ.const (b x)).pair hc).comp h).difZ)]
  rw [← h.difZ_dir_add]
  simpa only [Prod.mk_add_mk, zero_add, add_zero] using (hb.pair hc).comp h

end

variable {f g a b : A → A} {x k g' a' b' : A}

private theorem first_aux (hf : HolAt f (g x))
    (hg : HasDifZ g x k g') (ha : HasDifZ a x k a') :
    HasDifZ (fun y => difZ f (g y) (a y)) x k
      (second f (g x) g' (a x) + difZ f (g x) a') :=
  splitD hg ha (hf.holAt_difZ _) (hg.comp (hf.holAt_difZ_const _)) (ha.linear hf.difZLinear)

omit [ArcTheory] [Arcs A] [Cart A] in
private lemma it2 (f : A → A) (x : A) (v : Fin 2 → A) :
    iterZ 2 f x v = second f x (v 0) (v 1) := by
  simp only [iterZ_succ, iterZ_zero]
  rfl

private theorem second_hol {z : (A × A) × A} (hf : HolAt f z.1.1) :
    HolAt (fun p => second f p.1.1 p.1.2 p.2) z := by
  let G (p : (A × A) × A) := (p.1.1, ![p.1.2, p.2])
  have q : HolAt G z := by
    refine HolAt.id.fst.fst.pair (holAt_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact HolAt.id.fst.snd
    · exact HolAt.id.snd
  have := HolAt.comp (f := G) (hf.holAt_iterZ 2 _) q
  simp only [it2] at this
  exact this

private theorem second_aux (hf : HolAt f (g x))
    (hg : HasDifZ g x k g') (ha : HasDifZ a x k a') (hb : HasDifZ b x k b') :
    HasDifZ (fun y => second f (g y) (a y) (b y)) x k
      (third f (g x) g' (a x) (b x) +
        second f (g x) a' (b x) + second f (g x) (a x) b') := by
  refine splitD (hg.pair ha) hb (second_hol hf) ?_ ?_
  · exact first_aux (f := fun y => difZ f y (b x)) (g := g) (a := a)
      (hf.holAt_difZ_const (b x)) hg ha
  · change HasDifZ (fun y => second f (g x) (a x) (b y)) x k (second f (g x) (a x) b')
    simp only [second, hf.difZ_comm (a x)]
    exact hb.linear (hf.holAt_difZ_const (a x)).difZLinear

/-- Germ exterior after interior is identity. -/
private def Chart (f g : A → A) (x : A) :=
  HolAt g x ∧ HolAt f (g x) ∧ (fun y => f (g y)) =ᶠ[nhdsZ x] (fun y => y)

private theorem Chart.evt (h : Chart f g x) : ∀ᶠ y in nhdsZ x, Chart f g y := by
  filter_upwards [h.1.eventually, h.1.contAtZ.tendsto.eventually h.2.1.eventually,
    eventually_eventually_nhdsZ h.2.2] with y p q r
  exact ⟨p, q, r⟩

private theorem Chart.d1 (h : Chart f g x) (v : A) :
    difZ f (g x) (difZ g x v) = v := by
  rw [← h.2.1.difZ_comp h.1, difZ_congr h.2.2, difZ_id]

private theorem Chart.d2 (h : Chart f g x) (u v : A) :
    second f (g x) (difZ g x u) (difZ g x v) + difZ f (g x) (second g x u v) = 0 := by
  have e := first_aux (g := g) h.2.1 (h.1.hasDifZ u)
    ((h.1.holAt_difZ_const v).hasDifZ u)
  exact e.difZ.symm.trans ((difZ_congr (g := fun _ => v) (h.evt.mono fun _ t => t.d1 v) u).trans
    (difZ_const ..))

private theorem Chart.d3 (h : Chart f g x) (u v w : A) :
    third f (g x) (difZ g x u) (difZ g x v) (difZ g x w) +
    second f (g x) (second g x u v) (difZ g x w) +
    second f (g x) (difZ g x v) (second g x u w) +
    (second f (g x) (difZ g x u) (second g x v w) + difZ f (g x) (third g x u v w)) = 0 := by
  have hd (t) := h.1.holAt_difZ_const t
  have e := (second_aux h.2.1 (h.1.hasDifZ u) ((hd v).hasDifZ u) ((hd w).hasDifZ u)).add
    (first_aux h.2.1 (h.1.hasDifZ u) (((hd w).holAt_difZ_const v).hasDifZ u))
  exact e.difZ.symm.trans ((difZ_congr (h.evt.mono fun _ t => t.d2 v w) u).trans (difZ_const ..))

omit [ArcTheory] [Arcs A] [Cart A] in
private lemma it3 (f : A → A) (x : A) (v : Fin 3 → A) :
    iterZ 3 f x v = third f x (v 0) (v 1) (v 2) := by
  simp only [iterZ_succ, iterZ_zero]
  rfl

open ZoomCalc.BigZ
variable [GenericTheory]

private theorem rent {t r : K} {j : ℕ} (hp : 0 < r) (hf : HolAt f x)
    (h : ∀ v, size v ≤ 1 → size (iterZ j f x v) ≤ t)
    (v : Fin j → A) (hv : ∀ i, size (v i) ≤ r) :
    size (iterZ j f x v) ≤ r^j * t := by
  let w i := r⁻¹ • v i
  rw [show v = fun i => r • w i from funext fun i => (smul_inv_smul₀ hp.ne' (v i)).symm,
    hf.iterZ_dir_const_smul, size_smul, abs_of_pos (pow_pos hp j)]
  refine mul_le_mul_of_nonneg_left (h _ (size_pi_le zero_le_one (fun i => ?_))) (pow_pos hp _).le
  rw [show w i = r⁻¹ • v i from rfl, size_smul, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_one₀ hp]
  exact hv i

omit [ArcTheory] in
private theorem residual {u v w s z : A} {m : K}
    (hu : size u ≤ m) (hv : size v ≤ m) (hw : size w ≤ m) (hs : size s ≤ m)
    (e : u+v+w+(s+z)=0) : size z ≤ 4*m := by
  rw [← add_assoc] at e
  rw [← neg_eq_of_add_eq_zero_right e, size_neg]
  linarith only [hu, hv, hw, hs, size_add_le u v, size_add_le (u+v) w, size_add_le (u+v+w) s]

/-- Jet estimate for an inverse chart from a first order lower bound
and jets of the chart. -/
theorem rent_inverse {t : K} (ht : 4 ≤ t) (hg : HolAt g x) (hf : HolAt f (g x))
    (e : (fun y => f (g y)) =ᶠ[nhdsZ x] (fun y => y))
    (anti : ∀ v, size v ≤ t * size (difZ f (g x) v))
    (h : ∀ j ∈ Set.Icc 1 3, ∀ v, size v ≤ 1 → size (iterZ j f (g x) v) ≤ t) :
    ∀ j ∈ Set.Icc 1 3, ∀ v, size v ≤ 1 → size (iterZ j g x v) ≤ t^11 := by
  have c : Chart f g x := ⟨hg, hf, e⟩
  have o : 1 ≤ t := le_trans (by norm_num) ht
  have p := zero_lt_one.trans_le o
  have h2 {r : K} {a b : A} (pr : 0 < r) (ha : size a ≤ r) (hb : size b ≤ r) :
      size (second f (g x) a b) ≤ r^2 * t := by
    have l := rent pr hf (h 2 (by decide)) ![a, b] (by intro i; fin_cases i; exact ha; exact hb)
    rw [it2] at l
    exact l
  have d1 {u} (hu : size u ≤ 1) : size (difZ g x u) ≤ t := by
    refine (anti _).trans ?_
    rw [c.d1]
    exact mul_le_of_le_one_right p.le hu
  have d2 {u v} (hu : size u ≤ 1) (hv : size v ≤ 1) :
      size (second g x u v) ≤ t^4 := by
    refine (anti _).trans ?_
    rw [← neg_eq_of_add_eq_zero_right (c.d2 u v), size_neg]
    exact (mul_le_mul_of_nonneg_left (h2 p (d1 hu) (d1 hv)) p.le).trans_eq (by ring)
  rintro j ⟨hj, hi⟩ ds H
  have l i := (size_apply_le ds i).trans H
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · rw [iterZ_one]
    exact (d1 (l 0)).trans (le_self_pow₀ o (by decide))
  · rw [it2]
    exact (d2 (l 0) (l 1)).trans (pow_le_pow_right₀ o (by decide))
  · have r := pow_pos p 4
    have f4 i : size (difZ g x (ds i)) ≤ t^4 :=
      (d1 (l i)).trans (le_self_pow₀ o (by decide))
    rw [it3]
    suffices size (difZ f (g x) (third g x (ds 0) (ds 1) (ds 2))) ≤ 4*((t^4)^2*t) from
      (anti _).trans ((mul_le_mul_of_nonneg_left
        (this.trans (mul_le_mul_of_nonneg_right ht (by positivity))) p.le).trans_eq (by ring))
    apply residual _ (h2 r (d2 (l _) (l _)) (f4 _)) (h2 r (f4 _) (d2 (l _) (l _)))
      (h2 r (f4 _) (d2 (l _) (l _))) (c.d3 ..)
    have z := rent p hf (h 3 (by decide)) (fun i => difZ g x (ds i)) (fun i => d1 (l i))
    rw [it3] at z
    rw [← pow_mul]
    exact z.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o (by decide)) p.le)

end

/-! ## Reading the vane -/

section
open scoped KArith
open Plate (atTime_self atTime)

open Ultra ZoomCalc ZoomCalc.Cart
open Silo Stage RSky Stave Set Wind

variable [Request] [Design] [Forecast] [Block] [Tube]

section
variable [Zoom]

structure Bearings (w : ℝ) (i : Stick) (c : Coupon) (μ τ tax : K) : Prop extends
    Lantern.Focused i c.z c.dw, Spinning i c μ τ tax where
  glows : Lantern.Glows i c.z w
  hall : c.y.hall = c.z.hall
  scale : c.y.hall.d ∈ Ioc 0 1e-6
  m : c.z.hall.m = c.y.hall.d ^ s 800
  plate : i.plate = .eq

namespace Bearings
open scoped PairLift

variable {w : ℝ} {i : Stick} {c : Coupon} {μ τ tax : K} (h : Bearings w i c μ τ tax)
include h

local notation "b" => vane i c μ τ tax
local notation "f" => foot i c.z
local notation "d₀" => c.y.hall.d
local notation:max "M " v:max => Bulb.run (bulb i c.z false v)
local notation "B" => Bank i c.z

private lemma shape (v) : Plate.eq.Shape 1 (c.z.hall.d ^ s 280) (M v) := by
  rw [← h.plate]; exact h.glows.shape false v

private lemma start (v) {p} (hp : p ∈ Plate.eq.slab 0) (e : p 3 = 0) :
    M v p = p := by
  rw [h.glows.start (by rwa [h.plate]) e,
    h.plate, show Plate.eq.lat = 0 from rfl, map_zero, mul_zero, ← e, vec4_eta]

private lemma one : d₀ ≤ 1 := by karith [h.scale.2]

private lemma tiny {k : ℕ} (hk : 0 < k) : d₀ ^ k ≤ 1e-6 :=
  (pow_le_of_le_one h.scale.1.le h.one hk.ne').trans h.scale.2

private lemma fee : 300 ≤ (d₀ ^ s 719)⁻¹ := by
  rw [le_inv_comm₀ (by karith) (pow_pos h.scale.1 _)]
  exact (h.tiny (by price [])).trans (by karith)

private lemma bump : ((d₀ ^ s 719)⁻¹) ^ 11 ≤ (d₀ ^ s 720)⁻¹ := by
  rw [inv_pow, ← pow_mul]
  apply inv_anti₀
  · exact pow_pos h.scale.1 _
  exact pow_le_pow_of_le_one h.scale.1.le h.one (by price [])

omit h in
private lemma reduced {z : KV 4} (r : |z 2 - 0.24| ≤ d₀ ^ s 271)
    (y : |z 3| ≤ d₀ ^ s 271) : (b).Collar z :=
  ⟨r.trans (show _ ≤ 2*d₀ ^ s 271 by karith [abs_nonneg (z 2 - 0.24), r]),
   y.trans (show _ ≤ 2*d₀ ^ s 271 by karith [abs_nonneg (z 3), y])⟩

private lemma falling {v z} (e : B v z) :
    let m := d₀ ^ s 800
    |f v z 2 - z 2 - (0.26/0.75/2)*(z 3)^2| ≤
      1e-10*(z 3)^2 + (m*K.sqrt (K.sqrt m)) * |z 3| := by
  have k := h.drop v e.porch
  rw [h.m, e.run] at k
  exact k

omit h [Request] [Design] [Forecast] [Block] [Tube] in
private lemma fall_est {m a y : K} (hm : m ≤ 1) (hy : |y| ≤ 1)
    (hr : |a - (0.26/0.75/2)*y^2| ≤
      1e-10*y^2 + (m*K.sqrt (K.sqrt m)) * |y|) :
    |a| ≤ 10 * |y| := by
  have root {x : K} (hx : x ≤ 1) : K.sqrt x ≤ 1 := by
    simpa using K.sqrt_mono hx
  have z := mul_le_mul hm (root (root hm)) (K.sqrt_nonneg _) zero_le_one
  have v : y^2 ≤ |y| := by
    rw [← sq_abs]
    karith [hy * abs_nonneg y]
  apply abs_le.mpr
  constructor
  · karith [(abs_le.mp hr).1, z * abs_nonneg y, sq_nonneg y, abs_nonneg y]
  · karith [(abs_le.mp hr).2, z * abs_nonneg y, v, abs_nonneg y]

omit h in
private lemma inset {v z} (e : B v z) :
    f v z ∈ Plate.eq.slab 2e-6 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · pairlift [e.start]
  · pairlift [e.start]
  · rw [Plate.eq_start, map_zero]
    pairlift [e.aff]

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

private lemma small {v z} (e : B v z) : size ((b).offset v z) ≤ 10 * |z 3| := by
  have hr : |f v z 2 - z 2| ≤ 10 * |z 3| :=
    fall_est (pow_le_one₀ h.scale.1.le h.one)
      (e.lit.1.le.trans (by karith)) (h.falling e)
  have base : atTime (f v z) 0 ∈ Plate.eq.slab 0 := by
    refine ⟨e.slab.1, ?_⟩
    rw [Plate.eq_start, map_zero, show atTime _ 0 3 = 0 from rfl,
      add_zero, abs_zero]
    karith
  have p := axial_small (h.shape v) base (by rw [atTime_self]; exact e.slab)
    (h.start v base rfl) e.aff
  rw [atTime_self, e.run] at p
  apply BigZ.size_pi_le (by karith [abs_nonneg (z 3)])
  intro j
  rw [size_k]
  fin_cases j
  · exact p.1
  · exact p.2
  · exact hr

variable [ElemTheory]

private lemma track : LiftsOn (Function.uncurry (f)) {p | (b).Collar p.2} := by
  obtain ⟨m, model⟩ := (h.glows.wide false).lifts
  refine ⟨(fun p => Plate.eq.rootRaw 1 (fun q => m (p.1, q)) p.2), ?_⟩
  intro z hz Z read
  have lit := (h.bank z.1 z.2 hz).lit
  have porch : Plate.eq.porch 1 z.2 :=
    ⟨lit.1, Plate.slab_mono (by karith) lit.2⟩
  exact (h.shape z.1).root_reads porch Reads.one read.snd
    (fun _ _ _ r => model (mem_univ _) (read.fst.pair r))

private lemma hol {v z} (e : B v z) : HolAt (f v) z := by
  rw [← e.run]; exact (h.shape v).root_hol (inset e)

private lemma germ {v z} (e : B v z) :
    (fun y => M v (f v y)) =ᶠ[nhdsZ z] (fun y => y) := by
  rw [← e.run]; exact (h.shape v).root_square (inset e)

/-- Pull back velocities. -/
private lemma pull {v z} (e : B v z) (u : KV 4) :
    difZ (f v) z (difZ (M v) (f v z) u) = u := by
  have k := (h.shape v).root_inv (inset e) u
  rw [e.run] at k
  exact k

private lemma anti {v z} (e : B v z) (u) :
    size u ≤ 300 * size (difZ (M v) (f v z) u) := by
  have k := (h.shape v).root_diff_le (inset e) (difZ (M v) (f v z) u)
  rwa [(h.shape v).root_inv (inset e)] at k

private lemma launch_hol {v z} (e : B v z) : HolAt ((b).launch v) z :=
  holAt_pi_iff.mpr fun _ => (h.hol e).apply _

private lemma cost {v z} (e : B v z) :
    ∀ j ∈ Icc 1 3, ∀ y, size y ≤ 1 →
      size (iterZ j ((b).launch v) z y) ≤ (d₀ ^ s 720)⁻¹ := by
  have fg := h.hol e
  have inverse := rent_inverse (le_trans (by karith) h.fee) fg ((h.shape v).hol e.slab)
    (h.germ e)
    (fun u => (h.anti e u).trans (mul_le_mul_of_nonneg_right h.fee (size_nonneg _)))
    (fun j hj y hy => by rw [h.hall]; exact h.low _ _ hj e.porch y hy)
  intro j hj y hy
  apply BigZ.size_pi_le (inv_nonneg.mpr (pow_nonneg h.scale.1.le _))
  intro l
  rw [← (h.launch_hol e).iterZ_apply]
  change size (iterZ _ (fun p => f v p l.castSucc) _ _) ≤ _
  rw [fg.iterZ_apply]
  exact (BigZ.size_apply_le ..).trans ((inverse j hj y hy).trans h.bump)

private lemma rule : (b).Rule c.y.hall.s (fun v => Harbor.chart AxK.polar (c.z.nom v)) := by
  rw [h.hall]
  intro v z hr hy
  change |z 2 - 0.24| ≤ d₀ ^ s 271 at hr
  have e := h.bank v _ (reduced hr (by rw [hy, abs_zero]; exact pow_nonneg h.scale.1.le _))
  have mem : z ∈ Plate.eq.slab 0 := by
    constructor
    · have near := hr.trans (h.tiny (by price []))
      constructor
      · karith [(abs_le.mp near).1]
      · karith [(abs_le.mp near).2]
    · rw [Plate.eq_start, map_zero, hy, add_zero, abs_zero]; karith
  have eq := (h.shape v).inj e.slab mem (e.run.trans (h.start v mem hy).symm)
  rw [show Function.update z 2 (3 + c.z.hall.s * z 2) = physical c.z.hall.s z by
    funext j; fin_cases j <;> rfl]
  dsimp only
  intro u ha hb hc hd he
  obtain ⟨l, r⟩ := h.launch v (eq ▸ e.porch) hy u ha hb hc hd he
  have v0 := h.pull e (vec4 0 0 0 l)
  rw [eq, r] at v0
  funext j
  rw [← (h.launch_hol e).difZ_apply]
  change difZ (fun p => f v p j.castSucc) _ _ = 0
  rw [(h.hol e).difZ_apply, v0]
  fin_cases j <;> rfl

private lemma cycle {j k v z z'} (hj : IntK j) (hk : IntK k)
    (e : B v z) (e' : B v z')
    (eq : shift (j*τ) (k*(2*K.pi)) z = z') :
    (b).offset v z' = (b).offset v z := by
  subst z'
  have r := h.periods hj hk v _ e.slab
  rw [e.run] at r

  have t := (h.shape v).inj e'.slab (by exact ⟨e.slab.1, e.slab.2⟩) (e'.run.trans r.symm)
  funext l
  change f v _ l.castSucc - shift _ _ _ l.castSucc = f v z l.castSucc - z l.castSucc
  rw [t]
  fin_cases l
  · exact add_sub_add_right_eq_sub ..
  · exact add_sub_add_right_eq_sub ..
  · rfl

private lemma sway {v v' z t u} (dw : c.dw = 1)
    (e : B v z) (e' : B v' (shift t u z)) :
    Price (1.1 * s 800) (f v z 2 - f v' (shift t u z) 2) := by
  have r := h.drift dw v v' t u e.porch
  rw [e.run] at r
  have p : Price (1.1 * s 800) (shift t u (f v z) - f v' (shift t u z)) := by
    have mem : shift t u (f v z) ∈ Plate.eq.slab 0 := ⟨e.slab.1, e.slab.2⟩
    apply ((h.shape v').price mem e'.slab).mp
    rwa [e'.run]
  exact p.apply 2

private lemma quality : (b).Quality where
  surcharge_pos := h.pos
  surcharge_fee := h.exact_price
  lifts := LiftsOn.pi fun j => h.track.apply j.castSucc
  periods v z z' j k hz hr hy hj hk ht hu := by
    have e' : z' = shift (j*τ) (k*(2*K.pi)) z := by
      funext n
      fin_cases n
      · exact ht
      · exact hu
      · exact hr
      · exact hy
    subst z'
    exact h.cycle hj hk (h.bank v z hz) (h.bank _ _ hz) rfl
  small v z hz := h.small (h.bank v z hz)
  drop v z hz := h.falling (h.bank v z hz)
  wage := h.wage
  drift v v' z z' dw hz hr hy := by
    obtain ⟨t, u, e⟩ : ∃ t u, z' = shift t u z := by
      refine ⟨z' 0 - z 0, z' 1 - z 1, ?_⟩
      funext n
      fin_cases n
      · exact (add_sub_cancel _ _).symm
      · exact (add_sub_cancel _ _).symm
      · exact hr
      · exact hy
    subst z'
    exact h.sway dw (h.bank v z hz) (h.bank _ _ hz)
  low v z hr hy := h.cost (h.bank v z (reduced hr hy))

private lemma points : c.Points μ τ (b) :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.quality, h.rule⟩

end Bearings
end

variable [Grain] [Aperture] [Vista] [Bell] [Rider]
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

public theorem sextant : Sextant where
  points {_ _ _ _ p i g τ tax} hp plat hg u _ tests spin := by
    have hh : g.y.b.hall = g.z.b.hall := hg.y.hall.trans hg.z.hall.symm
    refine Bearings.points (w := Lantern.cost g.z) {
      toFocused := tests.focused hg.z plat (by
        unfold Lantern.sunny
        rw [← hh]
        exact u.sharp true) (by rw [← hh]; exact u.top true)
      glows := tests.glows hg.z
      toSpinning := spin
      hall := hh
      plate := plat
      scale := ?_
      m := ?_ }
    · change g.y.b.hall.d ∈ Ioc 0 1e-6
      rw [hg.y.hall]
      have cond := hp.conditions
      exact ⟨cond.coins.d.pos,
        (cond.d_le_eta.trans (cond.margin Calendar.today).eta_tiny).trans (by karith)⟩
    · change g.z.b.hall.m = g.y.b.hall.d ^ s 800
      rw [hh]
      have ed := hg.z.edition
      refine ed.link.m.eq (ed.link.d.pow _) (ed.arena.mono fun e => ?_)
      rw [e]
      exact Real.rpow_natCast ..

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Bridge.Salt.sextant

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Salt
