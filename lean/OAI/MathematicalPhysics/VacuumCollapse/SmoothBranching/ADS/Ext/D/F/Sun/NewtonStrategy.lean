module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Eclipse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism

/-!
# Optical iteration and surgery

Provides `Newton` and `Surgery`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

/-! # Paired Newton iteration

First comes the grading: packet closure via `Basket`. Next we
Taylorize `miss` with a covariant jet (`slip`), for exactly the
residual that will enter division. Estimates on discs ensure
`increment` (gain on the nonlinear remainder) and
`approx_price` (Taylor error is small enough for *all* steps). The
two solutions are advanced together so division data can vanish
identically on the tail.
-/

namespace Pass

/-! ## Schedule

`span` steps, Taylor jets through order `span - 1`. After i steps the
grade is bounded by `span^i` and the errors earn `i*raise` beyond risk.
-/

abbrev span (c : Chance) := c.m.v 241.15

theorem span_pos (c) : 1 ≤ span c := c.m.pos (by decide +kernel)

theorem cost {c i} (hi : i ≤ span c) : span c ^ i ≤ quota c :=
  calc
    _ ≤ span c ^ (span c + 2^4096) :=
      Nat.pow_le_pow_right (span_pos c) (hi.trans (Nat.le_add_right ..))
    _ ≤ Slot.step (span c) := (Slot.pow_step _).le
    _ ≤ _ := c.m.step (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem one_cost (c) : 1 ≤ quota c := c.m.pos (by decide +kernel)

theorem pace (c) : payday c + 10 * coreFee c ≤ span c * raise c ∧ 0 < payday c := by
  ezprice [c.y.pos]

/-! ## Graded packet calculus -/

variable {c : Chance} {b : Box} {f g : Film} {n m k : ℕ}

structure Owns (c : Chance) (b : Box) (n : ℕ) (f : Film) : Prop where
  basket : Basket c b
  le : n ≤ quota c
  has : b.has n f

namespace Owns

variable (h : Owns c b n f)
include h

theorem add (j : Owns c b n g) : Owns c b n (f+g) :=
  ⟨h.basket, h.le, h.basket.add h.le h.has j.has⟩

theorem mul (j : Owns c b m g) (e : n + m ≤ quota c) : Owns c b (n+m) (f*g) :=
  ⟨h.basket, e, h.basket.mul e h.has j.has⟩

theorem mono (d : n ≤ m) (e : m ≤ quota c) : Owns c b m f :=
  ⟨h.basket, e, h.basket.mono d e h.has⟩

theorem congr (e : ∀ τ, ∀ z ∈ ribbon c, f τ z = g τ z) : Owns c b n g :=
  ⟨h.basket, h.le, h.basket.congr h.le h.has e⟩

theorem dif (v) : Owns c b n (fun τ z => difZ (f τ) z v) :=
  ⟨h.basket, h.le, h.basket.dif h.le h.has v⟩

theorem iter (i : ℕ) (v : Fin i → Pt) :
    Owns c b n (fun τ z => iterZ i (f τ) z v) := by
  induction i with
  | zero => simp only [iterZ_zero]; exact h
  | succ i ih => simp only [iterZ_succ]; exact (ih _).dif _

theorem hol (τ) {z} (hz : z ∈ ribbon c) : Hol (f τ) (disc (baud c) z) :=
  h.basket.hol h.le h.has τ z hz

theorem atZ (τ) {z} (hz : z ∈ ribbon c) : HolAt (f τ) z := ⟨_, h.hol τ hz⟩

omit h in
theorem const (hb : Basket c b) (x : K) : Owns c b 0 (fun _ _ => x) :=
  ⟨hb, Nat.zero_le _, hb.const x⟩

theorem left_mul (j : Owns c b 0 g) : Owns c b n (g*f) := by
  simpa only [zero_add] using j.mul h (by simpa only [zero_add] using h.le)

theorem neg : Owns c b n (-f) :=
  (h.left_mul (const h.basket (-1))).congr (fun _ _ _ => neg_one_mul _)

theorem sub (j : Owns c b n g) : Owns c b n (f-g) := by
  rw [sub_eq_add_neg]; exact h.add j.neg

omit h
variable {ι : Type}

theorem sum (hb : Basket c b) (e : n ≤ quota c) {s : Finset ι} {u : Param → Pt → ι → K}
    (hu : ∀ i ∈ s, Owns c b n (fun τ z => u τ z i)) :
    Owns c b n (fun τ z => ∑ i ∈ s, u τ z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact (const hb _).mono (Nat.zero_le _) e
  | insert a s h ih =>
    simp only [Finset.sum_insert h]
    exact (hu _ (by simp)).add (ih fun i hi => hu _ (by simp [hi]))

theorem prod (hb : Basket c b) {s : Finset ι} {u : Param → Pt → ι → K}
    (hu : ∀ i, Owns c b n (fun τ z => u τ z i)) (e : s.card * n ≤ quota c) :
    Owns c b (s.card*n) (fun τ z => ∏ i ∈ s, u τ z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.card_empty, Finset.prod_empty, zero_mul]; exact const hb _
  | insert a s h ih =>
    rw [Finset.card_insert_of_notMem h, add_mul, one_mul, add_comm] at e ⊢
    simp only [Finset.prod_insert h]
    exact (hu _).mul (ih ((Nat.le_add_left ..).trans e)) e

end Owns

/-! ## Two displacements and Taylor packet -/

section
omit [Request] [Design] [Forecast]

def X (u : Pt → K) (z : Pt) : Pt := (0, Plate.dx u z)

def Y (u : Pt → K) (z : Pt) : Pt := (ktx 0 (Plate.dp u z), 0)

theorem src_eq (u z) : Plate.src u z = z + X u z := Prod.ext (add_zero _).symm rfl

theorem dst_eq (u z) : Plate.dst u z = z + Y u z := Prod.ext rfl (add_zero _).symm

def jet (k : ℕ) (u : Pt → K) (z v : Pt) : K :=
  ∑ i ∈ Finset.range k, (i.factorial : K)⁻¹ • iterZ i u z (fun _ => v)

end

/-- Mixed residual Taylorized. -/
def slip (c : Chance) (e s h : Film) : Film :=
  fun τ z => jet (span c) (h τ) z (X (s τ) z) + Plate.dt (s τ) z
    - jet (span c) (e τ) z (Y (s τ) z)

namespace Owns

theorem zero (hb : Basket c b) (e : n ≤ quota c) : Owns c b n 0 :=
  (const hb _).mono (Nat.zero_le _) e

theorem X_coord (hf : Owns c b n f) (i) :
    Owns c b n (fun τ z => Cart.coord (X (f τ) z) i) := by
  rcases i with i|⟨i, _⟩
  · exact zero hf.basket hf.le
  · exact hf.dif (Pi.single i.succ 1, 0)

theorem Y_coord (hf : Owns c b n f) (i) :
    Owns c b n (fun τ z => Cart.coord (Y (f τ) z) i) := by
  rcases i with ⟨i, _⟩|i
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact zero hf.basket hf.le
    · change Owns _ _ _ (fun τ z => ktx 0 (Plate.dp (f τ) z) j.succ)
      simp only [ktx_succ]
      exact hf.dif (0, Pi.single j 1)
  · exact zero hf.basket hf.le

variable [ArcTheory]

theorem take_jet (hf : Owns c b n f) (e : k*n ≤ quota c)
    {v : Param → Pt → Pt}
    (hv : ∀ i, Owns c b n (fun τ z => Cart.coord (v τ z) i)) :
    Owns c b (k*n) (fun τ z => jet k (f τ) z (v τ z)) := by
  classical
  let := Fintype.ofFinite (Cart.Index Pt)
  apply sum hf.basket e
  intro i hi
  simp only [smul_eq_mul]
  refine left_mul ?_ (const hf.basket _)
  have t : (Finset.univ : Finset (Fin i)).card * n + n ≤ k*n := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.succ_mul] using
      Nat.mul_le_mul_right n (Finset.mem_range.mp hi)
  refine congr ?_ (fun τ z hz => ((hf.atZ τ hz).iterZ_coord _).symm)
  apply sum hf.basket e
  intro j _
  exact ((prod hf.basket (fun a => hv (j a)) ((Nat.le_add_right ..).trans (t.trans e))).mul
    (hf.iter i _) (t.trans e)).mono t e

theorem residual {e s h} (he : Owns c b n e) (hs : Owns c b n s)
    (hh : Owns c b n h) (t : span c * n ≤ quota c) :
    Owns c b (span c * n) (slip c e s h) :=
  ((hh.take_jet t hs.X_coord).add ((hs.dif _).mono (Nat.le_mul_of_pos_left _ (span_pos c)) t)).sub
    (he.take_jet t hs.Y_coord)

end Owns

/-! ## Covariance on the band

(cf. Plate.Prism for the same derivative calculation on the slit).
-/

section
open Filter

omit [Request] [Design] [Forecast] in
theorem jet_eq {u v : Pt → K} {z q d e : Pt}
    (h : (fun t : K => u (z + t • d)) =ᶠ[nhdsZ 0] (fun t => v (q + t • e))) :
    jet k u z d = jet k v q e :=
  Finset.sum_congr rfl fun i _ => by simpa only [coeffZ_line] using coeffZ_congr h i

structure Shape (c : Chance) (f : Film) : Prop extends Pose c f where
  atZ (τ) {z} : z ∈ ribbon c → HolAt (f τ) z

namespace Shape

variable (hf : Shape c f) (hc : Clock c) (τ : Param) {z : Pt} (hz : z ∈ ribbon c)
include hc hz

theorem ribbon_near : ∀ᶠ y in nhdsZ z, y ∈ ribbon c :=
  hc.wide_ribbon.near hz

theorem ribbon_line (v) : ∀ᶠ t in nhdsZ (0 : K), z + t • v ∈ ribbon c :=
  (limZ_line z v (baud c + 1)).mono (fun _ h => hc.disc_ribbon hz (h.high (by linarith)))

include hf

section
variable (a : Sky)

local notation "α" => act a τ
local notation "θ" => a 1
local notation "R" => Plate.rigid (a 0) θ

theorem jet_rigid (v) : jet k (f τ) (R z) (Plate.rot θ v) = jet k (f α) z v := by
  apply jet_eq
  filter_upwards [ribbon_line hc hz v] with t ht
  rw [hf.yaw τ ht]
  change _ = f τ (R _)
  have d : ⇑(Plate.rotLin θ) = Plate.rot θ := rfl
  rw [Plate.rigid_eq, Plate.rigid_eq, ← d, map_add, map_smul, add_right_comm]

theorem rigid [ArcTheory] :
    Plate.dt (f τ) (R z) = Plate.dt (f α) z ∧
    X (f τ) (R z) = Plate.rot θ (X (f α) z) ∧
    Y (f τ) (R z) = Plate.rot θ (Y (f α) z) := by
  have hq : HolAt (f τ) (R z) := hf.atZ τ (hc.ribbon_yaw hz a)
  have h (b : K) (x p) := show difZ (f τ) (R z) (Plate.rot θ (ktx b x, p)) =
      difZ (f α) z (ktx b x, p) by
    rw [← ((Plate.hasDifZ_rigid (a 0) θ z _).comp hq).difZ]
    exact difZ_congr ((ribbon_near hc hz).mono (fun _ hy => (hf.yaw τ hy a).symm)) _
  simp only [Plate.dif_eq_dot hq, Plate.dif_eq_dot (hf.atZ α hz), Plate.rot, Plate.rot_time,
    Plate.ksp_rot, ktx_zero, ksp_ktx, Plate.dot_rot3] at h
  have key {x y} (he : Plate.rot3 (-θ) x = y) : x = Plate.rot3 θ y := by
    rw [← he, ← Plate.rot3_add, add_neg_cancel, Plate.rot3_zero]
  simp only [X, Y, Plate.rot, Plate.rot_ktx]
  refine ⟨?_, Prod.ext (map_zero (Plate.rot4Lin θ)).symm (key ?_),
    Prod.ext (congrArg (ktx 0) (key ?_)) (map_zero (Plate.rot3Lin θ)).symm⟩
  · simpa using h 1 0 0
  · funext i; simpa using h 0 (Pi.single i 1) 0
  · funext i; simpa using h 0 0 (Pi.single i 1)

end

variable [ArcTheory] {a : K} (ha : 0 < a) (ea : ExactPrice 0 a)
include ha ea
local notation "Z" => Plate.zoom a

theorem jet_zoom (v) : jet k (f τ) (Z z) (Z v) = a * jet k (f τ) z v := by
  calc
    _ = jet k (fun y => a • f τ y) z v := by
      apply jet_eq
      filter_upwards [ribbon_line hc hz v] with t ht
      rw [smul_eq_mul, ← hf.conic τ ht ha ea]
      simp only [Plate.zoom, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.mk_add_mk, Prod.smul_mk, smul_add, smul_comm a t]
    _ = _ := by
      rw [jet, jet, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [(hf.atZ τ hz).iterZ_const_smul, smul_comm, smul_eq_mul]

theorem zoom :
    Plate.dt (f τ) (Z z) = a * Plate.dt (f τ) z ∧
    X (f τ) (Z z) = Z (X (f τ) z) ∧
    Y (f τ) (Z z) = Z (Y (f τ) z) := by
  have hq := hf.atZ τ (ribbon_zoom hz ea)
  have e : (fun y => f τ (Z y)) =ᶠ[nhdsZ z] (fun y => a • f τ y) :=
    (ribbon_near hc hz).mono (fun _ hy => hf.conic τ hy ha ea)
  have h (v) : difZ (f τ) (Z z) (Z v) = a • difZ (f τ) z v := by
    rw [← ((Plate.hasDifZ_zoom a z v).comp hq).difZ, difZ_congr e, (hf.atZ τ hz).difZ_const_smul]
  refine ⟨?_, Prod.ext rfl (funext fun i => ?_),
    Prod.ext (congrArg (ktx 0) (funext fun i => ?_)) (smul_zero a).symm⟩
  · simpa only [Plate.dt, Plate.zoom, smul_zero, smul_eq_mul] using h (Pi.single 0 1, 0)
  · simpa only [X, Plate.dx, Plate.zoom, smul_zero, Pi.smul_apply] using h (Pi.single i.succ 1, 0)
  · apply mul_left_cancel₀ ha.ne'
    rw [Plate.dp, Plate.dp, ← smul_eq_mul, ← smul_eq_mul]
    rw [← hq.difZ_dir_smul, ← h]
    exact congrArg _ (Prod.ext (smul_zero _) rfl)

end Shape

theorem pose_slip [ArcTheory] (hc : Clock c) {e s h} (he : Shape c e)
    (hs : Shape c s) (hh : Shape c h) : Pose c (slip c e s h) where
  conic τ _ hz _ ha ea := by
    obtain ⟨dt, dx, dy⟩ := hs.zoom hc τ hz ha ea
    rw [slip, slip, dt, dx, dy, he.jet_zoom hc τ hz ha ea, hh.jet_zoom hc τ hz ha ea,
      mul_sub, mul_add]
  yaw τ z hz a := by
    change _ = slip _ _ _ _ _ (Plate.rigid _ _ z)
    obtain ⟨dt, dx, dy⟩ := hs.rigid hc τ hz a
    rw [slip, slip, dt, dx, dy, he.jet_rigid hc τ hz a, hh.jet_rigid hc τ hz a]

theorem slip_congr {e s s' h h' : Film} {τ : Param} {z : Pt}
    (hs : s τ =ᶠ[nhdsZ z] s' τ) (hh : h τ =ᶠ[nhdsZ z] h' τ) :
    slip c e s h τ z = slip c e s' h' τ z := by
  unfold slip Plate.dt X Y Plate.dx Plate.dp jet
  simp only [difZ_congr hs, iterZ_congr hh]

end

/-! ## Valuation estimates on one disc -/

section
omit [Request] [Design] [Forecast]

/-- Local holomorphy and earning. -/
structure Net (w : ℝ) (z : Pt) (p : ℝ) (u : Pt → K) : Prop where
  hol : Hol u (disc w z)
  price : ∀ y ∈ disc w z, Price p (u y)

variable {w r p q : ℝ} {z : Pt} {u v : Pt → K}

namespace Net

theorem center (h : Net w z p u) {x} (hx : x ∈ disc w z) : Net w x p u :=
  ⟨h.hol.center hx, fun _ hy => h.price _ (disc_subset hx hy)⟩

theorem mono (h : Net w z p u) (s : q ≤ p) : Net w z q u :=
  ⟨h.hol, fun _ hy => (h.price _ hy).mono s⟩

theorem add (h : Net w z p u) (j : Net w z p v) : Net w z p (u+v) :=
  ⟨h.hol.add j.hol, fun _ hy => (h.price _ hy).add (j.price _ hy)⟩

theorem atZ (h : Net w z p u) : HolAt u z := ⟨_, h.hol⟩

theorem axis {n : ℕ} (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
  intro j
  by_cases e : j = i
  · subst j; rw [Pi.single_eq_same]; exact Price.one
  · rw [Pi.single_eq_of_ne e]; exact Price.zero

variable [ArcTheory] (h : Net w z p u)
include h

theorem dif {x} (hx : Price 0 x) : Price (p-w) (difZ u z x) := by
  simpa only [add_zero] using h.hol.price_difZ_disc h.price mem_disc_self hx

theorem dt : Price (p-w) (Plate.dt u z) := h.dif (.pair (axis _) .zero)

theorem x : Price (p-w) (X u z) := .pair .zero (fun _ => h.dif (.pair (axis _) .zero))

theorem y : Price (p-w) (Y u z) := .pair (.ktx .zero (fun _ => h.dif (.pair .zero (axis _)))) .zero

theorem src (s : 2*w < p) : Plate.src u z ∈ disc w z := by
  rw [src_eq, mem_disc, add_sub_cancel_left]
  exact h.x.high (by linarith only [s])

theorem dst (s : 2*w < p) : Plate.dst u z ∈ disc w z := by
  rw [dst_eq, mem_disc, add_sub_cancel_left]
  exact h.y.high (by linarith only [s])

theorem lip {x y} (hx : x ∈ disc w z) (hy : y ∈ disc w z) (d : Price q (x-y)) :
    Price (p+q-w) (u x - u y) :=
  h.hol.price_sub_disc h.price hx hy d

omit h [ArcTheory] in
theorem shift {d : Pt} (hd : Price q d) (hq : w < q) : z+d ∈ disc w z := by
  rw [mem_disc, add_sub_cancel_left]; exact hd.high hq

theorem lip_add {d} (hd : Price q d) (hq : w < q) : Price (p+q-w) (u (z+d) - u z) :=
  h.lip (shift hd hq) mem_disc_self (by rwa [add_sub_cancel_left])

theorem taylor {d} (hd : Price q d) (hq : w < q) :
    Price (p+k*(q-w)) (u (z+d) - jet k u z d) := by
  simpa only [jet, add_sub_cancel_left] using
    h.hol.price_taylor_disc h.price (shift hd hq)
      (q := q) (by rwa [add_sub_cancel_left]) k

omit h in
theorem secant (hw : 0 ≤ w) (hr : 2*w < r) (hp : r ≤ p)
    (h : Net w z 0 u) (j : Net w z r v)
    {d e} (hd : Price (r-w) d) (he : Price (p-w) e) :
    Price (p+r-4*w) ((u+v) (z+(d+e)) - (u+v) (z+d) - difZ u z e) := by
  have b : r-w ≤ p-w := sub_le_sub_right hp _
  have g : w < r-w := by linarith only [hr]
  have h₀ := shift (z := z) hd g
  have h₁ := shift (z := z) (hd.add (he.mono b)) g
  have eq : z+(d+e)-(z+d) = e := by abel
  have de := eq.symm ▸ he
  have a := h.hol.price_secant_disc h.price h₀ h₁ b (by rwa [add_sub_cancel_left]) de
  rw [eq] at a
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_sub_right_comm _ _ (difZ u z e)]
  refine Price.add (a.mono ?_) ((j.lip h₁ h₀ de).mono ?_) <;> linarith only [hw]

end Net

variable [ArcTheory]

theorem shift_add (h : HolAt u z) (j : HolAt v z) :
    X (u+v) z = X u z + X v z ∧ Y (u+v) z = Y u z + Y v z ∧
    Plate.dt (u+v) z = Plate.dt u z + Plate.dt v z := by
  have e : Plate.dp (u+v) z = Plate.dp u z + Plate.dp v z := funext fun _ => h.difZ_add j _
  rw [Y, Y, Y, e]
  refine ⟨Prod.ext (add_zero _).symm (funext fun _ => h.difZ_add j _),
    Prod.ext ?_ (add_zero _).symm, h.difZ_add j _⟩
  funext i
  cases i using Fin.cases <;> simp

theorem drift (h : HolAt u z) (j : HolAt v z) :
    Plate.drift u v z = difZ u z (X v z) + Plate.dt v z - difZ u z (Y v z) := by
  change difZ v z (ktx 1 (Plate.dp u z), -Plate.dx u z) = _
  rw [X, Y, Plate.dif_eq_dot j, Plate.dif_eq_dot h, Plate.dif_eq_dot h]
  simp
  rw [dotProduct_comm (Plate.dp v z), dotProduct_comm (Plate.dp u z)]
  ring

end

theorem stir_zero (c : Chance) : stir c 0 = 0 := by
  funext τ z
  exact difZ_const _ _ _

/-! ## Asset operations -/

variable {t : ℝ}

/-- Also records the grade is legal. -/
structure Credit (c : Chance) (b : Box) (n : ℕ) (t : ℝ) (f : Film) : Prop where
  owns : Owns c b n f
  pose : Pose c f
  bid : Bid c t f

abbrev tab (c : Chance) := paper c (spliceTail c)

namespace Credit
variable (h : Credit c b n t f)
include h

theorem asset : Asset c b n t f := ⟨h.owns.has, h.pose, h.bid⟩

theorem mono {u} (e : u ≤ t) : Credit c b n u f := ⟨h.owns, h.pose, h.bid.mono e⟩

theorem promote (d : n ≤ m) (e : m ≤ quota c) : Credit c b m t f :=
  ⟨h.owns.mono d e, h.pose, h.bid⟩

theorem add (j : Credit c b n t g) : Credit c b n t (f+g) :=
  ⟨h.owns.add j.owns, h.pose.add j.pose, h.bid.add j.bid⟩

theorem sub (j : Credit c b n t g) : Credit c b n t (f-g) :=
  ⟨h.owns.sub j.owns, h.pose.sub j.pose, h.bid.sub j.bid⟩

theorem mul [ElemTheory] (hc : Clock c) : Credit c b n t (tab c * f) :=
  ⟨h.owns.left_mul ⟨h.owns.basket, Nat.zero_le _, h.owns.basket.paper⟩, h.pose.paper_mul hc _,
    h.bid.paper_mul (splice_profile c)⟩

theorem shape : Shape c f := ⟨h.pose, h.owns.atZ⟩

theorem net (hc : Clock c) (τ) {z} (hz : z ∈ ribbon c) :
    Net (baud c) z (risk c (depth c z.1) + t) (f τ) :=
  ⟨h.owns.hol τ hz, fun _ hv => h.bid.move hc hz τ hv⟩

omit h

theorem zero (hb : Basket c b) (e : n ≤ quota c) : Credit c b n t 0 :=
  ⟨.zero hb e, .zero, .zero⟩

include h in
theorem neg : Credit c b n t (-f) := by
  rw [← zero_sub]
  exact (zero h.owns.basket h.owns.le).sub h

theorem of_asset (hb : Basket c b) (e : n ≤ quota c) (a : Asset c b n t f) :
    Credit c b n t f :=
  ⟨⟨hb, e, a.has⟩, a.pose, a.bid⟩

end Credit

theorem pilot_owns (hb : Basket c b) (e : n ≤ quota c) : Owns c b n (pilotFilm c) :=
  Owns.mono ⟨hb, Nat.zero_le _, hb.pilot⟩ (Nat.zero_le n) e

variable [ArcTheory] [Silo.Warden.LowTheory]

theorem pilot_net (hc : Clock c) (hb : Basket c b) (τ) {z} (hz : z ∈ ribbon c) :
    Net (baud c) z 0 (pilotFilm c τ) :=
  ⟨(pilot_owns hb (Nat.zero_le _)).hol τ hz, fun _ hy => hc.pilot_paid τ _ (hc.disc_ribbon hz hy)⟩

/-! ## Improving the two true residuals -/

def err (c : Chance) (e s h : Film) := miss (pilotFilm c+e) s (pilotFilm c+h)
def poly (c : Chance) (e s h : Film) := slip c (pilotFilm c+e) s (pilotFilm c+h)

variable {e s h u v : Film}

theorem base_err (hc : Clock c) (E : Credit c b n (seedBonus c) e)
    (S : Credit c b n (seedBonus c) s) :
    Bid c 0 (err c e s 0) := by
  intro τ z hz
  have P := pilot_net hc E.owns.basket τ hz
  have S' := S.net hc τ hz
  have r := range_risk c (depth c z.1)
  have gain : baud c < risk c (depth c z.1) + seedBonus c - baud c := by price [r, clock_ranks c]
  rw [err, add_zero (pilotFilm c), miss, Pi.add_apply, Pi.add_apply, ← sub_sub]
  refine Price.sub ?_ (((E.net hc τ hz).price _ (S'.dst (by linarith only [gain]))).mono ?_)
  · rw [src_eq, dst_eq, add_sub_right_comm _ _ (pilotFilm c τ _)]
    refine Price.add (Price.sub_trans (b := pilotFilm c τ z) ?_ ?_) (S'.dt.mono ?_)
    · exact (P.lip_add S'.x gain).mono (by price [clock_ranks c])
    · exact (P.lip_add S'.y gain).sub_symm.mono (by price [clock_ranks c])
    · price [clock_ranks c]
  · price [clock_ranks c]

/-- Error changes to leading order by the energy correction plus
pilot drift of the generator correction. Disc cost is negligible
compared to the gain on every bilinear product with a correction. -/
theorem increment (hc : Clock c)
    (E : Credit c b n 0 e) (S : Credit c b n 0 s) (H : Credit c b n 0 h)
    (ht : 0 ≤ t) (U : Credit c b m t u) (V : Credit c b m t v) :
    Bid c (t+raise c) (err c e (s+u) (h+v) - err c e s h - (v + stir c u)) := by
  intro τ z hz
  have P := pilot_net hc E.owns.basket τ hz
  have S' := S.net hc τ hz
  have U' := U.net hc τ hz
  have w : 0 ≤ baud c := by price [clock_ranks c]
  have r := range_risk c (depth c z.1)
  have hr : 2 * baud c < risk c (depth c z.1) + 0 := by price [r, clock_ranks c]
  have hp := add_le_add_right ht (risk c (depth c z.1))
  have x := P.secant w hr hp (H.net hc τ hz) S'.x U'.x
  have y := P.secant w hr hp (E.net hc τ hz) S'.y U'.y
  have z' := (V.net hc τ hz).lip_add (S'.x.add ((U'.mono hp).x)) (by linarith only [hr])
  obtain ⟨a, d, t'⟩ := shift_add S'.atZ U'.atZ
  have D : stir c u τ z = difZ (pilotFilm c τ) z (X (u τ) z) + Plate.dt (u τ) z
      - difZ (pilotFilm c τ) z (Y (u τ) z) := drift P.atZ U'.atZ
  simp only [err, miss, Pi.sub_apply, Pi.add_apply, D, src_eq, dst_eq, a, d, t']
  simp only [Pi.add_apply] at x y
  convert (((x.sub y).add (z'.mono (by linarith only [w]))).mono
    (show risk c (depth c z.1) + (t+raise c) ≤ _ by price [r, clock_ranks c])) using 1
  abel

theorem approx_price (hc : Clock c)
    (E : Credit c b n 0 e) (S : Credit c b n 0 s) (H : Credit c b n 0 h) :
    Bid c (span c * raise c) (err c e s h - poly c e s h) := by
  intro τ z hz
  have P := pilot_net hc E.owns.basket τ hz
  have S' := S.net hc τ hz
  have r := range_risk c (depth c z.1)
  have h₁ : 0 ≤ risk c (depth c z.1) + 0 := by price [r, clock_ranks c]
  have h₂ : baud c < risk c (depth c z.1) + 0 - baud c := by price [r, clock_ranks c]
  have x := (P.add ((H.net hc τ hz).mono h₁)).taylor (k := span c) S'.x h₂
  have y := (P.add ((E.net hc τ hz).mono h₁)).taylor (k := span c) S'.y h₂
  rw [Pi.sub_apply, Pi.sub_apply, err, miss, poly, slip, sub_sub_sub_comm,
    add_sub_add_right_eq_sub, src_eq, dst_eq]
  refine (x.sub y).mono ?_
  have t := mul_le_mul_of_nonneg_left
    (show 2*raise c ≤ risk c (depth c z.1) + 0 - baud c - baud c by price [r, clock_ranks c])
    (show (0:ℝ) ≤ span c by positivity)
  price [r, t, pace c, clock_ranks c]

theorem approx_credit (hc : Clock c)
    (E : Credit c b n 0 e) (S : Credit c b n 0 s) (H : Credit c b n 0 h)
    (le : span c * n ≤ quota c) (ht : t ≤ span c * raise c) (old : Bid c t (err c e s h)) :
    Credit c b (span c * n) t (poly c e s h) := by
  have p := pilot_owns E.owns.basket E.owns.le
  refine ⟨(p.add E.owns).residual S.owns (p.add H.owns) le,
    pose_slip hc ⟨hc.pilot_pose.add E.pose, (p.add E.owns).atZ⟩ S.shape
      ⟨hc.pilot_pose.add H.pose, (p.add H.owns).atZ⟩, ?_⟩
  simpa only [sub_sub_cancel] using old.sub ((approx_price hc E S H).mono ht)

theorem better (hc : Clock c)
    (E : Credit c b n 0 e) (S : Credit c b n 0 s) (H : Credit c b n 0 h)
    (U : Credit c b m t u) (V : Credit c b m t v)
    (ht : 0 ≤ t) (ht' : t+raise c ≤ span c * raise c)
    (ok : Bid c (t+raise c) (0 - poly c e s h - (v + stir c u))) :
    Bid c (t+raise c) (err c e (s+u) (h+v)) := by
  convert ((increment hc E S H ht U V).add ((approx_price hc E S H).mono ht')).sub ok using 1
  abel

/-! ## Paired iteration -/

omit [ArcTheory] [Silo.Warden.LowTheory] in
theorem tail_cancel (hc : Clock c) {g o d} (tg : TipZero c g) (to_ : TipZero c o)
    (td : TipZero c d) :
    TipZero c (tab c * poly c e s h - poly c e (s+d) (tab c * h + g + o)) := by
  intro τ z hz t
  simp only [Pi.sub_apply, Pi.mul_apply, tab, paper, t.splice, one_mul]
  apply sub_eq_zero.mpr
  apply slip_congr
  · filter_upwards [NearZ.disc (baud c) z] with y hy
    rw [Pi.add_apply, Pi.add_apply, td _ _ (hc.disc_ribbon hz hy) ((hc.step_baud' hz hy).tail t), add_zero]
  · filter_upwards [NearZ.disc (baud c) z] with y hy
    have hy' := hc.disc_ribbon hz hy
    have ty := (hc.step_baud' hz hy).tail t
    simp only [Pi.add_apply, Pi.mul_apply, tg _ _ hy' ty, to_ _ _ hy' ty,
      paper, ty.splice, one_mul, add_zero]

/-- State at a given cost and error threshold. -/
structure State (c : Chance) (b : Box) (n : ℕ) (t : ℝ) (e s h g o d : Film) : Prop where
  H : Credit c b n 0 h
  G : Credit c b n 0 g
  O : Credit c b n 0 o
  Δ : Credit c b n 0 d
  tg : TipZero c g
  tor : TipZero c o
  td : TipZero c d
  keep : b.retains g
  off : Off c o
  hush : DarkZero c d
  reference : Bid c t (err c e s h)
  both : Bid c t (err c e (s+d) (tab c * h + g + o))

omit [ArcTheory] [Silo.Warden.LowTheory] in
theorem tip_add (a : TipZero c f) (d : TipZero c g) : TipZero c (f+g) :=
  fun τ z hz t => by rw [Pi.add_apply, Pi.add_apply, a τ z hz t, d τ z hz t, add_zero]

variable [ElemTheory]

theorem next (hc : Clock c) (split : Divide c b)
    (E : Credit c b n 0 e) (S : Credit c b n 0 s)
    (le : span c * n ≤ quota c) (t₀ : 0 ≤ t) (t₁ : t + raise c ≤ span c * raise c)
    {o d} (a : State c b n t e s h g o d) :
    ∃ h' g' o' d', State c b (span c*n) (t+raise c) e s h' g' o' d' := by
  have hb := E.owns.basket
  have D₁ := S.add a.Δ
  have H₁ := ((a.H.mul hc).add a.G).add a.O
  have t' : t ≤ span c * raise c := by price [t₁, clock_ranks c]
  have A := approx_credit hc E S a.H le t' a.reference
  have B := approx_credit hc E D₁ H₁ le t' a.both
  obtain ⟨g', o', d', gt, ot, dt, tg, to_, td, kg, oo, hd, bonus⟩ :=
    split le ((A.mul hc).sub B).asset (tail_cancel hc a.tg a.tor a.td)
  have G := Credit.of_asset hb le gt
  have O := Credit.of_asset hb le ot
  have D := Credit.of_asset hb le dt
  have ln := Nat.le_mul_of_pos_left n (span_pos c)
  refine ⟨h + -(poly c e s h), g + g', o + o', d + d', {
    H := (a.H.promote ln le).add (A.neg.mono t₀)
    G := (a.G.promote ln le).add (G.mono t₀)
    O := (a.O.promote ln le).add (O.mono t₀)
    Δ := (a.Δ.promote ln le).add (D.mono t₀)
    tg := tip_add a.tg tg
    tor := tip_add a.tor to_
    td := tip_add a.td td
    keep := hb.keeps_add a.keep kg
    off := fun τ z hz p => by simp only [Pi.add_apply, a.off τ z hz p, oo τ z hz p, add_zero]
    hush := fun τ z hz p => by simp only [Pi.add_apply, a.hush τ z hz p, hd τ z hz p, add_zero]
    reference := ?_
    both := ?_ }⟩
  · simpa only [add_zero] using better hc E S a.H (.zero hb le) A.neg t₀ t₁
      (by rw [stir_zero, add_zero, zero_sub, sub_self]; exact Bid.zero)
  · rw [← add_assoc s, mul_add, add_add_add_comm _ _ g, add_add_add_comm _ _ o]
    apply better hc E D₁ H₁ D (((A.neg.mul hc).add G).add O) t₀ t₁
    rw [mul_neg]
    convert bonus using 1
    abel

theorem finish (hc : Clock c) (hb : Basket c b) (split : Divide c b)
    (he : Asset c b 1 (seedBonus c) e) (hs : Asset c b 1 (seedBonus c) s) :
    Solved c b e s := by
  have E := Credit.of_asset hb (one_cost c) he
  have S := Credit.of_asset hb (one_cost c) hs
  have p : 0 ≤ raise c := by price [clock_ranks c]
  have run (i : ℕ) (hi : i ≤ span c) :
      ∃ h g o d, State c b (span c ^ i) (i * raise c) e s h g o d := by
    induction i with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      have z : Credit c b 1 0 0 := .zero hb (one_cost c)
      have t : TipZero c 0 := fun _ _ _ _ => rfl
      have a := base_err hc E S
      exact ⟨_, _, _, _, z, z, z, z, t, t, t, hb.keeps_zero, fun _ _ _ _ => rfl,
        fun _ _ _ _ => rfl, a, by simpa only [add_zero, mul_zero] using a⟩
    | succ i ih =>
      have j := Nat.le_of_succ_le hi
      obtain ⟨h, g, o, d, a⟩ := ih j
      have pn : 1 ≤ span c ^ i := Nat.one_le_pow _ _ (span_pos c)
      have fee : 0 ≤ seedBonus c := by price [clock_ranks c]
      rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
      refine next hc split ((E.mono fee).promote pn (cost j)) ((S.mono fee).promote pn (cost j))
        (by rw [← pow_succ']; exact cost hi) (by positivity) ?_ a
      simpa only [Nat.cast_succ, add_mul, one_mul] using
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p
  obtain ⟨h, g, o, d, a⟩ := run (span c) le_rfl
  have le := cost (c := c) le_rfl
  have pay {f} (hf : Bid c (span c * raise c) f) : Paid c (payday c) f :=
    fun τ z hz => (hf.paid τ z hz).mono (by price [pace c, clock_ranks c])
  refine ⟨h, g, o, d, (a.H.promote le le_rfl).asset, (a.G.promote le le_rfl).asset,
    (a.O.promote le le_rfl).asset, (a.Δ.promote le le_rfl).asset, a.tg, a.tor, a.td, a.keep, a.off,
    a.hush, pay a.reference, ?_⟩
  rw [add_assoc (pilotFilm c), add_assoc (pilotFilm c)]
  exact pay a.both

end Pass

omit [Zoom] in
public theorem newtonTheorem [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory] : Newton where
  solve hc _ hb split _ _ e s := Pass.finish hc hb split e s

/-! # Surgery of optical plates

We sew through the splice region by a two-way estimate for
mixed-coordinate mismatch: we don't need a second edit of the
energy at the seam. First define the edit and verify regularity and
symmetry (`Stock.q` through `center`); then cone stability
and depth overlap on the disc of a `Lamp`. The two-way
`transfer` is applied backwards at the prior plate, then forwards
at the edited one.
-/

namespace Setting
open Pass

variable {r : Pict.House} (v : Setting r)
local notation "c" => r.c
local notation "w₀" => baud c
local notation "x" => depth c
include v

theorem dial : r.z.dial = r.c.d :=
  congrArg Dial.atPrices (Slip.dialPrices_step r.y r.z v.lawful.age_ne
    v.lawful.old_page v.lawful.old v.lawful.fee)

theorem width_eq : r.width 75 = w₀ := by rw [Purse.width, v.lawful.fee]

omit v in
theorem pos : 0 ≤ w₀ := by price [clock_ranks c]

theorem fees :
    4 * w₀ < r.stipend 0.47 ∧ r.stipend 0.47 ≤ 0.098 * coreFee c := by
  unfold Purse.stipend
  rw [v.lawful.fee]
  change _ < r.c.f * 0.06 * r.c.m.K * _ ∧ r.c.f * 0.06 * r.c.m.K * _ ≤ _
  price [clock_ranks c]

theorem tier {X} :
    r.tier 0.47 X + 4*w₀ ≤ r.tier 0.65 X ∧ r.tier 0.65 X ≤ payday c := by
  constructor
  · rw [← v.width_eq]
    have k : 100 * r.width 75 ≤ r.z.year.p 0 := by ezprice [r.z.pos]
    unfold Purse.tier; split <;> linarith only [k, r.p_le_P, r.p_pos]
  · apply (r.tier_le (by norm_num) (by norm_num) _).trans
    apply le_trans (b := r.z.x * r.z.page.v 240.5)
    · change (8+2*0.65) * (r.z.x * r.z.page.ratio * r.z.page.v 234.5 * (10^32)^31 * 10^15) ≤ _
      ezprice [r.z.pos]
    · change _ ≤ r.c.f * r.y.page.v 241.10
      rw [← v.lawful.fee]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <|
        (v.lawful.page.small _).trans <| by ezprice []) r.z.pos.le

/-! ## Depth switches -/

variable {z : Pt}

theorem depthLift (U : Set Pt) : LiftsOn (fun z => x z.1) U :=
  v.depth_lifts.comp LiftsOn.id.fst (fun _ _ => trivial)

variable (r) in
structure Switch (f : K → K) : Prop where
  price (u) : Price 0 (f u)
  lifts : Lifts f
  hol (z : Pt) : Hol (fun y => f (x y.1)) (disc w₀ z)

theorem switch [ElemTheory] {a b : K} (ab : a < b)
    (p : Price (rear c) a) (q : Price (rear c) b) (l : Low (lip c) (b-a)) :
    Switch r (Frame.switch a b) := by
  have u := Frame.switch_uniform l
  refine ⟨fun _ => Price.smoothTransition _, u.lifts, fun z => ?_⟩
  have d {y} (t : y ∈ disc w₀ z) : High (lip c) (x y.1 - x z.1) :=
    (v.yard.level_high (high_prod_iff.mp t).1).mono (by price [clock_ranks c])
  by_cases e : High (11*g c) (x z.1)
  · apply (u.hol (x z.1)).comp _ (fun _ => d)
    have h := v.yard.pitch_reg.hol _ (v.yard.tube (v.yard.turf_of_level e))
    apply ((Hol.const _).mul (h.sub (.const _))).comp Hol.id.fst
    exact fun _ t => High.mono (high_prod_iff.mp t).1 (by price [clock_ranks c])
  have j : Low (11*g c) (x z.1) := e
  rcases lt_or_gt_of_ne j.ne_zero with s|s
  · refine (Hol.const 0).congr fun y t => (Profile.switch_zero ab ?_).symm
    zprice +sign [s, j, p, d t, clock_ranks c]
  · refine (Hol.const 1).congr fun y t => (Profile.switch_one ab ?_).symm
    zprice +sign [s, j, q, d t, clock_ranks c]

omit v
local notation "R" => brim c
local notation "L" => r.c.d.a
local notation "ρ" => spliceTail c
variable (r) in
def turnOn := Frame.switch (2.3*L) (2.6*L)
variable (r) in
def reset := Frame.switch (-5*R) (-4*R)
local notation "A" => turnOn r
local notation "B" => reset r

theorem on_lt : 2.3*L < 2.6*L := by linarith only [r.c.a_pos]
theorem reset_lt : -5*R < -4*R := by linarith only [brim_pos c]

include v
theorem on_good [ElemTheory] : Switch r A := by
  apply v.switch on_lt
  · zprice [r.c.a_exact, clock_ranks c]
  · zprice [r.c.a_exact, clock_ranks c]
  · rw [show 2.6*L - _ = 0.3*L by ring]
    zprice [r.c.a_exact]

theorem reset_good [ElemTheory] : Switch r B := by
  apply v.switch reset_lt
  · zprice [brim_exact c]
  · zprice [brim_exact c]
  · rw [show -4*R - _ = R by ring]
    zprice [brim_exact c, clock_ranks c]

theorem splice_good [ElemTheory] : Switch r ρ := by
  apply v.switch (splice_step c)
  · zprice [brim_exact c]
  · zprice [brim_exact c]
  · rw [show 5*R - _ = R by ring]
    zprice [brim_exact c, clock_ranks c]

theorem front {X} (hx : X ∈ r.roi) : 2.6*L ≤ x X := by
  have k := v.lawful.goal_at.1.trans hx.1
  rw [Purse.start, v.dial] at k
  change Fuzzy (3*L) (x X) at k
  have t := k.coeff (k.pos (mul_pos (by norm_num) r.c.a_pos)).le
    (show (1:ℝ)<15/13 by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at t
  linarith only [t]

omit v in
theorem resets {X} (h : X ∈ belt c) : B (x X) = 1 :=
  Profile.switch_one reset_lt (by linarith only [Strip.pos h, brim_pos c])

/-! ## Fields on the momentum band -/

omit v

open Plate (band slit)
open J.Eye (yaw)
abbrev Field := Plate.Fn K

variable (r) in
/-- A plate field on the band (or on `ribbon`). -/
structure Panel (U : Set Pt) (f : Field) : Prop where
  lifts : LiftsOn f U
  hol {z : Pt} : z ∈ U → Hol f (disc w₀ z)
  conic {z : Pt} : z ∈ U → ∀ {a}, 0 < a → ExactPrice 0 a → f (Plate.zoom a z) = a * f z
  cycle {z : Pt} : z ∈ U → ∀ a, Beat .merged r.y.time r.h.mz a → f (yaw a z) = f z
  price {z : Pt} : z ∈ U → Price (-w₀) (f z)

variable (r) in
def mask (m : K → K) (f : Field) : Field := fun z => m (x z.1) * f z

open Classical in
variable (r) in
def pocket (f : Field) : Field :=
  fun z => if z.1 ∈ belt c then A (x z.1) * f z else 0

theorem pocket_in {f} (hz : z.1 ∈ belt c) : pocket r f z = A (x z.1) * f z := ite_eq_left hz
theorem pocket_out {f} (hz : z.1 ∉ belt c) : pocket r f z = 0 := ite_eq_right hz

include v
theorem depth_yaw (a) (z) : x (yaw a z).1 = x z.1 := by rw [J.Eye.yaw_eq, v.depth_turn]
theorem belt_yaw (a) (z) : (yaw a z).1 ∈ belt c ↔ z.1 ∈ belt c := by
  change Strip .. ↔ Strip ..
  rw [v.depth_yaw]

omit v

namespace Panel
variable {U : Set Pt} {f g : Field}

theorem restrict (h : Panel r band f) : Panel r (ribbon c) f :=
  ⟨h.lifts.mono (fun _ t => t.2), fun t => h.hol t.2, fun t => h.conic t.2,
    fun t => h.cycle t.2, fun t => h.price t.2⟩

theorem add (h : Panel r U f) (j : Panel r U g) : Panel r U (f+g) := by
  refine ⟨h.lifts.add j.lifts, fun t => (h.hol t).add (j.hol t), ?_, ?_,
    fun t => (h.price t).add (j.price t)⟩
  · intro _ t _ p e
    simp only [Pi.add_apply, h.conic t p e, j.conic t p e, mul_add]
  · intro _ t a ha; simp only [Pi.add_apply, h.cycle t a ha, j.cycle t a ha]

theorem sub (h : Panel r U f) (j : Panel r U g) : Panel r U (f-g) := by
  refine ⟨h.lifts.sub j.lifts, fun t => (h.hol t).sub (j.hol t), ?_, ?_,
    fun t => (h.price t).sub (j.price t)⟩
  · intro _ t _ p e
    simp only [Pi.sub_apply, h.conic t p e, j.conic t p e, mul_sub]
  · intro _ t a ha; simp only [Pi.sub_apply, h.cycle t a ha, j.cycle t a ha]

include v

theorem masked (h : Panel r U f) {m} (s : Switch r m) : Panel r U (mask r m f) where
  lifts := (s.lifts.comp (v.depthLift U) (fun _ _ => trivial)).mul h.lifts
  hol t := (s.hol _).mul (h.hol t)
  conic t _ p e := by simp only [mask, h.conic t p e]; exact mul_left_comm ..
  cycle t a ha := by simp only [mask, h.cycle t a ha, v.depth_yaw]
  price t := ((s.price _).mul (h.price t)).mono (zero_add _).symm.le

/-- A seam supported below the tip extends with lifts.
Split over overlapping depth intervals for detectability. -/
theorem global [ElemTheory] (h : Panel r (ribbon c) f)
    (tip : ∀ z ∈ ribbon c, Tail c (x z.1) → f z = 0) : Panel r band (pocket r f) := by
  have j := h.masked v v.on_good
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have d := v.depthLift band
    refine LiftsOn.glue₂
      ((DetectOn.lt (.const (2*L)) d).and (.lt d (.const (8*R))))
      ((DetectOn.lt d (.const (2.3*L))).or (.lt (.const (6*R)) d))
      ?_ ?_ ?_
    · intro z _
      rcases lt_or_ge (2*L) (x z.1) with p|p
      · rcases lt_or_ge (x z.1) (8*R) with q|q
        · exact .inl ⟨p, q⟩
        · exact .inr (.inr (by linarith only [q, brim_pos c]))
      · exact .inr (.inl (by linarith only [p, r.c.a_pos]))
    · have sub : {z | z ∈ band ∧ 2*L < x z.1 ∧ x z.1 < 8*R} ⊆ ribbon c :=
        fun _ t => ⟨⟨.of_le t.2.1.le, .of_le t.2.2.le⟩, t.1⟩
      exact (j.lifts.mono sub).congr (fun _ t => (pocket_in (sub t).1).symm)
    · refine (LiftsOn.const 0).congr (fun z t => Eq.symm ?_)
      by_cases p : z.1 ∈ belt c
      · rw [pocket_in p]
        rcases t.2 with a|a
        · exact mul_eq_zero_of_left (Profile.switch_zero on_lt a.le) _
        · exact mul_eq_zero_of_right _ (tip _ ⟨p, t.1⟩ (Fuzzy.of_le a.le))
      · exact pocket_out p
  · intro z hz
    by_cases p : z.1 ∈ belt c
    · exact (j.hol ⟨p, hz⟩).congr fun _ t => (pocket_in (v.disc_belt p (high_prod_iff.mp t).1)).symm
    · exact (Hol.const 0).congr fun _ t =>
        (pocket_out (fun e => p (v.disc_belt e (high_prod_iff.mp t).1.sub_symm))).symm
  · intro z hz _ ha e
    by_cases p : z.1 ∈ belt c
    · rw [pocket_in (z := Plate.zoom _ z) p, pocket_in p]
      exact j.conic ⟨p, hz⟩ ha e
    · rw [pocket_out (z := Plate.zoom _ z) p, pocket_out p, mul_zero]
  · intro z hz a ha
    by_cases p : z.1 ∈ belt c
    · rw [pocket_in ((v.belt_yaw ..).mpr p), pocket_in p]
      exact j.cycle ⟨p, hz⟩ a ha
    · rw [pocket_out ((v.belt_yaw ..).not.mpr p), pocket_out p]
  · intro z hz
    by_cases p : z.1 ∈ belt c
    · rw [pocket_in p]
      exact j.price ⟨p, hz⟩
    · rw [pocket_out p]; exact Price.zero

omit v
open Plate (snapUnit len rehang)
variable (h : Panel r band f)
include h

theorem eqn (t : z ∈ band) : rehang 1 f z = f z := by
  have tt := Plate.band_subset_slit t
  rw [rehang, pow_one, ← h.conic (Plate.snapUnit_mem_band tt)
    (Plate.len_pos tt) (Plate.exactPrice_len t), Plate.zoom_snapUnit tt]

theorem regular : Plate.Regular w₀ (rehang 1 f) :=
  ⟨pos, (Plate.degree_rehang 1 f).conic,
    fun _ t => (h.hol t).congr (fun _ e => (h.eqn (Plate.disc_subset_band t pos e)).symm),
    h.lifts.congr (fun _ t => (h.eqn t).symm),
    fun _ t => (h.eqn t).symm ▸ h.price t⟩

omit h [Request] [Design] [Forecast] in
theorem turn (f : Field) (t θ : K)
    (e : f (Plate.rigid t θ (snapUnit z)) = f (snapUnit z)) :
    rehang 1 f (Plate.rigid t θ z) = rehang 1 f z := by
  unfold rehang
  rw [Plate.len_rigid, Plate.snapUnit_rigid, e]

omit h [Request] [Design] [Forecast] in
theorem trivial_turn (s : K) : Plate.Turn s 0 := by
  rw [Plate.Turn, mul_zero, zero_div]; exact IntK.zero

theorem time : Plate.Time r.y.time.merged (rehang 1 f) := by
  intro t ht z hz
  simpa only [Plate.rigid, Function.comp_apply, Plate.rot_zero] using
    turn f t 0 (h.cycle (Plate.snapUnit_mem_band hz) ![t, 0, 0] ⟨trivial_turn _, rfl, ht⟩)

theorem spin : Plate.Spin r.h.mz (rehang 1 f) := by
  intro t ht z hz
  simpa only [Plate.rigid, Function.comp_apply, Plate.shift_zero] using
    turn f 0 t (h.cycle (Plate.snapUnit_mem_band hz) ![0, t, 0] ⟨ht, rfl, trivial_turn _⟩)

omit h

theorem old (reg : Plate.Regular w₀ f) (ti : Plate.Time r.y.time.merged f)
    (sp : Plate.Spin r.h.mz f) : Panel r band f := by
  refine ⟨reg.lifts, reg.hol _, fun t _ p _ => reg.conic (Plate.band_subset_slit t) p, ?_, reg.paid _⟩
  intro z t a ha
  have tt := Plate.band_subset_slit t
  exact (ti _ ha.round.2 _ (Plate.rot_mem_slit _ tt)).trans (sp _ ha.spin _ tt)

theorem film {b : Box} (hb : Casts c b) {f : Film} (owned : Owns c b (quota c) f)
    (pose : Pose c f) (paid : Paid c 0 f) : Panel r (ribbon c) (f 0) where
  lifts := hb.lifts le_rfl owned.has _
  hol := owned.hol 0
  conic := pose.conic 0
  cycle t a ha := (pose.yaw 0 t a).symm.trans (hb.cyclic le_rfl owned.has ha _ _ t)
  price t := (paid _ _ t).mono (neg_nonpos.mpr pos)

end Panel

/-! ## Sewing -/

local notation "P" => pilotFilm c
local notation:max "credit" b:arg => Credit c b (quota c) 0

variable (r) in
/-- Project and the two solutions. -/
structure Stock extends Setting r where
  w : Wind r.active
  p : Plate K
  b : Box
  e : Film
  s : Film
  h : Film
  i : Film
  o : Film
  d : Film
  work : Project r w p b e s
  ch : credit b h
  ci : credit b i
  co : credit b o
  cd : credit b d
  tip_i : TipZero c i
  tip_d : TipZero c d
  retained : b.retains i
  off : Off c o
  dark : DarkZero c d
  mismatch : Paid c (payday c) (miss (P+e) s (P+h))
  mismatch' : Paid c (payday c) (miss (P+e) (s+d) (P+tab c*h+i+o))

namespace Stock
open Plate (rehang snapUnit)
variable (u : Stock r)

variable (r) in
def insert (f g : Field) := pocket r (f - mask r ρ f + g)
def S : Field := u.p.S - mask r B u.p.S + mask r ρ u.p.S + insert r (u.s 0) (u.d 0)
def H : Field := u.p.H + insert r (P 0 - u.p.H) (u.i 0)
def q : Plate K := ⟨rehang 1 u.S, rehang 1 u.H⟩

theorem casts : Casts c u.b := u.work.casts
theorem prior : r.Keel 0.47 w₀ u.p :=
  u.work.lee.toKeel.mono (by norm_num) u.width_eq.le

theorem seed {f} (hf : Asset c u.b 1 (seedBonus c) f) : credit u.b f :=
  ((Credit.of_asset u.casts.toBasket (one_cost c) hf).promote (one_cost c) le_rfl).mono
    (by price [clock_ranks c])

theorem ce : credit u.b u.e := u.seed u.work.energy
theorem cs : credit u.b u.s := u.seed u.work.veil

theorem cheap {f} (h : credit u.b f) (t : z ∈ ribbon c) :
    Price (r.stipend 0.47) (f 0 z) :=
  (h.bid.paid _ _ t).mono (by rw [add_zero]; exact u.fees.2)

theorem panel {f} (h : credit u.b f) : Panel r (ribbon c) (f 0) :=
  Panel.film u.casts h.owns h.pose
    (fun τ _ t => (h.bid.paid τ _ t).mono (by price [clock_ranks c]))

theorem inserts [ElemTheory] {f} (hf : Panel r (ribbon c) f)
    {g} (hg : credit u.b g) (tip : TipZero c g) : Panel r band (insert r f (g 0)) := by
  apply ((hf.sub (hf.masked u.toSetting u.splice_good)).add (u.panel hg)).global (v := u.toSetting)
  intro z hz t
  simp [mask, tip _ _ hz t, t.splice]

theorem panelS [ElemTheory] : Panel r band u.S :=
  have a := Panel.old u.prior.valid.mix u.prior.timeS u.prior.spinS
  ((a.sub (a.masked u.toSetting u.reset_good)).add (a.masked u.toSetting u.splice_good)).add
    (u.inserts (u.panel u.cs) u.cd u.tip_d)

theorem panelH [ElemTheory] [ArcTheory] [Silo.Warden.LowTheory] : Panel r band u.H :=
  have a := Panel.old u.prior.valid.graph u.prior.timeH u.prior.spinH
  have b := Panel.film u.casts (pilot_owns u.casts.toBasket le_rfl) u.pilot_pose u.pilot_paid
  a.add (u.inserts (b.sub a.restrict) u.ci u.tip_i)

theorem insert_rear {f g} (tip : TipZero c g) (t : z ∈ band) (p : Tail c (x z.1)) :
    insert r f (g 0) z = 0 := by
  unfold insert
  by_cases h : z.1 ∈ belt c
  · rw [pocket_in h]
    simp [mask, tip _ _ ⟨h, t⟩ p, p.splice]
  · exact pocket_out h

theorem untouched (t : z ∈ band) (edge : x z.1 ≤ -5*R ∨ Tail c (x z.1)) :
    u.p.S z = u.S z ∧ u.p.H z = u.H z := by
  rcases edge with e|e
  · have n : x z.1 < 0 := by linarith only [e, brim_pos c]
    have d : z.1 ∉ belt c := fun h => n.not_gt (Strip.pos h)
    have b : B (x z.1) = 0 := Profile.switch_zero reset_lt e
    have a : ρ (x z.1) = 0 := Profile.switch_zero (splice_step c) (by
      linarith only [n, brim_pos c])
    simp [S, H, insert, pocket_out d, mask, b, a]
  · have b : B (x z.1) = 1 :=
      Profile.switch_one reset_lt ((by linarith only [brim_pos c] : -4*R ≤ 0).trans
        (Fuzzy.pos e (mul_pos (by norm_num) (brim_pos c))).le)
    simp [S, H, insert_rear u.tip_i t e, insert_rear u.tip_d t e, mask, b, e.splice]

theorem kept (t : z ∈ slit) (edge : x z.1 ≤ -5*R ∨ Tail c (x z.1)) :
    u.p.S z = u.q.S z ∧ u.p.H z = u.q.H z := by
  have h := u.untouched (Plate.snapUnit_mem_band t) edge
  rw [← (Plate.degree_one.mpr u.prior.valid.mix.conic).rehang_eq t,
    ← (Plate.degree_one.mpr u.prior.valid.graph.conic).rehang_eq t]
  simp [q, rehang, h.1, h.2]

include u in
theorem box {X} (lo : -5*R ≤ x X) (hi : x X ≤ 6*R) : X ∈ r.box r.wall := by
  change -0.001 * r.z.dial.Ldiam ≤ x X ∧ x X ≤ 1e-7 * r.z.dial.Ldiam
  rw [u.dial]
  refine ⟨le_trans ?_ lo, hi.trans ?_⟩ <;>
    rw [show R = 1e-10 * r.c.d.Ldiam from rfl] <;> linarith only [r.c.L_pos]

include u in
theorem deck : r.box r.wall ⊆ r.deck :=
  fun _ t => ⟨.of_le t.1, .of_le (t.2.trans (by
    rw [Purse.wall, u.dial]; linarith only [r.c.L_pos]))⟩

theorem patch : r.Patch r.wall u.p u.q := by
  intro z t n
  apply u.kept t
  rcases le_total (x z.1) (-5*R) with h|h
  · exact .inl h
  · exact .inr (Fuzzy.of_le (lt_of_not_ge (fun e => n (u.box h e))).le)

theorem small [ElemTheory] (t : z ∈ band) (e : z.1 ∈ r.deck) :
    Price (r.stipend 0.47) (u.q.S z) := by
  change Price _ (rehang ..)
  rw [u.panelS.eqn t]
  simp only [S, Pi.add_apply, Pi.sub_apply, mask, insert]
  have p := u.prior.small z t e
  have a := u.splice_good.price (x z.1)
  have b := u.reset_good.price (x z.1)
  apply Price.add (Price.add (Price.sub p (by zprice [p, b])) (by zprice [p, a]))
  by_cases h : z.1 ∈ belt c
  · rw [pocket_in h]
    simp only [mask, Pi.add_apply, Pi.sub_apply]
    zprice [a, u.cheap u.cs ⟨h, t⟩, u.cheap u.cd ⟨h, t⟩, u.on_good.price (x z.1)]
  · rw [pocket_out h]; exact Price.zero

theorem keel [ElemTheory] [ArcTheory] [Silo.Warden.LowTheory] [Plate.Theory] :
    r.Keel 0.47 w₀ u.q := by
  refine ⟨⟨u.panelS.regular, u.panelH.regular, ?_⟩, u.panelS.time, u.panelH.time,
    u.panelS.spin, u.panelH.spin, fun _ => u.small⟩
  apply u.prior.valid.shiftSafe u.panelS.regular _
    (show 2*w₀ < r.stipend 0.47 by linarith only [u.fees, pos (r := r)])
  intro z t
  change Price _ (u.q.S z - _)
  by_cases h : z.1 ∈ r.box r.wall
  · exact (u.small t (u.deck h)).sub (u.prior.small _ t (u.deck h))
  · rw [(u.patch _ (Plate.band_subset_slit t) h).1, sub_self]
    exact Price.zero

theorem serene (t : z ∈ band) (e : |x z.1| ≤ slipway c) : u.S z = 0 := by
  have h : Price (r.c.ω*0.3) (x z.1) :=
    (Price.mon _).of_abs_le (by rw [abs_of_pos (mon_pos _)]; exact e)
  have a : B (x z.1) = 1 :=
    Profile.switch_one reset_lt (by zprice +sign [h, brim_exact c, brim_pos c, clock_ranks c])
  have b : ρ (x z.1) = 0 :=
    Profile.switch_zero (splice_step c)
      (by zprice +sign [h, brim_exact c, brim_pos c, clock_ranks c])
  simp only [S, Pi.add_apply, Pi.sub_apply, mask, a, b, one_mul, zero_mul, sub_self, zero_add, insert]
  by_cases p : z.1 ∈ belt c
  · have d : Dark c (x z.1) := by
      unfold Dark
      zprice [h, Strip.exact p, clock_ranks c]
    rw [pocket_in p]
    simp [mask, u.work.dark _ _ ⟨p, t⟩ d, u.dark _ _ ⟨p, t⟩ d]
  · exact pocket_out p

theorem calm : r.Calm (slipway c) u.q := by
  intro z t e
  simp [q, rehang, u.serene (Plate.snapUnit_mem_band t) e]

section
variable [ArcTheory] [Silo.Warden.LowTheory]

theorem axial (t : z ∈ band) (e : z.1 ∈ r.box r.wall) (n : ¬ Here c (x z.1)) :
    Plate.AxialAt u.H z := by
  intro θ
  let a : Sky := ![0, θ, 0]
  have eq : yaw a z = Plate.rot θ z := Plate.shift_zero _
  have prior := u.work.axis _ (Plate.band_subset_slit t) e θ
  have p := u.belt_yaw a z
  have d := u.depth_yaw a z
  rw [eq] at p d
  simp only [H, insert, Pi.add_apply, prior]
  by_cases h : z.1 ∈ belt c
  · have pg := u.pilot_pose.yaw 0 (z := z) ⟨h, t⟩ a
    rw [eq] at pg
    have pp : P 0 (Plate.rot θ z) = P 0 z := pg.symm
    have i := u.casts.shadow u.retained u.ci.pose z ⟨h, t⟩ n θ
    simp [pocket_in (p.mpr h), pocket_in h, d, mask, i, prior, pp]
  · rw [pocket_out (p.not.mpr h), pocket_out h]

theorem axis (t : z ∈ slit) (e : z.1 ∈ r.box r.wall) (n : ¬ Here c (x z.1)) :
    Plate.AxialAt u.q.H z := by
  intro θ
  simpa only [q, Plate.rigid, Function.comp_apply, Plate.shift_zero] using
    Panel.turn u.H 0 θ (z := z) (by
      simp only [Plate.rigid, Function.comp_apply, Plate.shift_zero]
      exact u.axial (Plate.snapUnit_mem_band t) e n θ)

end

/-! ## Formulas through the strip -/

variable [ElemTheory]

theorem seamS (t : z ∈ ribbon c) (a : 2.6*L ≤ x z.1) :
    u.q.S z = (u.s+u.d) 0 z + ρ (x z.1)*(u.p.S z - u.s 0 z) := by
  have e : A (x z.1) = 1 := Profile.switch_one on_lt a
  rw [show u.q.S z = u.S z from u.panelS.eqn t.2]
  simp only [S, Pi.add_apply, Pi.sub_apply, mask, insert, pocket_in t.1, e, resets t.1]
  ring

variable [ArcTheory] [Silo.Warden.LowTheory]

theorem seamH (t : z ∈ ribbon c) (a : 2.6*L ≤ x z.1) :
    u.q.H z = (P+u.i) 0 z + ρ (x z.1)*(u.p.H z - P 0 z) := by
  have e : A (x z.1) = 1 := Profile.switch_one on_lt a
  rw [show u.q.H z = u.H z from u.panelH.eqn t.2]
  simp only [H, insert, pocket_in t.1, Pi.add_apply, Pi.sub_apply, mask, e]
  ring

theorem center (t : z ∈ ribbon c) (h : Here c (x z.1)) :
    u.q.H z = (P+u.i) 0 z := by
  rw [u.seamH t _, splice_west h.watch.pos h.watch.west, zero_mul, add_zero]
  zprice +sign [h.watch.low, h.watch.pos, r.c.a_exact, clock_ranks c]

end Stock

/-! ## Cone preservation -/

section
omit [Request] [Design] [Forecast]

/-- Price on a difference, for signal estimates. -/
def Clash (p : ℝ) (a b : K) := Price p (b-a)
structure Link (p : ℝ) (a b : K) : Prop where
  diff : Clash p a b
  left : Price 0 a
  right : Price 0 b

variable {p q : ℝ} {a b i j : K}

theorem Clash.self (a) : Clash p a a := by unfold Clash; rw [sub_self]; exact Price.zero

theorem Clash.sub (h : Clash p a b) (k : Clash p i j) : Clash p (a-i) (b-j) := by
  rw [Clash, sub_sub_sub_comm]; exact Price.sub h k

theorem Clash.abs (h : Clash p a b) : Clash p |a| |b| :=
  Price.of_abs_le h (abs_abs_sub_abs_le_abs_sub ..)

theorem Clash.max (h : Clash p a b) (k : Clash p i j) : Clash p (max a i) (max b j) := by
  rcases le_max_iff.mp (abs_max_sub_max_le_max b j a i) with e|e
  · exact Price.of_abs_le h e
  · exact Price.of_abs_le k e

theorem Clash.min (h : Clash p a b) (k : Clash p i j) : Clash p (min a i) (min b j) := by
  rcases le_max_iff.mp (abs_min_sub_min_le_max b j a i) with e|e
  · exact Price.of_abs_le h e
  · exact Price.of_abs_le k e

theorem Clash.mono (h : Clash p a b) (e : q ≤ p) : Clash q a b := Price.mono h e

theorem Clash.scale (h : Clash p a b) (e : Low q i) : Clash (p-q) (a/i) (b/i) := by
  rw [Clash, ← sub_div]; exact Price.div h e

theorem Link.sub (h : Link p a b) (k : Link p i j) : Link p (a-i) (b-j) :=
  ⟨h.diff.sub k.diff, h.left.sub k.left, h.right.sub k.right⟩

theorem Link.mul (h : Link p a b) (k : Link p i j) : Link p (a*i) (b*j) := by
  obtain ⟨e, l, m⟩ := h
  obtain ⟨d, s, t⟩ := k
  unfold Clash at d e
  refine ⟨?_, by zprice [l, s], by zprice [m, t]⟩
  rw [Clash, show b*j-a*i = (b-a)*j + a*(j-i) by ring]
  zprice [e, d, t, l]

theorem Link.neg (h : Link p a b) : Link p (-a) (-b) := by
  simpa using (Link.sub ⟨.self 0, .zero, .zero⟩ h)

theorem Link.sum {f g : Fin 3 → K} (h : ∀ t, Link p (f t) (g t)) :
    Link p (∑ t, f t) (∑ t, g t) := by
  refine ⟨?_, Price.sum (fun t _ => (h t).left), Price.sum (fun t _ => (h t).right)⟩
  rw [Clash, ← Finset.sum_sub_distrib]; exact Price.sum (fun t _ => (h t).diff)

theorem Link.div (h : Link p a b) (k : Clash p i j)
    (s : Low 0 i) (t : Low 0 j) : Clash p (a/i) (b/j) := by
  obtain ⟨e, l, _⟩ := h
  rw [Clash, show b/j-a/i = (b-a)/j - a*(j-i)/i/j by field_simp [s.ne_zero, t.ne_zero]; ring]
  unfold Clash at k e
  zprice [k, s, t, e, l]

end

open Hall (spatialPart radius inclination)
open Plate (snapUnit sphere len)

include v
variable {X : Posn} {y : Pt}

theorem reef_belt (h : X ∈ belt c) : Plate.Reef r.h X :=
  v.reef _ (v.yard.collar.quiet (v.turf h))

theorem radius_belt (h : X ∈ belt c) : 3 ≤ radius X ∧ radius X ≤ 4 := by
  obtain ⟨p, q⟩ := v.reef_belt h
  rw [Hall.R, le_div_iff₀ v.margin.s_pos] at p
  rw [Hall.R, div_le_iff₀ v.margin.s_pos] at q
  constructor <;> linarith only [p, q, v.margin.s_pos, v.s_le]

theorem radius_exact (h : X ∈ belt c) : ExactPrice 0 (radius X) := by
  obtain ⟨p, q⟩ := v.radius_belt h
  refine ⟨(Price.ofNat 4).of_abs_le ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith only [p] : 0 ≤ radius X), abs_of_nonneg (by norm_num : (0:K) ≤ 4)]
    exact q
  · intro e; zprice +sign [e, p]

theorem signal_disc [ArcTheory] [ElemTheory]
    (t : z ∈ ribbon c) (a : z ∈ sphere) (b : y ∈ sphere) (d : y ∈ disc w₀ z) :
    Clash (w₀-r.y.x) (r.h.signal z.1 z.2) (r.h.signal y.1 y.2) := by
  have u := v.disc_ribbon t d
  have p := v.radius_exact t.1
  have q := v.radius_exact u.1
  have ez : (z.1, spatialPart z.1) ∈ band := Plate.exactPrice_len_iff.mp p
  have ey : (y.1, spatialPart y.1) ∈ band := Plate.exactPrice_len_iff.mp q
  obtain ⟨dx, dp⟩ := high_prod_iff.mp d
  have ds : High w₀ (spatialPart y.1 - spatialPart z.1) := high_pi_iff.mpr (fun i => dx.apply i.succ)
  have hof := Plate.len_mem_disc ez (pos (r := r)) (y := (y.1, spatialPart y.1)) (high_prod_iff.mpr ⟨dx, ds⟩)
  rw [mem_disc] at hof
  have dr : Clash w₀ (radius z.1) (radius y.1) := by
    rw [Clash]
    exact hof.price
  have posn i : Link w₀ (spatialPart z.1 i) (spatialPart y.1 i) :=
    ⟨(ds.apply i).price, (Plate.mem_band.mp ez).price.apply i, (Plate.mem_band.mp ey).price.apply i⟩
  have mom i : Link w₀ (z.2 i) (y.2 i) := ⟨(dp.apply i).price, t.2.price.apply i, u.2.price.apply i⟩
  have lz : Hall.length z.2 = 1 := Plate.mem_sphere.mp a
  have ly : Hall.length y.2 = 1 := Plate.mem_sphere.mp b
  have inc : Clash (w₀-r.y.x) (inclination z.1 z.2) (inclination y.1 y.2) := by
    simp only [inclination, lz, ly, mul_one]
    exact (((posn 0).mul (mom 1)).sub ((posn 1).mul (mom 0))).neg.div dr p.low q.low |>.mono
      (sub_le_self _ r.y.pos.le)
  have rad : Clash w₀ (Hall.radial z.1 z.2) (Hall.radial y.1 y.2) := by
    simp only [Hall.radial, lz, ly, mul_one]
    exact (Link.sum (fun i => (posn i).mul (mom i))).div dr p.low q.low
  have s := v.margin.s_low
  have ri := (dr.sub (.self 3)).scale s
  exact (rad.abs.scale s).max ((ri.sub inc).abs.min
    ((ri.sub (.self (1/200))).abs.max ((Clash.self 1).sub inc.abs)))

theorem cone_disc [ArcTheory] [ElemTheory]
    (t : z ∈ ribbon c) (a : z ∈ sphere) (k : r.h.Cone (r.port 0.47) z.1 z.2)
    (b : y ∈ sphere) (d : y ∈ disc w₀ z) :
    r.h.Cone (r.port 0.65) y.1 y.2 := by
  have h := v.signal_disc t a b d
  unfold Clash at h
  refine ⟨Plate.band_subset_slit (Plate.sphere_subset_band b), ?_⟩
  rw [← sub_add_cancel (r.h.signal y.1 y.2) (r.h.signal z.1 z.2)]
  apply (add_le_add le_rfl k.2).trans
  rw [← le_sub_iff_add_le, Purse.port, Purse.port, add_sub_add_left_eq_sub, ← sub_div, ← map_sub]
  have p : 0 < K.real (0.65-0.47) := by
    rw [← map_zero K.real]; exact K.real_strictMono (by norm_num)
  have l : 2*r.y.x < w₀ := by
    change 2*r.c.y.x < _
    ezprice [r.c.y.pos]
  zprice +sign [h, v.margin.X_exact, v.margin.X_pos, p, l,
    ExactPrice.real (by norm_num : (0.65:ℝ)-0.47 ≠ 0)]

theorem bright (t : z ∈ ribbon c) (a : z ∈ sphere) (k : r.h.Cone (r.port 0.65) z.1 z.2) :
    stop z.1 z.2 = 1 := by
  have r3 := (v.radius_belt t.1).1
  have h : r.h.signal z.1 z.2 ≤ 0.0001 := by
    apply k.2.trans
    have m : K.real 0.65 / r.y.X ≤ 0.00001 := by
      zprice +sign [Price.real 0.65, v.margin.X_exact, r.y.pos]
    rw [Purse.port, Hall.aperture]; linarith only [m, v.margin.eta_tiny]
  have i : 0.003 ≤ |inclination z.1 z.2| := by
    unfold Hall.signal at h
    rcases min_le_iff.mp (max_le_iff.mp h).2 with h|h
    · apply le_trans _ (le_abs_self _)
      linarith only [(abs_le.mp h).2, (v.reef_belt t.1).1]
    · linarith only [(max_le_iff.mp h).2]
  have p : 0 < radius z.1 := by linarith only [r3]
  rw [inclination, show Hall.length z.2 = 1 from Plate.mem_sphere.mp a, mul_one,
    abs_div, abs_neg, abs_of_pos p, le_div_iff₀ p] at i
  exact stop_one a (by linarith only [i, r3])

/-! ## A forward disc and its overlap -/

omit v

variable (r) in
/-- Forward test center where we must verify earnings. -/
structure Lamp (z : Pt) : Prop extends Setting r where
  gate : z.1 ∈ r.roi
  unit : z ∈ sphere
  cone : r.h.Cone (r.port 0.47) z.1 z.2
  ribbon : z ∈ Sun.ribbon c

local notation "D₂" => disc w₀ z
local notation "T" => r.tier 0.65 z.fst
variable (r z) in
def Overlap := ∀ y ∈ D₂, 3*R ≤ x y.1

namespace Lamp

variable (l : Lamp r z)
include l

theorem inside (d : y ∈ D₂) : y ∈ Sun.ribbon c := l.disc_ribbon l.ribbon d

theorem band (d : y ∈ D₂) : y ∈ Plate.band := (l.inside d).2

theorem slit (d : y ∈ D₂) : y ∈ Plate.slit := Plate.band_subset_slit (l.band d)

theorem fst (d : y ∈ D₂) : y.1 ∈ disc (r.width 75) z.1 := by
  rw [l.width_eq]
  exact (high_prod_iff.mp d).1

theorem gate_disc (d : y ∈ D₂) : y.1 ∈ r.roi :=
  l.lawful.valid.door_wide l.lawful.goal_at.1 _ l.gate (l.fst d)

theorem deck (d : y ∈ D₂) : y.1 ∈ r.deck := by
  refine ⟨.of_le ?_, (l.gate_disc d).2⟩
  rw [l.dial]
  exact le_trans (by linarith only [r.c.L_pos]) (Strip.pos (l.inside d).1).le

theorem price_eq (d : y ∈ D₂) : r.tier 0.65 y.1 = T := by
  have p := l.lawful.valid.outer_wide l.lawful.goal_at.1
  have e : r.inAp y.1 ↔ r.inAp z.1 :=
    not_iff_not.mp ⟨fun h => (p _ ⟨l.gate_disc d, h⟩ (mem_disc.mp (l.fst d)).sub_symm).2,
      fun h => (p _ ⟨l.gate, h⟩ (l.fst d)).2⟩
  unfold Purse.tier
  by_cases h : r.inAp y.1
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]
  · rw [ite_eq_right h, ite_eq_right (e.not.mp h)]

theorem overlap (d : y ∈ D₂) (h : ρ (x y.1) ≠ 0) : Overlap r z := by
  intro m e
  have f := (l.step_baud' (l.inside d) (show m ∈ disc w₀ y by
    rw [disc_eq d]; exact e)).fore
  have k := f.coeff (Strip.pos (l.inside e).1).le (show (1:ℝ)<4/3 by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at k
  linarith only [k, loads_splice h]

variable [ArcTheory] [ElemTheory]

theorem cone_any (d : y ∈ D₂) (a : y ∈ sphere) : r.h.Cone (r.port 0.65) y.1 y.2 :=
  l.cone_disc l.ribbon l.unit l.cone a d

theorem snap (d : y ∈ D₂) : snapUnit y ∈ D₂ := by
  have h := Plate.snapUnit_mem_disc l.ribbon.2 pos d
  rwa [Plate.snapUnit_sphere l.unit] at h

theorem stop_any (d : y ∈ D₂) : stop y.1 y.2 = 1 := by
  have a := Plate.snapUnit_mem_sphere (l.slit d)
  refine (stop_smul _ _ (inv_ne_zero (Plate.len_pos (l.slit d)).ne')).symm.trans ?_
  have e₁ : y.1 = (snapUnit y).1 := rfl
  have e₂ : (len y)⁻¹ • y.2 = (snapUnit y).2 := rfl
  refine (congr (congrArg stop e₁) e₂).trans ?_
  exact l.bright (l.inside (l.snap d)) a (l.cone_any (l.snap d) a)

end Lamp

variable (r z) in
def Match (p : ℝ) (f g : Field) := ∀ y ∈ D₂, Price p (f y - g y)

theorem Lamp.match_unit [ArcTheory] [ElemTheory]
    (l : Lamp r z) {f : Field} (hf : Plate.Conic f) {g} (hg : Pose c g)
    (h : ∀ y ∈ D₂, y ∈ sphere → Price T (f y - g 0 y)) : Match r z T f (g 0) := by
  intro y d
  have e := l.slit d
  have p := Plate.len_pos e
  have m := Plate.exactPrice_len (l.band d)
  have k := h _ (l.snap d) (Plate.snapUnit_mem_sphere e)
  rw [← Plate.zoom_snapUnit e, hf (l.slit (l.snap d)) p,
    hg.conic _ (l.inside (l.snap d)) p m, ← mul_sub]
  exact (m.price.mul k).mono (zero_add _).symm.le

/-! ## Matching through a disc

If the generators match, then a mismatch estimate (in mixed
coordinates) lets us transfer a fit of the plate's target with the
energy to a fit on the reference side, *or conversely*. -/

local notation "σ" => r.stipend 0.47
local notation "τ" => T - 2*w₀

open Plate (src dst dt)

namespace Lamp
variable (l : Lamp r z) [ArcTheory]

include l in
theorem mismatch {g h e s : Field}
    (ng : Net w₀ z σ g) (nh : Net w₀ z 0 h)
    (ne : Net w₀ z 0 e) (ns : Net w₀ z σ s)
    (matchS : Match r z T g s)
    (d : y ∈ D₂)
    (small : Price T (h (src s y) + dt s y - e (dst s y))) :
    Price (τ) (h (src g y) + dt g y - e (dst g y)) := by
  have m : Net w₀ z T (g-s) := ⟨ng.hol.sub ns.hol, matchS⟩
  have a := ng.center d
  have b := ns.center d
  have j := m.center d
  obtain ⟨xx, yy, dd⟩ := shift_add j.atZ b.atZ
  rw [sub_add_cancel] at xx yy dd
  have k : 2*w₀ < σ := by linarith only [l.fees, pos (r := r)]
  have u := (nh.center d).lip (a.src k) (b.src k) (q := T-w₀) (by
    rw [src_eq, src_eq, add_sub_add_left_eq_sub, xx, add_sub_cancel_right]
    exact j.x)
  have v' := (ne.center d).lip (a.dst k) (b.dst k) (q := T-w₀) (by
    rw [dst_eq, dst_eq, add_sub_add_left_eq_sub, yy, add_sub_cancel_right]
    exact j.y)
  rw [dd, show _ + (_ + dt s y) - _ =
      h (src s y) + dt s y - e (dst s y) +
      (h (src g y)-h (src s y) - (e (dst g y)-e (dst s y))) + dt (g-s) y by abel]
  refine ((small.mono ?_).add ((u.sub v').mono ?_)).add (j.dt.mono ?_) <;>
    linarith only [pos (r := r)]

include l in
theorem transfer [Plate.Theory] {p : Plate K} (hp : r.Keel 0.47 w₀ p)
    {e s h : Film}
    (ne : Net w₀ z 0 (e 0)) (ns : Net w₀ z σ (s 0)) (nh : Net w₀ z 0 (h 0))
    (misses : Paid c (payday c) (miss e s h)) (matchS : Match r z T p.S (s 0)) :
    Match r z (τ) p.target (e 0) ↔ Match r z (τ) p.H (h 0) := by
  have ng : Net w₀ z σ p.S :=
    ⟨hp.valid.mix.hol _ l.ribbon.2, fun _ d => hp.small _ (l.band d) (l.deck d)⟩
  have read := hp.valid.read
  have w : w₀ ≤ r.width 78 := l.width_eq ▸ r.width_le_78
  have drift {y} (d : y ∈ D₂) :=
    l.lawful.valid.drift hp (by norm_num) w _ (l.band d) (l.deck d)
  have stays {y a} (d : y ∈ D₂) (m : Price (r.slack 0.47) (a-y)) : a ∈ D₂ := by
    rw [← disc_eq d]
    exact m.high (w.trans_lt (r.width_lt_slack (by norm_num)))
  have key {y} (d : y ∈ D₂) :
      Price (τ) (p.target y - e 0 y) ↔ Price (τ) (p.H (p.back y) - h 0 (p.back y)) := by
    have d' := stays d (drift d).ofDst
    have m := l.mismatch ng nh ne ns matchS d'
      ((misses 0 _ (l.inside d')).mono l.tier.2)
    rw [read.dst_ofDst (l.slit d)] at m
    unfold Plate.target Plate.back
    constructor
    · intro j
      have k := j.sub_trans m.sub_symm
      rwa [add_sub_add_right_eq_sub] at k
    · intro j
      exact Price.sub_trans (by rwa [add_sub_add_right_eq_sub]) m
  constructor
  · intro t y d
    have d' := stays d (drift d).pos
    have j := (key d').mp (t _ d')
    rwa [read.back_pos (l.slit d)] at j
  · intro s y d
    exact (key d).mpr (s _ (stays d (drift d).back))

end Lamp

/-! ## Finishing through the overlap -/

namespace Stock
variable (u : Stock r) (l : Lamp r z)
local notation "E" => (P+u.e)
local notation "H₀" => (P+u.h)
local notation "H₁" => (P + tab c * u.h + u.i + u.o)

include l

theorem net {f} (k : credit u.b f) : Net w₀ z σ (f 0) :=
  ⟨k.owns.hol _ l.ribbon, fun _ d => u.cheap k (l.inside d)⟩

theorem net₀ {f} (k : credit u.b f) : Net w₀ z 0 (f 0) :=
  (u.net l k).mono (by linarith only [l.fees, pos (r := r)])

variable [ArcTheory] [ElemTheory]

theorem priorS (over : Overlap r z) : Match r z T u.p.S (u.s 0) :=
  l.match_unit u.prior.valid.mix.conic u.cs.pose (by
    intro y d a
    rw [← l.price_eq d]
    exact (u.work.fit y (l.inside d) (over y d) a (l.cone_any d a)).sub_symm)

theorem finalS : Match r z T u.q.S ((u.s+u.d) 0) := by
  intro y d
  rw [u.seamS (l.inside d) (l.front (l.gate_disc d)), add_sub_cancel_left]
  by_cases p : ρ (x y.1) = 0
  · rw [p, zero_mul]; exact Price.zero
  exact ((u.splice_good.price _).mul (u.priorS l (l.overlap d p) y d)).mono (zero_add _).symm.le

variable [Silo.Warden.LowTheory]

omit [ElemTheory] in
include u in
theorem pilotNet : Net w₀ z 0 (P 0) :=
  pilot_net u.toClock u.casts.toBasket _ l.ribbon

variable [Plate.Theory]

theorem priorT (over : Overlap r z) : Match r z T u.p.target (E 0) :=
  l.match_unit u.prior.valid.target.conic (u.pilot_pose.add u.ce.pose) (by
    intro y d a
    have door : y.1 ∈ r.door (3*R) := ⟨.of_le (over y d), (l.gate_disc d).2⟩
    rw [← l.price_eq d]
    exact (u.work.lee.pays y.1 door y.2 a (l.cone_any d a)).sub_trans
      ((u.work.horizon y (l.inside d) a).sub_symm.mono l.tier.2))

theorem priorH (over : Overlap r z) : Match r z (τ) u.p.H (H₀ 0) :=
  (l.transfer u.prior ((u.pilotNet l).add (u.net₀ l u.ce)) (u.net l u.cs)
    ((u.pilotNet l).add (u.net₀ l u.ch)) u.mismatch (u.priorS l over)).mp
      (fun y d => (u.priorT l over y d).mono (by linarith only [pos (r := r)]))

theorem finalH : Match r z (τ) u.q.H (H₁ 0) := by
  intro y d
  have e : u.q.H y - H₁ 0 y = ρ (x y.1) * (u.p.H y - H₀ 0 y) := by
    rw [u.seamH (l.inside d) (l.front (l.gate_disc d))]
    simp only [Pi.add_apply, Pi.mul_apply, tab, paper, u.off _ y (l.inside d) (l.stop_any d)]
    ring
  rw [e]
  by_cases p : ρ (x y.1) = 0
  · rw [p, zero_mul]; exact Price.zero
  exact ((u.splice_good.price _).mul (u.priorH l (l.overlap d p) y d)).mono (zero_add _).symm.le

theorem finalT : Match r z (τ) u.q.target (E 0) := by
  have h : Net w₀ z 0 (H₁ 0) :=
    (((u.pilotNet l).add (u.net₀ l (u.ch.mul u.toClock))).add (u.net₀ l u.ci)).add (u.net₀ l u.co)
  exact (l.transfer u.keel ((u.pilotNet l).add (u.net₀ l u.ce))
    (u.net l (u.cs.add u.cd)) h u.mismatch' (u.finalS l)).mpr (u.finalH l)

theorem pays : Price (r.tier 0.47 z.1) (u.q.target z - r.graph .surrogate u.w z) := by
  have t := l.tier (X := z.1)
  refine ((u.finalT l z mem_disc_self).mono ?_).sub_trans
    ((u.work.horizon z l.ribbon l.unit).mono ?_) <;> linarith only [t, pos (r := r)]

omit l

/-- Through the rear the match is simply exact. -/
theorem rear_lee : r.Lee (6*R) 0.47 w₀ u.w u.q := by
  have start : Fuzzy r.start (6*R) := by
    rw [Purse.start, u.dial]
    apply Fuzzy.of_le
    zprice +sign [brim_exact c, brim_pos c, r.c.a_exact, clock_ranks c]
  have prior : r.Lee (6*R) 0.47 w₀ u.w u.p :=
    u.work.lee.mono u.lawful.valid (.of_le (by linarith only [brim_pos c])) (by norm_num)
      u.width_eq.le
  have eq := u.lawful.valid.move u.prior u.keel (by norm_num) (by norm_num)
    (u.width_eq ▸ r.width_le_78) start
    (fun _ t e => u.kept (Plate.band_subset_slit t) (.inr e.1))
  refine ⟨u.keel, fun X h ξ a k => ?_⟩
  rw [← eq _ (Purse.band a X) h]
  exact prior.pays X h ξ a k

theorem lee : r.Lee r.goal 0.47 (r.width 76) u.w u.q := by
  have w : w₀ ≤ r.width 76 := by rw [← u.width_eq]; ezprice [r.z.pos]
  refine (u.rear_lee.forward ?_).mono u.lawful.valid (.refl _) le_rfl w
  intro X h e ξ a k
  have lo := u.front h
  have hi : x X < 6*R := lt_of_not_ge (fun b => e (.of_le b))
  have t : Strip c (x X) :=
    ⟨.of_le (by change 2*L ≤ _; linarith only [lo, r.c.a_pos]),
      .of_le (by linarith only [hi, brim_pos c])⟩
  exact u.pays (z := (X, ξ)) ⟨u.toSetting, h, a, k, t, Purse.band a X⟩

theorem landing : Landing r u.w u.p u.b u.i u.q :=
  ⟨u.ci.asset, u.retained, fun _ => u.center, u.lee, u.calm, u.patch, fun _ => u.axis⟩

end Stock
end Setting

omit [Zoom] in
public theorem surgeryTheorem [ElemTheory] [ArcTheory] [Silo.Warden.LowTheory] [Plate.Theory] :
    Surgery where
  stitch ok _ _ _ _ _ work := by
    obtain ⟨h, i, o, d, a, b, c, k, ti, _, td, r, m, n, u, v⟩ := work.solved
    let s : Setting.Stock _ := ⟨ok, _, _, _, _, _, h, i, o, d, work,
      .of_asset work.casts.toBasket le_rfl a, .of_asset work.casts.toBasket le_rfl b,
      .of_asset work.casts.toBasket le_rfl c, .of_asset work.casts.toBasket le_rfl k,
      ti, td, r, m, n, u, v⟩
    exact ⟨_, _, s.landing⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Sun.surgeryTheorem
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Sun.newtonTheorem

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
