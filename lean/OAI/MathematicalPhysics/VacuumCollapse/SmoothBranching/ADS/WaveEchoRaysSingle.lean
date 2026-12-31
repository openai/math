module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysWeights
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# The geometry of one atom

Towards the echo geometry contract (ADS qecho). An atom at a point has,
for one characteristic direction, a phase close to the slot center,
in particular pinning the site. This gives rate estimates and localization
of the box frequency rule as well.

Also: stability under sliding within a box, and under tiny changes of
the ray data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Echo.Rays
open scoped KArith
open ZoomCalc Wave

/-! ### Scaling notation -/

section
variable [Zoom]

open Classical in
def ord (x : K) : ℝ :=
  if hx : x ≠ 0 then (exists_exact hx).choose else 0

lemma exact_ord {x : K} (hx : x ≠ 0) : ExactPrice (ord x) x := by
  rw [ord, dite_eq_left hx]
  exact (exists_exact hx).choose_spec

variable {A : Type} [Prices A] [AddCommGroup A]
variable {a b c : ℝ}

omit [Zoom] [AddCommGroup A] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExactPrice.atPrice {z : A} (h : ExactPrice a z) (g : a = b) :
    ExactPrice b z := g ▸ h

variable [Module K A] [PriceSMul K A] {x : K} {y : A}

/-- Divide out a known scale. -/
lemma priced (hx : ExactPrice a x) (h : Price b (x • y)) (hle : a+c ≤ b) :
    Price c y :=
  ((price_smul_iff hx).mp h).mono (le_sub_iff_add_le'.mpr hle)

lemma pricedK (hx : ExactPrice a x) {z : K} (h : Price b (x*z)) (hle : a+c ≤ b) :
    Price c z :=
  priced hx h hle

lemma exact_mul_iff (hx : ExactPrice a x) {z : K} :
    ExactPrice b (x*z) ↔ ExactPrice (b-a) z := by
  rw [mul_comm, ← div_inv_eq_mul, hx.inv.div_exact_iff, sub_eq_add_neg]

lemma exact_dom {x : KESU} {ξ : Cov} {σ : Dir} (h : Null x ξ)
    (hd : Dominates x ξ σ) (he : ExactPrice a ξ.1) :
    ExactPrice a (w x σ ξ) :=
  ⟨he.price.of_abs_le (h.abs_w_le σ), fun ⟨_, hb, hw⟩ =>
    he.low ((hd.price_energy hw).high hb)⟩

/-- Price for radius. -/
def S (x : KESU) : ℝ := ord (s x)

lemma exact_axis (q : KS3) : ExactPrice 0 (axis q) := KSph.exactPrice_val _
lemma exact_head (q : KS3) (φ : K) : ExactPrice 0 (head q φ) := KSph.exactPrice_val _
lemma dot_axis (q : KS3) : axis q ⬝ᵥ axis q = 1 := (Pack.lon q 0 1).2
lemma dot_head (q : KS3) (φ : K) : head q φ ⬝ᵥ head q φ = 1 := (Pack.lon q φ 0).2

lemma sin_chain {x y z : K} (h : Price a (K.sin (x-y))) (g : Price a (K.sin (y-z))) :
    Price a (K.sin (x-z)) := by
  rw [← sub_add_sub_cancel x y z, K.sin_add]
  exact ((h.mul (.cos _)).mono (add_zero _).ge).add
    (((Price.cos _).mul g).mono (zero_add _).ge)

lemma sin_rev {x y : K} (h : Price a (K.sin (x-y))) : Price a (K.sin (y-x)) := by
  rw [← neg_sub x y, K.sin_neg]
  exact h.neg

end

section
variable [Request] [Design] [Block] [Loom]

/-- Price of cell scale. -/
def U (P : Plan) (i : Site) : ℝ := ord (P.g.u i)

/-- Price of energy span (strictly less than −p). -/
def E (P : Plan) (r : Ray) : ℝ := ord ((P.c r.i).span r.w)

def Ray.key (r : Ray) : Canopy.Key := ⟨r.w, r.ext⟩

def tag (i : Site) (l : Canopy.Key) : Ray := ⟨i, l.w, l.ext⟩

/-! ### Contexts for the estimates -/

structure Ready (P : Plan) : Prop where
  valid : ∃ k, P.Valid k

structure Cell (P : Plan) (i : Site) : Prop extends Ready P where
  present : P.g.u i ≠ 0

structure Live (P : Plan) (r : Ray) : Prop extends Cell P r.i where
  active : Active P r

structure Through (P : Plan) (x : KESU) (r : Ray) (ξ : Cov) : Prop extends Live P r where
  atom : Atom P x r ξ

variable {P : Plan} {x : KESU} {ξ : Cov} {σ : Dir}
  {i j : Site} {r : Ray} {l : Canopy.Key} {k : ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Plan.Valid.ready (h : P.Valid k) : Ready P := ⟨_, h⟩

namespace Ready
variable (h : Ready P)
include h

lemma cell (hi : P.g.u i ≠ 0) : Cell P i := ⟨h, hi⟩

lemma live (hr : Active P r) : Live P r := ⟨h.cell hr.present, hr⟩

lemma through (a : Atom P x r ξ) : Through P x r ξ := ⟨h.live a.active, a⟩

lemma width : Width P.s.L := h.valid.choose_spec.width
lemma pos : 0 < P.p := h.valid.choose_spec.pos
lemma tier : Tier P.p := h.valid.choose_spec.tier
lemma fit : P.s.Fit P.g := h.valid.choose_spec.fit
lemma mode : P.Mode := h.valid.choose_spec.mode

end Ready

namespace Cell
variable (h : Cell P i)
include h

lemma canopy : (P.c i).Valid (decide (i = 0)) P.p :=
  h.valid.choose_spec.grid i h.present

lemma basic : (P.c i).Basic (decide (i = 0)) := h.canopy.basic

lemma scale : ExactPrice (U P i) (P.g.u i) := exact_ord h.present
lemma deep : 4 * Jj ≤ U P i := (h.valid.choose_spec.reg.small i).le h.scale.low
lemma scale_pos : 0 < P.g.u i := lt_of_le_of_ne (h.valid.choose_spec.reg.nonneg i) h.present.symm

lemma center : Price (U P i) (P.s.L (P.g.q i)) :=
  h.scale.div_price_zero_iff.mp (h.fit.center h.present)

lemma width_le {a : ℝ} {t : K} (hs : Price a (K.sin (t - P.g.q i))) (ha : a ≤ U P i) :
    Price a (P.s.L t) :=
  (h.center.mono ha).also (h.width.price_sub_sin hs)

lemma live_tag (hl : (P.c i).Eligible (P.useExt i) l) : Live P (tag i l) :=
  ⟨h, h.present, hl.1, fun he => Plan.useExt_true.mp (hl.2 he)⟩

/-- The site is determined by coarse localization. -/
lemma same (g : Cell P j) {t : K}
    (hi : Price (3*Jj) (K.sin (t - P.g.q i)))
    (hj : Price (3*Jj) (K.sin (t - P.g.q j))) : i = j := by
  by_contra ne
  obtain ⟨nz, sep⟩ := h.valid.choose_spec.reg.apart h.present g.present ne
  have low := sep.inv (inv_ne_zero nz)
  rw [inv_inv] at low
  exact low ((sin_chain (sin_rev hi) hj).high (by price []))

lemma coarse {t : K} (hi : Price (U P i) (K.sin (t - P.g.q i))) :
    Price (3*Jj) (K.sin (t - P.g.q i)) :=
  hi.mono (by price [h.deep])

end Cell

namespace Live
variable (h : Live P r)
include h

lemma shot : (P.c r.i).Shot r.w := h.active.shot

lemma eligible : (P.c r.i).Eligible (P.useExt r.i) r.key :=
  ⟨h.shot, fun he => Plan.useExt_true.mpr (h.active.extension he)⟩

lemma eligible' : (P.c r.i).Eligible (decide (r.i = 0)) r.key :=
  ⟨h.shot, fun he => decide_eq_true (h.active.extension he).2⟩

lemma span : ExactPrice (E P r) ((P.c r.i).span r.w) :=
  exact_ord (h.basic.span_pos h.shot).ne'

lemma rate : -2*P.p ≤ E P r := (h.canopy.fits.upper_span h.shot).le h.span.low

lemma hot : E P r < -P.p := by
  have v := h.span.price.le (h.basic.lower_span h.canopy.fits h.shot)
  price [v, h.tier.2]

lemma F (φ : K) : ExactPrice (E P r) ((row P r).F φ) :=
  h.basic.exact_row_F h.shot h.span _ _

lemma G (φ : K) : ExactPrice (E P r) ((row P r).G φ) :=
  h.basic.exact_G h.shot h.span φ

lemma tau : Price 0 (row P r).τ :=
  h.basic.price_row_tau h.shot _

lemma theta_close : Price (U P r.i) (theta P r - P.g.q r.i) := by
  rw [theta, add_sub_cancel_left]
  exact (h.scale.price.mul h.tau).mono (add_zero _).ge

lemma co_or_center {t : K} (ht : Price (U P r.i) (K.sin (t - theta P r))) :
    Price (U P r.i) (K.sin (t - P.g.q r.i)) :=
  sin_chain ht h.theta_close.sin_of

lemma width_theta : Price (U P r.i) (P.s.L (theta P r)) :=
  h.width_le h.theta_close.sin_of le_rfl

end Live

/-! ### One atom -/

namespace Through
variable (h : Through P x r ξ)
include h

lemma null : Null x ξ := h.atom.null
lemma tan : Tan x ξ := h.null.tan
lemma sync : Price (-P.p) (D x (theta P r) ξ) := h.atom.sync

lemma spin : ExactPrice (E P r) (J x ξ) := by
  obtain ⟨φ, a⟩ := h.atom.aim
  exact (((h.G φ).smul (exact_axis _)).atPrice (add_zero _)).also (a.spin.high h.hot)

lemma energy : ExactPrice (E P r - U P r.i) ξ.1 :=
  let ⟨φ, a⟩ := h.atom.aim
  (exact_mul_iff h.scale).mp ((h.F φ).also (a.energy.high h.hot))

lemma cov_price : Price (E P r - U P r.i) ξ := h.null.price_iff.mpr h.energy.price

lemma w_price (σ : Dir) : Price (E P r - U P r.i) (w x σ ξ) :=
  h.tan.price_w h.cov_price σ

lemma w_dom (hd : Dominates x ξ σ) :
    ExactPrice (E P r - U P r.i) (w x σ ξ) :=
  exact_dom h.null hd h.energy

lemma s_ne : s x ≠ 0 := fun hx => h.spin.ne_zero (J_of_pole hx _)

lemma radius : ExactPrice (S x) (s x) := exact_ord h.s_ne

lemma radius_nonneg : 0 ≤ S x := (price_s x).le h.radius.low

lemma radius_le : S x ≤ U P r.i := by
  have v := (price_J h.radius.price h.cov_price.2).le h.spin.low
  karith [v]

lemma co_theta (hd : Dominates x ξ σ) :
    Price (U P r.i) (K.sin (co x σ - theta P r)) := by
  have v := (h.null.price_D_iff hd h.spin.price).mp (h.sync.mono h.hot.le)
  rw [mul_comm] at v
  exact pricedK h.energy v (sub_add_cancel ..).le

lemma co_phase (hd : Dominates x ξ σ) :
    Price (U P r.i) (K.sin (co x σ - P.g.q r.i)) :=
  h.co_or_center (h.co_theta hd)

lemma time_phase : Price (S x) (K.sin (x.1 - P.g.q r.i)) := by
  obtain ⟨σ, hd⟩ := exists_dominates x ξ
  apply sin_chain _ ((h.co_phase hd).mono h.radius_le)
  rw [sin_sub_co]
  exact (σ.price_val.mul h.radius.price).mono (zero_add _).ge

lemma time_width : Price (S x) (P.s.L x.1) :=
  h.width_le h.time_phase h.radius_le

lemma not_core : ¬ Core P.s.L x :=
  (not_core_iff h.width h.radius).mpr h.time_width

lemma co_width (σ : Dir) : Price (S x) (P.s.L (co x σ)) :=
  h.width.price_co h.radius.price h.time_width σ

lemma view_price : Price (E P r) (view P.s.L P.p x ξ) :=
  h.null.price_view_of h.width h.pos h.spin.price (h.sync.mono h.hot.le)
    ((h.width_theta.mul h.energy.price).mono (by karith))

lemma not_low : ¬ Price (-P.p) (view P.s.L P.p x ξ) := fun v =>
  h.spin.low ((price_J_of_view h.width v).high h.hot)

lemma w_rate (σ : Dir) : Price (E P r) (P.s.L (co x σ) * w x σ ξ) := by
  by_cases hx : Rim P.s.L P.p x
  · rw [price_mul_iff_of_ratio (h.width.ne _) (hx.exact_co_rel h.width h.pos σ)]
    have e := ((price_view_rim h.width h.pos hx).mp h.view_price).2
    exact e.of_abs_le (by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h.null.abs_w_le _) (abs_nonneg _))
  exact h.tan.price_w_of_view h.width hx h.view_price σ

end Through

lemma Ready.hit_pair (h : Ready P) (x : KESU) :
    ∃ i j, ∀ l, Hit P x l → l = i ∨ l = j := by
  have v (σ : Dir) : ∃ i, ∀ {r ξ}, Atom P x r ξ → Dominates x ξ σ → r.i = i := by
    by_cases e : ∃ r ξ, Atom P x r ξ ∧ Dominates x ξ σ
    · obtain ⟨r, ξ, a, ha⟩ := e
      refine ⟨r.i, fun b hb => ?_⟩
      have l := h.through b
      have m := h.through a
      exact l.same m.toCell (l.coarse (l.co_phase hb)) (m.coarse (m.co_phase ha))
    · exact ⟨0, fun b hb => (e ⟨_, _, b, hb⟩).elim⟩
  obtain ⟨i, hi⟩ := v .plus
  obtain ⟨j, hj⟩ := v .minus
  refine ⟨i, j, ?_⟩
  rintro l ⟨_, ξ, a, rfl⟩
  obtain ⟨_|_, hd⟩ := exists_dominates x ξ
  · exact .inl (hi a hd)
  · exact .inr (hj a hd)

lemma Through.isolate (h : Through P x r ξ) (hx : 3*Jj ≤ S x)
    (hi : Hit P x i) : i = r.i := by
  obtain ⟨_, _, a, rfl⟩ := hi
  have g := h.through a
  exact g.same h.toCell (g.time_phase.mono hx) (h.time_phase.mono hx)

end

/-! ### Difference estimates -/

/-- Price a, with an additional gain of p on the difference. -/
structure Drift (p a : ℝ) {A : Type} [Prices A] [Sub A] (x y : A) : Prop where
  left : Price a x
  right : Price a y
  step : Price (a+p) (y-x)

namespace Drift

variable {p a b : ℝ}

section
variable {A : Type} [Prices A] [AddCommGroup A] {x y u v : A}

lemma mono (h : Drift p a x y) (e : b ≤ a) : Drift p b x y :=
  ⟨h.left.mono e, h.right.mono e, h.step.mono (by karith [e])⟩

lemma diff (h : Drift p 0 x y) : Price p (y-x) :=
  h.step.mono (zero_add _).ge

lemma base (hx : Price 0 x) (hy : Price 0 y) (hs : Price p (y-x)) :
    Drift p 0 x y :=
  ⟨hx, hy, hs.mono (zero_add _).le⟩

variable [PriceGroup A]

lemma refl (hx : Price a x) : Drift p a x x :=
  ⟨hx, hx, by rw [sub_self]; exact .zero⟩

lemma of_step (hp : 0 ≤ p) (hx : Price a x) (hs : Price (a+p) (y-x)) :
    Drift p a x y :=
  ⟨hx, hx.also (hs.mono (le_add_of_nonneg_right hp)), hs⟩

lemma symm (h : Drift p a x y) : Drift p a y x :=
  ⟨h.right, h.left, h.step.sub_symm⟩

lemma exact_right (h : Drift p a x y) (hp : 0 < p) (hx : ExactPrice a x) :
    ExactPrice a y :=
  hx.also (h.step.high (lt_add_of_pos_right _ hp))

lemma neg (h : Drift p a x y) : Drift p a (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg]; exact h.step.sub_symm⟩

lemma add (h : Drift p a x y) (g : Drift p a u v) : Drift p a (x+u) (y+v) :=
  ⟨h.left.add g.left, h.right.add g.right,
   by rw [add_sub_add_comm]; exact h.step.add g.step⟩

lemma sub (h : Drift p a x y) (g : Drift p a u v) : Drift p a (x-u) (y-v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

variable [Zoom] [Module K A] [PriceSMul K A] {r t : K}

lemma smul (h : Drift p a r t) (g : Drift p b x y) :
    Drift p (a+b) (r • x) (t • y) := by
  refine ⟨h.left.smul g.left, h.right.smul g.right, .sub_trans (b := t • x) ?_ ?_⟩
  · rw [← smul_sub]
    exact (h.right.smul g.step).mono (add_assoc ..).le
  · rw [← sub_smul]
    exact (h.step.smul g.left).mono (add_right_comm ..).le

end

variable [Zoom] {x y z t : K} {u u' v v' : Vec} {r r' s s' : Vec4}

lemma mul (h : Drift p a x y) (g : Drift p b z t) :
    Drift p (a+b) (x*z) (y*t) := h.smul g

lemma inv (h : Drift p a x y) (hp : 0 < p) (hx : ExactPrice a x) :
    Drift p (-a) x⁻¹ y⁻¹ := by
  have hy := h.exact_right hp hx
  refine ⟨hx.low.inv, hy.low.inv, ?_⟩
  rw [inv_sub_inv hy.ne_zero hx.ne_zero]
  exact (h.step.sub_symm.div (hy.low.mul hx.low)).mono (by karith)

lemma sin (h : Price p (y-x)) : Drift p 0 (K.sin x) (K.sin y) :=
  base (.sin _) (.sin _) h.sin_sub

lemma cos (h : Price p (y-x)) : Drift p 0 (K.cos x) (K.cos y) :=
  base (.cos _) (.cos _) h.cos_sub

lemma dot (h : Drift p a u u') (g : Drift p b v v') :
    Drift p (a+b) (u ⬝ᵥ v) (u' ⬝ᵥ v') := by
  refine ⟨h.left.kdot g.left, h.right.kdot g.right, .sub_trans (b := u' ⬝ᵥ v) ?_ ?_⟩
  · rw [← dotProduct_sub]
    exact (h.right.kdot g.step).mono (add_assoc ..).le
  · rw [← sub_dotProduct]
    exact (h.step.kdot g.left).mono (add_right_comm ..).le

lemma cross (h : Drift p a u u') (g : Drift p b v v') :
    Drift p (a+b) (cross3 u v) (cross3 u' v') := by
  refine ⟨h.left.kcross3 g.left, h.right.kcross3 g.right, .sub_trans (b := cross3 u' v) ?_ ?_⟩
  · rw [← kcross3_sub]
    exact (h.right.kcross3 g.step).mono (add_assoc ..).le
  · rw [← sub_kcross3]
    exact (h.step.kcross3 g.left).mono (add_right_comm ..).le

lemma re (h : Drift p a r r') : Drift p a (reQ r) (reQ r') :=
  ⟨h.left.reQ, h.right.reQ, h.step.reQ⟩

lemma im (h : Drift p a r r') : Drift p a (imQ r) (imQ r') :=
  ⟨h.left.imQ, h.right.imQ, h.step.imQ⟩

lemma pack (h : Drift p a u v) (g : Drift p a x y) :
    Drift p a (packQ u x) (packQ v y) :=
  ⟨h.left.packQ g.left, h.right.packQ g.right,
   by rw [← kpackQ_sub]; exact h.step.packQ g.step⟩

lemma conjQ (h : Drift p a r r') : Drift p a (kconjQ r) (kconjQ r') :=
  h.im.neg.pack h.re

lemma mulQ (h : Drift p a r r') (g : Drift p b s s') :
    Drift p (a+b) (kmulQ r s) (kmulQ r' s') :=
  (((h.re.smul g.im).add ((g.re.smul h.im).mono (add_comm ..).le)).add
    (h.im.cross g.im)).pack ((h.re.mul g.re).sub (h.im.dot g.im))

lemma rotation {q q' : KS3} (h : Price p (q'.1 - q.1)) (i : Fin 3) :
    Price p (KS3.rotate q' i - KS3.rotate q i) := by
  intro j
  have g := base (KSph.exactPrice_val _).price (KSph.exactPrice_val _).price h
  have e : Price 0 (Pi.single j 1 : Vec) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact (((g.mulQ (.refl (e.packQ .zero))).mulQ g.conjQ).mono (by karith)).im.diff i

lemma lon {q q' : KS3} (h : Price p (q'.1 - q.1)) (φ z : K) :
    Price p ((Pack.lon q' φ z).1 - (Pack.lon q φ z).1) := by
  intro i
  change Price _ (KS3.rotate q' i ⬝ᵥ (KS2.longitude φ z).1 -
    KS3.rotate q i ⬝ᵥ (KS2.longitude φ z).1)
  rw [← sub_dotProduct]
  exact ((rotation h i).kdot (KSph.exactPrice_val _).price).mono (add_zero _).ge

end Drift

/-! ### Tiny data changes -/

section
variable [Zoom] {x : KESU} {ξ : Cov} {θ θ' : K} {a p : ℝ}

lemma drift_mom (h : Price a ξ) (g : Price p (θ'-θ)) :
    Drift p a (mom x θ ξ) (mom x θ' ξ) := by
  have d : Price p ((x.1-θ')-(x.1-θ)) :=
    by rw [sub_sub_sub_cancel_left]; exact g.sub_symm
  exact (((Drift.cos d).smul (.refl h.2)).add
    ((((Drift.sin d).mul (.refl h.1)).smul
      (.refl (KSph.exactPrice_val x.2).price)).mono (add_zero _).ge)).mono (zero_add _).ge

end

section
variable [Request] [Design] [Block] [Loom] {P Q : Plan} {r : Ray} {x : KESU} {ξ : Cov}

lemma Through.tiny (h : Through P x r ξ)
    (le : P.p ≤ Q.p) (act : Active Q r)
    (eu : Price P.p ((Q.g.u r.i - P.g.u r.i) / P.g.u r.i))
    (eq : Price P.p ((Q.g.q r.i - P.g.q r.i) / P.g.u r.i))
    (er : Price P.p ((row Q r).r.1 - (row P r).r.1))
    (et : Price P.p ((row Q r).τ - (row P r).τ))
    (ef : ∀ φ, Price (-P.p) ((row Q r).F φ - (row P r).F φ))
    (eg : ∀ φ, Price (-P.p) ((row Q r).G φ - (row P r).G φ)) :
    Atom Q x r ξ := by
  rw [h.scale.div_price_iff, add_comm] at eu eq
  have du := Drift.of_step h.pos.le h.scale.price eu
  have dt := Drift.of_step h.pos.le h.tau (et.mono (zero_add _).le)
  have dθ : Price (U P r.i + P.p) (theta Q r-theta P r) := by
    rw [theta, theta, add_sub_add_comm]
    exact eq.add ((du.mul dt).step.mono (by rw [add_zero]))
  have we : -P.p ≤ -2*P.p + P.p := by karith
  have we' : -P.p ≤ U P r.i + (E P r - U P r.i) + P.p := by karith [h.rate]
  obtain ⟨φ, a⟩ := h.atom.aim
  refine ⟨act, h.null, Price.mono (h.sync.also ?_) (neg_le_neg le), φ,
    Price.mono ?_ (neg_le_neg le), Price.mono ?_ (neg_le_neg le), Price.mono ?_ (neg_le_neg le)⟩
  · exact (drift_mom h.cov_price dθ (x := x)).re.step.mono (by karith [we'])
  · exact ((du.mul (.refl h.cov_price.1)).step.mono we').sub_trans
      (a.energy.sub_trans (ef φ).sub_symm)
  · have g := Drift.of_step h.pos.le ((h.G φ).price.mono h.rate)
      ((eg φ).mono (by karith))
    have z := Drift.base (exact_axis _).price (exact_axis _).price (Drift.lon er 0 1)
    exact a.spin.sub_trans ((g.smul z).step.mono (by rw [add_zero]; exact we)).sub_symm
  · have angle : Price P.p (theta Q r - theta P r) := dθ.mono (by price [h.deep])
    have f := Drift.of_step h.pos.le ((h.F φ).price.mono h.rate)
      ((ef φ).mono (by karith))
    have z := Drift.base (exact_head _ φ).price (exact_head _ φ).price (Drift.lon er φ 0)
    exact ((du.smul (drift_mom h.cov_price angle (x := x)).im).step.mono we').sub_trans
      (a.vector.sub_trans ((f.smul z).step.mono (by rw [add_zero]; exact we)).sub_symm)

lemma Ready.tiny_mode (h : Ready P) (g : Ready Q) (tier : Q.p = P.p)
    (strip : ∀ t, Price 0 (Q.s.L t / P.s.L t))
    (hi : P.g.u 0 ≠ 0) (eu : ExactPrice (U P 0) (Q.g.u 0))
    (eq : Price P.p ((Q.g.q 0-P.g.q 0)/P.g.u 0))
    {j : Clr} (jp : (P.c 0).flag j ≠ 0) (jq : (Q.c 0).flag j ≠ 0)
    (ef : (Q.c 0).f = (P.c 0).f) (he : P.ext = true) :
    Q.ext = true := by
  have l := h.cell hi
  rw [l.scale.div_price_iff] at eq
  rw [h.mode hi j jp, Plan.Switch, l.scale.div_price_iff] at he
  rw [g.mode eu.ne_zero j jq, Plan.Switch, eu.div_price_iff, tier, ef, mul_comm]
  rw [mul_comm] at he
  apply shrink_mul (h.width.ne _) (strip _)
  exact h.width.price_mul_of_sin he
    ((eq.sin_of.mul (l.canopy.fits.upper jp)).mono (by karith))

lemma canopy_tweak {C D : Canopy} (fl : D.flag = C.flag)
    (t : D.τ = C.τ) (b : D.b = C.b) (f : D.f = C.f) :
    D = { C with frm := D.frm } := by
  cases C; cases D
  cases fl; cases t; cases b; cases f
  rfl

lemma Ready.tiny_refine (h : Ready P) (g : Ready Q)
    (tier : Q.p = P.p) (strip : ∀ t, Price 0 (Q.s.L t / P.s.L t))
    (warm : Plan.Warmer Q.heat P.heat)
    (small : ∀ i, P.g.u i ≠ 0 → (∃ j, (P.c i).flag j ≠ 0) →
      Price P.p ((Q.g.u i - P.g.u i) / P.g.u i) ∧
      Price P.p ((Q.g.q i - P.g.q i) / P.g.u i) ∧
      Price P.p ((Q.c i).frm.1 - (P.c i).frm.1) ∧
      (Q.c i).flag = (P.c i).flag ∧
      (Q.c i).τ = (P.c i).τ ∧ (Q.c i).b = (P.c i).b ∧ (Q.c i).f = (P.c i).f) :
    Q.Refines P := by
  refine ⟨tier, strip, warm, ?_⟩
  intro x r ξ a
  have l := h.through a
  obtain ⟨j, hj⟩ := l.shot.2
  have jp := hj.2.1
  have hi := l.present
  obtain ⟨eu, eq, er, fl, et, eb, ef⟩ := small _ hi ⟨j, jp⟩
  have tw := canopy_tweak fl et eb ef
  have us := l.scale.also ((l.scale.div_price_iff.mp eu).high (lt_add_of_pos_left _ h.pos))
  have act : Active Q r := by
    refine ⟨us.ne_zero, ?_, ?_⟩
    · rw [tw]; exact l.shot
    intro he
    obtain ⟨ep, h0⟩ := l.active.extension he
    rw [h0] at hi jp us eq fl ef
    exact ⟨h.tiny_mode g tier strip hi us eq jp (by rwa [fl]) ef ep, h0⟩
  have price_self_sub {p : ℝ} (x : K) : Price p (x-x) := by rw [sub_self]; exact .zero
  refine l.tiny tier.ge act eu eq er ?_ (fun _ => ?_) (fun _ => ?_)
  all_goals
    rw [row, row, tw]
    exact price_self_sub _

end

/-! ### Sliding an atom

Across a box we can keep *both* polar longitudinal components
exactly, since we let the angular momentum change too. -/

section
variable [Zoom]
variable {u v j : Vec} {a b p : ℝ}

lemma price_unit_vec (h : u ⬝ᵥ u = 1) : Price 0 u :=
  (KSph.exactPrice_val (⟨u, h⟩ : KS2)).price

/-- A small transport between angular tangent planes. -/
lemma drift_tangent (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hu' : u ⬝ᵥ j = 0)
    (hj : Price a j) (hp : 0 < p) (d : Price p (v-u)) :
    ∃ k, v ⬝ᵥ k = 0 ∧ k ⬝ᵥ k = j ⬝ᵥ j ∧ Drift p a j k := by
  have pu := price_unit_vec hu
  have pv := price_unit_vec hv
  let t := (v ⬝ᵥ j)/(v ⬝ᵥ (u+v))
  have e : ExactPrice 0 (v ⬝ᵥ (u+v)) := by
    refine exactPrice_two.also ?_
    have id : v ⬝ᵥ (u+v) - 2 = v ⬝ᵥ (u-v) := by
      rw [dotProduct_add, dotProduct_sub, hv]
      karith
    rw [id]
    exact (pv.kdot d.sub_symm).high (by rwa [zero_add])
  have ht : Price (a+p) t := by
    have r := d.kdot hj
    rw [sub_dotProduct, hu', sub_zero] at r
    exact (r.div e.low).mono (by rw [sub_zero, add_comm p])
  have main : t * (v ⬝ᵥ (u+v)) = v ⬝ᵥ j := div_mul_cancel₀ _ e.ne_zero
  refine ⟨j - t • (u+v), ?_, ?_, Drift.of_step hp.le hj ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, main, sub_self]
  · have w : (u+v) ⬝ᵥ (u+v) = 2 * (v ⬝ᵥ (u+v)) := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm u v, hu, hv]
      karith
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, dotProduct_comm j (u+v), w, add_dotProduct, hu']
    simp only [smul_eq_mul]
    karith [main*t]
  · rw [sub_sub_cancel_left]
    exact ((ht.smul (pu.add pv)).mono (add_zero _).ge).neg

/-- Sliding at fixed w. -/
lemma drift_null {x y : KESU} {ξ : Cov} (h : Null x ξ) (sx : ExactPrice b (s x))
    (hj : Price a (J x ξ)) (hp : 0 < p)
    (ds : Drift p b (s x) (s y)) (dn : Price p (n y - n x)) :
    ∃ η, Null y η ∧ (∀ σ, w y σ η = w x σ ξ) ∧ Drift p a (J x ξ) (J y η) := by
  have sy := (ds.exact_right hp sx).ne_zero
  obtain ⟨k, hk, eq, dk⟩ := drift_tangent (dot_n sx.ne_zero) (dot_n sy) (dot_J ..) hj hp dn
  let c := s y / s x
  let l := c • k
  have hl : n y ⬝ᵥ l = 0 := by
    rw [show l = c • k from rfl, dotProduct_smul, hk, smul_zero]
  let η := polar y (fun σ => w x σ ξ) l
  have wη (σ : Dir) : w y σ η = w x σ ξ := w_polar sy _ _ _
  have jη : J y η = l := J_polar_mk sy _ hl
  refine ⟨η, ?_, wη, ?_⟩
  · refine ((tan_polar sy _ _).null_iff sy .plus).mpr ?_
    change J y η ⬝ᵥ J y η = 4 * s y ^ 2 * w y .plus η * w y (-Dir.plus) η
    have e : c*s x = s y := div_mul_cancel₀ _ sx.ne_zero
    rw [wη, wη, jη, show l = c • k from rfl, dotProduct_smul, smul_dotProduct,
      eq, h.cone .plus, smul_eq_mul, smul_eq_mul, ← e]
    karith
  · rw [jη]
    have d := (ds.mul (.refl sx.low.inv)).smul dk
    rw [mul_inv_cancel₀ sx.ne_zero, one_smul, ← div_eq_mul_inv] at d
    exact d.mono (by rw [add_neg_cancel, zero_add])

/-- Width change times frequency. -/
lemma Width.tick {L : K → K} (h : Width L) {x y z : K}
    (hz : Price a (L x * z)) (d : Price p ((y-x)/L x)) :
    Price (p+a) (L y * z - L x * z) := by
  have v := (h.price_rel d).mul hz
  rw [← mul_assoc, div_mul_cancel₀ _ (h.ne _)] at v
  rwa [← sub_mul]

end

namespace Through
variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {x y : KESU} {r : Ray} {ξ η : Cov}
variable (h : Through P x r ξ) (adj : Adj P.s.L P.p x y)
include h adj

lemma drift_s : Drift P.p (S x) (s x) (s y) :=
  .of_step h.pos.le h.radius.price ((adj.price_s h.width h.co_width).mono (add_comm ..).ge)

lemma drift_D (t : Tan y η) (e : ∀ σ, w y σ η = w x σ ξ) (θ : K) :
    Price (-P.p) (D y θ η - D x θ ξ) := by
  have step (σ : Dir) : Price (-P.p)
      (K.sin (co y σ - θ)*w y σ η - K.sin (co x σ - θ)*w x σ ξ) := by
    obtain ⟨b, hb⟩ := h.width.exactAt (co x σ)
    have dp := adj.price_co h.width hb.price
    have dp' : Price (P.p+b) ((co y σ - θ) - (co x σ - θ)) :=
      by rwa [sub_sub_sub_cancel_right]
    rw [e, ← sub_mul]
    exact (dp'.sin_sub.mul ((price_mul_iff hb).mp (h.w_rate σ))).mono (by karith [h.rate])
  rw [t.D_pair θ .plus, h.tan.D_pair θ .plus, add_sub_add_comm]
  exact (step _).add (step _)

lemma drift_H (t : Tan y η) (e : ∀ σ, w y σ η = w x σ ξ)
    (dj : Drift P.p (E P r) (J x ξ) (J y η)) (θ : K) :
    Drift P.p (E P r - U P r.i) (H x θ ξ) (H y θ η) := by
  have ds := h.drift_s adj
  have dn := Drift.base (price_n x) (price_n y) (adj.price_n h.not_core)
  have ct := Drift.cos (show Price P.p ((y.1-θ)-(x.1-θ)) by
    rw [sub_sub_sub_cancel_right]
    exact (adj.price_time h.width (fun σ => h.width.price _)).mono (add_zero _).ge)
  have step (σ : Dir) := (Drift.cos (show Price P.p ((co y σ-θ)-(co x σ-θ)) by
    rw [sub_sub_sub_cancel_right]
    exact (adj.price_co h.width (h.width.price (co x σ))).mono (add_zero _).ge)).mul
      (.refl (h.w_price σ))
  rw [h.tan.H_pair h.s_ne θ .plus, t.H_pair (ds.exact_right h.pos h.radius).ne_zero θ .plus,
    e, e, div_eq_mul_inv, div_eq_mul_inv]
  exact ((((Drift.refl Dir.plus.price_val).mul ((step _).sub (step _))).smul dn).mono
    (by karith)).add
    (((ct.mul (ds.inv h.pos h.radius)).smul (dj.cross dn)).mono (by karith [h.radius_le]))

lemma slide :
    ∃ η, Atom P y r η ∧
      Price (-P.p) (view P.s.L P.p y η - view P.s.L P.p x ξ) := by
  obtain ⟨η, ny, e, dj⟩ := drift_null h.null h.radius h.spin.price h.pos (h.drift_s adj)
    (adj.price_n h.not_core)
  have j := dj.step.mono (show -P.p ≤ _ by karith [h.rate])
  have en : η.1 = ξ.1 := by rw [← w_pair y .plus η, e, e, w_pair]
  refine ⟨η, ⟨h.active, ny, h.sync.also (h.drift_D adj ny.tan e _), ?_⟩, ?_⟩
  · obtain ⟨φ, a⟩ := h.atom.aim
    have v := (Drift.refl h.scale.price).smul (h.drift_H adj ny.tan e dj (theta P r))
    exact ⟨φ, by rw [en]; exact a.energy, j.sub_trans a.spin,
      (v.step.mono (show -P.p ≤ _ by karith [h.rate])).sub_trans a.vector⟩
  · have yc := adj.polar_right h.width h.pos h.not_core
    have we : -P.p ≤ P.p + E P r := by karith [h.rate]
    by_cases hr : Rim P.s.L P.p x
    · rw [view_rim_of h.not_core hr, view_rim_of yc (adj.rim_right h.width h.pos hr), en]
      have v := ((price_view_rim h.width h.pos hr).mp h.view_price).2
      exact ⟨⟨(h.width.tick v (adj.price_mid h.width h.pos hr)).mono we,
        Price.zero.sub .zero⟩, Price.zero.sub .zero, j⟩
    · rw [view_polar h.not_core hr, view_polar yc ((adj.rim_iff h.width h.pos).not.mp hr)]
      refine ⟨Price.zero.sub .zero, fun σ => ?_, j⟩
      change Price _ (P.s.L (co y σ) * w y σ η - P.s.L (co x σ) * w x σ ξ)
      rw [e]
      exact (h.width.tick (h.w_rate σ) (adj.price_rel h.width σ)).mono we

end Through
end Echo.Rays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
