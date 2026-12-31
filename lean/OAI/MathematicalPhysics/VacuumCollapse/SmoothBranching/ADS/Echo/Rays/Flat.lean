module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy.EchoRaysConic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Near-site echoes — exact flat algebra

Here we are in a single site's neighborhood. Towards the collapse
(null test) we need a finer model than just the bands (ADS qecho,
near tests).

Also includes the complete primary cell argument.

In our flat variables the null condition is **exact**, as is the change
of coordinates between the energy pencil with axial intercept and the
pair of null frequencies. Errors enter in interfacing to atom conditions,
but with the available price buffer replace the latter by flat conditions
equivalently, not just implications.

In these units X and signed radius r may be unbounded; one of the
characteristic distances `d` is always bounded. Thus in addition to
X we use `z`, the squared radius minus squared time, also at most
linearly large.

Then a stamp (energy, intercept, angular momentum) has an incidence
polynomial `quad` linear in X and z. We can realize a stamp or see it
via the box frequency view, which is a potentially weaker measurement
in the primary cell due to the strip widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc Wave

section
variable [Request] [Design] [Block]

lemma close_sign {x : K} {a : ℝ} (h : Price a (x^2-1)) :
    ∃ σ : Dir, Price a (x - σ.val) := by
  rcases price_sign h with v|v
  · exact ⟨.plus, v⟩
  · exact ⟨.minus, by rwa [Dir.val_minus, sub_neg_eq_add]⟩

lemma exact_cos {x : K} {a : ℝ} (h : Price a (K.sin x)) (ha : 0 < a) :
    ExactPrice 0 (K.cos x) := by
  have eq : K.cos x ^ 2 - 1 = -(K.sin x * K.sin x) := by karith [K.sin_sq_add_cos_sq x]
  obtain ⟨σ, v⟩ := close_sign (show Price (a+a) (K.cos x ^ 2 - 1) by rw [eq]; exact (h.mul h).neg)
  exact σ.exactPrice_val.also (v.high (add_pos ha ha))

lemma Drift.square {x y : K} {a p : ℝ} (h : Drift p a x y) :
    Drift p (a+a) (x^2) (y^2) := by
  rw [sq, sq]; exact h.mul h

end

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {i : Site} {x : KESU} {σ : Dir} {ξ : Cov}

/-- Close to a single site. -/
structure Close (P : Plan) (x : KESU) (i : Site) : Prop extends Cell P i where
  witness : ∃ l ξ, Through P x (tag i l) ξ
  near : ¬ Far P x i

lemma Ready.dichotomy (h : Ready P) (x : KESU) :
    Away P x ∨ ∃ i, Close P x i := by
  by_cases hx : Away P x
  · exact .inl hx
  simp only [Away, not_forall] at hx
  obtain ⟨_, ⟨r, _, a, rfl⟩, near⟩ := hx
  have t := h.through a
  exact .inr ⟨_, t.toCell, ⟨r.key, _, t⟩, near⟩

namespace Close
variable (c : Close P x i)

/-- Price of signed radius (nonpositive). -/
def ρ (_ : Close P x i) : ℝ := S x - U P i

lemma nonpos : c.ρ ≤ 0 := by
  obtain ⟨_, _, t⟩ := c.witness
  exact sub_nonpos.mpr t.radius_le

include c

lemma not_core : ¬ Core P.s.L x := by
  obtain ⟨_, _, t⟩ := c.witness
  exact t.not_core
lemma not_rim : ¬ Rim P.s.L P.p x := fun hr => c.near (c.far_rim hr)

lemma depth : 3*Jj < S x := by
  have g : U P i < S x + 2*P.p := lt_of_not_ge c.near
  price [c.deep, g, c.tier.2]

lemma isolate {j : Site} (h : Hit P x j) : j = i := by
  obtain ⟨_, _, t⟩ := c.witness
  exact t.isolate c.depth.le h

lemma time_phase : Price (S x) (K.sin (x.1 - P.g.q i)) := by
  obtain ⟨_, _, t⟩ := c.witness
  exact t.time_phase

lemma radius : ExactPrice (S x) (s x) := by
  obtain ⟨_, _, t⟩ := c.witness
  exact t.radius

lemma co_width (σ : Dir) : Price (S x) (P.s.L (co x σ)) := by
  obtain ⟨_, _, t⟩ := c.witness
  exact t.co_width σ

lemma co_phase (σ : Dir) : Price (S x) (K.sin (co x σ - P.g.q i)) := by
  refine sin_chain (sin_rev ?_) c.time_phase
  rw [sin_sub_co]
  exact (σ.price_val.mul c.radius.price).mono (zero_add _).ge

lemma coarse_phase (σ : Dir) : High (3*Jj) (K.sin (co x σ - P.g.q i)) :=
  (c.co_phase σ).high c.depth

lemma site_of_radial (hz : P.g.u 0 ≠ 0) (e : K.sin (co x σ - P.g.q 0) = 0) : i = 0 :=
  c.same (c.cell hz) ((c.co_phase σ).mono c.depth.le) (by rw [e]; exact .zero)

/-! ### Flat parameters -/

lemma pole_exists : ∃ σ : Dir, Price P.p (KESU.z x - σ.val) :=
  close_sign (by
    rw [show KESU.z x ^ 2 - 1 = -(s x * s x) by karith [sq_s_add_sq_z x]]
    exact ((c.radius.price.mul c.radius.price).mono (by price [c.tier.2, c.depth])).neg)

def pole : K := c.pole_exists.choose.val
lemma price_pole : Price P.p (KESU.z x - c.pole) := c.pole_exists.choose_spec
lemma sq_pole : c.pole^2 = 1 := Dir.val_sq _
lemma exact_pole : ExactPrice 0 c.pole := Dir.exactPrice_val _

def k : K := c.pole * K.cos (x.1 - P.g.q i)
def r : K := c.pole * s x / P.g.u i
def X : K := (KESU.z x * K.sin (x.1 - P.g.q i)) / (P.g.u i * c.k)
def z : K := c.r^2 - c.X^2
def d (σ : Dir) : K := c.X - σ.val * c.r

lemma exact_k : ExactPrice 0 c.k :=
  c.exact_pole.red_mul (exact_cos c.time_phase (by price [c.depth]))

lemma exact_uk : ExactPrice (U P i) (P.g.u i * c.k) :=
  (c.scale.mul c.exact_k).atPrice (add_zero _)

lemma exact_r : ExactPrice c.ρ c.r :=
  ((c.exact_pole.mul c.radius).atPrice (zero_add _)).div c.scale

lemma ne_r : c.r ≠ 0 := c.exact_r.ne_zero

lemma price_X : Price c.ρ c.X :=
  let h := exact_z (c.radius.price.high (by price [c.depth]))
  ((h.price.mul c.time_phase).mono (zero_add _).ge).div c.exact_uk.low

lemma price_d (σ : Dir) : Price c.ρ (c.d σ) :=
  c.price_X.sub ((σ.price_val.mul c.exact_r.price).mono (zero_add _).ge)

lemma clear_r : c.r * P.g.u i = c.pole * s x := div_mul_cancel₀ _ c.present

lemma k_pole : c.k * c.pole = K.cos (x.1 - P.g.q i) := by
  rw [k]
  karith [c.sq_pole * K.cos (x.1 - P.g.q i)]

lemma co_id (σ : Dir) : K.sin (co x σ - P.g.q i) = P.g.u i * c.k * c.d σ := by
  have eq : c.X * (P.g.u i * c.k) = KESU.z x * K.sin (x.1 - P.g.q i) :=
    div_mul_cancel₀ _ c.exact_uk.ne_zero
  rw [sin_co, d, ← c.k_pole]
  karith [eq, c.clear_r * (σ.val * c.k)]

lemma radial (e : K.sin (co x σ - P.g.q i) = 0) : c.d σ = 0 := by
  rw [c.co_id] at e
  exact (mul_eq_zero.mp e).resolve_left c.exact_uk.ne_zero

lemma d_pair (σ : Dir) : c.d σ * c.d (-σ) = -c.z := by
  rw [d, d, z, Dir.val_neg]
  karith [σ.val_sq * c.r^2]

lemma d_gap (σ : Dir) : c.d (-σ) - c.d σ = 2 * σ.val * c.r := by
  rw [d, d, Dir.val_neg]
  karith

lemma one_small : ∃ σ, Price 0 (c.d σ) := by
  obtain ⟨_, ξ, t⟩ := c.witness
  obtain ⟨σ, hd⟩ := exists_dominates x ξ
  exact ⟨σ, pricedK c.exact_uk (by rw [← c.co_id]; exact t.co_phase hd) (add_zero _).le⟩

lemma price_z : Price c.ρ c.z := by
  obtain ⟨σ, hd⟩ := c.one_small
  rw [← neg_neg c.z, ← c.d_pair σ]
  exact ((hd.mul (c.price_d _)).mono (zero_add _).ge).neg

lemma exact_X (hr : c.ρ < 0) : ExactPrice c.ρ c.X := by
  obtain ⟨σ, hd⟩ := c.one_small
  exact ((σ.exactPrice_val.mul c.exact_r).atPrice (zero_add _)).also (hd.high hr)

lemma one_large : ∃ σ, ExactPrice c.ρ (c.d σ) := by
  by_cases hp : Low c.ρ (c.d .plus)
  · exact ⟨_, c.price_d _, hp⟩
  have ht : High c.ρ (c.d .plus) := of_not_not hp
  refine ⟨-Dir.plus, ?_⟩
  have g := (((exactPrice_two.red_mul Dir.plus.exactPrice_val).mul c.exact_r).atPrice (zero_add _))
  rw [← c.d_gap] at g
  exact g.also (by rw [sub_sub_cancel]; exact ht)

/-! ### Strip widths -/

variable {a b : ℝ}

def ℓ (_ : Close P x i) (σ : Dir) : K := P.s.L (co x σ) / P.g.u i
def Padded : Prop := ∀ σ, Low 0 (c.ℓ σ)

lemma ne_width (σ : Dir) : c.ℓ σ ≠ 0 := div_ne_zero (c.width.ne _) c.present

lemma price_width (σ : Dir) : Price c.ρ (c.ℓ σ) := (c.co_width σ).div c.scale.low

lemma price_width_gap_of (hw : Price (U P i + a) (P.s.L (P.g.q i)))
    (hz : Price (c.ρ+a) c.z) (σ : Dir) : Price (c.ρ+a) (c.ℓ σ * c.d (-σ)) := by
  rw [ℓ, div_mul_eq_mul_div, c.scale.div_price_iff]
  apply c.width.price_mul_of_sin ((hw.mul (c.price_d _)).mono (by karith))
  rw [c.co_id, mul_assoc _ (c.d σ), c.d_pair]
  exact (c.exact_uk.price.mul hz.neg).mono (add_comm ..).ge

lemma price_width_gap (σ : Dir) : Price c.ρ (c.ℓ σ * c.d (-σ)) :=
  (c.price_width_gap_of (c.center.mono (add_zero _).le)
    (c.price_z.mono (add_zero _).le) σ).mono (add_zero _).ge

lemma d_of_width (hw : Price a (c.ℓ σ)) (ha : a ≤ 5) : Price a (c.d σ) := by
  have v := c.recover (c.coarse_phase σ) (by karith [ha]) (c.scale.div_price_iff.mp hw)
  rw [c.co_id] at v
  exact pricedK c.exact_uk v (add_comm ..).le

lemma low_leg (hd : Low 0 (c.d σ)) : Low 0 (c.ℓ σ) := by
  rintro ⟨b, hb, w⟩
  exact hd ((c.d_of_width (w.mono (min_le_left b 5)) (min_le_right ..)).high (lt_min hb (by karith)))

lemma one_low : ∃ σ, Low 0 (c.ℓ σ) := by
  obtain ⟨σ, g⟩ := c.one_large
  exact ⟨σ, c.low_leg (g.low.mono c.nonpos)⟩

lemma padded_ord (hi : i ≠ 0) : c.Padded := fun σ =>
  c.scale.div_low_zero_iff.mpr (c.low_width_ord hi (c.coarse_phase σ))

lemma width_ratio (w : Low 0 (c.ℓ σ)) : Price 0 (c.d σ / c.ℓ σ) :=
  let g := exact_ord (c.ne_width σ)
  g.div_price_zero_iff.mpr (c.d_of_width g.price ((g.price.le w).trans (by karith)))

/-! ### Stamps -/

abbrev Stamp := K × K × K

/-- Nominal leg component of a stamp. -/
def leg (σ : Dir) (m : Stamp) : K :=
  m.1 + σ.val * c.r⁻¹ * (c.X*m.1 - m.2.1)

def quad (m : Stamp) : K :=
  c.z * m.1^2 + 2*c.X*m.1*m.2.1 - m.2.1^2 - m.2.2^2

lemma leg_sum (σ : Dir) (m : Stamp) :
    c.leg σ m + c.leg (-σ) m = 2*m.1 := by
  rw [leg, leg, Dir.val_neg]; karith

lemma leg_moment (σ : Dir) (m : Stamp) :
    c.d σ * c.leg σ m + c.d (-σ) * c.leg (-σ) m = 2*m.2.1 := by
  have e : σ.val^2 * (c.r*c.r⁻¹) = 1 := by rw [Dir.val_sq, mul_inv_cancel₀ c.ne_r, one_mul]
  rw [leg, leg, d, d, Dir.val_neg]
  karith [e * (c.X*m.1-m.2.1)]

lemma r_leg (σ : Dir) (m : Stamp) :
    c.r * c.leg σ m = σ.val * (c.d (-σ) * m.1 - m.2.1) := by
  rw [leg, d, Dir.val_neg]
  karith [σ.val_sq * (c.r*m.1),
    (mul_inv_cancel₀ c.ne_r) * (σ.val*(c.X*m.1-m.2.1))]

lemma d_sum (σ : Dir) : c.d σ + c.d (-σ) = 2*c.X := by
  rw [d, d, Dir.val_neg]; karith

lemma leg_pair (σ : Dir) (m : Stamp) :
    c.r^2 * (c.leg σ m * c.leg (-σ) m) = c.quad m + m.2.2^2 := by
  rw [sq, mul_mul_mul_comm, c.r_leg, c.r_leg, Dir.val_neg, Dir.neg_neg,
    mul_mul_mul_comm, mul_neg, Dir.val_mul, quad]
  karith [c.d_sum σ * (m.1*m.2.1), c.d_pair σ * m.1^2]

lemma leg_zero (σ : Dir) : c.leg σ 0 = 0 := by simp only [leg, Prod.fst_zero, Prod.snd_zero,
  mul_zero, sub_self, add_zero]

lemma leg_sub (σ : Dir) (m n : Stamp) :
    c.leg σ (m-n) = c.leg σ m - c.leg σ n := by
  simp only [leg, Prod.fst_sub, Prod.snd_sub]; karith

lemma price_leg (σ : Dir) {m : Stamp} (hf : Price a m.1) (ha : Price a m.2.1) :
    Price a (c.leg σ m) :=
  pricedK c.exact_r (by
    rw [c.r_leg]
    exact (σ.price_val.mul (((c.price_d _).mul hf).sub (ha.mono (by karith [c.nonpos])))).mono
      (zero_add _).ge) le_rfl

lemma price_width_leg_of (σ : Dir) {m : Stamp} {t : ℝ}
    (hf : Price a m.1) (ha : Price (a+t) m.2.1)
    (hw : Price (c.ρ+t) (c.ℓ σ * c.d (-σ))) :
    Price (a+t) (c.ℓ σ * c.leg σ m) := by
  refine pricedK c.exact_r ?_ le_rfl
  rw [mul_left_comm, c.r_leg, mul_left_comm (c.ℓ σ), mul_sub, ← mul_assoc]
  exact (σ.price_val.mul (((hw.mul hf).mono (by karith)).sub ((c.price_width σ).mul ha))).mono
    (zero_add _).ge

lemma price_width_leg (σ : Dir) {m : Stamp} (hf : Price a m.1) (ha : Price a m.2.1) :
    Price a (c.ℓ σ * c.leg σ m) :=
  (c.price_width_leg_of σ hf (ha.mono (add_zero _).le)
    ((c.price_width_gap σ).mono (add_zero _).le)).mono (add_zero _).ge

/-! ### Actual components -/

def en (_ : Close P x i) (ξ : Cov) : K := P.g.u i * ξ.1
def offset (ξ : Cov) : K := c.X * c.en ξ - c.r * (P.g.u i * R x ξ)
def act (ξ : Cov) : Stamp := (c.en ξ, c.offset ξ, 0)
def V (σ : Dir) (ξ : Cov) : K := c.leg σ (c.act ξ)

lemma en_add (ξ η : Cov) : c.en (ξ+η) = c.en ξ + c.en η := mul_add ..

lemma offset_add (ξ η : Cov) : c.offset (ξ+η) = c.offset ξ + c.offset η := by
  rw [offset, c.en_add, R_add, offset, offset]; karith

lemma V_eq (σ : Dir) (ξ : Cov) :
    c.V σ ξ = P.g.u i * (2*w x σ ξ) := by
  change c.en ξ + _ * (c.X * c.en ξ - c.offset ξ) = _
  rw [offset, sub_sub_cancel, en, w]
  karith [(mul_inv_cancel₀ c.ne_r) * (σ.val * P.g.u i * R x ξ)]

lemma width_V (σ : Dir) (ξ : Cov) :
    c.ℓ σ * c.V σ ξ = 2 * (P.s.L (co x σ) * w x σ ξ) := by
  rw [c.V_eq, ℓ, ← mul_assoc, div_mul_cancel₀ _ c.present]
  karith

lemma V_add (σ : Dir) (ξ η : Cov) : c.V σ (ξ+η) = c.V σ ξ + c.V σ η := by
  rw [c.V_eq, w_add, c.V_eq, c.V_eq, mul_add, mul_add]

lemma V_pair (hn : Null x ξ) (σ : Dir) :
    c.r^2 * (c.V σ ξ * c.V (-σ) ξ) = J x ξ ⬝ᵥ J x ξ := by
  have e : (c.r*P.g.u i)^2 = s x ^ 2 := by rw [c.clear_r, mul_pow, c.sq_pole, one_mul]
  rw [c.V_eq, c.V_eq, hn.cone σ, ← e]
  karith

lemma quad_act (hn : Null x ξ) :
    c.z * c.en ξ ^ 2 + 2*c.X*c.en ξ*c.offset ξ - c.offset ξ ^ 2 -
      J x ξ ⬝ᵥ J x ξ = 0 := by
  rw [← c.V_pair hn .plus, V, V, c.leg_pair, quad, sub_add_cancel]
  exact sub_self _

/-! ### Realizing and seeing -/

structure Realize (a : ℝ) (ξ : Cov) (m : Stamp) : Prop where
  energy : Price a (c.en ξ - m.1)
  offset : Price a (c.offset ξ - m.2.1)
  spin : Price a (J x ξ - m.2.2 • axis (P.c i).frm)

structure See (ξ : Cov) (m : Stamp) : Prop where
  leg (σ : Dir) : Price (-P.p) (c.ℓ σ * (c.V σ ξ - c.leg σ m))
  spin : Price (-P.p) (J x ξ - m.2.2 • axis (P.c i).frm)

variable {c} {m m' : Stamp} {η : Cov}

lemma Realize.add (h : c.Realize a ξ m) (g : c.Realize a η m') :
    c.Realize a (ξ+η) (m+m') := by
  constructor
  · rw [c.en_add, Prod.fst_add, add_sub_add_comm]; exact h.energy.add g.energy
  · rw [c.offset_add, Prod.snd_add, Prod.fst_add, add_sub_add_comm]; exact h.offset.add g.offset
  · rw [J_add, Prod.snd_add, Prod.snd_add, add_smul, add_sub_add_comm]; exact h.spin.add g.spin

lemma realize_zero_iff :
    c.Realize a ξ 0 ↔ Price a (c.en ξ) ∧ Price a (c.offset ξ) ∧ Price a (J x ξ) := by
  constructor
  · rintro ⟨e, o, j⟩
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, sub_zero] at e o j
    exact ⟨e, o, j⟩
  · rintro ⟨e, o, j⟩
    constructor <;> simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, sub_zero] <;> assumption

lemma Realize.zero : c.Realize a 0 0 := by
  have z : R x 0 = 0 := by
    have e := R_add x 0 0
    rw [add_zero] at e; karith [e]
  have e : c.en 0 = 0 := mul_zero _
  have j : J x 0 = 0 := by
    have f := J_add x 0 0
    rw [add_zero] at f
    exact add_left_cancel (f.symm.trans (add_zero _).symm)
  rw [realize_zero_iff, Close.offset, e, z, mul_zero, mul_zero, mul_zero, sub_self, j]
  exact ⟨.zero, .zero, .zero⟩

lemma Realize.sum {ι : Type} {s : Finset ι} {f : ι → Cov} {g : ι → Stamp}
    (h : ∀ j ∈ s, c.Realize a (f j) (g j)) :
    c.Realize a (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert j s ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    exact (h j (Finset.mem_insert_self ..)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma Realize.leg (h : c.Realize a ξ m) (σ : Dir) :
    Price a (c.V σ ξ - c.leg σ m) := by
  rw [V, ← c.leg_sub]
  exact c.price_leg σ h.energy h.offset

lemma Realize.see (h : c.Realize (-P.p) ξ m) : c.See ξ m := by
  refine ⟨fun σ => ?_, h.spin⟩
  rw [V, ← c.leg_sub]
  exact c.price_width_leg σ h.energy h.offset

variable (c)
lemma see_zero_iff :
    c.See ξ 0 ↔ Price (-P.p) (view P.s.L P.p x ξ) := by
  rw [view_polar c.not_core c.not_rim]
  constructor
  · rintro ⟨l, j⟩
    rw [Prod.snd_zero, Prod.snd_zero, zero_smul, sub_zero] at j
    refine ⟨.zero, fun σ => ?_, j⟩
    specialize l σ
    rw [c.leg_zero, sub_zero, c.width_V] at l
    exact pricedK exactPrice_two l (zero_add _).le
  · rintro ⟨-, l, j⟩
    constructor
    · intro σ
      rw [c.leg_zero, sub_zero, c.width_V]
      exact (exactPrice_two.price.mul (l σ)).mono (zero_add _).ge
    · rw [Prod.snd_zero, Prod.snd_zero, zero_smul, sub_zero]; exact j

variable {c}

lemma See.slide (h : c.See ξ m)
    (e : Price (-P.p) (view P.s.L P.p x (η-ξ))) :
    c.See η m := by
  have g := (c.see_zero_iff).mpr e
  rw [← sub_add_cancel η ξ]
  constructor
  · intro σ
    have v := g.leg σ
    rw [c.leg_zero, sub_zero] at v
    rw [c.V_add, add_sub_assoc, mul_add]
    exact v.add (h.leg σ)
  · have v := g.spin
    rw [Prod.snd_zero, Prod.snd_zero, zero_smul, sub_zero] at v
    rw [J_add, add_sub_assoc]
    exact v.add h.spin

lemma See.visible (h : c.See ξ m) (w : Low 0 (c.ℓ σ)) :
    Price (-P.p) (c.V σ ξ - c.leg σ m) := by
  have v := w.inv.mul (h.leg σ)
  rw [inv_mul_cancel_left₀ (c.ne_width _)] at v
  exact v.mono (by karith)

variable (c)

lemma realize_of
    (hl : ∀ σ, Price a (c.V σ ξ - c.leg σ m))
    (hd : ∀ σ, Price a (c.d σ * (c.V σ ξ - c.leg σ m)))
    (hj : Price a (J x ξ - m.2.2 • axis (P.c i).frm)) :
    c.Realize a ξ m := by
  simp only [V, ← c.leg_sub] at hl hd
  have f := (hl .plus).add (hl (-Dir.plus))
  have o := (hd .plus).add (hd (-Dir.plus))
  rw [c.leg_sum] at f; rw [c.leg_moment] at o
  exact ⟨pricedK exactPrice_two f (zero_add _).le, pricedK exactPrice_two o (zero_add _).le, hj⟩

lemma realize_bounded (hr : c.ρ = 0)
    (hl : ∀ σ, Price a (c.V σ ξ - c.leg σ m))
    (hj : Price a (J x ξ - m.2.2 • axis (P.c i).frm)) :
    c.Realize a ξ m :=
  c.realize_of hl (fun σ => ((c.price_d σ).mul (hl σ)).mono (by rw [hr, zero_add])) hj

variable {c}

lemma See.realize (h : c.See ξ m) (w : c.Padded) : c.Realize (-P.p) ξ m :=
  c.realize_of (fun _ => h.visible (w _))
    (fun σ => shrink_mul (c.ne_width _) (c.width_ratio (w σ)) (h.leg σ)) h.spin

lemma Realize.quad (h : c.Realize a ξ m) (hn : Null x ξ) (hm : Price b m) (ha : b ≤ a) :
    Price (c.ρ+a+b) (c.quad m) := by
  have f := Drift.of_step (sub_nonneg.mpr ha) hm.1 (h.energy.mono (by karith))
  have o := Drift.of_step (sub_nonneg.mpr ha) hm.2.1 (h.offset.mono (by karith))
  have j := Drift.of_step (sub_nonneg.mpr ha)
    ((hm.2.2.smul (exact_axis _).price).mono (add_zero _).ge) (h.spin.mono (by karith))
  have jj := j.dot j
  rw [dotProduct_smul, smul_dotProduct, dot_axis, smul_eq_mul, smul_eq_mul, mul_one, ← sq] at jj
  have d := ((((Drift.refl c.price_z).mul f.square).add
    ((((Drift.refl (exactPrice_two.price.mul c.price_X)).mul f).mul o).mono (by karith))).sub
      (o.square.mono (by karith [c.nonpos]))).sub (jj.mono (by karith [c.nonpos]))
  rw [c.quad_act hn] at d
  have v := d.symm.step
  rw [sub_zero] at v
  exact v.mono (by karith)

/-! ### Synchronization -/

variable (c) {θ T : K}

lemma cos_approx (σ : Dir) :
    Price P.p (K.cos (co x σ - P.g.q i) - c.k) := by
  rw [cos_co, add_sub_right_comm, k, mul_comm c.pole, ← mul_sub]
  exact (((Price.cos _).mul c.price_pole).mono (zero_add _).ge).add
    ((c.time_phase.mul (σ.price_val.mul c.radius.price)).mono (by price [c.tier.2, c.depth]))

lemma sin_approx (hT : Price 0 T) (σ : Dir) :
    Price (U P i + P.p)
      (K.sin (co x σ - (P.g.q i + P.g.u i*T)) - (P.g.u i * c.k) * (c.d σ - T)) := by
  have u := (c.scale.price.mul hT).mono (add_zero _).ge
  have cs : Price (U P i) (K.cos (P.g.u i*T)-1) := by
    rw [← K.cos_zero]
    exact Price.cos_sub (by rw [sub_zero]; exact u)
  set t := co x σ - P.g.q i
  set e := P.g.u i*T
  have eq : K.sin (co x σ - (P.g.q i + e)) - (P.g.u i * c.k) * (c.d σ - T) =
      K.sin t * (K.cos e - 1) +
      (K.cos t * (e - K.sin e) - (K.cos t - c.k) * e) := by
    rw [mul_sub, ← c.co_id, ← sub_sub, K.sin_sub]
    unfold t e
    karith
  rw [eq]
  exact (((c.co_phase σ).mul cs).mono (by price [c.depth, c.tier.2])).add
    ((((Price.cos _).mul u.sub_sin).mono (by price [c.deep, c.tier.2])).sub
      (((c.cos_approx σ).mul u).mono (add_comm ..).le))

lemma D_flat (σ : Dir) (ξ : Cov) (T : K) :
    c.k * (c.offset ξ - T * c.en ξ) =
      (P.g.u i * c.k) * (c.d σ - T) * w x σ ξ +
      (P.g.u i * c.k) * (c.d (-σ) - T) * w x (-σ) ξ := by
  rw [offset, d, d, en, R_eq x ξ σ, Dir.val_neg, ← w_pair x σ ξ]
  karith

lemma energy_price (he : Price a (c.en ξ)) :
    Price (a-U P i) ξ.1 := (price_mul_iff c.scale).mp he

lemma D_approx (hn : Null x ξ) (he : Price a (c.en ξ)) (hT : Price 0 T) :
    Price (a+P.p)
      (D x (P.g.q i + P.g.u i*T) ξ - c.k * (c.offset ξ - T * c.en ξ)) := by
  have v (σ : Dir) := ((c.sin_approx hT σ).mul
    ((c.energy_price he).of_abs_le (hn.abs_w_le σ))).mono (show a+P.p ≤ _ by karith)
  rw [hn.tan.D_pair _ .plus, c.D_flat .plus, add_sub_add_comm, ← sub_mul, ← sub_mul]
  exact (v _).add (v _)

lemma sync_iff {l : Canopy.Key} (g : Live P (tag i l)) (hn : Null x ξ)
    {φ : K} (hf : Price (-P.p) (c.en ξ - (row P (tag i l)).F φ)) :
    Price (-P.p) (D x (theta P (tag i l)) ξ) ↔
    Price (-P.p) (c.offset ξ - (row P (tag i l)).τ * (row P (tag i l)).F φ) := by
  set r := row P (tag i l)
  have he := (g.F φ).price.also (hf.mono g.hot.le)
  have d := (c.D_approx hn he g.tau).mono (show -P.p ≤ _ by karith [g.rate])
  have v : Price (-P.p) (r.τ * c.en ξ - r.τ * r.F φ) := by
    rw [← mul_sub]
    exact (g.tau.mul hf).mono (zero_add _).ge
  constructor
  · intro h
    exact (pricedK c.exact_k (h.also d.sub_symm) (zero_add _).le).sub_trans v
  · intro h
    exact ((c.exact_k.price.mul (h.sub_trans v.sub_symm)).mono (zero_add _).ge).also d

/-! ### Recovering a heading from energy and spin -/

lemma heading_exists {F G : K} {q : KS3}
    (hn : Null x ξ) (hd : Price (-P.p) (D x θ ξ))
    (hf : ExactPrice a F) (hg : ExactPrice a G) (ha : a < -P.p)
    (he : Price (-P.p) (c.en ξ - F))
    (hj : Price (-P.p) (J x ξ - G • axis q)) :
    ∃ ψ, Price (-P.p) (P.g.u i • H x θ ξ - F • head q ψ) := by
  let b := -P.p-a
  have hb : 0 < b := sub_pos.mpr ha
  have ub := c.scale.price.mono (show 0 ≤ _ by price [c.deep])
  let v := F⁻¹ • (P.g.u i • H x θ ξ)
  have fv : F • v = P.g.u i • H x θ ξ := smul_inv_smul₀ hf.ne_zero _
  have f := Drift.of_step hb.le hf.price (he.mono (by unfold b; karith))
  have norm : Price b (v ⬝ᵥ v - 1) := by
    refine pricedK (hf.mul hf) ?_ le_rfl
    have eq : (P.g.u i • H x θ ξ) ⬝ᵥ (P.g.u i • H x θ ξ) =
        c.en ξ ^ 2 - (P.g.u i * D x θ ξ)^2 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, en]
      karith [(hn.H_sq θ) * P.g.u i ^ 2]
    rw [← fv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc] at eq
    rw [mul_sub, mul_one, eq, ← sq F, sub_right_comm, sq (P.g.u i * D x θ ξ)]
    exact f.square.step.sub (((ub.mul hd).mul (ub.mul hd)).mono (by unfold b; karith [ha]))
  have pv : Price 0 v := by
    have e := Price.one.also (norm.mono hb.le)
    rw [← krad_sq] at e
    exact price_krad_iff.mp ((Price.one.add e).of_le (krad_nonneg v)
      (by karith [sq_nonneg (2*krad v-1)]))
  have belt : Price b (lat q v) := by
    have eq : J x ξ ⬝ᵥ v = 0 := by
      unfold v
      rw [dotProduct_smul, dotProduct_smul, dot_J_H, smul_zero, smul_zero]
    have g := hj.sub_symm.kdot pv
    rw [sub_dotProduct, smul_dotProduct, eq, sub_zero, smul_eq_mul] at g
    exact pricedK hg g (by unfold b; karith)
  refine ⟨best q v, ?_⟩
  rw [← fv, ← smul_sub]
  exact (hf.price.smul (price_best_sq hb norm belt)).mono (by unfold b; karith)

/-! ### Ray stamps -/

variable {l : Canopy.Key} {φ : K}

def mark (T f g : K) : Stamp := (f, T*f, g)

def defect (T b : K) : K := c.z + 2*c.X*T - (T^2+b^2)

def rowMark (P : Plan) (r : Ray) (φ : K) : Stamp :=
  mark (row P r).τ ((row P r).F φ) ((row P r).G φ)

omit c [Loom] in
lemma price_mark {f g : K} (ht : Price 0 T) (hf : Price a f) (hg : Price a g) :
    Price a (mark T f g) :=
  ⟨hf, (ht.mul hf).mono (zero_add _).ge, hg⟩

lemma quad_mark (T f g b : K) :
    c.quad (mark T f g) =
      c.defect T b * f^2 + ((b*f)^2 - g^2) := by
  simp only [quad, mark, defect]; karith

lemma quad_exact {T f g b : K} (e : b*f = g) :
    c.quad (mark T f g) = f^2 * c.defect T b := by
  rw [c.quad_mark T f g b, e, sub_self, add_zero, mul_comm]

lemma incidence {T f g b : K} (ht : Price 0 T) (hf : ExactPrice a f) (hg : Price a g)
    (e : b*f=g) (ha : a ≤ -P.p) (hn : Null x ξ) (hm : c.Realize (-P.p) ξ (mark T f g)) :
    Price (c.ρ+(-P.p-a)) (c.defect T b) := by
  have v := hm.quad hn (price_mark ht hf.price hg) ha
  rw [c.quad_exact e, sq] at v
  exact pricedK (hf.mul hf) v (by karith)

lemma through_mark (g : Through P x (tag i l) ξ) (h : Aim P x (tag i l) ξ φ) :
    c.Realize (-P.p) ξ (rowMark P (tag i l) φ) :=
  ⟨h.energy, (c.sync_iff g.toLive g.null h.energy).mp g.sync, h.spin⟩

lemma accept (g : Live P (tag i l)) (hn : Null x ξ)
    (hm : c.Realize (-P.p) ξ (rowMark P (tag i l) φ))
    (hh : Price (-P.p) (P.g.u i • H x (theta P (tag i l)) ξ -
      (row P (tag i l)).F φ • head (P.c i).frm φ)) :
    Atom P x (tag i l) ξ :=
  ⟨g.active, hn, (c.sync_iff g hn hm.energy).mpr hm.offset, φ, hm.energy, hm.spin, hh⟩

lemma accept_const (g : Live P (tag i l)) (hn : Null x ξ)
    (m : Stamp) (e : ∀ ψ, rowMark P (tag i l) ψ = m)
    (hm : c.Realize (-P.p) ξ m) :
    Atom P x (tag i l) ξ := by
  have h := hm
  rw [← e 0] at h
  have sync := (c.sync_iff g hn h.energy).mpr h.offset
  obtain ⟨ψ, v⟩ := c.heading_exists hn sync (g.F 0) (g.G 0) g.hot h.energy h.spin
  refine c.accept (φ := ψ) g hn (by rw [e]; exact hm) ?_
  change Price _ (_ - (rowMark P (tag i l) ψ).1 • _)
  rw [e, ← e 0]
  exact v

/-! ### Uniform site in an allowed sum -/

lemma allow {ν : Phase} {z : View} (h : Allow P x ν z) :
    ∃ (ι : Type) (s : Finset ι) (l : ι → Canopy.Key) (f : ι → Cov),
      (∀ j ∈ s, Through P x (tag i (l j)) (f j)) ∧
      ν = Phase.single i (∑ j ∈ s, (l j).w) ∧
      Price (-P.p) (z - view P.s.L P.p x (∑ j ∈ s, f j)) := by
  obtain ⟨ι, s, r, f, h, rfl, hz⟩ := h
  have eq (j) (hj : j ∈ s) : (r j).i = i := c.isolate ⟨_, _, h j hj, rfl⟩
  refine ⟨ι, s, fun j => (r j).key, f, fun j hj => ?_, ?_, hz⟩
  · rw [← eq j hj]
    exact c.through (h j hj)
  · refine Eq.trans ?_ (map_sum (Phase.singleLinear i) _ _).symm
    exact Finset.sum_congr rfl (fun j hj => by rw [← eq j hj]; rfl)

/-! ### Partial visibility tests -/

/-- With bounded radius, both legs of an incident stamp are strong. -/
lemma strong (hr : c.ρ = 0) (hm : Price a m) (hg : ExactPrice a m.2.2)
    (hq : High (a+a) (c.quad m)) (σ : Dir) :
    ExactPrice a (c.leg σ m) := by
  have e : ExactPrice (a+a) (c.r^2 * (c.leg σ m * c.leg (-σ) m)) := by
    rw [c.leg_pair, sq]
    exact (hg.mul hg).also (by rwa [add_sub_cancel_right])
  refine ⟨c.price_leg σ hm.1 hm.2.1, ?_⟩
  rintro ⟨b, hb, l⟩
  rw [sq] at e
  exact e.low (((c.exact_r.price.mul c.exact_r.price).mul
    (l.mul (c.price_leg _ hm.1 hm.2.1))).high (by karith [hr, hb]))

variable {c}

/-- One visible leg suffices for recovering realization when a stamp
has the right incidence. -/
lemma See.detect (h : c.See ξ m) (hr : c.ρ = 0) (hn : Null x ξ)
    (ha : a < -P.p) (hm : Price a m) (hg : ExactPrice a m.2.2)
    (hq : Price (a-P.p) (c.quad m)) :
    c.Realize (-P.p) ξ m := by
  obtain ⟨σ, hw⟩ := c.one_low
  have v := h.visible hw
  have ev := (c.strong hr hm hg (hq.high (by karith [ha])) σ).also (v.high ha)
  refine c.realize_bounded hr (fun τ => ?_) h.spin
  rcases τ.eq_or_eq_neg σ with rfl | rfl
  · exact v
  have j := Drift.of_step (sub_nonneg.mpr ha.le)
    ((hg.price.smul (exact_axis _).price).mono (add_zero _).ge) (h.spin.mono (by karith))
  have jj := (j.dot j).step.mono (show a-P.p ≤ _ by karith)
  rw [dotProduct_smul, smul_dotProduct, dot_axis, smul_eq_mul, smul_eq_mul, mul_one, ← sq] at jj
  have pair : Price (a-P.p) (c.V σ ξ * c.V (-σ) ξ - c.leg σ m * c.leg (-σ) m) := by
    refine pricedK (c.exact_r.mul c.exact_r) ?_ (show _ ≤ a-P.p by rw [hr]; karith)
    rw [← sq, mul_sub, c.V_pair hn, c.leg_pair, add_comm (c.quad m), ← sub_sub]
    exact jj.sub hq
  refine pricedK ev ?_ (show _ ≤ a-P.p by karith)
  rw [mul_sub]
  refine pair.sub_trans ?_
  rw [← sub_mul]
  exact (v.sub_symm.mul (c.price_leg _ hm.1 hm.2.1)).mono (by karith)

/-- With both widths not too small, the view always determines
a stamp more coarsely than at full precision. -/
lemma See.coarse (h : c.See ξ m) (hr : c.ρ = 0) (ha : a < -P.p)
    (w : ∀ σ, ¬ Price (-P.p-a) (c.ℓ σ)) :
    ∃ t, a < t ∧ c.Realize t ξ m := by
  have high (σ : Dir) : High a (c.V σ ξ - c.leg σ m) := by
    obtain ⟨b, e⟩ := exists_exact (c.ne_width σ)
    have lt : b < -P.p-a := lt_of_not_ge (fun ge => w σ (e.price.mono ge))
    exact ((price_mul_iff e).mp (h.leg σ)).high (by karith [lt])
  obtain ⟨b, hb, vb⟩ := high .plus
  obtain ⟨d, hd, vd⟩ := high .minus
  refine ⟨min (min b d) (-P.p), lt_min (lt_min hb hd) ha,
    c.realize_bounded hr ?_ (h.spin.mono (min_le_right ..))⟩
  rintro (_|_)
  · exact vb.mono ((min_le_left ..).trans (min_le_left ..))
  · exact vd.mono ((min_le_left ..).trans (min_le_right ..))

/-- Invisibility of a change in energy at the weak vertex. -/
lemma See.weak (h : c.See ξ m) (hm : Price a m) (hm' : Price a m') (eq : m'.2 = m.2)
    (w : ∀ σ, Price (c.ρ + (-P.p-a)) (c.ℓ σ * c.d (-σ))) :
    c.See ξ m' := by
  refine ⟨fun σ => ?_, by rw [eq]; exact h.spin⟩
  rw [mul_sub]
  refine Price.sub_trans (by rw [← mul_sub]; exact h.leg σ) ?_
  rw [← mul_sub, ← c.leg_sub]
  exact (c.price_width_leg_of σ (m := m-m') (hm.1.sub hm'.1)
    (by rw [Prod.snd_sub, eq, sub_self]; exact .zero) (w σ)).mono (by karith)

/-- On a radial chord, a strong intercept forces high chordwise frequency. -/
lemma See.chord (h : c.See ξ m) (hr : c.ρ = 0) (e : c.d σ = 0)
    (ha : a < -P.p) (ho : ExactPrice a m.2.1) :
    ¬ Price (-P.p) ((view P.s.L P.p x ξ).2.1 (-σ)) := by
  rw [view_polar c.not_core c.not_rim]
  intro v
  have d : ExactPrice 0 (c.d (-σ)) := by
    rw [← sub_zero (c.d (-σ)), ← e, c.d_gap]
    exact (exactPrice_two.red_mul σ.exactPrice_val).red_mul (c.exact_r.atPrice hr)
  have w : ExactPrice 0 (c.ℓ (-σ)) :=
    ⟨(c.price_width _).mono hr.ge, c.low_leg d.low⟩
  have l : Price (-P.p) (c.V (-σ) ξ) := by
    refine pricedK w ?_ (zero_add _).le
    rw [c.width_V]
    exact (exactPrice_two.price.mul v).mono (zero_add _).ge
  have p := l.also (h.visible w.low).sub_symm
  have r := c.exact_r.price.mul p
  rw [c.r_leg, Dir.neg_neg, e, zero_mul, zero_sub, Dir.val_neg, neg_mul_neg] at r
  exact ((σ.exactPrice_val.mul ho).atPrice (zero_add _)).low
    (r.high (by rwa [hr, zero_add]))

/-! ### Nominal heading -/

variable (c)

def side (_ : Close P x i) (θ : K) (σ : Dir) : K :=
  K.cos (co x σ - θ) / 2

def turn (_ : Close P x i) (θ : K) : K :=
  P.g.u i * (K.cos (x.1-θ) / s x)

def guide (θ T b : K) : Vec :=
  (c.side θ .plus * c.leg .plus (mark T 1 0) -
   c.side θ (-Dir.plus) * c.leg (-Dir.plus) (mark T 1 0)) • n x +
  c.turn θ • cross3 (b • axis (P.c i).frm) (n x)

lemma price_side (θ : K) (σ : Dir) : Price 0 (c.side θ σ) :=
  ((Price.cos _).div exactPrice_two.low).mono (sub_zero _).ge

lemma price_turn (θ : K) : Price (-c.ρ) (c.turn θ) :=
  (c.scale.price.mul ((Price.cos _).div c.radius.low)).mono (by unfold ρ; karith)

lemma price_guide (θ T : K) {b d : K} (h : Price a (b-d)) :
    Price (a-c.ρ) (c.guide θ T b - c.guide θ T d) := by
  rw [guide, guide, add_sub_add_left_eq_sub, ← smul_sub, ← sub_kcross3, ← sub_smul]
  exact ((c.price_turn _).smul ((h.smul (exact_axis _).price).kcross3 (price_n _))).mono (by karith)

lemma flat_H (ht : Tan x ξ) (θ : K) :
    P.g.u i • H x θ ξ =
      (c.side θ .plus * c.V .plus ξ - c.side θ (-Dir.plus) * c.V (-Dir.plus) ξ) • n x +
      c.turn θ • cross3 (J x ξ) (n x) := by
  rw [ht.H_pair c.radius.ne_zero θ .plus, Dir.val_plus, one_mul, smul_add,
    smul_smul, smul_smul, c.V_eq, c.V_eq, side, side, turn]
  congr 2
  karith

lemma smul_guide (θ T b f g : K) :
    f • c.guide θ T b =
      (c.side θ .plus * c.leg .plus (mark T f g) -
       c.side θ (-Dir.plus) * c.leg (-Dir.plus) (mark T f g)) • n x +
      c.turn θ • cross3 ((b*f) • axis (P.c i).frm) (n x) := by
  have eq (σ : Dir) : c.leg σ (mark T f g) = f * c.leg σ (mark T 1 0) := by
    simp only [leg, mark]; karith
  rw [guide, smul_add, smul_smul, eq, eq, smul_comm f (c.turn θ), ← smul_kcross3,
    smul_smul, mul_comm f b]
  congr 2
  karith

variable {c}

lemma Realize.guide (ht : Tan x ξ) {f g b : K} (h : c.Realize a ξ (mark T f g))
    (e : Price (c.ρ+a) (g-b*f)) (θ : K) :
    Price a (P.g.u i • H x θ ξ - f • c.guide θ T b) := by
  have j : Price (c.ρ+a) (J x ξ - (b*f) • axis (P.c i).frm) := by
    refine (h.spin.mono (by karith [c.nonpos])).sub_trans ?_
    rw [← sub_smul]
    exact (e.smul (exact_axis _).price).mono (add_zero _).ge
  have d (σ : Dir) := (c.price_side θ σ).mul (h.leg σ)
  rw [c.flat_H ht, c.smul_guide θ T b f g, add_sub_add_comm, ← smul_sub, ← sub_kcross3,
    ← sub_smul, sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  exact ((((d _).sub (d _)).smul (price_n _)).mono (by karith)).add
    (((c.price_turn _).smul (j.kcross3 (price_n _))).mono (by karith))

lemma Realize.low_H (h : c.Realize a ξ 0) (ht : Tan x ξ) (θ : K) :
    Price a (P.g.u i • H x θ ξ) := by
  rw [show (0 : Stamp) = mark 0 0 0 by rw [mark, mul_zero]; rfl] at h
  have p := h.guide ht (b := 0) (by rw [mul_zero, sub_self]; exact .zero) θ
  rwa [zero_smul, sub_zero] at p

end Close
end

/-!
# Near-test, primary cell

Combining the flat geometry with the conic incidence algebra for the
primary cell (ADS qecho). This is the cell with generic parameters,
several possible chambers, and the extension rule which can give
different slopes within a chamber. All ray energy exponents are
identical.

* Unbounded cell radius: the leading incidence fixes the slope in
  residue, hence coherent addition applies. Both legs visible.
* Bounded radius, hard region: the box-frequency view is good enough
  to infer the residue cone condition, so `hard_net` gives a single
  stamp through the point (including full incidence precision) or
  zero. Hence for nulls, seeing implies realizing it.
* Bounded, weak: the missing information is compensated by having
  more through-rays via the extension rule. `weak_net` identifies
  exactly a tail of stamp, enough to see the full stamp.

Also radial test on primary chord.
-/

namespace Close
open ZoomCalc Wave

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {x : KESU} {l m : Canopy.Key} {ξ η : Cov} {k : Stamp} {σ : Dir}
variable (c : Close P x 0)
include c

/-! ### Uniform primary scale -/

lemma rooted : ∃ e, (P.c 0).Rooted e := by
  have h := c.canopy
  rw [decide_eq_true (Eq.refl _)] at h
  exact h.rooted

def base : K := c.rooted.choose
lemma root : (P.c 0).Rooted c.base := c.rooted.choose_spec

def power : ℝ := ord c.base
def step : ℝ := -P.p - c.power

lemma exact_base : ExactPrice c.power c.base := by
  obtain ⟨l, _, g⟩ := c.witness
  exact exact_ord (c.root.ord g.shot).ne

section
variable (h : Live P (tag 0 l))
include h

lemma power_energy : c.power = E P (tag 0 l) :=
  c.exact_base.div_exact_zero_iff.mp (c.root.ord h.shot).espan |>.uniq h.span

lemma leaf : (P.c 0).Leaf c.base l := c.root.leaf h.shot

lemma exact_V : ExactPrice c.power ((P.c 0).V l) :=
  c.exact_base.div_exact_zero_iff.mp (c.leaf h).eV

lemma exact_A : ExactPrice c.power ((P.c 0).A l.w) :=
  c.exact_base.div_exact_zero_iff.mp (c.leaf h).eA

lemma exact_G : ExactPrice c.power ((P.c 0).G l.w 0) :=
  c.exact_base.div_exact_zero_iff.mp (c.leaf h).eG

lemma price_stamp : Price c.power ((P.c 0).stamp l) :=
  ⟨(c.exact_V h).price, (c.exact_A h).price, (c.exact_G h).price⟩

lemma stamp_eq : (P.c 0).stamp l = mark ((P.c 0).T l) ((P.c 0).V l) ((P.c 0).G l.w 0) := by
  rw [mark, c.root.basic.TV h.shot]; rfl

lemma mark_eq (φ : K) : rowMark P (tag 0 l) φ = (P.c 0).stamp l := by
  rw [c.stamp_eq h]
  exact congrArg₂ (mark _) (c.root.basic.energy_V h.shot φ) (c.root.basic.const_G h.shot φ)

end

lemma hot : c.power < -P.p := by
  obtain ⟨_, _, h⟩ := c.witness
  exact (c.power_energy h.toLive).trans_lt h.hot

lemma step_pos : 0 < c.step := sub_pos.mpr c.hot

lemma step_le : c.step ≤ P.p := by
  obtain ⟨_, _, h⟩ := c.witness
  rw [step, c.power_energy h.toLive]
  exact h.gain_le

lemma mode_iff : P.useExt 0 = true ↔ Price (U P 0 + c.step) (P.s.L (P.g.q 0)) := by
  obtain ⟨_, _, g⟩ := c.witness
  obtain ⟨j, jg⟩ := g.shot.2
  have flag : (P.c 0).flag j ≠ 0 := jg.2.1
  have f := c.exact_base.div_exact_zero_iff.mp (c.root.ind.unit flag)
  rw [Plan.useExt, decide_eq_true (Eq.refl _), Bool.and_true, c.mode c.present j flag,
    Plan.Switch, c.scale.div_price_iff, price_mul_iff f,
    show -P.p+U P 0-c.power = U P 0 + c.step by rw [step]; karith]

lemma realized (g : Through P x (tag 0 l) ξ) : c.Realize (-P.p) ξ ((P.c 0).stamp l) := by
  obtain ⟨φ, a⟩ := g.atom.aim
  rw [← c.mark_eq g.toLive φ]
  exact c.through_mark g a

lemma accept_stamp (g : Live P (tag 0 l)) (hn : Null x ξ)
    (h : c.Realize (-P.p) ξ ((P.c 0).stamp l)) :
    Atom P x (tag 0 l) ξ :=
  c.accept_const g hn _ (c.mark_eq g) h

def spot : Canopy.Spot := ⟨c.X, c.z, c.step, P.useExt 0⟩

lemma inc (g : Through P x (tag 0 l) ξ) :
    Price (c.ρ+c.step) ((P.c 0).err c.spot l) := by
  have h := c.realized g
  rw [c.stamp_eq g.toLive] at h
  exact c.incidence g.tau (c.exact_V g.toLive) (c.exact_G g.toLive).price
    (c.root.basic.impact_V g.shot) c.hot.le g.null h

/-! ### Unbounded radius -/

section
variable (hr : c.ρ < 0)
include hr

lemma large_err (g : Through P x (tag 0 l) ξ) :
    High c.ρ (c.z + 2*c.X*(P.c 0).T l) :=
  ((c.leaf g.toLive).eI.price.high hr).also
    ((c.inc g).high (lt_add_of_pos_right _ c.step_pos))

lemma double_X : ExactPrice c.ρ (2*c.X) :=
  (exactPrice_two.mul (c.exact_X hr)).atPrice (zero_add _)

lemma large_z : ExactPrice c.ρ c.z := by
  obtain ⟨l, _, g⟩ := c.witness
  exact (((c.double_X hr).mul (c.leaf g.toLive).eT).atPrice (add_zero _)).neg.also
    (by rw [sub_neg_eq_add]; exact c.large_err hr g)

lemma large_coherent (g : Through P x (tag 0 l) ξ) (h : Through P x (tag 0 m) η) :
    (P.c 0).Coherent l m := by
  have gl := c.leaf g.toLive
  have hm := c.leaf h.toLive
  refine gl.coherent hm ((gl.eT.red.high_sub_iff hm.eT.red).mp ?_)
  obtain ⟨a, ha, v⟩ := (c.large_err hr g).sub (c.large_err hr h)
  rw [add_sub_add_left_eq_sub, ← mul_sub, price_mul_iff (c.double_X hr)] at v
  exact v.high (sub_pos.mpr ha)

lemma large_pad : c.Padded := by
  intro σ
  apply c.low_leg
  rintro ⟨a, ha, d⟩
  have v := d.mul (c.price_d (-σ))
  rw [c.d_pair] at v
  exact (c.large_z hr).neg.low (v.high (by karith [ha]))

end

/-! ### Bounded, hard and weak -/

abbrev Line := (P.c 0).Through c.base c.spot

/-- Weak vertex. -/
def Weak : Prop := c.spot.mode = true ∧ Price c.step c.z

lemma hard (hw : ¬ c.Weak) : c.spot.Hard := fun mode hz => hw ⟨mode, hz⟩

section
variable (hr : c.ρ = 0)
include hr

lemma arena : (P.c 0).Arena c.base c.spot :=
  ⟨c.root, c.price_X.mono hr.ge, c.price_z.mono hr.ge, c.step_pos⟩

lemma line (g : Through P x (tag 0 l) ξ) : c.Line l :=
  ⟨c.arena hr, g.eligible, (c.inc g).mono (by change c.step ≤ _; rw [hr, zero_add])⟩

lemma bump (w : Price c.step (c.ℓ σ)) : c.Weak := by
  have b : c.step ≤ 5 := by karith [c.step_le, c.tier.2]
  have v := c.scale.div_price_iff.mp w
  have center := ((c.fit_primary (c.coarse_phase σ) (by karith [b])).mp v).1
  rw [add_comm] at center
  refine ⟨c.mode_iff.mpr center, ?_⟩
  rw [← neg_neg c.z, ← c.d_pair σ]
  exact (((c.d_of_width w b).mul (c.price_d _)).mono (by rw [hr, add_zero])).neg

lemma see_weak (hw : c.Weak) (h : c.See ξ k) (p : Price c.power k) {k' : Stamp}
    (q : Price c.power k') (eq : k'.2 = k.2) : c.See ξ k' :=
  h.weak p q eq (c.price_width_gap_of (c.mode_iff.mp hw.1)
    (hw.2.mono (by rw [hr, zero_add, step])))

lemma detect (hl : c.Line l) (hn : Null x ξ) (h : c.See ξ ((P.c 0).stamp l)) :
    c.Realize (-P.p) ξ ((P.c 0).stamp l) := by
  have g := c.live_tag hl.ok
  refine h.detect hr hn c.hot (c.price_stamp g) (c.exact_G g) ?_
  rw [c.stamp_eq g, c.quad_exact (c.root.basic.impact_V g.shot), sq]
  have v := (c.exact_V g).price
  exact ((v.mul v).mul hl.inc).mono (by change _ ≤ _ + (-P.p-c.power); karith)

lemma reduce (p : Price c.power k) (q : High (c.power+c.power) (c.quad k)) :
    Canopy.Cone c.base c.spot k := by
  have f := (c.exact_base.div_price_zero_iff.mpr p.1).red
  have a := (c.exact_base.div_price_zero_iff.mpr p.2.1).red
  have g := (c.exact_base.div_price_zero_iff.mpr p.2.2).red
  have z := (c.price_z.mono hr.ge).red
  have v := (c.price_X.mono hr.ge).red
  refine ((((z.mul f.sq).add (((Red.two.mul v).mul f).mul a)).sub a.sq).sub g.sq).high_iff.mp ?_
  have h := (c.exact_base.mul c.exact_base).div_high_zero_iff.mpr q
  rw [quad, div_eq_mul_inv, mul_inv] at h
  simp only [div_eq_mul_inv]
  convert h using 1
  karith

lemma cone (hw : ¬ c.Weak) (hn : Null x ξ) (h : c.See ξ k) (p : Price c.power k) :
    Canopy.Cone c.base c.spot k :=
  let ⟨_, e, r⟩ := h.coarse hr c.hot (fun _ w => hw (c.bump hr w))
  c.reduce hr p ((r.quad hn p e.le).high (by karith [e, hr]))

end

/-! ### One stamp or zero -/

variable {w : Word}

/-- Up to incidence requirements, one stamp or zero matches the label and view. -/
def Read (w : Word) (ξ : Cov) (R : Canopy.Key → Prop) : Prop :=
  (w = 0 ∧ c.See ξ 0) ∨
  ∃ l : Canopy.Key, l.w = w ∧ Live P (tag 0 l) ∧ c.See ξ ((P.c 0).stamp l) ∧ R l

variable {R : Canopy.Key → Prop}

lemma read {R' : Canopy.Key → Prop} (h : c.See ξ k) (m : (P.c 0).Matches R' w k)
    (g : ∀ l, R' l → (P.c 0).Eligible (P.useExt 0) l ∧ R l) :
    c.Read w ξ R := by
  rcases m with ⟨rfl, rfl⟩ | ⟨l, rfl, rfl, r⟩
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨l, rfl, c.live_tag (g l r).1, h, (g l r).2⟩

lemma read_weak (hr : c.ρ = 0) (hw : c.Weak)
    (h : c.See ξ k) (p : Price c.power k) (m : (P.c 0).MatchesTail c.Line w k) :
    c.Read w ξ c.Line := by
  rcases m with ⟨rfl, e⟩ | ⟨l, rfl, e, r⟩
  · exact .inl ⟨rfl, c.see_weak hr hw h p .zero e.symm⟩
  · have g := c.live_tag r.ok
    exact .inr ⟨l, rfl, g, c.see_weak hr hw h p (c.price_stamp g) e, r⟩

variable {c}

lemma Read.collapse (r : c.Read w ξ R) (hn : Null x ξ)
    (f : ∀ l, R l → c.See ξ ((P.c 0).stamp l) → c.Realize (-P.p) ξ ((P.c 0).stamp l)) :
    Collapse P x (Phase.single 0 w) ξ := by
  rcases r with ⟨rfl, h⟩ | ⟨l, rfl, g, h, r⟩
  · exact .inl ⟨Phase.single_zero _, c.see_zero_iff.mp h⟩
  · exact .inr ⟨_, c.accept_stamp g hn (f l r h), rfl⟩

lemma Read.chord (r : c.Read w ξ R) (hr : c.ρ = 0) (hd : c.d σ = 0) :
    Chord P σ (Phase.single 0 w) (view P.s.L P.p x ξ) := by
  rcases r with ⟨rfl, h⟩ | ⟨l, rfl, g, h, -⟩
  · exact .inl ⟨Phase.single_zero _, c.see_zero_iff.mp h⟩
  · exact .inr ⟨g.active.charge_ne_zero, h.chord hr hd c.hot (c.exact_A g)⟩

variable (c)

/-! ### Sums -/

section
variable {ι : Type} {s : Finset ι} {L : ι → Canopy.Key} {f : ι → Cov}
variable (g : ∀ j ∈ s, Through P x (tag 0 (L j)) (f j))
include g

lemma seen : c.See (∑ j ∈ s, f j) (∑ j ∈ s, (P.c 0).stamp (L j)) :=
  (Realize.sum (fun j hj => c.realized (g j hj))).see

lemma total_price : Price c.power (∑ j ∈ s, (P.c 0).stamp (L j)) :=
  .sum (fun j hj => c.price_stamp (g j hj).toLive)

variable (h : c.See ξ (∑ j ∈ s, (P.c 0).stamp (L j)))
include h

lemma large_read (hr : c.ρ < 0) :
    c.Read (∑ j ∈ s, (L j).w) ξ (fun _ => True) := by
  obtain ⟨l, _, gl⟩ := c.witness
  exact c.read h (c.root.basic.stamp_net (r := l) gl.eligible
    (fun j hj => (g j hj).shot)
    (fun j hj => c.large_coherent hr gl (g j hj))) (fun _ m => ⟨m.1, trivial⟩)

lemma weak_read (hr : c.ρ = 0) (hw : c.Weak) :
    c.Read (∑ j ∈ s, (L j).w) ξ c.Line :=
  c.read_weak hr hw h (c.total_price g)
    (Canopy.weak_net (fun j hj => c.line hr (g j hj)) hw.2 hw.1)

lemma bounded_read (hr : c.ρ = 0) (hn : Null x ξ) :
    c.Read (∑ j ∈ s, (L j).w) ξ c.Line := by
  by_cases hw : c.Weak
  · exact c.weak_read g h hr hw
  exact c.read h (Canopy.hard_net (fun j hj => c.line hr (g j hj)) (c.hard hw)
    (c.cone hr hw hn h (c.total_price g))) (fun _ m => ⟨m.ok, m⟩)

lemma collapse_seen (hn : Null x ξ) :
    Collapse P x (Phase.single 0 (∑ j ∈ s, (L j).w)) ξ := by
  rcases lt_or_eq_of_le c.nonpos with hr|hr
  · exact (c.large_read g h hr).collapse hn (fun _ _ v => v.realize (c.large_pad hr))
  exact (c.bounded_read g h hr hn).collapse hn (fun _ m => c.detect hr m hn)

lemma chord_seen (hd : c.d σ = 0) :
    Chord P σ (Phase.single 0 (∑ j ∈ s, (L j).w)) (view P.s.L P.p x ξ) := by
  have vz := c.d_pair σ
  rw [hd, zero_mul] at vz
  have ez : c.z = 0 := by karith [vz]
  rcases lt_or_eq_of_le c.nonpos with hr|hr
  · exact ((c.large_z hr).ne_zero ez).elim
  have p : Price c.step c.z := by rw [ez]; exact .zero
  cases m : c.spot.mode
  · have r : c.Read (∑ j ∈ s, (L j).w) ξ (fun _ => True) :=
      c.read h (Canopy.hard_vertex (fun j hj => c.line hr (g j hj)) p m)
        (fun _ l => ⟨l, trivial⟩)
    exact r.chord hr hd
  · exact (c.weak_read g h hr ⟨m, p⟩).chord hr hd

end

/-! ### Conclusion for primary -/

variable {ν : Phase}

theorem collapse_primary (hz : Allow P x ν (view P.s.L P.p x ξ)) (hn : Null x ξ) :
    Collapse P x ν ξ := by
  obtain ⟨_, _, _, _, g, rfl, h⟩ := c.allow hz
  rw [← view_sub] at h
  exact c.collapse_seen g ((c.seen g).slide h) hn

theorem chord_primary {z : View} (hz : Allow P x ν z)
    (e : K.sin (co x σ - P.g.q 0) = 0) :
    Chord P σ ν z := by
  obtain ⟨_, _, _, _, g, rfl, h⟩ := c.allow hz
  exact (c.chord_seen g (c.seen g) (c.radial e)).offset h

end Close

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays
