module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeInflate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis

/-!
# Pairings and divided phase tests

Reflecting proof. ADS imech and iprice. In the station equations
degrees account for powers of the (possibly vanishing)
satellite amplitude divided out of both packets and gradient components.
To recover an actual pairing, each degree brings back one power
of the occupation. See `budPair` and `Bank.costPair`.

There is also a special scalar test `phaseTap` where, when testing
with phase of the satellite itself, *one* of those factors isn't included.
`Bank.Covers` is the package of Ward identities to satisfy, including
these sharpened tests.

Here are the definitions and algebraic rules, and the interface for
the analytic properties (`Degree.PairTheory`). We can use the
`Plain` subspaces for all of them. Also API for the actual
(undivided) pairing `Bank.pair`.

Bilinearity rewrites via e.g.
`rw [budPair_bilinear.add_left, phaseTap_bilinear.smul_right]`.
Likewise `.sub_left`, `.zero_left`, `.neg_left`, `.sum_left`,
and right analogues.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open Pack (kip2 knorm2)

section
variable [Request] [Design] [Block] [Loom]

/-- Twice-real pairing with restored occupation factors. -/
def Bank.costPair (lam : Dose) (x y : Bank) : K :=
  ∫ᶻ i, budPair (lam i) (x i) (y i) ∂siteZ

/-- Phase test, sharpened for the satellite. -/
def phaseTap (lam : K) (x y : Sheaf) (j : Clr) : K :=
  ∫ᶻ w, lam ^ (satDeg w - (if j = 0 then 1 else 0)) *
    (2 * (kip2 (x w) (w j • KC.I • y w)).re) ∂gridZ

namespace Bank

/-- Ward conditions on the divided gradient `y` at `x`. -/
structure Covers (g : Grid) (Ω : Fin 3 → K) (lam : Dose) (y x : Bank) : Prop where
  phaseTap (i : Site) (j : Clr) : phaseTap (lam i) (y i) (x i) j = 0
  time : costPair lam y (rTime g x) = 0
  turn (a) : cross3 a Ω = 0 → costPair lam y (rTurn a x) = 0

end Bank

end

/-! ## Bilinearity -/

section
variable [Zoom]
variable {E : Type} [AddCommGroup E] [Module K E]

structure PairBilinear (B : E → E → K) : Prop where
  add_left (x y z) : B (x+y) z = B x z + B y z
  smul_left (a : K) (x y) : B (a • x) y = a * B x y
  add_right (x y z) : B x (y+z) = B x y + B x z
  smul_right (x) (a : K) (y) : B x (a • y) = a * B x y

namespace PairBilinear

variable {B : E → E → K} (h : PairBilinear B)
include h

def form : E →ₗ[K] E →ₗ[K] K where
  toFun x := ⟨⟨B x, h.add_right x⟩, h.smul_right x⟩
  map_add' x y := LinearMap.ext (h.add_left x y)
  map_smul' a x := LinearMap.ext (h.smul_left a x)

theorem form_apply (x y) : h.form x y = B x y := rfl

theorem zero_left (x) : B 0 x = 0 := map_zero (h.form.flip x)

theorem zero_right (x) : B x 0 = 0 := map_zero (h.form x)

theorem neg_left (x y) : B (-x) y = -B x y := map_neg (h.form.flip y) x

theorem neg_right (x y) : B x (-y) = -B x y := map_neg (h.form x) y

theorem sub_left (x y z) : B (x-y) z = B x z - B y z := map_sub (h.form.flip z) x y

theorem sub_right (x y z) : B x (y-z) = B x y - B x z := map_sub (h.form x) y z

theorem sum_left {ι : Type*} (s : Finset ι) (f : ι → E) (x) :
    B (∑ i ∈ s, f i) x = ∑ i ∈ s, B (f i) x :=
  map_sum (h.form.flip x) f s

theorem sum_right {ι : Type*} (x) (s : Finset ι) (f : ι → E) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) :=
  map_sum (h.form x) f s

end PairBilinear
end

variable [Request] [Design] [Block] [Loom]

section
variable (lam : K) (x y : Sheaf) (j : Clr)

theorem budPair_comm : budPair lam x y = budPair lam y x :=
  integralZ_congr fun w _ => by rw [← Pack.kip2_conj_symm (x w), KC.conj_re]

theorem phaseTap_eq :
    phaseTap lam x y j =
    ∫ᶻ w, lam ^ (satDeg w - (if j = 0 then 1 else 0)) *
      (2 * w j * -(kip2 (x w) (y w)).im) ∂gridZ :=
  integralZ_congr fun w _ => by
    rw [Pack.kip2_real_right, Pack.kip2_smul_right, KC.smul_re, KC.mul_re, KC.I_re, KC.I_im,
      zero_mul, one_mul, zero_sub, mul_assoc 2]

theorem phaseTap_skew : phaseTap lam x y j = -phaseTap lam y x j := by
  rw [phaseTap_eq, phaseTap_eq, ← integralZ_neg]
  exact integralZ_congr fun w _ => by
    rw [← Pack.kip2_conj_symm (x w), KC.conj_im, neg_neg, mul_neg, mul_neg, neg_neg]

theorem phaseTap_self : phaseTap lam x x j = 0 :=
  neg_eq_self.mp (phaseTap_skew ..).symm

end

theorem budPair_bilinear {lam} : PairBilinear (budPair lam) where
  add_left x y z := by
    simp only [budPair, Pi.add_apply, Pack.kip2_add_left, KC.add_re, mul_add, integralZ_add]
  add_right x y z := by
    simp only [budPair, Pi.add_apply, Pack.kip2_add_right, KC.add_re, mul_add, integralZ_add]
  smul_left a x y := by
    unfold budPair
    rw [← integralZ_const_mul]
    exact integralZ_congr fun w _ => by
      rw [Pi.smul_apply, Pack.kip2_real_left, KC.smul_re, mul_left_comm 2 a, mul_left_comm _ a]
  smul_right x a y := by
    unfold budPair
    rw [← integralZ_const_mul]
    exact integralZ_congr fun w _ => by
      rw [Pi.smul_apply, Pack.kip2_real_right, KC.smul_re, mul_left_comm 2 a, mul_left_comm _ a]

theorem phaseTap_bilinear {lam j} : PairBilinear (fun x y => phaseTap lam x y j) where
  add_left x y z := by
    simp only [phaseTap_eq, Pi.add_apply, Pack.kip2_add_left, KC.add_im, neg_add, mul_add,
      integralZ_add]
  add_right x y z := by
    simp only [phaseTap_eq, Pi.add_apply, Pack.kip2_add_right, KC.add_im, neg_add, mul_add,
      integralZ_add]
  smul_left a x y := by
    rw [phaseTap_eq, phaseTap_eq, ← integralZ_const_mul]
    exact integralZ_congr fun w _ => by
      rw [Pi.smul_apply, Pack.kip2_real_left, KC.smul_im, ← mul_neg,
        mul_left_comm _ a, mul_left_comm _ a]
  smul_right x a y := by
    rw [phaseTap_eq, phaseTap_eq, ← integralZ_const_mul]
    exact integralZ_congr fun w _ => by
      rw [Pi.smul_apply, Pack.kip2_real_right, KC.smul_im, ← mul_neg,
        mul_left_comm _ a, mul_left_comm _ a]

namespace Bank

theorem costPair_one (x y : Bank) : costPair 1 x y = pair x y := by
  simp only [costPair, Pi.one_apply, budPair, one_pow, one_mul, pair]

theorem costPair_comm (lam) (x y : Bank) : costPair lam x y = costPair lam y x :=
  integralZ_congr fun _ _ => budPair_comm ..

theorem pair_comm (x y : Bank) : pair x y = pair y x := by
  rw [← costPair_one, ← costPair_one, costPair_comm]

theorem costPair_bilinear {lam} : PairBilinear (costPair lam) where
  add_left x y z := by
    simp only [costPair, Pi.add_apply, budPair_bilinear.add_left, integralZ_add]
  add_right x y z := by
    simp only [costPair, Pi.add_apply, budPair_bilinear.add_right, integralZ_add]
  smul_left a x y := by
    simp only [costPair, Pi.smul_apply, budPair_bilinear.smul_left, integralZ_const_mul]
  smul_right x a y := by
    simp only [costPair, Pi.smul_apply, budPair_bilinear.smul_right, integralZ_const_mul]

theorem pair_bilinear : PairBilinear pair := by
  rw [show pair = costPair 1 from funext fun _ => funext fun _ => (costPair_one ..).symm]
  exact costPair_bilinear

end Bank

/-! ## Local formulas -/

theorem phaseTap_eq_zero (lam) {x y : Sheaf} (j)
    (h : ∀ w, IntWord w → (kip2 (x w) (y w)).im = 0) :
    phaseTap lam x y j = 0 := by
  rw [phaseTap_eq]
  refine Eq.trans (integralZ_congr ?_) (integralZ_zero _)
  intro w hw
  dsimp only
  rw [h w (gridZ_word.mp hw), neg_zero, mul_zero, mul_zero]

section
variable [IntegrationTheory]
variable (lam : K) {x y : Sheaf} {w : Word} (hw : IntWord w)
include hw

theorem budPair_single (h : ∀ v, IntWord v → v ≠ w → x v = 0 ∨ y v = 0) :
    budPair lam x y = lam ^ satDeg w * (2 * (kip2 (x w) (y w)).re) := by
  unfold budPair
  refine gridZ_eq_single (gridZ_word.mpr hw) fun v hv hn => ?_
  rcases h v (gridZ_word.mp hv) hn with e | e
  · rw [e, Pack.kip2_zero_left, KC.zero_re, mul_zero, mul_zero]
  · rw [e, Pack.kip2_zero_right, KC.zero_re, mul_zero, mul_zero]

theorem phaseTap_single (j)
    (h : ∀ v, IntWord v → v ≠ w → x v = 0 ∨ y v = 0) :
    phaseTap lam x y j = lam ^ (satDeg w - (if j = 0 then 1 else 0)) *
      (2 * w j * -(kip2 (x w) (y w)).im) := by
  rw [phaseTap_eq]
  refine gridZ_eq_single (gridZ_word.mpr hw) fun v hv hn => ?_
  rcases h v (gridZ_word.mp hv) hn with e | e
  · rw [e, Pack.kip2_zero_left, KC.zero_im, neg_zero, mul_zero, mul_zero]
  · rw [e, Pack.kip2_zero_right, KC.zero_im, neg_zero, mul_zero, mul_zero]

end

namespace Bank

/-- Pairing with a vector supported at a single site needs only that site. -/
theorem costPair_single [SiteTheory] (lam) {x y : Bank} (i)
    (h : ∀ j, j ≠ i → x j = 0 ∨ y j = 0) :
    costPair lam x y = budPair (lam i) (x i) (y i) := by
  unfold costPair
  refine siteZ_single i fun j hj => ?_
  rcases h j hj with hx | hy
  · rw [hx, budPair_bilinear.zero_left]
  · rw [hy, budPair_bilinear.zero_right]

theorem pair_single [SiteTheory] {x y : Bank} (i)
    (h : ∀ j, j ≠ i → x j = 0 ∨ y j = 0) :
    pair x y = budPair 1 (x i) (y i) := by
  rw [← costPair_one]
  exact costPair_single _ _ h

/-- Restrict or weight a pairing by a site mask, on either side. -/
theorem costPair_scale (lam) (a : Dose) (x y : Bank) :
    costPair lam (fun i => a i • x i) y = costPair lam x (fun i => a i • y i) :=
  integralZ_congr fun _ _ => by rw [budPair_bilinear.smul_left, budPair_bilinear.smul_right]

end Bank

/-! ## Inflation -/

section
variable (lam z : K) (x y : Sheaf)

theorem budPair_inflate_left :
    budPair lam (x.inflate z) y = budPair (lam*z) x y :=
  integralZ_congr fun w _ => by
    rw [Sheaf.inflate, Pack.kip2_real_left, KC.smul_re,
      mul_left_comm 2 (z ^ _), ← mul_assoc, ← mul_pow]

theorem budPair_inflate_right :
    budPair lam x (y.inflate z) = budPair (lam*z) x y := by
  rw [budPair_comm, budPair_inflate_left, budPair_comm]

theorem budPair_inflate :
    budPair 1 (x.inflate z) (y.inflate z) = budPair (z^2) x y := by
  rw [budPair_inflate_left, budPair_inflate_right, one_mul, sq]

end

namespace Bank

variable (lam z : Dose) (x y : Bank)

theorem costPair_inflate_left :
    costPair lam (x.inflate z) y = costPair (lam*z) x y :=
  integralZ_congr fun _ _ => budPair_inflate_left ..

theorem costPair_inflate_right :
    costPair lam x (y.inflate z) = costPair (lam*z) x y :=
  integralZ_congr fun _ _ => budPair_inflate_right ..

theorem pair_inflate :
    pair (x.inflate z) (y.inflate z) = costPair (z^2) x y := by
  rw [← costPair_one, costPair_inflate_left, costPair_inflate_right, one_mul, sq]

end Bank

/-! ## Ward algebra -/

theorem Sheaf.rPhase_eval (φ : Word) (x : Sheaf) (w) :
    rPhase φ x w = (φ ⬝ᵥ w) • KC.I • x w := by
  rw [rPhase, mul_comm, ← KC.smul_def, smul_assoc]

section
variable (lam : K) (x y : Sheaf)

theorem budPair_rPhase_single (j) :
    budPair lam x (y.rPhase (Pi.single j 1)) =
      (if j = 0 then lam else 1) * phaseTap lam x y j := by
  rw [phaseTap, ← integralZ_const_mul]
  exact integralZ_congr fun w _ => by
    rw [Sheaf.rPhase_eval, single_dotProduct, one_mul, ← mul_assoc (if j = 0 then lam else 1)]
    split
    · subst j
      rcases Nat.eq_zero_or_pos (satDeg w) with h | h
      · rw [satDeg_eq_zero.mp h, zero_smul, Pack.kip2_zero_right, KC.zero_re,
          mul_zero, mul_zero, mul_zero]
      · rw [← pow_succ', Nat.sub_add_cancel h]
    · rw [one_mul, Nat.sub_zero]

theorem budPair_rPhase (φ : Word) :
    budPair lam x (y.rPhase φ) =
      ∑ j, φ j * ((if j = 0 then lam else 1) * phaseTap lam x y j) := by
  have e : y.rPhase φ = ∑ j, φ j • y.rPhase (Pi.single j 1) := by
    funext w
    simp only [Sheaf.rPhase_eval, Finset.sum_apply, Pi.smul_apply, single_dotProduct, one_mul]
    simp only [dotProduct, Finset.sum_smul, mul_smul]
  rw [e, budPair_bilinear.sum_right]
  exact Finset.sum_congr rfl fun _ _ => by rw [budPair_bilinear.smul_right, budPair_rPhase_single]

end

theorem budPair_rPhase_eq_zero {lam x y} (h : ∀ j, phaseTap lam x y j = 0) (φ : Word) :
    budPair lam x (y.rPhase φ) = 0 := by
  rw [budPair_rPhase]
  exact Finset.sum_eq_zero fun _ _ => by rw [h, mul_zero, mul_zero]

namespace Bank

theorem costPair_rPhase_site [SiteTheory] (lam) (x y : Bank) (i) (φ : Word) :
    costPair lam x (y.rPhase (Phase.single i φ)) =
      budPair (lam i) (x i) ((y i).rPhase φ) := by
  rw [costPair_single lam i]
  · rw [rPhase, Phase.single_same]
  · intro i' hi
    right
    rw [rPhase, Phase.single_ne hi]
    funext w
    rw [Sheaf.rPhase_eval, zero_dotProduct, zero_smul, Pi.zero_apply]

namespace Covers

variable {g : Grid} {Ω : Fin 3 → K} {lam : Dose} {x y y' : Bank}

theorem phase (h : Covers g Ω lam y x) (φ : Phase) :
    costPair lam y (x.rPhase φ) = 0 :=
  (integralZ_congr fun i _ => budPair_rPhase_eq_zero (h.phaseTap i) (φ i)).trans (integralZ_zero _)

theorem zero : Covers g Ω lam 0 x where
  phaseTap _ _ := phaseTap_bilinear.zero_left _
  time := costPair_bilinear.zero_left _
  turn _ _ := costPair_bilinear.zero_left _

theorem add (h : Covers g Ω lam y x) (h' : Covers g Ω lam y' x) :
    Covers g Ω lam (y + y') x where
  phaseTap i j := by
    rw [Pi.add_apply, phaseTap_bilinear.add_left, h.phaseTap, h'.phaseTap, zero_add]
  time := by rw [costPair_bilinear.add_left, h.time, h'.time, zero_add]
  turn a ha := by rw [costPair_bilinear.add_left, h.turn _ ha, h'.turn _ ha, zero_add]

theorem smul (h : Covers g Ω lam y x) (a : K) : Covers g Ω lam (a • y) x where
  phaseTap i j := by rw [Pi.smul_apply, phaseTap_bilinear.smul_left, h.phaseTap, mul_zero]
  time := by rw [costPair_bilinear.smul_left, h.time, mul_zero]
  turn _ ha := by rw [costPair_bilinear.smul_left, h.turn _ ha, mul_zero]

theorem neg (h : Covers g Ω lam y x) : Covers g Ω lam (-y) x := by
  rw [← neg_one_smul K]
  exact h.smul _

theorem sub (h : Covers g Ω lam y x) (h' : Covers g Ω lam y' x) :
    Covers g Ω lam (y - y') x := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

end Covers
end Bank

/-! ## Analytic interface

No hidden jointness requirement in the arc and Leibniz rules: inputs can be
plain pointwise along the arc.
-/

namespace Degree

class PairTheory : Prop where
  -- Cell
  liftsOn_word_kip2 {P R : Type} [Reps P R] {U} {x y : P → Sheaf} :
    (∀ t ∈ U, (x t).Plain) → (∀ t ∈ U, (y t).Plain) →
    Sheaf.Joint x U → Sheaf.Joint y U →
      LiftsOn (fun t : P × Word => kip2 (x t.1 t.2) (y t.1 t.2)) {t | t.1 ∈ U ∧ IntWord t.2}
  integrableZ_budPair {x y : Sheaf} :
    x.Plain → y.Plain → ∀ lam : K,
      IntegrableZ (fun w => lam ^ satDeg w * (2 * (kip2 (x w) (y w)).re)) gridZ
  liftsOn_budPair {P R : Type} [Reps P R] {U} {x y : P → Sheaf} {lam : P → K} :
    (∀ t ∈ U, (x t).Plain) → (∀ t ∈ U, (y t).Plain) →
    Sheaf.Joint x U → Sheaf.Joint y U → LiftsOn lam U →
      LiftsOn (fun t => budPair (lam t) (x t) (y t)) U
  price_budPair {x y : Sheaf} {lam p q} :
    x.Plain → y.Plain → Price p x → Price q y → Price 0 lam →
      Price (p+q-40) (budPair lam x y)
  arc_budPair {x y : K → Sheaf} {lam : K → K} :
    (∀ t ∈ delta, (x t).Plain) → (∀ t ∈ delta, (y t).Plain) →
    Arc x → Arc y → Arc lam → Arc (fun t => budPair (lam t) (x t) (y t))
  hasDifZ_budPair {x y : K → Sheaf} :
    (∀ t ∈ delta, (x t).Plain) → (∀ t ∈ delta, (y t).Plain) →
    Arc x → Arc y → ∀ lam, ∀ {t}, t ∈ delta →
      HasDifZ (fun s => budPair lam (x s) (y s)) t 1
        (budPair lam (difZ x t 1) (y t) + budPair lam (x t) (difZ y t 1))
  budPair_act {x y : Sheaf} :
    x.Plain → y.Plain → ∀ lam r φ, budPair lam (x.act r φ) (y.act r φ) = budPair lam x y
  budPair_rTurn_left {x y : Sheaf} :
    x.Plain → y.Plain → ∀ lam a, budPair lam (x.rTurn a) y = -budPair lam x (y.rTurn a)

  -- Phase tests
  liftsOn_phaseTap {P R : Type} [Reps P R] {U} {x y : P → Sheaf} {lam : P → K} :
    (∀ t ∈ U, (x t).Plain) → (∀ t ∈ U, (y t).Plain) →
    Sheaf.Joint x U → Sheaf.Joint y U → LiftsOn lam U →
      ∀ j, LiftsOn (fun t => phaseTap (lam t) (x t) (y t) j) U
  price_phaseTap {x y : Sheaf} {lam p q} :
    x.Plain → y.Plain → Price p x → Price q y → Price 0 lam →
      ∀ j, Price (p+q-40) (phaseTap lam x y j)
  arc_phaseTap {x y : K → Sheaf} {lam : K → K} :
    (∀ t ∈ delta, (x t).Plain) → (∀ t ∈ delta, (y t).Plain) →
    Arc x → Arc y → Arc lam → ∀ j, Arc (fun t => phaseTap (lam t) (x t) (y t) j)
  hasDifZ_phaseTap {x y : K → Sheaf} :
    (∀ t ∈ delta, (x t).Plain) → (∀ t ∈ delta, (y t).Plain) →
    Arc x → Arc y → ∀ lam j, ∀ {t}, t ∈ delta →
      HasDifZ (fun s => phaseTap lam (x s) (y s) j) t 1
        (phaseTap lam (difZ x t 1) (y t) j + phaseTap lam (x t) (difZ y t 1) j)
  phaseTap_act {x y : Sheaf} :
    x.Plain → y.Plain → ∀ lam r φ j,
      phaseTap lam (x.act r φ) (y.act r φ) j = phaseTap lam x y j
  phaseTap_rTurn_left {x y : Sheaf} :
    x.Plain → y.Plain → ∀ lam a j, phaseTap lam (x.rTurn a) y j = -phaseTap lam x (y.rTurn a) j

  -- All sites
  lifts_site_budPair {x y : Bank} {lam : Dose} :
    x.Plain → y.Plain → Lifts lam → Lifts (fun i => budPair (lam i) (x i) (y i))
  liftsOn_costPair {P R : Type} [Reps P R] {U} {x y : P → Bank} {lam : P → Dose} :
    (∀ t ∈ U, (x t).Plain) → (∀ t ∈ U, (y t).Plain) →
    Bank.Joint x U → Bank.Joint y U →
    LiftsOn (fun t : P × Site => lam t.1 t.2) {t | t.1 ∈ U} →
      LiftsOn (fun t => Bank.costPair (lam t) (x t) (y t)) U
  price_costPair {x y : Bank} {lam : Dose} {p q} :
    x.Plain → y.Plain → Price p x → Price q y → Lifts lam → Price 0 lam →
      Price (p+q-40-Jj) (Bank.costPair lam x y)
  arc_costPair {x y : K → Bank} {lam : K → Dose} :
    (∀ t ∈ delta, (x t).Plain) → (∀ t ∈ delta, (y t).Plain) →
    Arc x → Arc y → (∀ t ∈ delta, Lifts (lam t)) → Arc lam →
      Arc (fun t => Bank.costPair (lam t) (x t) (y t))
  hasDifZ_costPair {x y : K → Bank} {lam : Dose} :
    (∀ t ∈ delta, (x t).Plain) → (∀ t ∈ delta, (y t).Plain) →
    Arc x → Arc y → Lifts lam → ∀ {t}, t ∈ delta →
      HasDifZ (fun s => Bank.costPair lam (x s) (y s)) t 1
        (Bank.costPair lam (difZ x t 1) (y t) + Bank.costPair lam (x t) (difZ y t 1))
  costPair_reindex {x y : Bank} {lam : Dose} {e : Site ≃ Site} :
    x.Plain → y.Plain → Lifts lam → Lifts e →
      Bank.costPair (lam ∘ e) (x ∘ e) (y ∘ e) = Bank.costPair lam x y

  -- Positive definite
  le_budPair {x : Sheaf} :
    x.Plain → ∀ w, 2 * knorm2 (x w)^2 ≤ budPair 1 x x
  price_of_budPair {x : Sheaf} {p} :
    x.Plain → Price p (budPair 1 x x) → Price (p/2-20) x
  budPair_le_pair {x : Bank} :
    x.Plain → ∀ i, budPair 1 (x i) (x i) ≤ Bank.pair x x

end Degree

export Degree.PairTheory
  (liftsOn_word_kip2 integrableZ_budPair liftsOn_budPair price_budPair arc_budPair hasDifZ_budPair
   budPair_act budPair_rTurn_left liftsOn_phaseTap price_phaseTap arc_phaseTap hasDifZ_phaseTap
   phaseTap_act phaseTap_rTurn_left)

alias Sheaf.Plain.le_budPair := Degree.PairTheory.le_budPair
alias Sheaf.Plain.price_of_budPair := Degree.PairTheory.price_of_budPair
alias Bank.Plain.budPair_le_pair := Degree.PairTheory.budPair_le_pair

variable [Degree.PairTheory]

namespace Sheaf

theorem Plain.budPair_nonneg {x : Sheaf} (hx : x.Plain) : 0 ≤ budPair 1 x x :=
  (mul_nonneg (by norm_num) (sq_nonneg _)).trans (hx.le_budPair 0)

theorem Plain.budPair_zero {x : Sheaf} (hx : x.Plain) : budPair 1 x x = 0 ↔ x = 0 := by
  refine ⟨fun h => PriceGroup.sep fun p => ?_, ?_⟩
  · rw [show p = (p+20)*2/2-20 by ring]
    exact hx.price_of_budPair (by rw [h]; exact .zero)
  · rintro rfl
    exact budPair_bilinear.zero_left 0

end Sheaf

namespace Bank

export Degree.PairTheory (lifts_site_budPair liftsOn_costPair price_costPair
  arc_costPair hasDifZ_costPair costPair_reindex)

section
variable {x : Bank}

theorem Plain.le_pair (hx : x.Plain) (i w) : 2 * knorm2 (x i w)^2 ≤ pair x x :=
  ((hx.site i).le_budPair w).trans (hx.budPair_le_pair i)

theorem Plain.pair_nonneg (hx : x.Plain) : 0 ≤ pair x x :=
  (hx.site 0).budPair_nonneg.trans (hx.budPair_le_pair _)

theorem Plain.pair_zero (hx : x.Plain) : pair x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact (hx.site i).budPair_zero.mp
      (((hx.budPair_le_pair i).trans h.le).antisymm (hx.site i).budPair_nonneg)
  · rintro rfl
    exact pair_bilinear.zero_left 0

theorem Plain.price_of_pair (hx : x.Plain) {p} (h : Price p (pair x x)) :
    Price (p/2-20) x :=
  fun i => (hx.site i).price_of_budPair (h.of_abs_le
    (by rw [abs_of_nonneg (hx.site i).budPair_nonneg, abs_of_nonneg hx.pair_nonneg]
        exact hx.budPair_le_pair i))

end

section
variable {x y : Bank}

theorem costPair_act (hx : x.Plain) (hy : y.Plain) (lam r φ) :
    costPair lam (x.act r φ) (y.act r φ) = costPair lam x y :=
  integralZ_congr fun i _ => budPair_act (hx.site i) (hy.site i) _ r (φ i)

theorem pair_act (hx : x.Plain) (hy : y.Plain) (r φ) :
    pair (x.act r φ) (y.act r φ) = pair x y := by
  rw [← costPair_one, costPair_act hx hy, costPair_one]

theorem costPair_rTurn_left (hx : x.Plain) (hy : y.Plain) (lam a) :
    costPair lam (x.rTurn a) y = -costPair lam x (y.rTurn a) := by
  unfold costPair
  rw [← integralZ_neg]
  exact integralZ_congr fun i _ => budPair_rTurn_left (hx.site i) (hy.site i) _ a

theorem pair_rTurn_left (hx : x.Plain) (hy : y.Plain) (a) :
    pair (x.rTurn a) y = -pair x (y.rTurn a) := by
  rw [← costPair_one, costPair_rTurn_left hx hy, costPair_one]

theorem pair_reindex (hx : x.Plain) (hy : y.Plain) {e : Site ≃ Site} (he : ZoomCalc.Lifts e) :
    pair (x ∘ e) (y ∘ e) = pair x y := by
  rw [← costPair_one, ← costPair_one]
  exact costPair_reindex hx hy (lam := 1) (LiftsOn.const _) he

theorem price_pair (hx : x.Plain) (hy : y.Plain) {p q} (hp : Price p x) (hq : Price q y) :
    Price (p+q-40-Jj) (pair x y) := by
  rw [← costPair_one]
  exact price_costPair hx hy hp hq (LiftsOn.const _) .one

end

theorem liftsOn_pair {P R : Type} [Reps P R] {U} {x y : P → Bank}
    (hx : ∀ t ∈ U, (x t).Plain) (hy : ∀ t ∈ U, (y t).Plain) (lx : Joint x U) (ly : Joint y U) :
    LiftsOn (fun t => pair (x t) (y t)) U := by
  simp only [← costPair_one]
  exact liftsOn_costPair hx hy lx ly (LiftsOn.const _)

theorem arc_pair {x y : K → Bank}
    (hx : ∀ t ∈ delta, (x t).Plain) (hy : ∀ t ∈ delta, (y t).Plain) (ax : Arc x) (ay : Arc y) :
    Arc (fun t => pair (x t) (y t)) := by
  simp only [← costPair_one]
  exact arc_costPair hx hy ax ay (fun _ _ => LiftsOn.const _) (.const _)

theorem hasDifZ_pair {x y : K → Bank}
    (hx : ∀ t ∈ delta, (x t).Plain) (hy : ∀ t ∈ delta, (y t).Plain) (ax : Arc x) (ay : Arc y)
    {t} (ht : t ∈ delta) :
    HasDifZ (fun s => pair (x s) (y s)) t 1
      (pair (difZ x t 1) (y t) + pair (x t) (difZ y t 1)) := by
  simp only [← costPair_one]
  exact hasDifZ_costPair hx hy ax ay (LiftsOn.const _) ht

end Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
