module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Log
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Cup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Soft elliptic tools

Verification of `Soft.Log` and `Soft.Cup`. See those files also for context,
definitions, and conclusions. These are linear tools for the meridian-plane
elliptic problem. We rely on prior work on:

* extrapolation (the zoom manifold calculus)
* singular kernels (the log pairing, which gives us in particular
  regularity, reciprocity and Green's formulas).

We will also want **sharp** prices, with *no* loss from a zone's aspect
ratio, the regularity width, etc.

* First we give the Poisson estimates on the plane, including
  the full two derivatives at bound, and the gradient estimate
  with gain from thin support. We work by regularization of the log kernel,
  mixed finite differences, and an elementary integral estimate involving
  weights.
* Then we prove the properties of the extension operator from a regular
  star-shaped subdomain mapped to unit scale, including the estimate
  one derivative up.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft

set_option autoImplicit false

noncomputable section

section
open scoped KArith

open ZoomCalc

/-! ## Integrating borderline weights

For prices, integrating a compactly supported liftable function against a
cut-off reciprocal distance in one dimension costs **nothing**, at any
cutoff: this uses the usual primitive, as logarithms are free. So we can
just bound the integrand times distance.

We iterate this observation on the meridian plane. In particular if the
source is in a thin annulus, the gradient of its potential enjoys the full
volume gain, even at points in that very annulus: pay the singularity by
the weight in a tangential coordinate, get the volume gain from a transverse
one.
-/

namespace PotProof

section
variable [Zoom] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

section

omit [IntegrationTheory] [ElemTheory] in
lemma weighted {P Q : Type} [Reps P Q] (μ : MeasureZ P) [μ.Finite] [μ.Pos]
    (hne : μ.set.Nonempty) {f : P → A} (hf : LiftsOn f μ.set)
    {g : P → K} (hg : LiftsOn g μ.set) (hg' : ∀ x ∈ μ.set, 0 < g x)
    {p : ℝ} (hp : ∀ x ∈ μ.set, Price p (g x • f x))
    (ht : Price 0 (∫ᶻ x, (g x)⁻¹ ∂μ)) :
    Price p (integralZ μ f) := by
  have hl : LiftsOn (fun x => Cart.size (f x)) μ.set :=
    LiftsOn.comp Cart.lifts_size hf (Set.mapsTo_univ ..)
  obtain ⟨a, ha, h⟩ := μ.compact_set.exists_isMaxOn hne (hg.mul hl)
  have e : Price p (g a * Cart.size (f a)) := by
    have z := Cart.price_size.mpr (hp a ha)
    rwa [Cart.size_smul, abs_of_pos (hg' a ha)] at z
  have i := hg.inv fun x hx => (hg' x hx).ne'
  have r := e.mul ht
  rw [add_zero, ← integralZ_const_mul] at r
  apply Cart.price_size.mp
  refine r.of_le (Cart.size_nonneg _) ?_
  apply (size_integralZ_le_integralZ_size hf.integrableZ).trans
  apply integralZ_mono hl.integrableZ ((LiftsOn.const _).mul i).integrableZ
  intro y hy
  rw [← div_eq_mul_inv, le_div_iff₀ (hg' y hy), mul_comm]
  exact h hy

lemma weight1_box {f : K → A} {l r b : K} (hlr : l ≤ r)
    (hl : LiftsOn f (Set.uIcc l r)) {p : ℝ}
    (hp : ∀ y ∈ Set.uIcc l r, Price p ((y - b) • f y)) :
    Price p (∫ᶻ y in l..r, f y) := by
  obtain ⟨q, hq⟩ := ((boxZ_set_k l r) ▸ (boxZ l r).compact_set :
    CompactZ (Set.uIcc l r)).exists_price_image hl
  let s := mon (p - q)
  have hs : 0 < s := mon_pos _
  let g (y : K) := K.sqrt ((y - b) ^ 2 + s ^ 2)
  have hp' (y : K) := add_pos_of_nonneg_of_pos (sq_nonneg (y - b)) (pow_pos hs 2)
  have hg (y) : 0 < g y := K.sqrt_pos.mpr (hp' y)
  have hn (y) : y - b + g y ≠ 0 := by
    intro h
    have he : g y ^ 2 = (y - b) ^ 2 + s ^ 2 := K.sq_sqrt (hp' y).le
    karith [h * (g y - (y - b)), he, pow_pos hs 2]
  have h₁ := (LiftsOn.id (U := Set.uIcc l r)).sub (.const b)
  have h₂ : LiftsOn g (Set.uIcc l r) := ((h₁.pow 2).add (.const _)).sqrt
  have hd (y) : HasDifZ (fun t => K.log (t - b + g t)) y 1 ((g y)⁻¹) := by
    have h : HasDifZ (fun t => t - b) y 1 (1 - 0) := HasDifZ.id.sub (.const _)
    have hh := ((h.pow 2).add (.const (s ^ 2))).sqrt (hp' y)
    refine ((h.add hh).log (hn y)).congr_value ?_
    norm_num only [sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, add_zero]
    change (1 + (2 * (y - b)) / (2 * g y)) / (y - b + g y) = _
    rw [mul_div_mul_left _ _ two_ne_zero, div_eq_iff (hn y), div_eq_mul_inv]
    karith [inv_mul_cancel₀ (hg y).ne']
  have : (boxZ l r).Pos := pos_of_mass_nonneg (by rw [boxZ_mass_k]; exact sub_nonneg.mpr hlr)
  refine weighted (boxZ l r) ?_ ?_ ?_ (fun y _ => hg y) ?_ ?_
  · rw [boxZ_set_k]; exact ⟨_, Set.left_mem_uIcc⟩
  · rwa [boxZ_set_k]
  · rwa [boxZ_set_k]
  · rw [boxZ_set_k]
    intro y hy
    unfold g s
    zprice [hp y hy, hq y hy]
  · rw [integralZ_eq_sub ((h₁.add h₂).log fun t _ => hn t)
      (h₂.inv fun t _ => (hg t).ne') (fun y _ => hd y)]
    exact (Price.log _).sub (.log _)

theorem weight1 {f : K → A} (hi : IntegrableZ f volumeZ)
    {p : ℝ} {b : K} (hp : ∀ y, Price p ((y - b) • f y)) :
    Price p (∫ᶻ y, f y) := by
  obtain ⟨q, hq⟩ := hi.boundSupport
  let r := mon (q - 1)
  have h : -r ≤ r := neg_le_self (mon_pos _).le
  rw [volumeZ_eq_boxZ (a := -r) (b := r) hi.lifts (fun _ => h)]
  · exact weight1_box h (hi.lifts.mono (Set.subset_univ _)) fun y _ => hp y
  · rw [boxZ_set_k, Set.uIcc_of_le h]
    intro y hn
    apply abs_le.mp
    unfold r
    zprice +sign [hq y hn]
end

/-- Iterate the one-dimensional estimate. The center in the transverse
direction may depend arbitrarily on the slice (we will choose a point in
the support). -/
theorem weight2 {f : KV 2 → A} (hi : IntegrableZ f volumeZ)
    (i : Fin 2) (a : K) {p : ℝ}
    (hp : ∀ z, ∃ b : K, ∀ y, y i = z →
      Price p ((y i.rev - b) • (z - a) • f y)) :
    Price p (∫ᶻ y, f y) := by
  let e (x : K × K) : KV 2 := fun j => if j = i then x.1 else x.2
  have he : Cart.Reindex e := by
    let σ : ((j : Fin 2) × Unit) ≃ Unit ⊕ Unit :=
      { toFun := fun j => if j.1 = i then .inl () else .inr ()
        invFun := Sum.elim (fun _ => ⟨i, ()⟩) (fun _ => ⟨i.rev, ()⟩)
        left_inv := fun ⟨j, ()⟩ => by fin_cases i <;> fin_cases j <;> rfl
        right_inv := fun j => by cases j <;> fin_cases i <;> rfl }
    exact ⟨σ, fun x ⟨j, ()⟩ => by fin_cases i <;> fin_cases j <;> rfl⟩
  have h : IntegrableZ (fun x => f (e x)) volumeZ := by
    obtain ⟨q, hq⟩ := hi.boundSupport
    exact (hi.lifts.comp he.lifts (Set.mapsTo_univ ..)).integrable_volumeZ
      ⟨q, fun x hn => he.price_iff.mp (hq _ hn)⟩
  rw [← volumeZ_reindex he hi, volumeZ_prod h]
  apply weight1 (b := a)
  · intro z
    have hz : IntegrableZ (fun t => f (e (z, t))) volumeZ := by
      obtain ⟨q, hq⟩ := h.boundSupport
      exact (h.lifts.comp ((LiftsOn.const z).pair .id) (Set.mapsTo_univ ..)).integrable_volumeZ
        ⟨q, fun t hn => (hq (z, t) hn).snd⟩
    rw [← integralZ_smul]
    obtain ⟨b, hb⟩ := hp z
    apply weight1 (b := b) (hz.const_smul _)
    intro t
    have hne : i.rev ≠ i := by fin_cases i <;> decide
    have hrev : e (z, t) i.rev = t := ite_eq_right hne
    have hh := hb (e (z, t)) (ite_eq_left rfl)
    rwa [hrev] at hh
  · apply integrableZ_integralZ
    · exact h.lifts.mono (Set.subset_univ _)
    · rw [volumeZ_set, Set.univ_prod_univ]; exact h.support

/-- Volume price gain for a region with one possible inverse-distance loss. -/
def Reach (A : Type)
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {R : Type} [Reps A R]
    (u : Set (KV 2)) (b : ℝ) : Prop :=
  ∀ ⦃f : KV 2 → A⦄ (_ : IntegrableZ f volumeZ) (_ : ∀ y, f y ≠ 0 → y ∈ u)
    (x : KV 2) {p : ℝ}
    (_ : ∀ y (i : Fin 2), Price p ((y i - x i) • f y)),
    Price (p + b) (∫ᶻ y, f y)

variable {u : Set (KV 2)} {b : ℝ}

omit [IntegrationTheory] [GenericTheory] [ElemTheory]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem Reach.gain (h : Reach A u b)
    {f : KV 2 → A} (hi : IntegrableZ f volumeZ) (hs : ∀ y, f y ≠ 0 → y ∈ u)
    {c : KV 2} {r} (hr : ∀ y ∈ u, Price r (y - c))
    {p} (hp : ∀ y, Price p (f y)) :
    Price (p + r + b) (∫ᶻ y, f y) := by
  apply h hi hs c
  intro y i
  by_cases hn : f y = 0
  · rw [hn, smul_zero]; exact .zero
  rw [add_comm]
  exact ((hr y (hs y hn)).apply i).smul (hp y)

lemma reach_slices (i : Fin 2)
    (h : ∀ y ∈ u, ∀ z ∈ u, y i = z i → Price b (y i.rev - z i.rev)) :
    Reach A u b := by
  intro f hi hs x p hp
  refine weight2 hi i (x i) (fun a => ?_)
  by_cases hne : ∃ z ∈ u, z i = a
  · obtain ⟨z, hz, rfl⟩ := hne
    refine ⟨z i.rev, fun y hy => ?_⟩
    by_cases hn : f y = 0
    · rw [hn, smul_zero, smul_zero]; exact .zero
    have py := h y (hs y hn) z hz hy
    rw [← hy, add_comm]
    exact py.smul (hp y i)
  · refine ⟨0, fun y hy => ?_⟩
    have hy' : f y = 0 := by
      by_contra hn
      exact hne ⟨y, hs y hn, hy⟩
    rw [hy', smul_zero, smul_zero]
    exact .zero

theorem reach_ball (c : KV 2) (b : ℝ) :
    Reach A {y | Price b (y - c)} b := by
  refine reach_slices 0 ?_
  intro y hy z hz _
  change Price b (y - c) at hy
  have hz : Price b (y - z) := sub_sub_sub_cancel_right y z c ▸ hy.sub hz
  exact hz.apply _

omit [IntegrationTheory] [GenericTheory] [ElemTheory] in
lemma reach_glue {a : KV 2 → K} (ha : Lifts a)
    (pos : Reach A {y | y ∈ u ∧ 0 < a y} b)
    (neg : Reach A {y | y ∈ u ∧ a y < 1} b) :
    Reach A u b := by
  intro f hi hs x p hp
  have piece {g : KV 2 → K} (hg : Lifts g) (h : Reach A {y | y ∈ u ∧ 0 < g y} b) :
      Price (p + b) (∫ᶻ y, K.smoothTransition (g y) • f y) := by
    refine h (hi.smul_left (LiftsOn.smoothTransition hg)) ?_ x ?_
    · intro y hn
      refine ⟨hs y (fun e => hn (by rw [e, smul_zero])), lt_of_not_ge (fun e => ?_)⟩
      rw [K.smoothTransition.zero_of_nonpos e, zero_smul] at hn
      contradiction
    · intro y i
      rw [smul_comm]
      simpa only [zero_add] using (Price.smoothTransition (g y)).smul (hp y i)
  have neg' : Reach A {y | y ∈ u ∧ 0 < 1 - a y} b := by simpa only [sub_pos]
  have h := (piece ha pos).add (piece ((LiftsOn.const _).sub ha) neg')
  simpa only [← integralZ_add, ← add_smul, K.smoothTransition.one_sub,
    add_sub_cancel, one_smul] using h

omit [IntegrationTheory] [GenericTheory] [ElemTheory]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma Reach.mono {v : Set (KV 2)} (h : Reach A u b) (hv : v ⊆ u) :
    Reach A v b :=
  fun _ hi hs => h hi (fun y hy => hv (hs y hy))

omit [IntegrationTheory] [GenericTheory] [ElemTheory] in
lemma dot2 (y : KV 2) (i : Fin 2) :
    y ⬝ᵥ y = (y i) ^ 2 + (y i.rev) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_two, sq]
  fin_cases i
  · rfl
  · rw [add_comm]; rfl

omit [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem price0_ring (hb : 0 ≤ b) {y : KV 2} (h : Price b (y ⬝ᵥ y - 1)) :
    Price 0 y := by
  have hp : Price 0 (y ⬝ᵥ y) := sub_add_cancel (y ⬝ᵥ y) 1 ▸ (h.mono hb).add Price.one
  rw [price_pi_iff]
  intro i
  rw [dot2 y i] at hp
  have hi := hp.of_le (sq_nonneg (y i)) (le_add_of_nonneg_right (sq_nonneg _))
  zprice [hi]

lemma reach_strip (i : Fin 2)
    (hu : ∀ y ∈ u, Price b (y ⬝ᵥ y - 1))
    (hs : Reach A {y | y ∈ u ∧ -1 / 2 < y i.rev ∧ y i.rev < 1 / 2} b) :
    Reach A u b := by
  have secant {y z} (hy : y ∈ u) (hz : z ∈ u) (he : y i = z i)
      (hl : Low 0 (y i.rev + z i.rev)) : Price b (y i.rev - z i.rev) := by
    have eq : (y ⬝ᵥ y - 1) - (z ⬝ᵥ z - 1) =
        (y i.rev - z i.rev) * (y i.rev + z i.rev) := by
      rw [dot2 y i, dot2 z i, he]
      karith
    have hp := (hu y hy).sub (hu z hz)
    rw [eq] at hp
    zprice [hp, hl]
  have hl : Lifts (fun y : KV 2 => 4 * y i.rev) := (LiftsOn.const _).mul (LiftsOn.id.apply _)
  refine reach_glue (LiftsOn.sub hl (.const 1)) (reach_slices i ?_) ?_
  · rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ he
    apply secant hy hz he
    have : 1 / 2 < y i.rev + z i.rev := by karith [hy', hz']
    zprice +sign [this]
  refine reach_glue ((LiftsOn.neg hl).sub (.const 1)) (reach_slices i ?_) (hs.mono ?_)
  · rintro y ⟨⟨hy, _⟩, hy'⟩ z ⟨⟨hz, _⟩, hz'⟩ he
    apply secant hy hz he
    have : y i.rev + z i.rev < -1 / 2 := by karith [hy', hz']
    zprice +sign [this]
  · rintro y ⟨⟨hy, h⟩, g⟩
    exact ⟨hy, by karith [g], by karith [h]⟩

theorem reach_ring (hb : 0 ≤ b) :
    Reach A {y | Price b (y ⬝ᵥ y - 1)} b := by
  rcases hb.eq_or_lt with rfl | hb
  · refine (reach_ball 0 _).mono (fun y hy => ?_)
    change Price 0 (y - 0)
    rw [sub_zero]
    exact price0_ring le_rfl hy
  apply reach_strip 0 (fun _ => id)
  apply reach_strip 1 (fun _ h => h.1)
  refine (reach_ball 0 _).mono ?_
  rintro y ⟨⟨hy, h, g⟩, h', g'⟩
  change -1 / 2 < y 0 at h'
  change y 0 < 1 / 2 at g'
  have ht : y ⬝ᵥ y - 1 < -1 / 2 := by
    rw [dot2 y 0]
    karith [h * g, h' * g']
  change Price b (y ⬝ᵥ y - 1) at hy
  exfalso
  zprice +sign [hb, hy, ht]
end

/-! ## Regularized kernel, including away from the singularity (`s=0`) -/

open Pot

variable [Zoom]

lemma price_screen (s : K) (x : KV 2) : Price 0 (screen s x) := by
  unfold screen
  zprice [Price.log (s ^ 2 + x ⬝ᵥ x)]

lemma screen_zero : screen 0 = kernel := by
  funext x
  simp only [screen, kernel, sq, mul_zero, zero_add]

lemma price_kernel (x : KV 2) : Price 0 (kernel x) :=
  screen_zero ▸ price_screen 0 _

lemma dot_nonneg (x : KV 2) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma rad_exact {x : K × KV 2} {t} (h : ExactPrice t x) :
    ExactPrice (2 * t) (x.1 ^ 2 + x.2 ⬝ᵥ x.2) := by
  refine ⟨by zprice [h], fun hf => h.low (high_prod_iff.mpr ⟨?_, high_pi_iff.mpr ?_⟩)⟩
  · have e := le_add_of_nonneg_right (a := x.1 ^ 2) (dot_nonneg x.2)
    zprice +sign [hf, e]
  · intro i
    rw [dot2 x.2 i] at hf
    have e : (x.2 i) ^ 2 ≤ x.1 ^ 2 + ((x.2 i) ^ 2 + (x.2 i.rev) ^ 2) :=
      le_add_of_nonneg_of_le (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
    zprice +sign [hf, e]

lemma screen_joint [ElemTheory] {x : K × KV 2} {w} (h : Low w x) :
    Hol (fun z => screen z.1 z.2) (disc w x) := by
  intro g hg hdisc
  unfold screen
  simp only [div_eq_mul_inv]
  apply Arc.mul _ (.const _)
  obtain ⟨t, ht⟩ := exists_exact h.ne_zero
  have e {s} (hs : s ∈ delta) : ExactPrice t (g s) := by
    have hz : High w (g s - x) := hdisc hs
    have h' := ht.add (hz.mono (ht.low_iff.mp h))
    rwa [add_sub_cancel] at h'
  have f {s} (hs : s ∈ delta) := rad_exact (e hs)
  apply Arc.log _ (f zero_mem_delta).low
    (fun _ hs => (f hs).price.sub (f zero_mem_delta).price)
  simp_rw [fun y => dot2 y 0]
  exact (hg.fst.pow 2).add (((hg.snd.apply _).pow 2).add ((hg.snd.apply _).pow 2))

lemma hol_slice {s : K} {x : KV 2} {w} {f : K → KV 2 → K}
    (hf : Hol (fun z => f z.1 z.2) (disc w (s, x))) :
    Hol (f s) (disc w x) := by
  intro g hg hh
  exact hf ((Arc.const s).pair hg)
    (by
      intro t ht
      rw [mem_disc, Prod.mk_sub_mk, sub_self]
      exact high_prod_iff.mpr ⟨.zero, hh ht⟩)

lemma hol_screen [ElemTheory] (s : K) {x : KV 2} {w} (h : Low w x) :
    Hol (screen s) (disc w x) :=
  hol_slice (screen_joint (fun z => h z.snd))

lemma hol_kernel [ElemTheory] {x : KV 2} {w} (h : Low w x) :
    Hol kernel (disc w x) :=
  screen_zero ▸ hol_screen 0 h

lemma lifts_screen {s : K} (hs : s ≠ 0) :
    Lifts (screen s) := by
  unfold screen
  simp only [div_eq_mul_inv]
  apply LiftsOn.mul _ (.const _)
  refine LiftsOn.log ?_ (fun x _ => (add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero hs) (dot_nonneg x)).ne')
  simp_rw [fun y => dot2 y 0]
  exact (LiftsOn.const _).add
    (((LiftsOn.id.apply _).pow 2).add ((LiftsOn.id.apply _).pow 2))

lemma dot_ne {x : KV 2} (hx : x ≠ 0) : x ⬝ᵥ x ≠ 0 := by
  have hn : ((0 : K), x) ≠ 0 := fun e => hx (congrArg Prod.snd e)
  obtain ⟨_, ht⟩ := exists_exact hn
  simpa only [sq, mul_zero, zero_add] using (rad_exact ht).ne_zero

lemma dif_kernel [ElemTheory] {x : KV 2} (hx : x ≠ 0) (v) :
    difZ kernel x v = (x ⬝ᵥ v) / (x ⬝ᵥ x) / (2 * K.pi) := by
  have hi := HasDifZ.id (x := x) (v := v)
  have h : HasDifZ (fun y => y ⬝ᵥ y) x v (2 * (x ⬝ᵥ v)) := by
    simp only [dotProduct, Fin.sum_univ_two]
    refine (((hi.apply 0).mul (hi.apply 0)).add
      ((hi.apply 1).mul (hi.apply 1))).congr_value ?_
    karith
  apply HasDifZ.difZ
  unfold kernel
  simp only [div_eq_mul_inv]
  refine ((h.log (dot_ne hx)).mul (.const _)).congr_value ?_
  simp only [mul_zero, add_zero, div_eq_mul_inv, mul_inv_rev]
  karith

section Differences

variable [ElemTheory] [ArcTheory]

lemma joint_sub {x y : K × KV 2} {w t} (hx : Low t x) (h : Price w (y - x)) :
    Price (w - t) (screen y.1 y.2 - screen x.1 x.2) := by
  by_cases ht : t < w
  · have z := (screen_joint hx).price_sub_disc (fun _ _ => price_screen ..)
      (h.high ht) mem_disc_self h
    rwa [zero_add] at z
  · exact ((price_screen ..).sub (price_screen ..)).mono (sub_nonpos.mpr (le_of_not_gt ht))

lemma screen_sub (s : K) {x y : KV 2} {w t} (hx : Low t x) (h : Price w (y - x)) :
    Price (w - t) (screen s y - screen s x) :=
  joint_sub (x := (s, x)) (y := (s, y)) (fun hh => hx hh.snd)
    (by rw [Prod.mk_sub_mk, sub_self]; exact Price.zero.pair h)

/-- Mixed finite difference estimate. -/
lemma screen_mixed (s : K) {x u v : KV 2} {t w} (hx : Low t x)
    (hu : Price w u) (hv : Price w v) :
    Price ((w - t) + (w - t)) ((screen s (x + u + v) - screen s (x + u)) -
      (screen s (x + v) - screen s x)) := by
  by_cases ht : t < w
  · have vh := hv.high ht
    have hh := hol_screen s hx
    have hf : Hol (fun y => screen s (y + v) - screen s y) (disc t x) :=
      (hh.comp (Hol.id.add (.const _)) (fun y hy => disc_subset hy (add_mem_disc vh))).sub hh
    rw [← add_sub_assoc]
    refine hf.price_sub_disc ?_ (add_mem_disc (hu.high ht)) mem_disc_self
      (by rwa [add_sub_cancel_left])
    intro y hy
    have hyl : Low t y := by zprice [hx, hy]
    exact screen_sub s hyl (by rwa [add_sub_cancel_left])
  · have h := sub_nonpos.mpr (le_of_not_gt ht)
    exact (((price_screen ..).sub (price_screen ..)).sub
      ((price_screen ..).sub (price_screen ..))).mono (add_nonpos h h)

end Differences

/-! ## Sharp potential estimates via regularization -/

section
open Filter

-- For the estimates we take convergence of regularization (`hl`) as
-- input. We get this convergence and various identities later, by
-- working with the log pairing.

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
variable {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {p : ℝ} {f : KV 2 → A}
variable (hi : IntegrableZ f volumeZ)
variable (hl : ∀ x, Convs (fun n => approx (mon n) f x) (pot f x))
variable (hp : ∀ y, Price p (f y))

include hi hp

omit [IntegrationTheory] [GenericTheory] in
lemma reach_lip {u : Set (KV 2)} {b} (hr : Reach A u b)
    (hs : ∀ y, f y ≠ 0 → y ∈ u)
    {s : K} (hn : s ≠ 0) {x x' : KV 2} {w} (hx : Price w (x' - x)) :
    Price (p + b + w) (approx s f x' - approx s f x) := by
  simp only [Pot.approx, ← integralZ_sub, ← sub_smul]
  have h (z : KV 2) : Lifts (fun y => screen s (z - y)) :=
    LiftsOn.comp (lifts_screen hn) ((LiftsOn.const _).sub .id) (Set.mapsTo_univ ..)
  rw [add_right_comm]
  apply hr (hi.smul_left (LiftsOn.sub (h _) (h _)))
    (fun y h' => hs y (fun z => h' (by rw [z, smul_zero]))) x
  intro y i
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, zero_smul]
    exact .zero
  obtain ⟨t, ht⟩ := exists_exact (sub_ne_zero.mpr hne)
  rw [show p + w = t + (w - t + p) by abel]
  exact (ht.price.sub_symm.apply i).smul
    ((screen_sub s ht.low (by rwa [sub_sub_sub_cancel_right])).smul (hp y))

include hl

/-- The kernel's mixed difference loses twice the price of the distance.
This is more than one should integrate in the Archimedean calculation.
Here we can simply use two weights (the log divergences are free, and
the estimate improves to the trivial bound very close in).

First estimate on regularized kernels. Then pass to the limit by
closedness of price bounds (`hl` is regularized convergence). -/
lemma mixed (x : KV 2) {u v} {w}
    (hu : Price w u) (hv : Price w v) :
    Price (p + w + w) ((pot f (x + u + v) - pot f (x + u)) - (pot f (x + v) - pot f x)) := by
  apply (((hl _).limZ.sub (hl _)).sub ((hl _).limZ.sub (hl _))).price
  refine Eventually.of_forall (fun n => ?_)
  simp only [Pot.approx, ← integralZ_sub, ← sub_smul]
  have h (z : KV 2) : Lifts (fun y => screen (mon n) (z - y)) :=
    LiftsOn.comp (lifts_screen (mon_pos _).ne') ((LiftsOn.const _).sub .id) (Set.mapsTo_univ ..)
  apply weight2
    (hi.smul_left (LiftsOn.sub (LiftsOn.sub (h _) (h _)) (LiftsOn.sub (h _) (h _)))) 0 (x 0)
  refine fun z => ⟨x 1, fun y hy => ?_⟩
  subst z
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, zero_smul, smul_zero]
    exact .zero
  obtain ⟨t, ht⟩ := exists_exact (sub_ne_zero.mpr hne)
  rw [show p + w + w = t + (t + (((w - t) + (w - t)) + p)) by abel]
  refine (ht.price.sub_symm.apply 1).smul ((ht.price.sub_symm.apply 0).smul
    (Price.smul ?_ (hp y)))
  rw [add_sub_right_comm (x + u), add_sub_right_comm x u, add_sub_right_comm x v]
  exact screen_mixed _ ht.low hu hv

omit hi hl hp [ElemTheory] [IntegrationTheory] [GenericTheory]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
lemma slope {x} {w} (hf : Hol f (disc w x)) {u} (hu : Price 0 u)
    (h : ∀ y ∈ disc w x, Price (p + w) (f y - f x)) :
    Price p (difZ f x u) := by
  have h' := (hf.sub (.const _)).price_difZ_disc h mem_disc_self hu
  rwa [(hf.at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_zero, add_zero,
    add_sub_cancel_right] at h'

/-- On an analytic disc, now recover the Hessian estimate by Cauchy twice.
This works no matter how small that disc is. -/
theorem hessian (x) (hh : HolAt (pot f) x) {v u} (hv : Price 0 v) (hu : Price 0 u) :
    Price p (difZ (fun z => difZ (pot f) z v) x u) := by
  obtain ⟨w, hh⟩ := hh
  apply slope (hh.hol_difZ_const (.disc ..) v) hu
  intro y hy
  let k := y - x
  have hk : High w k := hy
  have hxy : x + k = y := add_sub_cancel ..
  have gg := hh.comp (Hol.id.add (.const k))
    (fun z hz => disc_subset hz (add_mem_disc hk))
  have e := ((HasDifZ.id (v := v) (x := x)).add (.const k)).comp (hh.at_disc (add_mem_disc hk))
  rw [← hxy, ← add_zero v, ← e.difZ, add_zero,
    ← (gg.at_disc mem_disc_self).difZ_sub (hh.at_disc mem_disc_self)]
  apply slope (gg.sub hh) hv
  intro z hz
  have h := mixed hi hl hp x (mem_disc.mp hz).price hk.price
  rwa [add_sub_cancel] at h

omit [IntegrationTheory] [GenericTheory] in
lemma gain (hh : SmoothZ f Set.univ → ∀ x, HolAt (pot f) x)
    {u : Set (KV 2)} {b} (hr : Reach A u b)
    (hs : ∀ y, f y ≠ 0 → y ∈ u)
    {z : KV 2} {d} (hd : ∀ y ∈ u, Price d (y - z)) :
    Gain f (p + d + b) (p + b) := by
  have mul {g : KV 2 → K} (hg : Lifts g) {q}
      (hq : ∀ y, f y ≠ 0 → Price q (g y)) :
      Price (q + p + d + b) (∫ᶻ y, g y • f y) := by
    apply hr.gain (hi.smul_left hg)
      (fun y h => hs y (fun h' => h (by rw [h', smul_zero]))) hd
    intro y
    by_cases hy : f y = 0
    · rw [hy, smul_zero]; exact .zero
    exact (hq y hy).smul (hp y)
  have lk (n : ℕ) (x : KV 2) : Lifts (fun y => screen (mon n) (x - y)) :=
    LiftsOn.comp (lifts_screen (mon_pos _).ne') ((LiftsOn.const _).sub .id) (Set.mapsTo_univ ..)
  refine ⟨hr.gain hi hs hd hp, fun x => ?_, fun sm x v hv => ?_, ?_⟩
  · apply (hl x).limZ.price (Eventually.of_forall fun n => ?_)
    rw [← zero_add p]
    exact mul (lk n x) (fun _ _ => price_screen ..)
  · obtain ⟨_, hx⟩ := hh sm x
    apply slope hx hv
    intro y hy
    apply ((hl y).limZ.sub (hl x)).price
    exact Eventually.of_forall fun n => reach_lip hi hp hr hs (mon_pos _).ne' (mem_disc.mp hy).price
  · intro c r hc x t hx
    apply (hl x).limZ.sub_price
    filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
    simp only [approx, ← integralZ_smul, ← integralZ_sub, ← sub_smul]
    rw [show p + d + b + r - t = (r - t) + p + d + b by abel, ← screen_zero]
    apply mul (LiftsOn.sub (lk n x) (.const _))
    intro y hy
    apply joint_sub (x := (0, x - c)) (y := (mon n, x - y)) (fun h => hx h.snd)
    rw [Prod.mk_sub_mk, sub_zero, sub_sub_sub_cancel_left]
    exact ((Price.mon _).mono (Nat.ceil_le.mp hn)).pair (hc y hy).sub_symm

theorem ball (hh : SmoothZ f Set.univ → ∀ x, HolAt (pot f) x)
    {c : KV 2} {a} (hs : ∀ y, f y ≠ 0 → Price a (y - c)) :
    Gain f (p + 2 * a) (p + a) := by
  rw [two_mul, ← add_assoc]
  exact gain hi hl hp hh (reach_ball c a) hs (z := c) (fun _ h => h)

theorem ring (hh : SmoothZ f Set.univ → ∀ x, HolAt (pot f) x)
    {a} (ha : 0 ≤ a) (hs : ∀ y, f y ≠ 0 → Price a (y ⬝ᵥ y - 1)) :
    Gain f (p + a) (p + a) := by
  have hz (y : KV 2) (hy : Price a (y ⬝ᵥ y - 1)) : Price 0 (y - 0) := by
    rw [sub_zero]; exact price0_ring ha hy
  have h := gain hi hl hp hh (reach_ring ha) hs hz
  rwa [add_zero] at h

end

/-! ## Identification with the log pairing -/

open Wave.Mem Pack

local notation "cπ" => (2 * K.pi)⁻¹

lemma mem_pot {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : KV 2 → A) (x) :
    pot f x = cπ • logPotential f x := pot_eq f x

lemma mem_pair (x y : KV 2) : pairZ x y = x ⬝ᵥ y := by
  rw [pairZ_y, dotProduct, Fin.sum_univ_two]

lemma mem_screen (s x) : screen s x = cπ * regLog s x := by
  simp only [screen, regLog, mem_pair, div_eq_mul_inv, mul_inv_rev]
  karith

lemma mem_kernel (x) : kernel x = cπ * K.log (knorm x) := by
  rw [← screen_zero, mem_screen, regLog_zero]

variable {A R : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {f : KV 2 → A}

section
variable [IntegrationTheory]

omit [Module K A] [Prices A] [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R]
  [RepsCart A R] in
lemma reflect (hi : IntegrableZ f volumeZ) (x : KV 2) :
    IntegrableZ (fun y => f (x - y)) volumeZ := by
  obtain ⟨p, hp⟩ := hi.boundSupport
  obtain ⟨q, hq⟩ := exists_price x
  exact (hi.lifts.comp ((LiftsOn.const x).sub .id) (Set.mapsTo_univ ..)).integrable_volumeZ
    ⟨min p q, fun y hn => by zprice [hp _ hn, hq]⟩

lemma volume_reflect (hi : IntegrableZ f volumeZ) (x : KV 2) :
    (∫ᶻ y, f (x - y)) = ∫ᶻ y, f y := by
  rw [← volumeZ_neg (reflect hi x)]
  simp only [sub_neg_eq_add, add_comm x]
  exact volumeZ_translate x hi

variable [PolarTheory]

lemma scale (hi : IntegrableZ f volumeZ) {t : K} (ht : t ≠ 0) (x : KV 2) :
    t ^ 2 • pot (fun y => f (t • y)) x =
      pot f (t • x) - (K.log t / (2 * K.pi)) • ∫ᶻ y, f y := by
  simp only [mem_pot, logPotential, smul_sub]
  rw [smul_comm, logPair_scale (reflect hi _) ht, volume_reflect hi, smul_sub, smul_smul,
    div_eq_mul_inv, mul_comm cπ (K.log t)]

lemma orthogonal (hi : IntegrableZ f volumeZ) (L : KV 2 →ₗ[K] KV 2)
    (hL : ∀ y, L y ⬝ᵥ L y = y ⬝ᵥ y) (x) :
    pot (fun y => f (L y)) x = pot f (L x) := by
  have h : KOrth L := by
    intro y z
    rw [mem_pair, mem_pair]
    have e := hL (y + z)
    simp only [map_add, add_dotProduct, dotProduct_add, hL] at e
    karith [e, dotProduct_comm (L y) (L z), dotProduct_comm y z]
  simp only [mem_pot, logPotential, map_sub]
  exact congrArg (cπ • ·) (logPair_orth (reflect hi _) h)

lemma off (hi : IntegrableZ f volumeZ) {x : KV 2} {w}
    (h : ∀ y, f y ≠ 0 → Low w (x - y)) :
    IntegrableZ (fun y => kernel (x - y) • f y) volumeZ ∧
    pot f x = ∫ᶻ y, kernel (x - y) • f y := by
  have b (y) (hy : f (x - y) ≠ 0) : mon (w + 1) ≤ knorm y := by
    have z := h _ hy
    rw [sub_sub_cancel] at z
    zprice +sign [low_knorm_iff.mpr z, knorm_nonneg y]
  obtain ⟨hi', e⟩ := logPair_far (reflect hi x) (mon_pos _) b
  simp only [mem_pot, logPotential, e, mem_kernel, mul_smul]
  constructor
  · simpa only [sub_sub_cancel] using (reflect hi' x).const_smul cπ
  · rw [← volume_reflect hi' x, ← integralZ_smul]
    simp only [sub_sub_cancel]

lemma hol_off [ElemTheory] (hi : IntegrableZ f volumeZ) {x : KV 2} {w}
    (h : ∀ y, f y ≠ 0 → Low w (x - y)) :
    Hol (pot f) (disc w x) := by
  have b {z} (hz : z ∈ disc w x) (y) (hy : f y ≠ 0) : Low w (z - y) := by
    zprice [h y hy, hz, sub_sub_sub_cancel_right z x y]
  refine Hol.congr ?_ (fun _ hz => (off hi (b hz)).2.symm)
  refine hol_integralZ (fun y _ => ?_) (fun _ hz => (off hi (b hz)).1)
  by_cases hy : f y = 0
  · simp only [hy, smul_zero]
    exact .const _
  · refine ((hol_kernel (h y hy)).comp (.sub .id (.const y)) ?_).smul (.const _)
    intro z hz
    rw [mem_disc, sub_sub_sub_cancel_right]
    exact hz

lemma approx_limit (hi : IntegrableZ f volumeZ) (x) :
    Convs (fun n => approx (mon n) f x) (pot f x) := by
  have e (n : ℕ) : approx (mon n) f x = cπ • regPair (mon n) (fun y => f (x - y)) := by
    have ih : IntegrableZ (fun y => screen (mon n) (x - y) • f y) volumeZ :=
      hi.smul_left ((lifts_screen (mon_pos _).ne').comp ((LiftsOn.const x).sub .id)
        (Set.mapsTo_univ ..))
    rw [approx, ← volume_reflect ih x, regPair, ← integralZ_smul]
    simp only [sub_sub_cancel, mem_screen, mul_smul]
  simp only [e, mem_pot]
  exact (convs_logPair (reflect hi x)).limZ.const_smul cπ

omit [IntegrationTheory] in
lemma swap {f g : KV 2 → KC} (hi : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    (∫ᶻ x, g x * pot f x) = ∫ᶻ x, f x * pot g x := by
  simp only [mem_pot, mul_smul_comm, integralZ_smul]
  rw [integralZ_mul_logPotential_swap hg hi]

omit [IntegrationTheory] in
lemma reciprocity (hi : IntegrableZ f volumeZ) {g : KV 2 → K} (hg : IntegrableZ g volumeZ) :
    (∫ᶻ x, g x • pot f x) = ∫ᶻ y, pot g y • f y := by
  let k := Algebra.linearMap K KC
  have m (a : K) (b : KC) : a • b = k a * b := Algebra.smul_def ..
  apply Cart.coord.injective
  funext i
  let L := (k.comp (LinearMap.proj i)).comp Cart.coord.toLinearMap
  apply KC.ofK_injective
  change L _ = L _
  simp only [map_integralZ, map_smul, m, ← pot_map]
  rw [swap (hi.comp (LiftsOn.id.linear L) (map_zero L))
    (hg.comp (LiftsOn.id.linear k) (map_zero k))]
  exact integralZ_congr' fun _ _ => mul_comm _ _

omit [PolarTheory] [Module K A] [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R]
    [RepsCart A R] in
lemma band (hi : IntegrableZ f volumeZ) {w} (hs : RegularZ w f Set.univ) :
    ∃ p, PhaseBand p w f :=
  let ⟨p, hp⟩ := hi.boundSupport
  ⟨-p, hi.lifts, by rw [neg_neg]; exact hp, fun _ => hs.hol _ (Set.mem_univ _)⟩

omit [IntegrationTheory] in
lemma lifts (hi : IntegrableZ f volumeZ) : Lifts (pot f) := by
  rw [show pot f = _ from funext (mem_pot f)]
  exact (LiftsOn.const _).smul (lifts_logPotential hi)

lemma regular (hi : IntegrableZ f volumeZ) {w} (hs : RegularZ w f Set.univ) :
    RegularZ w (pot f) Set.univ := by
  refine ⟨(lifts hi).restrict _, fun x _ => ?_⟩
  obtain ⟨_, h⟩ := band hi hs
  rw [show pot f = _ from funext (mem_pot f)]
  exact (Hol.const _).smul (hol_logPotential h x)

omit [IntegrationTheory] in
lemma dif (hs : SoftZ f) (x v) :
    difZ (pot f) x v = pot (fun y => difZ f y v) x := by
  rw [show pot f = _ from funext (mem_pot f), mem_pot]
  exact ((hasDifZ_logPotential hs x v).const_smul _).difZ

lemma lap [ArcTheory] [GenericTheory] (hs : SoftZ f) (x) :
    lap2 (pot f) x = f x ∧ pot (lap2 f) x = f x := by
  let m := ∑ i, pot (fun y => difZ (fun z => difZ f z (yAxis i)) y (yAxis i)) x
  have h : m = f x := by
    calc
      m = ∑ i, cπ • difZ (fun y => difZ (logPotential f) y (yAxis i)) x (yAxis i) := by
        apply Finset.sum_congr rfl
        intro i _
        have h₁ := fun y => (hasDifZ_logPotential hs y (yAxis i)).difZ
        rw [funext h₁, (hasDifZ_logPotential (hs.difZ _) x _).difZ, mem_pot]
      _ = f x := by
        rw [← Finset.smul_sum, lap_logPotential hs, inv_smul_smul₀]
        zprice []
  refine ⟨Eq.trans ?_ h, (pot_sum ..).trans h⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [funext (fun y => dif hs y (Pi.single i 1))]
  exact dif (hs.difZ _) x _

lemma laws [ArcTheory] [GenericTheory] [ElemTheory] (hi : IntegrableZ f volumeZ) :
    Pot.Laws f := by
  have sf (hs : SmoothZ f Set.univ) : SoftZ f :=
    let ⟨_, h⟩ := hs
    let ⟨_, b⟩ := band hi h
    b.softZ
  have hh (hs : SmoothZ f Set.univ) (x) : HolAt (pot f) x :=
    let ⟨w, h⟩ := hs
    ⟨w, (regular hi h).hol _ (Set.mem_univ _)⟩
  exact {
    approx_limit := approx_limit hi
    off h := (off hi h).2
    hol_off := hol_off hi
    lifts := lifts hi
    scale := scale hi
    orthogonal := orthogonal hi
    reciprocity := reciprocity hi
    regular := regular hi
    dif hs := dif (sf hs)
    lap hs x := (lap (sf hs) x).1
    pot_lap hs x := (lap (sf hs) x).2
    hessian hs _ hp x := hessian hi (approx_limit hi) hp x (hh hs x)
    ball hp := ball hi (approx_limit hi) hp hh
    ring hp := ring hi (approx_limit hi) hp hh
  }

lemma arc {f : K → KV 2 → A} (ha : ∀ y, Arc (fun t => f t y))
    (hi : ∀ t ∈ delta, IntegrableZ (f t) volumeZ) (x) :
    Arc (fun t => pot (f t) x) := by
  simp only [mem_pot, logPotential]
  exact (Arc.const _).smul (arc_logPair (fun _ => ha _) (fun t ht => reflect (hi t ht) x))

lemma dif_arc {f : K → KV 2 → A} (ha : ∀ y, Arc (fun t => f t y))
    (hi : ∀ t ∈ delta, IntegrableZ (f t) volumeZ) {t} (ht : t ∈ delta) (v x) :
    difZ (fun s => pot (f s) x) t v = pot (fun y => difZ (fun s => f s y) t v) x := by
  simp only [mem_pot, logPotential]
  exact ((hasDifZ_logPair_arc (fun _ => ha _) (fun t ht => reflect (hi t ht) x)
    ht v).const_smul _).difZ

omit [IntegrationTheory] in
lemma joint {P Q : Type} [Reps P Q] {U : Set P} {f : P → KV 2 → A}
    (hl : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ))
    {a} (hsupp : ∀ t ∈ U, ∀ y, f t y ≠ 0 → Price a y) :
    LiftsOn (fun z => pot (f z.1) z.2) (U ×ˢ Set.univ) := by
  simp only [mem_pot, logPotential]
  apply (LiftsOn.const _).smul
  refine LiftsOn.of_price_comp LiftsOn.id.snd fun p => ?_
  apply liftsOn_logPair (p := min a p)
  · exact hl.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.sub LiftsOn.id.snd))
      fun _ h => ⟨h.1.1.1, Set.mem_univ _⟩
  · rintro ⟨t, x⟩ ⟨⟨ht, _⟩, hx : Price p x⟩ y hn
    zprice [hsupp t ht (x - y) hn, hx]

end

omit [Zoom] in
public theorem theory [PolarTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
    [ElemTheory] : LogTheory where
  pot_laws := laws
  arc_pot := arc
  dif_pot := dif_arc
  liftsOn_pot := joint
  price_kernel := price_kernel
  hol_kernel := hol_kernel
  dif_kernel := dif_kernel
  price_integral_weight := weight1

end PotProof

/-! ## Extension from the pupil -/

namespace Cup

section
variable [Zoom] {w : ℝ} {d : Cup}

private lemma zero_ratio : d.ratio 0 = 0 := by
  have hz : krad (0 : KV 2) = 0 :=
    sq_eq_zero_iff.mp ((krad_sq _).trans (zero_dotProduct _))
  rw [ratio, hz, zero_div]

namespace Good
variable (g : d.Good w)
include g

lemma nonneg_ratio (y) : 0 ≤ d.ratio y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact zero_ratio.ge
  · exact div_nonneg (krad_nonneg _) (g.pos hy).le

lemma smul_ratio {a : K} (ha : 0 ≤ a) (y) :
    d.ratio (a • y) = a * d.ratio y := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_smul, zero_ratio, zero_mul]
  · have hk : krad (a • y) = a * krad y := by
      rw [← sq_eq_sq₀ (krad_nonneg _) (mul_nonneg ha.le (krad_nonneg _)), mul_pow,
        krad_sq, krad_sq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        sq, mul_assoc]
    rw [ratio, ratio, hk, g.hom ha, mul_div_assoc]

variable [KmanTheory]

lemma price_ratio (y) (p : ℝ) : Price p (d.ratio y) ↔ Price p y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_ratio]; exact iff_of_true .zero .zero
  rw [ratio]
  zprice [exactPrice_ksph_val (KSph.toSph y), KSph.krad_smul_toSph y, g.exact hy]

lemma lifts_ratio : Lifts d.ratio := by
  let u (x : KV 2) := (krad x)⁻¹ • x
  have kn {x : KV 2} (hx : x ≠ 0) : 0 < krad x :=
    lt_of_le_of_ne (krad_nonneg _) (KSph.krad_ne hx).symm
  have kl := (lifts_krad 2).restrict {x | x ≠ 0}
  have ul : LiftsOn u {x | x ≠ 0} := (kl.inv fun _ hx => (kn hx).ne').smul .id
  have up {x} (hx : x ≠ 0) : ExactPrice 0 (u x) :=
    show ExactPrice 0 ((krad x)⁻¹ • x) from
      KSph.val_toSph hx ▸ exactPrice_ksph_val (KSph.toSph x)
  have hl : LiftsOn d.height {x | x ≠ 0} :=
    (g.regular.liftsOn.comp ul fun _ hx => up hx).congr
      fun _ hx => g.hom (inv_pos.mpr (kn hx)) _
  have rl : LiftsOn d.ratio {x | x ≠ 0} := kl.div hl fun _ hx => (g.pos hx).ne'
  -- through zero, by approximation
  refine LiftsOn.glue_approx Bool fun p => ⟨fun b x => cond b (x ≠ 0) (High p x), ?_, ?_, ?_⟩
  · rintro (_|_)
    · exact .high .id _
    · exact .ne .id (.const _)
  · intro x _
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨false, High.zero⟩
    · exact ⟨true, hx⟩
  · rintro (_|_)
    · exact ⟨_, .const 0, fun _ _ hx => .sub .zero ((g.price_ratio ..).mpr (High.price hx))⟩
    · exact ⟨_, rl.mono (fun _ hx => hx.2), fun _ _ _ => by rw [sub_self]; exact .zero⟩

end Good

/-! ### Geometry at the rim

The ratio maps a width-ball into a width-ball. Ultimately this is a
consequence of the height slope bound.
-/

section
variable {B : Type}
  [AddCommGroup B] [Prices B] [Arcs B]

structure Move (w : ℝ) (f : KV 2 → B) (x : KV 2) : Prop where
  hol : Hol f (disc w x)
  mem : Set.MapsTo f (disc w x) (disc w (f x))

namespace Move

variable {x : KV 2} {f : KV 2 → B} {C : Type}
  [AddCommGroup C] [Prices C] [Arcs C]

lemma id : Move w (fun y => y) x := ⟨.id, fun _ hy => hy⟩

lemma congr {f' : KV 2 → B} (h : Move w f x) (e : Set.EqOn f f' (disc w x)) :
    Move w f' x :=
  ⟨h.hol.congr e, fun _ hy => e hy ▸ e mem_disc_self ▸ h.mem hy⟩

lemma pair {f' : KV 2 → C} (h : Move w f x) (h' : Move w f' x) :
    Move w (fun y => (f y, f' y)) x := by
  refine ⟨h.hol.pair h'.hol, ?_⟩
  rw [disc_prod]; exact fun _ hy => ⟨h.mem hy, h'.mem hy⟩

variable [Module K B] [Cart B] [Module K C] [Cart C] [ArcTheory]

lemma post (h : Move w f x) (hw : 0 ≤ w) (k : B → C)
    (hk : Hol k (disc 0 (f x))) (hp : ∀ b ∈ disc 0 (f x), Price 0 (k b)) :
    Move w (fun y => k (f y)) x := by
  have hm : Set.MapsTo f (disc w x) (disc 0 (f x)) := fun _ hy => High.mono (h.mem hy) hw
  refine ⟨hk.comp h.hol hm, fun y hy => mem_disc.mpr ?_⟩
  simpa only [zero_add, sub_zero] using hk.high_sub_disc hp (hm hy) mem_disc_self (h.mem hy)

lemma slope (h : Move w f x) {v} (hv : Price 0 v) : Price 0 (difZ f x v) := by
  apply PotProof.slope h.hol hv
  rw [zero_add]
  exact fun _ hy => High.price (h.mem hy)

end Move
end

namespace Good
variable (g : d.Good w)
include g

variable [KmanTheory] [ArcTheory]

lemma move_ratio {x} (hx : ExactPrice 0 x) : Move w d.ratio x := by
  have ex {y} (hy : y ∈ disc w x) : ExactPrice 0 y := by zprice [hy, hx, g.nonneg]
  have k : Move w krad x := by
    refine ⟨(hol_krad _ 0).mono (fun _ hy => ex hy), ?_⟩
    exact fun _ ⟨_, h, p⟩ => ⟨_, h, price_krad_sub p⟩
  have pk : Price 0 (krad x) := by
    zprice [KSph.krad_smul_toSph x, exactPrice_ksph_val (KSph.toSph x), hx]
  have m : Move w d.height x := by
    have h : Hol d.height (disc w x) := g.regular.hol _ hx
    refine ⟨h, fun y hy => mem_disc.mpr ?_⟩
    simpa only [zero_add] using h.high_sub_of_difZ
      (fun _ hz _ hv => g.slope (ex hz) hv) hy mem_disc_self hy
  refine (k.pair m).post g.nonneg (fun z => z.1 / z.2) ?_ ?_ <;>
    simp only [disc_prod]
  · exact .div (.fst .id) (.snd .id) fun _ hz =>
      show ExactPrice 0 _ from by zprice [hz.2, g.exact hx.ne_zero]
  · exact fun _ hz => by zprice [hz.1, hz.2, g.exact hx.ne_zero, pk]

omit [ArcTheory] in
lemma high_inside {y} (hy : High 0 y) : y ∈ d.inside := by
  obtain ⟨p, hp, hy⟩ := hy
  change d.ratio y ≤ 1
  zprice +sign [hp, (g.price_ratio ..).mpr hy]

omit [ArcTheory] in
lemma price_through {y} (hy : y ∈ d.through w) : Price 0 y := by
  obtain ⟨x, hi, hm : y ∈ disc w x⟩ := hy
  have px := (g.price_ratio ..).mp (Price.one.of_le (g.nonneg_ratio _) hi)
  zprice [px, hm, g.nonneg]

lemma through_iff {y} : y ∈ d.through w ↔ y ∈ d.inside ∨ High w (d.ratio y - 1) := by
  constructor
  · intro h
    by_cases hy : y ∈ d.inside
    · exact .inl hy
    right
    have ey : ExactPrice 0 y := ⟨g.price_through h, mt g.high_inside hy⟩
    obtain ⟨x, hx, hm⟩ := h
    have e : High w (d.ratio y - d.ratio x) :=
      kBall_symm ((g.move_ratio ey).mem (kBall_symm hm))
    exact e.of_abs_le (by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]
      exact (sub_le_sub_left hx _).trans (le_abs_self _))
  · rintro (hy|e)
    · exact subset_kThick hy
    have ey : ExactPrice 0 (d.ratio y) := by zprice [e, g.nonneg]
    refine ⟨(d.ratio y)⁻¹ • y, ?_, ?_⟩
    · exact le_of_eq ((g.smul_ratio (inv_nonneg.mpr (g.nonneg_ratio _)) _).trans
        (inv_mul_cancel₀ ey.ne_zero))
    · change High w (y - _)
      have h : High w (((d.ratio y - 1) / d.ratio y) • y) := by
        zprice [e, ey, (g.price_ratio ..).mp ey.price]
      rwa [sub_div, div_self ey.ne_zero, one_div, sub_smul, one_smul] at h

omit [KmanTheory] [ArcTheory] in
lemma window_rim {y} (hy : y ∉ d.inside) : d.window y ⊆ d.rim := by
  have hs : d.step y = d.ratio y - 1 := max_eq_right (sub_nonneg.mpr (le_of_not_ge hy))
  have he : 1 + d.step y = d.ratio y := by karith [hs]
  have hp : 0 < 1 + d.step y := add_pos_of_pos_of_nonneg zero_lt_one (le_max_left ..)
  rintro _ ⟨t, ht, rfl⟩
  let m := min 0.01 (d.step y)
  have u : 0.99 ≤ 1 - t * m := by karith [(show m ≤ 0.01 from min_le_left ..) * ht.1, ht.2]
  have v : 1 - t * m ≤ 1 :=
    sub_le_self _ (mul_nonneg ht.1 (le_min (by karith) (le_max_left ..)))
  have hm : 0 ≤ 1 - t * m := (by karith : (0 : K) ≤ 0.99).trans u
  change 0.99 ≤ d.ratio _ ∧ d.ratio _ ≤ 1
  rw [sample, g.smul_ratio (div_nonneg hm hp.le), ← he, div_mul_cancel₀ _ hp.ne']
  exact ⟨u, v⟩

omit [KmanTheory] [ArcTheory] in
lemma window_sub (y) : d.window y ⊆ d.inside := by
  by_cases hy : y ∈ d.inside
  · have hs : d.step y = 0 := max_eq_left (sub_nonpos.mpr hy)
    rintro _ ⟨t, -, rfl⟩
    rw [sample, hs, min_eq_right (by karith), mul_zero, sub_zero, add_zero, div_one, one_smul]
    exact hy
  · exact fun _ h => (g.window_rim hy h).2

lemma get_facts : d.Facts w := by
  have hi {y} (hy : y ∈ d.inside) (a : K) (ha : a ∈ Set.Icc (0 : K) 1) : a • y ∈ d.inside := by
    change d.ratio _ ≤ 1
    rw [g.smul_ratio ha.1]
    exact (mul_le_of_le_one_left (g.nonneg_ratio _) ha.2).trans hy
  refine ⟨g.price_ratio, g.lifts_ratio, g.high_inside, g.price_through, g.smul_ratio,
    g.through_iff, hi, ?_, g.window_sub, g.window_rim⟩
  rintro y ⟨x, hx, h : y ∈ disc w x⟩ a ha
  refine ⟨_, hi hx a ha, ?_⟩
  change High w (a • y - a • x)
  rw [← smul_sub]
  zprice [h, Price.one.of_le ha.1 ha.2]

/-! ### Sampling -/

omit [ArcTheory] in
lemma lifts_sample : Lifts (Function.uncurry d.sample) := by
  have h : Lifts d.step := .max (.const _) (g.lifts_ratio.sub (.const _))
  have m : Lifts (fun p : KV 2 × K => d.step p.1) :=
    h.comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _)
  exact .smul
    (.div (.sub (.const _) (LiftsOn.id.snd.mul (.min (.const _) m))) (.add (.const _) m)
      (fun _ _ => (add_pos_of_pos_of_nonneg zero_lt_one (le_max_left ..)).ne'))
    LiftsOn.id.fst

omit [ArcTheory] in
lemma lifts_cut : Lifts d.cut :=
  .smoothTransition (.sub (.const _) (.mul (.const _) (g.lifts_ratio.sub (.const _))))

lemma live {y} (hy : y ∉ d.through w) (hc : ∃ x ∈ disc w y, d.cut x ≠ 0) :
    ExactPrice 0 y ∧ ∀ z ∈ disc w y, d.ratio z ∈ Set.Icc (1 : K) 1.01 := by
  have hi {z} (hz : z ∈ disc w y) : z ∉ d.inside :=
    fun h => hy ⟨z, h, kBall_symm hz⟩
  obtain ⟨x, hx, hc⟩ := hc
  have u : d.ratio x < 1.005 := by
    by_contra! k
    exact hc (K.smoothTransition.zero_of_nonpos (by karith [k]))
  have px := (g.price_ratio x 0).mp
    (Price.of_le (by zprice []) (g.nonneg_ratio _) u.le)
  have ex : ExactPrice 0 x := ⟨px, mt g.high_inside (hi hx)⟩
  refine ⟨by zprice [hx, ex, g.nonneg], fun z hz => ⟨le_of_not_ge (hi hz), ?_⟩⟩
  have v : d.ratio z - d.ratio x ≤ 0.005 := by
    zprice +sign [(g.move_ratio ex).mem (show z ∈ disc w x from (disc_eq hx).symm ▸ hz), g.nonneg]
  karith [v, u]

lemma move_sample {y} (hy : y ∉ d.through w) (hc : ∃ x ∈ disc w y, d.cut x ≠ 0)
    {t} (ht : t ∈ Set.Icc (0 : K) 1) : Move w (fun z => d.sample z t) y := by
  obtain ⟨ey, b⟩ := g.live hy hc
  have er : ExactPrice 0 (d.ratio y) := by
    zprice +sign [(b y mem_disc_self).1, (g.price_ratio ..).mpr ey.price]
  let k (p : K × KV 2) := ((1 - t * (p.1 - 1)) / p.1) • p.2
  have h := (g.move_ratio ey).pair Move.id
  refine (h.post g.nonneg k ?_ ?_).congr ?_
  · simp only [disc_prod]
    exact .smul
      (.div (.sub (.const _) (.mul (.const _) (.sub (.fst .id) (.const _)))) (.fst .id)
        (fun _ hp => show ExactPrice 0 _ from by zprice [hp.1, er]))
      (.snd .id)
  · simp only [disc_prod]
    intro p hp
    unfold k
    zprice [hp.1, er, hp.2, ey, Price.one.of_le ht.1 ht.2]
  · intro z hz
    change k _ = d.sample z t
    rw [sample, step, max_eq_right (sub_nonneg.mpr (b z hz).1),
      min_eq_right (by karith [(b z hz).2]), add_sub_cancel]

lemma move_cut [ElemTheory] {y} (hy : y ∉ d.through w) (hc : ∃ x ∈ disc w y, d.cut x ≠ 0) :
    Move w d.cut y := by
  have ey := (g.live hy hc).1
  have pr := (g.price_ratio ..).mpr ey.price
  have h := (g.move_ratio ey).post g.nonneg (fun t => 2 - 400 * (t - 1))
    (.sub (.const _) (.mul (.const _) (.sub .id (.const _))))
    (fun _ ht => by zprice [ht, pr])
  exact h.post g.nonneg _ (hol_smoothTransition _) fun _ _ => .smoothTransition _

/-! ### Extrapolation through the rim -/

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- If the point is in a disc touching the original domain, then the
extrapolation actually hits the analytic value. -/
lemma agree {R : Type} [Reps B R] {f : KV 2 → B} (h : RegularZ w f d.inside) :
    Set.EqOn (d.fill f) f (d.through w) := by
  intro y hy
  by_cases hi : y ∈ d.inside
  · exact d.fill_inside f hi
  have hn : d.step y = d.ratio y - 1 := max_eq_right (sub_nonneg.mpr (le_of_not_ge hi))
  have he : High w (d.step y) := hn.symm ▸ (g.through_iff.mp hy).resolve_left hi
  have hc : d.cut y = 1 := by
    apply K.smoothTransition.one_of_one_le
    rw [← hn]
    have : 400 * d.step y ≤ 1 := by zprice +sign [he, g.nonneg]
    karith [this]
  have hm : d.step y ≤ 0.01 := by zprice +sign [he, g.nonneg]
  have hd : ExactPrice 0 (1 + d.step y) := by zprice [he, g.nonneg]
  have e : d.sample y (-1) = y := by
    rw [sample, min_eq_right hm, neg_one_mul, sub_neg_eq_add, div_self hd.ne_zero, one_smul]
  -- Run the sampling path faster, so that unit times are inside an arc.
  obtain ⟨q, hw, hq⟩ := he
  let s := mon (q - w)
  have hs : s ∈ delta := by unfold s; zprice [hw]
  have a : Arc (fun t => d.sample y (s⁻¹ * t)) := by
    unfold sample
    simp only [div_eq_mul_inv]
    exact .smul (.mul (.sub (.const _) (.mul (.mul (.const _) .id) (.const _))) (.const _))
      (.const _)
  have af : Arc (fun t => f (d.sample y (s⁻¹ * t))) := by
    refine h.thick.hol y hy a (fun t ht => mem_disc.mpr ?_)
    change High w (d.sample y _ - y)
    rw [sample, min_eq_right hm]
    have j : High w
        (((1 - s⁻¹ * t * d.step y - (1 + d.step y)) / (1 + d.step y)) • y) := by
      rw [sub_add_eq_sub_sub, sub_right_comm 1, sub_self]
      unfold s
      zprice [hw, ht, hq, hd, g.price_through hy]
    rwa [sub_div, div_self hd.ne_zero, sub_smul, one_smul] at j
  have hz : s ≠ 0 := (mon_pos _).ne'
  rw [fill, hc, one_smul]
  simpa only [inv_mul_cancel_left₀ hz, mul_neg, inv_mul_cancel₀ hz, e]
    using seeley_eval_arc af hs

end Good

/-! ### Extrapolation and differentiation -/

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [KmanTheory]

lemma eval_eq (f : K → B) :
    Seeley.eval f = integralZ Seeley.pos f - integralZ Seeley.neg f := by
  have e := seeley_spec.moment 0
  simp only [pow_zero, integralZ_const, smul_eq_mul, mul_one] at e
  rw [Seeley.eval, integralZ_sub, integralZ_sub, integralZ_const, integralZ_const,
      sub_sub_sub_comm, ← sub_smul, e, one_smul, add_sub_cancel]

variable {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

local notation "I" => Set.Icc (0 : K) 1

lemma price_eval [GenericTheory] {f : K → B} {p : ℝ} (hl : LiftsOn f I)
    (hp : ∀ t ∈ I, Price p (f t)) : Price p (Seeley.eval f) := by
  rw [eval_eq, ← zero_add p]
  exact (price_integralZ_finite seeley_spec.price_pos hl hp).sub
    (price_integralZ_finite seeley_spec.price_neg hl hp)

lemma arc_eval [IntegrationTheory] {f : K → K → B}
    (ha : ∀ t ∈ I, Arc (fun y => f y t)) (hl : ∀ y ∈ delta, LiftsOn (f y) I) :
    Arc (fun y => Seeley.eval (f y)) := by
  simp only [eval_eq]
  exact .sub (arc_integralZ_finite ha hl) (arc_integralZ_finite ha hl)

lemma dif_price_arc [GenericTheory] [IntegrationTheory] {f : K → K → B}
    (ha : ∀ t ∈ I, Arc (fun y => f y t)) (hl : ∀ y ∈ delta, LiftsOn (f y) I)
    {v : K} {p : ℝ} (hp : ∀ t ∈ I, Price p (difZ (fun y => f y t) 0 v)) :
    Price p (difZ (fun y => Seeley.eval (f y)) 0 v) := by
  let g t := difZ (fun y => f y t) 0 v
  have h₁ : ∀ y ∈ delta, IntegrableZ (f y) Seeley.pos := fun _ hy => (hl _ hy).integrableZ
  have h₂ : ∀ y ∈ delta, IntegrableZ (f y) Seeley.neg := fun _ hy => (hl _ hy).integrableZ
  have hd : HasDifZ (fun y => Seeley.eval (f y)) 0 v (Seeley.eval g) := by
    simp only [eval_eq]
    exact (hasDifZ_integralZ_arc v ha h₁ zero_mem_delta).sub
      (hasDifZ_integralZ_arc v ha h₂ zero_mem_delta)
  rw [hd.difZ]
  exact price_eval (integrableZ_difZ_arc v ha h₁ zero_mem_delta).lifts hp

lemma dif_price [GenericTheory] [IntegrationTheory] {f : KV 2 → K → B}
    {x v : KV 2} {p : ℝ}
    (ha : ∀ t ∈ I, Hol (fun y => f y t) (disc w x)) (hl : ∀ y, LiftsOn (f y) I)
    (hv : Price 0 v) (hp : ∀ t ∈ I, Price p (difZ (fun y => f y t) x v)) :
    Price p (difZ (fun y => Seeley.eval (f y)) x v) := by
  let a (t : K) := x + t • mon w • v
  have e (h : KV 2 → B) :
      difZ h x v = difZ (fun t => h (a t)) 0 (mon w)⁻¹ := by
    refine difZ_congr_line (Filter.Eventually.of_forall fun _ => ?_)
    rw [zero_add]
    unfold a
    rw [smul_eq_mul, mul_smul, inv_smul_smul₀ (mon_pos w).ne']
  have m : Set.MapsTo a delta (disc w x) := mapsTo_line_disc _ (by zprice [hv])
  rw [e]
  refine dif_price_arc (f := fun t => f (a t)) (fun _ ht => ha _ ht (.line _ _) m)
    (fun _ _ => hl _) (fun t ht => ?_)
  rw [← e (fun y => f y t)]
  exact hp _ ht

def sees (d : Cup) (f : KV 2 → B) (y : KV 2) : B :=
  Seeley.eval (fun t => f (d.sample y t))

namespace Good
variable (g : d.Good w)
include g

lemma lifts_joint [GenericTheory] {P Q : Type} [Reps P Q] {U : Set P} {f : P → KV 2 → B}
    (h : LiftsOn (Function.uncurry f) (U ×ˢ d.inside)) :
    LiftsOn (Function.uncurry (d.fill ∘ f)) (U ×ˢ Set.univ) :=
  .smul (g.lifts_cut.comp LiftsOn.id.snd fun _ _ => Set.mem_univ _)
    (Seeley.liftsOn_eval (h.comp
      (LiftsOn.id.fst.fst.pair (g.lifts_sample.comp
        (LiftsOn.id.fst.snd.pair LiftsOn.id.snd) fun _ _ => Set.mem_univ _))
      fun _ hx => ⟨hx.1.1, g.window_sub _ ⟨_, hx.2, rfl⟩⟩))

variable {f : KV 2 → B}

lemma lifts_fill [GenericTheory] (h : LiftsOn f d.inside) : Lifts (d.fill f) :=
  g.lifts_cut.smul (Seeley.liftsOn_eval (h.comp (g.lifts_sample.restrict _)
    fun _ hx => g.window_sub _ ⟨_, hx.2, rfl⟩))

omit [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
lemma lifts_window {y} (h : LiftsOn f (d.window y)) :
    LiftsOn (fun t => f (d.sample y t)) I :=
  h.comp
    (g.lifts_sample.comp (.pair (.const _) .id) fun _ _ => Set.mem_univ _)
    (fun _ ht => ⟨_, ht, rfl⟩)

lemma price_sees [GenericTheory] (h : LiftsOn f d.inside)
    {y p} (hp : ∀ z ∈ d.window y, Price p (f z)) : Price p (d.sees f y) :=
  price_eval (g.lifts_window (h.mono (g.window_sub _))) fun _ ht => hp _ ⟨_, ht, rfl⟩

variable [ArcTheory] [IntegrationTheory]

omit [AddCommGroup B] [Module K B] [Prices B] [Cart B]
    [AddCommGroup R] [Module ℝ R] [RepsCart B R] [IntegrationTheory] in
lemma hol_path (h : RegularZ w f d.inside)
    {y} (hy : y ∉ d.through w) (hc : ∃ x ∈ disc w y, d.cut x ≠ 0) {t} (ht : t ∈ I) :
    Hol (fun x => f (d.sample x t)) (disc w y) :=
  let m := g.move_sample hy hc ht
  (h.hol _ (g.window_sub _ ⟨_, ht, rfl⟩)).comp m.hol m.mem

lemma hol_sees (h : RegularZ w f d.inside)
    {y} (hy : y ∉ d.through w) (hc : ∃ x ∈ disc w y, d.cut x ≠ 0) :
    Hol (d.sees f) (disc w y) :=
  fun _ ha hm =>
    arc_eval (fun _ ht => g.hol_path h hy hc ht ha hm)
      (fun _ _ => g.lifts_window (h.liftsOn.mono (g.window_sub _)))

variable [ElemTheory] [GenericTheory]

/-- Smooth filling. Away from discs touching the original domain (where we
use analytic continuation) the sample map and cutoff are smooth with
priced derivatives wherever we might be sampling. -/
lemma laws (hl : LiftsOn f d.inside) : d.Laws w f where
  regular h := by
    refine ⟨(g.lifts_fill hl).restrict _, fun y _ => ?_⟩
    by_cases hy : y ∈ d.through w
    · exact ((h.congr (g.agree h).symm).thick.hol _ hy)
    by_cases hc : ∃ x ∈ disc w y, d.cut x ≠ 0
    · exact (g.move_cut hy hc).hol.smul (g.hol_sees h hy hc)
    · push Not at hc
      exact (Hol.const 0).congr (fun x hx => by rw [fill, hc x hx, zero_smul])
  agree := g.agree
  price {p y} hp := by
    rw [← zero_add p]
    exact (show Price 0 (d.cut y) from .smoothTransition _).smul (g.price_sees hl hp)
  slope h {p y} hy hp v hv := by
    by_cases hc : ∃ x ∈ disc w y, d.cut x ≠ 0
    case neg =>
      push Not at hc
      have hd : HasDifZ (d.fill f) y v 0 :=
        (HasDifZ.const 0).congr
          ⟨w, fun x hx => show 0 = d.fill f x by rw [fill, hc x hx, zero_smul]⟩
      rw [hd.difZ]
      exact .zero
    have k := g.move_cut hy hc
    have e := (((k.hol.at_disc mem_disc_self).hasDifZ v).smul
      (((g.hol_sees h hy hc).at_disc mem_disc_self).hasDifZ v)).difZ
    change difZ (d.fill f) y v = _ at e
    rw [e, ← zero_add p]
    refine ((k.slope hv).smul (g.price_sees hl fun _ hz => (hp _ hz).1)).add
      ((show Price 0 (d.cut y) from .smoothTransition _).smul ?_)
    refine dif_price (fun _ => g.hol_path h hy hc)
      (fun _ => g.lifts_window (hl.mono (g.window_sub _))) hv (fun t ht => ?_)
    have hz : d.sample y t ∈ d.window y := ⟨_, ht, rfl⟩
    have m := g.move_sample hy hc ht
    have r : HolAt f (d.sample y t) := ⟨w, h.hol _ (g.window_sub _ hz)⟩
    rw [(((m.hol.at_disc mem_disc_self).hasDifZ v).comp r).difZ]
    exact (hp _ hz).2 _ (m.slope hv)

lemma extension : d.Extension B w where
  laws := g.laws
  lifts := g.lifts_joint
  arc {_ y} hl ha :=
    .smul (.const (d.cut y))
      (arc_eval (fun _ ht => ha _ ⟨_, ht, rfl⟩) (fun _ ht => g.lifts_window (hl _ ht)))

end Good

end

public section

theorem theory [KmanTheory] [ArcTheory] [ElemTheory] [GenericTheory]
    [IntegrationTheory] : CupTheory where
  facts g := g.get_facts
  ext g := g.extension

end
end Cup

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Soft.PotProof.theory SmoothBranching.ADS.Ext.T.Soft.Cup.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft
