module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.DTroupe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Dye
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.ChartBasic

/-!
# Local waves in propagation charts (V.D2–3)

`Backstage` holds, for every launch, complex wave fields in chart coordinates.
They comprise a wave state and emitted fields of two roles (wave and mass).
They are all **undamped**; we apply damping when pushing to the cylinder.
The normalization is that the expected slice operator norm bound is
order 1 (field as an operator, noise to slice).

`solo` and `chorus` push to the cylinder including damping. Global real
fields `Troupe` are obtained from the local fields by pushing, taking
twice the real part and normalizing by N^(-5/2).

We prove exact algebra relations here, including the computation of
source means via local correlations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open EAlg
open Set Filter
open scoped Topology ComplexConjugate Matrix

def noiseWeight (N : ℝ) := N ^ (-1.5 : ℝ)

/-- Scaled jet: normalized derivatives, and scaled up by N. -/
def scaledJ {K : Type} [RCLike K] (N : ℝ) (f : V 4 → Ten K) (x : V 4) : Jets K :=
  N • ((jPhys f x).scale N⁻¹)

theorem spray_eq_scaledJ (d : Core) (w a b : Tensor) {N : ℝ} (hN : N ≠ 0) (x : V 4) :
    spray d w a b x =
      act₂ (sprayRow d w N⁻¹ x) (scaledJ N a x) (scaledJ N b x) := by
  rw [scaledJ, scaledJ, act₂_smul_left, act₂_smul_right, ← spray_scaled,
    ← mul_smul, ← sq, inv_pow, smul_inv_smul₀ (pow_ne_zero _ hN)]

abbrev ComplexField := V 4 → Ten ℂ

structure Backstage (Ω : Type) where
  dye : ℤ → Dye Ω
  state : Seed → ℤ → Ω → ComplexField
  emit : PartRole → Seed → ℤ → Ω → ComplexField

/-! ## Perform -/

def solo (c : Chart) (j : ℤ) : ComplexField →ₗ[ℂ] ComplexField where
  toFun f x := lamp c (c.coords j x) • f (c.coords j x)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' a f := funext fun x => smul_comm _ a (f (c.coords j x))

theorem solo_apply (c : Chart) (j : ℤ) (f : ComplexField) (x : V 4) :
    solo c j f x = lamp c (c.coords j x) • f (c.coords j x) := rfl

theorem solo_eq_push (c : Chart) (j : ℤ) (f : ComplexField) :
    solo c j f = c.push j 0 (1/10) (fun y => c.damp (y 0) • f y) := by
  funext x
  rw [solo_apply, lamp, Chart.push_apply, mul_smul]

attribute [irreducible] solo

def chorus (c : Chart) : (ℤ → ComplexField) →ₗ[ℂ] ComplexField where
  toFun f x := ∑ j ∈ c.rowsAt x, solo c j (f j) x
  map_add' _ _ := by
    funext x
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    funext x
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

section

variable (c : Chart) (f : ℤ → ComplexField)

theorem chorus_apply (x : V 4) :
    chorus c f x = ∑ j ∈ c.rowsAt x, solo c j (f j) x := rfl

attribute [irreducible] chorus

theorem chorus_eq_pushes : chorus c f =
    c.pushes 0 (1/10) (fun j y => c.damp (y 0) • f j y) := by
  funext x
  simp only [chorus_apply, Chart.pushes_apply, solo_eq_push]

variable {c} (hc : c.Works) {x : V 4} {L : Finset ℤ}
include hc

theorem chorus_sum (hL : c.rowsAt x ⊆ L) :
    chorus c f x = ∑ j ∈ L, solo c j (f j) x := by
  simp only [solo_eq_push, chorus_eq_pushes]
  exact hc.pushes_eq lamp_width _ hL

theorem chorus_near (hx : x ≠ 0) (hL : c.rowsAt x ⊆ L) :
    chorus c f =ᶠ[𝓝 x] ∑ j ∈ L, solo c j (f j) := by
  filter_upwards [hc.rows_near hx] with z hz
  rw [Finset.sum_apply, chorus_sum _ hc (hz.trans hL)]

theorem jPhys_chorus (hL : c.rowsAt x ⊆ L) :
    jPhys (chorus c f) x = ∑ j ∈ L, jPhys (solo c j (f j)) x := by
  by_cases hx : x = 0
  · simp [hx, jPhys_origin]
  rw [jPhys_congr (chorus_near f hc hx hL)]
  change jPhysL ℂ _ x = _
  rw [map_sum, Finset.sum_apply]
  rfl

theorem chorus_recenter (k : ℤ) :
    chorus c (fun j => f (k + j)) = scroll k (chorus c f) := by
  rw [chorus_eq_pushes, chorus_eq_pushes]
  exact (hc.recenter_pushes _ _ _ (fun j y => c.damp (y 0) • f j y)).symm

end

section

variable {ι : Type} {X : Type*}

/-- Twice real part. -/
def twiceRe : (ι → ℂ) →ₗ[ℝ] ι → ℝ :=
  (2 : ℝ) • Complex.reLm.compLeft ι

def twiceReal : (X → ι → ℂ) →ₗ[ℝ] X → ι → ℝ := twiceRe.compLeft X

theorem twiceRe_apply (u : ι → ℂ) (i : ι) : twiceRe u i = 2 * (u i).re := rfl

theorem twiceReal_apply (f : X → ι → ℂ) (x : X) :
    twiceReal f x = twiceRe (f x) := rfl

theorem injectVec_twiceRe (u : ι → ℂ) :
    injectVec ℂ (twiceRe u) = u + star u := by
  funext i
  change (↑(twiceRe u i) : ℂ) = u i + conj (u i)
  rw [twiceRe_apply, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem injectField_twiceReal (f : X → ι → ℂ) :
    injectField ℂ (twiceReal f) = f + star f :=
  funext fun _ => injectVec_twiceRe _

end

theorem jPhys_twiceReal (f : ComplexField) :
    jPhys (twiceReal f) = twiceReal (jPhys f) := by
  have e : injectField ℂ (jPhys (twiceReal f)) = injectField ℂ (twiceReal (jPhys f)) := by
    rw [← jPhys_injectField, injectField_twiceReal, injectField_twiceReal]
    funext x
    rw [jPhys_add, jPhys_star]
    rfl
  exact funext fun x => funext fun i => Complex.ofReal_injective (congrFun (congrFun e x) i)

theorem twiceRe_act₁ (c : C1) (u : Jets ℂ) :
    twiceRe (act₁ c u) = act₁ c (twiceRe u) := by
  have e : injectVec ℂ (twiceRe (act₁ c u)) = injectVec ℂ (act₁ c (twiceRe u)) := by
    rw [injectVec_twiceRe, injectVec_act₁, injectVec_twiceRe, act₁_add, star_act₁]
  exact funext fun i => Complex.ofReal_injective (congrFun e i)

theorem twiceRe_scale (r : ℝ) (u : Jets ℂ) :
    twiceRe (u.scale r) = Jets.scale r (twiceRe u) := by
  funext i
  simp only [twiceRe_apply, Jets.scale]
  rw [Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul, mul_left_comm]

theorem insertOp_twiceReal (d : Core) (w : Tensor) (f : ComplexField) :
    insertOp d w (twiceReal f) = twiceReal (insertOp d (injectField ℂ w) f) := by
  funext x
  rw [twiceReal_apply, insertOp_act d w f, twiceRe_act₁, ← twiceReal_apply, ← jPhys_twiceReal]
  exact insertOp_act d w (twiceReal f) x

theorem insertOp_chorus (d : Core) (w : Tensor) {c : Chart} (hc : c.Works)
    (f : ℤ → ComplexField) {x : V 4} {L : Finset ℤ} (hL : c.rowsAt x ⊆ L) :
    insertOp d (injectField ℂ w) (chorus c f) x =
      ∑ j ∈ L, insertOp d (injectField ℂ w) (solo c j (f j)) x := by
  simp only [insertOp_act, jPhys_chorus f hc hL, act₁_eq_sum, Finset.sum_apply,
    Finset.sum_smul]
  exact Finset.sum_comm

namespace Backstage

variable {Ω : Type}

/-- Exact algebraic and separation properties.
`P` is the echo period and `n` a degree bound. For separation, we only
require disjointness between rows that are incongruent even after
doubling (enough for the active rows). -/
structure Exact (P n : ℕ) (bs : Backstage Ω) : Prop where
  disjoint (j k : ℤ) : ¬ (P : ℤ) ∣ 2 * (j - k) →
    Disjoint (bs.dye j).labels (bs.dye k).labels
  hue_state (u : Seed) (j : ℤ) : Hue (bs.dye j) (bs.state u j)
  hue_emit (r : PartRole) (u : Seed) (j : ℤ) : Hue (bs.dye j) (bs.emit r u j)
  echo_state (k : ℤ) : (P : ℤ) ∣ k → ∀ u j,
    bs.state (scroll k u) j = bs.state u (k + j)
  echo_emit (r : PartRole) (k : ℤ) : (P : ℤ) ∣ k → ∀ u j,
    bs.emit r (scroll k u) j = bs.emit r u (k + j)
  poly_state : LinePoly n bs.state
  poly_emit (r : PartRole) : LinePoly n (bs.emit r)

variable (bs : Backstage Ω)

/-- One pushed emission (before taking real parts or scaling amplitudes). -/
def phrase (c : Chart) (r : PartRole) (u : Seed) (j : ℤ) (s : Ω) : ComplexField :=
  solo c j (bs.emit r u j s)

def toTroupe (N : ℝ) (c : Chart) : Troupe Ω where
  field r u s := (noiseWeight N / N) • twiceReal (chorus c (fun j => bs.emit r u j s))

theorem toTroupe_field (N : ℝ) (c : Chart) (r : PartRole) (u : Seed) (s : Ω) :
    (bs.toTroupe N c).field r u s =
      (noiseWeight N / N) • twiceReal (chorus c (fun j => bs.emit r u j s)) := rfl

attribute [irreducible] toTroupe

variable {bs} {c : Chart} {P n : ℕ}

theorem Exact.troupe (h : Exact P n bs) (hc : c.Works) (N : ℝ) :
    Troupe.Exact P n (bs.toTroupe N c) where
  poly r := by
    apply LinePoly.pi
    intro s
    simp only [toTroupe_field]
    refine (LinePoly.map (LinePoly.map (LinePoly.pi fun j => ?_)
      ((chorus c).restrictScalars ℝ)) twiceReal).const_smul _
    exact ((h.poly_emit r).map (LinearMap.proj j)).map (LinearMap.proj s)
  echo r k hk u s := by
    simp only [toTroupe_field, h.echo_emit r k hk]
    rw [chorus_recenter (fun j => bs.emit r u j s) hc k]
    rfl

theorem Exact.field_off (h : Exact P n bs) (N : ℝ) (c : Chart) (r : PartRole) (u : Seed)
    {s : Ω} (hs : ∀ j, s ∉ (bs.dye j).labels) :
    (bs.toTroupe N c).field r u s = 0 := by
  have e : (fun j => bs.emit r u j s) = (0 : ℤ → ComplexField) :=
    funext fun j => (h.hue_emit r u j).off s (hs j)
  rw [toTroupe_field, e, map_zero, map_zero, smul_zero]

variable (bs)

/-- Local contribution to the equation defect (before scaling amplitudes). -/
def localDefect (c : Chart) (d : Core) (u : Seed) (j : ℤ) (s : Ω) : ComplexField :=
  insertOp d (injectField ℂ u.1) (bs.phrase c .wave u j s) + bs.phrase c .mass u j s

theorem field_eq (N : ℝ) (hc : c.Works) (r : PartRole) (u : Seed) (s : Ω)
    {x : V 4} {L : Finset ℤ} (hL : c.rowsAt x ⊆ L) :
    (bs.toTroupe N c).field r u s x =
      (noiseWeight N / N) • twiceRe (∑ j ∈ L, bs.phrase c r u j s x) := by
  rw [toTroupe_field, Pi.smul_apply, twiceReal_apply, chorus_sum _ hc hL]
  rfl

theorem defect_eq (N : ℝ) (hc : c.Works) (d : Core) (u : Seed) (s : Ω)
    {x : V 4} {L : Finset ℤ} (hL : c.rowsAt x ⊆ L) :
    (bs.toTroupe N c).defect d u s x =
      (noiseWeight N / N) • twiceRe (∑ j ∈ L, bs.localDefect c d u j s x) := by
  simp only [Troupe.defect, Troupe.wave, Troupe.mass, toTroupe_field]
  rw [← insertOpL_apply (S := ℝ), map_smul, insertOpL_apply, insertOp_twiceReal]
  simp only [localDefect, Pi.add_apply, Pi.smul_apply, twiceReal_apply,
    insertOp_chorus d _ hc _ hL, chorus_sum _ hc hL,
    Finset.sum_add_distrib, map_add, smul_add, phrase]

/-- Local wave jet contribution (before scaling amplitudes). -/
def slot (N : ℝ) (c : Chart) (u : Seed) (j : ℤ) (x : V 4) (s : Ω) : Jets ℂ :=
  (jPhys (bs.phrase c .wave u j s) x).scale N⁻¹

private def spin (N : ℝ) : Jets ℂ →ₗ[ℂ] Jets ℂ where
  toFun := Jets.scale N⁻¹
  map_add' := Jets.scale_add N⁻¹
  map_smul' := Jets.scale_smul N⁻¹

theorem scaledJ_wave {N : ℝ} (hN : N ≠ 0) (hc : c.Works) (u : Seed) (s : Ω)
    {x : V 4} {L : Finset ℤ} (hL : c.rowsAt x ⊆ L) :
    scaledJ N ((bs.toTroupe N c).wave u s) x =
      noiseWeight N • twiceRe (∑ j ∈ L, bs.slot N c u j x s) := by
  rw [scaledJ, Troupe.wave, toTroupe_field, jPhys_smul, jPhys_twiceReal,
    twiceReal_apply, Jets.scale_smul, ← twiceRe_scale, ← mul_smul,
    mul_div_cancel₀ _ hN, jPhys_chorus _ hc hL]
  change _ • twiceRe (spin N (∑ j ∈ L, _)) = _
  rw [map_sum]
  rfl

variable {bs}

theorem Exact.hue_phrase (h : Exact P n bs) (c : Chart) (r : PartRole) (u : Seed) (j : ℤ) :
    Hue (bs.dye j) (bs.phrase c r u j) :=
  (h.hue_emit r u j).map (solo c j)

theorem Exact.hue_slot (h : Exact P n bs) (N : ℝ) (c : Chart)
    (u : Seed) (j : ℤ) (x : V 4) :
    Hue (bs.dye j) (bs.slot N c u j x) :=
  (((h.hue_phrase c .wave u j).map (jPhysL ℂ)).eval x).map (spin N)

/-! ## Pairing -/

section
variable {ι : Type*} {d : ι → Dye Ω} {L : Finset ι} {p q : ι → Ω → ℂ}

/-- Circular pair identity with summation over independent label sets. -/
theorem circular [Fintype Ω] (a : ℝ)
    (hd : (L : Set ι).Pairwise (fun j k => Disjoint (d j).labels (d k).labels))
    (hp : ∀ j, Hue (d j) (p j)) (hq : ∀ j, Hue (d j) (q j)) :
    ∑ s, (a * (2 * (∑ j ∈ L, p j s).re)) * (a * (2 * (∑ j ∈ L, q j s).re)) =
    ∑ j ∈ L, (2 * a^2) * (∑ s, p j s * conj (q j s)).re := by
  calc
    _ = ∑ s, ∑ j ∈ L, a^2 * ((2 * (p j s).re) * (2 * (q j s).re)) := by
      simp only [Complex.re_sum, Finset.mul_sum]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_eq_single_of_mem j hj]
      · ring
      intro k hk hne
      rcases (hp k).disjoint (hq j) (hd hk hj hne) s with h | h <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, (hp j).sum_real (hq j)]
      ring

end

def Apart (P : ℕ) (L : Finset ℤ) : Prop :=
  (L : Set ℤ).Pairwise fun j k => ¬ (P : ℤ) ∣ 2 * (j - k)

theorem Exact.separates (h : Exact P n bs) {L : Finset ℤ} (ha : Apart P L) :
    (L : Set ℤ).Pairwise (fun j k => Disjoint (bs.dye j).labels (bs.dye k).labels) :=
  fun _ hj _ hk hne => h.disjoint _ _ (ha hj hk hne)

variable [Fintype Ω]

/-- Complex local correlation, scaled by the noise weight squared. -/
def correlation (bs : Backstage Ω) (N : ℝ) (c : Chart) (u : Seed) (j : ℤ) (x y : V 4) :
    Matrix JetIx JetIx ℂ :=
  (noiseWeight N)^2 • ∑ s, Matrix.vecMulVec (bs.slot N c u j x s) (star (bs.slot N c u j y s))

theorem correlation_apply (bs : Backstage Ω) (N : ℝ) (c : Chart) (u : Seed)
    (j : ℤ) (x y : V 4) (i k : JetIx) :
    bs.correlation N c u j x y i k =
      (noiseWeight N)^2 • ∑ s, bs.slot N c u j x s i * conj (bs.slot N c u j y s k) := by
  rw [correlation, Matrix.smul_apply, Matrix.sum_apply]
  rfl

theorem Exact.pair (h : Exact P n bs) {N : ℝ} (hN : N ≠ 0) (hc : c.Works)
    (u : Seed) {x y : V 4} {L : Finset ℤ} (ha : Apart P L)
    (hx : c.rowsAt x ⊆ L) (hy : c.rowsAt y ⊆ L) (i k : JetIx) :
    ∑ s, scaledJ N ((bs.toTroupe N c).wave u s) x i *
        scaledJ N ((bs.toTroupe N c).wave u s) y k =
      ∑ j ∈ L, 2 * (bs.correlation N c u j x y i k).re := by
  simp only [bs.scaledJ_wave hN hc _ _ hx, bs.scaledJ_wave hN hc _ _ hy,
    Pi.smul_apply, twiceRe_apply, Finset.sum_apply]
  refine (circular (noiseWeight N) (h.separates ha)
    (fun j => (h.hue_slot N c u j x).eval i) (fun j => (h.hue_slot N c u j y).eval k)).trans ?_
  simp only [correlation_apply, Complex.real_smul, Complex.re_ofReal_mul, mul_assoc]

theorem Exact.mean (h : Exact P n bs) {N : ℝ} (hN : N ≠ 0) (hc : c.Works)
    (d : Core) (w : Tensor) (u : Seed) {x : V 4} (ha : Apart P (c.rowsAt x)) :
    (bs.toTroupe N c).mean d w u x =
      ∑ j ∈ c.rowsAt x,
        twiceRe (pairJets (sprayRow d w N⁻¹ x) (bs.correlation N c u j x x)) := by
  have he (M) :
      twiceRe (pairJets (sprayRow d w N⁻¹ x) M) =
        pairJets (sprayRow d w N⁻¹ x) ((2 : ℝ) • M.map Complex.re) := by
    funext i
    rw [twiceRe_apply, map_smul, Pi.smul_apply, pairJets_re, smul_eq_mul]
  rw [Troupe.mean, Finset.sum_apply]
  simp only [spray_eq_scaledJ d _ _ _ hN, he, ← pairJets_vecMulVec, ← map_sum]
  congr 1
  ext i k
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact h.pair hN hc u ha le_rfl le_rfl i k

theorem apart_window (hp : 4 * c.span < (P : ℤ)) (k : ℤ) :
    Apart P (c.window k) := by
  intro i hi j hj hne he
  change i ∈ c.window k at hi
  change j ∈ c.window k at hj
  rw [Chart.window, Finset.mem_Icc] at hi hj
  have hlt : |2 * (i - j)| < (P : ℤ) := abs_lt.mpr (by omega)
  have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) hlt ((dvd_abs ..).mpr he)
  rw [abs_eq_zero] at hz
  omega

end Backstage

theorem apart_rows [Freq] [Later] {c : Hy Chart} (hc : Chart.Valid c) {P : Hy ℕ}
    (hp : Ev (4 * c.span < (P : ℤ))) :
    Ev (∀ x, Backstage.Apart P (c.rowsAt x)) := by
  filter_upwards [hp, hc.rows_mem] with _ h hr x i hi j hj
  exact Backstage.apart_window h i (hr x i hi hi) (hr x i hi hj)

theorem jPhys_solo_off {c : Chart} (hc : c.Works)
    {j : ℤ} (f : ComplexField) {x : V 4} (hx : c.coords j x ∉ c.zone (1/10)) :
    jPhys (solo c j f) x = 0 := by
  have e : solo c j f =ᶠ[𝓝 x] 0 := by
    have ha := hc.contDiff_coords (n := 0) j
    filter_upwards [ha.continuous.continuousAt.eventually
      (hc.cut_zero_near lamp_width hx)] with z hz
    simp only [solo_apply, lamp, hz, Pi.zero_apply, zero_mul, zero_smul]
  rw [jPhys_congr e, jPhys_zero]

theorem Backstage.slot_off {Ω : Type} (bs : Backstage Ω) (N : ℝ) {c : Chart} (hc : c.Works)
    (u : Seed) {j : ℤ} {x : V 4} (hx : c.coords j x ∉ c.zone (1/10)) :
    bs.slot N c u j x = 0 := by
  funext s i
  rw [slot, phrase, jPhys_solo_off hc _ hx]
  exact smul_zero _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
