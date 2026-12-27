module
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Det.Det
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Page

/-!
# Bill estimates and the lens lemma

At finite degrees we multiply by root powers, detecting the tests at
raised thresholds. This gives a *marginal* inequality; pass to the billed
rate. Will use this to zoom in (crop) on jets. Also, degree changes
asymptotic to zero.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge
open BSD.P3.Jump (vLength)
open Filter Topology
open scoped ENNReal Classical

variable {p : Nat.Primes} {M I : Type} [Fintype I]
variable {F G : Finset (Test (Cp p) M)}

namespace Lens

variable {a : I → M} {n m : I → ℕ} {r r' : Test (Cp p) M → ℝ} {k : ℝ}

open P3.Jump (vLength_mono vLength_add vLength_le_detect valp_between)

/-- Scaling a lattice costs at most the valuation shift (in rate units). -/
theorem fee_shrink (hk : 0 < k) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ (c : Cp p), ↑(k * l) ≤ valp p c → ∀ x ∈ plate a n F r, c • x ∈ plate a n G r') :
    fee a n G r' k ≤ fee a n F r k + l := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, t, hc, ht, ht'⟩ := valp_between p (mul_lt_mul_of_pos_left (lt_add_of_pos_right l hε) hk)
  have cn : c ≠ 0 := (valp_lt_top p).mp (by rw [hc]; exact WithTop.coe_lt_top _)
  have nn := (mul_nonneg hk.le hl).trans ht.le
  let X := plate a n F r
  let Y := plate a n G r'
  let B := ballLat p n 0
  let T := ballLat p n t
  have half : vLength p (Y ⊓ T) T ≤ vLength p X B := by
    apply vLength_le_detect p
      ((LinearMap.lsmul _ _ c⁻¹).restrictScalars _) inf_le_right plate_le
    · intro x hx
      change c⁻¹ • x ∈ ballLat p n 0
      refine mem_ballLat.mpr fun j => ?_
      have hi := mem_ballLat.mp hx j
      rwa [← WithTop.add_le_add_iff_left ((valp_lt_top p).mpr cn).ne, ← AddValuation.map_mul,
        Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ cn, hc, WithTop.coe_zero, add_zero]
    · intro x hx hy
      have := h c (by rw [hc]; exact WithTop.coe_le_coe.mpr ht.le) (c⁻¹ • x) hy
      rw [smul_inv_smul₀ cn] at this
      exact ⟨this, hx⟩
  have tot : vLength p Y B ≤ vLength p X B + vLength p T B :=
    (vLength_mono p inf_le_left plate_le le_rfl).trans
      ((vLength_add p inf_le_right (ballLat_anti nn)).symm.le.trans (add_le_add_left half _))
  rw [show vLength p T B = _ from full nn] at tot
  have nt : vLength p X B ≠ ⊤ := finite_plate.ne
  have mt := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Nat.card (Box n))) (ENNReal.ofReal_ne_top (r := t))
  have cost := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨nt, mt⟩) tot
  rw [ENNReal.toReal_add nt mt, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal nn] at cost
  rw [add_assoc]
  unfold fee
  apply sub_le_iff_le_add'.mp
  rw [← sub_div]
  apply (div_le_iff₀ (mul_pos hk (box_pos n))).mpr
  refine (sub_le_iff_le_add'.mpr cost).trans ?_
  convert mul_le_mul_of_nonneg_left ht'.le (box_pos n).le using 1
  ring

omit [Fintype I] in
theorem scale_ball {c : Cp p} (hc : 0 ≤ valp p c) {x} (hx : x ∈ ballLat p n 0) :
    c • x ∈ ballLat p n 0 :=
  (ballLat p n 0).smul_mem ⟨c, (valp_nonneg p).mp hc⟩ hx

/-- Increase thresholds. -/
theorem fee_lip (hk : 0 < k) {l : ℝ} (hl : 0 ≤ l) (h : ∀ T ∈ F, r' T ≤ k * l + r T) :
    fee a n F r' k ≤ fee a n F r k + l := by
  apply fee_shrink hk hl
  intro c hc x hx
  obtain ⟨h₀, hx⟩ := mem_plate.mp hx
  exact mem_plate.mpr
    ⟨scale_ball ((WithTop.coe_le_coe.mpr (mul_nonneg hk.le hl)).trans hc) h₀,
      fun T ht => testLat_anti (h T ht) (smul_testLat hc (hx T ht))⟩

theorem tendsto_close {α : Type*} {l : Filter α} {n : α → I → ℕ} {k : α → ℝ}
    {r s : α → Test (Cp p) M → ℝ} (hk : ∀ᶠ i in l, 0 < k i)
    (h : ∀ T ∈ F, Tendsto (fun i => (r i T - s i T) / k i) l (𝓝 0)) :
    Tendsto (fun i => fee a (n i) F (r i) (k i) - fee a (n i) F (s i) (k i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have each : ∀ᶠ i in l, ∀ T ∈ F, |(r i T - s i T) / k i| < ε / 2 := by
    apply (F.eventually_all).mpr
    intro T ht
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp (h T ht) _ (half_pos he)
  filter_upwards [hk, each] with i hi ht
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨?_, ?_⟩) (half_lt_self he)
  · refine sub_le_iff_le_add'.mpr (fee_lip hi (by positivity) fun T hu => ?_)
    have := (div_lt_iff₀ hi).mp (abs_lt.mp (ht T hu)).2
    linarith
  · refine sub_le_iff_le_add'.mpr (fee_lip hi (by positivity) fun T hu => ?_)
    have := (lt_div_iff₀ hi).mp (abs_lt.mp (ht T hu)).1
    linarith

private theorem fee_diff (h : F ⊆ G) :
    fee a n G r k - fee a n F r k =
      (vLength p (plate a n G r) (plate a n F r)).toReal / (k * Nat.card (Box n)) := by
  have inf := vLength_add p (plate_anti (a := a) (n := n) (r := r) h) plate_le
  have fin := ENNReal.add_ne_top.mp (show _ ≠ ⊤ from inf ▸ finite_plate.ne)
  unfold fee
  rw [← inf, ENNReal.toReal_add fin.1 fin.2, add_div, add_sub_cancel_right]

/-- Raise degree by multiplying by root powers. Tests pull back exactly,
so every *interval* colength is detected. -/
theorem marginal (hk : 0 < k) (hn : n ≤ m) (c : I → Center (Cp p)) (h : F ⊆ G)
    (hs : ∀ T ∈ G, r' T = r T + ∑ i, ((m i : ℝ) - n i) * gain (c i) (T.balls (a i))) :
    ((Nat.card (Box n) : ℝ) / Nat.card (Box m)) * (fee a n G r k - fee a n F r k) ≤
      fee a m G r' k - fee a m F r' k := by
  rw [fee_diff h, fee_diff h]
  rw [← div_div, div_mul_eq_mul_div, mul_div_cancel₀ _ (box_pos n).ne', div_div]
  apply div_le_div_of_nonneg_right _ (mul_pos hk (box_pos m)).le
  apply ENNReal.toReal_mono
  · exact (lt_of_le_of_lt (vLength_mono p le_rfl (plate_anti h) plate_le) finite_plate).ne
  obtain ⟨f, hf⟩ := raise_poly hn c
  have base x : f x ∈ ballLat p m 0 ↔ x ∈ ballLat p n 0 := by
    simpa [testLat_unit, gain_unit] using hf (fun _ => Ball.unit) 0 x
  have pulls (S) (le : S ⊆ G) x : f x ∈ plate a m S r' ↔ x ∈ plate a n S r := by
    rw [mem_plate, mem_plate, base]
    apply and_congr_right'
    refine forall₂_congr fun T ht => ?_
    rw [hs T (le ht)]; exact hf ..
  exact vLength_le_detect p (f.restrictScalars _) (plate_anti h) (plate_anti h)
    (fun x => (pulls F h x).mpr) (fun x _ => (pulls G (by rfl) x).mp)


/-- Determinant formula as valuation length. -/
theorem det_eq (a : I → M) (F : Finset (Test (Cp p) M)) (σ : Scale I) :
    sInf (detCosts p σ (lattice p a F σ)) =
      (vLength p (plate a σ.n F (fun T => (⌈σ.k * T.cost⌉ : ℤ)))
        (ballLat p σ.n 0)).toReal := by
  let X := plate a σ.n F (fun T => (⌈σ.k * T.cost⌉ : ℤ))
  have eq : lattice p a F σ = (X : Set _) := by
    ext x
    simp only [X, lattice, _root_.Set.mem_ofPred_eq, SetLike.mem_coe, mem_plate, mem_ballLat,
      WithTop.coe_zero, valp_nonneg, mem_testLat]
  rw [eq]
  have h := Det.glb (X := X) plate_le finite_plate.ne
  exact h.csInf_eq h.nonempty

end Lens

@[expose] def surcharge (μ : M) (a : Center (Cp p)) (s : ℝ) (T : Test (Cp p) M) :=
  {T with cost := T.cost + s * gain a (T.balls μ)}

open Lens

theorem Tuning.tall (τ : Tuning) :
    Tendsto (fun k : ℕ => (k : ℝ)) (τ.u : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.mono_left τ.large

omit [Fintype I] in
theorem deg_limit {w : M → ℝ} (a : I → M) (i : I) (h : 0 ≤ w (a i)) :
    Tendsto (fun k => (deg w a k i : ℝ) / (k : ℝ)) atTop (𝓝 (w (a i))) := by
  simpa only [deg, mul_comm _ (w (a i)), Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

theorem Lens.boxRatio (n m : I → ℕ) :
    (Nat.card (Box n) : ℝ) / Nat.card (Box m) = ∏ i, ((n i : ℝ) + 1) / (m i + 1 : ℝ) := by
  simp [Box, Finset.prod_div_distrib]

private theorem lensRatio (τ : Tuning) {w w' : M → ℝ} (a : I → M) (i : I)
    (hp : 0 < w (a i)) (hp' : 0 < w' (a i))
    (eq : ∀ j, j ≠ i → w' (a j) = w (a j)) :
    Tendsto (fun k => (Nat.card (Box (deg w' a k)) : ℝ) / Nat.card (Box (deg w a k)))
      (τ.u : Filter ℕ) (𝓝 (w' (a i) / w (a i))) := by
  have plus d (hd : 0 < d (a i)) :
      Tendsto (fun k => ((deg d a k i : ℝ) + 1) / k) (τ.u : Filter ℕ) (𝓝 (d (a i))) := by
    simpa only [add_div, add_zero] using ((deg_limit a i hd.le).mono_left τ.large).add
      (τ.tall.const_div_atTop 1)
  apply ((plus _ hp').div (plus _ hp) hp.ne').congr'
  filter_upwards [τ.pos] with k hk
  rw [Pi.div_apply, Lens.boxRatio, div_div_div_cancel_right₀ hk.ne', Finset.prod_eq_single i]
  · intro j _ hj
    have : deg w' a k j = deg w a k j := by rw [deg, deg, eq j hj]
    rw [this, div_self]; positivity
  · simp

/-- The lens inequality. Think of cropping the width on marker μ
from w to w', at a, removing s units of low frequencies there.
A test on the crop is billed on the full width by raising its
threshold, paying for that frequency shift at its ball.
Every marginal at full width dominates the cropped marginal,
with the volume rescaling. -/
theorem bill_lens (τ : Tuning) {w w' : M → ℝ}
    (μ : M) (a : Center (Cp p)) {s : ℝ} (hs : 0 ≤ s)
    (hpos : 0 < w' μ) (hd : w' μ = w μ - s)
    (ho : ∀ ν, ν ≠ μ → w' ν = w ν) (h : F ⊆ G) :
    (w' μ / w μ) * (bill τ w' G - bill τ w' F) ≤
      bill τ w (G.image (surcharge μ a s)) - bill τ w (F.image (surcharge μ a s)) := by
  -- Choose tuple covering μ too.
  let C := insert μ (⋃ T ∈ G, {ν | T.balls ν ≠ .unit})
  let := ((G.finite_toSet.biUnion (fun T _ => T.finite)).insert μ).fintype
  let i : C := ⟨μ, Set.mem_insert _ _⟩
  let b : C → M := Subtype.val
  have hb : Function.Injective b := Subtype.val_injective
  have cov : ∀ T ∈ G, T.On b := fun T ht ν hv =>
    ⟨⟨ν, Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨T, ht, hv⟩)⟩, rfl⟩
  have hw : 0 < w μ := by linarith
  have eq j (ne : j ≠ i) : w' (b j) = w (b j) := ho _ (fun he => ne (hb he))
  have eqn k j (ne : j ≠ i) : deg w' b k j = deg w b k j := by rw [deg, deg, eq j ne]
  let δ (k : ℕ) := (deg w b k i : ℝ) - deg w' b k i
  have tend : Tendsto (fun k => δ k / k) (τ.u : Filter ℕ) (𝓝 s) := by
    have := (deg_limit (w := w) b i hw.le).sub (deg_limit (w := w') b i hpos.le)
    simpa only [δ, sub_div, show w (b i) - w' (b i) = s from (show w μ - w' μ = s by linarith)]
      using this.mono_left τ.large
  let r (k : ℕ) (T : Test (Cp p) M) := k * T.cost + δ k * gain a (T.balls μ)
  have zoom S (le : S ⊆ G) :
      Tendsto (fun k => fee b (deg w b k) S (r k) k) (τ.u : Filter ℕ)
        (𝓝 (bill τ w (S.image (surcharge μ a s)))) := by
    let e (k : ℕ) (T : Test (Cp p) M) := k * (surcharge μ a s T).cost
    have dl : ∀ T ∈ S, Tendsto (fun k => (r k T - e k T) / k) (τ.u : Filter ℕ) (𝓝 0) := by
      intro T _
      have t := (tend.sub_const s).mul_const (gain a (T.balls μ))
      rw [sub_self, zero_mul] at t
      apply t.congr'
      filter_upwards [τ.pos] with k hk
      dsimp only [r, e, surcharge]
      field_simp
      ring
    have ee : Tendsto (fun k => fee b (deg w b k) S (e k) k)
        (τ.u : Filter ℕ) (𝓝 (bill τ w (S.image (surcharge μ a s)))) := by
      apply (tendsto_fee τ w b hb (F := S.image (surcharge μ a s)) ?_).congr
      · intro k
        unfold fee plate
        rw [Finset.inf_image]
        rfl
      · intro T ht
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
        exact cov T (le hT)
    simpa only [sub_add_cancel, zero_add] using
      (tendsto_close (a := b) (n := deg w b) τ.pos dl).add ee
  refine le_of_tendsto_of_tendsto ((lensRatio τ b i hw hpos eq).mul
    ((tendsto_fee τ w' b hb cov).sub (tendsto_fee τ w' b hb (fun T ht => cov T (h ht)))))
    ((zoom G (by rfl)).sub (zoom F h)) ?_
  filter_upwards [τ.pos] with k hk
  apply marginal hk _ (fun _ => a) h
  · intro T _
    rw [Finset.sum_eq_single i]
    · intro j _ ne
      rw [eqn k j ne, sub_self, zero_mul]
    · simp
  · intro j
    by_cases ne : j = i
    · subst j
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left (show w' μ ≤ w μ by linarith) hk.le)
    exact (eqn k j ne).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
