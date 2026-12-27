module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Snow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Urn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Motion

/-!
# Price of a seam on an inertia coset

Mixed-characteristic prices transfer exactly to tilt conjugate distances,
including for a pair of cosets of a subgroup that need not be normal.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P3.Timepiece.Escapement
open Common Hodge Cyc Filter Topology Hub
open scoped Classical LocalNorm
variable {p : Nat.Primes}

private def near (n : ℕ) (x : TiltInt p) (y : PadicAlgCl p) : Prop :=
  ↑(1/2 : ℝ) ≤ Cp.v ((slice n x).val - algebraMap _ _ y)

private lemma near_zero (p : Nat.Primes) (n : ℕ) : near (p := p) n 0 0 := by
  have : (slice n (0 : TiltInt p)).val = 0 := map_zero (Tilt.coord n)
  simp [near, this]

private lemma near_gal {n : ℕ} {x : TiltInt p} {y : PadicAlgCl p}
    (h : near n x y) (g : Gp p) : near n (g • x) (g y) := by
  rw [near, slice_smul, ← Cp.smul_algebraMap, CpInt.coe_smul, ← smul_sub]
  apply le_trans h
  rw [valp_le_valp_iff]
  exact (by simpa using dist_smul g ((slice n x).val - algebraMap _ _ y) 0 :
    ‖g • ((slice n x).val - algebraMap _ _ y)‖ = _).le


private lemma near_pair (p : Nat.Primes) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {x z : TiltInt p} {y t : PadicAlgCl p},
    v (x-z) = ↑d → near n x y → near n z t →
    valp p (y-t) = ↑(d / (p:ℝ)^n) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (p_gt p)).eventually
    (eventually_gt_atTop (2*d))] with n hn x z y t hd hy ht
  let r := d/(p:ℝ)^n
  have pos : (0:ℝ) < (p:ℝ)^n := pow_pos (zero_lt_one.trans (p_gt p)) _
  have small : r < 1/2 := (div_lt_iff₀ pos).mpr (by linarith)
  let D := (slice n x).val - (slice n z).val
  have le {s : ℝ} (h : s ≤ 1) : ↑s ≤ Cp.v D ↔ s ≤ r := by
    rw [slice_diff n h, hd, WithTop.coe_le_coe, le_div_iff₀ pos, mul_comm]
  have hd' : Cp.v D = ↑r := by
    refine le_antisymm ?_ ((le (by linarith : r ≤ 1)).mpr le_rfl)
    by_contra! h
    obtain ⟨s, hs, hs'⟩ := WithTop.lt_iff_exists_coe_btwn.mp
      (lt_min h (WithTop.coe_lt_coe.mpr small))
    have s1 : s ≤ 1 :=
      (WithTop.coe_lt_coe.mp (lt_min_iff.mp hs').2).le.trans (by norm_num)
    exact (WithTop.coe_lt_coe.mp hs).not_ge ((le s1).mp (lt_min_iff.mp hs').1.le)

  have ht' : Cp.v D < Cp.v (D - algebraMap _ (Cp p) (y-t)) := by
    rw [hd']
    apply lt_of_lt_of_le (WithTop.coe_lt_coe.mpr small)
    rw [map_sub (algebraMap _ _), show D = _ - _ from rfl, sub_sub_sub_comm]
    exact (le_min hy ht).trans (Cp.v.map_sub _ _)
  have vm : valp p (y-t) = Cp.v (algebraMap _ (Cp p) (y-t)) := by
    change negLogNorm p (y-t) = negLogNorm p (algebraMap _ (Cp p) (y-t))
    rw [negLogNorm, negLogNorm, norm_algebraMap']
  simpa only [sub_sub_cancel, hd', ← vm] using Cp.v.map_sub_eq_of_lt_left ht'

private lemma density (A : Chart p) {n : ℕ} (hn : n ≠ 0)
    (S : Shawl (chartLevel A) n) :
    A.wt / (p:ℝ)^n = 1 / (S.K.toSubgroup.index : ℝ) := by
  have hp := p_gt p
  have h₀ : (0:ℝ) < p := zero_lt_one.trans hp
  have h₁ := sub_pos.mpr hp
  have h₂ : (0:ℝ) < idx (chartLevel A) := by exact_mod_cast idx_pos _
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    rw [S.index, ← pitch_chartLevel, pitch_eq, depth, pow_succ, phiP_succ]
    field_simp

private lemma foothold (A : Chart p) :
    ∀ᶠ n in atTop, ∀ S : Shawl (chartLevel A) n, ∃ y : PadicAlgCl p,
      near n A.t y ∧
      valp p y = ↑(1 / (S.K.toSubgroup.index : ℝ)) ∧
      ∀ g ∈ S.K, inert.gal g y = y := by
  obtain ⟨U, hU, t⟩ := Cyc.approx A.sep
  have v₁ : inert.gal ⁻¹' U ∈ 𝓝 (1 : inert p) :=
    inert.gal.continuous.continuousAt (by change U ∈ 𝓝 (inert.gal (p := p) 1); rw [map_one]; exact hU)
  filter_upwards [t, near_pair p A.wt, vane_small _ v₁, eventually_gt_atTop 0] with
    n hx weight small hn S
  obtain ⟨y, -, hy, fix⟩ := hx
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [density A hn.ne' S] using weight (by simpa using A.v_t) hy (near_zero p n)

  · intro g hg
    obtain ⟨j, hj, z, hz, rfl⟩ := (S.mem_iff g).mp hg
    rw [map_mul, AlgEquiv.mul_apply, fix _ (.inl (small hz)) ((mute_val _ _).mp (upper_mute p n hz))]
    have stab : j.val ∈ A.H := mem_chartLevel.mp hj
    exact fix _ (.inr stab.2) ((mute_val _ _).mp (onK_lap n j))

private lemma wd_coset (K : OpenSubgroup (inert p)) (τ : inert p) (F : Prof p) (c : ℝ)
    (eq : ∀ x, F x = if τ⁻¹ * x ∈ K then c else 0) :
    wd F = c / K.toSubgroup.index := by
  rw [wd_apply, ← MeasureTheory.integral_mul_left_eq_self F τ]
  exact parcel K _ _ (F.continuous.comp (continuous_const.mul continuous_id)) (by simp [eq])

private lemma glance (A : Chart p) (σ τ : inert p) (M : ℝ)
    (hM : v (inert.gal τ • A.t - inert.gal σ • A.t) = ↑(M * A.wt)) :
    ∀ᶠ n in atTop, ∀ (S : Shawl (chartLevel A) n)
      (F : Prof p) (c : ℝ) (_ : ∀ x, F x = if τ⁻¹ * x ∈ S.K then c else 0)
      x, σ⁻¹ * x ∈ S.K → F x = 0 ∧ peek F x = M * wd F := by
  filter_upwards [foothold A, near_pair p (M * A.wt), eventually_gt_atTop 0] with
    n foot diff hn S F c eq x hx
  obtain ⟨y, ny, vy, fix⟩ := foot S
  have act {g : inert p} (hg : g⁻¹ * x ∈ S.K) :
      inert.gal x y = inert.gal g y := by
    rw [← mul_inv_cancel_left g x, map_mul, AlgEquiv.mul_apply, fix _ hg]
  have distance : valp p (inert.gal τ y - inert.gal x y) = ↑((M * A.wt) / (p:ℝ)^n) := by
    rw [act hx]
    exact diff hM (near_gal ny _) (near_gal ny _)

  have sep : τ⁻¹ * x ∉ S.K := by
    intro h
    rw [act h, sub_self, AddValuation.map_zero] at distance
    exact WithTop.coe_ne_top distance.symm
  refine ⟨(eq x).trans (_root_.ite_eq_right sep), ?_⟩
  obtain ⟨r, hr, pe⟩ := coset_price S.K y fix vy x τ sep F c eq
  have cost := WithTop.coe_eq_coe.mp (hr.symm.trans distance)
  rw [wd_coset _ _ _ _ eq, pe, cost, mul_div_assoc, density A hn.ne' S]
  ring

/-- The conjugate-uniformizer balance criterion. In either order, off-support
price on a collar is displacement times mass; specifically use this lemma with
the two labels interchanged for the opposite price. The finite value equality
in the hypothesis includes distinctness. -/
public lemma uniform_balance (A : Chart p) (σ τ : J p) (M : ℝ)
    (hM : v (inert.gal (lap τ) • A.t - inert.gal (lap σ) • A.t) = ↑(M * A.wt))
    (f g : Wool p) (c d : ℝ)
    (hf : ∀ j, f j = if σ⁻¹ * j ∈ chartLevel A then c else 0)
    (hg : ∀ j, g j = if τ⁻¹ * j ∈ chartLevel A then d else 0) :
    ∀ᶠ n in atTop, ∀ x, snow f n x ≠ 0 →
      snow g n x = 0 ∧ peek (snow g n) x = M * wd (snow g n) := by
  filter_upwards [shawls (chartLevel A), snow_spec f, snow_spec g, glance A _ _ M hM]
    with n hs wf wg price x hx
  obtain ⟨S⟩ := hs
  apply price S _ _ (S.collar wg τ d hg)
  by_contra e
  exact hx ((S.collar wf σ c hf x).trans (_root_.ite_eq_right e))

end BSD.P3.Timepiece.Escapement

end

/-!
# Price for the cyclic order-p pigment assertion

Split an open subgroup's uniform thickness by a surjective additive character
of break B. Apply the conjugate-uniformizer price to any two branches.
-/

noncomputable section
namespace BSD.P3.Timepiece.Escapement
open Cyc Hub Filter MeasureTheory
open scoped Classical
variable {p : Nat.Primes}

lemma swatch {H K : Hub.Level p} {ψ : J p → ZMod p} {B : ℕ}
    (w : (enamel p).Wild H K ψ B)
    {σ : J p} (hs : σ ∈ H) (τ : J p) :
    σ⁻¹ * τ ∈ K ↔ τ ∈ H ∧ ψ τ = ψ σ := by
  have eq (ht : σ⁻¹ * τ ∈ H) : ψ τ = ψ σ + ψ (σ⁻¹ * τ) := by
    have e : ψ (σ * (σ⁻¹ * τ)) = _ := w.mul hs ht
    rwa [mul_inv_cancel_left] at e
  have iff' : σ⁻¹ * τ ∈ H ↔ τ ∈ H := H.mul_mem_cancel_left (H.inv_mem hs)
  refine (w.kernel _).trans ⟨fun h => ⟨iff'.mp h.1, (eq h.1).trans (by rw [h.2, add_zero])⟩, ?_⟩
  rintro ⟨ht, e⟩
  exact ⟨iff'.mpr ht, add_left_cancel ((eq (iff'.mpr ht)).symm.trans (e.trans (add_zero _).symm))⟩


lemma prices_lower {K : Level p} {σ τ : J p} {B : ℕ}
    (h : Lower K (σ⁻¹ * τ) B)
    (f g : Wool p) (c d : ℝ)
    (hf : ∀ j, f j = if σ⁻¹ * j ∈ K then c else 0)
    (hg : ∀ j, g j = if τ⁻¹ * j ∈ K then d else 0) :
    ∀ᶠ n in atTop, ∀ x, snow f n x ≠ 0 →
      snow g n x = 0 ∧ peek (snow g n) x = (B+1 : ℝ) * wd (snow g n) := by
  obtain ⟨y, hy, oy, dy⟩ := h
  obtain ⟨A, rfl, -, he⟩ := exists_chart_of_order hy oy
  have vy : v (inert.gal (lap (σ⁻¹ * τ)) • A.t - A.t) = ↑((B+1 : ℝ)*A.wt) := by
    have dy' := order_valp.mp dy
    rw [pitch_chartLevel, ← he] at dy'
    rw [mul_comm]
    push_cast at dy'
    exact dy'
  refine uniform_balance A σ τ _ ?_ f g c d hf hg
  rw [← v_smul (inert.gal (lap σ)), smul_sub, ← mul_smul, ← map_mul, ← map_mul,
    mul_inv_cancel_left] at vy
  exact vy

public lemma pigment_prices
    (H K : Level p) (ψ : J p → ZMod p) (B : ℕ) (w : (enamel p).Wild H K ψ B)
    (r : ℝ) (_hr : 0 < r) (m : Wool p) (b : ZMod p → Wool p)
    (h : ∀ τ, m τ = if τ ∈ H then r * H.toSubgroup.index else 0)
    (hb : ∀ i τ, b i τ = if ψ τ = i then m τ else 0) :
    ww m = r ∧ (∀ i, ww (b i) = r/p) ∧
    ∀ i j, i ≠ j → ∀ᶠ n in atTop, (urn p).touch (snow (b i) n) (snow (b j) n)
      (B+1) (((B:ℝ)+1)*(r/p)*(r/p)) := by
  let c := r * H.toSubgroup.index
  have mw : ww m = r := (ww_coset m H 1 c (by simpa using h)).trans
    (mul_div_cancel_right₀ _ (by exact_mod_cast (idx_pos H).ne'))
  choose σ mem val using (show ∀ i, ∃ τ ∈ H, ψ τ = i from w.onto)
  have collar i j : b i j = if (σ i)⁻¹ * j ∈ K then c else 0 := by
    simp [hb, h, swatch w (mem i), val, c, ← ite_and, and_comm]
  have ww_const (i) : ww (b i) = c / K.toSubgroup.index :=
    ww_coset _ _ (σ i) _ fun j => by rw [collar, inv_mul_cancel_left]
  have bw (i) : ww (b i) = r/p := by
    rw [eq_div_iff (by exact_mod_cast p.2.ne_zero), ← mw, mul_comm]
    have eq : (p : ℝ) * ww (b i) = ∑ j, ww (b j) := by simp [ww_const]

    rw [eq]
    unfold ww
    rw [← integral_finsetSum]
    · simp [hb]
    · exact fun j _ => (b j).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine ⟨mw, bw, fun i j ne => ?_⟩
  have low {i j} (d : i ≠ j) : Lower K ((σ i)⁻¹ * σ j) B :=
    w.lower (H.mul_mem (H.inv_mem (mem i)) (mem j)) fun e => by
      have ee := ((swatch w (mem i) _).mp e).2
      simp [val, d.symm] at ee
  filter_upwards [prices_lower (low ne) _ _ _ _ (collar i) (collar j),
    prices_lower (low ne.symm) _ _ _ _ (collar j) (collar i),
    snow_spec (b i), snow_spec (b j)] with n t u wi wj
  refine ⟨⟨fun x => or_iff_not_imp_left.mpr fun h => (t x h).1,
    fun h => (u _ h).2.le, fun h => (t _ h).2.le⟩, ?_⟩
  let F := snow (b i) n
  let G := snow (b j) n
  have e : snow (b i) n * peek (snow (b j) n) = (((B:ℝ)+1) * wd (snow (b j) n)) • snow (b i) n := by
    ext x
    change F x * peek G x = (((B:ℝ)+1) * wd G) * F x
    obtain hz|nz := eq_or_ne (F x) 0
    · rw [hz, zero_mul, mul_zero]
    · rw [(t x nz).2, mul_comm]
  rw [tip_eq_wd, e, map_smul, wi.wd_eq, wj.wd_eq, bw, bw, smul_eq_mul]

end BSD.P3.Timepiece.Escapement

end
end OAI.NumberTheory.BirchSwinnertonDyer
