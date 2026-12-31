module

public import OAI.NumberTheory.Langlands.Digit.PeriodAPI
public import OAI.NumberTheory.Langlands.Digit.Catalyst

/-!
# Catalyst geometry API
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands


open Function Set Real

section
variable (p : ℕ) [Fact p.Prime] {t : ℝ}

lemma depth_pow_zero (k : ℕ) (hk : t ≤ k * logP p) :
    (p : DepthRing p t)^k = 0 := by
  have hp : ‖(p : Cp p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap, norm_one,
      mul_one, Padic.norm_p]
  rw [← map_natCast (depthMk p t), ← map_pow, depthMk_eq_zero]
  change ‖(unitBall (Cp p)).subtype _‖ ≤ _
  rw [map_pow, map_natCast, norm_pow, hp, inv_pow, ← exp_logP p, ← exp_nat_mul, ← exp_neg]
  exact exp_le_exp.mpr (neg_le_neg hk)

lemma exists_k_mul_logP (t : ℝ) : ∃ k : ℕ, t ≤ k * logP p :=
  ⟨⌈t / logP p⌉₊, (div_le_iff₀ (logP_pos p)).mp (Nat.le_ceil _)⟩

lemma depth_nonpos (ht : t ≤ 0) : Subsingleton (DepthRing p t) := by
  have h := depth_pow_zero p (t := t) 0 (by simpa using ht)
  rw [pow_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

variable {r s : ℝ}

lemma depthMap_comp (hr : r ≤ s) (hs : s ≤ t) (x : DepthRing p t) :
    depthMap p hr (depthMap p hs x) = depthMap p (hr.trans hs) x := by
  obtain ⟨_, rfl⟩ := depthMk_surjective p t x
  rw [depthMap_depthMk, depthMap_depthMk, depthMap_depthMk]

lemma depthMap_smul (hs : s ≤ t) (a : AinfC p) (x : DepthRing p t) :
    depthMap p hs (a • x) = a • depthMap p hs x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, depthRing_algebraMap,
    depthRing_algebraMap, depthMap_depthMk]

/-- Conversion multiplier. -/
def converter (k : ℕ) : AinfC p :=
  ∑ j ∈ Finset.range k, (p : AinfC p)^(k-1-j) * boxBracket p j

end

section Read
variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {t : ℝ} (d : D →+ DepthRing p t)

omit [Finite D] [PPower p D] in
lemma readLat_le_std (s : ℝ) : readLat d s ≤ std p _ := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

lemma inc_mem_readLat (x : DA p D) (s : ℝ) :
    inc p _ x ∈ readLat d s ↔
      depthMap p (min_le_right s t) (DA.extend p d x) = 0 := by
  let pr := depthMap p (min_le_right s t)
  let f := pr.toAddMonoidHom.comp d
  have e : DA.extend p f x = pr (DA.extend p d x) := by
    induction x using DA.induction_on with
    | smul =>
      rw [map_smul, map_smul, DA.extend_ι, DA.extend_ι, depthMap_smul]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  rw [← e]
  constructor
  · rintro ⟨y, hy, he⟩
    rw [← DA.inc_injective p D he]
    exact hy
  · exact fun h => ⟨x, h, rfl⟩

lemma readLat_anti : Antitone (readLat d) := by
  intro r s hrs x hx
  obtain ⟨y, rfl⟩ := readLat_le_std d s hx
  rw [inc_mem_readLat] at hx ⊢
  rw [← depthMap_comp p (show min r t ≤ min s t by gcongr) (min_le_right s t), hx, map_zero]

lemma readLat_nonpos {s : ℝ} (hs : s ≤ 0) : readLat d s = std p _ := by
  apply le_antisymm (readLat_le_std d s)
  rintro _ ⟨x, rfl⟩
  rw [inc_mem_readLat]
  exact (depth_nonpos p ((min_le_left ..).trans hs)).allEq ..

end Read

/-- The reading lifts, via the conversion multiplier, to a cyclic row.
We include both the coefficient compatibility and exact identification of
the corresponding kernels at every lesser depth. -/
structure Converts {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
    {t : ℝ} (d : D →+ DepthRing p t) {k : ℕ}
    (f : DA p D →ₗ[AinfC p] DA p (ZMod (p^k))) : Prop where
  coeff (x : DA p D) (a : AinfC p) :
    algebraMap (AinfC p) (DepthRing p t) a = DA.extend p d x →
      inc p _ (f x - DA.ofCoeff p k (converter p k * a)) ∈ shift t (std p _)
  lat (s : ℝ) : s ≤ t →
    readLat d s = std p _ ⊓ (shift s (std p _)).comap (locMap f)

class ReadFacts (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] : Prop where
  conversion {t : ℝ} (d : D →+ DepthRing p t) (k : ℕ) (ht : t ≤ k * logP p) :
    ∃ f : DA p D →ₗ[AinfC p] DA p (ZMod (p^k)), Converts d f
  between_readLat {s t : ℝ} (d : D →+ DepthRing p t) :
    0 ≤ s → Between 0 s (readLat d s)
  fg_readLat {t : ℝ} (d : D →+ DepthRing p t) (q : ℚ) :
    q * logP p ≤ t → (readLat d (q * logP p)).FG
  shell_readLat {t : ℝ} (d : D →+ DepthRing p t) {g : ℝ → ℝ} :
    Measurable g → ∀ a b, IsShellOn (fun u => readLat d (g u)) a b
  rank_readLat {t : ℝ} (d : D →+ DepthRing p t) (r s : ℝ) :
    (fiber p _).rank (readLat d r) (readLat d s) ≤ |r-s|
  gap_readLat {s t : ℝ} {d : D →+ DepthRing p t} :
    (∃ x, IsUnit (d x)) → 0 ≤ s → s ≤ t → ∀ {r}, 0 ≤ r →
      boxGap p (shift r (std p _)) (readLat d s) = max (s-r) 0

/-- Range for a catalyst installation (slightly more general than b ≤ 2a). -/
structure Band (p : ℕ) (a b h : ℝ) : Prop where
  pos : 0 < a
  lt : a < b
  fits : b ≤ p * a
  nonneg : 0 ≤ h

class CatalystFacts (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] : Prop where
  catalystBand_shell {a b h : ℝ} (w : Band p a b h) (d : D →+ DepthRing p (b*h)) (x y : ℝ) :
    IsShellOn (catalystBand a b h d) x y
  catalystBand_bounds {a b h : ℝ} (w : Band p a b h) (d : D →+ DepthRing p (b*h)) (x y : ℝ) :
    BetweenOn 0 h (catalystBand a b h d) x y
  cost_catalyst {a b h : ℝ} (w : Band p a b h) {d : D →+ DepthRing p (b*h)} :
    (∃ x, IsUnit (d x)) →
    (physical p D).cost (catalyst a b h d) = h * Real.log (b/a)
  dSq_catalyst {a b h : ℝ} (w : Band p a b h) {d : D →+ DepthRing p (b*h)} :
    (∃ x, IsUnit (d x)) →
    (physical p D).dSq (physical p D).std (catalyst a b h d) = h^2 * Real.log (b/a)

class CatalystAPI : Prop extends PeriodAPI where
  converter_iff {p : ℕ} [Fact p.Prime] {t : ℝ} (k : ℕ) (ht : t ≤ k * logP p) (a : AinfC p) :
    inc p _ (DA.ofCoeff p k (converter p k * a)) ∈ shift t (std p _) ↔
      algebraMap (AinfC p) (DepthRing p t) a = 0
  readFacts (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] [PPower p D] :
    ReadFacts p D
  catalystFacts (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] [PPower p D] :
    CatalystFacts p D

attribute [instance] CatalystAPI.readFacts CatalystAPI.catalystFacts

export ReadFacts (between_readLat fg_readLat shell_readLat rank_readLat gap_readLat)
export CatalystFacts (catalystBand_shell catalystBand_bounds cost_catalyst dSq_catalyst)

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable [CatalystAPI] {a b h : ℝ}

lemma catalyst_shell (w : Band p a b h) (d : D →+ DepthRing p (b*h)) :
    IsShell (catalyst a b h d) :=
  (catalystBand_shell w d _ _).periodize

lemma catalyst_bounds (w : Band p a b h) (d : D →+ DepthRing p (b*h)) (x y : ℝ) :
    BetweenOn 0 h (catalyst a b h d) x y :=
  (catalystBand_bounds w d _ _).periodize ..

lemma catalyst_eq (d : D →+ DepthRing p (b*h)) {u : ℝ}
    (hu : u ∈ Ioc (-log b) (-log b + logP p)) :
    catalyst a b h d u = catalystBand a b h d u :=
  periodize_eq hu

end OAI.NumberTheory.Langlands.Digit
