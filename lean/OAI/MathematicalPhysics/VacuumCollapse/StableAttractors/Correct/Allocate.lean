module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TimeMask
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeLarge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI

/-!
# Weighted pointwise bill allocation from slice L²

A site consists of a spacetime point on the slice, and an allowance
`w` (both nonstandard). `sites` is a filter on these: one
can ask that the allowance cover finitely many spatial fields which are
bounded in L². Conversely to control a spatial field in L², it suffices
to bound it against the allowance, eventually along this filter.
We use the method in `Calc.Probe`, with detection of *little* L² via
`probe`. Sites also allow pointwise conclusions through `at_site`.

Combined with Sobolev bounds this lets us handle nonlinear estimates
using just the symbol calculus (`Gauge.Sym`),
including at the top order.
Used for exterior correction.
Key lemmas:

* `probe`: To bound a field in L², enough to bound its value
  divided by allowance eventually at sites.
* `allocate`: Eventual symbol bounds for an L²-controlled field,
  using weight-dependent differentiation cost. Embedded Sobolev
  arguments only at this step. `allocate_energy` for first jets;
  `allocate_small` for small residuals.
* `clocks_continue`: How to upgrade first-jet symbols in time.
* `lifted_small`: Small drift of residual descends as small
  residual on all spatial lifts of positive order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct

noncomputable section
open scoped Dominance
set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

section
open Wave MeasureTheory Filter Set
open scoped Topology

variable {D : Set (X 3)} {S : Scale} {t : ℋ ℝ}

/-! ### The filter -/

public structure Site (D : Set (X 3)) (S : Scale) (t : ℋ ℝ) where
  x : ℋ (X 3)
  w : ℋ ℝ
  mem : Ev (x ∈ D)
  one : Ev (1 ≤ w)

/-- Test at generic probes; **also**, at every point with sufficiently
large allowance (use the pointwise order on sequences for `atTop`). -/
public def sites (D : Set (X 3)) (S : Scale) (t : ℋ ℝ) : Filter (Site D S t) :=
  comap (fun p => ⟨p.x, p.w⟩)
    (lProbe (volume.restrict D) ⊔ ⨆ x, map (LProbe.mk x) atTop)

public lemma at_site {P : Site D S t → Prop} (h : ∀ᶠ p in sites D S t, P p)
    {x : ℋ (X 3)} (hx : Ev (x ∈ D)) : ∃ w : ℋ ℝ, ∃ hw : Ev (1 ≤ w), P ⟨x, w, hx, hw⟩ := by
  rw [sites, eventually_comap, eventually_sup, eventually_iSup] at h
  obtain ⟨w, h₁, h₂⟩ := ((eventually_ge_atTop (1 : ℋ ℝ)).and (eventually_map.mp (h.2 x))).exists
  exact ⟨w, Ev.all (h₁ _), h₂ _ rfl⟩

variable {E : Type} [NormedAddCommGroup E]

/-- Probe inequality: to estimate a slice L² norm, one may estimate
the field at a site and divide by the allowance. The site can be
required to satisfy additional properties holding eventually. -/
public lemma probe {P : Site D S t → Prop} (hd : IsCompact D) (hne : D.Nonempty)
    (h : ∀ᶠ p in sites D S t, P p) (f : ℋ (X 3 → E)) :
    ∃ p : Site D S t, P p ∧ ordinary.Dom (norm2 (volume.restrict D) f) (‖f p.x‖ / p.w) := by
  by_cases hz : Ev (norm2 (volume.restrict D) f = 0)
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨w, hw, hp⟩ := at_site h (Ev.all hx)
    exact ⟨_, hp, by dominance only [hz]⟩
  rw [sites, eventually_comap, eventually_sup] at h
  have hm : ∀ᶠ z in lProbe (volume.restrict D), Ev (z.x ∈ D) :=
    LProbe.ae (Ev.all <| ae_restrict_mem hd.measurableSet)
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hd.measure_lt_top (μ := volume)⟩
  obtain ⟨z, hf, hp, hx, hb⟩ := ((LProbe.norm2_detect (Ev.not_iff.mpr hz)).and_eventually
    (h.1.and (hm.and (LProbe.one_le (volume.restrict D))))).exists
  refine ⟨⟨z.x, z.b, hx, hb⟩, hp _ rfl, ?_⟩
  change ordinary.Dom (norm2 (volume.restrict D) f) (‖f z.x‖ / z.b)
  dominance! only [hf, hb]

lemma lend_scale (hd : CylDomain D) {g : ℋ (X 3 → E)} {a : ℋ ℝ} {C : ℝ}
    (h : Ev (Continuous g ∧ Function.support g ⊆ D ∧ 0 < a ∧ n2 g ≤ C*a)) :
    ∀ᶠ p in sites D S t, ordinary.Dom (g p.x) (a*p.w) := by
  unfold sites
  refine tendsto_comap.eventually (p := fun z : LProbe (X 3) => ordinary.Dom (g z.x) (a * z.b)) ?_
  rw [eventually_sup, eventually_iSup]
  constructor
  · refine Gauge.LTwo.of_norm2 (h.mono fun hh =>
      norm2_int_sq (memLp_compact hd.compact hh.1.continuousOn)) (.of_const (C := C) ?_)
    evt [h] with hh
    rw [Real.norm_of_nonneg (norm2_nonneg ..), abs_of_pos hh.2.2.1,
      ← n2_region _ hd.compact.measurableSet]
    · exact hh.2.2.2
    · exact fun _ hx => not_not.mp fun he => hx (hh.2.1 he)
  · intro x
    rw [eventually_map]
    refine (eventually_ge_atTop (‖g x‖ / a : ℋ ℝ)).mono fun w hw => ?_
    change ordinary.Dom (g x) (a * w)
    dominance only [show Ev (‖g x‖ / a ≤ w) from Ev.all (hw _), h.mono fun hh => hh.2.2.1]

/-! ### Weight arithmetic -/

namespace Site
variable (p : Site D S t)

@[expose] public section

abbrev pt : ℋ (X 4) := X.cons t p.x

def m : ℋ ℝ := min p.w (S.val ^ (1.6 : ℝ))
def height : ℋ ℝ := min p.w (S.val ^ (0.6 : ℝ))

/-- At order n use derivative cost c. Higher orders
need inflated cost (unless the weight here was small already). -/
structure Buys (k n : ℕ) (c : ℋ ℝ) : Prop where
  le : n ≤ k
  base : ordinary.Dom S.val c
  cover : n+2 ≤ k ∨ ordinary.Dom p.w (p.m * (c / S.val)^k)

end

lemma nonneg : Ev (0 ≤ p.w) := p.one.mono (zero_le_one.trans ·)

public lemma prices :
    ordinary.Dom (1 : ℋ ℝ) p.height ∧ ordinary.Dom p.height p.m ∧ ordinary.Dom p.m p.w ∧
    ordinary.Dom p.height (S.val ^ (0.6 : ℝ)) ∧ ordinary.Dom p.m (S.val * p.height) := by
  unfold height m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dominance only [p.nonneg, p.one]

variable {k n : ℕ}

public lemma low (h : n + 2 ≤ k) : p.Buys k n S.val := ⟨by omega, .refl, .inl h⟩

lemma high (hk : 0 < k) :
    ∃ c : ℋ ℝ, p.Buys k k c ∧ ∀ d : ℕ, d ≤ k →
      ordinary.Dom (p.m * c^d) (p.w * S.val^d) := by
  refine ⟨S.val * |p.w / p.m|^((k : ℝ)⁻¹), ⟨le_rfl, ?_, .inr ?_⟩, ?_⟩
  · dominance only [hk, p.prices]
  · dominance only [hk, p.prices]
  · intro d hd; dominance only [hk, hd, p.prices]

public lemma Buys.more {p : Site D S t} {c : ℋ ℝ} (h : p.Buys k n c) {l : ℕ} (hl : k ≤ l) :
    p.Buys l n c := by
  refine ⟨h.le.trans hl, h.base, ?_⟩
  rcases h.cover with hc | hc
  · exact Or.inl (hc.trans hl)
  right
  dominance only [hl, hc, h.base]

end Site

/-! ### Sobolev inputs -/

variable [NormedSpace ℝ E] {f : X 3 → E}

open scoped NNReal ENNReal

lemma n2_fderiv (hd : CylDomain D) (hf : Function.support f ⊆ D) (hc : ContDiff ℝ 1 f)
    {r : ℝ} (hr : ∀ i, n2 (pd i f) ≤ r) : n2 (fderiv ℝ f) ≤ 3*r := by
  have hl (i : Fin 3) : MemLp (pd i f) 2 volume := by
    have h : Continuous (pd i f) :=
      (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact h.memLp_of_hasCompactSupport (.of_support_subset_isCompact hd.compact
      (pds_support hd hf [i]))
  refine (n2_components _ hl hr ?_).trans_eq (by simp)
  exact fun x => norm_le_sum_columns _

variable (E) in
lemma embed_cube [FiniteDimensional ℝ E] (hd : CylDomain D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X 3 → E}, Function.support f ⊆ D → ContDiff ℝ 1 f →
      ∀ {r : ℝ}, (∀ i, n2 (pd i f) ≤ r) → n2 (fun x => ‖f x‖^3) ≤ C*r^3 := by
  let a := SNormLESNormFDerivOfEqConst E (volume : Measure (X 3)) 2
  refine ⟨((a : ℝ)*3)^3, by positivity, ?_⟩
  intro f hf hc r hr
  have hn : Module.finrank ℝ (X 3) = 3 := Module.finrank_fin_fun ℝ
  have hs : HasCompactSupport f := .of_support_subset_isCompact hd.compact hf
  have he : eLpNorm f 6 volume ≤ a * eLpNorm (fderiv ℝ f) 2 volume := by
    simpa [a] using eLpNorm_le_eLpNorm_fderiv_of_eq volume hc hs
      (show 1 ≤ (2 : ℝ≥0) by norm_num) (by simp [hn]) (p' := 6) (by norm_num [hn])
  have hl : MemLp (fderiv ℝ f) 2 volume :=
    (hc.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hs.fderiv ℝ)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hl.eLpNorm_lt_top.ne) he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm (f := fderiv ℝ f), ← norm2_eq_lpNorm hl.aestronglyMeasurable] at h
  rw [← mul_pow, mul_assoc]
  have hh := eLpNorm_norm_rpow (μ := volume) (p := 2) f hc.continuous.aestronglyMeasurable
    (show (0 : ℝ) < 3 by norm_num)
  norm_num at hh
  have hm : AEStronglyMeasurable (fun x => ‖f x‖^3) volume :=
    (hc.continuous.norm.pow 3).aestronglyMeasurable
  rw [n2, norm2_eq_lpNorm hm, ← toReal_eLpNorm, hh, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (h.trans (mul_le_mul_of_nonneg_left (n2_fderiv hd hf hc hr) a.coe_nonneg)) _

/-! ### Budget for one word -/

/-- Input for one fixed spacetime derivative word of length `l`;
only the field after taking that derivative is seen here. -/
structure Word (D : Set (X 3)) (k : ℕ) (s M : ℝ) (l : ℕ) (g : X 3 → E) : Prop where
  one : 1 ≤ s
  pos : 0 < M
  support : Function.support g ⊆ D
  smooth : ContDiff ℝ ((k-l : ℕ) : WithTop ℕ∞) g
  bd (w : List (Fin 3)) : w.length + l ≤ k → n2 (pds w g) ≤ M*s^(w.length+l)

section
open scoped Price
variable {k l : ℕ} {M : ℋ ℝ} {g : ℋ (X 3 → E)}
  [FiniteDimensional ℝ E] (hd : CylDomain D) (h : Ev (Word D k S.val M l g))
include hd h

lemma word_cube (hl : 1+l ≤ k) :
    ∀ᶠ p in sites D S t, ordinary.Dom (‖g p.x‖^3) ((M*S.val^(1+l))^3*p.w) := by
  obtain ⟨C, _, hb⟩ := embed_cube E hd
  refine lend_scale hd (g := fun x => ‖g x‖^3) (C := C) ?_
  evt [h] with hh
  refine ⟨hh.smooth.continuous.norm.pow 3, ?_, ?_, ?_⟩
  · intro x hx; apply hh.support; exact fun he => hx (by simp [he])
  · have := hh.pos; have := S.pos; positivity
  · exact hb hh.support (hh.smooth.of_le (by exact_mod_cast (show 1 ≤ k-l by omega)))
      (fun i => hh.bd [i] hl)

lemma word_sup (p : Site D S t) (hl : l+2 ≤ k) :
    ordinary.Dom (g p.x) (M*S.val^l*S.val^(1.6 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := embed_sup E hd
  refine Gauge.Dom.trans (.of_le (a := C * (M*S.val^l*S.val^(1.6 : ℝ))) ?_)
    (by dominance)
  evt [h] with hh
  have hs := hh.one
  have hm := hh.pos
  refine le_trans ?_ (le_abs_self _)
  refine (hb hh.support (hh.smooth.of_le (by exact_mod_cast (show 2 ≤ k-l by omega)))
    (r := M*S.val^(l+1)) (s := S.val) (by positivity) (by positivity) ?_ ?_ _).trans ?_
  · intro w hw
    exact (hh.bd w (by omega)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (by omega)) hm.le)
  · intro w hw
    rw [mul_assoc, ← pow_succ]
    exact (hh.bd w (by omega)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (by omega)) hm.le)
  · rw [pow_succ]; price +logs only [hs, hm, hC]

lemma word_budget (hk : 2 ≤ k) (hl : l ≤ k) :
    ∀ᶠ p in sites D S t, ∀ (n : ℕ) (c : ℋ ℝ), p.Buys k n c → l ≤ n →
      ordinary.Dom (g p.x) (M*p.m*c^l) := by
  have base : ∀ᶠ p in sites D S t, ordinary.Dom (g p.x) (M*S.val^l*p.w) := by
    apply lend_scale (C := 1) hd
    evt [h] with hh
    have := hh.pos
    have := hh.one
    exact ⟨hh.smooth.continuous, hh.support, by positivity,
      by simpa using hh.bd [] (by simpa using hl)⟩
  -- Through k−2 combine base with L∞; at k−1 use L⁶; at k just base.
  by_cases hs : l+2 ≤ k
  · filter_upwards [base] with p hp n c hc hn
    unfold Site.m
    dominance only [hp, hc.base, word_sup hd h p hs, p.nonneg]
  rcases lt_or_eq_of_le hl with hl | rfl
  · filter_upwards [base, word_cube hd h (by omega)] with p hp cube n c hc hn
    have cover := hc.cover.resolve_left (by omega)
    have wcost : ordinary.Dom p.w (p.m * (c / S.val)^(3*l)) := by
      dominance only [hc.base, cover, show k ≤ 3*l by omega]
    unfold Site.m at wcost ⊢
    dominance only [hp, hc.base, cube, wcost, p.nonneg]
  · filter_upwards [base] with p hp n c hc hn
    dominance only [hp, hc.cover.resolve_left (by omega)]

end

/-! ### Allocation for symbol bounds -/

@[expose] public section

/-- Isotropic derivative costs. -/
abbrev Sym (n : ℕ) (u : ℋ (X 4 → E)) (x : ℋ (X 4)) (c r : ℋ ℝ) (m : Mask (Fin 4) := ⊤) :=
  ordinary.Sym n u x (fun _ => c) r m

abbrev Drift (n : ℕ) (u : ℋ (X 4 → E)) (x : ℋ (X 4)) (c r : ℋ ℝ) (m : Mask (Fin 4) := ⊤) :=
  ordinary.Drift n u x (fun _ => c) r m

end

structure Payer (D : Set (X 3)) (s : ℝ) (k : ℕ) (u : X 4 → E) (t M : ℝ)
    (m : Mask (Fin 4) := ⊤) : Prop where
  pos : 0 < M
  reg (x : X 3) : CAt k u (X.cons t x)
  supp : Supported D u
  bd (w : List (Fin 4)) : w.length ≤ k → w ∈ m →
    n2 (slice (pds w u) t) ≤ M * s^w.length

variable {k n : ℕ} {m : Mask (Fin 4)}

lemma Payer.word {s t M : ℝ} {u : X 4 → E} (h : Payer D s k u t M m)
    (hd : IsClosed D) (hm : ∀ v : List (Fin 3), ∀ w ∈ m, v.map Fin.succ ++ w ∈ m)
    (hs : 1 ≤ s) {w : List (Fin 4)} (hw : w.length ≤ k) (hwm : w ∈ m) :
    Word D k s M w.length (slice (pds w u) t) := by
  refine ⟨hs, h.pos, (h.supp.pds hd w).slice t, contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_⟩
  · exact cAt_slice ((h.reg x).pds (l := ↑(k-w.length)) w (by
      exact_mod_cast Nat.sub_add_cancel hw |>.le))
  · intro v hv
    rw [show pds v (slice (pds w u) t) = slice (pds (v.map Fin.succ ++ w) u) t from
      funext fun x => by rw [pds_slice v ((h.reg x).pds w (by exact_mod_cast hv)), pds_append]; rfl]
    simpa using h.bd _ (by simpa using hv) (hm v w hwm)

/-- For scaled L² bounds `M` through order `k` on the slice in a mask
closed under further spatial indices. At sites we have symbol bounds
through any order we buy, of size `M*m` even if allowance `w > m`. -/
theorem allocate [FiniteDimensional ℝ E] (hd : CylDomain D) (hk : 2 ≤ k)
    {M : ℋ ℝ} {u : ℋ (X 4 → E)} (h : Ev (Payer D S.val k u t M m))
    (hm : ∀ v : List (Fin 3), ∀ w ∈ m, v.map Fin.succ ++ w ∈ m) :
    ∀ᶠ p in sites D S t, ∀ {n : ℕ} {c : ℋ ℝ}, p.Buys k n c →
      Sym n u p.pt c (M*p.m) m := by
  let I := {w : List (Fin 4) | w.length ≤ k ∧ w ∈ m}
  have hi : I.Finite := (hWords 4 k).finite_toSet.subset fun _ hw => mem_hWords.mpr hw.1
  have hb : ∀ᶠ p in sites D S t, ∀ w ∈ I, ∀ (n : ℕ) (c : ℋ ℝ), p.Buys k n c →
      w.length ≤ n → ordinary.Dom (pds w u p.pt) (M*p.m*c^w.length) := by
    rw [eventually_all_finite hi]
    intro w hw
    exact word_budget (g := slice (pds w u) t) hd ((h.and (S.large 1)).mono fun hh =>
      hh.1.word hd.compact.isClosed hm hh.2 hw.1 hw.2) hk hw.1
  filter_upwards [hb] with p hp n c hnc
  refine Gauge.Sym.of_iso_cost (.of_ev
    (h.mono fun hh => (hh.reg p.x).lower (Nat.cast_le.mpr hnc.le))) ?_
  intro w hw hwm
  have hw := Nat.cast_le.mp hw
  exact hp w ⟨hw.trans hnc.le, hwm⟩ n c hnc hw

/-! ### Time masks -/

section

variable {j : ℕ} {w : List (Fin 4)}

public lemma clocks_space (hw : w ∈ TimeMask.mask j) (i : Fin 3) :
    w ++ [i.succ] ∈ TimeMask.mask j := by
  simpa [TimeMask.mem, List.count_cons] using hw

lemma clocks_pre (v : List (Fin 3)) (w : List (Fin 4)) (hw : w ∈ TimeMask.mask j) :
    v.map Fin.succ ++ w ∈ TimeMask.mask j := by
  induction v with
  | nil => exact hw
  | cons i v ih => simpa [TimeMask.mem, List.count_cons] using ih

lemma AtSlice.payer {s t : ℝ} {u : X 4 → E} (h : AtSlice D k u t)
    (hd : IsClosed D) (he : Energy k s u t 1) :
    Payer D s k (J u) t 1 (TimeMask.mask 0) := by
  refine ⟨one_pos, h.reg.Jreg, h.supp.J hd, ?_⟩
  intro w hw hm
  obtain ⟨v, rfl⟩ := TimeMask.space_word hm
  rw [List.length_map] at hw ⊢
  rw [← h.reg.beam_to hw]
  exact he v hw

public structure Site.Seed (p : Site D S t) (k : ℕ) (u : ℋ (X 4 → E)) : Prop where
  val : ordinary.Dom (u p.pt) p.height
  sym {n : ℕ} {c : ℋ ℝ} : p.Buys k n c → Sym n (J u) p.pt c p.m (TimeMask.mask 0)

public theorem allocate_energy [FiniteDimensional ℝ E] (hd : CylDomain D) (hk : 2 ≤ k)
    {u : ℋ (X 4 → E)} (hu : Ev (AtSlice D k u t)) (he : Ev (Energy k S.val u t 1)) :
    ∀ᶠ p in sites D S t, p.Seed k u := by
  have hp : Ev (Payer D S.val k (J u) t 1 (TimeMask.mask 0)) :=
    (hu.and he).mono fun h => h.1.payer hd.compact.isClosed h.2
  filter_upwards [allocate hd hk hp clocks_pre] with p hs
  simp only [one_mul] at hs
  refine ⟨?_, hs⟩
  have h1 : ordinary.Dom (u p.pt) p.m := ((hs (p.low (n := 0) hk)).apply none).val
  obtain ⟨C, hC, h⟩ := point_energy E hd
  have h2 : Ev (‖u p.pt‖ ≤ C * 1 * S.val^(0.6 : ℝ)) := by
    evt [hu, he, S.large 1] with h3 h4 h5
    exact h h5 (h3.lower (by omega)) (h4.lower (by omega)) p.x
  unfold Site.height
  dominance only [h1, hC, h2, p.nonneg, p.prices]

end

/-! ### Time upgrade and PDE helper lemmas -/

variable {u : ℋ (X 4 → E)} {x : ℋ (X 4)} {c r : ℋ ℝ}

public lemma sym_J_none (h : Sym n (J u) x c r m) : Sym n u x c r m :=
  h.apply none

public lemma sym_J_some (h : Sym n (J u) x c r m) (i : Fin 4) : Sym n (pd i u) x c r m := by
  simpa only [J, jet_pd] using h.apply (some i)

public lemma sym_J (h : Sym n u x c r m) (hd : ∀ i, Sym n (pd i u) x c r m) :
    Sym n (J u) x c r m := by
  apply Gauge.Sym.pi
  rintro (_ | i)
  · exact h
  · simpa only [J, jet_pd] using hd i

public lemma clocks_continue (h : Sym n (J u) x c r (TimeMask.mask 0))
    (h2 : Ev (CAt 2 u x)) (hc : ordinary.Dom (1 : ℋ ℝ) c)
    (step : 1 ≤ n → ∀ j, Sym n (J u) x c r (TimeMask.mask j) →
      Sym (n-1) (pds [0, 0] u) x c (r*c) (TimeMask.mask j)) :
    Sym n (J u) x c r := by
  apply TimeMask.full le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h
  suffices ∀ j, Sym n (J u) x c r (TimeMask.mask j) from this n
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    apply sym_J
    · refine TimeMask.climb (sym_J_none ih) ?_
      exact ((sym_J_some ih 0).lower (by exact_mod_cast Nat.sub_le ..)).mono
        (by dominance only [hc])
    intro i
    apply TimeMask.climb (sym_J_some ih i)
    cases i using Fin.cases with
    | zero => exact step hn j ih
    | succ i =>
      refine ((sym_J_some ih 0).pd_mask i.succ (by exact_mod_cast Nat.sub_add_cancel hn |>.le)
        (fun _ hw => clocks_space hw i)).congr ?_
      evt [h2] with hu
      filter_upwards [CAt.ev_nat (n := 2) hu] with y hy
      exact pds_perm (List.Perm.swap i.succ 0 []) hy

public lemma drift_J {d : ℋ ℝ} (h : Sym n (J u) x c r m)
    (hd : ordinary.Dom r (d*c)) : Drift n u x c d m :=
  .of_pd_after (sym_J_none h).uc (l := n) le_self_add fun _ i hi =>
    ((sym_J_some h i).mono hd).mask (m.after_le hi)

/-! ### Paying a residual small in spacetime derivatives -/

public theorem allocate_small [FiniteDimensional ℝ E]
    (hd : CylDomain D) (hk : 2 ≤ k) {a : ℋ ℝ} (ha : Ev (0 < a))
    (hu : Ev (COn k u univ ∧ Supported D u))
    (hb : ∀ w : List (Fin 4), w.length ≤ k →
      Cv (a * norm2 (volume.restrict D) (slice (pds w u) t) / S.val^w.length) 0) :
    ∃ M : ℋ ℝ, Ev (0 < M) ∧ Cv (a*M) 0 ∧
      ∀ᶠ p in sites D S t, ∀ {n : ℕ} {c : ℋ ℝ}, p.Buys k n c →
        Sym n u p.pt c (M*p.m) := by
  let g : ℋ (List (Fin 4) → ℝ) :=
    fun w => a * norm2 (volume.restrict D) (slice (pds w u) t) / S.val^w.length
  let M : ℋ ℝ := (S.val⁻¹ + ∑ w ∈ hWords 4 k, g w) / a
  have hp : Ev (Payer D S.val k u t M) := by
    evt [ha, hu] with hap hh
    have hs := S.pos
    have hg (w) : 0 ≤ g w := by unfold g; positivity
    refine ⟨by unfold M; positivity, fun _ => hh.1 _ trivial, hh.2, fun w hw _ => ?_⟩
    rw [n2_region _ hd.compact.measurableSet]
    swap
    · exact fun y hy => hh.2.pds hd.compact.isClosed w (X.cons t y) (by simpa)
    rw [← div_le_iff₀ (by positivity)]
    unfold M
    rw [le_div_iff₀ hap, mul_comm, ← mul_div_assoc]
    exact (Finset.single_le_sum (fun w _ => hg w) (mem_hWords.mpr hw)).trans
      (le_add_of_nonneg_left (by positivity))
  refine ⟨M, hp.mono (fun h => h.pos), ?_, ?_⟩
  · have hc : Cv (∑ w ∈ hWords 4 k, g w) 0 := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (hWords 4 k) (fun w hw => hb w (mem_hWords.mp hw))
    have hi : Cv (S.val⁻¹) 0 := by rw [cv_zero_iff]; dominance
    have hsum : Cv (S.val⁻¹ + ∑ w ∈ hWords 4 k, g w) 0 := by simpa using hi.add hc
    exact hsum.congr_ev (ha.mono fun h => (mul_div_cancel₀ _ h.ne').symm)
  · exact allocate hd hk hp (fun _ _ _ => trivial)

end

/-! ## Lifted residuals

One spatial derivative turns a small *drift* of the residual into a
small lifted residual. Further derivatives just cost the usual factor.
-/

open Wave Robust
open Filter hiding principal
open scoped Topology
open Wave.Cauchy (principal lower)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]

@[expose] public section

abbrev Hessian (E : Type) := Fin 3 → Fin 4 → E

def Hess (u : X 4 → E) (x : X 4) : Hessian E :=
  fun i j => pd i.succ (pd j u) x

abbrev Lower (ι : Type) := Option (Fin 4) → ι → ι → ℝ
abbrev lo (A : LinearEq ι) (x : X 4) : Lower ι := (A x).low

end

lemma principal_apply [FiniteDimensional ℝ E] (p : WP) (H : Hessian E) :
    principal E p H = (∑ i, ∑ j, p.c i j • H i j.succ) + ∑ i, (2 * p.d i) • H i 0 := rfl

lemma lower_apply (p : Lower ι) (J : Option (Fin 4) → ι → ℝ) (i : ι) :
    lower ℝ ι p J i = ∑ k, ∑ j, p k i j * J k j := by rfl

public lemma err_eq (A : LinearEq ι) (u : X 4 → ι → ℝ) :
    err A u = fun x => pds [0, 0] u x -
      (principal (ι → ℝ) (A.wp x) (Hess u x) + lower ℝ ι (lo A x) (J u x)) := by rfl

public section
section
variable {u v : X 4 → E} {x : X 4} {n : ℕ∞}

lemma cAt_Hess (h : CAt (n+2) u x) : CAt n (Hess u) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h.pds [i.succ, j] le_rfl

lemma Hess_add (h : CAt 2 u x) (g : CAt 2 v x) : Hess (u+v) x = Hess u x + Hess v x :=
  funext fun i => funext fun j => pds_add [i.succ, j] h g

lemma Hess_sub (h : CAt 2 u x) (g : CAt 2 v x) : Hess (u-v) x = Hess u x - Hess v x :=
  funext fun i => funext fun j => pds_sub [i.succ, j] h g

lemma Hess_smul (u : X 4 → E) (c : ℝ) : Hess (c • u) = c • Hess u :=
  funext fun x => funext fun i => funext fun j => congrFun (pds_const_real_smul [i.succ, j] c u) x

end

lemma sym_Hess {n l : ℕ} {m : Mask (Fin 4)} {u : ℋ (X 4 → E)} {x : ℋ (X 4)} {c r : ℋ ℝ}
    (h : Sym n (J u) x c r m) (hl : l+1 ≤ n)
    (hm : ∀ i : Fin 3, ∀ w ∈ m, w ++ [i.succ] ∈ m := by intros; exact True.intro) :
    Sym l (Hess u) x c (r*c) m :=
  Gauge.Sym.pi fun i => Gauge.Sym.pi fun j =>
    (sym_J_some h j).pd_mask i.succ (by exact_mod_cast hl) (hm i)
end

/-! ### Acceleration of the gradient -/

section
variable {x : X 4} {u : X 4 → ι → ℝ}

lemma J_nab (h : CAt 2 u x) (b : Option (Fin 4)) (k : Fin 3) (r : ι) :
    J (nab u) x b (k, r) = pd k.succ (J u) x b r := by
  rw [← pd_apply _ (cAt_J (l := 1) h).diff1 b]
  match b with
  | none => rfl
  | some i =>
    rw [J_some, J, jet_pd, pd_nab h]; rfl

lemma nab_second (h : CAt 3 u x) (i j : Fin 4) :
    pds [i, j] (nab u) x = nab (pds [i, j] u) x := by
  have he : pd j (nab u) =ᶠ[𝓝 x] nab (pd j u) :=
    (CAt.ev_nat (n := 2) (h.lower (by decide))).mono fun _ hy => pd_nab hy j
  exact (pd_congr i he).trans (pd_nab (h.pd j le_rfl) i)

lemma Hess_nab (h : CAt 3 u x) (i : Fin 3) (j : Fin 4) (k : Fin 3) (r : ι) :
    Hess (nab u) x i j (k, r) = pd k.succ (Hess u) x i j r := by
  have hh := (cAt_Hess (n := 1) h).diff1
  rw [← pd_apply _ hh i, ← pd_apply _ (differentiableAt_pi.mp hh i) j]
  exact congrFun (nab_second h i.succ j) _

lemma contract_nab (h : CAt 3 u x) (p : WP) (k : Fin 3) (r : ι) :
    principal (Fin 3 × ι → ℝ) p (Hess (nab u) x) (k, r) =
      principal (ι → ℝ) p (pd k.succ (Hess u) x) r := by
  simp [principal_apply, Hess_nab h]

lemma extra_spatial (h : CAt 2 u x) (j : Fin 3) (i : Fin 3) (r : ι) :
    J (nab u) x (some i.succ) (j, r) = Hess u x i j.succ r := by
  rw [J, jet_pd, pd_nab h]
  exact congrFun (pds_perm (List.Perm.swap i.succ j.succ []) h) r

lemma extra_mixed (h : CAt 2 u x) (j : Fin 3) (r : ι) :
    J (nab u) x (some 0) (j, r) = Hess u x j 0 r := by
  rw [J, jet_pd, pd_nab h]; rfl

lemma extra_sum (h : CAt 2 u x) (A : LinearEq ι) (k : Fin 3) (r : ι) :
    (∑ b, ∑ j, extra A.wp x b k j * J (nab u) x b (j, r)) =
      principal (ι → ℝ) (pd k.succ A.wp x) (Hess u x) r := by
  simp only [Fintype.sum_option, principal_apply]
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [extra, Option.elim_none, zero_mul, Finset.sum_const_zero, zero_add,
    Option.elim_some, X.cons_zero, X.cons_succ, extra_spatial h, extra_mixed h,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact add_comm _ _

variable [DecidableEq ι]

omit [Fintype ι] in
lemma lo_lift (A : LinearEq ι) (x : X 4) (b : Option (Fin 4)) (k j : Fin 3) (r s : ι) :
    lo (lift A) x b (k, r) (j, s) = (if k=j then lo A x b r s else 0) +
      (if r=s then extra A.wp x b k j else 0) := rfl

lemma lower_lift (h : CAt 2 u x) (A : LinearEq ι) (k : Fin 3) (r : ι) :
    lower ℝ _ (lo (lift A) x) (J (nab u) x) (k, r) =
      lower ℝ ι (lo A x) (pd k.succ (J u) x) r +
      principal (ι → ℝ) (pd k.succ A.wp x) (Hess u x) r := by
  rw [← extra_sum h, lower_apply, lower_apply]
  simp only [Fintype.sum_prod_type, lo_lift, add_mul, Finset.sum_add_distrib]
  simp [-Fintype.sum_option, ite_mul, J_nab h]

lemma err_nab {A : LinearEq ι} (h : CAt 3 u x) (ha : CAt 1 A x)
    (k : Fin 3) (r : ι) :
    err (lift A) (nab u) x (k, r) =
      pd k.succ (err A u) x r + lower ℝ ι (pd k.succ (lo A) x) (J u x) r := by
  have h₂ := h.lower (show (2 : ℕ∞) ≤ 3 by decide)
  have hw : DifferentiableAt ℝ A.wp x := ha.diff1.fst
  have hl : DifferentiableAt ℝ (lo A) x := ha.diff1.snd
  have hj := (cAt_J (l := 1) h₂).diff1
  have hh := (cAt_Hess (n := 1) h).diff1
  have hd := (((principal (ι → ℝ)).differentiableAt.comp x hw).clm_apply hh)
  have he := (((lower ℝ ι).differentiableAt.comp x hl).clm_apply hj)
  simp only [err_eq, Pi.sub_apply, Pi.add_apply]
  rw [contract_nab h, lower_lift h₂, nab_second h]
  rw [pd_sub _ (by exact (h.pds (l := 1) [0, 0] le_rfl).diff1) (by exact hd.add he),
    pd_add _ (by exact hd) (by exact he),
    pd_bilinear _ _ hw hh, pd_bilinear _ _ hl hj,
    show (lift A).wp x = A.wp x from rfl]
  simp only [nab, Pi.sub_apply, Pi.add_apply]
  abel

end

/-! ### Lift induction -/

public structure Armed (n : ℕ) (A : ℋ (LinearEq ι)) (u : ℋ (X 4 → ι → ℝ))
    (x : ℋ (X 4)) (c m μ : ℋ ℝ) : Prop where
  reg : UCAt (n+2) u x
  wp : UCAt n A.wp x
  jet : Sym n (J u) x c m
  low : Drift n (lo A) x c μ
  wp' (i : Fin 3) : Drift n (pd i.succ A.wp) x c μ
  drift : Drift n (err A u) x c (μ*m)

namespace Armed
variable [DecidableEq ι]
variable {n : ℕ} {A : ℋ (LinearEq ι)} {u : ℋ (X 4 → ι → ℝ)}
  {x : ℋ (X 4)} {c m μ : ℋ ℝ}

section
variable (h : Armed (n+1) A u x c m μ)
include h

omit [DecidableEq ι] in
lemma u3 : Ev (CAt 3 u x) := h.reg 3 (by exact_mod_cast (show 3 ≤ n+1+2 by omega))

omit [DecidableEq ι] in
lemma jet_step : Sym n (J (nab u)) x c (m*c) := by
  apply Gauge.Sym.pi
  intro b
  apply Gauge.Sym.pi
  rintro ⟨k, r⟩
  refine (((h.jet.pd k.succ (by simp)).apply b).apply r).congr ?_
  evt [h.u3] with hu
  filter_upwards [CAt.ev_nat (n := 3) hu] with _ hy
  exact J_nab (hy.lower (by decide)) b k r

omit [DecidableEq ι] in
lemma extra_drift (b : Option (Fin 4)) (k j : Fin 3) :
    Drift (n+1) (fun y => extra A.wp y b k j) x c μ := by
  match b with
  | none => exact Gauge.Drift.const _
  | some i =>
    cases i using Fin.cases with
    | zero =>
      simp only [extra, Option.elim_some, X.cons_zero]
      simp only [two_mul]
      exact ((h.wp' k).snd.apply j).add ((h.wp' k).snd.apply j)
    | succ i =>
      simp only [extra, Option.elim_some, X.cons_succ]
      exact (((h.wp' k).fst.apply i).apply j)

lemma low_step : Drift (n+1) (lo (lift A)) x c μ := by
  refine Gauge.Drift.pi fun b => .pi fun (k, r) => .pi ?_
  rintro ⟨j, s⟩
  simp only [lo_lift]
  have gated {f : ℋ (X 4 → ℝ)} {P : Prop} [Decidable P] (h : Drift (n+1) f x c μ) :
      Drift (n+1) (fun y => if P then f y else 0) x c μ := by
    by_cases hp : P
    · simpa only [hp, ite_true] using h
    · simp only [ite_eq_right hp]; exact .const _
  exact (gated (((h.low.apply b).apply r).apply s)).add (gated (h.extra_drift b k j))

lemma err_step : Sym n (err (lift A) (nab u)) x c (μ*(m*c)) := by
  apply Gauge.Sym.pi
  rintro ⟨k, r⟩
  have ha : UCAt (n+1) A x := by
    rw [← Nat.cast_add_one]
    exact h.wp.prod h.low.uc
  have hf := (h.low.pd (l := n) k.succ (by simp)).bilinear (h.jet.lower (by simp)) (lower ℝ ι)
  have hg := h.drift.pd (l := n) k.succ (by simp)
  have he : Sym n _ x c (μ*(m*c)) :=
    (hg.mono (by dominance)).add (hf.mono (by dominance))
  refine (he.apply r).congr ?_
  evt [h.u3, ha.ev_one (by simp)] with hu ha'
  filter_upwards [CAt.ev_nat (n := 3) hu, CAt.ev_nat (n := 1) ha'] with _ hy hay
  exact err_nab hy hay k r

lemma step : Armed n (lift A) (nab u) x c (m*c) μ := by
  refine ⟨?_, h.wp.lower (by simp), h.jet_step, h.low_step.lower (by simp),
    fun i => (h.wp' i).lower (by simp), h.err_step.drift⟩
  apply UCAt.of_ev
  evt [h.reg (n+1+2) (by simp)] with hu
  exact cAt_nab (hu.lower (by exact_mod_cast (show n+2+1 ≤ n+1+2 by omega)))

end

lemma iter (h : Armed n A u x c m μ) (d : ℕ) (hd : d ≤ n) :
    Armed (n-d) (liftN d A) (nabN u d) x c (m*c^d) μ := by
  induction d with
  | zero =>
    simp only [pow_zero, mul_one, Nat.sub_zero]
    exact h
  | succ d ih =>
    have hh := ih (by omega)
    rw [show n-d = n-(d+1)+1 by omega] at hh
    simp only [pow_succ, ← mul_assoc]
    exact hh.step

lemma result (h : Armed n A u x c m μ) (d : ℕ) (hd : d ≤ n) (hp : 1 ≤ d) :
    ordinary.Dom (err (liftN d A) (nabN u d) x) (μ*(m*c^d)) := by
  cases d with
  | zero => omega
  | succ d =>
    have hh := h.iter d (by omega)
    rw [show n-d = n-(d+1)+1 by omega] at hh
    simpa only [pow_succ, mul_assoc] using! hh.err_step.val

end Armed

public theorem lifted_small [DecidableEq ι] {D : Set (X 3)} {S : Scale} {t : ℋ ℝ}
    {k : ℕ} {A : ℋ (LinearEq ι)} {u : ℋ (X 4 → ι → ℝ)}
    (hd : CylDomain D) (hne : D.Nonempty)
    (h : ∀ᶠ p in sites D S t, ∀ {c : ℋ ℝ}, p.Buys k k c →
      ∃ μ : ℋ ℝ, Cv μ 0 ∧ Armed k A u p.pt c p.m μ)
    (d : ℕ) (hp : 1 ≤ d) (hk : d ≤ k) :
    Cv (billEq D A u d t / S.val^d) 0 := by
  obtain ⟨p, hp', he⟩ := probe hd.compact hne h (slice (err (liftN d A) (nabN u d)) t)
  change ordinary.Dom (billEq D A u d t) (‖err (liftN d A) (nabN u d) p.pt‖ / p.w) at he
  obtain ⟨c, hc, hbill⟩ := p.high (k := k) (by omega)
  obtain ⟨μ, hμ, ha⟩ := hp' hc
  refine Gauge.Dom.cv_zero ?_ hμ
  dominance only [hbill d hk, he, ha.result d hk hp]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct
