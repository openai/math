module

public import Mathlib.Analysis.Convex.StdSimplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Packets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Assembling the initial packet family

At fixed frequencies, we construct a tight frame. The iterative step
applies a one-parameter rotation and takes Fourier coefficients.
At each step we use cubature, keeping the exact covariance of
the family but controlling cardinality.

This is for the packet resolution of ADS Xflat–Xray. We have
latitude in how to choose initial packets; the main requirements
for our version of the packet argument are *exact* tightness on a
frequency annulus and good moments (including momentum moments).

* Start with spatial delta columns passed through a smooth spectral
  cutoff. Covariance = that cutoff squared, on the nose.
* Convert this to a finite family, still with exact covariance.
* In each of three directions apply one step. For each column,
  rotate in that direction through angles w·t (`w` is the desired
  width), multiply by a smooth time bump, take Fourier coefficients
  (the time variable here is auxiliary). This leaves covariance
  unchanged up to a constant, by rotation invariance.
* Again use exact cubature to reduce the family, incorporating
  weights to keep enough control of sizes.
* To pass old moments through one step, use rotation covariance of
  the respective families of generators. Allow a whole class of
  bumps in proving moment estimates, stable under multiplication
  by rotation coefficients and their difference quotients.
* For the new moment just integrate by parts.

The first part of the file is the exact construction at fixed
parameters, without localization estimates. `Swivel` is the
one-step commutation mechanism. After that, we verify the
progressive moment conditions in the scale regime of interest.
As in `Packets`, we have the flexibility that uniform polynomial
bounds for the moments are good enough (they upgrade). This gives
a tight frame with localization estimates: `CoilAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Ultra.Grow

/-! ## Compression -/

section

variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sum_full {f : α → E} {x : E} {w : α → ℝ}
    (hw : HasSum w 1) (hp : ∀ i, 0 < w i) (hs : HasSum (fun i => w i • f i) x)
    (h0 : 0 ∈ Set.range f) (hfull : Submodule.span ℝ (Set.range f) = ⊤) :
    x ∈ convexHull ℝ (Set.range f) := by
  have dir (V : Submodule ℝ E) (h : ∀ i, f i ∈ V) (v) : v ∈ V := by
    have : (⊤ : Submodule ℝ E) ≤ V := by
      rw [← hfull, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    exact this trivial
  have ha : affineSpan ℝ (Set.range f) = ⊤ := by
    have hz := subset_affineSpan ℝ _ h0
    refine top_unique fun v _ => ?_
    have hv := dir (affineSpan ℝ (Set.range f)).direction (fun i => ?_) v
    · simpa using AffineSubspace.vadd_mem_of_mem_direction hv hz
    · simpa using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (Set.mem_range_self i)) hz
  apply interior_subset
  by_contra hh
  obtain ⟨g, hg, h⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ..) hh (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr ha)
  have hle (i) := h _ (subset_convexHull ℝ _ (Set.mem_range_self i))
  have heq (i) : g (f i) = g x := by
    refine (hle i).eq_of_not_lt fun hl => ?_
    have h₁ := g.hasSum hs
    simp only [map_smul] at h₁
    have h₂ := hw.smul_const (g x)
    rw [one_smul] at h₂
    exact lt_irrefl _ (hasSum_lt (i := i)
      (fun j => mul_le_mul_of_nonneg_left (hle j) (hp j).le)
      (mul_lt_mul_of_pos_left hl (hp i)) h₁ h₂)
  obtain ⟨i, hi⟩ := h0
  have hz : g x = 0 := by rw [← heq i, hi, map_zero]
  exact hg (ContinuousLinearMap.ext fun v =>
    dir (LinearMap.ker g.toLinearMap) (fun j => (heq j).trans hz) v)

private theorem sum_convex [Nonempty α] {f : α → E} {x : E} {w : α → ℝ}
    (hw : HasSum w 1) (hp : ∀ i, 0 < w i) (hs : HasSum (fun i => w i • f i) x) :
    x ∈ convexHull ℝ (Set.range f) := by
  inhabit α
  let d := fun i => f i - f default
  let V := Submodule.span ℝ (Set.range d)
  let u : α → V := fun i => ⟨d i, Submodule.subset_span (Set.mem_range_self i)⟩
  have h₁ : HasSum (fun i => w i • d i) (x - f default) := by
    simpa only [one_smul, d, smul_sub] using hs.sub (hw.smul_const (f default))
  let v : V := ⟨x - f default, V.closed_of_finiteDimensional.mem_of_tendsto h₁
    (Filter.Eventually.of_forall fun s =>
      V.sum_mem fun i _ => V.smul_mem _ (u i).property)⟩
  have h₂ : HasSum (fun i => w i • u i) v := by
    apply tendsto_subtype_rng.mpr
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact h₁
  have hv : v ∈ convexHull ℝ (Set.range u) := by
    refine sum_full hw hp h₂ ⟨default, Subtype.ext (sub_self _)⟩ (top_unique ?_)
    have hi : V ≤ (Submodule.span ℝ (Set.range u)).map V.subtype := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨u i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
    intro y _
    obtain ⟨z, hz, e⟩ := hi y.property
    rwa [← show z = y from Subtype.ext e]
  let g := V.subtype.toAffineMap + AffineMap.const ℝ V (f default)
  rw [← show g v = x from sub_add_cancel ..]
  have hs' : Set.range u ⊆ g ⁻¹' convexHull ℝ (Set.range f) := by
    rintro _ ⟨i, rfl⟩
    change f i - f default + f default ∈ convexHull ℝ (Set.range f)
    rw [sub_add_cancel]
    exact subset_convexHull ℝ _ (Set.mem_range_self _)
  exact convexHull_min hs' ((convex_convexHull ..).affine_preimage g) hv

private theorem compress {f : α → E} {x : E}
    (h : x ∈ convexHull ℝ (Set.range f)) :
    ∃ (n : ℕ) (r : Fin n → α) (w : Fin n → ℝ),
      0 < n ∧ n ≤ Module.finrank ℝ E + 1 ∧ (∀ i, w i ∈ Set.Icc 0 1) ∧
      (∑ i, w i) = 1 ∧ ∑ i, w i • f (r i) = x := by
  obtain ⟨ι, _, z, w, hz, hi, hp, h1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose r hr using show ∀ i, ∃ a, f a = z i from fun i => hz (Set.mem_range_self i)
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, r ∘ e, w ∘ e, ?_, hi.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) _), ?_, (e.sum_comp w).trans h1, ?_⟩
  · by_cases h : Nonempty ι
    · exact Fintype.card_pos
    · have := not_nonempty_iff.mp h
      simp at h1
  · intro i
    exact ⟨(hp _).le, (Finset.single_le_sum (f := w)
      (fun j _ => (hp j).le) (Finset.mem_univ _)).trans h1.le⟩
  · simp only [Function.comp_apply, hr]
    exact (e.sum_comp (fun i => w i • z i)).trans hsum

private theorem compact_hull [TopologicalSpace α] [CompactSpace α] {f : α → E}
    (hf : Continuous f) : IsCompact (convexHull ℝ (Set.range f)) := by
  let g (n : ℕ) (u : Convexity.StdSimplex ℝ (Fin n) × (Fin n → α)) :=
    ∑ i, u.1.weights i • f (u.2 i)
  have hh : convexHull ℝ (Set.range f) =
      ⋃ n : Fin (Module.finrank ℝ E + 2), g n '' Set.univ := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, r, w, -, hle, hw, h1, hx⟩ := compress h
      let t : Convexity.StdSimplex ℝ (Fin n) :=
        { weights := Finsupp.equivFunOnFinite.symm w
          nonneg := fun i => (hw i).1
          total := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            exact h1 }
      exact ⟨⟨n, Nat.lt_succ_of_le hle⟩, (t, r), Set.mem_univ _, hx⟩
    · rintro ⟨n, ⟨t, r⟩, -, rfl⟩
      exact (convex_convexHull ..).sum_mem (fun i _ => t.nonneg i) t.total_of_fintype
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self _))
  rw [hh]
  exact isCompact_iUnion fun _ => isCompact_univ.image (by unfold g; fun_prop)

end

open Micro Ultra RM MeasureTheory
open scoped ComplexConjugate Real

theorem contraction_of_gram {I J : Type} [Finite I] {X : MatOp I J}
    (h : MBd 1 1 (X ⊚ X†) 1) : MBd 1 1 X 1 := by
  rw [← X.dag_dag]
  refine MBd.dag_one (.of_test fun y hy by' => ?_)
  have f : FinSupp (X† y) := Set.toFinite _
  apply (f.fits 1).ball_iff.mpr
  have t := by'.pair_le_one (h.bd.ap by')
  rw [MatOp.mul_ap_finSupp hy] at t
  nth_rw 1 [← X.dag_dag] at t
  rw [← MatOp.pair_finSupp hy, (f.fits 1).pair_self, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at t
  nlinarith

theorem gram_get {I J : Type} [Fintype I] (X : MatOp I J) (q r : J) :
    (X ⊚ X†).get q r = ∑ i, X.get q i * conj (X.get r i) := by
  rw [MatOp.mul_get]
  nth_rw 1 [← X.dag_dag]
  rw [MatOp.dag_ap, ← (hasSum_pair (hasSum_fintype _).summable).tsum_eq, tsum_fintype]
  simp only [MatOp.col_apply, MatOp.dag_get, starRingEnd_self_apply]

namespace Ratchet

abbrev girdle (p : ℝ) := belt p 35
abbrev G (p : ℝ) : Op := veil 34 p ⊚ veil 34 p
abbrev slots (p : ℝ) := notes (girdle p)
def slotCount (p : ℝ) : ℕ := (slots p).ncard

structure Forged (p : ℝ) (c : Coil) : Prop where
  cov : c.mat ⊚ c.mat† = G p
  tone (i) : Tone (girdle p) (c.mat.col i)
  count : c.n ≤ 2 * slotCount p ^ 2 + 1

variable {p : ℝ}

theorem Forged.spans {c} (h : Forged p c) (hp : 0 < p) : c.Spans p where
  norm := contraction_of_gram (by
    rw [h.cov]
    simpa only [one_mul] using (veil_mbd (I := Unit) 34 p).mul (veil_mbd 34 p))
  support {q j} hn := belt_mono hp (by decide : 35 ≤ 38) ((h.tone j) hn)
  gram q hq := by
    rw [h.cov, G, veil_eq, MatOp.diag_mul_diag, MatOp.diag_col, Pi.mul_apply,
        shadeVal_one hp hq, one_mul, one_smul]

abbrev Chart (p : ℝ) := slots p × slots p → ℂ
def mold (p : ℝ) : Chart p := fun i => (G p).get i.1 i.2
def punch (p : ℝ) (u : Line) : Chart p := fun i => u i.1 * conj (u i.2)

local instance [BaseAPI] (p : ℝ) : Fintype (slots p) :=
  (finite_notes bddAbove_Icc).fintype

private theorem draw [BaseAPI] {α : Type} {f : α → Line} (hp : 0 < p)
    (hy : ∀ i, Tone (girdle p) (f i)) (y : α → S3) (ξ : α → V 3)
    (h : mold p ∈ convexHull ℝ (Set.range (fun i => punch p (f i)))) :
    ∃ c, Forged p c ∧ ∀ i, ∃ a r, |r| ≤ (1 : ℝ) ∧
      c.y i = y a ∧ c.ξ i = ξ a ∧ c.mat.col i = (r : ℂ) • f a := by
  obtain ⟨n, b, w, hn, hcount, hw, -, he⟩ := compress h
  let col := fun i => (√(w i) : ℂ) • f (b i)
  let c : Coil := ⟨n, hn, ⟨fun q i => col i q⟩, y ∘ b, ξ ∘ b⟩
  have hcol (i) : Tone (girdle p) (c.mat.col i) := (hy (b i)).smul _
  refine ⟨c, ⟨?_, hcol, ?_⟩, fun i => ⟨b i, √(w i), ?_, rfl, rfl, rfl⟩⟩
  · refine MatOp.ext fun q r => ?_
    by_cases hk : q ∈ slots p ∧ r ∈ slots p
    · rw [gram_get]
      refine Eq.trans ?_ (congrFun he (⟨q, hk.1⟩, ⟨r, hk.2⟩))
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change col i q * conj (col i r) = _
      rw [Pi.smul_apply, Complex.real_smul]
      have ht : (√(w i) : ℂ) ^ 2 = w i := by exact_mod_cast Real.sq_sqrt (hw i).1
      rw [← ht]
      simp only [col, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, punch]
      ring
    · refine Eq.trans (b := 0) (not_ne_iff.mp fun hn => ?_) (not_ne_iff.mp fun hn => ?_).symm
      · obtain ⟨j, hq, hr⟩ := nz_mul hn
        rw [MatOp.dag_get] at hr
        exact hk ⟨hcol j hq, hcol j (fun e => hr (by rw [← MatOp.col_apply, e, map_zero]))⟩
      · obtain ⟨_, hq, hr⟩ := nz_mul hn
        exact hk ⟨(deck_veil hp 34 hq).1, (deck_veil hp 34 hr).2⟩
  · refine hcount.trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin,
      slotCount, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, smul_eq_mul, sq, mul_comm]
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact (hw i).2

private theorem punch_sqrt (p : ℝ) {r : ℝ} (hr : 0 ≤ r) (u : Line) :
    punch p ((√r : ℂ) • u) = r • punch p u := by
  funext i
  rw [Pi.smul_apply, Complex.real_smul]
  simp only [punch, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]

/-! ## Initial step -/

def spark (p : ℝ) (x : S3) : Line :=
  fun q => conj (face x (veil 34 p (unit q)))

theorem spark_tone (hp : 0 < p) (x) : Tone (girdle p) (spark p x) := by
  refine Tone.of_eq_zero fun q h => ?_
  have hz : shadeVal 34 p q = 0 := not_ne_iff.mp fun hz => h (shadeVal_supp hp hz)
  rw [spark, MatOp.ap_unit, veil_eq, MatOp.diag_col, hz, zero_smul, map_zero, map_zero]

abbrev area := area3.real Set.univ

def Started (p : ℝ) (c : Coil) : Prop :=
  ∀ i, ∃ r : ℂ, ‖r‖ ≤ √area ∧ c.mat.col i = r • spark p (c.y i)

theorem start [BaseAPI] (hp : 0 < p) : ∃ c, Forged p c ∧ Started p c := by
  have hf (q : Note) := (veil_tone hp 34 (unit q)).fin bddAbove_Icc
  have hc : Continuous (fun x => punch p (spark p x)) :=
    continuous_pi fun _ => (continuous_face (hf _)).star.mul (continuous_face (hf _)).star.star
  have hi : Integrable (fun x => punch p (spark p x)) area3 :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : ∫ x, punch p (spark p x) ∂area3 = mold p := by
    funext i
    let L : Chart p →L[ℝ] ℂ := ContinuousLinearMap.proj i
    refine (L.integral_comp_comm hi).symm.trans ?_
    change (∫ x, spark p x i.1 * conj (spark p x i.2) ∂area3) = (G p).get i.1 i.2
    simp only [spark, starRingEnd_self_apply]
    rw [← face_pair ((hf _).fits 1) ((hf _).fits 1),
      MatOp.pair_finSupp (FinSupp.unit _), dag_veil, pair_unit_left, G,
      MatOp.mul_get, MatOp.ap_unit]
  let f := fun x => (√area : ℂ) • spark p x
  have ha : 0 < area := measureReal_univ_pos
  have hd : Continuous (fun x => punch p (f x)) := by
    simp only [f, punch_sqrt p ha.le]
    exact (continuous_const (y := area)).smul hc
  have avg : ⨍ x, punch p (f x) ∂area3 = mold p := by
    rw [average_eq]
    simp only [f, punch_sqrt p ha.le]
    rw [integral_smul, hm, inv_smul_smul₀ ha.ne']
  have hull : mold p ∈ convexHull ℝ (Set.range (fun x => punch p (f x))) := by
    rw [← avg]
    exact (convex_convexHull ..).average_mem (compact_hull hd).isClosed
      (.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self x))
      (hd.integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨c, hc, hs⟩ := draw hp (fun x => (spark_tone hp x).smul _) id (fun _ => 0) hull
  refine ⟨c, hc, fun i => ?_⟩
  obtain ⟨x, r, hr, hx, -, he⟩ := hs i
  refine ⟨(r : ℂ) * (√area : ℂ), ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hr
  · rw [he, hx, mul_smul]
    rfl

/-! ## Frequency bins -/

-- Just here use period with radius 1 (not the long period).

local instance : Period := ⟨1, le_rfl⟩

abbrev lap := Period.len

theorem lap_pos : 0 < lap := Period.len_pos

def bin (k : ℤ) : (ℝ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := tcoeff f k
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl

section

variable [TimeAPI] {f g : ℝ → ℂ}

private theorem int {f : ℝ → ℂ} (h : Continuous f) : Integrable f timeVol :=
  memLp_one_iff_integrable.mp (memLp_timeVol h)

theorem bin_parseval (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun k => conj (bin k f) * bin k g)
      (∫ t, conj (f t) * g t ∂timeVol) := by
  rw [← pair_tcoeff (memLp_timeVol hf) (memLp_timeVol hg)]
  exact Fits.hasSum_pair (by rw [inv_one]; exact fits_tcoeff (memLp_timeVol hf))
    (fits_tcoeff (memLp_timeVol hg))

private theorem bin_ibp_zero (hf : Continuous f)
    (hd : ∀ t, HasDerivAt g (f t) t) (ha : g 0 = 0) (hb : g lap = 0) (k : ℤ) :
    bin k (f - (Complex.I * k) • g) = 0 := by
  let d := f - (Complex.I * k) • g
  have hc : Continuous d := hf.sub (continuous_const.smul
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt))
  change tcoeff d k = 0
  have hp (t) : HasDerivAt (fun s => conj (tmode k s) * g s)
      (conj (tmode k t) * d t) t := by
    have hz : HasDerivAt (fun s => conj (tmode k s)) (conj _) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (tmode_deriv k t)
    convert! hz.mul (hd t) using 1
    have ht : tau k = -k := by change _ / (1 : ℝ) = _; rw [div_one]
    simp only [ht, Complex.ofReal_neg, Complex.ofReal_intCast, map_mul, map_neg,
      map_intCast, Complex.conj_I, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [tcoeff_apply (int hc), timeVol, ← intervalIntegral.integral_of_le lap_pos.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t)]
  · rw [ha, hb, mul_zero, mul_zero, sub_self]
  · exact (((contDiff_tmode k).continuous.star).mul hc).intervalIntegrable _ _

theorem bin_ibp (hf : Continuous f)
    (hd : ∀ t, HasDerivAt g (f t) t) (ha : g 0 = 0) (hb : g lap = 0) (k : ℤ) :
    bin k f = Complex.I * k * bin k g := by
  simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using bin_ibp_zero hf hd ha hb k

end

def stripe (k : ℤ) : (ℝ → Line) →ₗ[ℂ] Line where
  toFun f q := bin k (fun t => f t q)
  map_add' f g := funext fun q => (bin k).map_add (fun t => f t q) (fun t => g t q)
  map_smul' c f := funext fun q => (bin k).map_smul c (fun t => f t q)

theorem stripe_apply (k f q) : stripe k f q = bin k (fun t => f t q) := rfl

attribute [irreducible] stripe bin

theorem stripe_op (k f) {X : Op} (h : X.RowFin) :
    X (stripe k f) = stripe k (fun t => X (f t)) := by
  funext q
  rw [stripe_apply, ← X.dag_dag]
  simp only [MatOp.dag_ap, (h q).pair_eq_sum_left, stripe_apply]
  rw [show (fun t => ∑ i ∈ (h q).finset, conj (X†.col q i) * f t i) =
        ∑ i ∈ (h q).finset, conj (X†.col q i) • (fun t => f t i) from
          funext fun t => by rw [Finset.sum_apply]; rfl]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem stripe_tone (k) {f : ℝ → Line} {s} (h : ∀ t, Tone s (f t)) :
    Tone s (stripe k f) := by
  refine Tone.of_eq_zero fun q hq => ?_
  rw [stripe_apply, show (fun t => f t q) = 0 from funext fun t => (h t).eq_zero hq, map_zero]

theorem stripe_ball [TimeAPI] (k) {f : ℝ → Line} (hf : Continuous f)
    {A} (h : ∀ t ∈ Set.Icc (0 : ℝ) lap, Ball 1 (f t) A) :
    Ball 1 (stripe k f) (√lap * A) := by
  have hA := (h 0 ⟨le_rfl, lap_pos.le⟩).nonneg
  have hm : Ball (tspread 1) (timeCoeff f) (√lap * A) := by
    refine ball_timeCoeff (.cont hf) (a := fun _ => A) ?_ (integrable_const _) (by positivity) ?_
    · exact (ae_restrict_mem measurableSet_Ioc).mono
        (fun t ht => h t (Set.Ioc_subset_Icc_self ht))
    · rw [timeVol, setIntegral_const, Real.volume_real_Ioc_of_le lap_pos.le,
          sub_zero, smul_eq_mul, mul_pow, Real.sq_sqrt lap_pos.le]
  rw [tspread_one] at hm
  rw [show stripe k f = reindexOp (Prod.mk k) (timeCoeff f) from
    funext fun q => by rw [reindexOp_apply, timeCoeff_apply, stripe_apply, bin]; rfl]
  exact hm.reindex (f := Prod.mk k) (fun _ _ h => congrArg Prod.snd h)

def spooler (v : V 3) (b : ℝ → ℂ) (u : Line) (t : ℝ) :=
  b t • rightShift (S3.exp (t • v)) u

def reel (v : V 3) (k : ℤ) (b : ℝ → ℂ) (u : Line) :=
  stripe k (spooler v b u)

section

variable [TranslateAPI] {b b' : ℝ → ℂ}

theorem reel_tone {s u} (h : Tone s u) (v k b) : Tone s (reel v k b u) :=
  stripe_tone k (fun _ => (h.shell fun _ _ => rightShift_support _).smul _)

theorem continuous_spooler (hb : Continuous b) (v u) :
    Continuous (spooler v b u) :=
  hb.smul (continuous_pi fun q =>
    continuous_iff_continuousAt.mpr fun t => (deriv_rightShift_ap u v q t).continuousAt)

variable [TimeAPI]

theorem reel_ibp (hb : ∀ t, HasDerivAt b (b' t) t) (hc : Continuous b')
    (ha : b 0 = 0) (hl : b lap = 0) (v k u) :
    reel v k b' u + rightVel v (reel v k b u) =
    (Complex.I * k) • reel v k b u := by
  have cont : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  have he : (fun t => rightVel v (spooler v b u t)) = spooler v b (rightVel v u) := by
    funext t
    rw [spooler, spooler, map_smul, ← (rowFin_rightVel v).mul_ap, rightVel_flow,
        (rowFin_rightShift _).mul_ap]
  unfold reel
  rw [stripe_op _ _ (rowFin_rightVel _), he, ← map_add]
  funext q
  rw [stripe_apply, Pi.smul_apply, smul_eq_mul, stripe_apply]
  apply bin_ibp
  · exact (continuous_apply q).comp
      ((continuous_spooler hc ..).add (continuous_spooler cont ..))
  · intro t
    exact (hb t).mul (deriv_rightShift_ap u v q t)
  · rw [spooler, ha, zero_smul]
    rfl
  · rw [spooler, hl, zero_smul]
    rfl

end
open scoped ContDiff

def ribbon (t : ℝ) : ℂ :=
  Real.smoothTransition ((t - lap / 4) * (3 * lap / 4 - t))

theorem ribbon_diff : ContDiff ℝ ∞ ribbon :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)))

theorem ribbon_support (t) (h : ribbon t ≠ 0) :
    t ∈ Set.Icc (lap / 4) (3 * lap / 4) := by
  have hp := lap_pos
  have ht : 0 < (t - lap / 4) * (3 * lap / 4 - t) := by
    refine lt_of_not_ge fun hn => h ?_
    rw [ribbon, Real.smoothTransition.zero_of_nonpos hn, Complex.ofReal_zero]
  rcases mul_pos_iff.mp ht with h|h
  · exact ⟨(sub_pos.mp h.1).le, (sub_pos.mp h.2).le⟩
  · linarith [h.1, h.2]

def load := ∫ t, ‖ribbon t‖ ^ 2 ∂timeVol

theorem load_pos : 0 < load := by
  have hp := lap_pos
  rw [load, timeVol, ← intervalIntegral.integral_of_le hp.le]
  refine intervalIntegral.integral_pos hp
    (ribbon_diff.continuous.norm.pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨lap/2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [ribbon, Complex.norm_real]
  exact pow_pos (norm_pos_iff.mpr
    (Real.smoothTransition.pos_of_pos (mul_pos (by linarith) (by linarith))).ne') _

def tally (k : ℤ) : ℝ := 1 / (1 + |(k : ℝ)|)^2
def total := ∑' k, tally k

theorem tally_pos (k) : 0 < tally k := by unfold tally; positivity

private theorem tally_summable : Summable tally := by
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [tally, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast, and_self]
  refine summable_of_sum_range_le (c := 2) (fun _ => by positivity) fun n => ?_
  apply le_trans _ (sub_le_self ((2:ℝ) / (1 + ((0:ℕ):ℝ))) (show 0 ≤ (2:ℝ) / (1+n) by positivity) |>.trans
    (by norm_num))
  rw [← Finset.sum_range_sub' (fun i => (2:ℝ)/(1+(i:ℝ)))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg (i : ℝ)]

theorem total_pos : 0 < total :=
  tally_summable.tsum_pos (fun k => (tally_pos k).le) 0 (tally_pos _)

/-! ## One step -/

section

variable [TranslateAPI] [TimeAPI]

def localGram (p : ℝ) (v : V 3) (u : Line) : Chart p :=
  fun i => ∫ t, punch p (spooler v ribbon u t) i ∂timeVol

private theorem localGram_sum (p v u) :
    HasSum (fun k => punch p (reel v k ribbon u)) (localGram p v u) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [Finset.sum_apply]
  have hc (q) := (continuous_apply q).comp (continuous_spooler ribbon_diff.continuous v u)
  have h := bin_parseval (hc i.2) (hc i.1)
  simp_rw [mul_comm (conj _)] at h
  simp only [punch, reel, stripe_apply]
  exact h

omit [TimeAPI] in
private theorem rotated_cov {c} (h : Forged p c) (y : S3) (q r) :
    ∑ j, rightShift y (c.mat.col j) q * conj (rightShift y (c.mat.col j) r)
      = (G p).get q r := by
  have hf := rowFin_rightShift (I := Unit) y
  simp only [← MatOp.mul_get]
  rw [← gram_get, MatOp.dag_mul, hf.mul_assoc, ← hf.dag.mul_assoc, h.cov, ← hf.mul_assoc]
  have hg : rightShift y ⊚ G p = G p ⊚ rightShift y := by
    rw [G, ← hf.mul_assoc, veil_comm (fun _ _ => rightShift_support y), veil_eq]
    have hv := MatOp.RowFin.diag (shadeVal (I := Unit) 34 p)
    rw [hv.mul_assoc, hv.mul_assoc, ← veil_eq, veil_comm (fun _ _ => rightShift_support y)]
  rw [hg, hf.dag.mul_assoc, dag_rightShift, ← rightShift_mul, mul_inv_cancel, rightShift_one,
      MatOp.mul_one]

private theorem payout {c} (h : Forged p c) (v) :
    ∑ j, localGram p v (c.mat.col j) = load • mold p := by
  funext i
  rw [Finset.sum_apply, Pi.smul_apply, load, ← integral_smul_const]
  simp only [localGram]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    beta_reduce
    rw [mold, ← rotated_cov h (S3.exp (t • v)), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [punch, spooler, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [mul_mul_mul_comm, Complex.mul_conj', Complex.real_smul, Complex.ofReal_pow]
  · intro j _
    have hc (q) := (continuous_apply q).comp
      (continuous_spooler ribbon_diff.continuous v (c.mat.col j))
    exact int ((hc _).mul (hc _).star)

variable [BaseAPI]

def boost (c : Coil) : ℝ := √((c.n / load) * total)
def purse (c : Coil) (k : ℤ) := boost c * (1 + |(k : ℝ)|)

private theorem hatch_hull {c} (h : Forged p c) (v) :
    mold p ∈ convexHull ℝ (Set.range fun jk : Fin c.n × ℤ =>
      punch p ((purse c jk.2 : ℂ) • reel v jk.2 ribbon (c.mat.col jk.1))) := by
  have hn : (0 : ℝ) < c.n := by exact_mod_cast c.pos
  have ht := total_pos
  have hl := load_pos
  have e : mold p = ∑ j, (c.n : ℝ)⁻¹ • ((c.n / load) • localGram p v (c.mat.col j)) := by
    rw [← Finset.smul_sum, ← Finset.smul_sum, payout h, smul_smul (c.n / load),
        div_mul_cancel₀ _ hl.ne', inv_smul_smul₀ hn.ne']
  rw [e]
  refine (convex_convexHull ..).sum_mem (fun _ _ => inv_nonneg.mpr hn.le) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  · intro j _
    let f := fun k => punch p ((purse c k : ℂ) • reel v k ribbon (c.mat.col j))
    apply convexHull_mono (s := Set.range f) _ _
    · rintro _ ⟨k, rfl⟩; exact ⟨(j, k), rfl⟩
    · apply sum_convex (w := fun k => tally k / total)
      · rw [← div_self ht.ne']
        exact tally_summable.hasSum.div_const total
      · exact fun k => div_pos (tally_pos _) ht
      · refine ((localGram_sum ..).const_smul _).congr_fun fun k => ?_
        unfold f
        have ep : purse c k = √(purse c k ^ 2) :=
          (Real.sqrt_sq (by unfold purse boost; positivity)).symm
        rw [ep, punch_sqrt p (sq_nonneg _), smul_smul]
        congr 1
        rw [purse, mul_pow, boost, Real.sq_sqrt (by positivity), tally]
        field_simp

/-- Description of new columns. Change the label to include the
new component of left momentum. -/
def Hatched (c d : Coil) (w : ℝ) (i : Fin 3) : Prop :=
  ∀ j, ∃ j' k, ∃ (r : ℝ), |r| ≤ 1 ∧ d.y j = c.y j' ∧
    d.ξ j = Function.update (c.ξ j') i ((k : ℤ) / w : ℝ) ∧
    d.mat.col j = (r : ℂ) • (purse c k : ℂ) • reel (w • axis i) k ribbon (c.mat.col j')

theorem hatch (hp : 0 < p) {c} (h : Forged p c) (w i) :
    ∃ d, Forged p d ∧ Hatched c d w i := by
  obtain ⟨d, hd, hs⟩ := draw hp
    (fun jk : Fin c.n × ℤ => (reel_tone (h.tone jk.1) (w • axis i) jk.2 ribbon).smul
      (purse c jk.2)) (fun jk => c.y jk.1)
    (fun jk => Function.update (c.ξ jk.1) i (jk.2 / w : ℝ))
    (hatch_hull h (w • axis i))
  refine ⟨d, hd, fun j => ?_⟩
  obtain ⟨⟨j', k⟩, r, hr⟩ := hs j
  exact ⟨j', k, r, hr⟩

end

attribute [irreducible] reel

/-! ## Commuting the observables -/

open scoped Matrix

structure Swivel {ι : Type} [Fintype ι] (A : Op) (B : ι → Op)
    (f : ι → S3 → ℂ) : Prop where
  sparse : A.RowFin
  cm (j) : Cm S3 ∞ (f j)
  law (x : S3) :
    A ⊚ rightShift x = rightShift x ⊚ ∑ j, f j x⁻¹ • B j

theorem hod_swivel [TranslateAPI] [BaseAPI] (i) :
    ∃ f, Swivel (hod i) hod f := by
  let L : S3 → LFour := fun x => (dial i).comp (mulQL.flip x.1)
  refine ⟨fun j x => L x (Pi.single j 1), ⟨?_, fun j => ?_, fun x => ?_⟩⟩
  · rw [MatOp.RowFin, dag_hod]
    exact cf_hod _
  · let K := (Complex.ofRealCLM.comp (dial i)).comp (mulQL (Pi.single j 1))
    exact sph.cm_incl.postcomp K.contDiff
  · rw [← shade_op, tint, rightShift_sscalarOp (memLp_area3 (shade_cm _).continuous)]
    have e : (fun y => shade (L x⁻¹) (y * x)) = (fun y : S3 => (y.1 i : ℂ)) := by
      funext y
      unfold shade L
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, mulQL_apply]
      change ((y * x * x⁻¹).1 i : ℂ) = _
      rw [mul_inv_cancel_right]
    rw [e, hod]

theorem rod_swivel [TranslateAPI] (i) :
    ∃ f, Swivel (rod i) rod f := by
  refine ⟨fun j x => S3.rotate x j i, ⟨?_, fun j => ?_, fun x => ?_⟩⟩
  · rw [MatOp.RowFin, dag_rod]
    exact cf_rod _
  · exact (S3.cm_rotate.matrix_elem _ _).postcomp Complex.ofRealCLM.contDiff
  · rw [rod, ← rightVel_single, MatOp.smul_mul, rightVel_rightShift, rightVel_def,
        Matrix.mulVec_single_one, ← MatOp.mul_smul, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [rod, smul_comm]
    rfl

def gap (f : S3 → ℂ) (v : V 3) (w : ℝ) (t : ℝ) : ℂ :=
  (f (S3.exp (t • w • v))⁻¹ - f 1) / w

def setAt (A : Op) (c d : ℂ) := c • (A - d • 1)

section

variable [TranslateAPI] {ι : Type} [Fintype ι] {A : Op} {B : ι → Op} {f : ι → S3 → ℂ}

theorem Swivel.shift (h : Swivel A B f) (x u) :
    A (rightShift x u) =
      rightShift x (A u) + ∑ j, (f j x⁻¹ - f j 1) • rightShift x (B j u) := by
  have e : A = ∑ j, f j 1 • B j := by
    simpa only [rightShift_one, inv_one, MatOp.mul_one, MatOp.one_mul] using h.law 1
  rw [← h.sparse.mul_ap, h.law, (rowFin_rightShift _).mul_ap, e]
  simp only [MatOp.sum_ap, MatOp.smul_ap, map_sum, map_smul, sub_smul, Finset.sum_sub_distrib,
    add_sub_cancel]

theorem Swivel.reel_shift (h : Swivel A B f) {w : ℝ} (hw : w ≠ 0)
    {E : ℂ} (hE : E ≠ 0) (v k b u) (c d : ℂ) :
    setAt A c d (reel (w • v) k b u) =
      reel (w • v) k b (setAt A c d u) +
        (c * w / E) • ∑ j, reel (w • v) k (b * gap (f j) v w) (E • B j u) := by
  have hf : (setAt A c d).RowFin := (h.sparse.sub (.smul .one _)).smul _
  simp only [reel, stripe_op _ _ hf, ← map_sum, ← map_smul, ← map_add]
  refine congrArg _ (funext fun t => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, spooler, Pi.mul_apply, map_smul]
  simp only [setAt, MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap, map_smul, map_sub, h.shift]
  rw [add_sub_right_comm, smul_add, smul_add, add_right_inj]
  simp only [Finset.smul_sum, smul_smul, gap]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  congr 1
  field_simp

end

theorem new_moment [TimeAPI] [TranslateAPI] {b b' : ℝ → ℂ}
    (hb : ∀ t, HasDerivAt b (b' t) t) (hc : Continuous b') (ha : b 0 = 0) (hl : b lap = 0)
    {w : ℝ} (hw : w ≠ 0) (i y ξ k u) :
    tooth w y (Function.update ξ i ((k : ℤ) / w : ℝ)) (.inr i)
      (reel (w • axis i) k b u) =
      Complex.I • reel (w • axis i) k b' u := by
  have hv : rightVel (I := Unit) (w • axis i) = (w : ℂ) • rightGen i := by
    rw [← rightVel_single, rightVel_def, rightVel_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]
  have hm := reel_ibp hb hc ha hl (w • axis i) k u
  rw [hv, MatOp.smul_ap] at hm
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  rw [tooth, Function.update_self, rod, MatOp.smul_ap, MatOp.sub_ap, MatOp.smul_ap,
      MatOp.smul_ap, MatOp.one_ap, eq_sub_iff_add_eq.mpr hm]
  simp only [Complex.ofReal_div, Complex.ofReal_intCast, smul_sub, smul_smul]
  rw [mul_div_cancel₀ _ hw', ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      mul_neg, mul_comm Complex.I, neg_smul, neg_smul]
  abel

/-! ## Scalar amplitudes

A small algebra closed under differentiation on the lap.
In addition to smooth functions (of time and a parameter w),
it helps to take divided differences as generators. -/

inductive Wash : (ℝ → ℝ → ℂ) → Prop
  | smooth {b} (h : ContDiff ℝ ∞ (Function.uncurry b)) : Wash b
  | div {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) :
      Wash (fun w t => (f (w*t) - f 0) / w)
  | add {a b} (ha : Wash a) (hb : Wash b) : Wash (a + b)
  | mul {a b} (ha : Wash a) (hb : Wash b) : Wash (a * b)

variable {b : ℝ → ℝ → ℂ}

theorem Wash.der (h : Wash b) :
    ∃ c, Wash c ∧ ∀ w : ℝ, w ≠ 0 → ∀ t, HasDerivAt (b w) (c w t) t := by
  induction h with
  | @smooth b h =>
    refine ⟨fun w t => fderiv ℝ (Function.uncurry b) (w, t) (0, 1),
      .smooth ((h.fderiv_right (by simp)).clm_apply contDiff_const), fun w _ t => ?_⟩
    exact (h.differentiable (by simp) (w, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t w).prodMk (hasDerivAt_id' t))
  | @div f h =>
    have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_succ_iff_deriv.mp h).2.2
    refine ⟨fun w t => deriv f (w*t), .smooth (hd.comp (contDiff_fst.mul contDiff_snd)),
      fun w hw t => ?_⟩
    have g := (h.differentiable (by simp) (w*t)).hasDerivAt
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
    convert! ((g.scomp t ((hasDerivAt_id' t).const_mul w)).sub_const (f 0)).div_const
      (w : ℂ) using 1
    rw [mul_one, Complex.real_smul, mul_div_cancel_left₀ _ hw']
  | add _ _ ih ig =>
    obtain ⟨_, ha, da⟩ := ih
    obtain ⟨_, hb, db⟩ := ig
    exact ⟨_, ha.add hb, fun w hw t => (da w hw t).add (db w hw t)⟩
  | mul ha hb ih ig =>
    obtain ⟨_, h, da⟩ := ih
    obtain ⟨_, g, db⟩ := ig
    exact ⟨_, (h.mul hb).add (ha.mul g), fun w hw t => (da w hw t).mul (db w hw t)⟩

theorem Wash.cont (h : Wash b) {w} (hw : w ≠ 0) : Continuous (b w) :=
  let ⟨_, _, d⟩ := h.der
  continuous_iff_continuousAt.mpr (fun t => (d w hw t).continuousAt)

theorem Wash.extend (h : Wash b) :
    ∃ c : ℝ × ℝ → ℂ, Continuous c ∧ ∀ w : ℝ, w ≠ 0 → ∀ t, b w t = c (w, t) := by
  induction h with
  | smooth h => exact ⟨_, h.continuous, fun _ _ _ => rfl⟩
  | @div f h =>
    have hd : Continuous (dslope f 0) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases he : x = 0
      · subst x; exact continuousAt_dslope_same.mpr (h.differentiable (by simp) _)
      exact (continuousAt_dslope_of_ne he).mpr h.continuous.continuousAt
    refine ⟨fun x => x.2 • dslope f 0 (x.1*x.2),
      continuous_snd.smul (hd.comp (continuous_fst.mul continuous_snd)), fun w hw t => ?_⟩
    beta_reduce
    rw [← sub_smul_dslope, sub_zero, mul_smul, Complex.real_smul,
        mul_div_cancel_left₀ _ (by exact_mod_cast hw)]
  | add _ _ ih ig =>
    obtain ⟨_, ha, ea⟩ := ih
    obtain ⟨_, hb, eb⟩ := ig
    exact ⟨_, ha.add hb, fun w hw t => congrArg₂ (· + ·) (ea w hw t) (eb w hw t)⟩
  | mul _ _ ih ig =>
    obtain ⟨_, ha, ea⟩ := ih
    obtain ⟨_, hb, eb⟩ := ig
    exact ⟨_, ha.mul hb, fun w hw t => congrArg₂ (· * ·) (ea w hw t) (eb w hw t)⟩

theorem Wash.bound (h : Wash b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 lap, ‖b w t‖ ≤ C := by
  obtain ⟨c, hc, e⟩ := h.extend
  have hs : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 lap) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right .., fun w hw t ht => ?_⟩
  rw [e _ hw.1.ne' t]
  exact (hC _ ⟨⟨hw.1.le, hw.2⟩, ht⟩).trans (le_max_left ..)

theorem wash_gap {f} (h : Cm S3 ∞ f) (v) : Wash (gap f v) := by
  let g := fun t : ℝ => f (S3.exp (-(t • v)))
  have hg : ContDiff ℝ ∞ g :=
    (cm_flat_iff.mp (h.comp S3.cd_exp)).comp ((contDiff_id.smul contDiff_const).neg)
  convert! Wash.div hg using 1
  funext w t
  rw [gap]
  simp only [g, zero_smul, inv_one, S3.exp_zero, S3.exp_neg, smul_smul]
  rw [mul_comm]

/-- Also enforce vanishing near endpoints. -/
structure Flag (b : ℝ → ℝ → ℂ) : Prop where
  wash : Wash b
  support {w t} (hw : w ≠ 0) (ht : b w t ≠ 0) : t ∈ Set.Icc (lap/4) (3*lap/4)

theorem Flag.vanish (h : Flag b) {w} (hw : w ≠ 0) : b w 0 = 0 ∧ b w lap = 0 := by
  have hp := lap_pos
  constructor <;> by_contra hn
  · linarith [(h.support hw hn).1]
  · linarith [(h.support hw hn).2]

theorem Flag.mul (h : Flag b) {c} (hc : Wash c) : Flag (b*c) :=
  ⟨h.wash.mul hc, fun hw ht => h.support hw (left_ne_zero_of_mul ht)⟩

theorem Flag.der (h : Flag b) :
    ∃ c, Flag c ∧ ∀ w : ℝ, w ≠ 0 → ∀ t, HasDerivAt (b w) (c w t) t := by
  obtain ⟨c, hc, d⟩ := h.wash.der
  refine ⟨c, ⟨hc, ?_⟩, d⟩
  intro w t hw ht
  by_contra hg
  have he : b w =ᶠ[nhds t] (fun _ => 0) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, isClosed_Icc.isOpen_compl.mem_nhds hg,
       fun _ h₁ => not_ne_iff.mp fun h₂ => h₁ (h.support hw h₂)⟩
  exact ht ((d w hw t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq he))

theorem flag_ribbon : Flag (fun _ => ribbon) :=
  ⟨.smooth (ribbon_diff.comp contDiff_snd), fun _ => ribbon_support _⟩

end Ratchet

namespace Ratchet
open scoped Ultra.Auction

theorem slotCount_le {p : ℝ} (hp : 0 ≤ p) : (slotCount p : ℝ) ≤ (2 ^ 35 * p)^3 := by
  let n := ⌊(2 ^ 35 * p)⌋₊
  have hs (q : slots p) : q.1.1.1 < n :=
    (Nat.le_floor <| by rw [Nat.cast_succ]; exact q.2.2)
  let f (q : slots p) : Fin n × Fin n × Fin n :=
    (⟨_, hs q⟩,
     ⟨_, q.1.1.2.1.isLt.trans_le (hs q)⟩,
     ⟨_, q.1.1.2.2.isLt.trans_le (hs q)⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨i, j, k⟩, ⟨⟩⟩, _⟩ ⟨⟨⟨i', j', k'⟩, ⟨⟩⟩, _⟩ e
    have e₀ : i = i' := congrArg (fun z => z.1.val) e
    subst i'
    have e₁ : j = j' := Fin.ext (congrArg (fun z => z.2.1.val) e)
    have e₂ : k = k' := Fin.ext (congrArg (fun z => z.2.2.val) e)
    subst j' k'
    rfl
  have h : slotCount p ≤ n ^ 3 := by
    simpa [slotCount, Nat.card_coe_set_eq, ← mul_assoc, pow_succ] using
      Nat.card_le_card_of_injective f hf
  exact le_trans (by exact_mod_cast h : (slotCount p : ℝ) ≤ (n : ℝ)^3)
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _)

/-! ## Progressive moments -/

abbrev feel (w : ℝ) (y : S3) (j : Fin 4) := tooth w y 0 (.inl j)
def cheap (p : ℝ) (i : Fin 3) := (p : ℂ)⁻¹ • rod i

def tools (s : Set (Fin 3)) (p w : ℝ) (y : S3) (ξ : V 3) :
    Fin 4 ⊕ Fin 3 ⊕ s → Op
  | .inl j => feel w y j
  | .inr (.inl i) => cheap p i
  | .inr (.inr i) => tooth w y ξ (.inr i)

theorem tools_balanced [BaseAPI] [TranslateAPI] (s p w y ξ) :
    Balanced (tools s p w y ξ) := by
  rintro (j|i|i)
  · exact ⟨cf_tooth _ _ _ _, dag_tooth ..⟩
  · refine ⟨(cf_rod i).smul _, ?_⟩
    rw [tools, cheap, MatOp.dag_smul, dag_rod, map_inv₀, Complex.conj_ofReal]
  · exact ⟨cf_tooth _ _ _ _, dag_tooth ..⟩

theorem cheap_eq (p y i) {w : ℝ} (hw : w ≠ 0) :
    cheap p i = ((p : ℂ)⁻¹ / w) • tooth w y 0 (.inr i) := by
  rw [cheap, tooth, Pi.zero_apply, Complex.ofReal_zero, zero_smul, sub_zero, smul_smul,
    div_mul_cancel₀ _ (by exact_mod_cast hw)]

theorem face_spark [Period] (p y x) :
    conj (face x (spark p y)) = cloth y x (veil 34 p) := by
  rw [cloth_def, kernel, Matrix.of_apply, face_def, stoFn, Modes.fn_def]
  refine congrArg _ (congrArg (fun f => spaceWaves.fn₀ f x) (funext fun q => ?_))
  rw [pr_apply, spark, MatOp.ap_unit, face_def]
  rfl

theorem norm_face_peak [BaseAPI] {u : Line} (hu : FinSupp u) :
    ∃ x, wnorm 1 u ≤ √area * ‖face x u‖ := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_face hu).norm.continuousOn
  refine ⟨x, le_of_sq_le_sq ?_ (by positivity)⟩
  have hi := ((continuous_face hu).norm.pow 2).integrable_of_hasCompactSupport
    (μ := area3) (.of_compactSpace _)
  rw [face_parseval (hu.fits 1), mul_pow, Real.sq_sqrt measureReal_univ_pos.le,
      ← smul_eq_mul, ← integral_const]
  exact integral_mono hi (integrable_const _)
    (fun y => pow_le_pow_left₀ (norm_nonneg _) (hx trivial) _)

variable [Request] [Design] [Scene] {p R : Hy ℝ}

omit [Request] [Design] [Scene] in
theorem size (h : Taut p R) : Ev (rakeWidth p R ∈ Set.Ioc 0 1) := by
  obtain ⟨hp, hr, hR, -⟩ := h
  filter_upwards [hp, hr, hR] with _ hp hr hR
  have hp' := zero_lt_one.trans_le hp
  exact ⟨Real.sqrt_pos.mpr (div_pos hr hp'),
    Real.sqrt_le_one.mpr ((div_le_one hp').mpr (hR.trans hp))⟩

variable [BaseAPI] [TranslateAPI]
local notation "w" => rakeWidth p R

theorem felt [SpatAPI] (h : Taut p R) (y : Hy S3) :
    Wrapped faint (feel w y) (p^3) (spark p y) := by
  refine Wrapped.build (fun u => Ev (FinSupp u) ∧
      ∀ (n : ℕ) (x : Hy S3), ‖face x u‖ ≲[.base] p^3 / (1 + p * dist y x)^n) ?_ ?_
  · refine ⟨h.1.mono (fun hp =>
      (spark_tone (zero_lt_one.trans_le hp) y).fin bddAbove_Icc), fun n x => ?_⟩
    have hb := (pic_veil h.1 34 n).swift.bound y x
    simp only [one_mul] at hb
    refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) hb
    intro
    rw [← Complex.norm_conj, face_spark, cloth_def]
    exact Matrix.norm_entry_le_entrywise_sup_norm _
  · rintro u ⟨hf, hb⟩
    refine ⟨hf, RBall.iff.mpr ⟨hf.mono (fun h => h.fits _), ?_⟩,
      fun j => ⟨hf.mono (fun hf => (cf_tooth _ _ _ _).ap hf), fun n x => ?_⟩⟩
    · obtain ⟨x, hx⟩ := ev_exists.mp (hf.mono norm_face_peak)
      have g := hb 0 x
      simp only [pow_zero, div_one] at g
      refine .trans (.of_le (.of_forall (wnorm_nonneg ..)) hx) ?_
      ugrow [g]
    · have ht : Ev (‖face x (feel w y j u)‖ ≤
          |w|⁻¹ * (dist y x * ‖face x u‖)) := hf.mono fun hu => by
        rw [feel, tooth, MatOp.smul_ap, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap,
            map_smul, map_sub, map_smul, face_hod hu, smul_eq_mul, smul_eq_mul,
            ← sub_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
        gcongr
        rw [dist_comm, ← dist_eq_norm]
        exact dist_le_pi_dist x.1 y.1 j
      refine .trans (.of_le (.of_forall (norm_nonneg _)) ht) ?_
      have g := hb (n+1) x
      simp only [pow_succ] at g
      aprice [h, g, show Ev (0 ≤ dist y x) from .of_forall dist_nonneg]

theorem felt_cheap {A : Hy ℝ} {y : Hy S3} (h : Taut p R) (i) {u : Hy Line}
    (hu : Wrapped faint (feel w y) A u) (ht : Tuned p u) :
    Wrapped faint (feel w y) A (cheap p i u) := by
  intro n
  induction n generalizing u with
  | zero =>
    have hb : OBall faint 1 (rod i u) (p * A) :=
      RBall.iff.mpr ⟨hu.fin.mono (fun hf => ((cf_rod _).ap hf).fits _),
        by ugrow [ht.rod_cost i, hu.cost.norm]⟩
    simp only [cheap, MatOp.smul_ap]
    refine Wound.start (hu.fin.mono (fun hf => ((cf_rod _).ap hf).smul _))
      ((hb.smul .rfl).trans ?_)
    simp only [norm_inv, Complex.norm_real]
    aprice [h]
  | succ n ih =>
    refine .step (ih hu ht) (fun j => ?_)
    have hw := (size h).mono (fun h => h.1)
    have gw : w ≲[faint] 1 := by aprice [h]
    have el : Wound faint (feel w y) A n (ad (feel w y j) (cheap p i) u) := by
      have ec : ‖((p : ℂ)⁻¹ / w) * Complex.I‖ ≲[faint] 1 := by
        simp only [norm_mul, norm_div, norm_inv, Complex.norm_real, Complex.norm_I]
        aprice [h]
      refine (((hu n).shade_ap hw gw (fun j => hu.one j n)
        ((dial j).comp (twist i))).scale ec).congr (hw.mono fun hw => ?_)
      rw [cheap_eq _ y _ hw.ne', ad_scal, feel, pos_ad_l hw.ne', smul_smul, MatOp.smul_ap]
    refine (el.add (ih (hu.one j) (ht.tooth_ap ..))).congr (hu.fin.mono fun hf => ?_)
    rw [ad_ap _ _ hf, sub_add_cancel]

abbrev Port (s : Set (Fin 3)) (p R : Hy ℝ) (y : Hy S3) (ξ : Hy (V 3)) (u : Hy Line) :=
  Wrapped faint (tools s p (rakeWidth p R) y ξ) 1 u

structure Pass (s : Set (Fin 3)) (p R : Hy ℝ) (c : Hy Coil) : Prop where
  forged : Ev (Forged p c)
  port (j : [UIdx] → Fin c.n) : Port s p R (c.y j) (c.ξ j) (c.mat.col j)

theorem pass_of {s : Set (Fin 3)} {c : Hy Coil}
    (h : RakeScale p R) (hc : Ev (Forged p c))
    (g : ∀ j : ([UIdx] → Fin c.n), ∃ A : Hy ℝ, A ≲[coarse] 1 ∧
      Wrapped faint (tools s p w (c.y j) (c.ξ j)) A (c.mat.col j)) :
    Pass s p R c := by
  refine ⟨hc, fun j => ?_⟩
  obtain ⟨_, ha, hg⟩ := g j
  refine hg.upgrade (.of_forall (tools_balanced _ _ _ _ _))
    (.of_le (.of_forall (wnorm_nonneg ..)) ?_) ha
  filter_upwards [hc, h.p_pos] with _ hc hp
  have hn := (hc.spans hp).norm.col j
  simpa using hn.fits.ball_iff.mp hn

theorem pass_empty [SpatAPI] {c : Hy Coil} (h : RakeScale p R) (hc : Ev (Forged p c))
    (g : Ev (Started p c)) : Pass ∅ p R c := by
  refine pass_of h hc fun j => ⟨p^3, by ugrow [h.p_poly], ?_⟩
  refine Wrapped.build (fun u => Tuned p u ∧ Wrapped faint (feel w (c.y j)) (p^3) u)
    ⟨?_, ?_⟩ ?_
  · refine ⟨2 ^ 35 * p, ?_, by ugrow [], hc.mono fun hc =>
      (hc.tone j).mono Set.Icc_subset_Iic_self⟩
    exact (taut h).1.mono fun hp => one_le_mul_of_one_le_of_one_le (by norm_num) hp
  · obtain ⟨r, hr⟩ := ev_exists.mp (g.mono fun g => g j)
    have he := (ev_and.mp hr).1
    have hb : ‖r‖ ≲[faint] 1 :=
      .trans (.of_le (.of_forall (norm_nonneg _)) he) (by ugrow [])
    exact fun n => ((felt (taut h) (c.y j) n).scale hb).congr
      (hr.mono fun h => h.2.symm)
  · rintro u ⟨hu, g⟩
    refine ⟨g.fin, g.cost, ?_⟩
    rintro (i|i|i)
    · exact ⟨hu.tooth_ap .., g.one i⟩
    · refine ⟨?_, felt_cheap (taut h) _ g hu⟩
      simp only [tools, cheap, MatOp.smul_ap]
      obtain ⟨a, ha, hb, hv⟩ := hu
      exact ⟨a, ha, hb, hv.mono fun hv => (hv.rod_ap i).smul _⟩
    · exact i.property.elim

variable {s : Set (Fin 3)} {y : Hy S3} {ξ : Hy (V 3)}
variable {u : Hy Line}

omit [BaseAPI] [TranslateAPI] in
theorem port_cheap (hu : Port s p R y ξ u) (j : Fin 3) :
    Port s p R y ξ ((p : ℂ)⁻¹ • rod j u) := by
  simpa only [tools, cheap, MatOp.smul_ap] using hu.one (.inr (.inl j))

variable [TimeAPI]

theorem reel_moments (h : Taut p R) (i) (k : Hy ℤ)
    {b} (hb : Flag b) (hu : Port s p R y ξ u) :
    Port (insert i s) p R y (Function.update ξ i ((k : ℝ) / w))
      (reel (w • axis i) k (b w) u) := by
  have hw := size h
  intro n
  induction n generalizing u b with
  | zero =>
    have hf : Ev (FinSupp (reel (w • axis i) k (b w) u)) := by
      filter_upwards [hu.fin] with _ hf
      obtain ⟨_, ht⟩ := exists_tone hf
      exact (reel_tone ht _ _ _).fin bddAbove_Iic
    refine Wound.start hf (RBall.iff.mpr ⟨hf.mono fun h => h.fits _, ?_⟩)
    obtain ⟨C, hC, hbound⟩ := hb.wash.bound
    refine .trans (y := √lap * (C * (1 * wnorm 1 u)))
      (.of_le (.of_forall (wnorm_nonneg ..)) ?_) (by ugrow [hu.cost.norm])
    filter_upwards [hu.fin, hf, hw] with _ g f e
    apply (f.fits 1).ball_iff.mp
    rw [reel]
    apply stripe_ball k (continuous_spooler (hb.wash.cont e.1.ne') _ _)
    intro t ht
    exact ((((mbd_rightShift_one _).bd.ap ((g.fits 1).ball_iff.mpr le_rfl)).smul _).mono
      (mul_le_mul_of_nonneg_right (hbound _ e t ht)
        (mul_nonneg zero_le_one (wnorm_nonneg ..))))
  | succ n ih =>
    let T : Hy (Fin 4 ⊕ Fin 3 ⊕ (insert i s : Set _) → Op) :=
      tools (insert i s) p w y (Function.update ξ i ((k : ℝ) / w))
    have lift {ι : Type} [Fintype ι] {A B} (hs : ∃ f, Swivel (ι := ι) A B f)
        (c d E : Hy ℂ) (hE : Ev (E ≠ 0)) (hcost : ‖c * w / E‖ ≲[faint] 1)
        (hA : Port s p R y ξ (setAt A c d u))
        (hB : ∀ j, Port s p R y ξ (E • B j u)) :
        Wound faint T 1 n (setAt A c d (reel (w • axis i) k (b w) u)) := by
      obtain ⟨f, g⟩ := hs
      have m := Wound.sum Finset.univ (fun j _ =>
        ih (hb.mul (wash_gap (g.cm j) (axis i))) (hB j))
      refine ((ih hb hA).add (m.scale hcost)).congr ?_
      filter_upwards [hw, hE] with _ e gE
      exact (g.reel_shift e.1.ne' gE _ _ _ _ _ _).symm
    have hp : Ev ((p : ℂ)⁻¹ ≠ 0) := h.1.mono fun hp =>
      inv_ne_zero (by exact_mod_cast (zero_lt_one.trans_le hp).ne')
    refine .step (ih hb hu) ?_
    rintro (j|j|⟨j, hj⟩)
    · simp only [tools, feel, tooth]
      refine lift (hod_swivel j) _ _ 1 (.of_forall one_ne_zero)
        ?_ ?_ (fun l => ?_)
      · simp only [div_one, norm_mul, norm_inv, Complex.norm_real]
        aprice [h]
      · simpa only [tools, feel, tooth, setAt] using hu.one (.inl j)
      · simp only [one_smul]
        exact fun m => (hu m).coord (hw.mono fun e => e.1) (by aprice [h]) l
          (ξ := 0) (y := y) (hu.one (.inl l) m)
    · have eq : ∀ t : ℝ, cheap t j = setAt (rod j) (t : ℂ)⁻¹ 0 := by
        simp [cheap, setAt]
      simp only [tools, eq]
      refine lift (rod_swivel j) _ _ _ hp ?_ ?_ (port_cheap hu)
      · simp only [norm_div, norm_mul, norm_inv, Complex.norm_real]
        aprice [h]
      · simpa only [tools, eq] using hu.one (.inr (.inl j))
    · simp only [tools]
      by_cases e : j = i
      · subst j
        obtain ⟨d, hd, gd⟩ := hb.der
        refine ((ih hd hu).scale (c := Complex.I) (by ugrow [])).congr (hw.mono fun ew => ?_)
        have hne := ew.1.ne'
        exact (new_moment (gd _ hne) (hd.wash.cont hne) (hb.vanish hne).1
          (hb.vanish hne).2 hne ..).symm
      · simp only [tooth, Function.update_of_ne e]
        refine lift (rod_swivel j) _ _ _ hp ?_ ?_ (port_cheap hu)
        · simp only [norm_div, norm_mul, norm_inv, Complex.norm_real]
          aprice [h]
        · simpa only [tools, tooth, setAt] using
            hu.one (.inr (.inr ⟨j, hj.resolve_left e⟩))

omit [TimeAPI] [BaseAPI] [TranslateAPI] in
theorem indexed_weight (h : Taut p R) {i} (hi : i ∈ s) (k : Hy ℤ)
    (hk : Ev (ξ i = k / w)) (hu : Port s p R y ξ u) :
    Wrapped faint (tools s p w y ξ) p (((1 + |(k : ℝ)| : ℝ) : ℂ) • u) := by
  have lo : 1 ≲[faint] p := by aprice [h]
  have hw : ‖(w : ℂ) * p‖ ≲[faint] p := by
    simp only [norm_mul, Complex.norm_real]
    aprice [h]
  have g : Wrapped faint (tools s p w y ξ) p ((k : ℂ) • u) := by
    have ha := hu.one (.inr (.inr ⟨i, hi⟩))
    refine ((((port_cheap hu i).smul hw).trans (by ugrow [])).sub (ha.trans lo)).congr ?_
    filter_upwards [hk, h.1, size h] with _ e hp hw
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.1.ne'
    simp only [tools, tooth, e, MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap, Complex.ofReal_div,
      Complex.ofReal_intCast, smul_sub, smul_smul]
    rw [mul_inv_cancel_right₀ hp', mul_div_cancel₀ _ hw', sub_sub_cancel]
  rcases ev_or.mp (Ev.of_forall (le_total 0 (k : ℝ))) with e|e
  · refine ((hu.trans lo).add g).congr (e.mono fun e => ?_)
    rw [abs_of_nonneg e, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_intCast,
        add_smul, one_smul]
  · refine ((hu.trans lo).sub g).congr (e.mono fun e => ?_)
    rw [abs_of_nonpos e, ← sub_eq_add_neg, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_intCast, sub_smul, one_smul]

omit [TimeAPI] [BaseAPI] [TranslateAPI] in
theorem Pass.count (h : RakeScale p R) {c : Hy Coil} (g : Pass s p R c) :
    ↑c.n ≲[coarse] 1 := by
  refine .trans (y := (2 * ((2 ^ 35 * p)^3)^2 + 1))
    (.of_le (.of_forall (Nat.cast_nonneg _)) ?_) (by ugrow [h.p_poly])
  filter_upwards [h.p_pos, g.forged] with _ hp hf
  have hn : (c.n : ℝ) ≤ 2 * (slotCount p : ℝ)^2 + 1 := by exact_mod_cast hf.count
  exact hn.trans (by gcongr; exact slotCount_le hp.le)

end Ratchet

theorem Wound.change {ι : Type} {Θ Φ : Hy (ι → Op)} {u : Hy Line} {n b A}
    (h : Wound b Θ A n u) (e : Ev (Θ = Φ)) : Wound b Φ A n u := by
  induction n generalizing u with
  | zero => exact Wound.start h.fin h.cost
  | succ n ih => exact .step (ih h.drop) fun i =>
      (ih (h.one i)).congr (e.mono fun e => by rw [e])

theorem Wrapped.change {ι : Type} {Θ Φ : Hy (ι → Op)} {u : Hy Line} {b A}
    (h : Wrapped b Θ A u) (e : Ev (Θ = Φ)) : Wrapped b Φ A u :=
  fun n => (h n).change e

theorem Wrapped.subfamily {ι κ : Type} {Θ : Hy (ι → Op)} {Φ : Hy (κ → Op)}
    {u : Hy Line} {b A} (h : Wrapped b Θ A u)
    (e : ∀ j, ∃ i, Ev (Θ i = Φ j)) : Wrapped b Φ A u := by
  refine Wrapped.build _ h fun v g => ⟨g.fin, g.cost, fun j => ?_⟩
  obtain ⟨i, hij⟩ := e j
  exact (g.one i).congr (hij.mono fun h => by rw [h])

namespace Ratchet

variable [TimeAPI] [BaseAPI] [TranslateAPI]

section

variable [Request] [Design] [Scene] {p R : Hy ℝ}
local notation "w" => rakeWidth p R

theorem Pass.hatch {s} {c d : Hy Coil} {i} (g : Pass s p R c) (h : RakeScale p R)
    (hd : Ev (Forged p d)) (hs : Ev (Hatched c d w i)) : Pass (insert i s) p R d := by
  refine pass_of h hd fun j => ?_
  let : [UIdx] → Nonempty (Fin c.n) := ⟨⟨0, c.pos⟩⟩
  obtain ⟨m, hm⟩ := (ev_exists' (A := Fin c.n)).mp (hs.mono fun h => h j)
  obtain ⟨k, hk⟩ := ev_exists.mp hm
  obtain ⟨r, hr⟩ := ev_exists.mp hk
  have hb : ‖(r : ℂ) * boost c‖ ≲[coarse] 1 := by
    have e : |r| ≲[coarse] 1 := .of_le (.of_forall (abs_nonneg _)) (ev_and.mp hr).1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, boost]
    ugrow [e, g.count h]
  have a := reel_moments (taut h) i k flag_ribbon (g.port m)
  have u := indexed_weight (taut h) (Set.mem_insert i s) k
    (.of_forall (Function.update_self ..)) a
  refine ⟨‖(r : ℂ) * boost c‖ * p, by ugrow [hb, h.p_poly], ?_⟩
  refine ((u.smul (c := (r : ℂ) * boost c) .rfl).congr ?_).change ?_
  · filter_upwards [hr] with _ hr
    rw [hr.2.2.2, purse, Complex.ofReal_mul, ← mul_smul, ← mul_smul, mul_assoc]
  · exact hr.mono fun hr => by rw [hr.2.1, hr.2.2.1]

omit [TimeAPI] [TranslateAPI] [BaseAPI] in
theorem Pass.finish {c : Hy Coil} (g : Pass Set.univ p R c) (h : RakeScale p R) :
    Charged p R c where
  spans := (g.forged.and h.p_pos).mono fun a => a.1.spans a.2
  count := g.count h
  moments := by
    refine ⟨1, .rfl, fun l j => ?_⟩
    have h : Spool p R (c.y j) (c.ξ j) (c.mat.col j) := by
      refine (g.port j).subfamily ?_
      rintro (i|i)
      · exact ⟨.inl i, .of_forall (by intro; simp only [tools, feel, tooth, rakeTeeth])⟩
      · exact ⟨.inr (.inr ⟨i, trivial⟩), .of_forall rfl⟩
    simp only [comb_eq]
    exact (h.many _).cost.norm

end

variable [Request] [Design] [Scene] [SpatAPI]

theorem run {s : Set (Fin 3)} (hs : s.Finite) :
    ∃ f : ℝ → ℝ → Coil, ∀ p R : Hy ℝ, RakeScale p R → Pass s p R (f p R) := by
  have hn : Nonempty Coil :=
    let ⟨c, _⟩ := start (show (0 : ℝ) < 1 from zero_lt_one); ⟨c⟩
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    choose! f hf using fun p hp => start (p := p) hp
    refine ⟨fun p _ => f p, fun p R h =>
      pass_empty h (h.p_pos.mono fun hp => (hf p hp).1) (h.p_pos.mono fun hp => (hf p hp).2)⟩
  | @insert i s _ _ ih =>
    obtain ⟨f, hf⟩ := ih
    choose! d hd using fun p R hp (hg : Forged p (f p R)) =>
      hatch hp hg (rakeWidth p R) i
    refine ⟨d, fun p R h => ?_⟩
    have g := hf p R h
    have e := (h.p_pos.and g.forged).mono fun a => hd p R a.1 a.2
    exact g.hatch h (ev_and.mp e).1 (ev_and.mp e).2

theorem provider : CoilAPI where
  exists_family :=
    let ⟨f, hf⟩ := run (Set.finite_univ)
    ⟨f, fun p R h => (hf p R h).finish h⟩

end Ratchet
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Loom.Ratchet.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
