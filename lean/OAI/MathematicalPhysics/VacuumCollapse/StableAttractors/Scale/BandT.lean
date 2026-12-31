module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FirstHalfPacket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

-- internal

/-!
# Power-band localization on the torus

A packet `K.BandT a b f` is a regular family whose significant frequencies
(those sequences with nonnegligible coefficient after some scalar probe)
have `wt` between `K^a` and `K^b` up to subpower factors. Here values
live in a fixed real normed space (typically finite dimensional); the
probes are fixed real-linear maps to ℂ.

* Linear closure; derivatives; Bernstein and its converse.
* Scalar criterion; stability and reproduction by Fourier multipliers.
* Products: general output band `[0, max b b']`; high × low stays high.
* Restriction and spatial multipliers.

See `Sob.Fourier.RegT` for the underlying Fourier analysis.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ComplexConjugate

open scoped Dominance

open Torus

variable {K : Scale} {d : ℕ} {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f g : ℋ (X d → E)} {a b a' b' : ℝ}

-- begin internal

private lemma wt0 (k : ℋ (Z d)) : Ev (0 < wt k) := by evt []; positivity

private lemma wtLo (k : ℋ (Z d)) : K.Lo 0 (wt k) := by
  have : Ev (1 ≤ wt k) := by evt []; exact one_le_wt k
  dominance only [this]

private lemma range (hf : K.BandT a b f) (L : E →L[ℝ] ℂ) {k : ℋ (Z d)}
    (h : ¬ K.Negl (fc (L ∘ f) k)) :
    K.Lo a (wt k) ∧ K.Bd b (wt k) :=
  of_not_not fun hout => h (hf.tail L k hout)

-- end internal

theorem mono (hf : K.BandT a b f) (ha : a' ≤ a) (hb : b ≤ b') : K.BandT a' b' f := /-impl-/
  ⟨hf.reg, fun L k hout => hf.tail L k (fun h => hout ⟨h.1.mono ha, h.2.mono hb⟩)⟩

theorem max_zero (hf : K.BandT a b f) : K.BandT (max a 0) b f := /-impl-/ by
  refine ⟨hf.reg, fun L k hout => hf.tail L k (fun h => hout ⟨?_, h.2⟩)⟩
  dominance only [h.1, wtLo (K := K) k]

theorem inter (hf : K.BandT a b f) (hf' : K.BandT a' b' f) :
    K.BandT (max a a') (min b b') f := /-impl-/ by
  refine ⟨hf.reg, fun L k hout => ?_⟩
  by_contra h
  obtain ⟨hl, hr⟩ := range hf L h
  obtain ⟨hl', hr'⟩ := range hf' L h
  exact hout ⟨by dominance only [hl, hl'], by dominance only [hr, hr']⟩

theorem congr (hf : K.BandT a b f) (he : Ev (f = g)) : K.BandT a b g := /-impl-/ by
  refine ⟨hf.reg.congr he, fun L k hout => (hf.tail L k hout).congr ?_⟩
  evt [he]; rw [he]

-- begin internal

private lemma of_negl (hf : K.RegT f) (h : ∀ x : ℋ (X d), K.Negl (f x)) :
    K.BandT a b f := by
  refine ⟨hf, fun L k _ => (hf.clm L).negl_iff_fc.mp (fun x c => ?_) k⟩
  simpa using (K.const_bd L).clm_apply (h x c)

-- end internal

theorem zero : K.BandT a b (fun _ : X d => (0 : E)) := /-impl-/
  of_negl RegT.zero (fun _ => .zero)

theorem add (hf : K.BandT a b f) (hg : K.BandT a b g) :
    K.BandT a b (fun x => f x + g x) := /-impl-/ by
  refine ⟨hf.reg.add hg.reg, fun L k hout =>
    ((hf.tail L k hout).add (hg.tail L k hout)).congr ?_⟩
  evt [(hf.reg.clm L).int_fc, (hg.reg.clm L).int_fc] with h h'
  simp only [Function.comp_def, map_add, fc_add h h', Pi.add_apply]

theorem clm (hf : K.BandT a b f) (L : E →L[ℝ] F) :
    K.BandT a b (fun x => L (f x)) := /-impl-/
  ⟨hf.reg.clm L, fun c => hf.tail (c.comp L)⟩

theorem neg (hf : K.BandT a b f) : K.BandT a b (fun x => -f x) := /-impl-/
  hf.clm (-.id ℝ E)

theorem sub (hf : K.BandT a b f) (hg : K.BandT a b g) :
    K.BandT a b (fun x => f x - g x) := /-impl-/ by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem congr_negl (hf : K.BandT a b f) (hg : K.RegT g)
    (he : ∀ x : ℋ (X d), K.Negl (f x - g x)) : K.BandT a b g := /-impl-/ by
  simpa using hf.sub (of_negl (hf.reg.sub hg) he)

theorem pds (hf : K.BandT a b f) (v : List (Fin d)) : K.BandT a b (pds v f) := /-impl-/
  ⟨hf.reg.pds v, fun L _ h => hf.reg.negl_fc_clm_pds L (hf.tail L _ h) v⟩

theorem pd (hf : K.BandT a b f) (i : Fin d) : K.BandT a b (pd i f) := /-impl-/
  hf.pds [i]

theorem translate (hf : K.BandT a b f) (y : ℋ (X d)) :
    K.BandT a b (fun x => f (x+y)) := /-impl-/ by
  refine ⟨hf.reg.translate y, fun L k hout => fun r c hc => ?_⟩
  evt [(hf.reg.clm L).per, hf.tail L k hout r c hc] with hp hb
  simpa [Function.comp_def, fc_translate hp y, transD] using hb

/-- Even hyperfinite sums (moderate cardinality), with a varying index type. -/
theorem finsetSum' {ι : ℋ Type*} [∀ [Cur], Nonempty ι]
    {t : ℋ (Finset ι)} {f : ℋ (ι → X d → E)}
    (ht : K.Modt (Nat.cast (R := ℝ) t.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → K.BandT a b (f i)) :
    K.BandT a b (fun x => ∑ i ∈ t, f i x) := /-impl-/ by
  refine ⟨RegT.finsetSum' ht (fun i hi => (h i hi).reg), fun L k hout => ?_⟩
  simpa only [Function.comp_def, map_sum, Finset.sum_fn] using
    RegT.negl_fc_sum (f := fun i => L ∘ f i) (k := k) ht
      (fun i hi => (h i hi).reg.clm L) (fun i hi => (h i hi).tail L k hout)

theorem finsetSum {ι : Type*} {t : ℋ (Finset ι)} {f : ℋ (ι → X d → E)}
    (ht : K.Modt (Nat.cast (R := ℝ) t.card))
    (h : ∀ i : ℋ ι, Ev (i ∈ t) → K.BandT a b (f i)) :
    K.BandT a b (fun x => ∑ i ∈ t, f i x) := /-impl-/ by
  cases isEmpty_or_nonempty ι
  · exact zero.congr (by evt []; funext x; exact (Finset.sum_eq_zero (fun i => isEmptyElim i)).symm)
  · exact finsetSum' ht h

-- begin internal

private lemma finiteSum {ι : Type} {f : ℋ (ι → X d → E)} (s : Finset ι)
    (h : ∀ i, K.BandT a b (f i)) :
    K.BandT a b (fun x => ∑ i ∈ s, f i x) := by
  rw [← sum_fn₂]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

-- end internal

theorem pi_iff {ι : Type} [Fintype ι] {f : ℋ (X d → ι → E)} :
    K.BandT a b f ↔ ∀ i : ι, K.BandT a b (fun x => f x i) := /-impl-/ by
  refine ⟨fun hf i => hf.clm (ContinuousLinearMap.proj i), fun h => ?_⟩
  classical
  let S := ContinuousLinearMap.single ℝ (fun _ : ι => E)
  apply (finiteSum Finset.univ (fun i => (h i).clm (S i))).congr
  evt []; funext x; exact Finset.univ_sum_single _

theorem of_scalar [FiniteDimensional ℝ E]
    (h : ∀ L : E →L[ℝ] ℂ, K.BandT a b (fun x => L (f x))) : K.BandT a b f := /-impl-/
  ⟨RegT.of_scalar (fun L => (h L).reg), fun L => (h L).tail (.id ℝ _)⟩

/-! ## Bernstein -/

/-- Isotropic symbolic bounds place the field in a packet. -/
theorem of_sym (hp : Ev (Per f)) (c : ℝ) (hb : 0 ≤ b)
    (h : ∀ x : ℋ (X d), K.g.Sym ⊤ f x (fun _ => K.val ^ b) (K.val ^ c)) :
    K.BandT 0 b f := /-impl-/ by
  have r := RegT.of_sym hp c b h
  refine ⟨r, fun L k hout => ?_⟩
  have hs := ((RegT.sym_caps_iff (r.clm L).per (fun _ => b) c).mp fun x => (h x).clm L).2.2
  exact of_not_not fun hn => hout ⟨wtLo _, bd_wt_iff.mpr
    ⟨hb, bd_iff_dom.mpr (.pi fun i => (hs k hn i).dom)⟩⟩

theorem const {z : ℋ E} (h : K.Modt z) : K.BandT 0 0 (fun _ : X d => z) := /-impl-/ by
  obtain ⟨c, h⟩ := h
  exact of_sym (.all (per_const _)) c le_rfl (fun _ => .const h.dom)

/-- In finite dimension, a packet and value bound give symbolic bounds,
with cost given by the upper edge. -/
theorem sym [FiniteDimensional ℝ E] (hf : K.BandT a b f)
    {c : ℝ} (h : ∀ x : ℋ (X d), K.Bd c (f x)) (x : ℋ (X d)) :
    K.g.Sym ⊤ f x (fun _ => K.val ^ b) (K.val ^ c) := /-impl-/ by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  refine .of_coord fun j => ?_
  let L : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (Axes.coord j)
  refine ((hf.reg.clm L).sym_caps (fun y => RegT.bd_scalar_iff.mp (h y) L)
    (fun _ => b) ?_ x).clm Complex.reCLM
  intro k hn i
  have hl := (bd_wt_iff.mp (range hf L hn).2).2
  exact bd_iff_dom.mpr (hl.dom.clm (ContinuousLinearMap.proj i))

theorem negl_of_lt [FiniteDimensional ℝ E] (hf : K.BandT a b f)
    (h : b < a) (x : ℋ (X d)) : K.Negl (f x) := /-impl-/ by
  refine hf.reg.negl_iff.mpr (fun L k => hf.tail L k ?_) x
  rintro ⟨hl, hr⟩
  dominance only [hl, hr, h]

/-! ## Scalar fields -/

section Scalar
variable {f g : ℋ (X d → ℂ)}

theorem freq (hf : K.BandT a b f) {k : ℋ (Z d)} (hn : ¬ K.Negl (fc f k)) :
    K.Lo a (wt k) ∧ K.Bd b (wt k) := /-impl-/
  range hf (.id ℝ ℂ) hn

-- begin internal

private lemma split (L : ℂ →L[ℝ] ℂ) : ∃ u v : ℂ, ∀ z, L z = u*z + v*conj z := by
  refine ⟨(L 1 - Complex.I * L Complex.I)/2, (L 1 + Complex.I * L Complex.I)/2, fun z => ?_⟩
  have e : z.re • (1:ℂ) + z.im • Complex.I = z := by simp [Complex.real_smul]
  rw [← e, map_add, map_smul, map_smul]
  simp only [Complex.real_smul, mul_one, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (z.im : ℂ) * L Complex.I * Complex.I_sq

-- end internal

/-- For complex fields it suffices to test Fourier coefficients of
the field itself (the band is reflection invariant). -/
theorem of_freq (hf : K.RegT f)
    (h : ∀ k : ℋ (Z d), ¬ K.Negl (fc f k) → K.Lo a (wt k) ∧ K.Bd b (wt k)) :
    K.BandT a b f := /-impl-/ by
  refine ⟨hf, fun L k hout => ?_⟩
  have h1 : K.Negl (fc f k) := of_not_not fun hn => hout (h k hn)
  have h2 : K.Negl (fc f (-k)) := of_not_not fun hn => hout (by simpa [wt_neg] using h (-k) hn)
  have h3 : K.Negl (conj (fc f (-k))) := by
    intro a b hb
    simpa using h2 a b hb
  obtain ⟨u, v, e⟩ := split L
  have : K.Negl (u * fc f k + v * conj (fc f (-k))) := by dominance only [h1, h3]
  apply this.congr
  evt [hf.int_fc] with hi
  have hi' : Integrable (fun x => conj (f x)) (μ d) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hi
  simp only [Function.comp_def, e, fc_add (hi.const_mul u) (hi'.const_mul v),
    fc_const_mul, fc_conj, Pi.add_apply, Pi.smul_apply, conjD, smul_eq_mul]

theorem multiplier (hf : K.BandT a b f) (m : ℋ (D d)) (s : ℝ)
    (hm : ∀ k : ℋ (Z d), K.Modt (‖m k‖ / wt k ^ s)) :
    K.BandT a b (syn (m * fc f)) := /-impl-/ by
  obtain ⟨r, e⟩ := hf.reg.multiplier m s hm
  exact of_freq r fun _ hn => hf.freq (hf.reg.multiplier_freq (e.mono And.right) ⟨s, hm⟩ hn).1

/-- Reproduction modulo negligible by polynomially bounded multipliers
that approximate 1 with negligible error through the band. -/
theorem reproduce (hf : K.BandT a b f) (m : ℋ (D d)) (s : ℝ)
    (hm : ∀ k : ℋ (Z d), K.Modt (‖m k‖ / wt k ^ s))
    (he : ∀ k : ℋ (Z d), K.Lo a (wt k) → K.Bd b (wt k) → K.Negl (m k - 1))
    (x : ℋ (X d)) :
    K.Negl (syn (m * fc f) x - f x) := /-impl-/ by
  obtain ⟨r, e⟩ := hf.reg.multiplier m s hm
  exact hf.reg.multiplier_id r (e.mono And.right) ⟨s, hm⟩
    (fun k h => he k (hf.freq h).1 (hf.freq h).2) x

theorem partial_sum (hf : K.BandT a b f) {t : ℋ (Finset (Z d))}
    (ht : ∀ k : ℋ (Z d), K.Lo a (wt k) → K.Bd b (wt k) → Ev (k ∈ t))
    (x : ℋ (X d)) :
    K.Negl ((∑ k ∈ t, wave (lat k) x * fc f k) - f x) := /-impl-/ by
  let m : ℋ (D d) := fun k => if k ∈ t then 1 else 0
  apply (hf.reproduce m 0 ?_ ?_ x).congr
  · evt []; congr 1
    unfold syn
    rw [tsum_eq_sum (s := t)]
    · exact Finset.sum_congr rfl fun k hk => by simp [m, hk]
    · intro k hk; simp [m, hk]
  · intro k
    have H : Ev (‖m k‖ ≤ 1) := by evt []; unfold m; split <;> simp
    simp only [Real.rpow_zero, div_one]
    dominance only [H]
  · intro k hl hr
    exact Negl.zero.congr (by evt [ht k hl hr] with hk; simp [m, hk])

theorem mul (hf : K.BandT a b f) (hg : K.BandT a' b' g) :
    K.BandT 0 (max b b') (fun x => f x * g x) := /-impl-/ by
  apply of_freq (hf.reg.bilin hg.reg (ContinuousLinearMap.mul ℝ ℂ))
  intro k hn
  obtain ⟨l, hl, hl'⟩ := hf.reg.product_frequency hg.reg hn
  refine ⟨wtLo _, ?_⟩
  have h : Ev (wt k ≤ wt l + wt (k-l)) := by evt []; simpa using wt_add l (k-l)
  dominance only [wt0 k, h, (hf.freq hl).2, (hg.freq hl').2]

/-- High × low. -/
theorem mul_low (hf : K.BandT a b f) (hg : K.BandT a' b' g) (h : b' < a) :
    K.BandT a b (fun x => f x * g x) := /-impl-/ by
  apply of_freq (hf.mul hg).reg
  intro k hn
  obtain ⟨l, hl, hl'⟩ := hf.reg.product_frequency hg.reg hn
  have he : Ev (wt l ≤ wt k + wt (k-l)) := by evt []; simpa using wt_sub k (k-l)
  obtain ⟨hlo, hhi⟩ := hf.freq hl
  constructor
  · dominance only [wt0 l, he, hlo, h, (hg.freq hl').2]
  · dominance only [hlo, hhi, h, ((hf.mul hg).freq hn).2]

end Scalar

/-! ## Vector-valued action and products -/

-- begin internal

private lemma times_const {u : ℋ (X d → ℂ)} (hu : K.BandT a b u) {z : ℋ ℂ} (hz : K.Modt z) :
    K.BandT a b (fun x => u x * z) := by
  apply of_freq (hu.mul (const hz)).reg
  intro k hn
  refine hu.freq fun h => hn ((hz.mul_negl h).congr ?_)
  evt []
  simp_rw [mul_comm _ z, fc_const_mul]
  rfl

/-- Test action by a matrix field: after checking regularity, it suffices
to show multiplication by each scalar entry maps one scalar band to the other. -/
private lemma action [FiniteDimensional ℝ E] (hf : K.BandT a b f) (M : ℋ (X d → E →L[ℝ] F))
    (hr : K.RegT (fun x => M x (f x))) {s t : ℝ}
    (hm : ∀ (v : E) (L : F →L[ℝ] ℂ) {u : ℋ (X d → ℂ)}, K.BandT a b u →
      K.BandT s t (fun x => u x * L (M x v))) :
    K.BandT s t (fun x => M x (f x)) := by
  refine ⟨hr, fun L => ?_⟩
  suffices hb : K.BandT s t (fun x => L (M x (f x))) from hb.tail (.id ℝ _)
  let B := Module.finBasis ℝ E
  apply (finiteSum Finset.univ (fun i => hm (B i) L
    ((hf.clm (B.coord i).toContinuousLinearMap).clm Complex.ofRealCLM))).congr
  evt []
  funext x
  conv_rhs => rw [← B.sum_repr (f x)]
  simp only [map_sum, map_smul, Complex.real_smul]
  rfl

-- end internal

theorem clm_modt [FiniteDimensional ℝ E] (hf : K.BandT a b f)
    {L : ℋ (E →L[ℝ] F)} (h : K.Modt L) : K.BandT a b (fun x => L (f x)) := /-impl-/ by
  apply action hf (fun _ => L) (hf.reg.clm_modt h)
  intro v M u hu
  obtain ⟨_, h⟩ := h
  exact times_const hu ((K.const_bd M).clm_apply (h.clm_apply (K.const_bd v))).modt

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {g : ℋ (X d → F)}

-- begin internal

private lemma bilinear (hf : K.BandT a b f) (hg : K.BandT a' b' g)
    {L : ℋ (E →L[ℝ] F →L[ℝ] H)} (h : K.Modt L) {s t : ℝ}
    (hmul : ∀ {u v : ℋ (X d → ℂ)}, K.BandT a b u → K.BandT a' b' v →
      K.BandT s t (fun x => u x * v x)) :
    K.BandT s t (fun x => L (f x) (g x)) := by
  apply action hf (fun x => L.flip (g x)) (hf.reg.bilin_modt hg.reg h)
  intro v M u hu
  obtain ⟨_, h⟩ := h
  exact hmul hu ((hg.clm_modt (h.clm_apply (K.const_bd v)).modt).clm M)

-- end internal

theorem bilin_modt (hf : K.BandT a b f) (hg : K.BandT a' b' g)
    {L : ℋ (E →L[ℝ] F →L[ℝ] H)} (h : K.Modt L) :
    K.BandT 0 (max b b') (fun x => L (f x) (g x)) := /-impl-/
  bilinear hf hg h fun hu hv => hu.mul hv

theorem bilin (hf : K.BandT a b f) (hg : K.BandT a' b' g)
    (L : E →L[ℝ] F →L[ℝ] H) :
    K.BandT 0 (max b b') (fun x => L (f x) (g x)) := /-impl-/
  hf.bilin_modt hg (K.const_bd _).modt

theorem bilin_low_modt (hf : K.BandT a b f) (hg : K.BandT a' b' g) (hl : b' < a)
    {L : ℋ (E →L[ℝ] F →L[ℝ] H)} (h : K.Modt L) :
    K.BandT a b (fun x => L (f x) (g x)) := /-impl-/
  bilinear hf hg h fun hu hv => hu.mul_low hv hl

theorem bilin_low (hf : K.BandT a b f) (hg : K.BandT a' b' g) (hl : b' < a)
    (L : E →L[ℝ] F →L[ℝ] H) :
    K.BandT a b (fun x => L (f x) (g x)) := /-impl-/
  hf.bilin_low_modt hg hl (K.const_bd _).modt

/-! ## Spatial operations -/

/-- At fixed (even varying) time, the upper band edge still applies. -/
theorem slice {f : ℋ (X (d+1) → E)} (hf : K.BandT a b f) (t : ℋ ℝ) :
    K.BandT 0 b (fun y => f (X.cons t y)) := /-impl-/ by
  have hp := hf.reg.per.mono fun h => h.xslice t
  obtain ⟨c, hc⟩ := hf.reg.exists_bd_values
  have hs (y : ℋ (X d)) := (hf.sym hc (X.cons t y)).xslice
  rcases le_or_gt 0 b with hb | hb
  · exact of_sym hp c hb hs
  · exact of_negl (RegT.of_sym hp c b hs)
      (fun y => hf.max_zero.negl_of_lt (lt_max_of_lt_right hb) _)

/-- Spatial multiplier, preserving the spacetime band. -/
theorem spatial {f : ℋ (X (d+1) → ℂ)} (hf : K.BandT a b f)
    (s : ℋ (Finset (Z d))) (m : ℋ (Z d → ℂ))
    (hm : ∀ j : ℋ (Z d), Ev (j ∈ s) → K.Modt (m j)) :
    K.BandT a b (fun x : X (d+1) => ∑ j ∈ s,
      wave (lat j) (X.tail x) * m j * fc (fun y => f (X.cons (x 0) y)) j) := /-impl-/ by
  -- This is also a spacetime multiplier.
  let M : ℋ (D (d+1)) := fun k => if Fin.tail k ∈ s then m (Fin.tail k) else 0
  have hM (k : ℋ (Z (d+1))) : K.Modt (‖M k‖ / wt k ^ (0 : ℝ)) := by
    simp only [Real.rpow_zero, div_one]
    apply Modt.norm
    by_cases hk : Ev (Fin.tail k ∈ s)
    · exact (hm _ hk).congr (by evt [hk]; simp [M, hk])
    · exact Negl.zero.modt.congr (by evt [Ev.not_iff.mpr hk] with hk; simp [M, hk])
  apply (hf.multiplier M 0 hM).congr
  evt [hf.reg.syn_fc] with h
  exact (fc_spatial h s m).1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT
