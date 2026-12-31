module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rem
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.TimeAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import Mathlib.Analysis.Calculus.SmoothSeries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcArchBack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Accelerate FastAdditive

/-!
# Composition on a path

Both product and requantization are special cases of `mix`, a product formula with a
specific pair of shifts in the spatial Fourier series. We interpolate the shifts from
zero to full by a scalar r. Differentiating in r produces the familiar derivative pairs
with an order gain. First part justifies:

* absolute convergence, crude estimate losing a fixed order;
* differentiation identities in the path parameter and phase space;
* continuity with extra parameters.

Then, in the second half, we bootstrap sharp orders, prove the expansion and the symbol
estimates, and include time dependence. Main results: `Shift.rem_S`, `Shift.rem_TS`.
See `Compose` for the API built from these.

A key ingredient (`Fiber.hat_shift`) is a flexible decay estimate for a single spatial
Fourier mode k of the symbol at a frequency ξ. If the mode is small compared to L(ξ),
shifting ξ by order of the mode costs nothing in L-powers. Otherwise the mode decays
faster than any power (see `rapid`) since spatial derivatives cost a strictly sublinear
power of L; this decay can pay for any changes in L from shifting ξ.
-/

section

open Torus Gauge RuleAux
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

section
open scoped Dominance

/-! ## Comparing shifted frequencies -/

variable {P : Plan d} {G : Gauge} {ξ η : ℋ (X d)}

/-- A single exponent < 1 paying for all spatial derivatives. -/
def dmax (P : Plan d) : ℝ := max 0 (1 - P.gain)

lemma dmax_nn (P : Plan d) : 0 ≤ dmax P := le_max_left ..
lemma dmax_lt (P : Plan d) : dmax P < 1 :=
  max_lt zero_lt_one (sub_lt_self _ P.gain_pos)
lemma delta_le (P : Plan d) (i : Fin d) : P.δ i ≤ dmax P := by
  unfold dmax
  exact le_max_of_le_right (by linarith [P.rho_le i, P.gain_le i])

variable {k : ℋ (Z d)}

private lemma wt_lower (k : ℋ (Z d)) : Ev (1 ≤ wt k) := Ev.all (one_le_br _)

-- Near shift: no cost in any power.

private lemma near_shift (hs : ¬ P.g.Dom (P.L ξ) (wt k)) (h : P.g.Dom (η - ξ) (wt k)) (p : ℝ) :
    P.g.Dom (P.L ξ ^ p) (P.L η ^ p) := by
  have h₀ : P.g.Dom (wt k) (P.L ξ) := (Dom.total _ _).resolve_left hs
  have h' : P.g.Dom (ξ - η) (wt k) := h.neg.congr (Ev.all (neg_sub ..))
  exact Dom.rpow_comparable ((dom_L_or P h').resolve_right hs)
    (dom_L_triangle Dom.refl (h.trans h₀))
    (Ev.all (brR_nonneg ..)) (Ev.all (brR_nonneg ..)) p

-- Far shift: any power costs at most polynomial in k.

private lemma far_shift (hs : P.g.Dom (P.L ξ) (wt k)) (h : P.g.Dom (η - ξ) (wt k)) (p : ℝ) :
    P.g.Dom (wt k ^ (-|p|)) (P.L η ^ p) := by
  dominance only [dom_L_triangle hs h, P.one_le_L η, wt_lower k, neg_le_abs p, abs_nonneg p]

/-! ## Fourier estimate -/

/-- Symbol bounds at a single frequency. -/
structure Fiber (P : Plan d) (m : ℝ) (s : ℋ ℝ) (a : ℋ (Symb d)) (ξ : ℋ (X d)) : Prop where
  per : Ev (Per (fun x => a (x, ξ)))
  jet (x : ℋ (X d)) : P.g.Sym ⊤ a (x, ξ) (P.cap ξ) (s * P.L ξ ^ m)

variable {m n : ℝ} {s t : ℋ ℝ} {a b : ℋ (Symb d)}

lemma fiber (ha : P.S m s a) (ξ : ℋ (X d)) : Fiber P m s a ξ :=
  ⟨ha.per.mono (fun h => h ξ), fun x => ha.jet (x, ξ)⟩

namespace Fiber

lemma slice (ha : Fiber P m s a ξ) (x : ℋ (X d)) :
    P.g.Sym ⊤ (fun y => a (y, ξ)) x (fun _ => P.L ξ ^ dmax P) (s * P.L ξ ^ m) := by
  have h : P.g.Sym ⊤ a (x, ξ)
      (Sum.elim (fun _ => P.L ξ ^ dmax P) (P.cap ξ ∘ Sum.inr)) (s * P.L ξ ^ m) := by
    refine (ha.jet x).cost ?_
    rintro (i|i)
    · exact dom_pow_mono (P.one_le_L _) (delta_le P i)
    · exact Dom.refl
  exact h.curryLeft (fun _ _ => trivial)

lemma decay (ha : Fiber P m s a ξ) (k : ℋ (Z d)) (n : ℕ) :
    P.g.Dom (hat a ξ k) (s * P.L ξ ^ (m + n * dmax P) * (wt k ^ n)⁻¹) := by
  refine (dom_fc_decay (fun _ => P.L ξ ^ dmax P) ((P.L_pos ξ).mono fun h _ => by positivity)
    ha.per ha.slice k n).trans ?_
  have h : Ev (wt k ≤ P.L ξ ^ dmax P * br (lat k / (fun _ => P.L ξ ^ dmax P))) := by
    evt [P.one_le_L ξ] with h
    have h₁ := Real.one_le_rpow h (dmax_nn P)
    have h₀ := zero_lt_one.trans_le h₁
    have hw := brR_mono (show |(1 : ℝ)| ≤ |P.L ξ ^ dmax P| by simpa [abs_of_pos h₀]) (lat k)
    have e : (P.L ξ ^ dmax P)⁻¹ • lat k = lat k / (fun _ => P.L ξ ^ dmax P) := by
      ext
      simp [div_eq_inv_mul]
    rw [brR_of_div h₀, e] at hw
    exact hw
  dominance +defeq only [h, P.L_pos ξ, wt_lower k]

lemma hat_bound (ha : Fiber P m s a ξ) (k : ℋ (Z d)) :
    P.g.Dom (hat a ξ k) (s * P.L ξ ^ m) := by
  simpa using ha.decay k 0

private lemma rapid (ha : Fiber P m s a ξ) (hs : P.g.Dom (P.L ξ) (wt k)) (r : ℝ) :
    P.g.Dom (hat a ξ k) (s * wt k ^ (-r)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((r + |m|) / (1 - dmax P))
  rw [div_lt_iff₀ (sub_pos.mpr (dmax_lt P))] at hn
  refine (ha.decay k n).trans ?_
  dominance only [hs, hn, le_abs_self m, abs_nonneg m, dmax_nn P, P.one_le_L ξ, wt_lower k]

/-- Spend spatial Fourier decay on off-diagonal decay and frequency shifts. -/
lemma hat_shift (ha : Fiber P m s a ξ) {θ : ℋ (X d)}
    (hη : P.g.Dom (η - ξ) (wt k)) (hθ : P.g.Dom (θ - ξ) (wt k))
    {p q N : ℝ} (hN : 0 ≤ N) (hpq : p + q = m + N) :
    P.g.Dom (hat a ξ k) (s * P.L η ^ p * P.L θ ^ q * wt k ^ (-N)) := by
  by_cases hs : P.g.Dom (P.L ξ) (wt k)
  · refine (ha.rapid hs (|p| + |q| + N)).trans ?_
    dominance only [far_shift hs hη p, far_shift hs hθ q,
      wt_lower k, P.L_pos η, P.L_pos θ]
  · refine (ha.hat_bound k).trans ?_
    dominance only [hs, hN, hpq, near_shift hs hη p, near_shift hs hθ q,
      wt_lower k, P.L_pos η, P.L_pos θ, P.L_pos ξ]

end Fiber

variable {l : ℋ (Z d)} {ζ : ℋ (X d)} {N : ℝ}

private lemma hat_pair_aux (ha : P.S m s a) (hb : P.S n t b)
    (h : P.g.Dom (wt l) (wt k)) (hξ : P.g.Dom (ξ - ζ) (wt k)) (hη : P.g.Dom (η - ζ) (wt k))
    (hN : 0 ≤ N) :
    P.g.Dom (hat a ξ k * hat b η l)
      (s * t * P.L ζ ^ (m + n + 2 * N) * (wt k ^ (-N) * wt l ^ (-N))) := by
  have hζ : P.g.Dom (ζ - ξ) (wt k) := hξ.neg.congr (Ev.all (neg_sub ..))
  have hηξ : P.g.Dom (η - ξ) (wt k) := (hη.add hζ).congr (Ev.all (sub_add_sub_cancel ..))
  have h₁ := (fiber ha ξ).hat_shift hζ hηξ
    (show 0 ≤ 2 * N by positivity) (p := m + n + 2 * N) (q := -n) (by ring)
  have h₂ := (fiber hb η).hat_bound l
  refine (h₁.mul h₂).trans ?_
  dominance only [h, hN, P.L_pos η, P.L_pos ζ, wt_lower k, wt_lower l]

lemma hat_pair (ha : P.S m s a) (hb : P.S n t b)
    (h : ∀ w : ℋ ℝ, P.g.Dom (wt k) w → P.g.Dom (wt l) w →
      P.g.Dom (ξ - ζ) w ∧ P.g.Dom (η - ζ) w)
    (hN : 0 ≤ N) :
    P.g.Dom (hat a ξ k * hat b η l)
      (s * t * P.L ζ ^ (m + n + 2 * N) * (wt k ^ (-N) * wt l ^ (-N))) := by
  rcases Dom.total (wt l) (wt k) (G := P.g) with g | g
  · exact hat_pair_aux ha hb g (h _ Dom.refl g).1 (h _ Dom.refl g).2 hN
  · have hh := hat_pair_aux hb ha g (h _ g Dom.refl).2 (h _ g Dom.refl).1 hN
    simpa only [mul_comm, add_comm] using hh

/-! ## Calculus of a single mode -/

open Filter
open scoped Topology

def mode (k : Z d) (a : Symb d) : Symb d :=
  fun z => wave (lat k) z.1 * hat a z.2 k

section
variable {a : Symb d}

lemma cAt_mode {n : ℕ∞} (h : ∀ z, CAt n a z) (k : Z d) (z : X d × X d) :
    CAt n (mode k a) z := by
  refine (contDiffAt_wave contDiffAt_const contDiffAt_fst).mul ?_
  exact reg_param_fc (p := z) (f := fun zy => a (zy.2, zy.1.2))
    (fun y => (h _).comp (f := fun zy => (zy.2, zy.1.2)) (z, y)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)) k

lemma mode_translate (ha : ∀ ξ, Per (fun x => a (x, ξ))) (k : Z d) :
    mode k a = fun z => fc (fun y => a (y + z.1, z.2)) k :=
  funext fun z => (congrFun (fc_translate (ha z.2) z.1) k).symm

lemma pd_mode (ha : ∀ ξ, Per (fun x => a (x, ξ))) (h : ∀ z, CAt 1 a z)
    (i : Letter d) (k : Z d) : pd i (mode k a) = mode k (pd i a) := by
  rw [mode_translate ha, mode_translate (a := pd i a) (per_pds ha [i])]
  funext z
  simpa only [Prod.add_def, zero_add, pds_cons, pds_nil] using
    pds_fc_shift (p := z) [i] (fun y => (y, 0)) (by fun_prop) (fun _ => h _) k

lemma mode_dx (ha : ∀ ξ, Per (fun x => a (x, ξ))) (h : ∀ z, CAt 1 a z)
    (i : Fin d) (k : Z d) (z : X d × X d) :
    mode k (dx i a) z = Complex.I * lat k i * mode k a z := by
  rcases z with ⟨x, ξ⟩
  rw [dx, ← pd_mode ha h, pd_inl i (cAt_mode h k _).diff1]
  change pd i (fun y => wave (lat k) y * hat a ξ k) x = _
  rw [pd_mul i ((contDiff_wave_right _).differentiable one_ne_zero _) (differentiableAt_const _),
    pd_wave, pd_const, mul_zero, add_zero]
  exact mul_assoc ..

lemma deriv_mode (ha : ∀ ξ, Per (fun x => a (x, ξ))) (h : ∀ z, CAt 1 a z)
    (k : Z d) (x ξ v : X d) (r : ℝ) :
    HasDerivAt (fun s => mode k a (x, ξ + s • v))
      (∑ i, (v i : ℂ) * mode k (dv i a) (x, ξ + r • v)) r := by
  have hd : HasDerivAt (fun s => (x, ξ + s • v)) (0, v) r :=
    (hasDerivAt_const r x).prodMk (hasDerivAt_affine ξ v r)
  have hm := (cAt_mode h k _).diff1.hasFDerivAt.comp_hasDerivAt r hd
  rw [fderiv_eq_sum, Fintype.sum_sum_type] at hm
  simp_rw [pd_mode ha h] at hm
  have e (i : Fin d) : Axes.coord (.inl i) ((0 : X d), v) = 0 := rfl
  have e' (i : Fin d) : Axes.coord (.inr i) ((0 : X d), v) = v i := rfl
  simpa only [e, e', zero_smul, Finset.sum_const_zero, zero_add, dv,
    Complex.real_smul] using! hm

end

section

lemma continuous_mode {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Finite ι] {a : E → Symb d} {U : Set E}
    (ho : IsOpen U) (ha : ∀ t ∈ U, ∀ z, ContinuousAt (Function.uncurry a) (t, z))
    {t : E} (ht : t ∈ U) (k : Z d) {z : E → X d × X d} (hz : Continuous z) :
    ContinuousAt (fun s => mode k (a s) (z s)) t := by
  apply (((contDiff_wave_right (k := 0) _).continuous.comp hz.fst).continuousAt).mul
  apply (reg_param_fc (f := fun p => a p.1 (p.2, (z p.1).2)) (n := 0) ?_ k).continuousAt
  intro y
  have hm : Prod.fst ⁻¹' U ∈ 𝓝 (t, y) := continuousAt_fst (ho.mem_nhds ht)
  apply ContDiffOn.contDiffAt _ hm
  rw [WithTop.coe_zero, contDiffOn_zero]
  exact fun p hp => ((ha p.1 hp (p.2, (z p.1).2)).comp
    (f := fun q : E × X d => (q.1, q.2, (z q.1).2)) (x := p)
    (continuous_fst.prodMk (continuous_snd.prodMk
      (hz.snd.comp continuous_fst))).continuousAt).continuousWithinAt

variable {a b : ℝ → Symb d} {U : Set ℝ}

lemma timeDeriv_mode (ho : IsOpen U)
    (ha : ∀ t ∈ U, Continuous (a t))
    (hb : ∀ t ∈ U, ∀ z, ContinuousAt (Function.uncurry b) (t, z))
    (hd : ∀ t ∈ U, ∀ z, HasDerivAt (a · z) (b t z) t)
    {t : ℝ} (ht : t ∈ U) (k : Z d) (z : X d × X d) :
    HasDerivAt (fun s => mode k (a s) z) (mode k (b t) z) t := by
  apply HasDerivAt.const_mul
  exact hasDerivAt_fc (ho.mem_nhds ht)
    (g := fun s y => b s (y, z.2))
    (fun s hs => (ha s hs).comp (continuous_id.prodMk continuous_const))
    (fun s hs y => ((hb s hs (y, z.2)).comp (f := fun q : ℝ × X d => (q.1, q.2, z.2)) (x := (s, y))
      (continuousAt_fst.prodMk_nhds
        (continuousAt_snd.prodMk_nhds continuousAt_const))))
    (fun s hs y => hd s hs (y, z.2)) k

end

lemma hasSum_mode (ha : P.S m s a) :
    Ev (∀ z, HasSum (fun k => mode k a z) (a z)) := by
  refine Ev.forall_iff.mpr fun z => ?_
  have h := fiber ha z.2
  have hs : Ev (Summable (hat a z.2) ∧ syn (hat a z.2) = fun x => a (x, z.2)) :=
    ev_syn_fc h.per (fun x => (h.slice x).uc)
  evt [hs] with hs
  have e : ∑' k, mode k a z = a z := congrFun hs.2 z.1
  rw [← e]
  exact (hs.1.norm.of_norm_bounded (fun k => by simp [mode, norm_wave])).hasSum

end

open Set Filter

/-! ## Normally convergent series -/

section
variable {E ι : Type} [TopologicalSpace E]

def Normal (s : Set E) (f : E → ι → ℂ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ s →
    ∃ b : ι → ℝ, Summable b ∧ ∀ i, ∀ x ∈ K, ‖f x i‖ ≤ b i

namespace Normal
variable {s : Set E} {f g : E → ι → ℂ}

lemma summable (h : Normal s f) {x : E} (hx : x ∈ s) : Summable (f x) := by
  obtain ⟨b, hb, h⟩ := h {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact hb.of_norm_bounded fun i => h i x rfl

lemma hasSum (h : Normal s f) {x : E} (hx : x ∈ s) : HasSum (f x) (∑' i, f x i) :=
  (h.summable hx).hasSum

lemma add (hf : Normal s f) (hg : Normal s g) :
    Normal s (fun x i => f x i + g x i) := by
  intro K hK hs
  obtain ⟨a, ha, hf⟩ := hf K hK hs
  obtain ⟨b, hb, hg⟩ := hg K hK hs
  exact ⟨_, ha.add hb, fun i x hx =>
    (norm_add_le ..).trans (add_le_add (hf i x hx) (hg i x hx))⟩

lemma const_mul (hf : Normal s f) (c : ℂ) :
    Normal s (fun x i => c * f x i) := by
  intro K hK hs
  obtain ⟨a, ha, hf⟩ := hf K hK hs
  refine ⟨_, ha.mul_left ‖c‖, fun i x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hf i x hx) (norm_nonneg _)

lemma sum {J : Type} (u : Finset J) {f : J → E → ι → ℂ} (h : ∀ j, Normal s (f j)) :
    Normal s (fun x i => ∑ j ∈ u, f j x i) := by
  rw [← sum_fn₂]
  refine Finset.sum_induction _ (Normal s) (fun _ _ => add) ?_ (fun j _ => h j)
  exact fun _ _ _ => ⟨_, summable_zero, fun _ _ _ => by simp⟩

lemma continuousAt [LocallyCompactSpace E] (hf : Normal s f)
    (ho : IsOpen s) (hc : ∀ i, ContinuousOn (f · i) s)
    {x : E} (hx : x ∈ s) : ContinuousAt (fun y => ∑' i, f y i) x := by
  obtain ⟨K, hK, hint, hs⟩ := exists_compact_subset ho hx
  obtain ⟨a, ha, hf⟩ := hf K hK hs
  exact (continuousOn_tsum (fun i => (hc i).mono hs) ha hf).continuousAt
    (mem_interior_iff_mem_nhds.mp hint)

lemma hasDerivAt {s : Set ℝ} {f g : ℝ → ι → ℂ} (hf : Normal s f) (hg : Normal s g)
    (ho : IsOpen s) (hd : ∀ i, ∀ x ∈ s, HasDerivAt (f · i) (g x i) x)
    {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (fun y => ∑' i, f y i) (∑' i, g x i) x := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨b, hb, hg⟩ := hg _ (isCompact_closedBall ..) hs
  have h := Metric.mem_ball_self (x := x) hr
  exact hasDerivAt_tsum_of_isPreconnected hb Metric.isOpen_ball
    (convex_ball x r).isPreconnected
    (fun i y hy => hd _ _ (hs (Metric.ball_subset_closedBall hy)))
    (fun i y hy => hg _ _ (Metric.ball_subset_closedBall hy)) h (hf.summable hx) h

lemma majorant [Nonempty E] [Nonempty ι] {G : Gauge}
    {s : ℋ (Set E)} {f : ℋ (E → ι → ℂ)} {w : ι → ℝ} (hw : Summable w)
    {L : ℋ (E → ℝ)} (hc : Ev (ContinuousOn L s))
    (h : ∀ x : ℋ E, Ev (x ∈ s) → ∀ i : ℋ ι, G.Dom (f x i) (L x * w i)) :
    Ev (Normal s f) ∧ ∀ x : ℋ E, Ev (x ∈ s) → G.Dom (∑' i, f x i) (L x) := by
  obtain ⟨c, hc', hb⟩ := Dom.uniform
    (I := E × ι) (p := fun q => q.1 ∈ s) (x := fun q => f q.1 q.2)
    (a := fun q => L q.1 * w q.2) (fun q hq => h q.1 hq q.2)
  simp_rw [abs_mul, ← mul_assoc] at hb
  have hn : Ev (Normal s f) := by
    evt [hc, hb] with hc hb
    intro K hK hs
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hs)
    exact ⟨_, hw.abs.mul_left (c * B), fun i x hx =>
      (hb.2 (x, i) (hs hx)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB x hx) (zero_le_one.trans hb.1))
        (abs_nonneg _))⟩
  refine ⟨hn, fun x hx => (hc'.const_mul (∑' i, |w i|)).apply ?_⟩
  evt [hn, hx, hb] with hn hx hb
  have hsum := (hn.summable hx).norm
  rw [mul_assoc, mul_comm, ← hw.abs.tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum).trans <|
    hsum.tsum_le_tsum (fun i => hb.2 (x, i) hx) (hw.abs.mul_left _)

end Normal
end

/-! ## Shift product -/

/-- Which path do we want? `cross`: composition; `diag`: rebase. -/
inductive Shift where
  | cross (τ : ℝ)
  | diag (τ : ℝ)

abbrev Pair (d : ℕ) := Z d × Z d

namespace Shift

def left : Shift → Pair d → X d
  | .cross τ, p => (1 - τ) • lat p.2
  | .diag τ, p => τ • lat p.1

def right : Shift → Pair d → X d
  | .cross τ, p => -τ • lat p.1
  | .diag _, _ => 0

variable (σ : Shift)

def term (r : ℝ) (a b : Symb d) (z : X d × X d) (p : Pair d) : ℂ :=
  mode p.1 a (z.1, z.2 + r • σ.left p) * mode p.2 b (z.1, z.2 + r • σ.right p)

/-- Product of symbols with frequency shifts, obtained by multiplying
shifted modes.

At `r = 0` this is just a pointwise product. At `r = 1`, `cross τ` gives the
composite (`comp`), and `diag τ` gives the `rebase` of the first symbol (taking
the second symbol to be 1). -/
def mix (r : ℝ) (a b : Symb d) : Symb d :=
  fun z => ∑' p, σ.term r a b z p

def path : Set ℝ := Ioo (-2) 2
lemma open_path : IsOpen path := isOpen_Ioo
lemma zero_mem : 0 ∈ path := by norm_num [path]
lemma one_mem : 1 ∈ path := by norm_num [path]

variable {P : Plan d} {m n : ℝ} {s t : ℋ ℝ}
  {a b : ℋ (Symb d)} {r : ℋ ℝ}

lemma dom_path {G : Gauge} (hr : Ev (r ∈ path)) : G.Dom r 1 := by
  refine Dom.of_const (C := 2) ?_
  evt [hr] with hr
  simpa using (abs_lt.mpr hr).le

lemma dom_dirs {G : Gauge} {p : ℋ (Pair d)} {w : ℋ ℝ}
    (hk : G.Dom (wt p.1) w) (hl : G.Dom (wt p.2) w) :
    G.Dom (σ.left p) w ∧ G.Dom (σ.right p) w := by
  have h {j : ℋ (Z d)} (c : ℝ) (hj : G.Dom (wt j) w) : G.Dom (c • lat j) w := by
    have g : G.Dom (lat j) (wt j) :=
      Dom.of_le (Ev.all ((norm_le_brR _ _).trans (le_abs_self _)))
    simpa using (Dom.const c).smul (g.trans hj)
  cases σ with
  | cross τ => exact ⟨h _ hl, h _ hk⟩
  | diag τ => exact ⟨h _ hk, Dom.zero⟩

def loss (d : ℕ) : ℝ := 2 * (d + 1)

def tailWt (p : Pair d) : ℝ :=
  wt p.1 ^ (-(d + 1 : ℝ)) * wt p.2 ^ (-(d + 1 : ℝ))

private lemma summable_square (f : Z d → ℝ) (hf : Summable f) (hp : 0 ≤ f) :
    Summable (fun p : Pair d => f p.1 * f p.2) :=
  hf.mul_of_nonneg hf hp hp

lemma summable_tailWt : Summable (tailWt (d := d)) := by
  apply summable_square (fun k : Z d => wt k ^ (-(d + 1 : ℝ)))
  · exact summable_wt (by linarith)
  · exact fun k => Real.rpow_nonneg (wt_pos k).le _

lemma dom_term (ha : P.S m s a) (hb : P.S n t b) (hr : Ev (r ∈ path))
    (z : ℋ (X d × X d)) (p : ℋ (Pair d)) :
    P.g.Dom (σ.term r a b z p)
      (s * t * P.L z.2 ^ (m + n + loss d) * tailWt p) := by
  let ξ : ℋ (X d) := z.2 + r • σ.left p
  let η : ℋ (X d) := z.2 + r • σ.right p
  refine (hat_pair ha hb (ξ := ξ) (η := η) (ζ := z.2)
    (k := p.1) (l := p.2) ?_ (N := d + 1) (by positivity)).mono_left ?_
  · intro w hk hl
    obtain ⟨h, g⟩ := σ.dom_dirs hk hl
    constructor
    · simpa [ξ] using (dom_path hr).smul h
    · simpa [η] using (dom_path hr).smul g
  · exact Ev.all (by intro; simp [term, mode, ξ, η, norm_wave])

/-- Normal convergence and crude bound, uniform over families. -/
lemma family {E : Type} [TopologicalSpace E] [Nonempty E] {U : ℋ (Set E)}
    {a b : ℋ (E → Symb d)} {r : ℋ (E → ℝ)} (z : ℋ (E → X d × X d))
    (ha : ∀ x : ℋ E, Ev (x ∈ U) → P.S m s (a x))
    (hb : ∀ x : ℋ E, Ev (x ∈ U) → P.S n t (b x))
    (hr : ∀ x : ℋ E, Ev (x ∈ U) → Ev (r x ∈ path)) (hz : Ev (Continuous z)) :
    Ev (Normal U (fun x => σ.term (r x) (a x) (b x) (z x))) ∧
    ∀ x : ℋ E, Ev (x ∈ U) →
      P.g.Dom (σ.mix (r x) (a x) (b x) (z x))
        (s * t * P.L (z x).2 ^ (m + n + loss d)) := by
  refine Normal.majorant (f := fun x => σ.term (r x) (a x) (b x) (z x))
    (L := fun x => s * t * P.L (z x).2 ^ (m + n + loss d))
    summable_tailWt ?_ (fun x hx p =>
    σ.dom_term (ha x hx) (hb x hx) (hr x hx) (z x) p)
  evt [hz, P.one_le_R] with hz hR
  exact (continuous_const.mul (((continuous_brR P.R).comp hz.snd).rpow_const (fun x =>
    .inl (brR_pos (zero_lt_one.trans_le hR) _).ne'))).continuousOn

lemma regular (ha : P.S m s a) (hb : P.S n t b) (hr : Ev (r ∈ path)) :
    Ev (Normal univ (σ.term r a b)) ∧
    ∀ z : ℋ (X d × X d), P.g.Dom (σ.mix r a b z)
      (s * t * P.L z.2 ^ (m + n + loss d)) := by
  have h := σ.family (U := univ) (a := fun _ => a) (b := fun _ => b)
    (r := fun _ => r) id (fun _ _ => ha) (fun _ _ => hb) (fun _ _ => hr)
    (Ev.all continuous_id)
  exact ⟨h.1, fun z => h.2 z (Ev.all trivial)⟩

lemma normal_path (ha : P.S m s a) (hb : P.S n t b) :
    Ev (∀ z, Normal path (fun r => σ.term r a b z)) :=
  Ev.forall_iff.mpr fun z => (σ.family (a := fun _ => a) (b := fun _ => b) (r := id)
    (fun _ => z) (fun _ _ => ha) (fun _ _ => hb) (fun _ h => h)
    (Ev.all continuous_const)).1

lemma per_mix (r : ℝ) (a b : Symb d) (ξ : X d) :
    Per (fun x => σ.mix r a b (x, ξ)) := by
  intro x j
  apply tsum_congr
  intro p
  simp only [term, mode, per_wave _ x j]

lemma mix_zero (ha : P.S m s a) (hb : P.S n t b) :
    Ev (σ.mix 0 a b = a * b) := by
  evt [hasSum_mode ha, hasSum_mode hb, (σ.regular ha hb (Ev.all zero_mem)).1] with ha hb h
  funext z
  symm
  apply (ha z).mul_eq (hb z)
  have e : (fun p : Pair d => mode p.1 a z * mode p.2 b z) = σ.term 0 a b z := by
    ext p
    simp [term]
  exact e ▸ h.hasSum (mem_univ z)

/-! ## Phase derivatives -/

private lemma mode_shift {a : Symb d} (ha : ∀ ξ, Per (fun x => a (x, ξ)))
    (h : ∀ z, CAt 1 a z) (k : Z d) (v : X d) (z : X d × X d) :
    CAt 1 (fun z => mode k a (z.1, z.2 + v)) z ∧
    ∀ i, pd i (fun z => mode k a (z.1, z.2 + v)) z =
      mode k (pd i a) (z.1, z.2 + v) := by
  have e (z : X d × X d) : (z.1, z.2 + v) = z + (0, v) :=
    Prod.ext (add_zero _).symm rfl
  simp_rw [e]
  refine ⟨(cAt_mode h k _).comp _ (contDiffAt_id.add contDiffAt_const), fun i => ?_⟩
  rw [pd, fderiv_comp_add_right, ← pd_mode ha h]
  rfl

private lemma pd_sum {ι : Type} [Countable ι]
    {f : (X d × X d) → ι → ℂ}
    (hf : Normal univ f)
    (hd : ∀ z p, CAt 1 (f · p) z)
    (h : ∀ i, Normal univ (fun z p => pd i (f · p) z)) (z : X d × X d) :
    SumJet 1 f z := by
  obtain ⟨K, hc, hz, hs⟩ := exists_compact_subset isOpen_univ (mem_univ z)
  apply sumJet_dominated (mem_interior_iff_mem_nhds.mp hz) (fun p z _ => hd _ _)
  rintro (_|⟨i, _|⟨j, w⟩⟩) hw
  · exact hf K hc hs
  · exact h i K hc hs
  · have : (i :: j :: w).length ≤ 1 := by exact_mod_cast hw
    simp at this

lemma phase (ha : P.S m s a) (hb : P.S n t b) (hr : Ev (r ∈ path)) :
    Ev (Differentiable ℝ (σ.mix r a b) ∧
      ∀ i, pd i (σ.mix r a b) = σ.mix r (pd i a) b + σ.mix r a (pd i b)) := by
  evt [ha.per, ha.cAt 1 le_top, hb.per, hb.cAt 1 le_top, (σ.regular ha hb hr).1,
    ev_all.mpr fun i => (σ.regular (ha.pd i) hb hr).1,
    ev_all.mpr fun i => (σ.regular ha (hb.pd i) hr).1] with pa ca pb cb h ha hb
  have dh (z) (p) : CAt 1 (σ.term r a b · p) z :=
    (mode_shift pa ca _ _ z).1.mul (mode_shift pb cb _ _ z).1
  have e (i) (z) (p) : pd i (σ.term r a b · p) z =
      σ.term r (pd i a) b z p + σ.term r a (pd i b) z p := by
    have A := mode_shift pa ca p.1 (r • σ.left p) z
    have B := mode_shift pb cb p.2 (r • σ.right p) z
    unfold term
    rw [pd_mul i A.1.diff1 B.1.diff1, A.2, B.2]
  have hj (z) : SumJet 1 (σ.term r a b) z := pd_sum h dh (fun i => by
    simp_rw [e]
    exact (ha i).add (hb i)) z
  refine ⟨fun z => (hj z).reg.diff1, fun i => funext fun z => ?_⟩
  calc pd i (σ.mix r a b) z
    _ = ∑' p, pd i (σ.term r a b · p) z := (hj z).pds [i] (by simp)
    _ = _ := by
      simp_rw [e]
      exact ((ha i).summable (mem_univ z)).tsum_add ((hb i).summable (mem_univ z))

/-! ## Path derivative -/

/-- Derivative words for path derivative (left and right), indexed by a
letter (choice of spatial or frequency derivative). -/
def lw : Shift → Letter d → List (Letter d)
  | .cross _, i => [i]
  | .diag _, i => [i, i.swap]

def rw' : Shift → Letter d → List (Letter d)
  | .cross _, i => [i.swap]
  | .diag _, _ => []

def coeff : Shift → Letter d → ℂ
  | .cross τ, .inr _ => -Complex.I * (1 - τ)
  | .cross τ, .inl _ => Complex.I * τ
  | .diag τ, .inr _ => -Complex.I * τ
  | .diag _, .inl _ => 0

lemma gain (P : Plan d) (i : Letter d) :
    P.deg (σ.lw i) + P.deg (σ.rw' i) ≤ -P.gain := by
  cases σ <;> simpa [lw, rw'] using P.gain_cost i

private lemma deriv_term {a b : Symb d}
    (pa : ∀ ξ, Per (fun x => a (x, ξ))) (ca : ∀ z, CAt 2 a z)
    (pb : ∀ ξ, Per (fun x => b (x, ξ))) (cb : ∀ z, CAt 1 b z)
    (z : X d × X d) (p : Pair d) (r : ℝ) :
    HasDerivAt (fun r => σ.term r a b z p)
      (∑ i, σ.coeff i * σ.term r (pds (σ.lw i) a) (pds (σ.rw' i) b) z p) r := by
  have ca₁ (z) : CAt 1 a z := (ca z).lower (by norm_num)
  apply ((deriv_mode pa ca₁ p.1 z.1 z.2 (σ.left p) r).mul
    (deriv_mode pb cb p.2 z.1 z.2 (σ.right p) r)).congr_deriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  have ex (x : Symb d) : pd (.inl i) x = dx i x := rfl
  have ev (x : Symb d) : pd (.inr i) x = dv i x := rfl
  have alg₁ (s x u v : ℂ) :
      -Complex.I * s * ((Complex.I * x * u) * v) = s * x * u * v := by
    linear_combination -(s * x * u * v) * Complex.I_mul_I
  have alg₂ (s x u v : ℂ) :
      -Complex.I * s * (u * (Complex.I * x * v)) = s * x * u * v := by
    linear_combination -(s * x * u * v) * Complex.I_mul_I
  cases σ with
  | cross τ =>
    have e : Complex.I * τ = -Complex.I * -(τ : ℂ) := by ring
    simp only [coeff, lw, rw', Sum.swap_inl, Sum.swap_inr, pds_cons, pds_nil,
      ex, ev, mode_dx pa ca₁, mode_dx pb cb]
    rw [e, alg₁, alg₂]
    simp only [left, right, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  | diag τ =>
    have p' : ∀ ξ, Per (fun x => dv i a (x, ξ)) := per_pds pa [.inr i]
    have c' (z) : CAt 1 (dv i a) z := (ca z).pd _ (by norm_num)
    have e : dv i (dx i a) = dx i (dv i a) := funext fun z => pd_comm _ _ (ca z)
    simp only [right, Pi.zero_apply, Complex.ofReal_zero, zero_mul, mul_zero, add_zero,
      coeff, zero_add, lw, rw', Sum.swap_inr, pds_cons, pds_nil, ex, ev]
    rw [e, mode_dx p' c', alg₁]
    simp [left]

/-- Derivative in `r`. The shifts' velocities are linear functions of the spatial
mode frequencies, so we can express them via spatial derivatives (`mode_dx`). -/
lemma deriv_mix (ha : P.S m s a) (hb : P.S n t b) :
    Ev (∀ z, ∀ r ∈ path, HasDerivAt (fun r => σ.mix r a b z)
      (∑ i, σ.coeff i * σ.mix r (pds (σ.lw i) a) (pds (σ.rw' i) b) z) r) := by
  evt [ha.per, ha.cAt 2 le_top, hb.per, hb.cAt 1 le_top, σ.normal_path ha hb,
    ev_all.mpr fun i => σ.normal_path (ha.pds (σ.lw i)) (hb.pds (σ.rw' i))]
    with pa ca pb cb h h'
  intro z r hr
  refine ((h z).hasDerivAt (Normal.sum _ (fun i => (h' i z).const_mul (σ.coeff i)))
    open_path (fun p r _ => σ.deriv_term pa ca pb cb z p r) hr).congr_deriv ?_
  exact (hasSum_sum (fun i _ => ((h' i z).hasSum hr).mul_left (σ.coeff i))).tsum_eq

/-! ## Extra parameters -/

lemma continuous_family
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Finite ι] [LocallyCompactSpace E]
    {U : ℋ (Set E)} (ho : Ev (IsOpen U))
    {a b : ℋ (E → Symb d)}
    (ha : ∀ x : ℋ E, Ev (x ∈ U) → P.S m s (a x))
    (hb : ∀ x : ℋ E, Ev (x ∈ U) → P.S n t (b x))
    (ca : Ev (∀ x ∈ U, ∀ z, ContinuousAt (Function.uncurry a) (x, z)))
    (cb : Ev (∀ x ∈ U, ∀ z, ContinuousAt (Function.uncurry b) (x, z)))
    (hr : Ev (r ∈ path)) {z : ℋ (E → X d × X d)} (hz : Ev (Continuous z)) :
    Ev (∀ x ∈ U, ContinuousAt (fun y => σ.mix r (a y) (b y) (z y)) x) := by
  evt [ho, ca, cb, hz,
    (σ.family (r := fun _ => r) z ha hb (fun _ _ => hr) hz).1] with ho ca cb hz h
  intro x hx
  refine h.continuousAt ho (fun p y hy => ContinuousAt.continuousWithinAt ?_) hx
  exact (continuous_mode ho ca hy _ (hz.fst.prodMk (hz.snd.add continuous_const))).mul
    (continuous_mode ho cb hy _ (hz.fst.prodMk (hz.snd.add continuous_const)))

/-! ## Specialization -/

lemma cross_term (τ : ℝ) (a b : Symb d) (z : X d × X d) (p : Pair d) :
    (cross τ).term 1 a b z p = wave (lat (p.1 + p.2)) z.1 *
      (hat a (z.2 + (1 - τ) • lat p.2) p.1 * hat b (z.2 + -τ • lat p.1) p.2) := by
  simp only [term, mode, left, right, one_smul, lat_add, wave_add_left]
  exact mul_mul_mul_comm ..

lemma cross_mix (τ : ℝ) (a b : Symb d) :
    (cross τ).mix 1 a b = comp τ a b :=
  funext fun _ => tsum_congr (cross_term τ a b _)

lemma diag_term (τ : ℝ) (a : Symb d) (z : X d × X d) (k : Z d) :
    (diag τ).term 1 a 1 z (k, 0) = wave (lat k) z.1 * hat a (z.2 + τ • lat k) k := by
  simp [term, left, mode, hat, fc_const, lat_zero, wave_zero_left]

lemma diag_mix (τ : ℝ) (a : Symb d) :
    (diag τ).mix 1 a 1 = rebase τ a := by
  have hi : Function.Injective (fun k => ((k, 0) : Pair d)) :=
    fun _ _ h => congrArg Prod.fst h
  funext z
  unfold mix
  rw [← hi.tsum_eq]
  · exact tsum_congr (diag_term τ a z)
  · rintro ⟨k, l⟩ h
    by_cases e : l = 0
    · exact ⟨k, by subst l; rfl⟩
    · exact (h (by simp [term, mode, hat, fc_const, e])).elim

lemma mix_zero_right (r : ℝ) (a : Symb d) : σ.mix r a 0 = 0 := by
  funext z
  simp [mix, term, mode, hat]

end Shift
end

/-!
# Symbol estimates and expansion along the path

We start with a crude estimate, with order loss independent of the input orders. The path
derivative identity of `mix` has a gain since each term in it uses one contracted pair.
Hence we can bootstrap against the no-loss estimate at the start of the path (product)
to get the full bound for `mix`.

Then the same method gives the remainder bound with minimal hypotheses on the orders of
the deeper derivatives (the `Ready` predicate). We do these arguments first for values,
then obtain all symbol estimates by the derivative identities.
-/

section
namespace Shift

open Torus Gauge RuleAux
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

open Plan

variable (σ : Shift)
  {P : Plan d} {m n : ℝ} {s t : ℋ ℝ} {a b : ℋ (Symb d)} {r : ℋ ℝ}

private lemma mvt {f g : ℋ (ℝ → ℂ)} {G : Gauge}
    (hd : Ev (∀ x ∈ path, HasDerivAt f (g x) x))
    (hf : G.Dom (f 0) t) (hg : ∀ x : ℋ ℝ, Ev (x ∈ path) → G.Dom (g x) t)
    (hr : Ev (r ∈ path)) : G.Dom (f r) t := by
  refine hf.mvt_end (by simp only [sub_zero]; exact dom_path hr) ?_
  intro u hu
  have h : Ev (u ∈ path) := by
    evt [hr, hu]
    have hconv : Convex ℝ path := convex_Ioo ..
    exact hconv.segment_subset zero_mem hr (by simpa only [segment_eq_uIcc])
  exact ⟨_, (hd.and h).mono fun e => e.1 u e.2, hg u h⟩

private def Bound (σ : Shift) (P : Plan d) (ℓ : ℝ) : Prop :=
  ∀ ⦃m n : ℝ⦄ {s t : ℋ ℝ} {a b : ℋ (Symb d)} {r : ℋ ℝ},
    P.S m s a → P.S n t b → Ev (r ∈ path) →
    ∀ z : ℋ (X d × X d), P.g.Dom (σ.mix r a b z)
      (s * t * P.L z.2 ^ (m + n + ℓ))

private lemma full : Bound σ P 0 := by
  refine arch_back (Bound σ P) P.gain_pos (loss d) ?_ ?_
  · intro ℓ hℓ m n s t a b r ha hb hr z
    refine ((σ.regular ha hb hr).2 z).trans ?_
    exact (dom_pow_mono (P.one_le_L _) (by linarith only [hℓ])).mul_left _
  intro ℓ h₀ h m n s t a b r ha hb hr z
  refine mvt ((σ.deriv_mix ha hb).mono fun h => h z) ?_ ?_ hr
  · have h₁ := ((ha.mul hb).order (show m + n ≤ m + n + ℓ by linarith only [h₀])).val z
    exact h₁.congr ((σ.mix_zero ha hb).mono fun e => congrFun e.symm z)
  · intro x hx
    apply Dom.sum
    intro i _
    have hg := h (ha.pds (σ.lw i)) (hb.pds (σ.rw' i)) hx z
    refine ((Dom.const (σ.coeff i)).mul hg).trans ?_
    simp only [one_mul]
    exact (dom_pow_mono (P.one_le_L _) (by linarith only [σ.gain P i])).mul_left _

/-- Bootstrapped sharp bound. -/
lemma mix_val (ha : P.S m s a) (hb : P.S n t b) (hr : Ev (r ∈ path))
    (z : ℋ (X d × X d)) :
    P.g.Dom (σ.mix r a b z) (s * t * P.L z.2 ^ (m + n)) := by
  simpa using σ.full ha hb hr z

/-! ## Finite expansion -/

/-- Taylor coefficient in `r` at 0. -/
def piece : ℕ → Symb d → Symb d → Symb d
  | 0, a, b => a * b
  | n + 1, a, b => ∑ i, (σ.coeff i / (n + 1)) •
      piece n (pds (σ.lw i) a) (pds (σ.rw' i) b)

lemma piece_S (ha : P.S m s a) (hb : P.S n t b) (N : ℕ) :
    P.S (m + n - N * P.gain) (s * t) (σ.piece N a b) := by
  induction N generalizing a b m n with
  | zero => simpa [piece] using ha.mul hb
  | succ N ih =>
    simp_rw [piece]
    refine S.sum fun i _ => ((ih (ha.pds _) (hb.pds _)).const_smul _).order ?_
    push_cast
    linarith only [σ.gain P i]

/-- Error from truncating to terms with index strictly below the given index. -/
def rem : ℕ → ℝ → Symb d → Symb d → Symb d
  | 0, r, a, b => σ.mix r a b
  | n + 1, r, a, b => rem n r a b - (r ^ n) • σ.piece n a b

lemma rem_zero (ha : P.S m s a) (hb : P.S n t b) (N : ℕ) :
    Ev (σ.rem (N + 1) 0 a b = 0) := by
  induction N with
  | zero =>
    evt [σ.mix_zero ha hb] with h
    simp [rem, h, piece]
  | succ i ih =>
    evt [ih] with h
    rw [rem, h]
    simp

/-- Analogue of `deriv_mix`. One path derivative reduces truncation depth by one. -/
lemma deriv_rem (ha : P.S m s a) (hb : P.S n t b) (N : ℕ) :
    Ev (∀ z, ∀ r ∈ path, HasDerivAt (fun r => σ.rem (N + 1) r a b z)
      (∑ i, σ.coeff i * σ.rem N r (pds (σ.lw i) a) (pds (σ.rw' i) b) z) r) := by
  induction N with
  | zero =>
    evt [σ.deriv_mix ha hb] with hd
    intro z r hr
    simp only [rem, pow_zero, one_smul]
    exact (hd z r hr).sub_const _
  | succ i ih =>
    evt [ih] with hd
    intro z r hr
    apply ((hd z r hr).sub
      ((hasDerivAt_pow (i + 1) r).smul_const (σ.piece (i + 1) a b z))).congr_deriv
    rw [piece, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [rem]
    simp only [Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
      smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    have hn : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
    field_simp

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma swap_pd {a : ℋ (Symb d E)} (ha : P.S m s a) (i : Letter d) (w : List (Letter d)) :
    Ev (pd i (pds w a) = pds w (pd i a)) := by
  have hp : ([i] ++ w).Perm (w ++ [i]) := List.perm_append_comm
  simpa only [pds_append, pds_cons, pds_nil] using ha.perm hp le_top

lemma pd_sum_fun {ι : Type} [Fintype ι] (i : Letter d) {a : ι → Symb d E}
    (h : ∀ j, Differentiable ℝ (a j)) :
    pd i (∑ j, a j) = ∑ j, pd i (a j) := by
  rw [show (∑ j, a j) = fun z => ∑ j, a j z from funext fun _ => Finset.sum_apply ..]
  funext z
  rw [StableAttractors.pd_sum i (fun j _ => h j z), Finset.sum_apply]

lemma pd_sub_fun (i : Letter d) {a b : Symb d E}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    pd i (a - b) = pd i a - pd i b :=
  funext fun z => pd_sub i (ha z) (hb z)

lemma pd_smul_fun {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (i : Letter d) (c : 𝕜) {a : Symb d E} (ha : Differentiable ℝ a) :
    pd i (c • a) = c • pd i a :=
  funext fun z => pd_clm i (ContinuousLinearMap.lsmul ℝ 𝕜 c) (ha z)

end

lemma pd_piece (ha : P.S m s a) (hb : P.S n t b) (N : ℕ) (i : Letter d) :
    Ev (pd i (σ.piece N a b) = σ.piece N (pd i a) b + σ.piece N a (pd i b)) := by
  induction N generalizing a b m n with
  | zero =>
    evt [ha.diff le_top, hb.diff le_top] with ha hb
    exact funext fun z => pd_mul i (ha z) (hb z)
  | succ N ih =>
    evt [ev_all.mpr fun j => swap_pd ha i (σ.lw j),
      ev_all.mpr fun j => swap_pd hb i (σ.rw' j),
      ev_all.mpr fun j => ih (ha.pds (σ.lw j)) (hb.pds (σ.rw' j)),
      ev_all.mpr fun j => (σ.piece_S (ha.pds (σ.lw j)) (hb.pds (σ.rw' j)) N).diff le_top]
      with e g ih hd
    simp only [piece]
    rw [← Finset.sum_add_distrib, pd_sum_fun]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [pd_smul_fun _ _ (hd j), ih, e, g, smul_add]
    · exact fun j => (hd j).const_smul _

lemma phase_rem (ha : P.S m s a) (hb : P.S n t b)
    (hr : Ev (r ∈ path)) (N : ℕ) :
    Ev (Differentiable ℝ (σ.rem N r a b) ∧
      (∀ ξ, Per (fun x => σ.rem N r a b (x, ξ))) ∧
      ∀ i, pd i (σ.rem N r a b) =
        σ.rem N r (pd i a) b + σ.rem N r a (pd i b)) := by
  induction N with
  | zero =>
    exact (σ.phase ha hb hr).mono fun h => ⟨h.1, σ.per_mix r a b, h.2⟩
  | succ N ih =>
    have hp := σ.piece_S ha hb N
    evt [ih, hp.diff le_top, hp.per, ev_all.mpr (σ.pd_piece ha hb N)] with ih hd he h
    simp only [rem]
    refine ⟨ih.1.sub (hd.const_smul _), fun ξ x k => ?_, fun i => ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply]
      exact congrArg₂ (fun v w => v - (r ^ N) • w) (ih.2.1 ξ x k) (he ξ x k)
    · rw [pd_sub_fun i ih.1 (hd.const_smul _), pd_smul_fun i _ hd,
        ih.2.2, h, smul_add]
      abel

/-! ## Strong remainder gain -/

/-- After the indicated number of derivative pairs we can reach the given total
order and amplitude. -/
def Ready (σ : Shift) (P : Plan d) (N : ℕ) (a b : ℋ (Symb d)) (p : ℝ) (u : ℋ ℝ) : Prop :=
  ∀ w : List (Letter d), w.length = N →
    ∃ (m n : ℝ) (s t : ℋ ℝ),
      P.S m s (pds (w.flatMap σ.lw) a) ∧
      P.S n t (pds (w.flatMap σ.rw') b) ∧
      m + n ≤ p ∧ P.g.Dom (s * t) u

variable {p : ℝ} {u : ℋ ℝ} {N : ℕ}

/-- Induction on truncation depth using the boundary value at 0 and the estimate
for one path derivative. -/
lemma rem_val (ha : P.S m s a) (hb : P.S n t b)
    (h : σ.Ready P N a b p u) (hr : Ev (r ∈ path)) (z : ℋ (X d × X d)) :
    P.g.Dom (σ.rem N r a b z) (u * P.L z.2 ^ p) := by
  induction N generalizing a b m n r with
  | zero =>
    obtain ⟨_, _, _, _, ha', hb', hle, hu⟩ := h [] rfl
    exact (σ.mix_val ha' hb' hr z).trans (hu.mul_real
      (dom_pow_mono (P.one_le_L _) hle))
  | succ N ih =>
    refine mvt (f := fun r => σ.rem (N + 1) r a b z)
      ((σ.deriv_rem ha hb N).mono fun h => h z) ?_ ?_ hr
    · exact Dom.zero.congr ((σ.rem_zero ha hb N).mono fun h => congrFun h.symm z)
    · intro x hx
      apply Dom.sum
      intro i _
      refine ((Dom.const _).mul (ih (ha.pds _) (hb.pds _) ?_ hx)).congr_right
        (Ev.all (one_mul _))
      intro w hw
      simpa [pds_append] using h (w ++ [i]) (by simp [hw])

/-- Pass from values to symbols using the differentiation identities and induction
on the number of derivatives. -/
lemma rem_S (ha : P.S m s a) (hb : P.S n t b)
    (h : σ.Ready P N a b p u) (hr : Ev (r ∈ path)) :
    P.S p u (σ.rem N r a b) := by
  apply S.of_lower
  intro k hk
  clear hk
  induction k generalizing a b m n p with
  | zero =>
    have he := σ.phase_rem ha hb hr N
    rw [Nat.cast_zero]
    refine ⟨he.mono fun h => h.2.1,
      fun z => (Drift.build0 ?_).sym (σ.rem_val ha hb h hr z)⟩
    exact UCAt.of_ev (he.mono fun h => (contDiff_zero.mpr h.1.continuous).contDiffAt)
  | succ k ih =>
    rw [Nat.cast_succ]
    have he := σ.phase_rem ha hb hr N
    refine S.of_pd (he.mono fun h => h.2.1) (he.mono fun h => h.1)
      (σ.rem_val ha hb h hr) (fun i => ?_)
    refine ((ih (ha.pd i) hb ?_).add (ih ha (hb.pd i) ?_)).congr
      (he.mono fun h => (h.2.2 i).symm)
    · intro w hw
      obtain ⟨_, _, _, _, h₁, h₂, hle, hu⟩ := h w hw
      exact ⟨_, _, _, _, (h₁.pd i).congr (swap_pd ha i _), h₂, by linarith only [hle], hu⟩
    · intro w hw
      obtain ⟨_, _, _, _, h₁, h₂, hle, hu⟩ := h w hw
      exact ⟨_, _, _, _, h₁, (h₂.pd i).congr (swap_pd hb i _), by linarith only [hle], hu⟩

/-! ## Specialization -/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [AddCommGroup G] [Module ℂ G] [HMul E F G]

lemma compStep (τ : ℝ) (N : ℕ) (a : Symb d E) (b : Symb d F) :
    compTerm τ (N + 1) a b =
      ∑ i, ((cross τ).coeff i / (N + 1)) • compTerm τ N (pd i a) (pd i.swap b) := by
  rw [compTerm, Fintype.sum_sum_type]
  simp only [coeff, Sum.swap_inl, Sum.swap_inr, ← Finset.smul_sum]
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, smul_smul, smul_smul,
    show -Complex.I / (N + 1) * (1 - τ) = -Complex.I * (1 - τ) / (N + 1) by ring,
    show -(-Complex.I / (N + 1)) * τ = Complex.I * τ / (N + 1) by ring]
  exact add_comm ..

end

lemma cross_piece (τ : ℝ) (N : ℕ) (a b : Symb d) :
    (cross τ).piece N a b = compTerm τ N a b := by
  induction N generalizing a b with
  | zero => rfl
  | succ N ih =>
    rw [piece, compStep]
    simp only [ih, lw, rw', pds_cons, pds_nil]

lemma diag_piece (τ : ℝ) (N : ℕ) (a : Symb d) :
    (diag τ).piece N a 1 = rebaseTerm τ N a := by
  induction N generalizing a with
  | zero => simp [piece, rebaseTerm]
  | succ N ih =>
    rw [piece, rebaseTerm, Fintype.sum_sum_type]
    simp [lw, rw', coeff, pds_cons, pds_nil, ih, Finset.smul_sum, dx, dv]

lemma cross_rem (τ : ℝ) (N : ℕ) (a b : Symb d) :
    (cross τ).rem N 1 a b = compRem τ N a b := by
  induction N with
  | zero => simp [rem, cross_mix]
  | succ N ih => simp [rem, compRem_succ, ih, cross_piece]

lemma diag_rem (τ : ℝ) (N : ℕ) (a : Symb d) :
    (diag τ).rem N 1 a 1 = rebaseRem τ N a := by
  induction N with
  | zero => simp [rem, diag_mix]
  | succ N ih => simp [rem, rebaseRem_succ, ih, diag_piece]

lemma diag_piece_zero (τ : ℝ) (N : ℕ) (a : Symb d) : (diag τ).piece N a 0 = 0 := by
  induction N generalizing a with
  | zero => simp [piece]
  | succ N ih => simp [piece, rw', pds_nil, ih]

lemma diag_rem_zero (τ : ℝ) (N : ℕ) (a : Symb d) : (diag τ).rem N 1 a 0 = 0 := by
  induction N with
  | zero => simp [rem, mix_zero_right]
  | succ N ih => simp [rem, ih, diag_piece_zero]

lemma cross_lw (τ : ℝ) (w : List (Letter d)) :
    w.flatMap (cross τ).lw = w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.flatMap_cons, ih]; rfl

lemma cross_rw (τ : ℝ) (w : List (Letter d)) :
    w.flatMap (cross τ).rw' = w.map Sum.swap := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.flatMap_cons, ih]; rfl

lemma diag_lw (τ : ℝ) (w : List (Letter d)) :
    (w.flatMap (diag τ).lw).Perm (w ++ w.map Sum.swap) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons]
    exact ((ih.cons i.swap).trans List.perm_middle.symm).cons i

lemma diag_rw (τ : ℝ) (w : List (Letter d)) :
    w.flatMap (diag τ).rw' = [] := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.flatMap_cons, ih]; rfl

end Shift
end

section

open Torus
open scoped Matrix.Norms.Elementwise

/-! ## Matrix entry lemmas -/

variable {d : ℕ} {ι κ : Type}

abbrev MS (d : ℕ) (ι κ : Type) := Symb d (Matrix ι κ ℂ)

lemma entry_ext {a b : MS d ι κ} (h : ∀ i j, entry a i j = entry b i j) : a = b := by
  funext z
  ext i j : 2
  exact congrFun (h i j) z

lemma entry_add (a b : MS d ι κ) (i j) :
    entry (a + b) i j = entry a i j + entry b i j := rfl

lemma entry_sub (a b : MS d ι κ) (i j) :
    entry (a - b) i j = entry a i j - entry b i j := rfl

lemma entry_smul (c : ℂ) (a : MS d ι κ) (i j) :
    entry (c • a) i j = c • entry a i j := rfl

lemma entry_sum {α : Type} (s : Finset α) (a : α → MS d ι κ) (i j) :
    entry (∑ k ∈ s, a k) i j = ∑ k ∈ s, entry (a k) i j := by
  funext z
  simp [entry, Finset.sum_apply, Matrix.sum_apply]

lemma entry_pd [Fintype ι] [Fintype κ]
    {P : Plan d} {m : ℝ} {s : ℋ ℝ} {a : ℋ (MS d ι κ)}
    (ha : P.S m s a) (i : Letter d) :
    Ev (∀ j k, entry (pd i a) j k = pd i (entry a j k)) :=
  ha.entry_pds [i] le_top

end

section
namespace Shift

open Torus Gauge RuleAux TimeAux Plan
open scoped Matrix.Norms.Elementwise

/-! ## Time dependence -/

variable {d : ℕ} (σ : Shift)
  {P : Plan d} {T : Clock} {q : ℕ∞} {m n : ℝ} {s t : ℋ ℝ}
  {a b : ℋ (ℝ → Symb d)}

lemma piece_TS (ha : P.TS T q m s a) (hb : P.TS T q n t b) (N : ℕ) :
    P.TS T q (m + n - N * P.gain) (s * t) (fun v => σ.piece N (a v) (b v)) := by
  induction N generalizing a b m n with
  | zero => simpa [piece] using! ha.mul hb
  | succ N ih =>
    let f : ℋ (Letter d → ℝ → Symb d) := fun i v =>
      (σ.coeff i / (N + 1)) • σ.piece N (pds (σ.lw i) (a v)) (pds (σ.rw' i) (b v))
    refine (TS.sum (a := f) (u := Finset.univ) ?_).congr ?_
    · intro i _
      refine ((ih (ha.pds (σ.lw i)) (hb.pds (σ.rw' i))).const_smul (σ.coeff i / (N + 1))).order ?_
      push_cast
      linarith only [σ.gain P i]
    · apply Ev.all
      intro _ v _
      simp only [Finset.sum_apply, piece, f]

lemma piece_step (ha : P.TS T q m s a) (hb : P.TS T q n t b) (hq : 1 ≤ q) (N : ℕ) :
    Step T (fun v => σ.piece N (a v) (b v))
      (fun v => σ.piece N (dt a v) (b v) + σ.piece N (a v) (dt b v)) := by
  induction N generalizing a b m n with
  | zero =>
    evt [ha.hasDeriv hq, hb.hasDeriv hq] with ha hb
    exact fun v hv z => (ha v hv z).mul (hb v hv z)
  | succ N ih =>
    evt [ev_all.mpr fun i => ih (ha.pds (σ.lw i)) (hb.pds (σ.rw' i)),
      ev_all.mpr fun i => ha.dt_pds hq (σ.lw i) le_top,
      ev_all.mpr fun i => hb.dt_pds hq (σ.rw' i) le_top] with ih ha hb
    intro v hv z
    simp only [piece, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      ← Finset.sum_add_distrib, ← smul_add]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := ih i v hv z
    rw [ha i hv, hb i hv] at h
    exact h.const_smul (σ.coeff i / (N + 1))

private lemma joint (ha : P.TS T q m s a) :
    Ev (Joint T.dom a) := ha.joint 0 (by simp) [] le_top

lemma rem_cont (ha : P.TS T q m s a) (hb : P.TS T q n t b) (N : ℕ) :
    Ev (∀ z, ContinuousOn (fun v => σ.rem N 1 (a v) (b v) z) T.dom) := by
  induction N with
  | zero =>
    refine Ev.forall_iff.mpr fun z => ?_
    exact (σ.continuous_family T.isOpen ha.eval hb.eval (joint ha) (joint hb)
      (Ev.all one_mem) (z := fun _ => z) (Ev.all continuous_const)).mono
      fun h v hv => (h v hv).continuousWithinAt
  | succ N ih =>
    evt [ih, (base_dts (σ.piece_TS ha hb N) 0 (by simp)).cont] with ih hc
    intro z
    simp only [rem, one_pow, one_smul]
    exact (ih z).sub (hc z)

lemma step_mode (ha : P.TS T q m s a) (hq : 1 ≤ q) :
    Ev (∀ v ∈ T.dom, ∀ k z,
      HasDerivAt (fun r => mode k (a r) z) (mode k (dt a v) z) v) := by
  evt [T.isOpen, cAt_ev ha.eval 0 le_top, joint (ha.dt ((zero_add _).le.trans hq)),
    ha.hasDeriv hq] with ho hc hj hd
  exact fun v hv => timeDeriv_mode ho
    (fun r hr => continuous_iff_continuousAt.mpr (fun z => (hc r hr z).continuousAt))
    hj hd hv

lemma normal (ha : P.TS T q m s a) {q' : ℕ∞} (hb : P.TS T q' n t b) :
    Ev (∀ z, Normal T.dom (fun v => σ.term 1 (a v) (b v) z)) :=
  Ev.forall_iff.mpr fun z =>
    (σ.family (fun _ => z) ha.eval hb.eval
      (fun _ _ => Ev.all one_mem) (Ev.all continuous_const)).1

lemma rem_step (ha : P.TS T q m s a) (hb : P.TS T q n t b) (hq : 1 ≤ q) (N : ℕ) :
    Step T (fun v => σ.rem N 1 (a v) (b v))
      (fun v => σ.rem N 1 (dt a v) (b v) + σ.rem N 1 (a v) (dt b v)) := by
  induction N with
  | zero =>
    have hq' : 0 + 1 ≤ q := (zero_add _).le.trans hq
    evt [T.isOpen, σ.normal ha hb, σ.normal (ha.dt hq') hb, σ.normal ha (hb.dt hq'),
      step_mode ha hq, step_mode hb hq] with ho h h₁ h₂ ha hb
    intro v hv z
    refine ((h z).hasDerivAt ((h₁ z).add (h₂ z)) ho ?_ hv).congr_deriv
      (((h₁ z).hasSum hv).add ((h₂ z).hasSum hv)).tsum_eq
    exact fun i v hv => (ha v hv _ _).mul (hb v hv _ _)
  | succ N ih =>
    evt [ih, σ.piece_step ha hb hq N] with ih hp
    intro v hv z
    simp only [rem, one_pow, one_smul]
    apply ((ih v hv z).sub (hp v hv z)).congr_deriv
    simp only [Pi.add_apply, Pi.sub_apply]
    abel

def TReady (σ : Shift) (P : Plan d) (T : Clock) (q : ℕ∞) (N : ℕ)
    (a b : ℋ (ℝ → Symb d)) (p : ℝ) (u : ℋ ℝ) : Prop :=
  ∀ w : List (Letter d), w.length = N →
    ∃ (m n : ℝ) (s t : ℋ ℝ),
      P.TS T q m s (fun v => pds (w.flatMap σ.lw) (a v)) ∧
      P.TS T q n t (fun v => pds (w.flatMap σ.rw') (b v)) ∧
      m + n ≤ p ∧ P.g.Dom (s * t) u

variable {N : ℕ} {p : ℝ} {u : ℋ ℝ}

lemma rem_base (ha : P.TS T q m s a) (hb : P.TS T q n t b)
    (h : σ.TReady P T q N a b p u) :
    P.TS T 0 p u (fun v => σ.rem N 1 (a v) (b v)) := by
  refine TS.base (fun v hv => σ.rem_S (ha.eval v hv) (hb.eval v hv) ?_ (Ev.all one_mem))
    (σ.rem_cont ha hb N)
  intro w hw
  obtain ⟨_, _, _, _, h₁, h₂, hp, hu⟩ := h w hw
  exact ⟨_, _, _, _, h₁.eval v hv, h₂.eval v hv, hp, hu⟩

/-- Similar induction in time. -/
lemma rem_TS (ha : P.TS T q m s a) (hb : P.TS T q n t b)
    (h : σ.TReady P T q N a b p u) :
    P.TS T q p u (fun v => σ.rem N 1 (a v) (b v)) := by
  apply TS.of_lower
  intro k hk
  induction k generalizing q m n s t a b p u with
  | zero => rw [Nat.cast_zero]; exact σ.rem_base ha hb h
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have hk₁ := le_trans le_add_self hk
    have hk₀ := le_trans le_self_add hk
    refine (σ.rem_base ha hb h).succ ?_ (σ.rem_step ha hb hk₁ N)
    refine (ih (ha.dt hk) (hb.lower hk₀) ?_ le_rfl).add
      (ih (ha.lower hk₀) (hb.dt hk) ?_ le_rfl)
    · intro w hw
      obtain ⟨_, _, _, _, h₁, h₂, hp, hu⟩ := h w hw
      exact ⟨_, _, _, _, (h₁.dt hk).congr (ha.dt_pds hk₁ _ le_top), h₂.lower hk₀,
        by linarith only [hp], (hu.mul_right T.scale).congr (Ev.all (mul_right_comm ..))⟩
    · intro w hw
      obtain ⟨_, _, _, _, h₁, h₂, hp, hu⟩ := h w hw
      exact ⟨_, _, _, _, h₁.lower hk₀, (h₂.dt hk).congr (hb.dt_pds hk₁ _ le_top),
        by linarith only [hp], (hu.mul_right T.scale).congr (Ev.all (mul_assoc ..))⟩

end Shift
end

open TimeAux RuleAux
open scoped Matrix.Norms.Elementwise

/-! ## Helpers for time identities on slices -/

variable {d : ℕ} {P : Plan d} {T : Clock} {q : ℕ∞} {m : ℝ} {s : ℋ ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℋ (ℝ → Symb d E)}

lemma ev_eqOn {E : Type} {a b : ℋ (ℝ → E)}
    (h : ∀ v : ℋ ℝ, Ev (v ∈ T.dom) → Ev (a v = b v)) :
    Ev (Set.EqOn a b T.dom) :=
  Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr (h v)

lemma cong_TS (ha : P.TS T q m s a)
    (h : ∀ v : ℋ ℝ, Ev (v ∈ T.dom) → Ev (a v = b v)) : P.TS T q m s b :=
  ha.congr (ev_eqOn h)

lemma dt_at (h : ∀ v : ℋ ℝ, Ev (v ∈ T.dom) → Ev (a v = b v))
    {v : ℋ ℝ} (hv : Ev (v ∈ T.dom)) : Ev (dt a v = dt b v) := by
  evt [ev_eqOn h, T.isOpen, hv] with h ho hv
  exact eqOn_dt ho h hv

lemma dt_S (ha : P.TS T q m s a) (hq : 1 ≤ q) (v : ℋ ℝ) (hv : Ev (v ∈ T.dom)) :
    P.S (m + T.cost) (s * T.scale) (dt a v) :=
  (ha.dt ((zero_add _).le.trans hq)).eval v hv

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma dt_entry {a : ℋ (ℝ → MS d ι κ)} (ha : P.TS T q m s a) (hq : 1 ≤ q)
    {v : ℋ ℝ} (hv : Ev (v ∈ T.dom)) :
    Ev (∀ i j, dt (fun v => entry (a v) i j) v = entry (dt a v) i j) := by
  evt [ha.dts_entry 1 (by simpa using hq), hv] with h hv
  exact h v hv

lemma ev_entry {a b : ℋ (MS d ι κ)}
    (h : ∀ i j, Ev (entry a i j = entry b i j)) : Ev (a = b) :=
  (ev_all.mpr fun i => ev_all.mpr (h i)).mono fun h => entry_ext h

lemma sum_TS {a : ℋ (ι → ℝ → Symb d E)} (ha : ∀ i, P.TS T q m s (a i)) :
    P.TS T q m s (fun v => ∑ i, a i v) :=
  cong_TS (Plan.TS.sum (u := Finset.univ) (fun i _ => ha i))
    (fun _ _ => Ev.all (Finset.sum_apply ..))

lemma dt_sum {a : ℋ (ι → ℝ → Symb d E)} (ha : ∀ i, P.TS T q m s (a i))
    (hq : 1 ≤ q) {v : ℋ ℝ} (hv : Ev (v ∈ T.dom)) :
    Ev (dt (fun v => ∑ i, a i v) v = ∑ i, dt (a i) v) := by
  evt [ev_all.mpr fun i => (ha i).hasDeriv hq, hv] with h hv
  funext z
  simp only [dt, Finset.sum_apply]
  exact (HasDerivAt.fun_sum (fun i _ => h i v hv z)).deriv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl
