module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist

-- internal

/-!
# Universal extension by cone moments

The universal extension theorem `Valid.eqIn_extend`, `Valid.extend_congr`, `extend_op`
and its supported counterpart `Valid.suppIn_trim`, `Valid.trim_eq`, `trim_op`. We follow
V, Appendix A.3.1:

* Reproduction formula: smooth low-passes by inward averaging;
  telescope a cubic in the low-pass with flat endpoints. Factor
  each increment as two band-passes ("synthesis" and "analysis").
* Insert the domain indicator between them. By inward sampling,
  the result on-domain is unchanged while globally (after localization)
  the result depends only on input values on-domain.
* This is bounded on Sobolev spaces: analysis into L² at each scale,
  with a square-summable envelope; masking (L² contraction); and
  synthesis. We use Torus.Solid to also get absolute convergence
  coefficientwise.
* Glue via smooth partition of unity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Price

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ComplexConjugate

-- begin internal

section
namespace RUniversal

open Torus Torus.ConeCover

variable {d : ℕ} {u v : D d} {s t : Set (X d)}

/-! ## Patch assembly

This infrastructure (gluing, bounds, locality on patch zones for stubs sampling
inward) also supports the intrinsic derivative criterion; see `Sob.R.Recover`.
-/

variable {k : ℕ}

def glue (c : ConeCover d) (f : Stub d → D d) : D d :=
  ∑ i, c.localize i (f (c.stub i))

def penalty (a : Stub d) (k : ℕ) : ℝ := a.r⁻¹ ^ (2*(k+1))

section Ops

variable {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E} {j l : ℝ}

theorem plus {f g : E → D d} {b c}
    (hf : S.Op j (tor d) l f b) (hg : S.Op j (tor d) l g c) :
    S.Op j (tor d) l (fun x => f x + g x) (b+c) where
  add hx hy := by rw [hf.add hx hy, hg.add hx hy, add_add_add_comm]
  smul z _ hx := by rw [hf.smul z hx, hg.smul z hx, smul_add]
  bd hx := by rw [add_mul]; exact (hf.bd hx).add (hg.bd hx)

theorem plus_all {n : ℕ} {f : Fin n → E → D d} {b}
    (h : ∀ i, S.Op j (tor d) l (f i) b) :
    S.Op j (tor d) l (fun x => ∑ i, f i x) (n*b) where
  add hx hy := by simp_rw [fun i => (h i).add hx hy, Finset.sum_add_distrib]
  smul z _ hx := by simp_rw [fun i => (h i).smul z hx, Finset.smul_sum]
  bd hx := by rw [mul_assoc]; simpa using HScale.bd_sum (p := Finset.univ) (fun i _ => (h i).bd hx)

def labor (d k) := (op_mulD_cBd d k).choose

theorem labor_pos (d k) : 0 < labor d k := (op_mulD_cBd d k).choose_spec.1

theorem glue_op (c : ConeCover d) (hl : |l| ≤ k) {f : Stub d → E → D d}
    {A} (ha : 0 < A) (h : ∀ a, S.Op j (tor d) l (f a) (A * penalty a k)) :
    S.Op j (tor d) l (fun x => glue c (fun a => f a x))
      (labor d k * A * c.loss k) := by
  have hc := c.one_le_cost k
  have hp : 0 < c.cost k := zero_lt_one.trans_le hc
  have hlabor := labor_pos d k
  have node i : S.Op j (tor d) l (fun x => c.localize i (f (c.stub i) x))
      ((labor d k * c.cost k ^ (k+1)) * (A * c.cost k ^ (2*(k+1)))) := by
    have hop : (tor d).Op l (tor d) l (c.localize i) (labor d k * c.cost k ^ (k+1)) :=
      (op_mulD_cBd d k).choose_spec.2 (c.weightD_cb i k) hl
    refine hop.comp ((h _).mono ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr (c.stub i).pos).le
      (c.inv_r_le_cost k i) _) ha.le
  refine (plus_all node).mono ?_
  refine (mul_le_mul_of_nonneg_right (c.N_le_cost k) (by positivity)).trans ?_
  calc _ = labor d k * A * c.cost k ^ (1 + (k+1) + 2*(k+1)) := by ring
       _ ≤ _ := by
         unfold loss
         exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hc
           (by omega : _ ≤ 1000 * (k+d+10))).trans
           (pow_le_pow_left₀ hp.le (c.cost_mono (by omega)) _)) (by positivity)

end Ops

theorem conj_sum {n} (f : Fin n → D d) :
    conjD (∑ i, f i) = ∑ i, conjD (f i) := by
  funext k
  simp [conjD]

theorem conj_glue (c : ConeCover d) {f g}
    (h : ∀ a, conjD (f a) = g a) :
    conjD (glue c f) = glue c g := by
  simp [glue, conj_sum, conjD_localize, h]

structure Match (s : Set (X d)) (u v : D d) : Prop where
  left : Slow u
  right : Slow v
  eqIn : EqIn u v s

namespace Match

variable {u' v' : D d} {a : Stub d}

theorem smaller (h : Match s u v) (hs : t ⊆ s) : Match t u v :=
  ⟨h.left, h.right, h.eqIn.mono hs⟩

theorem zero : Match s 0 0 := ⟨.zero, .zero, .refl _ _⟩

theorem smul (h : Match s u v) (z : ℂ) : Match s (z • u) (z • v) :=
  ⟨h.left.smul z, h.right.smul z, h.eqIn.smul z⟩

theorem add (h : Match s u v) (g : Match s u' v') : Match s (u+u') (v+v') :=
  ⟨h.left.add g.left, h.right.add g.right, h.eqIn.add g.eqIn h.left h.right g.left g.right⟩

theorem sum {n} {f g : Fin n → D d} (h : ∀ i, Match s (f i) (g i)) :
    Match s (∑ i, f i) (∑ i, g i) :=
  ⟨Slow.sum _ (fun i _ => (h i).left), Slow.sum _ (fun i _ => (h i).right),
    EqIn.sum _ (fun i _ => (h i).eqIn) (fun i _ => (h i).left) (fun i _ => (h i).right)⟩

end Match

def Reads (a : Stub d) (t s : Set (X d)) : Prop :=
  ∀ x ∈ cell t, ∀ z ∈ a.shifts, x + z ∈ cell s

theorem Match.low {a : Stub d} (h : Match s u v) (hr : Reads a t s) (n) :
    Match t (a.low n u) (a.low n v) := by
  have f := a.fast_low n h.left
  have g := a.fast_low n h.right
  exact ⟨f.slow, g.slow, (eqIn_syn_iff f.summable g.summable).mpr fun x hx =>
    a.low_local n h.left h.right h.eqIn x (hr x (interior_subset_cell t hx))⟩

theorem Match.prim {a : Stub d} (h : Match s u v) (hr : Reads a t s) (i) :
    Match t (a.prim i u) (a.prim i v) :=
  ⟨a.slow_prim _ h.left, a.slow_prim _ h.right, a.prim_local _ h.left h.right h.eqIn hr⟩

section Region
open scoped VPrice

variable (c : ConeCover d) (i : Fin c.N)

/-- The part of the domain within r of the patch support. -/
def zone (s : Set (X d)) (r : ℝ) : Set (X d) :=
  {x | x ∈ cell s ∧ ∃ z ∈ tsupport (c.weight i), dist x z < r}

theorem zone_cell (s r) : cell (zone c i s r) = zone c i s r := by
  refine subset_antisymm ?_ (subset_cell (isOpen_iff_forall_mem_open.mpr ?_))
  · rintro x ⟨l, hl⟩
    obtain ⟨h, z, hz, hx⟩ := interior_subset hl
    refine ⟨?_, _, (c.per i).tsupport.mem hz (-l), ?_⟩
    · simpa [step_neg] using (per_cell s).mem h (-l)
    · rw [step_neg]
      vprice only [hx]
  · rintro x ⟨h, z, hz, hx⟩
    exact ⟨cell s ∩ Metric.ball z r, fun _ hy => ⟨hy.1, z, hz, hy.2⟩,
      (isOpen_cell s).inter Metric.isOpen_ball, h, hx⟩

theorem zone_mono (s) {r r'} (h : r ≤ r') : zone c i s r ⊆ zone c i s r' :=
  fun _ ⟨h1, z, hz, hx⟩ => ⟨h1, z, hz, hx.trans_le h⟩

theorem reads_zone (hc : c.Valid s) {a : Stub d} (ha : a.shifts ⊆ (c.stub i).shifts)
    {r r'} (hr : r + a.size ≤ r') (hr' : r' ≤ 8 * (c.stub i).size) :
    Reads a (zone c i s r) (zone c i s r') := by
  unfold Reads
  rw [zone_cell, zone_cell]
  rintro x ⟨hx, z, hz, hxz⟩ y hy
  have dx : dist x z ≤ 8 * (c.stub i).size := by price only [hxz, hr, hr', a.size_pos]
  have dy : dist (x + y) z < r' := by vprice only [hxz, a.bound_shift hy, hr]
  refine ⟨hc i z hz x _ dx (dy.le.trans hr') (subset_closure hx) ?_, z, hz, dy⟩
  rw [add_sub_cancel_left]
  exact ha hy

theorem to_zone (h : Match s u v) (r) : Match (zone c i s r) u v :=
  ⟨h.left, h.right, h.eqIn.mono_cell (by rw [zone_cell]; exact fun _ hx => hx.1)⟩

theorem localize_match {r} (hr : 0 < r) (h : Match (zone c i s r) u v) :
    Match s (c.localize i u) (c.localize i v) := by
  refine ⟨c.slow_localize i h.left, c.slow_localize i h.right, fun f hf hs => ?_⟩
  rw [c.pair_localize _ h.left hf.fast, c.pair_localize _ h.right hf.fast]
  refine h.eqIn.pair_fast (c.fast_localize i hf.fast) ?_
  rw [funext (c.syn_localize i hf.fast.summable), hf.syn_fc, zone_cell]
  intro x hx
  refine ⟨hs (tsupport_mul_subset_right hx), x, ?_, by simpa⟩
  refine closure_mono ?_ hx
  exact fun y hy he => hy (by simp [he])

theorem glue_match {f g} (h : ∀ j,
    Match (zone c j s (c.stub j).size) (f (c.stub j)) (g (c.stub j))) :
    EqIn (glue c f) (glue c g) s :=
  (Match.sum fun j => localize_match c j (c.stub j).size_pos (h j)).eqIn

theorem glue_id (hu : Slow u) {f} (h : ∀ j,
    Match (zone c j s (c.stub j).size) (f (c.stub j)) u) :
    EqIn (glue c f) u s := by
  rw [← c.sum_localize hu]
  exact glue_match c (g := fun _ => u) h

end Region

/-! ## Extension layers -/

section Layer

open Torus.Stub

variable (a : Stub d) (s : Set (X d)) (n : ℕ)

def masked (u : D d) : X d → ℂ := (cell s).indicator (syn (a.ana n u))

theorem masked_integrable (hu : Slow u) : Integrable (masked a s n u) (μ d) :=
  (integrable_μ (continuous_syn (a.w_fast n hu).summable)).indicator
    (isOpen_cell s).measurableSet

theorem masked_bd (hu : Slow u) {A} (h : (tor d).Bd 0 (a.ana n u) A) :
    (tor d).Bd 0 (fc (masked a s n u)) A := by
  have ha := (a.w_fast n hu).summable
  refine (bd_fc_indicator (memLp_μ (continuous_syn ha) _) (isOpen_cell s).measurableSet).mono ?_
  rw [fc_syn ha]
  exact h.norm_le

theorem layer_add (hu : Slow u) (hv : Slow v) :
    a.layer s n (u+v) = a.layer s n u + a.layer s n v := by
  have eq : a.ana n (u+v) = a.ana n u + a.ana n v := funext fun _ => mul_add ..
  rw [layer, eq, syn_add (a.w_fast n hu).summable (a.w_fast n hv).summable, Pi.add_def, indicator_add]
  have e := fc_add (masked_integrable a s n hu) (masked_integrable a s n hv)
  exact (congrArg (a.synth n) e).trans (funext fun _ => mul_add ..)

theorem layer_smul (z : ℂ) (u : D d) :
    a.layer s n (z • u) = z • a.layer s n u := by
  have eq : a.ana n (z • u) = z • a.ana n u := funext fun _ => mul_left_comm ..
  rw [layer, eq, syn_smul, Pi.smul_def, indicator_const_smul, fc_smul]
  exact funext fun _ => mul_left_comm ..

theorem conj_layer (u : D d) : conjD (a.layer s n u) = a.layer s n (conjD u) := by
  have pn ξ : a.prev n (-ξ) = conj (a.prev n ξ) := by
    cases n <;> simp [prev, sym_neg]
  have ea : a.ana n (conjD u) = conjD (a.ana n u) := by
    funext k
    simp [ana, conjD, anaSym, lat_neg, sym_neg, pn]
  have es w : conjD (a.synth n w) = a.synth n (conjD w) := by
    funext k
    simp [synth, conjD, synthSym, map_ofNat, lat_neg, sym_neg, pn]
  rw [layer, layer, es, ea, syn_conjD, ← fc_conj]
  congr 2
  funext x
  by_cases hx : x ∈ cell s <;> simp [hx]

def prevLow (u : D d) : D d := fun k => a.prev n (lat k) * u k

theorem Match.prevLow (h : Match s u v) (hr : Reads a t s) :
    Match t (prevLow a n u) (prevLow a n v) := by
  cases n with
  | zero =>
    have eq w : prevLow a 0 w = 0 := funext fun _ => zero_mul _
    rw [eq, eq]
    exact .zero
  | succ n => exact h.low hr n

theorem synth_eq (w : D d) :
    a.synth n w =
      (3 : ℂ) • (a.low n w + prevLow a n w) +
      (-2 : ℂ) • (a.low n (a.low n w + prevLow a n w) + prevLow a n (prevLow a n w)) := by
  funext k
  simp only [synth, synthSym, Pi.add_apply, Pi.smul_apply, smul_eq_mul, low, prevLow]
  ring

theorem synth_match {T} (hst : T ⊆ t) (hr : Reads a T t) (hr' : Reads a t s)
    (h : Match s u v) :
    Match T (a.synth n u) (a.synth n v) := by
  have p := Match.prevLow a s n h hr'
  have z := (h.low hr' n).add p
  rw [synth_eq, synth_eq]
  exact ((z.smaller hst).smul _).add (((z.low hr n).add (Match.prevLow a t n p hr)).smul _)

end Layer

/-! ## Solid convergence

Absolute square estimates: analysis to a square envelope,
mask by the indicator (an L² contraction), synthesize by
the same near-diagonal square bound.
-/

section Convergence

open DyadicEnvelope

theorem tail_weight {x j : ℝ} (hx : 0 < x) (hj : |j| ≤ k) (n : ℕ) :
    near n x ^ (k+1) ≤ x ^ (-j) * (near n x * ((2 : ℝ)^n)^j) := by
  have h₁ : near n x ≤ x / 2^n := min_le_left ..
  have h₂ : near n x ≤ 2^n / x := min_le_right ..
  price +logs only [near_pos hx n, h₁, h₂, hx, hj, near_le_one hx n]

theorem solid_layers (d k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (s : Set (X d)) ⦃j : ℝ⦄, |j| ≤ k →
      ∀ ⦃u A⦄, (tor d).Bd j u A →
        Solid j (fun n => a.layer s n u) (C * penalty a k * A) := by
  obtain ⟨B, hB, analyse⟩ := Stub.analysis d (k+1)
  obtain ⟨C, hC, decay⟩ := Stub.synthSym_val_decay d (k+1)
  obtain ⟨D, hD, env⟩ := envelope_near (δ := 1) zero_lt_one
  simp only [Real.rpow_one] at env
  refine ⟨C*D*B, by positivity, ?_⟩
  intro a s j hj u A hu
  obtain ⟨e, he, bd⟩ := analyse a hu
  let p n := fc (masked a s n u)
  have row (n) : SqEnvelope (fun l => ((2 : ℝ)^n)^j * ‖p n l‖) (e n) := by
    have b := profile_sq (masked_bd a s n hu.has.slow (bd n 0 (by simpa)))
    have b' := b.const_mul (show 0 ≤ ((2 : ℝ)^n)^j by positivity)
    rw [← mul_assoc, ← Real.rpow_add (by positivity), zero_sub, add_neg_cancel, Real.rpow_zero,
      one_mul] at b'
    simpa only [profile, Real.rpow_zero, one_mul] using b'
  obtain ⟨f, hf, col⟩ := he.swap _ row
  let L := C / a.r^(k+1)
  have hL : 0 < L := div_pos hC (pow_pos a.pos _)
  rw [show C*D*B * penalty a k * A = L * D * (B / a.r^(k+1) * A) by
    simp only [penalty, two_mul, pow_add, L, div_eq_mul_inv, inv_pow]; ring]
  refine ⟨_, hf.const_mul (by positivity), fun l => ?_⟩
  rw [mul_assoc L, ← mul_assoc]
  have hp := wt_pos l
  refine ((env _ hp).sumBd_mul (col l)).scale (by positivity) fun n => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (near_pos hp n).le (by positivity))]
  change ‖a.synthSym n _ * p n l‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (decay a n (lat l)) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail_weight hp hj n) hL.le)
    (norm_nonneg _)).trans ?_
  exact le_of_eq (by ring)

def rate (d k) := (solid_layers d k).choose

theorem rate_pos (d k) : 0 < rate d k := (solid_layers d k).choose_spec.1

variable (a : Stub d) (s : Set (X d))

theorem layers_op {j : ℝ} (hj : |j| ≤ k) :
    (tor d).Op j (tor d) j (a.layers s) (rate d k * penalty a k) := by
  have h := (solid_layers d k).choose_spec.2 a s hj
  exact {
    bd := fun hu => (h hu).bd
    smul := fun z u _ => by
      funext l
      simp [Stub.layers, layer_smul, tsum_mul_left]
    add := fun {u v} hu hv => by
      funext l
      simp_rw [Stub.layers, Pi.add_apply, layer_add _ _ _ hu.slow hv.slow]
      exact ((h hu.bd).summable l).tsum_add ((h hv.bd).summable l)
  }

theorem solid (hu : Slow u) : ∃ j A, Solid j (fun n => a.layer s n u) A := by
  obtain ⟨j, hj⟩ := hu.reg
  exact ⟨j, _, (solid_layers d ⌈|j|⌉₊).choose_spec.2 a s (Nat.le_ceil _) hj.bd⟩

theorem layers_match {r t} (hu : Slow u) (hv : Slow v)
    (h : ∀ n, Match r (a.layer s n u) (a.layer t n v)) :
    Match r (a.layers s u) (a.layers t v) := by
  obtain ⟨_, _, f⟩ := solid a s hu
  obtain ⟨_, _, g⟩ := solid a t hv
  refine ⟨f.bd.has.slow, g.bd.has.slow, fun p hp hs => ?_⟩
  unfold Stub.layers
  rw [f.pair (hp.has _), g.pair (hp.has _)]
  exact tsum_congr fun n => (h n).eqIn p hp hs

theorem conj_layers (u : D d) : conjD (a.layers s u) = a.layers s (conjD u) := by
  funext l
  simp [Stub.layers, ← conj_layer, conjD, Complex.conj_tsum]

/-- Telescope in the absence of a mask. -/
theorem reproduce (hu : Slow u) : a.layers univ u = u := by
  funext l
  let f (z : ℂ) := (3*z^2-2*z^3) * u l
  let g n := f (a.prev n (lat l))
  have diff n : a.layer univ n u l = g (n+1) - g n := by
    rw [Stub.layer, cell_univ, indicator_univ, (a.w_fast n hu).fc_syn]
    change _ = f (a.sym n (lat l)) - _
    simp only [Stub.synth, Stub.synthSym, Stub.ana, Stub.anaSym, g, f]
    ring
  obtain ⟨_, _, hs⟩ := solid a univ hu
  have h := (hs.summable l).hasSum.tendsto_sum_nat
  have g0 : g 0 = 0 := by simp [g, f, Stub.prev]
  simp_rw [diff, Finset.sum_range_sub, g0, sub_zero] at h
  have lim : Tendsto g atTop (nhds (f 1)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact ((show Continuous f from by unfold f; fun_prop).tendsto 1).comp (a.tendsto_sym _)
  unfold Stub.layers
  simp_rw [diff]
  refine (tendsto_nhds_unique h lim).trans ?_
  norm_num [f]

end Convergence

/-! ## Locality of the masked layers -/

section Locality

variable {c : ConeCover d} (i : Fin c.N)

/-- Synthesis samples at most two shifts, enlarging the patch accordingly.
So if the masked inputs agree on an enlarged patch for every layer,
the output distributions agree. -/
theorem layers_zone {r} (hc : c.Valid r) (hu : Slow u) (hv : Slow v)
    (he : ∀ n, EqOn (masked (c.stub i) s n u) (masked (c.stub i) t n v)
      (zone c i r (3 * (c.stub i).size))) :
    Match (zone c i r (c.stub i).size)
      ((c.stub i).layers s u) ((c.stub i).layers t v) := by
  have hp := (c.stub i).size_pos
  refine layers_match _ _ hu hv (fun n =>
    synth_match _ (zone c i r (3 * (c.stub i).size)) n
      (zone_mono c i r (show _ ≤ 2 * (c.stub i).size by price only [hp]))
      (reads_zone c i hc Subset.rfl (by price only) (by price only [hp]))
      (reads_zone c i hc Subset.rfl (by price only) (by price only [hp]))
      ⟨slow_fc _, slow_fc _, (eqIn_fc_iff (masked_integrable _ _ _ hu)
        (masked_integrable _ _ _ hv)).mpr ?_⟩)
  rw [zone_cell]
  exact Eventually.of_forall (fun _ hx => he n hx)

end Locality

variable (c : ConeCover d) (s : Set (X d)) (k : ℕ) {j : ℝ}

theorem extend_est (hj : |j| ≤ k) :
    (tor d).Op j (tor d) j (c.extend s) (labor d k * rate d k * c.loss k) :=
  glue_op c hj (rate_pos ..) (fun a => layers_op a s hj)

end RUniversal
end

-- end internal

/-! ## Universal extension theorem -/

public section
namespace Torus.ConeCover

open RUniversal -- internal

variable {d : ℕ}

/-- A constant depending only on d and k controlling extension bounds at orders |s|≤k. -/
def extConst (d k : ℕ) : ℝ := /-impl-/
  1 + labor d k * rate d k

theorem one_le_extConst (d k : ℕ) : 1 ≤ extConst d k := /-impl-/
  le_add_of_nonneg_right (mul_pos (labor_pos ..) (rate_pos ..)).le

section Bounds

variable (c : ConeCover d) (s : Set (X d))

theorem extend_op (k : ℕ) {j : ℝ} (hj : |j| ≤ k) :
    (tor d).Op j (tor d) j (c.extend s) (extConst d k * c.loss k) := /-impl-/
  (extend_est c s k hj).mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (zero_le_one.trans (c.one_le_loss k)))

theorem extend_zero : c.extend s 0 = 0 := /-impl-/ by
  exact (extend_op c s 0 (j := 0) (by simp)).zero

theorem extend_add {u v : D d} (hu : Slow u) (hv : Slow v) :
    c.extend s (u + v) = c.extend s u + c.extend s v := /-impl-/ by
  obtain ⟨j, hj, hj'⟩ := hu.reg.common hv.reg
  exact (extend_op c s _ (Nat.le_ceil _)).add hj hj'

theorem extend_smul (z : ℂ) {u : D d} (hu : Slow u) :
    c.extend s (z • u) = z • c.extend s u := /-impl-/ by
  obtain ⟨j, hj⟩ := hu.reg
  exact (extend_op c s _ (Nat.le_ceil _)).smul z hj

theorem extend_sub {u v : D d} (hu : Slow u) (hv : Slow v) :
    c.extend s (u - v) = c.extend s u - c.extend s v := /-impl-/ by
  obtain ⟨j, hj, hj'⟩ := hu.reg.common hv.reg
  exact (extend_op c s _ (Nat.le_ceil _)).sub hj hj'

-- Uniform API on slow inputs; in fact conjugation commutes unconditionally.

theorem conjD_extend {u : D d} (_hu : Slow u) :
    conjD (c.extend s u) = c.extend s (conjD u) := /-impl-/
  conj_glue c fun a => conj_layers a s u

theorem slow_extend {u : D d} (hu : Slow u) : Slow (c.extend s u) := /-impl-/ by
  obtain ⟨j, hj⟩ := hu.reg
  exact ((extend_op c s _ (Nat.le_ceil _)).has hj).slow

theorem trim_op (k : ℕ) {j : ℝ} (hj : |j| ≤ k) :
    (tor d).Op j (tor d) j (c.trim s) (extConst d k * c.loss k) := /-impl-/ by
  have h := extend_est (-c) (outside s) k hj
  rw [loss_neg] at h
  unfold trim
  exact {
    add := fun hx hy => by rw [h.add hx hy, add_sub_add_comm]
    smul := fun z _ hx => by rw [h.smul z hx, smul_sub]
    bd := fun hx => by
      refine (hx.sub (h.bd hx)).mono ?_
      rw [extConst, add_mul, one_mul, add_mul]
      exact add_le_add (le_mul_of_one_le_left hx.nonneg (c.one_le_loss k)) le_rfl
  }

theorem slow_trim {u : D d} (hu : Slow u) : Slow (c.trim s u) := /-impl-/
  hu.sub ((-c).slow_extend _ hu)

end Bounds

namespace Valid

variable {c : ConeCover d} {s : Set (X d)} {u v : D d}

/-- Inside, masking does not affect reproduction. -/
theorem eqIn_extend (h : c.Valid s) (hu : Slow u) : EqIn (c.extend s u) u s := /-impl-/ by
  refine glue_id c hu (f := fun a => a.layers s u) fun j => ?_
  have m := layers_zone j (s := s) (t := univ) h hu hu
    (fun n _ hx => by simp [masked, hx.1, cell_univ])
  rwa [reproduce _ hu] at m

/-- Globally, masking removes dependence on the exterior. -/
theorem extend_congr (h : c.Valid s) (hu : Slow u) (hv : Slow v) (he : EqIn u v s) :
    c.extend s u = c.extend s v := /-impl-/ by
  refine eqIn_univ.mp (glue_match c (f := fun a => a.layers s u)
    (g := fun a => a.layers s v) fun j => layers_zone j c.valid_univ hu hv fun n x hx => ?_)
  by_cases hxs : x ∈ cell s
  · rw [masked, masked, indicator_of_mem hxs, indicator_of_mem hxs]
    apply (c.stub j).w_local n hu hv he x
    have hp := (c.stub j).size_pos
    have step := reads_zone c j h Subset.rfl
      (r := 3 * (c.stub j).size) (by price only [hp]) le_rfl
    unfold Reads at step
    rw [zone_cell, zone_cell] at step
    exact fun z hz => (step x ⟨hxs, hx.2⟩ z hz).1
  · simp [masked, hxs]

theorem extend_extend (h : c.Valid s) (hu : Slow u) :
    c.extend s (c.extend s u) = c.extend s u :=
  h.extend_congr (c.slow_extend s hu) hu (h.eqIn_extend hu)

theorem suppIn_trim (h : c.Valid s) (hu : Slow u) : SuppIn (c.trim s u) s := /-impl-/ by
  exact (eqIn_sub_zero hu ((-c).slow_extend _ hu)).mpr (h.neg.eqIn_extend hu).symm

theorem trim_eq (h : c.Valid s) (hu : Slow u) (hs : SuppIn u s) : c.trim s u = u := /-impl-/ by
  rw [trim, h.neg.extend_congr hu .zero hs, extend_zero, sub_zero]

theorem trim_trim (h : c.Valid s) (hu : Slow u) : c.trim s (c.trim s u) = c.trim s u :=
  h.trim_eq (c.slow_trim s hu) (h.suppIn_trim hu)

end Valid
end Torus.ConeCover

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
