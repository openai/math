module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Division
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Steps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Perturbations in wall correction

Tools toward the correction (ADS `aexit`, launch theorem, constraint
correction, also SB ADg). See `Steps` and `Matter`. With these tools we
combine the correction steps into a single result at the end.

* Second-order terms in Q:
  * Estimates version of `order_remainder`.
  * Pencil version with factored remainder smooth in the pencil
    parameter. This will allow factoring out a high power of z and
    obtaining an Euler defect smooth across the wall, even using
    genuine linear pencils, not tangencies to a solution manifold.
* Regularity at the wall; time shifts.
* Bookkeeping of estimates close to empty.

Traits such as `ByEmpty` here describe hyperpoints individually.
Typically all hyperpoints in a strip will satisfy such a trait.
This is an external statement as it involves e.g. all standard jet
orders. Internal consequences like `Valid` then transfer to ordinary
statements throughout a strip, *uniformly*, by the ultrapower rules.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Canvas
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open Ultra

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section Chord

variable {v : F → G} {y : F}

theorem cd_chord (hv : ContDiffAt ℝ ∞ v y) :
    ContDiffAt ℝ ∞ (chord v) (y, y) := by
  refine contDiffAt_chord (fun z hz => ?_) (by simp)
  rw [segment_same, mem_singleton_iff] at hz
  exact hz.symm ▸ hv.of_le (by simp)

variable [CompleteSpace G]

theorem chord_eq (hv : ContDiffAt ℝ ∞ v y) :
    ∀ᶠ q in 𝓝 (y, y), chord v q (q.1 - q.2) = v q.1 - v q.2 := by
  refine eventually_chord_apply_sub (fun z hz => ?_)
  rw [segment_same, mem_singleton_iff] at hz
  exact hz.symm ▸ hv.of_le (by simp)

/-- Remainder in increment `a • d`, with `a^2` factored out. -/
def secondTerm (v : F → G) (x : F) (a : ℝ) (d : F) : G :=
  chord (chord v) ((x + a • d, x), (x, x)) (d, 0) d

theorem secondTerm_eq {f d : E → F} {a : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hd : ContDiffAt ℝ ∞ d x)
    (ha : ContDiffAt ℝ ∞ a x) (haz : a x = 0)
    (hv : ContDiffAt ℝ ∞ v (f x)) :
    ContDiffAt ℝ ∞ (fun q => secondTerm v (f q) (a q) (d q)) x ∧
    ∀ᶠ q in 𝓝 x, v (f q + a q • d q) - v (f q) - a q • fderiv ℝ v (f q) (d q)
      = a q ^ 2 • secondTerm v (f q) (a q) (d q) := by
  have h₁ : ContDiffAt ℝ ∞ (fun q => (f q + a q • d q, f q)) x :=
    (hf.add (ha.smul hd)).prodMk hf
  have h₂ := h₁.prodMk (hf.prodMk hf)
  have hcv := cd_chord hv
  constructor
  · refine (((ContDiffAt.comp _ ?_ h₂).clm_apply (hd.prodMk contDiffAt_const)).clm_apply hd)
    simpa only [haz, zero_smul, add_zero] using cd_chord hcv
  have hc₁ := h₁.continuousAt.tendsto
  have hc₂ := h₂.continuousAt.tendsto
  rw [haz, zero_smul, add_zero] at hc₁ hc₂
  filter_upwards [hc₁.eventually (chord_eq hv), hc₂.eventually (chord_eq hcv)] with q h₃ h₄
  have e : (f q + a q • d q, f q) - (f q, f q) = a q • (d q, (0 : F)) :=
    Prod.ext (add_sub_cancel_left _ _) ((sub_self _).trans (smul_zero _).symm)
  rw [e, map_smul, chord_diag] at h₄
  rw [← h₃, add_sub_cancel_left, map_smul, ← smul_sub, ← sub_apply,
    ← h₄, smul_apply, pow_two, mul_smul]
  rfl

theorem Couple.remainder {f g c : Hy (E → F)} {f₀ : E → F} {x : Hy E} {x₀ : E}
    {b : Budget} {A B : Hy ℝ} (h : Couple b A f g f₀ x x₀)
    (hf : Couple b B f c f₀ x x₀) (hg : Couple b B g c f₀ x x₀)
    (hv : ContDiffAt ℝ ∞ v (f₀ x₀)) :
    AllJetAt b (B * A) (fun q => v (f q) - v (g q) - fderiv ℝ v (c q) (f q - g q)) x := by
  have he := (hf.prodMk hg).post (cd_chord hv)
  refine (he.cost.clm_apply h.cost).congr ?_
  have him := h.left.near.prodMk h.right.near
  filter_upwards [(h.left 0).cd, (h.right 0).cd,
    him.ev (eventually_eventually_nhds.mpr (chord_eq hv))] with i hf hg hi
  filter_upwards [(hf.prodMk hg).continuousAt.eventually hi] with q hq
  rw [Pi.sub_apply, Pi.sub_apply, chord_diag, sub_apply, ← hq]

end Chord

section

variable [Canvas.API] [CoreAPI]

theorem Couple.Q_remainder {b : Budget} {A B : Hy ℝ} {f g c : Hy Tensor} {f₀ : Tensor}
    {p : Hy (V 4)} {p₀ : V 4} (h : Couple b A f g f₀ p p₀)
    (hf : Couple b B f c f₀ p p₀) (hg : Couple b B g c f₀ p p₀)
    (hsf : Ev (Smooth f p)) (hsg : Ev (Smooth g p)) (hd : (f₀ p₀).det ≠ 0) :
    AllJetAt b (B * A) (WC.Q f - WC.Q g - lin c (f - g)) p := by
  have hs : Smooth (Function.uncurry op) (WC.pack f₀ p₀) :=
    CoreAPI.smooth_op p₀ _ hd
  refine (h.pack.remainder hf.pack hg.pack hs.cd).congr ?_
  have hc := hf.pack.right
  filter_upwards [hsf, hsg, (hc 0).cd, hc.near.ev hs.eventually] with i hf hg hc hs
  filter_upwards [hf.eventually, hg.eventually, hc.continuousAt.eventually hs.eventually]
    with q hf hg hs
  rw [Pi.sub_apply, pack_sub hf hg, lin_eq hs]
  rfl

end

/-! ### Pencil expansion -/

section Pencil

open Ext

theorem cd_adjust {g h : E → Mat 4 4} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x) (hd : (g x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => adjust (g y) (h y)) x := by
  unfold adjust EE.rev EE.pair
  refine hh.sub ((contDiffAt_const.mul ?_).fun_smul hg)
  exact .sum fun i _ => .sum fun j _ => ((hg.matrix_inv hd).matrix_elem i j).mul (hh.matrix_elem i j)

theorem adjust_smul (g : Mat 4 4) (a : ℝ) (T : Mat 4 4) :
    adjust g (a • T) = a • adjust g T := by
  have h : EE.pair g⁻¹ (a • T) = a * EE.pair g⁻¹ T := by
    simp only [EE.pair, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum]
  unfold adjust EE.rev
  rw [h, smul_sub, smul_smul, mul_left_comm _ a]

/-- Remainder in Q with the square of (parameter times z³)
factored out. -/
def pencilTerm (g h : Tensor) (x : ℝ × V 4) : Mat 4 4 :=
  secondTerm (Function.uncurry op) (pack g x.2) (x.1 * z x.2 ^ 3)
    (0, peel 3 (jet h) x.2)

variable [Canvas.API] [CoreAPI] {g h : Tensor} {p : V 4}

theorem pencilTerm_eq (hg : MetricHere g p) (hh : Thick 3 h p) :
    ContDiffAt ℝ ∞ (pencilTerm g h) (0, p) ∧
    ∀ᶠ x in 𝓝 ((0 : ℝ), p), Q (g + x.1 • h) x.2 - Q g x.2 - x.1 • lin g h x.2
      = (x.1 * z x.2 ^ 3) ^ 2 • pencilTerm g h x := by
  have hf := hg.smooth.pack.cd.comp ((0 : ℝ), p) contDiffAt_snd
  have hd := hh.jet.smooth_peel.cd.comp ((0 : ℝ), p) contDiffAt_snd
  have ha := contDiffAt_fst.mul ((smooth_z.cd.comp ((0 : ℝ), p) contDiffAt_snd).pow 3)
  obtain ⟨hc, he⟩ := secondTerm_eq hf (contDiffAt_const.prodMk hd) ha (zero_mul _) hg.pack_op.cd
  refine ⟨hc, ?_⟩
  filter_upwards [he, (continuousAt_snd (p := ((0 : ℝ), p))).eventually
    (hg.eventually.and hh.eventually)] with x he hx
  have e : (x.1 * z x.2 ^ 3) • ((0 : V 4), peel 3 (jet h) x.2) = x.1 • increment h x.2 := by
    rw [mul_smul]
    congr 1
    rw [Prod.smul_mk, smul_zero, hx.2.jet.smul_peel]
    rfl
  have ef : pack g x.2 + x.1 • increment h x.2 = pack (g + x.1 • h) x.2 := by
    rw [pack, pack, increment, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
      jet_add hx.1.smooth (hx.2.smooth.const_smul _), jet_smul]
  simp only [Function.comp_apply] at he
  rw [e, ef, ← map_smul, e, map_smul] at he
  rw [lin_eq hx.1.pack_op]
  exact he

/-- Smooth extension of z⁻² times the physical Ricci error along a
pencil, for solutions of the ordinary and linearized equations with
pencil direction third-order at the wall. -/
def pencilEuler (g h : Tensor) (t : ℝ) : Tensor :=
  fun p => t ^ 2 • z p ^ 2 • adjust ((g + t • h) p) (pencilTerm g h (t, p))

omit [Canvas.API] [CoreAPI] in
theorem pencilEuler_zero : pencilEuler g h 0 p = 0 := by
  rw [pencilEuler, pow_two, mul_zero, zero_smul]

theorem pencilEuler_cd (hg : MetricHere g p) (hh : Thick 3 h p) :
    ContDiffAt ℝ ∞ (Function.uncurry (pencilEuler g h)) (0, p) ∧
    HasDerivAt (fun t => pencilEuler g h t p) 0 0 := by
  have ha : ContDiffAt ℝ ∞ (fun x : ℝ × V 4 => (g + x.1 • h) x.2) (0, p) :=
    (hg.cd.comp (0, p) contDiffAt_snd).add
      (contDiffAt_fst.smul (hh.smooth.cd.comp (0, p) contDiffAt_snd))
  have hd := cd_adjust ha (pencilTerm_eq hg hh).1 (by simpa using hg.det)
  have he := ((smooth_z.cd.comp ((0 : ℝ), p) contDiffAt_snd).pow 2).fun_smul hd
  refine ⟨(contDiffAt_fst.pow 2).smul he, ?_⟩
  have hf := (he.comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h := (hasDerivAt_pow 2 (0 : ℝ)).smul hf.hasDerivAt
  simpa [pencilEuler] using! h

theorem pencilEuler_eq (hg : MetricHere g p) (hh : IsTensor h p) (ht : Thick 3 h p) :
    ∀ᶠ x : ℝ × V 4 in 𝓝 ((0 : ℝ), p), z x.2 ≠ 0 → Q g x.2 = 0 → lin g h x.2 = 0 →
      err (g + x.1 • h) x.2 = z x.2 ^ 2 • pencilEuler g h x.1 x.2 := by
  have ha : ContDiffAt ℝ ∞ (fun x : ℝ × V 4 => (g + x.1 • h) x.2) (0, p) :=
    (hg.cd.comp (0, p) contDiffAt_snd).add
      (contDiffAt_fst.smul (hh.cd.comp (0, p) contDiffAt_snd))
  filter_upwards [(pencilTerm_eq hg ht).2,
    ha.matrix_det.continuousAt.eventually_ne (by simpa using hg.det),
    continuousAt_snd.eventually hg.eventually, continuousAt_snd.eventually hh.eventually]
    with x e hd hg hh hz hv hl
  have hm : MetricHere (g + x.1 • h) x.2 := ⟨hg.toIsTensor.add (hh.const_smul _), hd⟩
  rw [hv, hl, smul_zero, sub_zero, sub_zero] at e
  apply smul_right_injective _ (pow_ne_zero 2 hz)
  beta_reduce
  erw [← CoreAPI.ricci_Q hm hz, e, adjust_smul, pencilEuler, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

end Pencil

variable {g h : Tensor} {p : V 4}

/-! ### Change of time center

We have several time centering conventions (launches, anchor
at launch time, or epoch for long evolution).
-/

section Shift

/-- Coordinate time translation; `shift` precomposes with it. -/
def tick (b : ℝ) (p : V 4) : V 4 := p + tx b 0

theorem tick_time (b : ℝ) (p : V 4) : tick b p 0 = p 0 + b :=
  congrArg (p 0 + ·) (tx_zero ..)

theorem tick_sp (b : ℝ) (p : V 4) : sp (tick b p) = sp p := by
  rw [tick, sp_add, sp_tx, add_zero]

theorem tick_χ (b : ℝ) (p : V 4) : χ (tick b p) = χ p :=
  congrArg rad (tick_sp ..)

theorem tick_zero (p : V 4) : tick 0 p = p := by rw [tick, tx_zero_zero, add_zero]

theorem tick_tick (b c : ℝ) (p : V 4) : tick c (tick b p) = tick (b + c) p := by
  rw [tick, tick, tick, add_assoc, ← tx_add, add_zero]

theorem tick_neg (b : ℝ) (p : V 4) : tick (-b) (tick b p) = p := by
  rw [tick_tick, add_neg_cancel, tick_zero]

theorem tick_neg' (b : ℝ) (p : V 4) : tick b (tick (-b) p) = p := by
  rw [tick_tick, neg_add_cancel, tick_zero]

variable {b : ℝ}

theorem smooth_tick : Smooth (tick b) p :=
  smooth_id.add smooth_const

theorem z_tick (b : ℝ) (p : V 4) : z (tick b p) = z p := by
  rw [z_eq, z_eq, tick_sp]

theorem pd_tick (f : V 4 → F) (i : Fin 4) :
    pd i (fun p => f (tick b p)) = fun p => pd i f (tick b p) := by
  funext p
  simp only [pd, tick, fderiv_comp_add_right]

theorem op_tick (b : ℝ) (p : V 4) : op (tick b p) = op p := by
  have h₁ (i) : (fun p => pd i z (tick b p)) = pd i z := by
    rw [← pd_tick, show (fun p => z (tick b p)) = z from funext (z_tick b)]
  have h₂ (i j) : pd i (pd j z) (tick b p) = pd i (pd j z) p := by
    have h := pd_tick (b := b) (pd j z) i
    rw [h₁] at h
    exact congrFun h.symm p
  have h₃ : dz (tick b p) = dz p := funext fun i => congrFun (h₁ i) p
  funext j
  simp only [op, hess, z_tick, h₂, h₃]

theorem shift_apply (b : ℝ) (g : Tensor) (p : V 4) :
    shift b g p = g (tick b p) := rfl

theorem jet_tick (b : ℝ) (g : Tensor) (p : V 4) :
    jet (shift b g) p = jet g (tick b p) := by
  have h (h : Tensor) (i : Fin 4) : pd i (shift b h) = shift b (pd i h) := pd_tick h i
  simp only [jet, h, shift_apply, z_tick]

theorem Q_shift (b : ℝ) (g : Tensor) : Q (shift b g) = shift b (Q g) := by
  funext p
  rw [shift_apply, Q, Q, jet_tick, op_tick]

theorem shift_sub (b : ℝ) (g h : Tensor) : shift b (g - h) = shift b g - shift b h := rfl

theorem shift_neg (b : ℝ) (g : Tensor) : shift (-b) (shift b g) = g := by
  funext p
  rw [shift_apply, shift_apply, tick_neg']

theorem shift_neg' (b : ℝ) (g : Tensor) : shift b (shift (-b) g) = g := by
  funext p
  rw [shift_apply, shift_apply, tick_neg]

theorem basic_shift (hg : Basic 1 ∞ g (tick b p)) : Basic 1 ∞ (shift b g) p :=
  ⟨hg.pos, hg.low, hg.high, by simpa only [tick_sp] using hg.mem,
    Smooth.comp hg.near_cd smooth_tick, smooth_tick.continuousAt.eventually hg.near_sliced⟩

theorem normalized_shift (hg : Normalized g (tick b p)) : Normalized (shift b g) p := by
  simpa only [Normalized, Induces, tick_sp, shift_apply] using hg

theorem jnorm_shift (k : ℕ) : jnorm k (shift b g) p = jnorm k g (tick b p) :=
  jnorm_comp_add_right k g _ _

theorem compatible_shift (hg : Compatible g (tick b p)) : Compatible (shift b g) p := by
  intro hp k
  rw [Q_shift, jnorm_shift]
  exact hg (by rw [tick_χ, hp]) k

theorem onShell_shift (hg : OnShell g (tick b p)) : OnShell (shift b g) p := by
  rwa [OnShell, Q_shift]

theorem hem_shift (hg : Hem g (tick b p)) : Hem (shift b g) p := by
  intro hp
  rw [← shift_emptyMetric b, ← shift_sub]
  exact (hg (by rw [tick_χ, hp])).comp smooth_tick.cd

theorem tends_shift {ι : Type*} {l : Filter ι} {G : ι → Tensor}
    (hg : TendsCAt ∞ l G g (tick b p)) :
    TendsCAt ∞ l (fun i => shift b (G i)) (shift b g) p :=
  smooth_tick.cd.tendsCAt.andThen hg

theorem all_shift {b : Budget} {A t : Hy ℝ} {g : Hy Tensor} {p : Hy (V 4)}
    (hg : AllJetAt b A g (tick t p)) : AllJetAt b A (shift t g) p := by
  intro k
  constructor
  · filter_upwards [(hg k).cd] with i hi
    exact hi.comp p (smooth_tick.cd_nat k)
  · simp only [jnorm_shift]
    exact (hg k).bound

theorem all_shift_sub_empty {b : Budget} {A t : Hy ℝ} {g : Hy Tensor} {p : Hy (V 4)}
    (hg : AllJetAt b A (g - emptyMetric) (tick t p)) :
    AllJetAt b A (shift t g - emptyMetric) p := by
  simpa only [shift_sub, shift_emptyMetric] using all_shift hg

end Shift

/-! ### Basic and valid compact metrics -/

theorem χ_basic (hg : Basic 1 ∞ g p) : χ p ≤ π / 2 := (one_mul _).symm.trans_le hg.mem

theorem tensor_basic (hg : Basic 1 ∞ g p) : IsTensor g p :=
  ⟨hg.near_cd, hg.near_sliced.mono fun _ h => h.isSymm⟩

theorem metric_basic (hg : Basic 1 ∞ g p) : MetricHere g p :=
  ⟨tensor_basic hg, hg.sliced.det_ne⟩

theorem IsTensor.basic (hg : IsTensor g p) (hp : χ p ≤ π / 2) (hs : Sliced (g p)) :
    Basic 1 ∞ g p :=
  ⟨one_pos, by decide, le_rfl, (one_mul _).trans_le hp, hg.smooth, by
    filter_upwards [hg.symm, hg.smooth.continuousAt.eventually hs.eventually_symm] with q h₁ h₂
    exact h₂ h₁⟩

theorem basic_congr (hg : Basic 1 ∞ g p) (e : h =ᶠ[𝓝 p] g) : Basic 1 ∞ h p :=
  ((tensor_basic hg).congr e).basic (χ_basic hg) (e.self_of_nhds.symm ▸ hg.sliced)

theorem adjust_zero (g : Mat 4 4) : adjust g 0 = 0 :=
  calc
    _ = adjust g ((0 : ℝ) • 0) := congrArg _ (zero_smul ℝ _).symm
    _ = _ := by rw [adjust_smul, zero_smul]

theorem valid_of [CoreAPI] (hg : Basic 1 ∞ g p) (hn : Normalized g p)
    (hv : χ p < π / 2 → Q g p = 0) : Valid 1 ∞ g p := by
  refine ⟨⟨hg, fun hp => ?_⟩, fun hp => ⟨1, one_pos, hn (by rwa [one_mul] at hp)⟩⟩
  rw [one_mul] at hp
  have hz := (z_pos hp).ne'
  have he := CoreAPI.ricci_Q (metric_basic hg) hz
  rw [hv hp, adjust_zero] at he
  have he' := (smul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hz)
  rw [one_pow, mul_one, neg_smul]
  exact eq_neg_of_add_eq_zero_left he'

theorem normalized_empty [EmptyAPI] : Normalized emptyMetric p :=
  fun hp => (EmptyAPI.fg p).normalized ((one_mul _).trans hp)

theorem normalized_congr (hn : Normalized g p)
    (he : χ p = π / 2 → h p = g p) : Normalized h p :=
  fun hp => he hp ▸ hn hp

theorem norm_basic (hg : Basic 1 ∞ g p) (hn : Normalized g p) (e : h =ᶠ[𝓝 p] g) :
    Basic 1 ∞ h p ∧ Normalized h p :=
  ⟨basic_congr hg e, normalized_congr hn fun _ => e.self_of_nhds⟩

theorem OnShell.of_zero (hv : Q g p = 0) : OnShell g p := by
  rw [OnShell, hv, Matrix.zero_mulVec]

/-! ### Compatibility and order -/

theorem half_lt_pi : π / 2 < π := half_lt_self Real.pi_pos

theorem Hem.val (h : Hem g p) (hp : χ p = π / 2) : g p = emptyMetric p :=
  sub_eq_zero.mp ((h hp).val (by decide))

theorem Hem.normalized [EmptyAPI] (h : Hem g p) : Normalized g p :=
  normalized_congr normalized_empty h.val

theorem Hem.trans (hg : Hem g p) (hh : χ p = π / 2 → JOrder 3 (h - g) p) : Hem h p := by
  intro hp
  rw [← sub_add_sub_cancel h g]
  exact (hh hp).add (hg hp)

theorem Hem.add (hg : Hem g p) (hh : χ p = π / 2 → JOrder 3 h p) : Hem (g + h) p := by
  apply hg.trans
  rw [add_sub_cancel_left]
  exact hh

theorem hem_empty : Hem emptyMetric p := by
  intro hp
  rw [sub_self]
  exact .zero

theorem Compatible.of_order (h : χ p = π / 2 → ∀ k, JOrder k (Q g) p) : Compatible g p :=
  fun hp k => (h hp (k + 1)).jnorm_eq k.lt_succ_self

theorem Compatible.of_valid [CoreAPI] (hv : ∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Valid 1 ∞ g q) :
    Compatible g p :=
  .of_order fun hp _ => order_valid hp.le hv

theorem Compatible.order [CoreAPI] (hc : Compatible g p)
    (hg : MetricHere g p) (hp : χ p = π / 2) (k : ℕ) :
    JOrder k (Q g) p :=
  (JOrder.of_jnorm hg.Q_tensor.cd (hc hp k)).of_le k.le_succ

theorem Compatible.trans [Canvas.API] [CoreAPI] (hc : Compatible g p)
    (hg : MetricHere g p) (hh : MetricHere h p)
    (hd : χ p = π / 2 → ∀ k, JOrder k (h - g) p) :
    Compatible h p := by
  apply of_order
  intro hp k
  rw [← sub_add_cancel (Q h) (Q g)]
  exact (order_Q_sub hh hg (hd hp k) (z_wall hp)).add (hc.order hg hp k)

theorem thick_compatible [CoreAPI] (hg : MetricHere g p) (hp : χ p ≤ π / 2)
    (hc : ∀ᶠ q in 𝓝 p, Compatible g q) (k : ℕ) : Thick k (Q g) p := by
  apply Thick.of_wall hg.Q_tensor.smooth (hp.trans_lt half_lt_pi)
  filter_upwards [hg.eventually, hc] with q hg hc hq
  exact hc.order hg hq k

theorem thick_pencil (hp : χ p ≤ π / 2)
    (hh : ∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Pencil h q) : Thick 3 h p := by
  apply Thick.of_wall (hh.self_of_nhds hp).smooth (hp.trans_lt half_lt_pi)
  filter_upwards [hh] with q hh hq
  exact .of_jnorm (hh hq.le).cd ((hh hq.le).wall hq)

theorem valid_zero [CoreAPI] (hp : χ p ≤ π / 2)
    (hg : ∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Valid 1 ∞ g q) :
    Q g p = 0 :=
  (order_valid (k := 1) hp hg).val Nat.zero_lt_one

theorem Pencil.order (hh : Pencil h p) (hp : χ p = π / 2) : JOrder 3 h p :=
  .of_jnorm hh.cd (hh.wall hp)

/-- Preparing the early orders. No special form of the third-order
field is needed here: interaction of the pencil with the background
departure from empty already has order six. -/
theorem early_add [Canvas.API] [CoreAPI] [EmptyAPI] (hp : χ p = π / 2)
    (hg : ∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Valid 1 ∞ g q) (he : Hem g p)
    (hh : ∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Pencil h q) :
    JOrder 6 (Q (g + h)) p := by
  have h₁ := hh.self_of_nhds hp.le
  have h₂ := (tensor_basic (hg.self_of_nhds hp.le).toBasic).smooth
  have h₃ := order_remainder (k := 3) (h₂.add h₁.smooth) h₂ (empty_metric hp.le)
    (he.add h₁.order hp) (he hp) (by decide) (by rw [add_sub_cancel_left]; exact h₁.order hp)
    (z_wall hp)
  rw [add_sub_cancel_left] at h₃
  rw [← sub_add_cancel (Q (g + h)) (Q g),
    ← sub_add_cancel (Q (g + h) - Q g) (lin emptyMetric h)]
  exact (h₃.add (order_pencil hp.le hh)).add (order_valid hp.le hg)

section Lead
variable [Columns] {a b : Coeff}

theorem Lead.sub (hg : Lead g a p) (hh : Lead h b p) : Lead (g - h) (a - b) p := by
  intro hp
  refine ((hg hp).sub (hh hp)).congr (.of_forall fun q => ?_)
  simp only [Pi.sub_apply, map_sub, smul_sub]
  exact sub_sub_sub_comm ..

theorem Lead.order [Canvas.API] [ColumnLaw] (hg : Lead g a p) (hp : χ p = π / 2) :
    JOrder 3 g p := by
  obtain ⟨_, hY⟩ := ColumnLaw.fields
  have ht := Thick.smul_z (k := 3) (hY.test a p hp).1.smooth
  rw [← sub_add_cancel g (fun q => z q ^ 3 • profile a q)]
  exact ((hg hp).of_le (by decide)).add (ht.order (z_wall hp))

end Lead

theorem compact_spaceTime {s : Set ℝ} {k : Set (V 3)} (hs : IsCompact s) (hk : IsCompact k) :
    IsCompact {p : V 4 | p 0 ∈ s ∧ sp p ∈ k} := by
  have e : {p : V 4 | p 0 ∈ s ∧ sp p ∈ k} = txCLE 3 '' (s ×ˢ k) := by
    refine Set.ext fun p => ⟨fun hp => ⟨(p 0, sp p), hp, tx_sp p⟩, ?_⟩
    rintro ⟨⟨t, x⟩, h, rfl⟩
    exact ⟨h.1, (sp_tx t x).symm ▸ h.2⟩
  rw [e]
  exact (hs.prod hk).image (txCLE 3).continuous

theorem compact_box (T : ℝ) : IsCompact {p : V 4 | |p 0| ≤ T ∧ χ p ≤ π / 2} :=
  compact_spaceTime (s := {t | |t| ≤ T})
    (by simp only [abs_le]; exact isCompact_Icc) (isCompact_rad_le _)

/-! ### Near empty -/

/-- Standard part (used for limited arguments). -/
def shade {α : Type*} [TopologicalSpace α] [Nonempty α] (x : Hy α) : α :=
  limUnder uf @x

theorem shade_eq {α : Type*} [TopologicalSpace α] [Nonempty α] [T2Space α] {x : Hy α} {x₀ : α}
    (hx : Near (𝓝 x₀) x) : shade x = x₀ :=
  hx.tendsto.limUnder_eq

/-- Point in the compact region, with limited time. -/
structure OnCanvas (p : Hy (V 4)) : Prop where
  point : Near (𝓝 (shade p)) p
  mem : Ev (χ p ≤ π / 2)

/-- Smooth tensor; its full jet (every standard order) is infinitesimally
close at `p` to the empty jet at its standard part. -/
structure ByEmpty (g : Hy Tensor) (p : Hy (V 4)) : Prop extends OnCanvas p where
  tensor : Ev (IsTensor g p)
  matchesEmpty : MatchJet g emptyMetric p (shade p)

/-- Smooth tensor at this point; close to empty, also with a specified rate. -/
structure Close (b : Budget) (A : Hy ℝ) (g : Hy Tensor) (p : Hy (V 4)) : Prop extends ByEmpty g p where
  cost : AllJetAt b A (g - emptyMetric) p

section
variable {p : Hy (V 4)} {g h : Hy Tensor} {b : Budget} {A B : Hy ℝ}

namespace OnCanvas

theorem of_box {T : ℝ} (hp : Ev (|p 0| ≤ T ∧ χ p ≤ π / 2)) : OnCanvas p := by
  obtain ⟨p₀, _, h⟩ := near_of_isCompact (compact_box T) hp
  exact ⟨by rwa [shade_eq h], hp.mono fun h => h.2⟩

theorem wall_le (hp : OnCanvas p) : χ (shade p) ≤ π / 2 :=
  (isClosed_le continuous_radius continuous_const).mem_of_tendsto hp.point hp.mem

variable [EmptyAPI]

theorem sliced (hp : OnCanvas p) : Sliced (emptyMetric (shade p)) :=
  (EmptyAPI.valid hp.wall_le).sliced

theorem det (hp : OnCanvas p) : (emptyMetric (shade p)).det ≠ 0 := hp.sliced.det_ne

theorem matched (hp : OnCanvas p) : MatchJet emptyMetric emptyMetric p (shade p) :=
  MatchJet.standard hp.point EmptyAPI.smooth.contDiffAt

theorem byEmpty (hp : OnCanvas p) : ByEmpty emptyMetric p :=
  ⟨hp, hp.mem.mono fun h => tensor_basic (EmptyAPI.valid h).toBasic, hp.matched⟩

theorem close (hp : OnCanvas p) (hg : Ev (IsTensor g p)) (ha : A ≺[b] 1)
    (hd : AllJetAt b A (g - emptyMetric) p) :
    Close b A g p :=
  ⟨⟨hp, hg, hp.matched.trans ha hd⟩, hd⟩

end OnCanvas

namespace ByEmpty

theorem smooth (hg : ByEmpty g p) : Ev (Smooth g p) :=
  hg.tensor.mono fun h => h.smooth

theorem near (hg : ByEmpty g p) : Near (𝓝 (emptyMetric (shade p))) (g p) :=
  hg.matchesEmpty.near

theorem basic [EmptyAPI] (hg : ByEmpty g p) : Ev (Basic 1 ∞ g p) := by
  filter_upwards [hg.mem, hg.tensor, hg.near.ev hg.sliced.eventually_symm] with i hp hg hs
  exact hg.basic hp (hs hg.isSymm)

theorem metric [EmptyAPI] (hg : ByEmpty g p) : Ev (MetricHere g p) :=
  hg.basic.mono fun h => metric_basic h

theorem all (hg : ByEmpty g p) : AllJetAt b 1 g p := hg.matchesEmpty.all

theorem couple (hg : ByEmpty g p) (hh : ByEmpty h p) (he : AllJetAt b A (g - h) p) :
    Couple b A g h emptyMetric p (shade p) :=
  ⟨hg.matchesEmpty, hh.matchesEmpty, he⟩

theorem trans (hg : ByEmpty g p) (hh : Ev (IsTensor h p)) (ha : A ≺[b] 1)
    (he : AllJetAt b A (h - g) p) : ByEmpty h p :=
  ⟨hg.toOnCanvas, hh, hg.matchesEmpty.trans ha he⟩

theorem Q_sub [Canvas.API] [EmptyAPI] [CoreAPI]
    (hg : ByEmpty g p) (hh : ByEmpty h p) (he : AllJetAt b A (g - h) p) :
    AllJetAt b A (Q g - Q h) p :=
  ((hg.couple hh he).Q hg.det).cost

end ByEmpty

end

theorem all_trans {b : Budget} {A : Hy ℝ} {f g h : Hy (E → F)} {x : Hy E}
    (hfg : AllJetAt b A (f - g) x) (hgh : AllJetAt b A (g - h) x) :
    AllJetAt b A (f - h) x := by
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! hfg.add hgh

theorem all_symm {b : Budget} {A : Hy ℝ} {f g : Hy (E → F)} {x : Hy E}
    (hfg : AllJetAt b A (f - g) x) :
    AllJetAt b A (g - f) x := by
  simpa only [Pi.sub_apply, neg_sub] using! hfg.neg

theorem all_cancel {b : Budget} {A : Hy ℝ} {f g : Hy (E → F)} {x : Hy E}
    (hfg : AllJetAt b A (f - g) x) (hg : AllJetAt b A g x) :
    AllJetAt b A f x := by
  simpa only [Pi.sub_apply, sub_add_cancel] using! hfg.add hg

theorem all_eq {b : Budget} {A : Hy ℝ} {f g : Hy (E → F)} {x : Hy E}
    (hg : AllJetAt b A g x) (e : Ev (f = g)) :
    AllJetAt b A f x :=
  hg.congr (e.mono fun h => Filter.EventuallyEq.of_eq h)

theorem all_flat {b : Budget} {A : Hy ℝ} {f : Hy (E → F)} {x : Hy E}
    (h : Ev (∀ k, JOrder k f x)) :
    AllJetAt b A f x := by
  intro k
  refine ⟨h.mono (fun hi => (hi k).cd_nat k), b.of_bound ((bound_zero_iff.mpr ?_).trans .zero)⟩
  exact h.mono fun hi => (hi (k+1)).jnorm_eq k.lt_succ_self

section
variable {p : Hy (V 4)} {g h : Hy Tensor} {b : Budget} {A B : Hy ℝ}

theorem all_from_interior {f : Hy (V 4 → F)} (hp : Ev (χ p ≤ π / 2))
    (hf : Ev (Smooth f p))
    (hv : Ev (∀ᶠ q in 𝓝 p, χ q < π / 2 → f q = 0)) : AllJetAt b A f p := by
  apply all_flat
  filter_upwards [hp, hf, hv] with i hp hf hv
  exact fun _ => order_of_interior hp hf.cd hv

theorem all_valid [CoreAPI] (hp : Ev (χ p ≤ π / 2))
    (hv : Ev (∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Valid 1 ∞ g q)) :
    AllJetAt b A (Q g) p := by
  apply all_flat
  filter_upwards [hp, hv] with i hp hv
  exact fun _ => order_valid hp hv

theorem all_pencil [CoreAPI] [EmptyAPI] (hp : Ev (χ p ≤ π / 2))
    (hh : Ev (∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Pencil h q)) :
    AllJetAt b A (lin emptyMetric h) p := by
  apply all_flat
  filter_upwards [hp, hh] with i hp hh
  exact fun _ => order_pencil hp hh

namespace Close

theorem mono (hg : Close b A g p) (ha : A ≲[b] B) : Close b B g p :=
  ⟨hg.toByEmpty, hg.cost.mono ha⟩

theorem trans (hg : Close b A g p) (hh : Ev (IsTensor h p)) (ha : A ≺[b] 1)
    (he : AllJetAt b A (h - g) p) : Close b A h p :=
  ⟨hg.toByEmpty.trans hh ha he, all_trans he hg.cost⟩

theorem add (hg : Close b A g p) (hh : Ev (IsTensor h p)) (ha : A ≺[b] 1)
    (he : AllJetAt b A h p) : Close b A (g + h) p :=
  hg.trans ((hg.tensor.and hh).mono fun t => t.1.add t.2) ha (by simpa only [add_sub_cancel_left])

variable [EmptyAPI]

theorem empty (hp : OnCanvas p) : Close b A emptyMetric p :=
  ⟨hp.byEmpty, all_eq .zero (.of_forall (sub_self _))⟩

theorem coupled (hg : Close b A g p) :
    Couple b A g emptyMetric emptyMetric p (shade p) :=
  ⟨hg.matchesEmpty, hg.matched, hg.cost⟩

variable [Canvas.API] [CoreAPI]

theorem residual (hg : Close b A g p) : AllJetAt b A (Q g) p :=
  all_cancel (hg.coupled.Q hg.det).cost (all_valid hg.mem
    (.of_forall <| .of_forall fun _ hp => EmptyAPI.valid hp))

theorem remainder (hg : Close b B g p) (hh : Close b B h p)
    (he : AllJetAt b A (g - h) p) :
    AllJetAt b (B * A) (Q g - Q h - lin emptyMetric (g - h)) p :=
  (hg.couple hh.toByEmpty he).Q_remainder hg.coupled hh.coupled hg.smooth hh.smooth hg.det

theorem add_pencil (hg : Close b B g p) (hh : Close b B (g + h) p)
    (he : AllJetAt b A h p)
    (hp : Ev (∀ᶠ q in 𝓝 p, χ q ≤ π / 2 → Pencil h q)) :
    AllJetAt b (B * A) (Q (g + h) - Q g) p := by
  have hd := hh.remainder hg (A := A) (by simpa only [add_sub_cancel_left])
  simp only [add_sub_cancel_left] at hd
  exact all_cancel hd (all_pencil hg.mem hp)

end Close
end

end

/-!
# Committing an exterior trial

Combining the correction steps (ADS, exit launch theorem; also SB
ADg). If we have an approximate trial `Proposal`, already good to the
first orders at the wall, we can commit to it up to a second-order
tolerance (`slack`): make a genuine vacuum exterior `Commitment`.
It agrees where we need to sew it to the inner launch.

Time coordinates in the specification are canvas time, i.e. the
launch is at time `r0`. In two steps of the implementation we
translate time to put it at zero.
-/

open scoped RealLinear

open Filter Canvas Ultra Years
open scoped ContDiff Real Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped Price

variable [Request] [Design]

section
variable [Moment]

/-- Some convenient inequalities for checking the widths in the construction. -/
def Margins : Prop :=
  0 < r1 ∧ r1 ≤ r0 ∧ 10 ^ 6 * r0 < 1 ∧ 2 ≤ π

/-- From this radius on we need the trial to be an approximate solution. -/
def Out (p : V 4) : Prop :=
  rim - 0.005 * r1 ≤ χ p

variable [Dial]

/-- In this part we need full vacuum residual zero on the launch slice. -/
def Keep (q : Control) (p : V 4) : Prop :=
  χ p ≤ rim + 0.015 * r1 ∨ (q.1 = 1 ∧ χ p ≤ 9000 * r0) ∨ Pin q

/-- There is a sufficient domain of dependence over which the trial has
zero residual, and the support conditions pin the corrected trial to it
before evolution. -/
def CommitAt (g : Tensor) (q : Control) (p : V 4) : Prop :=
  ∃ t < 24 * r0, |p 0 - r0| < t ∧ ∀ x ∈ slab t,
    |χ x - χ p| ≤ 2 * t → Save q x ∧ Q g x = 0

end

-- For checking widths and regions, `rlinear` with sets unfolded.

local macro "width " "[" hs:term,* "]" : tactic =>
  `(tactic| rlinear (expand := [slab, zone, outer, Out, rim, Keep, Pin, Save, Margins, catchment]) [$hs,*])

section
variable [Scene] [Dial]

/-- Trial on a full slab. Approximate vacuum on the exterior. At the
wall: better slot of control for residual, and the expansion already
started to the specified orders. -/
structure Proposal (g : Hy Batch) : Prop where
  regular : Ev (∀ q ∈ controlSet, ∀ p ∈ slab (30 * r0),
    Basic 1 ∞ (g q) p ∧ Hem (g q) p)
  varies : Ev (Varies (slab (30 * r0)) g)
  early : Ev (∀ q ∈ controlSet, ∀ p ∈ slab (30 * r0), χ p = π / 2 →
    JOrder 5 (Q (g q)) p ∧ (Pin q → Compatible (g q) p))
  bottom : Ev (∀ q ∈ controlSet, ∀ p ∈ slab 0,
    Out p → Keep q p → Q (g q) p = 0)
  close {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ slab (30 * r0)) →
    AllJetAt .base (M ^ (0.30 : ℝ)) (g q - emptyMetric) p
  wall {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ slab (30 * r0) ∧ χ p = π / 2) →
    AllJetAt .base (slack q) (Q (g q)) p
  error {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ slab (30 * r0) ∧ Out p) →
    AllJetAt b1 (slack q) (Q (g q)) p

/-- Actual solution on the catchment, close to the trial and agreeing on
a domain prescribed in terms of that trial. -/
structure Commitment (g w : Hy Batch) : Prop where
  valid : Ev (∀ q ∈ controlSet, ∀ p ∈ catchment,
    Valid 1 ∞ (w q) p ∧ Normalized (w q) p)
  agree : Ev (∀ q ∈ controlSet, ∀ p ∈ catchment, CommitAt (g q) q p → w q p = g q p)
  varies : Ev (Varies catchment w)
  cost {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ catchment) → AllJetAt b1 (slack q) (w q - g q) p

end

/-! ### Scale facts -/

theorem m_le_slack [Moment] [Dial] (q : Control) : m ≤ slack q :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg M_pos.le _) (norm_nonneg _))

theorem slack_pos [Moment] [Dial] (q : Control) : 0 < slack q :=
  m_pos.trans_le (m_le_slack q)

section
variable [Scene] [Sparse]

theorem margins : Ev Margins := by
  unfold Margins
  price [Real.two_le_pi]

theorem on_slab {p : Hy (V 4)} (hp : Ev (p ∈ slab (30 * r0))) : OnCanvas p := by
  apply OnCanvas.of_box (T := 1)
  filter_upwards [hp, margins] with i hp hm
  width [hp, hm]

theorem on_zone {p : Hy (V 4)} (hp : Ev (p ∈ zone (30 * r0))) : OnCanvas p := by
  apply OnCanvas.of_box (T := 1)
  filter_upwards [hp, margins] with i hp hm
  width [hp, hm]

theorem coeff_bound {a : Hy Coeff} (ha : Ev (a ∈ coeffs)) :
    ‖a‖ ≺[b1] M := by
  have h : Ev (‖a‖ ≤ Real.sqrt m) := ha.mono fun ha => by
    simpa only [coeffs, Metric.mem_closedBall, dist_zero_right] using ha
  price [h]

theorem rate_step {a b : ℝ} (h : a < b) : M ^ b ≺[b1] M ^ a := by
  price [h]

theorem rate_small {a : ℝ} (ha : 0 < a) : M ^ a ≺[b1] 1 := by
  simpa only [Real.rpow_zero] using rate_step ha

variable [Dial] {q : Hy Control}

theorem amp_small (hq : Ev (q ∈ controlSet)) : ‖amp q‖ ≺[b1] M := by
  price [hq.mono fun h => amp_bound h]

theorem slack_gap (hq : Ev (q ∈ controlSet)) : slack q ≺[b1] Real.sqrt m := by
  unfold slack
  price [hq.mono fun h => amp_bound h]

theorem slack_small (hq : Ev (q ∈ controlSet)) : slack q ≺[b1] M := by
  price [slack_gap hq]

end

omit [Request] [Design] in
theorem absorb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {p : Hy E}
    {b : Budget} {A B : Hy ℝ}
    (h : AllJetAt b A f p) (ha : A ≺[b] B) : AllJetAt .base B f p := by
  intro k
  have hh : jnorm k f p ≺[b] B := fun he => ha (he.trans (h k).bound)
  exact ⟨(h k).cd, Budget.base.of_bound hh.strict.bound⟩

/-- A target order of closeness, even through the smaller perturbations. -/
def rate [Moment] : ℝ := M ^ (0.30 : ℝ)

section
variable [Scene] [Sparse]

theorem rate_tiny : rate ≺[.base] 1 :=
  Budget.strict_base.mpr (rate_small (a := 0.30) (by norm_num)).strict

theorem rate_gap : M ≺[b1] rate := by
  simpa only [rate, Real.rpow_one] using rate_step (show (0.30 : ℝ) < 1 by norm_num)

theorem slack_rate [Dial] {q : Hy Control} (hq : Ev (q ∈ controlSet)) :
    slack q ≺[b1] rate :=
  fun h => rate_gap (h.trans (slack_small hq).bound)

theorem rate_bound {a : ℝ} (ha : a < 0.30) :
    rate ≲[.base] M ^ a :=
  Budget.base.of_bound (rate_step ha).strict.bound

end

/-! ### Domain control and time centering -/

section
variable [Moment] {p : V 4}

omit [Request] [Design] [Moment] in
theorem eventually_zone {T : ℝ} (hp : p ∈ zone T) :
    ∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → x ∈ zone T :=
  ((continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hp.1)).mono fun _ h hx => ⟨h, hx⟩

theorem eventually_slab {T : ℝ} (hp : |p 0 - r0| < T) :
    ∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → x ∈ slab T := by
  filter_upwards [((continuous_apply 0).sub continuous_const).abs.continuousAt.eventually
    (gt_mem_nhds hp)] with x hx hr
  exact ⟨le_of_lt hx, hr⟩

omit [Request] [Design] [Moment] in
theorem zone_mono {T U : ℝ} (h : T ≤ U) : zone T ⊆ zone U :=
  fun _ hp => ⟨hp.1.trans_le h, hp.2⟩

theorem slab_mono {T U : ℝ} (h : T ≤ U) : slab T ⊆ slab U :=
  fun _ hp => ⟨hp.1.trans h, hp.2⟩

theorem z27 : zone (27 * r0) ⊆ zone (30 * r0) := zone_mono (by width [r0_pos])

theorem z25 : zone (25 * r0) ⊆ zone (27 * r0) := zone_mono (by width [r0_pos])

theorem z26 : zone (26 * r0) ⊆ zone (27 * r0) := zone_mono (by width [r0_pos])

theorem enter {T : ℝ} (hp : p ∈ zone T) : tick r0 p ∈ slab T := by
  width [hp, tick_χ r0 p, tick_time r0 p]

theorem leave (hp : p ∈ slab (24 * r0)) : tick (-r0) p ∈ zone (25 * r0) := by
  width [hp, tick_χ (-r0) p, tick_time (-r0) p, r0_pos]

theorem z_outer (hp : p ∈ outer) : p ∈ zone (26 * r0) := by width [hp, r0_pos]

variable [Dial] {q : Control}

theorem Keep.small (h : Keep q p) (hm : Margins) : χ p < 1 ∨ Pin q := by width [h, hm]

theorem Save.keep (h : Save q p) (hm : Margins) : Keep q p := by width [h, hm]

theorem Save.eventually (h : Save q p) : ∀ᶠ x in 𝓝 p, Save q x := by
  rcases h with h|⟨hq, h⟩|h
  · exact (continuous_radius.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hx => .inl hx
  · exact (continuous_radius.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hx => .inr (.inl ⟨hq, hx⟩)
  · exact .of_forall fun _ => .inr (.inr h)

def start (g : Batch) : Batch := fun q => shift r0 (g q)
def finish (g : Batch) : Batch := fun q => shift (-r0) (g q)

theorem pair_zero {q : Control} (hq : q ∈ controlSet) : (q, (0 : Coeff)) ∈ rangeSet :=
  ⟨hq, zero_mem_coeffs⟩

end

omit [Request] [Design] in
theorem Q_eq_canvas {p : V 4} {g h : Tensor} (hp : χ p ≤ π / 2)
    (e : ∀ᶠ x in 𝓝 p, χ x ≤ π / 2 → g x = h x) :
    Q g p = Q h p := by
  rcases hp.eq_or_lt with hw | hi
  · simp only [Q, jet, e.self_of_nhds hp, z_wall hw, zero_smul, sq, mul_zero]
  · apply Q_congr
    filter_upwards [e, continuous_radius.continuousAt.eventually (gt_mem_nhds hi)] with x e hx
    exact e (le_of_lt hx)

/-! ### First step: wall preparation

Take the trial at shifted time (`start`). This meets the conditions
of `WallPrep`, hence permits a completion with a ball of column
coefficients. Any such completion gives us an `Adjustable` family:
the `b = 0` completion costs at most the slack, so moves the residual
by at most the slack; on the seam and buffer its support condition
preserves the exact conditions. The full ball, though more expensive,
still meets closeness to empty.
-/

section
variable [Scene] [Dial] {g : Hy Batch}

theorem Proposal.prelude (hg : Proposal g) : Prelude (start g) where
  regular := hg.regular.mono fun h q hq _ hp =>
    ⟨basic_shift (h q hq _ (enter hp)).1, hem_shift (h q hq _ (enter hp)).2⟩
  varies := hg.varies.mono fun h q hq _ hp => tends_shift (h q hq _ (enter hp))
  early := by
    filter_upwards [hg.early] with i h q hq p hp hw
    obtain ⟨h₁, h₂⟩ := h q hq _ (enter hp) ((tick_χ _ _).trans hw)
    refine ⟨?_, fun h => compatible_shift (h₂ h)⟩
    rw [start, Q_shift]
    exact h₁.comp smooth_tick.cd
  close h := all_shift_sub_empty (hg.close (h.mono fun a => ⟨a.1, enter a.2⟩))
  error h := by
    simp only [start, Q_shift]
    exact all_shift (hg.wall (h.mono fun a => ⟨a.1, enter a.2.1, (tick_χ _ _).trans a.2.2⟩))

theorem Proposal.center_error (hg : Proposal g) {q : Hy Control} {p : Hy (V 4)}
    (h : Ev (q ∈ controlSet ∧ p ∈ outer)) :
    AllJetAt b1 (slack q) (Q (start g q)) p := by
  simp only [start, Q_shift]
  apply all_shift
  apply hg.error
  filter_upwards [h] with i h
  refine ⟨h.1, enter (z27 (z26 (z_outer h.2))), ?_⟩
  width [tick_χ r0 p, h.2, r1_pos]

theorem Proposal.byEmpty [Sparse] [EmptyAPI] (hg : Proposal g)
    {q : Hy Control} {p : Hy (V 4)} (h : Ev (q ∈ controlSet ∧ p ∈ slab (30 * r0))) :
    Close .base rate (g q) p :=
  (on_slab (h.mono And.right)).close
    ((hg.regular.and h).mono fun s => tensor_basic (s.1 _ s.2.1 _ s.2.2).1)
    rate_tiny (hg.close h)

theorem Prelude.byEmpty [Sparse] [EmptyAPI] (hg : Prelude g)
    {q : Hy Control} {p : Hy (V 4)} (h : Ev (q ∈ controlSet ∧ p ∈ zone (30 * r0))) :
    Close .base rate (g q) p :=
  (on_zone (h.mono And.right)).close
    ((hg.regular.and h).mono fun s => tensor_basic (s.1 _ s.2.1 _ s.2.2).1)
    rate_tiny (hg.close h)

end

def assembled [Dial] (g : Batch) (D : ArrayFamily) : ArrayFamily :=
  fun a => g a.1 + D a

section
variable [Scene] [Dial] [Columns]
variable {g : Hy Batch} {D : Hy ArrayFamily}
variable {a : Hy (Control × Coeff)} {p : Hy (V 4)}

namespace Completion

theorem steering (hD : Completion g D) (hg : Prelude g) :
    Steering (26 * r0) (assembled g D) where
  varies := by
    filter_upwards [hg.varies, hD.varies] with i hg hD a ha p hp
    exact ((hg _ ha.1 p (z27 (z26 hp))).reindex
      (continuous_fst.continuousAt.continuousWithinAt.tendsto_nhdsWithin
        (fun _ ha => ha.1))).add (hD a ha p (z26 hp))
  lip h := by
    simp only [assembled, add_sub_add_left_eq_sub]
    exact hD.lip (h.mono fun a => ⟨a.1, a.2.1, a.2.2.1, z26 a.2.2.2⟩)

theorem change (hD : Completion g D) {q : Hy Control}
    (h : Ev (q ∈ controlSet ∧ p ∈ zone (27 * r0))) :
    AllJetAt b1 (slack q) (assembled g D (q, 0) - g q) p := by
  simp only [assembled, add_sub_cancel_left]
  exact (hD.cost h).mono_budget b1.base_le

variable [Sparse]

theorem small (hD : Completion g D) (h : Ev (a ∈ rangeSet ∧ p ∈ zone (27 * r0))) :
    AllJetAt .base rate (D a) p := by
  have h₀ := hD.cost (h.mono fun h => ⟨h.1.1, h.2⟩)
  have h₁ := hD.lip (h.mono fun h => ⟨h.1.1, h.1.2, zero_mem_coeffs, h.2⟩)
  simp only [sub_zero] at h₁
  exact all_cancel (h₁.mono (Budget.base.of_bound
    ((coeff_bound (h.mono fun h => h.1.2)).strict.bound.trans rate_gap.strict.bound)))
    (h₀.mono (Budget.base.of_bound (slack_rate (h.mono fun h => h.1.1)).strict.bound))

theorem saves (hD : Completion g D) : Ev (∀ q ∈ controlSet, ∀ p ∈ zone (27 * r0),
    Save q p → assembled g D (q, 0) p = g q p) := by
  filter_upwards [margins, hD.support] with i hm hD q hq p hp hs
  rw [assembled, Pi.add_apply, hD _ (pair_zero hq) p hp
    (((hs.keep hm).small hm).imp_right fun h => ⟨h, rfl⟩), add_zero]

variable [EmptyAPI]

theorem near (hD : Completion g D) (hg : Prelude g)
    (h : Ev (a ∈ rangeSet ∧ p ∈ zone (27 * r0))) :
    Close .base rate (assembled g D a) p := by
  have hh := hg.byEmpty (h.mono fun h => ⟨h.1.1, z27 h.2⟩)
  exact hh.add ((hD.regular.and h).mono fun s => (s.1 _ s.2.1 _ s.2.2).1)
    rate_tiny (hD.small h)

omit [EmptyAPI] in
theorem bottom (hg : Proposal g) (hD : Completion (start g) D) :
    Ev (∀ q ∈ controlSet, ∀ p ∈ outer, Keep q p →
      Q (assembled (start g) D (q, 0)) p = 0) := by
  filter_upwards [margins, hg.bottom, hD.support] with i hm hg hD q hq p hp hk
  have hi : ∀ᶠ x in 𝓝 p, χ x < 1 ∨ Pin q := by
    rcases hk.small hm with h|h
    · exact (continuous_radius.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hx => .inl hx
    · exact .of_forall fun _ => .inr h
  trans Q (start g q) p
  · apply Q_eq_canvas hp.2.1
    filter_upwards [eventually_zone (z26 (z_outer hp)), hi] with x hx hi hw
    rw [assembled, Pi.add_apply, hD _ (pair_zero hq) x (hx hw)
      (hi.imp_right fun h => ⟨h, rfl⟩), add_zero]
  · rw [start, Q_shift, shift_apply]
    have hz := tick_χ r0 p
    exact hg q hq _ (by width [hp, hz, tick_time r0 p]) (by width [hp, hz, hm]) (by width [hk, hz])

variable [Canvas.API] [CoreAPI] [ColumnLaw]

theorem adjustable (hg : Proposal g) (hD : Completion (start g) D) :
    Adjustable (assembled (start g) D) where
  toSteering := hD.steering hg.prelude
  regular := by
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha =>
      ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have hp' := hp.mono fun hp => z26 hp
    filter_upwards [(hD.near hg.prelude (ha.and hp')).basic,
      hg.prelude.regular, hD.regular, ha, hp'] with i hb hg hD ha hp
    obtain ⟨_, hl, hc⟩ := hD _ ha _ hp
    exact ⟨hb, (hg _ ha.1 _ (z27 hp)).2.add hl.order, hc⟩
  lead := by
    filter_upwards [hD.regular] with i h q hq b hb b' hb' p hp
    rw [assembled, assembled, add_sub_add_left_eq_sub]
    exact (h (q, b) ⟨hq, hb⟩ p (z26 hp)).2.1.sub (h (q, b') ⟨hq, hb'⟩ p (z26 hp)).2.1
  inner := by
    filter_upwards [hD.support] with i h a ha p hp hi
    rw [assembled, assembled, Pi.add_apply, Pi.add_apply, h _ ha _ (z26 hp) (.inl hi),
      h _ (pair_zero ha.1) _ (z26 hp) (.inl hi)]
  bottom := hD.bottom hg
  close h := (hD.near hg.prelude (h.mono fun a => ⟨a.1, z26 a.2⟩)).cost.mono
    (rate_bound (by norm_num))
  error h := by
    have h' := h.mono fun h => And.intro h.1 (z26 (z_outer h.2))
    have n := hD.near hg.prelude (h'.mono fun h => ⟨pair_zero h.1, h.2⟩)
    have n₀ := hg.prelude.byEmpty (h'.mono fun h => ⟨h.1, z27 h.2⟩)
    exact all_cancel (n.Q_sub n₀.toByEmpty (hD.change h')) (hg.center_error h)

end Completion
end

/-! ### Second step: anchor

Invoke the constraint solver, and shift the resulting trial back
(`finish`). Its closeness and residual bounds need not be carried
through this step: the cost of moving from the proposal subsumes them.
-/

section
variable [Scene] [Dial]

/-- Intermediate trial in canvas time. -/
structure Secured (g v : Hy Batch) : Prop where
  regular : Ev (∀ q ∈ controlSet, ∀ p ∈ slab (24 * r0),
    Basic 1 ∞ (v q) p ∧ Normalized (v q) p ∧ Compatible (v q) p)
  support : Ev (∀ q ∈ controlSet, ∀ p ∈ slab (24 * r0), Save q p → v q p = g q p)
  varies : Ev (Varies (slab (24 * r0)) v)
  constraint : Ev (∀ q ∈ controlSet, ∀ p ∈ slab 0,
    rim - 0.004 * r1 ≤ χ p → OnShell (v q) p)
  cost {q : Hy Control} {p : Hy (V 4)} :
    Ev (q ∈ controlSet ∧ p ∈ slab (24 * r0)) →
      AllJetAt b1 (slack q) (v q - g q) p

variable [Sparse] [EmptyAPI] [Columns] {g : Hy Batch}

theorem secured {v : Hy Batch} {D : Hy ArrayFamily}
    (hD : Completion (start g) D) (hv : Anchored (assembled (start g) D) v) :
    Secured g (finish v) where
  regular := hv.regular.mono fun h q hq p hp =>
    let ⟨hb, he, hc⟩ := h q hq _ (leave hp)
    ⟨basic_shift hb, normalized_shift he.normalized, compatible_shift hc⟩
  varies := hv.varies.mono fun h q hq _ hp => tends_shift (h q hq _ (leave hp))
  support := by
    filter_upwards [hv.support, hD.saves] with i hv hD q hq p hp hs
    have hs' : Save q (tick (-r0) p) := by width [hs, tick_χ (-r0) p]
    rw [finish, shift_apply, hv q hq _ (leave hp) hs', hD q hq _ (z25 (leave hp)) hs',
      start, shift_apply, tick_neg']
  constraint := hv.constraint.mono fun h q hq p hp ho =>
    onShell_shift (h q hq _ (by width [hp, ho, tick_time (-r0) p, tick_χ (-r0) p]))
  cost h := by
    have h' := h.mono fun h => And.intro h.1 (leave h.2)
    have h₁ := all_trans (hv.cost h') (hD.change (h'.mono fun h => ⟨h.1, z25 h.2⟩))
    simpa only [finish, start, shift_sub, shift_neg] using all_shift h₁

theorem Proposal.secure [Canvas.API] [CoreAPI] [ColumnLaw] [WallPrep] [Anchor]
    (hg : Proposal g) : ∃ v, Secured g v := by
  obtain ⟨D, hD⟩ := WallPrep.complete hg.prelude
  obtain ⟨v, hv⟩ := Anchor.anchor (hD.adjustable hg)
  exact ⟨_, secured hD hv⟩

end

/-! ### Third step: evolution

The new trial is suitable for short evolution. Where we want to
commit exactly, a domain of dependence has remained unchanged in
both correction steps. So we can use the local preservation property
of `MatterShort`.
-/

theorem slab24 [Moment] : slab (24 * r0) ⊆ slab (30 * r0) :=
  slab_mono (by width [r0_pos])

theorem catchment_slab [Moment] : catchment ⊆ slab (24 * r0) :=
  fun _ hp => slab_mono (by width [r0_pos]) hp.1

section
variable [Scene] [Dial] [Sparse] [EmptyAPI] {g v : Hy Batch}

theorem Secured.near (hg : Proposal g) (hv : Secured g v) {q : Hy Control} {p : Hy (V 4)}
    (h : Ev (q ∈ controlSet ∧ p ∈ slab (24 * r0))) : Close .base rate (v q) p :=
  (hg.byEmpty (h.mono fun s => ⟨s.1, slab24 s.2⟩)).trans
    ((hv.regular.and h).mono fun s => tensor_basic (s.1 _ s.2.1 _ s.2.2).1)
    rate_tiny (absorb (hv.cost h) (slack_rate (h.mono And.left)))

theorem Secured.shortTrial [Canvas.API] [CoreAPI] (hg : Proposal g) (hv : Secured g v) :
    ShortTrial v where
  regular := hv.regular
  constraint := hv.constraint
  varies := hv.varies
  close h := (hv.near hg h).cost.mono (rate_bound (by norm_num))
  error h := by
    have h' := h.mono fun s => And.intro s.1 s.2.1
    have n₀ := hg.byEmpty (h'.mono fun s => ⟨s.1, slab24 s.2⟩)
    exact all_cancel ((hv.near hg h').Q_sub n₀.toByEmpty (hv.cost h'))
      (hg.error (h.mono fun s => ⟨s.1, slab24 s.2.1, s.2.2⟩))

end

theorem CommitAt.aired [Moment] [Dial] {g v : Tensor} {q : Control}
    (e : ∀ x ∈ slab (24 * r0), Save q x → v x = g x)
    {p : V 4} (hp : χ p ≤ π / 2) (hc : CommitAt g q p) : Aired v p ∧ v p = g p := by
  obtain ⟨t, ht, hp', h⟩ := hc
  refine ⟨⟨t, hp', fun x hx hd => ?_⟩, ?_⟩
  · obtain ⟨hs, hq⟩ := h x hx hd
    refine (Q_eq_canvas hx.2 ?_).trans hq
    filter_upwards [eventually_slab (hx.1.trans_lt ht), hs.eventually] with y hy hs hw
    exact e y (hy hw) hs
  · exact e p ⟨(hp'.trans ht).le, hp⟩ (h p ⟨hp'.le, hp⟩ (by width [hp'])).1

variable [Scene] [Dial]

theorem Secured.commitment {g v w : Hy Batch} (hv : Secured g v) (hw : ShortAnswer v w) :
    Commitment g w where
  valid := hw.valid
  varies := hw.varies
  agree := by
    filter_upwards [hv.support, hw.agree] with i hv hw q hq p hp hc
    obtain ⟨ha, he⟩ := hc.aired (hv q hq) hp.1.2
    exact (hw q hq p hp ha).trans he
  cost h := all_trans (hw.cost h) (hv.cost (h.mono fun s => ⟨s.1, catchment_slab s.2⟩))

theorem Proposal.commit [Sparse] [Canvas.API] [EmptyAPI] [CoreAPI]
    [Columns] [ColumnLaw] [WallPrep] [Anchor] [MatterShort]
    {g : Hy Batch} (hg : Proposal g) :
    ∃ w, Commitment g w := by
  obtain ⟨v, hv⟩ := hg.secure
  obtain ⟨w, hw⟩ := MatterShort.repair (hv.shortTrial hg)
  exact ⟨w, hv.commitment hw⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC
