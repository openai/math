module

public import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Wind
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import Mathlib.Analysis.SpecificLimits.Basic
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R

/-- Eventually positive sequence tending to zero. -/
def Decay (j : ℕ → ℝ) : Prop :=
  Tendsto j atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 < j n

/-- Flat on the power scale. -/
def Flat (j f : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Tendsto (fun n => f n / j n ^ N) atTop (𝓝 0)

variable {j f g : ℕ → ℝ}

lemma Decay.nz (hj : Decay j) : ∀ᶠ n in atTop, j n ≠ 0 := hj.2.mono fun _ h => h.ne'

lemma Decay.tendsto_pow (hj : Decay j) (N : ℕ) :
    Tendsto (fun n => j n ^ (N + 1)) atTop (𝓝 0) := by
  have := hj.1.pow (N + 1)
  rwa [zero_pow (Nat.succ_ne_zero N)] at this

lemma Flat.congr (hf : Flat j f) (h : ∀ᶠ n in atTop, f n = g n) : Flat j g :=
  fun N => (hf N).congr' (h.mono fun n e => congrArg (· / j n ^ N) e)

lemma Flat.sub (hf : Flat j f) (hg : Flat j g) :
    Flat j (fun n => f n - g n) := by
  intro N
  simp_rw [sub_div]
  exact sub_zero (0 : ℝ) ▸ (hf N).sub (hg N)

lemma Flat.cancel_pow (hj : Decay j) (k : ℕ)
    (hf : Flat j (fun n => j n ^ k * f n)) : Flat j f :=
  fun N => (hf (k + N)).congr' (hj.nz.mono fun n hn => by
    show j n ^ k * f n / j n ^ (k + N) = _
    rw [pow_add, mul_div_mul_left _ _ (pow_ne_zero k hn)])

lemma Flat.mul_left {b : ℝ} (hf : Flat j f) (hg : Tendsto g atTop (𝓝 b)) :
    Flat j (fun n => g n * f n) := by
  intro k
  simp_rw [mul_div_assoc]
  exact mul_zero b ▸ hg.mul (hf k)

lemma Flat.of_abs_le (hj : Decay j)
    (h : ∀ N : ℕ, ∀ᶠ n in atTop, |f n| ≤ j n ^ (N + 1)) : Flat j f := by
  intro N
  refine squeeze_zero_norm' ?_ hj.1
  filter_upwards [h N, hj.2] with n hn hp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp N), div_le_iff₀ (pow_pos hp N)]
  exact (pow_succ' _ _).subst hn

private lemma Flat.of_probe (hj : Decay j)
    (h : ∀ N : ℕ, ∃ (c r : ℕ → ℝ) (c' r' : ℝ),
      c' ≠ 0 ∧ Tendsto c atTop (𝓝 c') ∧ Tendsto r atTop (𝓝 r') ∧
      Flat j (fun n => c n * f n + j n ^ (N + 1) * r n)) :
    Flat j f := by
  intro N
  obtain ⟨c, r, c', r', hc', hc, hr, hf⟩ := h N
  have h' := ((hf N).sub (hj.1.mul hr)).div hc hc'
  rw [zero_mul, sub_zero, zero_div] at h'
  refine h'.congr' ?_
  filter_upwards [hc.eventually_ne hc', hj.nz] with n hcn hjn
  show ((c n * f n + _) / _ - _) / _ = _
  rw [add_div, mul_div_assoc, pow_succ, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero N hjn),
    add_sub_cancel_right, mul_div_cancel_left₀ _ hcn]

/-! ## Peeling coefficients -/

private lemma secants {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℕ → E → ℝ} {f : E → ℝ} {x : E}
    (h : CConv ∞ atTop x F f) :
    ∃ (L : ℕ → E × E → E →L[ℝ] ℝ) (l : E × E → E →L[ℝ] ℝ),
      CConv ∞ atTop (x, x) L l ∧
      (∀ᶠ s in atTop ×ˢ 𝓝 (x, x),
        F s.1 s.2.2 = F s.1 s.2.1 + L s.1 s.2 (s.2.2 - s.2.1)) ∧
      ∀ᶠ n in atTop, L n (x, x) = fderiv ℝ (F n) x := by
  refine ⟨_, _, h.secantL (m := ∞) le_rfl, ?_, .of_forall fun _ => secantL_self⟩
  filter_upwards [h.eventually_secantL_apply (by decide)] with z hz
  rw [hz, add_sub_cancel]

section
/-- Probe at arguments of order $s^2$, sensitivity of order $s^k$,
where $s=j^{N+1}$. All leading coefficients converge and are nonzero
in the limit (allowed to depend on $N$). -/
private def Probes (j : ℕ → ℝ) (k : ℕ) (A G : ℕ → ℝ → ℝ) : Prop :=
  ∀ N : ℕ,
    let s := fun n => j n ^ (N + 1)
    ∃ (x u c d : ℕ → ℝ) (u' c' d' : ℝ),
      u' ≠ 0 ∧ c' ≠ 0 ∧ d' ≠ 0 ∧
      Tendsto u atTop (𝓝 u') ∧ Tendsto c atTop (𝓝 c') ∧ Tendsto d atTop (𝓝 d') ∧
      Tendsto x atTop (𝓝 0) ∧ (∀ᶠ n in atTop, x n = s n ^ 2 * u n) ∧
      Flat j (fun n => c n * A n (x n) + s n ^ k * (d n * G n (x n)))

variable {A B G : ℕ → ℝ → ℝ} {k : ℕ}

private def SmoothSeq (A : ℕ → ℝ → ℝ) : Prop :=
  ∃ A₀, CConv ∞ atTop 0 A A₀

private def Slope (A B : ℕ → ℝ → ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) →
  ∀ᶠ n in atTop, A n (x n) = A n 0 + x n * B n (x n)

private lemma SmoothSeq.factor (h : SmoothSeq A) :
    ∃ B : ℕ → ℝ → ℝ, SmoothSeq B ∧
      (∀ᶠ s in atTop ×ˢ 𝓝 0, A s.1 s.2 = A s.1 0 + s.2 * B s.1 s.2) ∧
      ∀ᶠ n in atTop, B n 0 = fderiv ℝ (A n) 0 1 := by
  obtain ⟨_, h⟩ := h
  obtain ⟨L, _, hL, hA, h0⟩ := secants h
  have hpair : CConv ∞ (atTop : Filter ℕ) (0 : ℝ)
      (fun _ t => ((0 : ℝ), t)) (fun t => (0, t)) :=
    cConv_zero.prodMk cConv_id
  refine ⟨_, ⟨_, (hpair.post hL).clm_apply (cConv_const (tendsto_const_nhds (x := 1)))⟩, ?_,
    h0.mono fun n hn => DFunLike.congr_fun hn _⟩
  filter_upwards [hpair.tendsto_nhds.eventually hA] with s hs
  rw [hs, sub_zero, ← smul_eq_mul (a := s.2), ← map_smul, smul_eq_mul, mul_one]

private lemma SmoothSeq.slope (h : SmoothSeq A) : ∃ B, SmoothSeq B ∧ Slope A B := by
  obtain ⟨B, hB, hAB, -⟩ := h.factor
  exact ⟨B, hB, fun _ hx => (tendsto_id.prodMk hx).eventually hAB⟩

/-- The constant coefficient is flat: after all, the remainder only contributes
at higher order in the probe scale, which we can take arbitrarily small. -/
private lemma Probes.first (hj : Decay j) (hA : SmoothSeq A) (hG : SmoothSeq G)
    (h : Probes j (k + 1) A G) : Flat j (fun n => A n 0) := by
  obtain ⟨B, ⟨_, hB⟩, hAB⟩ := hA.slope
  obtain ⟨_, hG⟩ := hG
  apply Flat.of_probe hj
  intro N
  obtain ⟨x, u, c, d, _, _, _, _, hc', _, hu, hc, hd, hx, hxu, hF⟩ := h N
  have hs := hj.tendsto_pow N
  refine ⟨_, _, _, _, hc', hc,
    (hs.mul ((hc.mul hu).mul (hB.tendsto_apply hx))).add
      ((hs.pow k).mul (hd.mul (hG.tendsto_apply hx))), hF.congr ?_⟩
  filter_upwards [hAB x hx, hxu] with n hen hxn
  rw [hen, hxn]
  ring

private lemma Probes.next (hj : Decay j) (h : Probes j (k + 2) A G)
    (ha : Flat j (fun n => A n 0)) (hb : Slope A B) : Probes j k B G := by
  intro N
  obtain ⟨x, u, c, d, _, _, _, hu', hc', hd', hu, hc, hd, hx, hxu, hF⟩ := h N
  refine ⟨_, _, _, _, _, _, _, hu', mul_ne_zero hc' hu', hd', hu, hc.mul hu, hd, hx, hxu, ?_⟩
  apply Flat.cancel_pow hj ((N + 1) * 2)
  refine (hF.sub (ha.mul_left hc)).congr ?_
  filter_upwards [hb x hx, hxu] with n hen hxn
  rw [hen, hxn]
  ring

/-- Last peel, when the second function gets to lead. -/
private lemma Probes.swap (hj : Decay j) (h : Probes j 1 A G)
    (ha : Flat j (fun n => A n 0)) (hb : Slope A B) : Probes j 1 G B := by
  intro N
  obtain ⟨x, u, c, d, _, _, _, hu', hc', hd', hu, hc, hd, hx, hxu, hF⟩ := h N
  refine ⟨_, _, _, _, _, _, _, hu', hd', mul_ne_zero hc' hu', hu, hd, hc.mul hu, hx, hxu, ?_⟩
  apply Flat.cancel_pow hj (N + 1)
  refine (hF.sub (ha.mul_left hc)).congr ?_
  filter_upwards [hb x hx, hxu] with n hen hxn
  rw [hen, hxn]
  ring

private lemma Probes.second (hj : Decay j) (hA : SmoothSeq A) (hG : SmoothSeq G)
    (h : Probes j (2 * k + 1) A G) : Flat j (fun n => G n 0) := by
  induction k generalizing A with
  | zero =>
    obtain ⟨_, hB, hAB⟩ := hA.slope
    exact first hj hG hB (swap hj h (first hj hA hG h) hAB)
  | succ k ih =>
    obtain ⟨_, hB, hAB⟩ := hA.slope
    exact ih hB (next hj h (first hj hA hG h) hAB)

end

/-!
## Local solvability criterion

Suppose a scalar function has a zero with last-variable derivative $d$.
Unless $d=0$, the zero can be continued as a graph on a ball of
radius comparable with $d^2$, given uniform smooth control.
We prove a germ version by rescaling and the qualitative IFT.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial derivative in the would-be solved variable. -/
def da {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E × ℝ → V) (z : E × ℝ) : V := fderiv ℝ F z (0, 1)

lemma da_conv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℕ → E × ℝ → V} {f : E × ℝ → V} {z : E × ℝ}
    (h : CConv ∞ atTop z F f) :
    CConv ∞ atTop z (fun n => da (F n)) (da f) :=
  (h.fderiv (k' := ∞) le_rfl).clm (ContinuousLinearMap.apply ℝ V (0, 1))

/-- A regular solution (on a smooth graph of solutions). This is all we
need; we don't have to track nonvanishing derivatives for this predicate. -/
def Solves (F : E × ℝ → ℝ) (z : E × ℝ) : Prop :=
  ∃ g : E → ℝ, g z.1 = z.2 ∧
    ∀ᶠ t in 𝓝 z.1, ContDiffAt ℝ ∞ g t ∧ F (t, g t) = 0

variable [FiniteDimensional ℝ E]

section Local

variable {F : ℕ → E × ℝ → ℝ} {f : E × ℝ → ℝ} {x : E} {X : ℕ → E}

omit [FiniteDimensional ℝ E] in
private lemma expand_solution
    (h : CConv ∞ atTop (x, 0) F f)
    (hx : Tendsto X atTop (𝓝 x))
    (h0 : ∀ᶠ n in atTop, F n (X n, 0) = 0) :
    ∃ B : ℕ → ℝ → ℝ, SmoothSeq B ∧ ∀ᶠ z in atTop ×ˢ 𝓝 0,
      F z.1 (X z.1, z.2) = z.2 * (da (F z.1) (X z.1, 0) + z.2 * B z.1 z.2) := by
  have hu : SmoothSeq (fun n t => F n (X n, t)) :=
    ⟨_, ((cConv_const hx).prodMk cConv_id).post h⟩
  obtain ⟨a, ha, h1, h1'⟩ := hu.factor
  obtain ⟨B, hB, h2, -⟩ := ha.factor
  refine ⟨B, hB, ?_⟩
  have hd := (tendsto_id.prodMk (hx.prodMk_nhds tendsto_const_nhds)).eventually
    h.eventually_contDiffAt
  filter_upwards [h1, h2, tendsto_fst.eventually (h0.and (h1'.and hd))]
    with z h1 h2 ⟨h0, h1', hd⟩
  rw [h1, h0, zero_add, h2, h1']
  have he := (hd.differentiableAt (by decide)).hasFDerivAt.comp 0
    ((hasFDerivAt_const (X z.1) (0 : ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))
  have e : fderiv ℝ (fun t => F z.1 (X z.1, t)) 0 1 = da (F z.1) (X z.1, 0) :=
    DFunLike.congr_fun he.fderiv 1
  rw [e]

/-- Divide by d² in the rescaled coordinates. First on the a-line
use the expansion F(X,t) = t (d + t B(t)) with t = d a; we get
a (1 + a B(t)), derivative 1 at zero. Then the move by d² in
the first argument just adds a secant term. -/
private lemma rescaled
    (h : CConv ∞ atTop (x, 0) F f)
    (hx : Tendsto X atTop (𝓝 x))
    (h0 : ∀ᶠ n in atTop, F n (X n, 0) = 0) :
    let d := fun n => da (F n) (X n, 0)
    ∃ (G : ℕ → E × ℝ → ℝ) (g : E × ℝ → ℝ), CConv ∞ atTop (0, 0) G g ∧
      g (0, 0) = 0 ∧ (fderiv ℝ (fun a => g (0, a)) 0).IsInvertible ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 (0, 0),
        F z.1 (X z.1 + d z.1 ^ 2 • z.2.1, d z.1 * z.2.2) = d z.1 ^ 2 * G z.1 z.2 := by
  intro d
  let d₀ := da f (x, 0)
  have hd : Tendsto d atTop (𝓝 d₀) := (da_conv h).tendsto_apply (hx.prodMk_nhds tendsto_const_nhds)
  obtain ⟨B, ⟨b, hB⟩, hE⟩ := expand_solution h hx h0
  obtain ⟨L, l, hL, hsec, -⟩ := secants h
  have i := cConv_id (k := ∞) (l := (atTop : Filter ℕ)) (x := ((0 : E), (0 : ℝ)))
  have t := (cConv_const hd).mul i.snd
  have s := ((cConv_const hx).add (((cConv_const hd).pow 2).smul i.fst)).prodMk t
  have st := (((cConv_const hx).prodMk t).prodMk s)
  have ht : d₀ * 0 = 0 := mul_zero _
  have hs : ((x, d₀ * 0), x + d₀ ^ 2 • 0, d₀ * 0) = ((x, 0), x, 0) := by
    rw [ht, smul_zero, add_zero]
  refine ⟨_, _,
    (i.snd.mul ((cConv_const (tendsto_const_nhds (x := (1 : ℝ)))).add
      (i.snd.mul (t.post (ht.symm ▸ hB))))).add
        ((st.post (hs.symm ▸ hL)).clm_apply (i.fst.prodMk cConv_zero)),
    ?_, ?_, ?_⟩
  · simp only [Prod.mk_zero_zero, zero_mul, map_zero, add_zero]
  · simp only [Prod.mk_zero_zero, map_zero, add_zero]
    have hb : DifferentiableAt ℝ (fun a => b (d₀ * a)) 0 :=
      ((ht.symm ▸ hB.contDiffAt).differentiableAt (by decide)).comp 0
        (differentiableAt_id.const_mul d₀)
    have he : DifferentiableAt ℝ (fun a => 1 + a * b (d₀ * a)) 0 :=
      (differentiableAt_const _).add (differentiableAt_id.mul hb)
    rw [fderiv_fun_mul (c := fun a => a) differentiableAt_id he, zero_smul, zero_mul, add_zero,
      zero_add, one_smul, fderiv_fun_id]
    exact ⟨.refl ℝ ℝ, rfl⟩
  · have tm : Tendsto _ _ (atTop ×ˢ 𝓝 (d₀ * 0)) := t.tendsto_nhds
    rw [ht] at tm
    filter_upwards [st.tendsto_nhds.eventually (hs.symm ▸ hsec),
      tm.eventually hE] with z hsec hE
    have hh : ((X z.1 + d z.1 ^ 2 • z.2.1, d z.1 * z.2.2) - (X z.1, d z.1 * z.2.2)) =
        d z.1 ^ 2 • (z.2.1, (0 : ℝ)) :=
      Prod.ext (add_sub_cancel_left ..) ((sub_self _).trans (smul_zero _).symm)
    rw [hsec, hE, hh, map_smul, smul_eq_mul]
    have alg (a b c l : ℝ) :
        a * b * (a + a * b * c) + a ^ 2 * l = a ^ 2 * (b * (1 + b * c) + l) := by ring
    exact alg _ _ _ _

lemma lift_near {I V : Type*} [TopologicalSpace V] {l : Filter I} {x : V} {p : I × V → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) : ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, p (z.1, y) := by
  obtain ⟨_, hs, _, ht, h⟩ := mem_prod_iff.mp h
  filter_upwards [tendsto_fst.eventually hs,
    tendsto_snd.eventually (eventually_eventually_nhds.mpr ht)]
    with z hz hz' using hz'.mono fun _ hy => h ⟨hz, hy⟩

omit [FiniteDimensional ℝ E] in
private lemma solves_scaled {F : E × ℝ → ℝ} {X x : E} {s : ℝ} {g : E → ℝ}
    (hs : s ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ F (X + s • y, g y) = 0) :
    Solves F (X + s • x, g x) := by
  let v := fun y => s⁻¹ • (y - X)
  have hc (y) : ContDiffAt ℝ ∞ v y :=
    contDiffAt_const.smul (contDiffAt_id.sub contDiffAt_const)
  have hv : v (X + s • x) = x := by unfold v; rw [add_sub_cancel_left, inv_smul_smul₀ hs]
  have ht := (hc (X + s • x)).continuousAt.tendsto
  rw [hv] at ht
  refine ⟨g ∘ v, congrArg g hv, ?_⟩
  filter_upwards [ht.eventually hg] with y hy
  refine ⟨hy.1.comp y (hc y), ?_⟩
  have e : X + s • v y = y := by unfold v; rw [smul_inv_smul₀ hs, add_sub_cancel]
  rw [e] at hy
  exact hy.2

private lemma solve_near
    (h : CConv ∞ atTop (x, 0) F f)
    (hx : Tendsto X atTop (𝓝 x))
    (h0 : ∀ᶠ n in atTop, F n (X n, 0) = 0) :
    let d := fun n => da (F n) (X n, 0)
    ∃ ψ : ℕ → E → ℝ, Tendsto (fun z : ℕ × E => ψ z.1 z.2) (atTop ×ˢ 𝓝 0) (𝓝 0) ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 0, d z.1 ≠ 0 →
        Solves (F z.1) (X z.1 + d z.1 ^ 2 • z.2, ψ z.1 z.2) := by
  intro d
  have hd := (da_conv h).tendsto_apply (hx.prodMk_nhds tendsto_const_nhds)
  obtain ⟨G, g, cg, g0, gd, ge⟩ := rescaled h hx h0
  obtain ⟨p, q, hpq⟩ : ∃ p q, ImplicitConv ∞ atTop 0 0 G g p q :=
    ⟨_, _, cg.implicit (by decide) g0 gd⟩
  have c := (cConv_const hd).mul hpq.conv
  have ht := c.tendsto
  rw [hpq.center, mul_zero] at ht
  refine ⟨fun n y => d n * p n y, ht, ?_⟩
  have hh := (cConv_id.prodMk hpq.conv).tendsto_nhds
  rw [hpq.center] at hh
  have hev := c.eventually_contDiffAt.and (hpq.solves.and (hh.eventually ge))
  filter_upwards [lift_near hev] with z hz hd
  apply solves_scaled (g := fun y => d z.1 * p z.1 y) (pow_ne_zero _ hd)
  filter_upwards [hz] with y hy
  refine ⟨hy.1, ?_⟩
  have he := hy.2.2
  rw [hy.2.1, mul_zero] at he
  exact he

private lemma flat_da {P : ℕ → E → Prop}
    (hj : Decay j) (h : CConv ∞ atTop (x, 0) F f)
    (hx : Tendsto X atTop (𝓝 x)) (h0 : ∀ᶠ n in atTop, F n (X n, 0) = 0)
    (hdense : ∀ N : ℕ, ∀ᶠ n in atTop, ∃ y, P n y ∧ dist y (X n) < j n ^ N)
    (hmiss : ∀ᶠ z in atTop ×ˢ 𝓝 (x, 0), P z.1 z.2.1 → ¬ Solves (F z.1) z.2) :
    Flat j (fun n => da (F n) (X n, 0)) := by
  obtain ⟨ψ, ht, hs⟩ := solve_near h hx h0
  let d := fun n => da (F n) (X n, 0)
  have hd := (da_conv h).tendsto_apply (hx.prodMk_nhds tendsto_const_nhds)
  have he : Tendsto (fun z : ℕ × E => X z.1 + d z.1 ^ 2 • z.2)
      (atTop ×ˢ 𝓝 0) (𝓝 x) := by
    have hh := (hx.comp tendsto_fst).add (((hd.pow 2).comp tendsto_fst).smul
      (tendsto_snd (g := 𝓝 (0 : E))))
    rwa [smul_zero, add_zero] at hh
  have hb : ∀ᶠ z : ℕ × E in atTop ×ˢ 𝓝 0, d z.1 ≠ 0 → ¬ P z.1 (X z.1 + d z.1 ^ 2 • z.2) := by
    filter_upwards [hs, (tendsto_fst.prodMk (he.prodMk_nhds ht)).eventually hmiss]
      with z zs zm zn zp using zm zp (zs zn)
  obtain ⟨_, hn, _, he, hb⟩ := mem_prod_iff.mp hb
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp he
  apply Flat.of_abs_le hj
  intro N
  filter_upwards [hn, hj.2, hj.1.eventually (gt_mem_nhds hε), hdense ((N + 1) * 2 + 1)]
    with n hn hp hε hy
  obtain ⟨y, hy, hy'⟩ := hy
  by_contra! hdn
  have dn := abs_pos.mp ((pow_pos hp _).trans hdn)
  let r := d n ^ 2
  have rp : 0 < r := sq_pos_of_ne_zero dn
  have ha : (j n ^ (N + 1)) ^ 2 ≤ r :=
    (pow_le_pow_left₀ (pow_nonneg hp.le _) hdn.le 2).trans_eq (sq_abs _)
  have hv : r⁻¹ • (y - X n) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr rp), inv_mul_lt_iff₀ rp, ← dist_eq_norm]
    refine hy'.trans_le ?_
    rw [pow_succ, pow_mul]
    exact mul_le_mul ha hε.le hp.le rp.le
  have hnot : ¬ P n (X n + r • (r⁻¹ • (y - X n))) :=
    hb (a := (n, _)) ⟨hn, he hv⟩ dn
  rw [smul_inv_smul₀ rp.ne', add_sub_cancel] at hnot
  exact hnot hy

end Local

/-!
## Applying the probes to the wind residual

`B` is the joint binding on an open link, `G` the momentum gap.
On filling with a wind, the gap derivative acquires a coefficient
of order $B^{5/2}$. We must detect a sufficiently nonflat
last-variable derivative of the residual $B-\mathtt{wb}(G)$
*at one of its zeros*. Use $B$ itself as argument on a transversal.
-/

private lemma cube_mesh (hj : Decay j) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, Wind.IsMesh ((j n * v n) ^ 2, (j n * v n) ^ 3) := by
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr hj)
  have hv := (tendsto_nat_ceil_div_atTop.comp ht).inv₀ one_ne_zero
  rw [inv_one] at hv
  refine ⟨_, hv, ?_⟩
  filter_upwards [hj.2] with n hn
  let k := ⌈(j n)⁻¹⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (inv_pos.mpr hn)
  refine ⟨k ^ 3, pow_pos hk _, ?_⟩
  have hh : j n * ((k : ℝ) / (j n)⁻¹)⁻¹ = (k : ℝ)⁻¹ := by
    rw [inv_div, ← mul_div_assoc, mul_inv_cancel₀ hn.ne', one_div]
  change ((j n * ((k : ℝ) / (j n)⁻¹)⁻¹) ^ 2, (j n * ((k : ℝ) / (j n)⁻¹)⁻¹) ^ 3) = _
  rw [hh, Wind.mesh, Nat.cast_pow, ← inv_pow, ← Real.rpow_natCast_mul (by positivity)]
  norm_num

def residual {Y : Type} (p η : Pair) (B G : Y → ℝ) : Y → ℝ :=
  fun z => B z - Wind.wb p η (G z)

variable {p : Pair}

private lemma residual_conv {x : E} {B G : ℕ → E → ℝ} {b g : E → ℝ} {η : ℕ → Pair}
    (hp : Wind.Pos p) (hη : Tendsto η atTop (𝓝 0))
    (hb : CConv ∞ atTop x B b) (hg : CConv ∞ atTop x G g) :
    CConv ∞ atTop x (fun n => residual p (η n) (B n) (G n)) b := by
  have hw : ∀ᶠ y in 𝓝 (0, g x),
      ContDiffAt ℝ ∞ (fun z : Pair × ℝ => Wind.wb p z.1 z.2) y :=
    (Wind.Safe.eventually (l := 𝓝 ((0 : Pair), g x)) (hp.safe_zero (g x)) tendsto_const_nhds
      continuousAt_fst.tendsto continuousAt_snd.tendsto).mono fun _ h =>
      Wind.contDiffAt_wb contDiffAt_const contDiffAt_id.fst contDiffAt_id.snd h
  refine (hb.sub (((cConv_const hη).prodMk hg).comp_left hw)).congr
    (.of_forall fun _ => rfl) (.of_forall fun _ => ?_)
  simp only [Wind.wb, Prod.fst_zero, zero_mul, sub_zero]

omit [FiniteDimensional ℝ E] in
private lemma da_residual {η : Pair} {B G : E × ℝ → ℝ} {z}
    (hb : DifferentiableAt ℝ B z) (hg : DifferentiableAt ℝ G z)
    (hw : Wind.Safe p η (G z)) :
    da (residual p η B G) z =
      da B z - η.1 * η.2 * Wind.slope p η.1 (η.2 * G z) * da G z := by
  have h := (hb.hasFDerivAt.sub
    ((Wind.Safe.wb_hasDerivAt hw).hasFDerivAt.comp z hg.hasFDerivAt)).fderiv
  rw [mul_comm _ (da G z)]
  exact DFunLike.congr_fun h (0, 1)

private lemma unit_curve {F : ℕ → ℝ → ℝ} {f}
    (h : CConv ∞ atTop 0 F f) (he : ∀ᶠ t in 𝓝 0, f t = t) :
    CConv ∞ atTop 0 F id :=
  h.congr (.of_forall fun _ => rfl) (he.mono fun _ e => e.symm)

private lemma curve_inverse {F : ℕ → ℝ → ℝ} (h : CConv ∞ atTop 0 F id) :
    ∃ u, CConv ∞ atTop 0 u id ∧
       ∀ᶠ z in atTop ×ˢ 𝓝 0, F z.1 (u z.1 z.2) = z.2 := by
  have i := cConv_id (k := ∞) (l := (atTop : Filter ℕ)) (x := ((0 : ℝ), (0 : ℝ)))
  have c := (i.snd.post h).sub i.fst
  have d : (fderiv ℝ (fun y : ℝ => y - 0) 0).IsInvertible := by
    simp only [sub_zero, fderiv_fun_id]
    exact ⟨.refl .., rfl⟩
  have r := c.implicit_graph (q := id) (by decide) continuousAt_id
    (.of_forall fun x => sub_self x) d
  exact ⟨_, r.conv, r.solves.mono fun _ e => sub_eq_zero.mp e⟩

variable {x : E} {B G : ℕ → E × ℝ → ℝ} {b g : E × ℝ → ℝ} {P : ℕ → E → Prop}

private lemma make_probes_aux
    (hp : Wind.Pos p) (hj : Decay j)
    (hb : CConv ∞ atTop (x, 0) B b) (hg : CConv ∞ atTop (x, 0) G g)
    (hmiss : ∀ η : ℕ → Pair, Tendsto η atTop (𝓝 0) → (∀ᶠ n in atTop, Wind.IsMesh (η n)) →
      ∀ᶠ z in atTop ×ˢ 𝓝 (x, 0),
        P z.1 z.2.1 → ¬ Solves (residual p (η z.1) (B z.1) (G z.1)) z.2)
    {Y : ℕ → ℝ → E} {γ : ℝ → E}
    (hy : CConv ∞ atTop 0 Y γ) (hx : γ 0 = x)
    (hγ : ∀ᶠ t in 𝓝 0, b (γ t, 0) = t)
    (hid : ∀ᶠ z in atTop ×ˢ 𝓝 0, B z.1 (Y z.1 z.2, 0) = z.2)
    (hdense : ∀ N : ℕ, ∀ᶠ z in atTop ×ˢ 𝓝 0,
      ∃ y, P z.1 y ∧ dist y (Y z.1 z.2) < j z.1 ^ N) :
    Probes j 5 (fun n t => da (B n) (Y n t, 0)) (fun n t => da (G n) (Y n t, 0)) := by
  intro N s
  have hs : Decay s := ⟨hj.tendsto_pow N, hj.2.mono fun _ h => pow_pos h _⟩
  obtain ⟨v, hv, hm⟩ := cube_mesh hs
  let η := fun n => ((s n * v n) ^ 2, (s n * v n) ^ 3)
  have hv0 := hs.1.mul hv
  rw [zero_mul] at hv0
  have he : Tendsto η atTop (𝓝 0) := by
    have he := (hv0.pow 2).prodMk_nhds (hv0.pow 3)
    rw [zero_pow (by decide), zero_pow (by decide)] at he
    exact he
  subst x
  have rc := residual_conv hp he hb hg
  have cy := unit_curve ((hy.prodMk cConv_zero).post rc) hγ
  obtain ⟨r, cr, hr⟩ := curve_inverse cy
  let t := fun n => r n 0
  let z := fun n => (Y n (t n), (0 : ℝ))
  have ht : Tendsto t atTop (𝓝 0) := cr.tendsto_center
  have hroot : ∀ᶠ n in atTop, residual p (η n) (B n) (G n) (z n) = 0 :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually hr
  have hz : Tendsto z atTop (𝓝 (γ 0, 0)) := (hy.tendsto_apply ht).prodMk_nhds tendsto_const_nhds
  have hflat := flat_da hj rc (hy.tendsto_apply ht) hroot
    (fun N => (tendsto_id.prodMk ht).eventually (hdense N)) (hmiss η he hm)
  have hgap := hg.tendsto_apply hz
  have hh := he.fst_nhds.prodMk_nhds (he.snd_nhds.mul hgap)
  rw [Prod.fst_zero, Prod.snd_zero, zero_mul] at hh
  have hfac := (Wind.contDiffAt_factor (x := ((0 : ℝ), (0 : ℝ))) (k := ∞) contDiffAt_const
    contDiffAt_id.fst contDiffAt_id.snd hp.regular_zero).continuousAt.tendsto.comp hh
  have hslope := (Wind.contDiffAt_slope (x := ((0 : ℝ), (0 : ℝ))) (k := ∞) contDiffAt_const
    contDiffAt_id.fst contDiffAt_id.snd hp.regular_zero).continuousAt.tendsto.comp hh
  refine ⟨_, _, _, _, _, 1, _,
    mul_ne_zero (pow_ne_zero _ one_ne_zero) hp.regular_zero.factor_pos.ne',
    one_ne_zero, neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ one_ne_zero)
      hp.regular_zero.slope_pos.ne'),
    (hv.pow 2).mul hfac, tendsto_const_nhds, ((hv.pow 5).mul hslope).neg, ht,
    ?_, hflat.congr ?_⟩
  · filter_upwards [hroot, (tendsto_id.prodMk ht).eventually hid] with n hr hi
    rw [← mul_assoc, ← mul_pow]
    exact hi.symm.trans (sub_eq_zero.mp hr)
  · have hw := Wind.Safe.eventually (hp.safe_zero _) tendsto_const_nhds he hgap
    filter_upwards [(tendsto_id.prodMk hz).eventually
      (hb.eventually_contDiffAt.and hg.eventually_contDiffAt), hw] with n hn hw
    refine (da_residual (hn.1.differentiableAt (by decide))
      (hn.2.differentiableAt (by decide)) hw).trans ?_
    have alg (a s v k b : ℝ) :
        a - (s * v) ^ 2 * (s * v) ^ 3 * k * b = 1 * a + s ^ 5 * (-(v ^ 5 * k) * b) := by ring
    exact alg ..

private lemma Probes.result {A G : ℕ → ℝ → ℝ} {a g : ℝ → ℝ}
    (h : Probes j 5 A G) (hj : Decay j)
    (ha : CConv ∞ atTop 0 A a) (hg : CConv ∞ atTop 0 G g) :
    Flat j (fun n => A n 0) ∧ Flat j (fun n => G n 0) :=
  ⟨first hj ⟨_, ha⟩ ⟨_, hg⟩ h, second (k := 2) hj ⟨_, ha⟩ ⟨_, hg⟩ h⟩

/-- Detection lemma. `P` designates target points approaching a
transversal curve more closely than arbitrary powers of `j`.
We would like to hit such a point with a regular solution: a zero
of the residual that extends to a smooth graph.

If this fails for all vanishing winds, both the last-variable
derivatives (of binding and gap) must be flat somewhere. -/
theorem schur
    (hp : Wind.Pos p) (hj : Decay j)
    (hb : CConv ∞ atTop (x, 0) B b) (hg : CConv ∞ atTop (x, 0) G g)
    (hmiss : ∀ η : ℕ → Pair, Tendsto η atTop (𝓝 0) → (∀ᶠ n in atTop, Wind.IsMesh (η n)) →
      ∀ᶠ z in atTop ×ˢ 𝓝 (x, 0),
        P z.1 z.2.1 → ¬ Solves (residual p (η z.1) (B z.1) (G z.1)) z.2)
    {γ : ℝ → E} (hy : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ γ t)
    (hx : γ 0 = x) (hγ : ∀ᶠ t in 𝓝 0, b (γ t, 0) = t)
    (hdense : ∀ N : ℕ, ∀ᶠ z in atTop ×ˢ 𝓝 0,
      ∃ y, P z.1 y ∧ dist y (γ z.2) < j z.1 ^ N) :
    ∃ X : ℕ → E, Tendsto X atTop (𝓝 x) ∧
      Flat j (fun n => da (B n) (X n, 0)) ∧
      Flat j (fun n => da (G n) (X n, 0)) := by
  subst x
  have c := unit_curve (((cConv_fixed hy).prodMk cConv_zero).post hb) hγ
  obtain ⟨u, cu, hu⟩ := curve_inverse c
  have cy := cu.post (cConv_fixed hy)
  have h := make_probes_aux hp hj hb hg hmiss cy rfl hγ hu
    (fun N => cu.tendsto_nhds.eventually (hdense N))
  have a := (cy.prodMk cConv_zero).post (da_conv hb)
  have g := (cy.prodMk cConv_zero).post (da_conv hg)
  have r := h.result hj a g
  exact ⟨_, cy.tendsto_center, r⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.R
