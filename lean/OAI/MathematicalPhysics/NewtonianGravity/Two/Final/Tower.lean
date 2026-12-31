module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Basic
import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Composing geometrically small shifts

We compose shifts in space, with parameters. The compositions grow on the
right, as in the columns. With geometric bounds through `k+1` derivatives
we prove convergence (and rate) through `k`. We allow also a last,
alternative shift (leg). We use two sets of estimates:

* Displacements in spatial C¹ uniformly small. Here we give explicit
  bounds just by induction.
* Mixed estimates, also with respect to parameters (constants may be
  large). Key device: to bound compositions uniformly in C^(k+1), work
  in the reverse order, composing small shifts on the *outside* of a tail.
  We show one may perturb on the inside by any map small enough at that
  length. Now length increments, a change from the inside, cost one extra
  derivative. Sum the series.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Tower
open Set Filter Metric
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section Series

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {V : ℕ → ℝ}

private theorem sum_bound {k : ℕ} (hV : Summable V) (hs : IsOpen s) {x : E} (hx : x ∈ s)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℕ → E → F} (hg : ∀ n, ∀ y ∈ s, CBound k (g n) y (V n)) :
    CBound k (fun y => ∑' n, g n y) x (∑' n, V n) := by
  induction k generalizing F with
  | zero =>
    have hc := continuousOn_tsum (f := g) (s := s)
      (fun n y h => (hg n y h).contDiffAt.continuousAt.continuousWithinAt)
      hV (fun n y h => (hg n y h).norm_le)
    refine ⟨(contDiffOn_zero.2 hc).contDiffAt (hs.mem_nhds hx), ?_⟩
    rintro _ (_|_)
    rw [norm_iteratedFDeriv_zero]
    exact tsum_of_norm_bounded hV.hasSum (fun n => (hg n x hx).norm_le)
  | succ k ih =>
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hs x hx
    have m := mem_ball_self (x := x) hr
    have h (y) := hasFDerivAt_tsum_of_isPreconnected (x := y) (𝕜 := ℝ) (f := g)
      (f' := fun n => fderiv ℝ (g n)) hV isOpen_ball (convex_ball ..).isPreconnected
      (fun n y hy => ((hg n y (sub hy)).contDiffAt.differentiableAt
        (by simp)).hasFDerivAt)
      (fun n y hy => (hg n y (sub hy)).norm_fderiv_le (by omega))
      m (hV.of_norm_bounded fun n => (hg n x hx).norm_le)
    refine CBound.of_fderiv ((ih (g := fun n => fderiv ℝ (g n))
      (fun n y hy => (hg n y hy).fderiv)).congr ?_) ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds m] with y hy using (h y hy).fderiv
    · filter_upwards [isOpen_ball.mem_nhds m] with y hy using (h y hy).differentiableAt
    · exact tsum_of_norm_bounded hV.hasSum (fun n => (hg n x hx).norm_le)

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem tail_bound {k : ℕ} (hs : IsOpen s)
    {ρ C : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1/2)) {g : ℕ → E → F}
    (hg : ∀ n, ∀ y ∈ s, CBound k (fun z => g (n+1) z - g n z) y (C * ρ^n)) :
    ∃ f : E → F, ∀ n, ∀ y ∈ s,
      CBound k (fun z => g n z - f z) y (C / (1-ρ) * ρ^n) := by
  let d (n) (x) := g (n+1) x - g n x
  refine ⟨fun z => g 0 z + ∑' i, d i z, ?_⟩
  intro n y hy
  have geo := hasSum_geometric_of_lt_one hρ.1.le (by est [hρ.2])
  have series : HasSum (fun i => C * ρ^(i+n)) (C / (1-ρ) * ρ^n) := by
    simp only [pow_add, ← mul_assoc, div_eq_mul_inv]
    exact (geo.mul_left C).mul_right _
  rw [← series.tsum_eq]
  refine (sum_bound series.summable hs hy (g := fun i => d (i+n)) (fun i => hg _)).neg.congr ?_
  filter_upwards [hs.mem_nhds hy] with z hz
  have summ : Summable fun i => d i z :=
    (geo.mul_left C).summable.of_norm_bounded fun i => (hg i z hz).norm_le
  have fin : ∑ i ∈ Finset.range n, d i z = g n z - g 0 z :=
    Finset.sum_range_sub (fun i => g i z) n
  rw [← summ.sum_add_tsum_nat_add n, fin, ← add_assoc, add_sub_cancel, sub_add_cancel_left]

end Series

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shift with given displacement. -/
private def shift (d : P × E → E) (x : P × E) : P × E :=
  (x.1, x.2 + d x)

/-- Displacement of composition. -/
private def plus (d e : P × E → E) (x : P × E) : E :=
  e x + d (shift e x)

omit [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem plus_assoc (d e f : P × E → E) :
    plus (plus d e) f = plus d (plus e f) := by
  funext x
  simp only [plus, shift, add_assoc]

/-- Displacement of n shifts, higher indices on the inside. -/
private def stack (d : ℕ → P × E → E) : ℕ → P × E → E
  | 0 => 0
  | i+1 => plus (stack d i) (d i)

omit [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem plus_zero (d : P × E → E) : plus d 0 = d := by
  funext x
  simp only [plus, shift, Pi.zero_apply, add_zero, Prod.mk.eta, zero_add]

/-- Uniform displacement bound (with nonnegative constant). -/
private structure Bound (k : ℕ) (s : Set P) (d : P × E → E) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  bound : ∀ x, x.1 ∈ s → CBound k d x A

namespace Bound

variable {k : ℕ} {s : Set P} {d e : P × E → E} {A B : ℝ}

private theorem mono (hd : Bound k s d A) (h : A ≤ B) : Bound k s d B :=
  ⟨hd.nonneg.trans h, fun x hx => (hd.bound x hx).mono h⟩

private theorem zero : Bound k s (fun _ => (0:E)) 0 :=
  ⟨le_rfl, fun _ _ => CBound.zero⟩

private theorem disp (he : Bound k s e B) {x : P × E} (hx : x.1 ∈ s) :
    CBound k (fun y => shift e y - y) x B := by
  have eq : (fun y => shift e y - y) = fun y => (0, e y) := by
    funext ⟨p, z⟩
    exact Prod.ext (sub_self _) (add_sub_cancel_left ..)
  rw [eq]
  exact (CBound.zero.prodMk (he.bound x hx)).mono (max_le he.nonneg le_rfl)

private theorem shift_sub (he : Bound k s e B) {x : P × E} (hx : x.1 ∈ s) :
    CBound k (fun y => shift e y - shift e x) x (1+B) :=
  (CBound.sub_id.add (he.disp hx).sub_center).congr (.of_forall fun y => by abel_nf)

private theorem plus_bound (hd : Bound k s d A) (he : Bound k s e B)
    (M : ℝ) (hm : 1+B ≤ M) :
    Bound k s (plus d e) (B + k.factorial*A*M^k) := by
  have mp : 1 ≤ M := by est [he.nonneg, hm]
  rw [show M^k = (max 1 M)^k by rw [max_eq_right mp]]
  refine ⟨add_nonneg he.nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.nonneg)
    (pow_nonneg (zero_le_one.trans (le_max_left ..)) _)), fun x hx => ?_⟩
  exact (he.bound x hx).add ((hd.bound (shift e x) hx).comp' ((he.shift_sub hx).mono hm))

private theorem seg {x z : P × E}
    (hz : z ∈ segment ℝ (shift e x) x) : z.1 = x.1 := by
  obtain ⟨a, b, _, _, h, rfl⟩ := hz
  change a • x.1 + b • x.1 = x.1
  rw [← add_smul, h, one_smul]

private theorem increment [CompleteSpace E] (hd : Bound (k+1) s d A)
    (he : Bound (k+1) s e B) {M : ℝ} (hm : 1+B ≤ M) :
    Bound k s (fun x => plus d e x - d x) ((1 + lipCoeff k M * A) * B) := by
  have h : Bound k s e B :=
    ⟨he.nonneg, fun x hx => (he.bound x hx).of_le (Nat.le_succ _)⟩
  refine ⟨mul_nonneg (add_nonneg zero_le_one (mul_nonneg (lipCoeff_pos ..).le hd.nonneg))
    he.nonneg, fun x hx => ?_⟩
  have change := CBound.comp_sub (a := shift e) (b := fun y => y)
    (fun z hz => hd.bound z ((seg hz).symm ▸ hx)) ((h.shift_sub hx).mono hm)
    (CBound.sub_id.mono ((le_add_of_nonneg_right he.nonneg).trans hm)) (h.disp hx)
  simp only [plus, add_sub_assoc]
  rw [add_mul, one_mul]
  exact (h.bound x hx).add change

end Bound

variable {k : ℕ} {s : Set P} {ρ : ℝ} {d e : ℕ → P × E → E}

/-- Geometric bounds. -/
private def Geometric (k : ℕ) (s : Set P) (d : ℕ → P × E → E) (ρ : ℝ) : Prop :=
  ∃ A ≥ 0, ∀ n, Bound k s (d n) (A * ρ^n)

private theorem uniform (hρ : ρ ∈ Ioc (0 : ℝ) (1/2)) (hd : Geometric k s d ρ) :
    ∃ A, ∀ n, Bound k s (stack d n) A := by
  obtain ⟨B, bp, hd⟩ := hd
  have finite (i : ℕ) : ∃ A, ∀ n ≤ i, Bound k s (stack d n) A := by
    induction i with
    | zero =>
      exact ⟨0, fun _ h => Nat.eq_zero_of_le_zero h ▸ (Bound.zero : Bound k s (stack d 0) 0)⟩
    | succ i ih =>
      obtain ⟨A, h⟩ := ih
      have last := (h i le_rfl).plus_bound (hd i) _ le_rfl
      refine ⟨max A (B * ρ^i + k.factorial*A*(1+B*ρ^i)^k), fun n hn => ?_⟩
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact last.mono (le_max_right ..)
      · exact (h n (Nat.le_of_lt_succ hlt)).mono (le_max_left ..)
  -- Tail displacement budget; the margin as n increases pays for
  -- adding shift n outside a tail.
  let R (n : ℕ) := (2 * k.factorial * B * 2^k) * ρ^n
  have tend : Tendsto R atTop (𝓝 0) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le (by est [hρ.2])
    simpa only [R, mul_zero] using t.const_mul (2 * k.factorial * B * 2^k)
  obtain ⟨i, hi⟩ := eventually_atTop.1 (tend.eventually (ge_mem_nhds zero_lt_one))
  obtain ⟨A, hA⟩ := finite i
  let C := R i + k.factorial * A * 2^k
  have rp (n) : 0 ≤ R n := by unfold R; have := hρ.1; positivity
  have strong (n) (hn : i ≤ n) :
      ∀ f, Bound k s f (R n) → Bound k s (plus (stack d n) f) C := by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ h => (hA i le_rfl).plus_bound h 2 (by est [hi i le_rfl])
    | succ n hn ih =>
      intro f h
      rw [stack, plus_assoc]
      apply ih
      refine ((hd n).plus_bound h 2 (by est [hi (n+1) (Nat.le_succ_of_le hn)])).mono ?_
      rw [show R (n+1) = R n * ρ from by unfold R; rw [pow_succ, ← mul_assoc]]
      rw [show k.factorial * (B * ρ^n) * (2:ℝ)^k = R n / 2 from by unfold R; est]
      est [rp n, hρ.2]
  refine ⟨max A C, fun n => ?_⟩
  rcases le_total n i with h|h
  · exact (hA n h).mono (le_max_left ..)
  · rw [← plus_zero (stack d n)]
    exact (strong n h 0 (Bound.zero.mono (rp n))).mono (le_max_right ..)

private theorem increments [CompleteSpace E]
    (hρ : ρ ∈ Ioc (0 : ℝ) (1/2))
    (hd : Geometric (k+1) s d ρ) (he : Geometric (k+1) s e ρ) :
    Geometric k s (fun n x => plus (stack d n) (e n) x - stack d n x) ρ := by
  obtain ⟨A, ha⟩ := uniform hρ hd
  obtain ⟨B, bp, hb⟩ := he
  refine ⟨(1+lipCoeff k (1+B)*A) * B, mul_nonneg (add_nonneg zero_le_one
    (mul_nonneg (lipCoeff_pos ..).le (ha 0).nonneg)) bp, fun n => ?_⟩
  rw [mul_assoc]
  exact (ha n).increment (hb n) (add_le_add le_rfl
    (mul_le_of_le_one_right bp (pow_le_one₀ hρ.1.le (by est [hρ.2]))))

private theorem geom_trans {a b c : ℕ → P × E → E}
    (h : Geometric k s (fun n x => a n x - b n x) ρ)
    (h' : Geometric k s (fun n x => b n x - c n x) ρ) :
    Geometric k s (fun n x => a n x - c n x) ρ := by
  obtain ⟨A, ap, ha⟩ := h
  obtain ⟨B, bp, hb⟩ := h'
  refine ⟨A+B, add_nonneg ap bp, fun n => ?_⟩
  rw [add_mul]
  exact ⟨add_nonneg (ha n).nonneg (hb n).nonneg, fun x hx => by
    simpa only [sub_add_sub_cancel] using ((ha n).bound x hx).add ((hb n).bound x hx)⟩

/-- Convergence of compositions, including with a final alternative shift. -/
private theorem limit [CompleteSpace E] (hs : IsOpen s)
    (hρ : ρ ∈ Ioc (0 : ℝ) (1/2))
    (hd : Geometric (k+1) s d ρ) (he : Geometric (k+1) s e ρ) :
    ∃ f, (∃ A, Bound k s f A) ∧
      Geometric k s (fun n x => stack d n x - f x) ρ ∧
      Geometric k s (fun n x => plus (stack d n) (e n) x - f x) ρ := by
  obtain ⟨A, ap, ha⟩ := increments hρ hd hd
  obtain ⟨f, hf⟩ := tail_bound (g := stack d) (hs.preimage continuous_fst) hρ
    (fun n => (ha n).bound)
  have nn : 0 ≤ A/(1-ρ) := div_nonneg ap (by est [hρ.2])
  have rate : Geometric k s (fun n x => stack d n x - f x) ρ :=
    ⟨_, nn, fun n => ⟨mul_nonneg nn (pow_nonneg hρ.1.le _), hf n⟩⟩
  refine ⟨f, ⟨_, nn, fun x hx => ?_⟩, rate, geom_trans (increments hρ hd he) rate⟩
  simpa only [stack, Pi.zero_apply, zero_sub, neg_neg, pow_zero, mul_one] using (hf 0 x hx).neg

/-- Uniform spatial bound at one parameter. -/
private def Small (p : P) (e : P × E → E) (δ : ℝ) : Prop :=
  ∀ z, CBound 1 (fun y => e (p, y)) z δ

variable {p : P} {ε : ℝ}

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
private theorem step {a b : P × E → E} {A B : ℝ}
    (ha : Small p a A) (hb : Small p b B) (hm : A ≤ 1) :
    Small p (plus a b) (A + 2*B) := by
  intro z
  let g (x) := x + b (p, x)
  have inner : CBound 1 (fun x => g x - g z) z (1+B) := by
    simp only [g, add_sub_add_comm]
    exact CBound.sub_id.add (hb z).sub_center
  have h := (hb z).add ((ha (g z)).comp' inner)
  refine h.mono ?_
  have nn := (hb z).nonneg
  rw [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, max_eq_right
    (le_add_of_nonneg_right nn)]
  est [nn, hm]

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
private theorem finite_small
    (hρ : ρ ∈ Ioc (0 : ℝ) (1/2)) (hε : ε ∈ Ioc (0 : ℝ) (1/4))
    (hd : ∀ n, Small p (d n) (ε * ρ^n))
    (he : ∀ n, Small p (e n) (ε * ρ^n)) (n : ℕ) :
    Small p (stack d n) (4*ε) ∧ Small p (plus (stack d n) (e n)) (4*ε) := by
  let t (i : ℕ) := 4*ε - 4*(ε * ρ^i)
  have nn (i) : 0 ≤ ε * ρ^i := mul_nonneg hε.1.le (pow_nonneg hρ.1.le _)
  have t_le (i) : t i ≤ 4*ε := sub_le_self _ (by est [nn i])
  have t_one (i) : t i ≤ 1 := (t_le i).trans (by est [hε.2])
  have h : Small p (stack d n) (t n) := by
    induction n with
    | zero =>
      rw [show t 0 = 0 by simp only [t, pow_zero, mul_one, sub_self]]
      exact fun _ => CBound.zero
    | succ i ih =>
      intro z
      refine (step ih (hd i) (t_one i) z).mono ?_
      simp only [t, pow_succ, ← mul_assoc]
      est [nn i, hρ.2]
  exact ⟨fun z => (h z).mono (t_le n),
    fun z => (step h (he n) (t_one n) z).mono (by unfold t; est [nn n])⟩

private theorem limit_small {a : ℕ → P × E → E} {f : P × E → E}
    (hρ : ρ ∈ Ioc (0 : ℝ) (1/2)) (hp : p ∈ s)
    (ha : ∀ n, Small p (a n) ε)
    (h : Geometric (k+1) s (fun n x => a n x - f x) ρ)
    {δ : ℝ} (hδ : ε < δ) :
    Small p f δ := by
  obtain ⟨A, _, h⟩ := h
  have tend : Tendsto (fun n : ℕ => A * ρ^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le (by est [hρ.2])).const_mul A
  obtain ⟨n, hn⟩ := (tend.eventually (gt_mem_nhds (sub_pos.2 hδ))).exists
  intro z
  have inner : CBound 1 (fun y => (p, y) - (p, z)) z 1 := by
    simp only [Prod.mk_sub_mk, sub_self]
    exact (CBound.zero.prodMk CBound.sub_id).mono (max_le zero_le_one le_rfl)
  have slice := (((h n).bound (p, z) hp).of_le (Nat.succ_pos k)).comp' (f := fun y => (p, y)) inner
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, max_self, mul_one] at slice
  simpa only [sub_sub_cancel] using ((ha n z).sub slice).mono (N := δ) (by est [hn])

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Tower

/-! ## Application to the columns -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Column
open Set Filter Metric Tower
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

variable {d k N : ℕ} {S : Stage d}

/-- Mixed estimate used for decay. -/
@[expose] public def Rate (S : Stage d) (k N : ℕ) (f : ℕ → Loc d → PC d) : Prop :=
  CEst k (wide ⊤ (fun _ : ℕ => S.patch ×ˢ univ)) Prod.snd (fun _ => 1)
    (fun y => f y.1) (fun y => S.τ y.1 ^ N)

public theorem Rate.of_bound {f : ℕ → Loc d → PC d} {A r : ℝ} (hr : 0 < r)
    (h : ∀ i x, x.1 ∈ thickening r S.patch → CBound k (f i) x (A * S.τ i ^ N)) :
    Rate S k N f := by
  refine ⟨.of_forall fun _ => zero_lt_one, max 1 A, lt_of_lt_of_le zero_lt_one (le_max_left ..),
    r, hr, eventually_wide.mpr (.of_forall fun i x hx y hy => ?_)⟩
  simp only [mem_ofPred_eq]
  rw [mul_one, mem_ball, Prod.dist_eq] at hy
  have nn := pow_nonneg (S.τ_pos i).le N
  rw [abs_of_nonneg nn, cScaled_one]
  exact (h i y (mem_thickening_iff.mpr ⟨x.1, hx.1, (max_lt_iff.mp hy).1⟩)).mono
    (mul_le_mul_of_nonneg_right (le_max_right ..) nn)

private theorem geom {f} (h : Rate S k N f) :
    ∃ r > 0, ∀ t ≤ r, Geometric k (thickening t S.patch) f (S.M⁻¹ ^ N) := by
  obtain ⟨_, A, ap, h⟩ := h
  rw [eventually_near] at h
  obtain ⟨r, rp, h⟩ := h
  rw [eventually_wide, eventually_top] at h
  refine ⟨r, rp, fun t ht => ⟨A, ap.le, fun i => ?_⟩⟩
  rw [← S.τ_pow]
  have nn := pow_nonneg (S.τ_pos i).le N
  refine ⟨mul_nonneg ap.le nn, fun x hx => ?_⟩
  obtain ⟨p, hp, hx⟩ := mem_thickening_iff.mp hx
  have hy := h i (p, x.2) ⟨hp, trivial⟩ x (by
    rw [mem_ball, Prod.dist_eq]
    exact (mul_one r).symm ▸ max_lt (hx.trans_le ht) (by simpa only [dist_self] using rp))
  rwa [abs_of_nonneg nn, cScaled_one] at hy

private theorem rate {f} {r : ℝ} (hr : 0 < r)
    (h : Geometric k (thickening r S.patch) f (S.M⁻¹ ^ N)) :
    Rate S k N f := by
  obtain ⟨A, _, h⟩ := h
  exact Rate.of_bound hr (A := A) (fun i => by rw [S.τ_pow]; exact (h i).bound)

private theorem bound_of {r A : ℝ} (hr : 0 < r) {f : Loc d → PC d}
    (h : Bound k (thickening r S.patch) f A) :
    CEst k (𝓟 (S.patch ×ˢ univ)) id (fun _ => 1) (fun _ => f) (fun _ => 1) := by
  refine ⟨.of_forall fun _ => zero_lt_one, A+1, add_pos_of_nonneg_of_pos h.nonneg zero_lt_one,
    r, hr, eventually_principal.mpr (fun x hx y hy => ?_)⟩
  rw [mem_ball, Prod.dist_eq, mul_one] at hy
  simp only [mem_ofPred_eq, abs_one, mul_one, cScaled_one]
  exact (h.bound y (mem_thickening_iff.mpr ⟨x.1, hx.1, (max_lt_iff.mp hy).1⟩)).mono
    (le_add_of_nonneg_right zero_le_one)

/-- Regularity data for columns, before checking the symplectic form jet. -/
public structure Smooth (P : Plant d) (k N : ℕ) : Prop where
  bound (b) : CEst (k+1) (𝓟 (P.patch ×ˢ univ)) id (fun _ => 1)
    (fun _ x => P.limit b x - x.2) (fun _ => 1)
  close (b) : P.Close (P.limit b)
  co (b) : P.Extension k N b (P.co b)
  coLeg (b) : P.Extension k N b (P.coLeg b)

variable {ε δ : ℝ} {W : Paint d}

private theorem relax {f} (h : S.Decays (k+2) N ε f)
    (hε : ε ∈ Ioc (0:ℝ) (1/100)) (hN : 1 ≤ N) :
    S.Decays 2 1 (1/100) f := by
  have lt (i) : S.τ i ^ N ≤ S.τ i ^ (1 : ℕ) :=
    pow_le_pow_of_le_one (S.τ_pos i).le (S.τ_le_one i) hN
  refine ⟨(h.bound.of_le (by omega)).mono (Asymptotics.isBigO_of_le _ ?_),
    fun i p hp z => (h.small i p hp z).mono (mul_le_mul hε.2 (lt i)
      (pow_nonneg (S.τ_pos i).le _) (hε.1.le.trans hε.2))⟩
  intro y
  simp only [norm_pow, Real.norm_eq_abs, abs_of_pos (S.τ_pos _)]
  exact lt _

private def grow (S : Stage d) (W : Paint d) (δ : ℝ) (f : Bool → Loc d → PC d) : Plant d where
  toStage := S
  error := δ
  limit b x := x.2 + f b x
  co b i x := x.2 + stack (S.linkError W b) i x
  coLeg b i x := x.2 + plus (stack (S.linkError W b) i) (S.legError W b i) x

private theorem close {P : Plant d} {g : Loc d → PC d} {r : ℝ}
    (h : ∀ p ∈ P.patch, Small p g r) (hr : r ≤ P.error) :
    P.Close (fun x => x.2 + g x) := by
  intro p hp z
  simpa only [add_sub_cancel_left] using (h p hp z).mono hr

/-- Grow the plant and smooth column extensions from the painted errors. -/
public theorem smooth (m : 2 ≤ S.M) (hN : 1 ≤ N)
    (hε : ε ∈ Ioc (0:ℝ) (1/100)) (hδ : 4*ε < δ)
    (painted : S.Painted W)
    (link : ∀ b, S.Decays (k+2) N ε (S.linkError W b))
    (leg : ∀ b, S.Decays (k+2) N ε (S.legError W b)) :
    ∃ P : Plant d, P.toStage = S ∧ P.error = δ ∧ P.Painting W ∧ Smooth P k N := by
  have hρ : S.M⁻¹ ^ N ∈ Ioc (0:ℝ) (1/2) :=
    ⟨pow_pos (inv_pos.2 S.M_pos) _, calc
      _ ≤ S.M⁻¹ ^ (1 : ℕ) := pow_le_pow_of_le_one (by est [m]) (by est [m]) hN
      _ ≤ _ := by est [m]⟩
  choose r rp gr using fun b => geom (link b).bound
  choose t tp gt using fun b => geom (leg b).bound
  have pos (b) := lt_min (rp b) (tp b)
  choose f bound rate1 rate2 using fun b => Tower.limit isOpen_thickening hρ
    (gr b _ (min_le_left ..)) (gt b _ (min_le_right ..))
  let P := grow S W δ f
  refine ⟨P, rfl, rfl, ⟨painted, fun b => relax (link b) hε hN,
    fun b => relax (leg b) hε hN,
    fun _ _ => add_zero _, fun _ _ _ => (add_assoc ..).symm,
    fun _ _ _ => (add_assoc ..).symm⟩, ?_⟩
  have extend {b} {a : ℕ → Loc d → PC d}
      (h : ∀ i, P.Close (fun x => x.2 + a i x))
      (j : Rate S (k+1) N (fun i x => a i x - f b x)) :
      P.Extension k N b (fun i x => x.2 + a i x) := by
    refine ⟨h, ?_⟩
    change Rate S (k+1) N (fun i x => (x.2 + a i x) - (x.2 + f b x))
    simpa only [add_sub_add_left_eq_sub] using j
  have small (b p) (hp : p ∈ S.patch) :=
    finite_small (d := S.linkError W b) (e := S.legError W b) (p := p)
      hρ ⟨hε.1, hε.2.trans (by norm_num)⟩
      (fun n => by rw [← S.τ_pow]; exact (link b).small n p hp)
      (fun n => by rw [← S.τ_pow]; exact (leg b).small n p hp)
  constructor
  · intro b
    simp only [P, grow, add_sub_cancel_left]
    exact bound_of (pos b) (bound b).choose_spec
  · intro b
    refine close (g := f b) (fun p hp => limit_small hρ ?_ (fun n => (small b p hp n).1)
      (rate1 b) hδ) le_rfl
    exact mem_thickening_iff.mpr ⟨p, hp, by simpa only [dist_self] using pos b⟩
  · intro b
    exact extend (fun i => close (fun p hp => (small b p hp i).1) hδ.le)
      (rate (pos b) (rate1 b))
  · intro b
    exact extend (fun i => close (fun p hp => (small b p hp i).2) hδ.le)
      (rate (pos b) (rate2 b))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Column
