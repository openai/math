module

public import OAI.Analysis.AsymptoticField.JetScale
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import OAI.Analysis.AsymptoticField.TaylorChangeOfVariables
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Taylor continuation

For vacuum branches, e.g. in Paper II A4.9. Interface to
continuing germs of a regular function by their Taylor series,
including past the boundary of the open set on which it is defined.
The locations `base x` from which we translate only have to be
nearly internal in `x`; due to compatibility of Taylor expansions
the result will nonetheless be regular with the *same* jet caps.

The cap hypothesis on the original function is pointwise, including
bounds on mixed derivatives with the direction of translation
(which can be very large compared to a background cap radius).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Gap.Translation
open Analysis.AsymptoticField Set Filter Metric
open scoped Topology

variable [Scale] {X Y : Type}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

@[expose] public section

def step (n : ℕ) (h : X) (f : X → Y) (a : X) : Y :=
  (n.factorial : 𝓡)⁻¹ • cds univ (List.replicate n h) f a

/-- Translate from `a` **by** `h`. -/
def tr (f : X → Y) (a h : X) : Y :=
  ∑' n, step n h f a

/-- Translate from `base x` **to** `x`. -/
def extend (base : X → X) (f : X → Y) (x : X) : Y :=
  tr f (base x) (x - base x)

section
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

structure Small (q : 𝓡) : Prop where
  ne : q ≠ 0
  lt : ‖q‖ < 1

/-- Preparation to extend f (on S) by Taylor translations from `base x`
for x in U. The conclusions include regularity of `extend base f`
on U, and preservation of caps in translation. -/
structure Ready (base : X → X) (f : X → Y) (U S : Set X) (q : 𝓡) (r A : ℝ) : Prop where
  small : Small q
  pos : 0 < r
  source : IsOpen S
  target : IsOpen U
  maps : MapsTo base U S
  ni : NearlyInternalOn base U
  reg : RegularOn f S
  bound : ∀ x ∈ S, JetBound (Metric.closedBall 0 r) f x A
  bound_base : ∀ x ∈ U,
    JetBound (insert (q⁻¹ • (x - base x)) (Metric.closedBall 0 r)) f (base x) A

end

end

/-! ## Series terms and affine restrictions -/

variable {P : Set X} {f g : X → Y} {x v w : X} {q : 𝓡} {r c A : ℝ}

theorem step_zero (v) (f : X → Y) : step 0 v f = f := by funext; simp [step, cds_nil]

theorem step_one (v) (f : X → Y) : step 1 v f = dirDerivWithin univ v f := by
  funext; simp [step, cds_singleton]

theorem step_dirDerivWithin (n v) (f : X → Y) (x) :
    step n v (dirDerivWithin univ v f) x = (n.succ : 𝓡) • step (n + 1) v f x := by
  rw [step, step, List.replicate_succ', cds_append, cds_singleton, smul_smul, Nat.factorial_succ,
    Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr n.succ_ne_zero), one_mul]

theorem norm_factorial (n : ℕ) : ‖(n.factorial : 𝓡)‖ = 1 := norm_natCast_col n.factorial_ne_zero

public theorem tr_zero (f : X → Y) (x) : tr f x 0 = f x := by
  unfold tr
  rw [tsum_eq_single 0, step_zero]
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [step, List.replicate_succ, cds_cons, dirDerivWithin_zero_dir, smul_zero]

public theorem fixed {base : X → X} (hx : base x = x) (f : X → Y) :
    extend base f x = f x := by rw [extend, hx, sub_self, tr_zero]

public theorem tr_congr (h : f =ᶠ[𝓝 x] g) (v) : tr f x v = tr g x v := by
  simp only [tr, step, cds_congr_nhds h]

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

public theorem tr_affine (a : X) (L : 𝓡 →L[𝓡] X) {t : 𝓡}
    (hf : CDR f univ (a + L t)) (s) :
    tr (fun t => f (a + L t)) t s = tr f (a + L t) (L s) := by
  simp only [tr, step, hf.cds_comp_affine a L, List.map_replicate]

private theorem tr_line (hf : RegularAt f x) (v) :
    tr (fun t : 𝓡 => f (x + t • v)) 0 1 = tr f x v := by
  let L := (ContinuousLinearMap.id 𝓡 𝓡).smulRight v
  have : L 1 = v := one_smul 𝓡 _
  simpa only [this, map_zero, add_zero] using!
    tr_affine x L (t := 0) (by simpa using hf.cdr) 1 (f := f)

public theorem line {y} (hf : RegularAt f x) (hg : RegularAt g y)
    (h : ∀ᶠ t : 𝓡 in 𝓝 0, f (x + t • v) = g (y + t • w)) :
    tr f x v = tr g y w := by
  rw [← tr_line hf, ← tr_line hg]
  exact tr_congr h 1

/-!
## Linearity

Linear identities with constant coefficients persist through
Taylor continuation.
-/

theorem step_add (hf : RegularAt f x) (hg : RegularAt g x) (n v) :
    step n v (fun y => f y + g y) x = step n v f x + step n v g x := by
  rw [step, hf.cdr.cds_add hg.cdr, smul_add]
  rfl

theorem step_smul (hf : RegularAt f x) (c : 𝓡) (n v) :
    step n v (fun y => c • f y) x = c • step n v f x := by
  rw [step, hf.cdr.cds_const_smul, smul_comm]
  rfl

public section

/-- A regular germ translates, with series convergence, to the given value. -/
structure Brings (x v : X) (f : X → Y) (a : Y) : Prop where
  reg : RegularAt f x
  sum : HasSum (fun n => step n v f x) a

namespace Brings
variable {a b : Y}

theorem total (hf : Brings x v f a) : tr f x v = a := hf.sum.tsum_eq

theorem eqn (hf : Brings x v f a) (hg : Brings x v g b) (h : f =ᶠ[𝓝 x] g) :
    a = b :=
  hf.total.symm.trans ((tr_congr h _).trans hg.total)

variable [ModelVectorSpace Y Y₀]

private theorem smul (hf : Brings x v f a) (c : 𝓡) :
    Brings x v (fun y => c • f y) (c • a) :=
  ⟨(RegularAt.const c).smul hf.reg, (hf.sum.const_smul c).congr_fun (fun n => step_smul hf.reg c n v)⟩

theorem add (hf : Brings x v f a) (hg : Brings x v g b) :
    Brings x v (fun y => f y + g y) (a + b) :=
  ⟨hf.reg.add hg.reg, (hf.sum.add hg.sum).congr_fun (fun n => step_add hf.reg hg.reg n v)⟩

theorem eq_zero (hf : Brings x v f a) (h : f =ᶠ[𝓝 x] 0) : a = 0 := by
  have : a = a + a :=
    hf.eqn (hf.add hf) (h.mono fun _ e => by simp only [e, Pi.zero_apply, add_zero])
  simpa using this.symm

end Brings

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

variable [ModelVectorSpace Y Y₀]

theorem Brings.clm [FiniteDimensional 𝓡 Y] {a} (hf : Brings x v f a) (L : Y →L[𝓡] Z) :
    Brings x v (fun y => L (f y)) (L a) := by
  refine ⟨hf.reg.clm L, (L.hasSum hf.sum).congr_fun fun n => ?_⟩
  rw [step, step, hf.reg.cdr.cds_clm, map_smul]

end

/-! ## Caps -/

section

variable (Y) in
/-- Cost of a fixed direction on jets. -/
def Costs (P : Set X) (v : X) (c : ℝ) : Prop :=
  ∀ {f : X → Y} {x A}, JetBound P f x A → JetBound P (dirDerivWithin univ v f) x (c * A)

theorem costs (hq : q ≠ 0) (hv : q⁻¹ • v ∈ P) :
    Costs Y P v ‖q‖ := by
  intro f x A hf
  rw [mul_comm]
  simpa using hf.dirDerivWithin_of_smul_mem (inv_ne_zero hq) hv

theorem ball (hr : 0 < r) (h : closedBall 0 r ⊆ P) (v) :
    Costs Y P v (‖v‖ / r) := by
  intro f x A hf
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hf.dirDerivWithin_of_ball_subset hr h v

theorem Costs.mono {d} (hv : Costs Y P v c) (h : c ≤ d) :
    Costs Y P v d := fun hf =>
  (hv hf).mono (mul_le_mul_of_nonneg_right h hf.nonneg)

theorem Costs.replicate (hv : Costs Y P v c) (hf : JetBound P f x A) (n : ℕ) :
    JetBound P (cds univ (List.replicate n v) f) x (c ^ n * A) := by
  induction n with
  | zero => simpa [cds_nil]
  | succ n ih =>
    rw [List.replicate_succ, cds_cons, pow_succ', mul_assoc]
    exact hv ih

variable [ModelVectorSpace Y Y₀]

theorem Costs.add (hv : Costs Y P v c) (hw : Costs Y P w c) :
    Costs Y P (v + w) c := by
  intro f x A hf
  rw [show dirDerivWithin univ (v + w) f = _ from funext (fun _ => dirDerivWithin_add_dir ..)]
  simpa only [max_self] using (hv hf).add (hw hf)

theorem Costs.cap (hv : Costs Y P v c) (hf : JetBound P f x A) (n : ℕ) :
    JetBound P (step n v f) x (c ^ n * A) := by
  unfold step
  simpa only [norm_inv, norm_factorial, inv_one, one_mul] using
    (JetBound.const (n.factorial : 𝓡)⁻¹).smul (hv.replicate hf n)

theorem series (hv : Costs Y P v c) (hf : JetBound P f x A) (hc : 0 ≤ c) (hc' : c < 1) :
    HasSum (fun n => step n v f x) (tr f x v) := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  exact ((summable_geometric_of_lt_one hc hc').mul_right A).of_norm_bounded
    (fun n => (hv.cap hf n).norm) |>.hasSum

include Y₀ in
theorem norm_series {u : ℕ → Y} {y : Y} (h : HasSum u y) (hb : ∀ n, ‖u n‖ ≤ A) :
    ‖y‖ ≤ A := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  rw [← h.tsum_eq]
  exact (IsUltrametricDist.norm_tsum_le u).trans (ciSup_le hb)

theorem tr_le (hv : Costs Y P v c) (hf : JetBound P f x A) (hc : 0 ≤ c) (hc' : c < 1) :
    ‖tr f x v‖ ≤ A :=
  norm_series (series hv hf hc hc') fun n =>
    (hv.cap hf n).norm.trans (mul_le_of_le_one_left hf.nonneg (pow_le_one₀ hc hc'.le))

variable [ModelVectorSpace X X₀]

theorem along_cost (hv : Costs Y P v c) (hc : 0 ≤ c) (hc' : c < 1)
    {S} (ho : IsOpen S) (hf : RegularOn f S)
    (seg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • v ∈ S ∧ JetBound P f (x + t • v) A) :
    tr f x v = f (x + v) := by
  have h : JetBound P f x A := by simpa using (seg 0 (left_mem_Icc.mpr zero_le_one)).2
  refine tendsto_nhds_unique (series hv h hc hc').tendsto_sum_nat ?_
  rw [← uIcc_of_le zero_le_one] at seg
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun n => c ^ n * A) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const A
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  rw [dist_comm, dist_eq_norm]
  simpa only [one_smul, one_pow, one_div, norm_one, one_mul, step] using
    hf.taylor_le_open ho n (fun t ht => (seg t ht).1)
      (fun t ht => (hv.replicate (seg t ht).2 n).norm)

public theorem along (hq : Small q) (hv : q⁻¹ • v ∈ P) {S} (ho : IsOpen S) (hf : RegularOn f S)
    (seg : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • v ∈ S ∧ JetBound P f (x + t • v) A) :
    tr f x v = f (x + v) :=
  along_cost (costs hq.ne hv) (norm_nonneg _) hq.lt ho hf seg

end

/-!
## Associativity of Taylor translations

Series at a single point. Regroup by antidiagonals (total degree).
-/

section

open Finset

variable [ModelVectorSpace Y Y₀]

theorem regularAt_step (hf : RegularAt f x) (n v) :
    RegularAt (step n v f) x := (RegularAt.const _).smul (hf.cds _)

theorem regularOn_step {S} (ho : IsOpen S) (hf : RegularOn f S) (n v) :
    RegularOn (step n v f) S := (RegularOn.const _).smul (hf.cds_univ ho _)

private theorem succ_inner (hf : RegularAt f x) (k j v w) :
    step j v (step k w (dirDerivWithin univ w f)) x =
      (k.succ : 𝓡) • step j v (step (k + 1) w f) x := by
  rw [show step k w (dirDerivWithin univ w f) = _ from funext (step_dirDerivWithin k w f),
    step_smul (regularAt_step hf ..)]

variable [ModelVectorSpace X X₀]

theorem step_comm (hf : RegularAt f x) (m n v w) :
    step m v (step n w f) x = step n w (step m v f) x := by
  unfold step
  rw [(hf.cds _).cdr.cds_const_smul, (hf.cds _).cdr.cds_const_smul,
    hf.cds_comm, smul_comm]

theorem binomial (hf : RegularAt f x) (v w) (n : ℕ) :
    step n (v + w) f x = ∑ p ∈ antidiagonal n, step p.2 v (step p.1 w f) x := by
  induction n generalizing f with
  | zero => simp [step_zero]
  | succ n ih =>
    apply smul_right_injective Y (show (n.succ : 𝓡) ≠ 0 by exact_mod_cast n.succ_ne_zero)
    dsimp only
    rw [← step_dirDerivWithin, Nat.cast_smul_eq_nsmul, split_degree]
    rw [show dirDerivWithin univ (v + w) f = _ from funext (fun _ => dirDerivWithin_add_dir ..),
      step_add (hf.cd v) (hf.cd w), ih (hf.cd v), ih (hf.cd w), add_comm]
    congr 1
    · exact sum_congr rfl fun p _ => by rw [succ_inner hf, Nat.cast_smul_eq_nsmul]
    refine sum_congr rfl fun p _ => ?_
    rw [step_comm (hf.cd v), succ_inner hf, step_comm hf, Nat.cast_smul_eq_nsmul]

/-- Associativity at one point. -/
theorem joint (hv : Costs Y P v c) (hw : Costs Y P w c)
    (hc : 0 ≤ c) (hc' : c < 1) (hf : JetBound P f x A) :
    HasSum (fun n => tr (step n w f) x v) (tr f x (v + w)) := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have hg := summable_geometric_of_lt_one hc hc'
  have h : Summable (fun p : ℕ × ℕ => step p.2 v (step p.1 w f) x) := by
    refine ((hg.mul_of_nonneg hg (fun n => pow_nonneg hc n)
      (fun n => pow_nonneg hc n)).mul_right A).of_norm_bounded (fun p => ?_)
    rw [mul_assoc, mul_left_comm]
    exact (hv.cap (hw.cap hf p.1) p.2).norm
  rw [show tr f x (v + w) = _ from tsum_congr (binomial hf.reg v w)]
  rw [(hasSum_antidiagonal h.hasSum).tsum_eq, h.tsum_prod]
  exact h.prod.hasSum

end

/-!
## Taylor continuation on changing base points

Although we do not even require differentiability of the base
map, re-centering by associativity makes the continuation an
ordinary regular function.
-/

variable {base : X → X} {U S : Set X}

private theorem reg_replicate (ho : IsOpen S) (hf : RegularOn f S) (n : ℕ) :
    RegularOn (fun p : X × X => cds univ (List.replicate n p.2) f p.1) (S ×ˢ univ) := by
  induction n with
  | zero =>
    exact hf.comp RegularOn.id.fst fun _ h => h.1
  | succ n ih =>
    let F (p : X × X) := cds univ (List.replicate n p.2) f p.1
    have ho' := ho.prod (isOpen_univ (X := X))
    refine ((ih.tangent ho'.uniqueDiffOn).comp
      (RegularOn.id.prod (RegularOn.id.snd.prod (RegularOn.const 0)))
        (fun _ h => ⟨h, trivial⟩)).congr ?_
    intro p hp
    dsimp only
    rw [List.replicate_succ, cds_cons]
    change dirDerivWithin univ p.2 (fun x => F (x, p.2)) p.1 = _
    have hh : RegularAt F p := ih.regAt (ho'.mem_nhds hp)
    rw [hh.dirDerivWithin_left, dirDerivWithin_univ, fderivWithin_of_isOpen ho' hp]

namespace Ready
variable (T : Ready base f U S q r A)
include T

theorem direction (v : X) :
    Ready base (dirDerivWithin univ v f) U S q r (‖v‖ * (A / r)) :=
  { T with
    reg := T.reg.cds_univ T.source [v]
    bound := fun _ hx => (T.bound _ hx).dirDerivWithin_ball T.pos v
    bound_base := fun _ hx =>
      (T.bound_base _ hx).dirDerivWithin_of_ball_subset T.pos (subset_insert ..) v }

theorem word (vs) : ∃ M, Ready base (cds univ vs f) U S q r M := by
  induction vs with
  | nil => exact ⟨_, T⟩
  | cons v _ ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, h.direction v⟩

private theorem small_near {d : X → X} (hd : ContinuousAt d x) :
    ∀ᶠ y in 𝓝 x, ‖d y - d x‖ / r ≤ ‖q‖ := by
  filter_upwards [hd (ball_mem_nhds _ (mul_pos (norm_pos_iff.mpr T.small.ne) T.pos))] with y hy
  exact (div_le_iff₀ T.pos).mpr (le_of_lt (by rw [← dist_eq_norm]; exact hy))

variable [ModelVectorSpace Y Y₀]

public theorem brings (hx : x ∈ U) : Brings (base x) (x - base x) f (extend base f x) :=
  ⟨(T.bound_base _ hx).reg,
    series (costs T.small.ne (mem_insert ..)) (T.bound_base _ hx) (norm_nonneg _) T.small.lt⟩

theorem regular_size [ModelVectorSpace X X₀] : NearlyInternalOn (extend base f) U := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  refine niOn_of_tendstoUniformlyOn ?_ (tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one (norm_nonneg _) T.small.lt).mul_right A)
    (fun n x hx => (Costs.cap (costs T.small.ne (mem_insert ..)) (T.bound_base x hx) n).norm))
  intro n
  refine NearlyInternalOn.sum fun k _ => (NearlyInternalOn.const _).smul
    ((reg_replicate T.source T.reg k).ni.comp (T.ni.prod (NearlyInternalOn.id.sub T.ni))
      (fun _ h => ⟨T.maps h, trivial⟩))

private theorem lin (hx : x ∈ U) : ∃ L :
    X →ₗ[𝓡] Y, ∀ v, L v = extend base (dirDerivWithin univ v f) x := by
  have hs := fun v => (T.direction v).brings hx
  refine ⟨⟨⟨_, ?_⟩, ?_⟩, fun _ => rfl⟩
  · exact fun v w => (hs (v + w)).eqn ((hs v).add (hs w))
      (.of_forall fun _ => dirDerivWithin_add_dir ..)
  · exact fun a v => (hs (a • v)).eqn ((hs v).smul a) (.of_forall fun _ => dirDerivWithin_smul_dir ..)

variable [ModelVectorSpace X X₀]

/-- Near each target we can translate instead from the fixed base point. -/
theorem recenter (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, extend base f y = tr f (base x) (y - base x) := by
  have hb := T.ni.continuousOn.continuousAt (T.target.mem_nhds hx)
  obtain ⟨ε, hε, hS⟩ := isOpen_iff.mp T.source _ (T.maps hx)
  filter_upwards [T.small_near hb, T.small_near (continuousAt_id.sub hb),
    hb (ball_mem_nhds _ hε)] with y hv hw hb'
  let P := insert (q⁻¹ • (x - base x)) (closedBall (0 : X) r)
  let v := base y - base x
  let w := y - base y
  have vc : Costs Y P v ‖q‖ :=
    Costs.mono (ball T.pos (subset_insert ..) v) hv
  have wc : Costs Y P w ‖q‖ := by
    rw [← sub_add_cancel w (x - base x)]
    exact Costs.add (Costs.mono (ball T.pos (subset_insert ..) _) hw)
      (costs T.small.ne (mem_insert ..))
  have h := joint vc wc (norm_nonneg _) T.small.lt (T.bound_base _ hx)
  rw [← show v + w = y - base x by unfold v w; rw [add_comm, sub_add_sub_cancel], ← h.tsum_eq]
  refine tsum_congr fun n => ?_
  symm
  change tr _ _ _ = step n w f (base y)
  rw [along_cost (Costs.mono (ball T.pos (Subset.refl _) v) hv) (norm_nonneg _) T.small.lt
    T.source (regularOn_step T.source T.reg n w) (A := (‖w‖ / r) ^ n * A)]
  · rw [show base x + v = base y from add_sub_cancel ..]
  · intro t ht
    have hs : base x + t • v ∈ S := by
      apply hS
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le ht)).trans_lt ?_
      rw [show ‖v‖ = dist (base y) (base x) from (dist_eq_norm ..).symm]
      exact hb'
    exact ⟨hs, Costs.cap (ball T.pos (Subset.refl _) w) (T.bound _ hs) n⟩

theorem quadratic (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x,
      ‖extend base f y - extend base f x - extend base (dirDerivWithin univ (y - x) f) x‖ ≤
      (‖y - x‖ / r) ^ 2 * A := by
  filter_upwards [T.recenter hx, T.small_near continuousAt_id] with y he (hw : ‖y - x‖ / r ≤ ‖q‖)
  rw [he]
  let P := insert (q⁻¹ • (x - base x)) (closedBall (0 : X) r)
  have hv : Costs Y P (x - base x) ‖q‖ := costs T.small.ne (mem_insert ..)
  have h := joint hv (Costs.mono (ball T.pos (subset_insert ..) _) hw)
    (norm_nonneg _) T.small.lt (T.bound_base _ hx)
  rw [add_comm (x - base x), sub_add_sub_cancel] at h
  have s := (hasSum_nat_add_iff' 2).mpr h
  rw [Finset.sum_range_succ, Finset.sum_range_one, step_one, step_zero, ← sub_sub] at s
  refine norm_series s fun n => ?_
  refine (tr_le hv (Costs.cap (ball T.pos (subset_insert ..) _) (T.bound_base _ hx) _)
    (norm_nonneg _) T.small.lt).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
    (div_nonneg (norm_nonneg _) T.pos.le) (hw.trans T.small.lt.le) (Nat.le_add_left ..))
    (T.bound_base _ hx).nonneg

variable [FiniteDimensional 𝓡 X]

theorem diff (hx : x ∈ U) :
    DifferentiableAt 𝓡 (extend base f) x ∧
    ∀ v, dirDerivWithin univ v (extend base f) x = extend base (dirDerivWithin univ v f) x := by
  obtain ⟨L, hL⟩ := T.lin hx
  suffices h : HasFDerivAt (extend base f) L.toContinuousLinearMap x from
    ⟨h.differentiableAt, fun v => by rw [dirDerivWithin_univ, h.fderiv]; exact hL v⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun y => ‖y - x‖ / r ^ 2 * A) (𝓝 x) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [T.quadratic hx, ht (gt_mem_nhds hε)] with y h (hy : _ < ε)
  dsimp
  rw [hL]
  refine h.trans ?_
  convert mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y - x)) using 1
  ring

theorem deriv (vs) :
    EqOn (cds univ vs (extend base f)) (extend base (cds univ vs f)) U := by
  induction vs with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    obtain ⟨_, h⟩ := T.word vs
    intro x hx
    have hg := cds_congr_nhds (S := univ) ((T.target.eventually_mem hx).mono fun _ hy => ih hy) [v]
    exact hg.trans ((h.diff hx).2 v)

public theorem regular : RegularOn (extend base f) U := by
  refine (regularOn_iff_cds T.target.uniqueDiffOn).mpr fun vs => ?_
  have e : EqOn (cds U vs (extend base f)) (extend base (cds univ vs f)) U :=
    fun _ hx => (cds_of_mem_nhds (T.target.mem_nhds hx) vs).trans (T.deriv vs hx)
  obtain ⟨_, h⟩ := T.word vs
  refine ⟨h.regular_size.congr e, DifferentiableOn.congr ?_ e⟩
  exact fun _ hx => (h.diff hx).1.differentiableWithinAt

public theorem cap (hx : x ∈ U) (hv : q⁻¹ • (x - base x) ∈ P) (hf : JetBound P f (base x) c) :
    JetBound P (extend base f) x c := by
  refine ⟨T.regular.regAt (T.target.mem_nhds hx), fun vs hs => ?_⟩
  rw [T.deriv vs hx]
  exact tr_le (costs T.small.ne hv) (hf.cds vs hs) (norm_nonneg _) T.small.lt

public theorem brings_word (hx : x ∈ U) (vs) :
    Brings (base x) (x - base x) (cds univ vs f) (cds univ vs (extend base f) x) := by
  obtain ⟨_, h⟩ := T.word vs
  rw [T.deriv vs hx]
  exact h.brings hx

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]

public theorem post_cap [FiniteDimensional 𝓡 Y] (L : Y →L[𝓡] Z) (hx : x ∈ U)
    (hp : q⁻¹ • (x - base x) ∈ P) (hf : JetBound P (fun y => L (f y)) (base x) c) :
    JetBound P (fun y => L (extend base f y)) x c := by
  have h : Ready base (fun y => L (f y)) U S q r (‖L‖ * A) :=
    { T with
      reg := T.reg.clm L
      bound := fun _ hy => (T.bound _ hy).clm L
      bound_base := fun _ hy => (T.bound_base _ hy).clm L }
  refine (h.cap hx hp hf).congr ?_
  filter_upwards [T.target.mem_nhds hx] with y hy
  exact ((T.brings hy).clm L).total.symm

end Ready

end HarmonicTransfer.Gap.Translation

end

end OAI.MathematicalPhysics.NavierStokes
